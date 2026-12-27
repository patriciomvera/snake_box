import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s29656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 909834881834975280) (lf 57349)) (node (lf 11074289796) (lf 105557411594268) (lf 11074289796) (lf 11074289796)) (node (lf 6241787973) (lf 882786897200971796) (lf 6241787973) (lf 6241787973)) (node (lf 68727060930605) (lf 8707691939896383438856) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1006739467) (lf 3359103) (lf 1044946171204337738) (lf 1006739467)) (node (lf 131403384971407) (lf 1008919572671741996) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 1004413778718703654) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982748884) (lf 8560117989505461846028) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5570256915) (lf 116561319690324) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 8265105220901695832128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 122608700489796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599021) (lf 8117396136133673811988) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698111123) (lf 8265123208911926280208) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 122604673695752) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892515) (lf 1099005867393450088) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 8560172045895129923620) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3391829) (lf 1098993765584617520) (lf 1335443)) (node (lf 3825606695) (lf 954876376337989660) (lf 3825606695) (lf 3825606695)) (node (lf 113813078204559) (lf 1062930883168428052) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 8707908112678497615880) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957921293) (lf 1116982327450206224) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695688721) (lf 138546787516460) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295802005) (lf 122607894986800) (lf 14295802005) (lf 14295802005)) (node (lf 2039929) (lf 1062926485121794060) (lf 2039929) (lf 2039929))) (node (node (lf 5704491029) (lf 9150269686876188377104) (lf 5704491029) (lf 5704491029)) (node (lf 4362543129) (lf 9150548944137946316878) (lf 4362543129) (lf 4362543129)) (node (lf 6510321693) (lf 1004423676470984774) (lf 6510321693) (lf 6510321693)) (node (lf 1056863) (lf 8707854076080038838292) (lf 1056863) (lf 1056863))) (node (node (lf 221199) (lf 783709901133545496) (lf 221199) (lf 221199)) (node (lf 15369674949) (lf 990896930509520904) (lf 15369674949) (lf 15369674949)) (node (lf 15906709733) (lf 6567707497755597504520) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 765703199339659302) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 7748515317645549535288) (lf 11074183301)) (node (lf 10920724719606016802824) (lf 123152819290140) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 7583965201) (lf 1004410480049553444) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 738667307924226060) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 105564055535660) (lf 9731956875) (lf 9731956875)) (node (lf 837769598262853778) (lf 963865985285799982) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164807) (lf 134155384815664) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 8117306064141126238228) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 1116971880478507024) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475160) (lf 9150593983432754987092) (lf 136351858475160) (lf 136351858475160)) (node (lf 1826911) (lf 1062960569982378058) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 6789167521225479897124) (lf 2056383) (lf 2056383))) (node (node (lf 1564815) (lf 837753101091291160) (lf 1564815) (lf 1564815)) (node (lf 1630405) (lf 105012756086796) (lf 1630405) (lf 1630405)) (node (lf 16040927463) (lf 8560027915313891016712) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 9002893904764476096550) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 9003074058645175894072) (lf 11208417415)) (node (lf 24741897609229) (lf 1008906378532012076) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953375891) (lf 1044957720103157796) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389599349) (lf 9002776796880513089548) (lf 8389599349) (lf 8389599349))) (node (node (lf 44533509398537) (lf 1116994973108994106) (lf 44533509398537) (lf 44533509398537)) (node (lf 1387172460663029780) (lf 864793390553235514) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 16711950489) (lf 1004410481391730744) (lf 16711950489) (lf 16711950489)) (node (lf 16980599003) (lf 828743699055116308) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893333) (lf 9150449830861283524624) (lf 10268893333) (lf 10268893333)) (node (lf 16980123835) (lf 1135043453861691504) (lf 16980123835) (lf 16980123835)) (node (lf 17248821469) (lf 1044957723190165586) (lf 17248821469) (lf 17248821469)) (node (lf 8657969217) (lf 6789203550022498926628) (lf 8657969217) (lf 8657969217))) (node (node (lf 15100813465) (lf 8043744270026546003992) (lf 15100813465) (lf 15100813465)) (node (lf 120410416439435) (lf 1044957718492545036) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742795) (lf 882780298319101960) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 8707691958588081111082) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1044942872669356080) (lf 1106053)) (node (lf 1368103) (lf 119852807585820) (lf 1368103) (lf 1368103)) (node (lf 6241787917) (lf 909832138022010900) (lf 6241787917) (lf 6241787917)) (node (lf 138554371817700) (lf 8560172030501967134728) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5033385995) (lf 3539327) (lf 1062964968028782672) (lf 5033385995)) (node (lf 1071961176664260750) (lf 116555749425196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916741) (lf 1044957720237375526) (lf 14295916741) (lf 14295916741)) (node (lf 7986798679) (lf 882782498147827724) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 1008926174237950042) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 981890279399964736) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 1004423676336767044) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050869) (lf 7748515297854340235284) (lf 17249050869) (lf 17249050869))) (node (node (lf 51129237069837) (lf 1116971880479064080) (lf 51129237069837) (lf 51129237069837)) (node (lf 17248559289) (lf 1004403881100640264) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 6051162634893771505672) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 9002920925262728740900) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 1062977062656868400) (lf 4630585349)) (node (lf 7046897703) (lf 963886874261880860) (lf 7046897703) (lf 7046897703)) (node (lf 999912930287337614) (lf 1099000914557960212) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722695729) (lf 6124985642184786214924) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 79174300680324) (lf 878307490654584856) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416605713) (lf 7600923345159537033262) (lf 35737416605713) (lf 35737416605713)) (node (lf 134705007206549) (lf 111063492804656) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950943288) (lf 8707854071681992327180) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 116558434312338) (lf 1008885487810871312) (lf 116558434312338) (lf 116558434312338)) (node (lf 8120639513) (lf 9298167932724164952142) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 1062972120894373958) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 9003074038853966594068) (lf 974959) (lf 974959))) (node (node (lf 86441664369572614215221262) (lf 954846689523761176) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 1062954524547579912) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443613413) (lf 7748299118475156291592) (lf 16443613413) (lf 16443613413)) (node (lf 3522857) (lf 91264834207782) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 9002893914660080746552) (lf 1006706695)) (node (lf 32438613270539) (lf 819750793317302316) (lf 32438613270539) (lf 32438613270539)) (node (lf 50033618231379) (lf 909817291058266148) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 738667310071709708) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 123156241842220) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 1135002771931398190) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430150809) (lf 882803389875388466) (lf 14430150809) (lf 14430150809)) (node (lf 17249018089) (lf 747678905225494548) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429905047) (lf 7895990169053459496976) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 8265123247394833252438) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 120952655151184) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 9002776810074652622884) (lf 1958111) (lf 1958111))) (node (node (lf 2214830105) (lf 9150449835259330035736) (lf 2214830105) (lf 2214830105)) (node (lf 1908933) (lf 1004403881369075724) (lf 1908933) (lf 1908933)) (node (lf 16040911015) (lf 6567788562548890320904) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 1044926379995037734) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677795335) (lf 3449251) (lf 990899676335702084) (lf 1677795335)) (node (lf 59926672416805) (lf 1008908577555300396) (lf 59926672416805) (lf 59926672416805)) (node (lf 8929206032956583854226) (lf 1098983323445657636) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028083) (lf 909804095509233676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849072136) (lf 105564055928896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 1116994970223247418) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 101161445752888) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 990873288056373268) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094446217) (lf 8265069165716397735952) (lf 101715094446217) (lf 101715094446217)) (node (lf 2064570) (lf 105015306608690) (lf 2064570) (lf 2064570)) (node (lf 942181) (lf 1044956066809110620) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 9002812838871671652388) (lf 17249050817) (lf 17249050817))) (node (node (lf 1008911880453030032) (lf 9298122867041077215256) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1053962173196812426) (lf 1099000914021089292) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 1062924286098276360) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 882803388063301680) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 990902974870536240) (lf 1597573)) (node (lf 1035927981531652258) (lf 138546786959388) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315431437) (lf 122605479264276) (lf 7315431437) (lf 7315431437)) (node (lf 16913375460) (lf 8560199052099731406856) (lf 16913375460) (lf 16913375460))) (node (node (lf 11476770955) (lf 819744752043212816) (lf 1062977062656868432) (lf 11476770955)) (node (lf 35737416622125) (lf 117655261069356) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785941) (lf 105014769352746) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130775) (lf 8707745985290935238668) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 684626310076760080) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 1135012667536048192) (lf 8120639543) (lf 8120639543)) (node (lf 6241869909) (lf 1062957271447494724) (lf 6241869909) (lf 6241869909)) (node (lf 139104664527069) (lf 909808493958610964) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164982626875818004) (lf 783709901133414424) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 614467) (lf 891817738707189768) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 630578719991365640) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 1098968476817162276) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 9002893911361545863218) (lf 4630814725)) (node (lf 7046832165) (lf 1117009263874179100) (lf 7046832165) (lf 7046832165)) (node (lf 6510223439) (lf 90166329212964) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991999184944) (lf 7231790286609372577804) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9463480452) (lf 1116999920173121560) (lf 9463480452) (lf 9463480452)) (node (lf 7583834161) (lf 864786793483468846) (lf 7583834161) (lf 7583834161)) (node (lf 65426781003847) (lf 115455096930352) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710125199416) (lf 6125057704176870785044) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1237015) (lf 837748699420786704) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 963886876006727764) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 122609103142986) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105595) (lf 6789149506826970382372) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 1116976278525018136) (lf 1564833) (lf 1564833)) (node (lf 12027664488512300269574) (lf 1099000913752653832) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443547813) (lf 6125057697579801018376) (lf 16443547813) (lf 16443547813)) (node (lf 3440941) (lf 1098969576328527910) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 1062950674377605176) (lf 4764917767)) (node (lf 837765199679471754) (lf 954858784151683116) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102157552558725185994768402) (lf 122606553006116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 9002749775282748817420) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 138549404860460) (lf 13892968591) (lf 13892968591)) (node (lf 3422855189) (lf 8265096208204882935862) (lf 3422855189) (lf 3422855189)) (node (lf 2040023) (lf 97862910869554) (lf 2040023) (lf 2040023)) (node (lf 9445854497302812360888) (lf 7748380189865518874644) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143619751945) (lf 7822239221555506102288) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824107) (lf 9150593984532266614870) (lf 12550824107) (lf 12550824107)) (node (lf 1827023) (lf 127558314950736) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 891802890870849572) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214797329) (lf 927825093638864920) (lf 2214797329) (lf 2214797329)) (node (lf 127556637982856) (lf 909804096918732812) (lf 127556637982856) (lf 127556637982856)) (node (lf 1908841) (lf 747672310303211528) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 8707908129171172032550) (lf 3359035) (lf 3359035)))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 8707809066472044118084) (lf 84122371432583)) (node (lf 11068532859376786243596) (lf 954868679756480556) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 64327672045651) (lf 122606686961702) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028053) (lf 1062926485121531916) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 720655664502898824) (lf 1008919577168183374) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 927847083871420480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 1062972119954849848) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227619436) (lf 6789203541226405904404) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12416393353) (lf 8043735258429244735504) (lf 12416393353) (lf 12416393353)) (node (lf 516151) (lf 127558314950719) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1062972122370768988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 8117396144929766834212) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 1008889886931681304) (lf 417827) (lf 417827)) (node (lf 7315529803) (lf 860278798225293332) (lf 7315529803) (lf 7315529803)) (node (lf 15906726059) (lf 8560090965708674318344) (lf 15906726059) (lf 15906726059)) (node (lf 3162439) (lf 1062947375842476080) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 127550328799280) (lf 1597575)) (node (lf 3288653861) (lf 100063074762780) (lf 3288653861) (lf 3288653861)) (node (lf 44535523139655) (lf 990873288258060308) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 1062924286098538504) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 927831143100301328) (lf 11476885643) (lf 11476885643)) (node (lf 3288719377) (lf 123152819290156) (lf 3288719377) (lf 3288719377)) (node (lf 14832804037) (lf 945849386612178986) (lf 14832804037) (lf 14832804037)) (node (lf 16577781975) (lf 8707773006888699510796) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893651) (lf 7084234350616960499728) (lf 1677893651) (lf 1677893651)) (node (lf 3825655833) (lf 954876378217087054) (lf 3825655833) (lf 3825655833)) (node (lf 6510321749) (lf 108858027147334) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131228) (lf 1062930883168305172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270363) (lf 1008889885857382424) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 1004413776705437704) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 9002641686692668473352) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 9003001990056021557284) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 8707908135768241799218) (lf 13221568645)) (node (lf 3825606665) (lf 117655261069340) (lf 3825606665) (lf 3825606665)) (node (lf 53331750412305) (lf 860288694903832612) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279994892218925104) (lf 8707529812508821061644) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5301739535) (lf 123156241842204) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 8265096203806836424750) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 127550328922160) (lf 14430134471) (lf 14430134471)) (node (lf 16712130793) (lf 7231862348601457147924) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268893331) (lf 963849490866208784) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184537) (lf 981901274516242516) (lf 136902151184537) (lf 136902151184537)) (node (lf 1135030266232520916) (lf 1004423676739420234) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105535) (lf 8560036937906308562980) (lf 2105535) (lf 2105535))) (node (node (lf 1564827) (lf 7822239225953552613400) (lf 1564827) (lf 1564827)) (node (lf 15503843527) (lf 860277698176778252) (lf 15503843527) (lf 15503843527)) (node (lf 7986815079) (lf 6789140484234552836104) (lf 7986815079) (lf 7986815079)) (node (lf 3457327) (lf 882796791798988838) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 8560280143281303289912) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 1116988373152940076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953392339) (lf 990882084351082532) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 765688905688498188) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175854089) (lf 107214598438966) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852204069) (lf 963870383332311094) (lf 7852204069) (lf 7852204069)) (node (lf 2040021) (lf 1062972119552196658) (lf 2040021) (lf 2040021)) (node (lf 8255266907) (lf 6789167512429386874900) (lf 8255266907) (lf 8255266907))) (node (node (lf 10330428900450345598996) (lf 837748703044780048) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16845856939) (lf 9150593986731289870426) (lf 16845856939) (lf 16845856939)) (node (lf 12986944728738600452128) (lf 134155384815696) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658034801) (lf 990882084149395492) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830161) (lf 8265096191712208519192) (lf 6509830161) (lf 6509830161)) (node (lf 50033081278475) (lf 990896930777956364) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712016103) (lf 765686706665242632) (lf 16712016103) (lf 16712016103)) (node (lf 3375425) (lf 93463857463338) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10268778629) (lf 3441021) (lf 8707908145663846449220) (lf 10268778629)) (node (lf 91277957943850287122169870) (lf 105560632983596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158293) (lf 1004403883113906214) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 9002812825677532119052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 87970662154376) (lf 1008922875703066708) (lf 87970662154376) (lf 87970662154376)) (node (lf 101717107859607) (lf 954868681635692608) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 1004411581708681284) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025498824900700) (lf 7231952420594004721684) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 6107144219) (lf 9298113855443775946768) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 738665112055087112) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1062977062656868447) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 7453367401470543560740) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 1134990677303492632) (lf 1466531) (lf 1466531)) (node (lf 5033730061) (lf 860285395295158292) (lf 5033730061) (lf 5033730061)) (node (lf 16846250155) (lf 7453313342881852227592) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 990893079265738800) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 107757508788272) (lf 155653)) (node (lf 15302172834) (lf 113254932512796) (lf 15302172834) (lf 15302172834)) (node (lf 7315529797) (lf 1004410478975811604) (lf 7315529797) (lf 7315529797)) (node (lf 7584194605) (lf 9002839845076273135624) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 3383707) (lf 1062960569982255178) (lf 1812045835)) (node (lf 131403384938639) (lf 113257214492716) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879316) (lf 122606687223846) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147479) (lf 8707691942095406694412) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 1008923975214694486) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 963875880890449984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 945863680263340100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599005) (lf 8560117993903508357140) (lf 16980599005) (lf 16980599005))) (node (node (lf 12550627467) (lf 981863891120898064) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705503264) (lf 860285394489851912) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1990891) (lf 1099008059235991647) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 8707745998485074772004) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 1044956066809086000) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 963883575726948380) (lf 3288653833) (lf 3288653833)) (node (lf 131405532717199) (lf 1062972117538930708) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 9003056017858387312648) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946296333) (lf 89620398571544) (lf 1946296333) (lf 1946296333)) (node (lf 4362477613) (lf 1135043453861691436) (lf 4362477613) (lf 4362477613)) (node (lf 16443416725) (lf 107758515421232) (lf 16443416725) (lf 16443416725)) (node (lf 70926621122665) (lf 1098955282677628940) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83418980732527781374738436) (lf 79167790219280) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120705081) (lf 9298122896727891165262) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 1044943972181205062) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 9003001981259928535060) (lf 1007735) (lf 1007735))) (node (node (lf 778267) (lf 819738698689380376) (lf 778267) (lf 778267)) (node (lf 15369543813) (lf 1004423672310235144) (lf 15369543813) (lf 15369543813)) (node (lf 16443580645) (lf 6789068426640514777096) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 801731996492890150) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 8117450199120411656248) (lf 13221666949)) (node (lf 10920940896786848202788) (lf 1117015860944044060) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 62128917192721) (lf 891802892548751396) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255332435) (lf 6789140486433576091660) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956871) (lf 116559171977260) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322978) (lf 981880383795314734) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 860288695843356722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114409) (lf 8560027921910960783380) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429642899) (lf 1134986279256424464) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780440) (lf 9298167936022699835476) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 794719) (lf 1062972121162809418) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 765702101975515172) (lf 2023663) (lf 2023663))) (node (node (lf 1826959) (lf 7822284261949826400280) (lf 1826959) (lf 1826959)) (node (lf 1908935) (lf 122604942131212) (lf 1908935) (lf 1908935)) (node (lf 16577798375) (lf 8707601867903835865096) (lf 16577798375) (lf 16577798375)) (node (lf 3506485) (lf 909818389563260966) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 909834882237677636) (lf 13355901063)) (node (lf 59926403964965) (lf 100063074762796) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056162730178) (lf 1062954526426628132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121131093) (lf 801717702841729036) (lf 8121131093) (lf 8121131093))) (node (node (lf 82208726765350394861289480) (lf 963875884313002048) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1387172460662915092) (lf 954865383100809274) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 2039961) (lf 1004411580903374904) (lf 2039961) (lf 2039961)) (node (lf 16980598971) (lf 882786895388868628) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715094462601) (lf 7822347307946563190800) (lf 101715094462601) (lf 101715094462601)) (node (lf 1573050) (lf 105013293342740) (lf 1573050) (lf 1573050)) (node (lf 15101304993) (lf 1062964968028889170) (lf 15101304993) (lf 15101304993)) (node (lf 8657838145) (lf 801730898994544676) (lf 8657838145) (lf 8657838145))) (node (node (lf 12953329809) (lf 8265105198911463276568) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173398212802) (lf 1062926485121916940) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 74772159791112) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 1062942977796210730) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1062957271447273520) (lf 1138821)) (node (lf 3691372583) (lf 123151745122332) (lf 3691372583) (lf 3691372583)) (node (lf 7315529741) (lf 909808494965243924) (lf 7315529741) (lf 7315529741)) (node (lf 15906717924) (lf 8707745983091911983112) (lf 15906717924) (lf 15906717924))) (node (node (lf 5033517067) (lf 734170311808974864) (lf 1044956066809086032) (lf 5033517067)) (node (lf 1071961176664227982) (lf 1117009263874179116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416787) (lf 1062972118746890278) (lf 16443416787) (lf 16443416787)) (node (lf 7986667575) (lf 7748515293456293724172) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 123156241973344) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 1008911877164236864) (lf 4362543159) (lf 4362543159)) (node (lf 6510321755) (lf 1044942878508122180) (lf 6510321755) (lf 6510321755)) (node (lf 141304224653533) (lf 8117450179329202356244) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237020685) (lf 1134986279256981520) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 882810539452432392) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990819) (lf 6124949611188743929864) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 990882084149657636) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1099005860212703280) (lf 1409392645)) (node (lf 7046750217) (lf 981901273039798300) (lf 7046750217) (lf 7046750217)) (node (lf 1071978770998050958) (lf 860278799299035172) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722499121) (lf 6272559594774731063308) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 79174300680324) (lf 1008895936929988632) (lf 79174300680324) (lf 79174300680324)) (node (lf 62126769446957) (lf 7822284274044454305838) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704470204565) (lf 122609103093808) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259515448) (lf 8707908114877520871436) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 954846693886673028) (lf 79172353622032) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543129) (lf 1117005965339525198) (lf 4362543129) (lf 4362543129)) (node (lf 8389369885) (lf 1098987168514957382) (lf 8389369885) (lf 8389369885)) (node (lf 974943) (lf 6272640672762163413028) (lf 974943) (lf 974943))) (node (node (lf 1319067) (lf 981868287690637336) (lf 1319067) (lf 1319067)) (node (lf 47834057990151) (lf 1062924286098661384) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 8559955857719852957704) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 990883183661023270) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 909828285167910968) (lf 2617319431)) (node (lf 58827831877675) (lf 837765192095219756) (lf 58827831877675) (lf 58827831877675)) (node (lf 63228026216531) (lf 1004413778584485924) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 8117306059743079727116) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706443) (lf 10939662380) (lf 13892706443) (lf 13892706443)) (node (lf 3825623077) (lf 864791191529979958) (lf 3825623077) (lf 3825623077)) (node (lf 1843415) (lf 1004411580500721714) (lf 1843415) (lf 1843415)) (node (lf 141303956185273) (lf 7231871355800711905300) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7896026202252887867526) (lf 783705507516235792) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11584834533905444192282) (lf 981902374027870294) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843423) (lf 122610311200848) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 801730896981262372) (lf 1958079) (lf 1958079))) (node (node (lf 2214830097) (lf 7822347312344609701912) (lf 2214830097) (lf 2214830097)) (node (lf 1613961) (lf 882782499154460684) (lf 1613961) (lf 1613961)) (node (lf 16577781959) (lf 6789149491433807593480) (lf 16577781959) (lf 16577781959)) (node (lf 3473719) (lf 1062940778772955174) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1677795333) (lf 3506553) (lf 1044942872669454404) (lf 1677795333)) (node (lf 59926672416781) (lf 102262098051116) (lf 59926672416781) (lf 59926672416781)) (node (lf 8929206034056095482002) (lf 1098968476817285156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320661) (lf 76971183046668) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 79724190736521) (lf 107215269527616) (lf 79724190736521) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 7822347334334842257472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 50033349713947) (lf 1004418177973239864) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298289549712696230074) (lf 1044916484390125588) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268876937) (lf 927820695592353808) (lf 10268876937) (lf 10268876937)) (node (lf 2064576) (lf 105015709261880) (lf 2064576) (lf 2064576)) (node (lf 942183) (lf 1044957723861254236) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 7231952429390097743908) (lf 17249018081) (lf 17249018081))) (node (node (lf 1335331) (lf 8265123213309972791320) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 860277698713649172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 1098953083654111240) (lf 16040960235) (lf 16040960235)) (node (lf 3260741) (lf 97861903990832) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1062960569982206000) (lf 1138823)) (node (lf 1035923583015338118) (lf 954858784151683100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315628045) (lf 945837291984273428) (lf 7315628045) (lf 7315628045)) (node (lf 1957999) (lf 8707773004689676255240) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 837759150552727568) (lf 1099005860212703312) (lf 13624254603)) (node (lf 26941189365777) (lf 1008926169741606956) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470319301) (lf 122606955397162) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130743) (lf 9002893890470824935436) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 684626311150501904) (lf 14161240211) (lf 14161240211)) (node (lf 4362543159) (lf 7896161339924160348238) (lf 4362543159) (lf 4362543159)) (node (lf 8389369947) (lf 1098986069003329604) (lf 8389369947) (lf 8389369947)) (node (lf 16980549869) (lf 9002920916466635718676) (lf 16980549869) (lf 16980549869))) (node (node (lf 10478164982626875817996) (lf 864774695634042904) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 680003) (lf 891787499385962504) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 8117197971152999383048) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 8117513238520078680100) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9002920932959310135346) (lf 9463472261)) (node (lf 3825508361) (lf 1135023662652096540) (lf 3825508361) (lf 3825508361)) (node (lf 7583965263) (lf 122606552743972) (lf 7583965263) (lf 7583965263)) (node (lf 111225344864161882050265136) (lf 7748299120674179547148) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9664831620) (lf 10939105308) (lf 9664831620) (lf 9664831620)) (node (lf 7583703057) (lf 7822347324439237607470) (lf 7583703057) (lf 7583703057)) (node (lf 12617996332616565440534) (lf 122609640030256) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775554793) (lf 6272631656766815633428) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691192343) (lf 864770297587662864) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 9150548947436481200212) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103322218709) (lf 945866978798223434) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105591) (lf 7231871364596804927524) (lf 2105591) (lf 2105591))) (node (node (lf 1826977) (lf 7822203197156533583896) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 860268902083624972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369543845) (lf 6272631650169745866760) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 8560090982201348735014) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 1098979471933440056) (lf 4765048839)) (node (lf 1053944579064422562) (lf 963865983540641836) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438002440724053245970) (lf 945846088077295652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 747674507178983436) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 864791194952532022) (lf 1187857) (lf 1187857)) (node (lf 7852154917) (lf 954863184077553718) (lf 7852154917) (lf 7852154917)) (node (lf 1761433) (lf 1004423675128807474) (lf 1761433) (lf 1761433)) (node (lf 2056315) (lf 8560036929110215540756) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 8264961079325340647440) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550824091) (lf 9298167937122211463254) (lf 12550824091) (lf 12550824091)) (node (lf 1843297) (lf 129749620613200) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 909817289648767012) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346521) (lf 9298086838244058185752) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 76972189941772) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 8560036922513145774088) (lf 8121032807) (lf 8121032807)) (node (lf 3391803) (lf 9003056034351061729318) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9731907719) (lf 3375485) (lf 9002956971651933814852) (lf 9731907719)) (node (lf 1433647) (lf 963875879145439276) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 860285396503117862) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641205973) (lf 1098955282677366796) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 79724123619464) (lf 113260637323342) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957927) (lf 7896161332227578953792) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 1098983324787834936) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619420) (lf 7453286327881157722132) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6789122479188201341064) (lf 8265096187314162008080) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516143) (lf 129755190755423) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1098999263142862940) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 8560118002699601379364) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 9150593950447406153752) (lf 1351843) (lf 1351843)) (node (lf 5436432397) (lf 1004393986301149204) (lf 5436432397) (lf 5436432397)) (node (lf 16040943819) (lf 8707664918298619166728) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 1098976173398310960) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3195219) (lf 129749620490288) (lf 1204363)) (node (lf 3825524773) (lf 954865381221548060) (lf 3825524773) (lf 3825524773)) (node (lf 61028331806791) (lf 1004423673115541524) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943823) (lf 9002956938666584981512) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 1008895936393117712) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 1117015860944044076) (lf 7583703087) (lf 7583703087)) (node (lf 16443482325) (lf 1044957720505810986) (lf 16443482325) (lf 16443482325)) (node (lf 16577781943) (lf 945832893065330700) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946361877) (lf 7822104113566684741648) (lf 1946361877) (lf 1946361877)) (node (lf 8120639543) (lf 9298113889528636407886) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057749) (lf 122608834707526) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 1098959680724140052) (lf 1056891) (lf 1056891))) (node (node (lf 270359) (lf 83570400133144) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 74773166686216) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 6051198663690790535176) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 8707908128071660404772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 9003056040948131495986) (lf 10000375941)) (node (lf 7046897713) (lf 1117010363385823260) (lf 7046897713) (lf 7046897713)) (node (lf 62127843434513) (lf 1004403882979688484) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 9002677717688710758412) (lf 1990771) (lf 1990771))) (node (node (lf 5301723147) (lf 13087146012) (lf 5301723147) (lf 5301723147)) (node (lf 3959873587) (lf 954858786031042606) (lf 3959873587) (lf 3959873587)) (node (lf 16577650899) (lf 127558314950704) (lf 16577650899) (lf 16577650899)) (node (lf 136905775456441) (lf 7453223277486374420500) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893319) (lf 981863889644126224) (lf 10268893319) (lf 10268893319)) (node (lf 105565532897432) (lf 9150566961834990714964) (lf 105565532897432) (lf 105565532897432)) (node (lf 138553499295962) (lf 1044946177043005514) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056439) (lf 8707610890496253411364) (lf 2056439) (lf 2056439))) (node (node (lf 1826971) (lf 819738702581776408) (lf 1826971) (lf 1826971)) (node (lf 13893165191) (lf 738667311078342668) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 7453223270889304653832) (lf 7047274567) (lf 7047274567)) (node (lf 3309873) (lf 7748515307749944885286) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 8707854095871248138296) (lf 13355786375)) (node (lf 26941055131685) (lf 1135002771930857516) (lf 26941055131685) (lf 26941055131685)) (node (lf 133605361361107) (lf 1004423674189283364) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007157) (lf 6789167508031340363788) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 1135007172595253302) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852204053) (lf 8265123229802647207990) (lf 7852204053) (lf 7852204053)) (node (lf 1745049) (lf 1098983324385181746) (lf 1745049) (lf 1745049)) (node (lf 8255135803) (lf 8707628896098669903892) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428896601853558792) (lf 7822284257551779889168) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16845856923) (lf 1117012562409291866) (lf 16845856923) (lf 16845856923)) (node (lf 12987084341976450695200) (lf 990907373118521426) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 1044925280483147812) (lf 8658034785) (lf 8658034785))) (node (node (lf 6510092321) (lf 954846691403137048) (lf 6510092321) (lf 6510092321)) (node (lf 58829979607051) (lf 990868890211549196) (lf 58829979607051) (lf 58829979607051)) (node (lf 16712016101) (lf 8707628889501600137224) (lf 16712016101) (lf 16712016101)) (node (lf 3408193) (lf 1044928579018031146) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10268844169) (lf 3473789) (lf 9003056050843736145988) (lf 10268844169)) (node (lf 91277957943850287122137102) (lf 1116998268757737516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045637) (lf 882796792805621798) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863572) (lf 7231952416195958210572) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1204243) (lf 1008922877850550356) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 9150539929242110165056) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407790235) (lf 909834883244310596) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245805) (lf 7453313349478921994260) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107127819) (lf 8265105194513416765456) (lf 6107127819) (lf 6107127819)) (node (lf 1564847) (lf 1004392885984198664) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 1062977070374420584) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 882795692287361060) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 95660598984732) (lf 1351717) (lf 1351717)) (node (lf 7315628107) (lf 1004400583371014164) (lf 7315628107) (lf 7315628107)) (node (lf 15772246187) (lf 828737103596027912) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 1044936275599491120) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155655) (lf 3490125) (lf 945863679390810160) (lf 155655)) (node (lf 125355399856260) (lf 116553870049308) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436383245) (lf 891794096455729172) (lf 5436383245) (lf 5436383245)) (node (lf 8389500973) (lf 882780299124572168) (lf 8389500973) (lf 8389500973))) (node (node (lf 2885787659) (lf 3408255) (lf 8707854105766852788298) (lf 2885787659)) (node (lf 855780147877691534) (lf 981901273039798316) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262509764628) (lf 1004418176765280294) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147447) (lf 9002839847275296391180) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1008923977362178134) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 9298122889031309770816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1004418178778546244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 8707691946493453205524) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111115) (lf 1008885488885170192) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268019740704) (lf 1004400582565707784) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925315) (lf 1099008066416705644) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 909817290051633188) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3359063) (lf 1062970465587003440) (lf 1089541)) (node (lf 7046832167) (lf 1008919572671741980) (lf 7046832167) (lf 7046832167)) (node (lf 131405532684431) (lf 1098983322371915796) (lf 131405532684431) (lf 131405532684431)) (node (lf 1076488969238724782) (lf 9003074032256896827400) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3020038157) (lf 819744752580083736) (lf 3020038157) (lf 3020038157)) (node (lf 3288702993) (lf 819750797209681966) (lf 3288702993) (lf 3288702993)) (node (lf 134705007206597) (lf 122608700391472) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077753) (lf 9002956940865608237068) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83572884127876) (lf 954842291477118992) (lf 83572884127876) (lf 83572884127876)) (node (lf 466969) (lf 1008919573745631310) (lf 466969) (lf 466969)) (node (lf 8389369941) (lf 1044957722384859206) (lf 8389369941) (lf 8389369941)) (node (lf 1007727) (lf 8707908119275567382548) (lf 1007727) (lf 1007727))) (node (node (lf 188431) (lf 837753097467297816) (lf 188431) (lf 188431)) (node (lf 1026937276495052932) (lf 1044909887320743944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 7231790284410349322248) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 828753594659766310) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 8560172056890246201400) (lf 13221798021)) (node (lf 1400875) (lf 1135030259721961500) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 1004411579561197604) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7718199347) (lf 7231862344203410636812) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 116561319460908) (lf 11745239183) (lf 11745239183)) (node (lf 1089971177395601554) (lf 1008901981559586862) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101255893) (lf 1004403883919212594) (lf 15101255893) (lf 15101255893)) (node (lf 136905641238713) (lf 8707601874500905631764) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 7084333429808762830864) (lf 12282159239) (lf 12282159239)) (node (lf 136352328261784) (lf 1117009263874408532) (lf 136352328261784) (lf 136352328261784)) (node (lf 778331) (lf 1098989367538212938) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 8560054952304818077732) (lf 2023647) (lf 2023647))) (node (node (lf 8191210140627507527822) (lf 8265006119719660945432) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630345) (lf 860285394758287372) (lf 1630345) (lf 1630345)) (node (lf 15638257831) (lf 9002749773083725561864) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 8560199068592405823526) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 8117477227315245695044) (lf 13356032135)) (node (lf 59926403964941) (lf 1116992771199516716) (lf 59926403964941) (lf 59926403964941)) (node (lf 8043744303020015894674) (lf 1062939679261450276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 828739301008605196) (lf 8389566549) (lf 8389566549))) (node (node (lf 82209907356971112272592904) (lf 963877535526600768) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772796967) (lf 8265105217603160948794) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867253227672) (lf 1004413779926663224) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846315739) (lf 81369229557780) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416393367) (lf 7896134284241535614992) (lf 12416393367) (lf 12416393367)) (node (lf 16913006778) (lf 105014367084580) (lf 16913006778) (lf 16913006778)) (node (lf 1153045214564941984) (lf 1098993765584724050) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050873) (lf 8117369123332002562084) (lf 17249050873) (lf 17249050873))) (node (node (lf 15100813457) (lf 963853890657894424) (lf 15100813457) (lf 15100813457)) (node (lf 981897982089117834) (lf 1062972117002059788) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960491) (lf 990866690986606600) (lf 7449960491) (lf 7449960491)) (node (lf 3547567) (lf 8707908131370195288106) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1098986069003108400) (lf 1204357)) (node (lf 127005875364007) (lf 7516553244) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628101) (lf 1004413777510744084) (lf 7315628101) (lf 7315628101)) (node (lf 16913375466) (lf 9002893888271801679880) (lf 16913375466) (lf 16913375466))) (node (node (lf 9597722763) (lf 89619861700624) (lf 1062970465587003472) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1135023662652096556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916693) (lf 1098983323579875366) (lf 14295916693) (lf 14295916693)) (node (lf 16712130803) (lf 8117450174931155845132) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 136350381572208) (lf 12013723795) (lf 12013723795)) (node (lf 466999) (lf 9150593972437638709312) (lf 466999) (lf 466999)) (node (lf 68725987057755) (lf 1044942872669577284) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050861) (lf 8707745989688981749780) (lf 17249050861) (lf 17249050861))) (node (node (lf 10477894764999764770828) (lf 9298275985030361579536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 565315) (lf 882780300131205128) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 630578717843881992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 1044925280483409956) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3539287) (lf 1099008059235991600) (lf 4630618117)) (node (lf 3825606693) (lf 1008922871206674460) (lf 3825606693) (lf 3825606693)) (node (lf 1071978770998018190) (lf 1004393987374891044) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129454063665) (lf 666609713886167052) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79174300680324) (lf 89620399128600) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695672337) (lf 7896071250339426730030) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002017000365523092) (lf 6375997488) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543863466164280) (lf 9003056020057410568204) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 116558232961156) (lf 783705503087034384) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120705081) (lf 8043744303011894837332) (lf 8120705081) (lf 8120705081)) (node (lf 123709890978005) (lf 1099000917913403462) (lf 123709890978005) (lf 123709890978005)) (node (lf 909407) (lf 747687701318516772) (lf 909407) (lf 909407))) (node (node (lf 1319063) (lf 1008889885857513496) (lf 1319063) (lf 1319063)) (node (lf 56630687883271) (lf 1062972116733624328) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906676901) (lf 8707529810309797806088) (lf 15906676901) (lf 15906676901)) (node (lf 3375405) (lf 1044926379994775590) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 990893079265935416) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 864786790262095916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618214931) (lf 105014366961700) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 8560027917512914272268) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222791) (lf 13087146028) (lf 11745222791) (lf 11745222791)) (node (lf 3825623061) (lf 9150449851752004452406) (lf 3825623061) (lf 3825623061)) (node (lf 16711950551) (lf 909832140035276850) (lf 16711950551) (lf 16711950551)) (node (lf 17249018041) (lf 7453232284685629177876) (lf 17249018041) (lf 17249018041))) (node (node (lf 1253401) (lf 9150368766067990708240) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 9150566962934502342742) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827035) (lf 127556167467088) (lf 1827035) (lf 1827035)) (node (lf 1827007) (lf 828752495148138532) (lf 1827007) (lf 1827007))) (node (node (lf 4362346525) (lf 7896134288639582126104) (lf 4362346525) (lf 4362346525)) (node (lf 15637979273) (lf 891789698409218060) (lf 15637979273) (lf 15637979273)) (node (lf 16577781927) (lf 7231871349203642138632) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 1098969576328790054) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1677860873) (lf 3539321) (lf 1062957271447371844) (lf 1677860873)) (node (lf 59926403915789) (lf 1116994970222805036) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1099000915631702052) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 990868890009862156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88520417976457) (lf 1116999922857476160) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855654) (lf 7896134310629814681664) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357895706) (lf 990896933730746424) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 1062930883168043028) (lf 2072701) (lf 2072701))) (node (node (lf 12416393365) (lf 9150512881256066826256) (lf 12416393365) (lf 12416393365)) (node (lf 532543) (lf 107764958093380) (lf 532543) (lf 532543)) (node (lf 843843) (lf 1062970471157170268) (lf 843843) (lf 843843)) (node (lf 17249018049) (lf 7453313358275015016484) (lf 17249018049) (lf 17249018049))) (node (node (lf 319523) (lf 981868289167409176) (lf 319523) (lf 319523)) (node (lf 5436432453) (lf 738671709124853780) (lf 5436432453) (lf 5436432453)) (node (lf 16846266603) (lf 7231925392399170682888) (lf 16846266603) (lf 16846266603)) (node (lf 3293509) (lf 990889780730806320) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 115454224498736) (lf 1204359)) (node (lf 1035927981061849222) (lf 95665028186140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285802479628) (lf 1004418175557320724) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7584211023) (lf 990866690986868744) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 864780748316999696) (lf 9003002015344788996178) (lf 11476787339)) (node (lf 62125695688749) (lf 119854284357676) (lf 62125695688749) (lf 62125695688749)) (node (lf 117112149942421) (lf 882798991828877354) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 909804095912099852) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 6420151563962208682000) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 8043735292514105196622) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869853) (lf 1099000917779185732) (lf 6241869853) (lf 6241869853)) (node (lf 16980549853) (lf 990873288056635412) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164980977407000588) (lf 954846689523630104) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 1004411577682149384) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 8559919828922833928200) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 8560280132286187012132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 1098976173398556722) (lf 10000343173)) (node (lf 7046897701) (lf 981902372551442460) (lf 7046897701) (lf 7046897701)) (node (lf 5436465169) (lf 860285396368900132) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 8117234002149041668108) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1171471) (lf 116553869975580) (lf 1171471) (lf 1171471)) (node (lf 62126769446929) (lf 927837188266770478) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104422856248672278) (lf 120952655151152) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130805) (lf 738671705970737172) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838675991) (lf 927820693310373904) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184567) (lf 9298122900026426048596) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135030266232520916) (lf 990902981514461258) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105583) (lf 7453232293481722200100) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 783709905562746904) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 666609717040283660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041038983332) (lf 738665108900970504) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522861) (lf 9002812839971183280166) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9597689991) (lf 3441009) (lf 8117513249515194957880) (lf 9597689991)) (node (lf 1053937981793255562) (lf 1008901980485435436) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020455122562727954) (lf 1004418176631062564) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 8560036924712169029644) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 1008906383028650038) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852154901) (lf 8043744286519220420662) (lf 7852154901) (lf 7852154901)) (node (lf 1843413) (lf 1044940128856637490) (lf 1843413) (lf 1843413)) (node (lf 8389615707) (lf 9002758786880050085908) (lf 8389615707) (lf 8389615707))) (node (node (lf 84626873552489231146975240) (lf 819734304535265296) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16845856947) (lf 1117010363386036310) (lf 16845856947) (lf 16845856947)) (node (lf 70925010313297) (lf 129757338239056) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658067553) (lf 90165322580004) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830169) (lf 7896161310237346398232) (lf 6509830169) (lf 6509830169)) (node (lf 6107553867) (lf 122604942393356) (lf 6107553867) (lf 6107553867)) (node (lf 8121098345) (lf 8707610875103090622472) (lf 8121098345) (lf 8121098345)) (node (lf 3440955) (lf 828755793683021866) (lf 3440955) (lf 3440955)))) (node (node (node (lf 84122371432581) (lf 3391869) (lf 8707854102468317904964) (lf 84122371432581)) (node (lf 26941189316623) (lf 981890277923356716) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135158341) (lf 1004400584578973734) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 8560090967907697573900) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87970662170764) (lf 981901273039798307) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107957911) (lf 8043735284817523802176) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 1099000916973879352) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227553884) (lf 801722102901522452) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1269787) (lf 954842293356625936) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 666607518017028104) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1099000919389798492) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 8707691955289546227748) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 9298167903037351002136) (lf 1368227) (lf 1368227)) (node (lf 6241738821) (lf 81370236190740) (lf 6241738821) (lf 6241738821)) (node (lf 16040943787) (lf 9002812823478508863496) (lf 16040943787) (lf 16040943787)) (node (lf 3227975) (lf 882806686598234160) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335435) (lf 3227987) (lf 134148203872304) (lf 1335435)) (node (lf 2617548809) (lf 954868679756480540) (lf 2617548809) (lf 2617548809)) (node (lf 100949364644900102929465358) (lf 1044916484390510612) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 8560280116893024223240) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 89619862257680) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622097) (lf 1135030259721961516) (lf 35737416622097) (lf 35737416622097)) (node (lf 14832803989) (lf 122607492284464) (lf 14832803989) (lf 14832803989)) (node (lf 16577650871) (lf 990868890010124300) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 8264825971336519286800) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 8043744299713359953998) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767837) (lf 1004418178912763974) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 8117513229723985657876) (lf 1056887) (lf 1056887))) (node (node (lf 778273) (lf 1116976278524887064) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 945860934235734024) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 6124985639985762959368) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 9003056033251550101540) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 9003074055346641010738) (lf 11074117765)) (node (lf 7046832137) (lf 1008926169741606940) (lf 7046832137) (lf 7046832137)) (node (lf 7584096337) (lf 882810541331480612) (lf 7584096337) (lf 7584096337)) (node (lf 8255348851) (lf 6125057699778824273932) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723143) (lf 95668450738220) (lf 5301723143) (lf 5301723143)) (node (lf 102816619585683) (lf 9150539919346505515054) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430134423) (lf 129749620613168) (lf 14430134423) (lf 14430134423)) (node (lf 16712130745) (lf 738671708118220820) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282175639) (lf 1008885487811002384) (lf 12282175639) (lf 12282175639)) (node (lf 136352328261814) (lf 9298140914424935563348) (lf 136352328261814) (lf 136352328261814)) (node (lf 138553297944788) (lf 1044946171204460618) (lf 138553297944788) (lf 138553297944788)) (node (lf 2056431) (lf 9002758795676143108132) (lf 2056431) (lf 2056431))) (node (node (lf 1237135) (lf 9150404799263056248856) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 1004392886252634124) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 738665111048454152) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 8560172046994641551398) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 8707908139066776682552) (lf 11208351879)) (node (lf 26941055131661) (lf 864791188308672556) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410819158163) (lf 1044940127917113380) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528306159701) (lf 8560054939110678544396) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 44531361882121) (lf 864793393975787578) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852040213) (lf 1008906379606097974) (lf 7852040213) (lf 7852040213)) (node (lf 2040033) (lf 1099000916571226162) (lf 2040033) (lf 2040033)) (node (lf 16980599027) (lf 9002776801278559600660) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598984) (lf 7896071233846752313360) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 102816351084699) (lf 1117015860944175200) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095471648) (lf 1004423677276291154) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034753) (lf 1062939679261065252) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805780625) (lf 9150539907251877609496) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385788735498) (lf 1004423672578670604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093924) (lf 801715503818473480) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440961) (lf 1062942977795948586) (lf 3440961) (lf 3440961)))) (node (node (node (lf 684626317392527492) (lf 3506557) (lf 9003074065242245660740) (lf 684626317392527492)) (node (lf 96218744414351) (lf 1135012667535654956) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 1004410480183771174) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498644) (lf 828739302619283468) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3422724115) (lf 116555749425187) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669463) (lf 9298113881832055013440) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675210) (lf 1004413780731969604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599029) (lf 828743700665794580) (lf 16980599029) (lf 16980599029))) (node (node (lf 6107389979) (lf 963849492611383312) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 1004393985495842824) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1099005865245966440) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 7748515306650433257508) (lf 3178761) (lf 3178761))) (node (node (lf 368677) (lf 100059182366748) (lf 368677) (lf 368677)) (node (lf 6241738765) (lf 828743701672427540) (lf 6241738765) (lf 6241738765)) (node (lf 1941613) (lf 8117396129536604045320) (lf 1941613) (lf 1941613)) (node (lf 3162443) (lf 1062950674377408560) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 990899676335603760) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 117653515894812) (lf 125355399856260) (lf 125355399856260)) (node (lf 7315628113) (lf 1004411578487455764) (lf 7315628113) (lf 7315628113)) (node (lf 138554371817700) (lf 7748515291257270468616) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 2885902347) (lf 3506559) (lf 8707908148962381332554) (lf 2885902347)) (node (lf 1071961176664260774) (lf 1008922871206674476) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832804051) (lf 1004423674323501094) (lf 14832804051) (lf 14832804051)) (node (lf 7986896983) (lf 7453367388276404027404) (lf 7986896983) (lf 7986896983))) (node (node (lf 10403094675) (lf 117660831318102) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 8265123235300205346880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 990899676537126980) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 9002839851673342902292) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 9150593946049359642640) (lf 14698373275) (lf 14698373275)) (node (lf 12953526433) (lf 828737104602660872) (lf 12953526433) (lf 12953526433)) (node (lf 1925283) (lf 5460866824533992112136) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 8560199067492894195748) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1098999263142838320) (lf 1409359877)) (node (lf 3825524745) (lf 113257214492700) (lf 3825524745) (lf 3825524745)) (node (lf 1071978770998051014) (lf 1098959680724262932) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695761) (lf 6051198665889813790732) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3020136461) (lf 864780748853870616) (lf 3020136461) (lf 3020136461)) (node (lf 7583703085) (lf 837765195719196718) (lf 7583703085) (lf 7583703085)) (node (lf 121510330671253) (lf 122608834625584) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259515496) (lf 8560280119092047478796) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 954846693886673028) (lf 963849490866077712) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 991289) (lf 9150593980134220103758) (lf 991289) (lf 991289)) (node (lf 6241820701) (lf 1062958370959122502) (lf 6241820701) (lf 6241820701)) (node (lf 1007711) (lf 9003056024455457079316) (lf 1007711) (lf 1007711))) (node (node (lf 778263) (lf 864774695634173976) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 1044957718224109576) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 7453151213295266594824) (lf 15638241445) (lf 15638241445)) (node (lf 3424553) (lf 882796790993518630) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3162467) (lf 8707746009480191049784) (lf 1105927)) (node (lf 32438747504683) (lf 136347495825436) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 909832139095752740) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 7453223273088327909388) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 117658683621420) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376418857106) (lf 1116988373153480750) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1761493) (lf 882810542271004722) (lf 1761493) (lf 1761493)) (node (lf 16712114361) (lf 9002749779680795328532) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429642887) (lf 7822203192758487072784) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 1135023662652325972) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 115455096930384) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 8707628904894762926116) (lf 2023615) (lf 2023615))) (node (node (lf 1318945) (lf 864774698855563288) (lf 1318945) (lf 1318945)) (node (lf 15637995657) (lf 801717705861644300) (lf 15637995657) (lf 15637995657)) (node (lf 16040911047) (lf 747672308155727880) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 8707773021182350671910) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3424633) (lf 8707773037675025088580) (lf 1122313)) (node (lf 26941055082509) (lf 954865381221548076) (lf 26941055082509) (lf 26941055082509)) (node (lf 8929188018558074372242) (lf 1062972118612672548) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389332) (lf 882782497342357516) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82209907429036952849072140) (lf 1008911880586788928) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 1008908578629353530) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 105015709139000) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 945837291111579668) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805780629) (lf 8043708236831480463376) (lf 10805780629) (lf 10805780629)) (node (lf 16913006778) (lf 122606687084582) (lf 16913006778) (lf 16913006778)) (node (lf 843877) (lf 1099000918718709842) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 8560090981101837107236) (lf 17249050849) (lf 17249050849))) (node (node (lf 15101075617) (lf 9150548914451132366872) (lf 15101075617) (lf 15101075617)) (node (lf 1053955576127045770) (lf 1098955282677751820) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255266859) (lf 1044909887320358920) (lf 8255266859) (lf 8255266859)) (node (lf 3178821) (lf 828760191729549360) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 111056043720752) (lf 1335429)) (node (lf 819750800901554310) (lf 136347495268380) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6241689613) (lf 81370236452884) (lf 6241689613) (lf 6241689613)) (node (lf 138554371817700) (lf 909801896888844296) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10403029131) (lf 107212047745040) (lf 1098999263142838352) (lf 10403029131)) (node (lf 3288719405) (lf 1008923970718318636) (lf 3288719405) (lf 3288719405)) (node (lf 121510330785989) (lf 1099000915765919782) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 8560172032700990390284) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 136352529055856) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 1116998268758130752) (lf 3825655833) (lf 3825655833)) (node (lf 53332555816989) (lf 1044957722250641476) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050845) (lf 9002893894868871446548) (lf 17249050845) (lf 17249050845))) (node (node (lf 85837127537679366701088780) (lf 83565836730392) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 581699) (lf 1004410478170505224) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 6789032397843495747592) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 1062939679261327396) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 828760193340211250) (lf 4630683653)) (node (lf 3288637449) (lf 116555749425180) (lf 3288637449) (lf 3288637449)) (node (lf 8781650092016033906830) (lf 105014366699556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184976) (lf 6789068428839538032652) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9664831626) (lf 107212585173016) (lf 9664831626) (lf 9664831626)) (node (lf 4362477585) (lf 8265006131814288850990) (lf 4362477585) (lf 4362477585)) (node (lf 1761367) (lf 14965932080) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259417144) (lf 9003074034455920082956) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 116558434312324) (lf 819734300642869264) (lf 116558434312324) (lf 116558434312324)) (node (lf 66524816023577) (lf 8265105231896812109908) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218715) (lf 111057050402890) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 6567788577942053109796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319055) (lf 83570400264216) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 1098953083654496264) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547845) (lf 9002677715489687502856) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 1062940778772693030) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3211625) (lf 1044936275599687736) (lf 4764852231)) (node (lf 102816082649227) (lf 927837185984806956) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 90166329475108) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 8707601870102859120652) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 136350381572140) (lf 13892706439) (lf 13892706439)) (node (lf 7852204083) (lf 8265069186607118663734) (lf 7852204083) (lf 7852204083)) (node (lf 15101255833) (lf 909824987639660594) (lf 15101255833) (lf 15101255833)) (node (lf 16712016057) (lf 747678907372978196) (lf 16712016057) (lf 16712016057))) (node (node (lf 13745439023113) (lf 9297942718657935556624) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751532957843482) (lf 1008923971792142422) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827031) (lf 127550328922192) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 882795691481890852) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830173) (lf 8265069170114444247064) (lf 6509830173) (lf 6509830173)) (node (lf 1908873) (lf 1004411577950584844) (lf 1908873) (lf 1908873)) (node (lf 15503777959) (lf 7453232278088559411208) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 9002956955159259398182) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 8117513256112264724548) (lf 9739988966106397196292)) (node (lf 11068532859376786292772) (lf 927847081589604396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132995625029) (lf 1004396186532397094) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 1044912086343614476) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 720655664502898824) (lf 954876376337989667) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 8265069192104676802624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 1044957721445335096) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 1098959680723877908) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416458905) (lf 7896161305839299887120) (lf 12416458905) (lf 12416458905)) (node (lf 516155) (lf 122608834625599) (lf 516155) (lf 516155)) (node (lf 843811) (lf 1062970465587028060) (lf 843811) (lf 843811)) (node (lf 17248821441) (lf 828752496758816804) (lf 17248821441) (lf 17248821441))) (node (node (lf 352291) (lf 9298140881439586730008) (lf 352291) (lf 352291)) (node (lf 6241787979) (lf 1004392886789505044) (lf 6241787979) (lf 6241787979)) (node (lf 15906726091) (lf 801715505831755784) (lf 15906726091) (lf 15906726091)) (node (lf 3342661) (lf 1044932977064558640) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 120952453726256) (lf 1335431)) (node (lf 8486322024707295297670) (lf 954863182198259740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 990896931314827284) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1044909887320621064) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 878307490117713936) (lf 9003074085033454960744) (lf 13624270987)) (node (lf 4362477615) (lf 1117012562409111596) (lf 4362477615) (lf 4362477615)) (node (lf 134704470319253) (lf 93464864358442) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 8117477196528920117260) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 6715299469142098378768) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 8265096221399022469198) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 1004413780866187334) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980484317) (lf 1044916484390387732) (lf 16980484317) (lf 16980484317))) (node (node (lf 10478164982626875768844) (lf 981868287690506264) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630403) (lf 909832137216704520) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 8707493781512778776584) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 8707854084876131860516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 9003001997752602951730) (lf 11074084997)) (node (lf 7046733833) (lf 1008923970718318620) (lf 7046733833) (lf 7046733833)) (node (lf 62128917192783) (lf 1004400584444756004) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991730552880) (lf 8559955859918876213260) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3154255887) (lf 116553870237724) (lf 3154255887) (lf 3154255887)) (node (lf 91882494649641645491191824) (lf 7896161322331974303790) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104422856248573974) (lf 122610311200816) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554745) (lf 6789140490831622602772) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 954842291477250064) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297241) (lf 8265123246295321624660) (lf 136901614297241) (lf 136901614297241)) (node (lf 123160135155924) (lf 990902975072010314) (lf 123160135155924) (lf 123160135155924)) (node (lf 2105567) (lf 747687703466000420) (lf 2105567) (lf 2105567))) (node (node (lf 1269903) (lf 7084369463003828371480) (lf 1269903) (lf 1269903)) (node (lf 14430101703) (lf 1004384090159480844) (lf 14430101703) (lf 14430101703)) (node (lf 1892455) (lf 6567779555349635563528) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 8560118003799113007142) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 9002956965054864048184) (lf 10134560903)) (node (lf 1053944578863022218) (lf 95665028186156) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020456222074355730) (lf 990896932388569124) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 8707610877302113878028) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175854093) (lf 100066497790006) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825508373) (lf 8265105215404137693238) (lf 3825508373) (lf 3825508373)) (node (lf 15101239449) (lf 1044957721042681906) (lf 15101239449) (lf 15101239449)) (node (lf 8389615675) (lf 765693303735009300) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330320810210796666888) (lf 9150404794865009737744) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12550758555) (lf 9298276023513268551766) (lf 12550758555) (lf 12550758555)) (node (lf 12987084341976450695248) (lf 134148203995216) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067521) (lf 945846087204601892) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346513) (lf 8043735262827291246616) (lf 4362346513) (lf 4362346513)) (node (lf 5302214667) (lf 945832893937762316) (lf 5302214667) (lf 5302214667)) (node (lf 13282196226605860044900) (lf 9002758780282980319240) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 882798990016774186) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9731907717) (lf 3416479) (lf 9003002007648207601732) (lf 9731907717)) (node (lf 91277957943850287122169894) (lf 1008911876090232876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 46734814781461) (lf 860288695038050342) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513108) (lf 8707664920497642422284) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 87970662170760) (lf 1008922871206674467) (lf 87970662170760) (lf 87970662170760)) (node (lf 135802102669491) (lf 8265096213702441074752) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 891820484734795844) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020088513050675347548) (lf 8560090972305744085012) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3959660571) (lf 9150539902853831098384) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 1004384089891045384) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 1062977068226936936) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 9002839860469435924516) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 1116976278525575192) (lf 1400995) (lf 1400995)) (node (lf 7315480645) (lf 122605479002132) (lf 7315480645) (lf 7315480645)) (node (lf 16846250187) (lf 7231952413996934955016) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 101160438923312) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597579) (lf 3277139) (lf 990907372917112880) (lf 1597579)) (node (lf 7046750245) (lf 105560632983580) (lf 7046750245) (lf 7046750245)) (node (lf 131405532717255) (lf 1044957719029415956) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 8707854069482969071624) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 107212048302096) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 136347495825452) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443416773) (lf 105015708942384) (lf 16443416773) (lf 16443416773)) (node (lf 9150697582724241866934) (lf 1044912086343876620) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704458261) (lf 684626315713904656) (lf 5704458261) (lf 5704458261)) (node (lf 532537) (lf 8265105228598277226574) (lf 532537) (lf 532537)) (node (lf 8389402717) (lf 990900776048754758) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 9002956945263654748180) (lf 1056879) (lf 1056879))) (node (node (lf 221207) (lf 1134990677302804504) (lf 221207) (lf 221207)) (node (lf 11953940565910645915652) (lf 1004418174752014344) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 666607514862911496) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 9003074047650059616292) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 882806687403638840) (lf 13221601413)) (node (lf 7046897673) (lf 1135026961187029020) (lf 7046897673) (lf 7046897673)) (node (lf 6510223377) (lf 882795693293994020) (lf 6510223377) (lf 6510223377)) (node (lf 7852679251) (lf 6272631652368769122316) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 100066497314860) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 8265105211006091182126) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577650887) (lf 129757338239024) (lf 16577650887) (lf 16577650887)) (node (lf 17249018101) (lf 7748371182666264117268) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429659287) (lf 79172353753104) (lf 14429659287) (lf 14429659287)) (node (lf 1116998273120780440) (lf 1008922872280514644) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 138553499295956) (lf 1044957722653294666) (lf 138553499295956) (lf 138553499295956)) (node (lf 2056415) (lf 765702099828031524) (lf 2056415) (lf 2056415))) (node (node (lf 1826967) (lf 7822257240352062128152) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 1004393985764278284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 8117306057544056471560) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 8707745999584586399782) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 9003056044246666379320) (lf 13355835527)) (node (lf 59926672416811) (lf 954863182198259756) (lf 59926672416811) (lf 59926672416811)) (node (lf 133605361377491) (lf 1044925280483532836) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 8707628891700623392780) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44533509398541) (lf 102265521045562) (lf 44533509398541) (lf 44533509398541)) (node (lf 1387172460663029796) (lf 1116992771199991862) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1843353) (lf 882806688410271800) (lf 1843353) (lf 1843353)) (node (lf 16980599019) (lf 801722100888240148) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345582600) (lf 864770300809052176) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227823600260169882) (lf 1135030259722092640) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450596896) (lf 1044950569250971730) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657969249) (lf 1098968476816900132) (lf 8657969249) (lf 8657969249))) (node (node (lf 12953329817) (lf 9298113859841822457880) (lf 12953329817) (lf 12953329817)) (node (lf 129207314800843) (lf 1044912086343999500) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 828737101985349640) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 1098971775351783466) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1138699) (lf 3539325) (lf 8707908146763358076998) (lf 1138699)) (node (lf 131403384971431) (lf 954876376337989676) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 1004411579695415334) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980628) (lf 8117396131735627300876) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5570207763) (lf 116555749425219) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 8043744292016778559552) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 107758515519556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 7748461254658811691028) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627475) (lf 9150548910053085855760) (lf 12550627475) (lf 12550627475)) (node (lf 11806208975238511067168) (lf 860280996443275272) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1990887) (lf 1099005860212703327) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 8117450188125295378468) (lf 3326217) (lf 3326217))) (node (node (lf 303109) (lf 102258474057756) (lf 303109) (lf 303109)) (node (lf 7315480589) (lf 1004403881905946644) (lf 7315480589) (lf 7315480589)) (node (lf 8389533805) (lf 8560117987306438590472) (lf 8389533805) (lf 8389533805)) (node (lf 3195211) (lf 1098979471933243440) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p29656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe6c231435f86ee0d7a10ac1f5042908460fa8210842f07d410b425783ee095a160c1f905810b160fc82c488d70e6c235446587361192107c1f5041d130e2a784c286070de418142c983f20b22161c1f905850b1e0fc82c684b307dc12c43bf872e0efa1f3c39907cd0fa61cc83e888d30e6c23445058a9a1412280c54d0a0113fe2a684fe8a07153428145658a9615928afc39722d50cde19b915ea31b16b4882514f8736453a8a2c1f72289462e2d89110a1af07e486b50c986f2432285ac1f52169207e021881ea31303dc8c3c05d042546160ac9183907a1e36434878c8513083c10a85c90511460614280cd018a01f23cfc79f035145fe017839ea247448c1cf517d89b619ea8bdc5a30bba45e62bf86788f4f21a43d3482b908620aa3e4c8690f9145de02e81c4a2eb01ec8b9c0c51f83077407b4205841e0844004857304093b2e7658fc0a2e31274094516f8b560e928b6c185216d0a0e3a78283038945ae03285cf077d45a606680c900450e7e1c6839ea2bf0de4349813d06053eee2a187630ab53b4615282a712bd119e1cd84669d973b2c76884811f753b2e23c84751d9541be23c906ea1ef1d6c28e9165039e3dfe42281910f371f943cd4f7d83b6457a75fd0f7031d3ae675f8f7d1d7211cc7bf455f8a86157a353c1cf0a3a150c3ad855b0d4e459e41e886790d2219a8b2c543039e14742ad48a986620cb4454516395f22c0c2248b08a12b17142ee50778b6644827e7cf2320ee11dc84a44678cae119a7e0ced51f9e11dc7e051619852359c23b8d149487403477784772041119e08a846691db149c28c8a42916323b419588b0a2bf150c3b1855b21c20e0a8aec3990bf616328adc0450749456608584688033004400c807ca2af45348a85155802a01f28a9c54f0a9613928a8c0590429453e2a6854f08c545362e685c90e9d3e4e1cd810b08cd3afe7c98ebf08de3b027c9c47d08ee3e4a8a5c39b08cd45260fa85c50421451e05b827aa28b17ec04e8256a2871d4433086f285170dec145420783e616c4103513f8c4218742c6438b8ede0e2a89ed13d227e3a341fb8ea8a27f44f489f83f51d2145062ca839ea27f0fec89ece991d2e1034743513b881210141f99064a27344e46ef80dd1cc944e606f80e11b1d44de11e82231ca937566ea8de9044a388289ac7530de544ce7d3822b201144c61bb86490c9a0d7a897c3fd07f241d23f6c8370fd9080601e8200a25b128c895c16d025144a62d487130cf1449e38a9125893619ea891c7ef0f0f1f5c3c35121808a42a2375c57d0afe1baa7eec5cf1fb9447e0908190a23b185c1b982a1016e09e288dc0c501e944663ab8380a22f3d3c3158f7aa22b1b7c3b2874ea2270e5c2a8854f077d1b2e0f290fe8d771aec365874e81f3180c2ff8a9c81e703e40d780f2a22307cc0208204a21f031c078510d822a11aa177c37105dd442e2d390a8a1bf0db486f405f872e017c06883bea2130bcc7ee51078b4e441601e90a8a207024c1f247b791061eda403c83b0f2b21dc3ca47fd8ffa201a36fc6df0dba1632880c1e321ff031407b40b39eaa3ea410e8de2815f02bc00580b2842707d4109508381260f9a7eec1f51fb941b680d83f7201d418e1ba876d066a0e2a74ace9520da43cc8314e959d2a0fe41fb8ea09d2b420c2088e94a1fb08747c74e059c0a38641fb8e0ea1f70dd41c550f98b461b142ee50f78342039a87ac39703c603dc02f80c7077d43ce1ff83f71d1143c630b829b0c6d10ae2a880d1085543be04983e8a1db1b9422d8500a1d743ac836840f1d4143ae20684131d1143a674e908d082241a2873c5a121cb17bc30550e38a86076c86f855d21c31f84420c8431081437e0ed8384a1bb0dc4105861704f6069417850db8db605f41a650d98a9a0ddc374874ea1af195c08a82c4a1ab03140f180eea1a71dcc3f350d18e2e1832867c05700aa002486590cd86ae0712865c0ed0151432634e81490605431e2bd857706a20b1a2c4c5890aee0e92862c6550dd20b1a861c4ed035220c443b879ea18304d434190bf82ba1abc85ec791108621aa85dc4a3025142e60d781ad05161d0c1824983923e24ac08d8eb7025212742468f710a1e148c4c1898b216f1b84280412f8b4e080a094c12f001a04a26cbd0b704d2099c6cb50b79b1209ac6e146c9812202a235cc6b90d921d3a859c399216542d62e282f900c20852859c5fb013a0f9a083c107020a0712858c1f3040110ae311842aa15f0dec14450ad8aa2188c217509f83f2427a83dc5510855214e2d385b120f51fe641b87f88ffb220c42947f190de1ff23b9c7730fe1207e1ca90ac8f5721bc3d547778eee207a427c5bb07651dd63ba884e8fe71dd43f950ad8b5e12ac1d2428586f60a12855c16d024942a60f982068f03042c246812c8c2320fc0a3c8590f01050e0a181470045183630885750c19429e0a28141004504e609d813900453f76032821487070db41c1468182120b1233dc6810aee19ea566c31f064e0c3456649bd937a3f741948311136d3f764de8acd061e27224dec32306160c844de4e599cbe39641368fdc9cbf09a4133825b1cbd42967208f5d04ca3cfa728cf9f1ebe09ac72850a384da09a473950a18c5a18ac82e509f8212193416242bf83ea15fc15f8216a13b00fc1d2509b807604b284cc1db0701) (ReplayFast.packedGroup 6 0x188c9285267850a06f4183525ba1ae496c16152658bf2095a931c191033e0552930c1cf087a484292fc6d50de947b68f68196a4bb0b4c6f5487f814621fa92dc6550a01203620e880d107d496615d90daa4af146c0ea86f2a4ab1efc3c5519d82120b02379d193233a1bca8cfc755233d494e1cd839909fd4946068828aa49f1a2c177524d8856451430c524b802a04928d7d1af031949263b78564a48f1cc439a92458a06490e0db907a90ff05dc36b887f0325490602585bd0ef148fe0369182a47b1e6c379523b836e140a91cc20b061a3e9230cc0d10c3148de01f916e80af015c03e5235a33a464a919c1b701ed460e0e7811d23064592918c795032541b68369002a45f15d42c1867ca45b16c4101522ba162080c005857504a948a60b88344a44f00dc2d690a8a44b20a441e41398272429c1a05223823a063a910c3830326487e3cc87e0a43b05fc0e2521b85fe0b1290cc55f2307460c0af52179cda399c1fa8e68a42b0fe480546518ca21d3a909d213081e0ff48005213a00e0fe480852118a461d542ae4859907e215c0a388390f6e0acc05b861721e2216411580e8869f05dc36b834ea41f17c4129520d83b61d8c2af45579082155a905c55f23060572904c2850516187412b5207832648163ca883b0ab1480e0de8172a4031b6c1ea84eca3ff0e048fed1ab02b947ee3748504a3f31a2c09b84b6a3ef077407751f5827a0c0a8e1c615238547ce01d80aaa3e30e0c8e680e6a3df030c07b47d78bfe1d4c29581790daa0f5437a87d709d947b63cb878d02b121fe37a879b8f3621fa8f5c0c701ed47a60be86db069d479e09e8304a3cb01641094fa184c63e821e3c3c701ed467e8cf855ca3c7171410951e1826a05728efd1af02ad47762d68202a3b7185420e51d9836e03c243ec3c501ed1f5e3eb887ca35b46b431a51d7830e1ba428151d5876e10a231cc11d032118ce31c871f0c65474e0e7855ca39f07348e751c9a39247463f088410abd473e3b08382a39b1e0c3f051cb818a42ba8e4c7630705471e01b90a8a38b201c0c951c3817210728e0c8570c6d46a63b191a8a37f401c2028e6ca37b00cc8ddc093016146e62018e66a36f064c403855ca36b1f8c42e51b383ca15928d8c0a70c0609c2885c037221546be3ca878aa35b469c2af51ab8f221f828d4c32b0fc9469e420885a8c33188c857427b8c3209ea8d2c5c522a1438e07490e30c6d468e3bb87eaa3430fe47bd519f8dea467642f883aa33708ac7ad438b86ea0e2a8ccc7e110823eea8cbc7ed0f45455e020910aa28f3ff47fa84111cc945063bd883880af015402b81c48ef31de43d1512f8b42177288cc1df21f543ce0d48848a1d7028c2ff8753039643a6073863521c71e1442e50dd802601f2867c5a1212942e605c80e8a13300dc8584ed18eaa260e2919192916311d477148a9822a195c1634889813e03ca443cc3b13050a0e1bd8282910b004c867428983ea0a22441c1f522ad220614d90dc8ab71d6c2ad487786da438a43ad0eb21d121c61518ed090df0ffc897486980524502430c8a911610e961cc83a490b30dcc8a3484f86da4462421c1b1217120de1c7884e90670fc487943dd8066432a1c2c36d070909e61b98278849b07bc126439187220f722aec5430ab90ebe1c783ae876b0e3c1da42f186e20bc213dc37304f50bb61b882ec85d70dc4175427786e609da3f2c36d21310e061b6838086ff0db41bf44538726114a1d8c38f07610ece1c783b2889f0e4c22744578726115a228c39308a113b62a284ec883b152420e47a18fca1e823f1c7e50fc51f3e3f287ce8f6b1f943da47a98fca1ea23c2c7e50f0906a642181a88f33210c3cc480590862012407c843101d1f5e42188328f07210c3c1479190861e42003c7d7000d1dfe3eb877e8ef320dc3bc485790b2215a406c85910191ee642c87b88f6721643d9482390d2208a3e0c8690f8120a6434882890bf21dc43a483190ee20c2410c87710411f4e43b87d28f7f21dc3df47af90ee1eba423c883108d1dee441877a905f220c4174825910620923e8c8830fa11f1644187c490a3214442f481790c2205a400c8611001205643888148f4b21bc3d2477190de1dc240cc86f10311cbe444872e909722143974849910e1cba423c8810e5d15c642485708f4b211c2b847a3909615c20d4c7a303511e863d281a88f3b1e840d4477b8f3a06a2003c77b000d1de63bc80068ee31dc400351958086129c8b5434b86de0d2a1a6c36f06990d3e1b7834e896b151c25a44b38a8e12ca25bc547096d11561c98454a327150c2ad45578a86155a2acc5430ab145be1ca916ea2db15348b64fbb83b63eea85bc54d216d0e2e0f3838aa2a307d48a8509d872a42728adc39522b545760fb915ca2b30e6c8ac51098b9e4422100c1f30401437e3b190dea237078c88d51038732440a886c657221943be1cc90eea18b07e486250db86de436a097c1f3025d420e1cc90828b1300fc2c450ed8a9a43b2429c5b310a5464602090b0850f0dec143428d86f60a32101c1f3040510be2a8842e84a307dc128425583ee0952129c1f704a5463e1cc909c89fb153427e516b872a0e921f5c39907d50f961cc83e487c70e641f1468183f21a02214c5510851109e2a88426885b1544216430186f20c02182c37906090c1e1bc830688c7)) (q (ReplayFast.packedGroup 6 0x1aaa286c9970a1a26626dbc1ab23b136866d082d305aa366a6d0cda105ba36da874c351228935f65d9844e97e317bc5f84d778be2182a6b6c5ef07cd353612a857d042534ee2fd83e89a6b08f47af4d0b8b7601341d94bd98b762f62679c2f30429339e17982c499b71a749434cd5807633360968cc7803602c2661c4ef22b1311e1c08c470d551de636391268497073491042498492092c3bc4ca9806602c2634c1030c8a1152631c5a90cfd3176363867c989b1d743558385188f1f8c4364c3d8fc60e1261cc75d070930d624e912a98571c5433d4c258aea160c33b4c1786ee0dd41b14c09801a2fe600d80aa97e31c5c3074beb8bfe43a25ecc04d08320eca149c29305522ac23fcc64b229508165f8837906f64524102434381a602aa102cbf1040a0d0a3d1c7f90f452f1618e832f14b91d1e00490a8840b07d41bc837b04090d0e1a18747178a165c2ca8c3c978b342c2cf8c5c8e8f0d0c3a38bf0977315f43034ba9826a4a0c5d0d0bd02b12e762f79082972f16a43888676906f13bc23147478e8e20da5c8c4a30e2619ea5c5c00902552e0e3038b7f8b0619e23a3cb8b16fe30d45c88c39170631a416a874717d5125e325810b092e452a5c8c37706ea0b3c6158c6896ff0ddc1ba8b7f17220b441658c2b184a1d1c6794b919716336c5c1c37706ea30aa5bfcb8b0cb60b4c16e82d919862fe43a3c37906ea1d1a41bc83717162e445bf8c5d05a633525bfcb8316fe318a5c1cb8b06f20dec1698b82972330f41698cc696ff100c6264837906e2dfc1bc837b171630d45c1c20f00b208dc5c14b8b86ee0de41bd82c3058215fc00a821696ff0ddc1bc8d7d257a335241bc8371a1635dc2018d4c906f2f1441b92af171520de41b92af175120de1fb8b97177220dc2f192af16fd20de1fb8b97106e19145c84b97a55e2e5a5c8c37906f6083c10892af002615f45ce83e909de10345d0483787ee0e345ec81f10ae21fcc60b837906f6083c10892af008e004c2be8b91172e0f9c20b883697b3305c1bc837b0b6e16ec10b805917212f160338c1707a12ee61bb837b0bf6027412c434397e20de41bd83430ae6084239cc5e30f490eee006916a86872fc41dd83430e712ece3bb87f68687136c1bc837509b226f41a18ce68e83152405f81a88e730de41bd916b0012083a1ddcc1706ee1d2c0e0837906f610b41dd915b22d60024005800d008600fc10b857d0afe0f9c164873907e6302462382d119991ce65d98bc505a22ee21ddc3bb0e724b643a081b909121264280473989420eec39c81b1093215945ec83ef07920f2c5cb8d3b038206c407b8ca901c218b4676c98518af10c44b54c1786f20dec2e78065042d2f6669a8c1707e20fcc6b68bd9231a315c1bc837509b2136c16b834319d94b661bc837b07c60f942be8013042d0eee3a581c106f20dec21683b90776085a96bc5ef21dd4b5600980aaa5a700ec8dd52d18b760eba967c4ef21dd4b362d78c72a5971f34964c79102b14b1e24c916ea58b192c33b52c38bde181a960c5a521394ade1bb837b256d0c5653d831514c94afe1bb837b241d4af632682c2a5771b1c19f52b98b4619f295bc09104a14ad62dd804d07694ace25c8f92a33b042c0954c8d8b5e127c6394c778aee003485447478e8e0cf2639c03922d530ae38983648e8f1ce41bc874706ea4adc3684bf1a33a31cc1bc837517e230ac16582d318ee4acc6464bf1a33a31cc1bc8375256a323416a82cf17e231dc95bc16d06754ad68ce8c7306f20dd48c58bf1059a31dc959c6c706794ac601b8206a33b0ddc1bc82c3058246742bb864d001a2fc48548c8d05ba30aa957c37906f64ab602c820e8daf0dbc36b8846a3e31d840eb82b523e14aae0fb81f5050d194632a8650a5531a1415d831105d94a9e36b86f4a0a73bf482982dd1edd4a963368675227d4a8e3418135096d20360ec80b9101a157a379c1870dd2140203ac7550de501c603a8071004547368e68384a493079c92452a18d360c1a94fc68b026e0bc2425c1350d0612d23e9c7d310954a76198928aa53740a4710822f1f354a661198f5aa52f08f49055295a52a08ec1168f9aa52b3d7411a9028a51737fc9458f73045e3fea945c23d046e3d326ffcddf1bfe08c46dc47cf8f9e211207cd28b01f22a628e2c1cf02f2143c8e29192a10b0c748425293a52609b41358f5aa52739bc1348e4ca5234a4473282691c854a46136826b1e994a3e74182671ee94a367cd902904ce3aaa945c0f90c0a2d7a944c6010df14a1e0a484c28a1b14344cf528583aa0572941c6830d5542160999272a0cb44f4437906508224212089c113021e0712940c13524e549fe30185ff154549f61358f96a4f704c40ae52798a3e148428c8a32a4ef291c0538a9ea4eb282c1538a40a4e71d6c905c1d52415486e004801301610afe15f921aa4db49b45ae4987930e2d744c484391655261e4c3844308762c9a4c3c987086e25b2938c62301a210b2617c261185d493e09b924ea4df02442f88254a4db10c4595526ba4d6261c21e8988a4d710fc2208b5ca4d3193433e511d83ae44743b087b70fb20e128a0c0a3039610fc308d2110c22039a3cec033015103662a181352282157a06bc17706de072c06c818d01ae036c3ce878d02a903663cb87930f1a1dec06c8154a4b7496c0c082c0a4a3) (ReplayFast.packedGroup 6 0xeca05dc3b525f202ea1dac0bb093a0ed236cc03522aa04aa321c54b0a9a12a498145e58be2095a2f0c5bd0b7616fe616915f188916660ed876323320e122aac54b0a9a129498143b5817630341da849925b60ffc61143b587f2300a05dc3b50175142620c80dd12c90ed61da83fd081234c2276c78902b913ae96487c28963153c2a885bd0b7631f48af8cf8889b08c465243d98a9e1544647915f1a590ed61ec8d3909420ed21eccd3907b20ed420dc04322dd0f661ff8d7087af153c2a885bd0b76321c8af8d20876b0fe468443ad8be218221d5d1a70c6903661188bf6817730341fe8c1a811313a4634408382120b1a028c54d0aa2440a027c971009e126c6b592f51a1e0fd497b404f809e343c4b88051103e307a028c04f1a1e25c4284814d0a96153c96684e5174e1b1c0a98cee809f25c49758d610a961534027846f260635aa027c97100a2013c0178031133a307a028c9710b1e16646bd871325de19fa027c97125d63584284814d0a96153c27286c719de013c07d80ff183e04ac01a8cd7174d013e1cf87e707b2113469289710a96153c284814d09ca1b1c40c92eb1ac20e4c2a68551009e2c5447a8b2d08aa02ec1d586430ee2020c028897125d635842a6854f165a12c428481350aa22c540ea8b710a821e84408808901b21c7c1eb841c8113106c2aa872e810714242a6854f165a04d40ea8b710e6e06cc2a080510f4221147dd90fb15e901462a68551010602244cb8be0809f0e7c3f3844d1a4a25c49758d61009e014427592f687531bb429a405187b2014420c8d5080a314240ea88190ee625c49758d6107262dc42a08d3f260a326c0f780bb0752114c2b583b5075a190c02890c2875b153c2878a2887530e4c22583a8809f0e7c3f383d9089a34944b892eb1ac20e4c2a6855111de3544027877100fe0fb41f28d3e809f25c49758d610aa2153c58984b10896142409a88ef03aa0e4c5b88541009e0eb43d285df0b7e1e840d48845106a13b427485e11ad6464c6bd87550e222c6a276c6d916e2150469f84ed260a155464d85e5109116fe2a6855109d64bc21d9c0530b7e0eca226c9710a96153c284814d09ca1b1c677855122be0f146448227174d0f664b8854b0a9e14240a684e50d8e33bc9758d61072606fc3a2854d0aa22cdc5978b1711ee113422583a91a4a457c182830f15a10ea62a6855107560ea43b887a500fe0f642ef83eb1a7d25c62a5854d25ea343c9798d3f07ea35ac29b92f51a1e4bcc69f83f917c24bec6bd8d81261e25c460f530fa5ea343c9798d3f07ea12746b552f59aa24c3c5f083f308164bd2987c54d0aa2440c69f83ef1ad6259e24c92f892cb153c2a6855112ca11244b35301a2ce1aba97ec49d0a694bd69808d3ea5db0cc486052e98aea095a889c05b2225448e2bb83ba8a1335448918d3f07e2142266bc23313392ee62b98bb892e30b7497e45098a12153c2a689711ac20e6c88692e925d6335a4b8cd7b12e24b6c6b54971a5da36048918d3f09d211c44b852ed9af64bb497a8d6aa5db152c2a692eca5eb448c69f84e912e211cc23792f5183d25c68918d3f0386152c0d9854d0aa22cdc58a8d51083210e4692887d12e1142626d8508a61b1c44983c49b260d4c2e2d59194a6131c5c29d51238a9a1544891910317c14c1e2a5854d0a694c162a68551013a17ec1f553038e2a14e2891d12326034b7c6bd51238822343c891849925fd448e2098d6a93a71c5429d45098a9a14242a589d30dda14ea630c0ff2246048a4e9c50913a635ec98092fb18c14c0697c850899af335c60f82d51b014bfe2a6855107ca0f8c005857522d54bee97983f71a7d02f621e89d0817702ec05e877093df219c35749d38a9a154496f8d3f25f627bc1ea89d2a5f71c5c2844c618932343a4ced18b18c114362d891048a1335ac2a5854d0a12143239fc35106c9142639f87370a1231844ce91dd0e3126762848c611ad61c4c2d88d7b220a104c5f04997a20634fa284cd6b132e1c4c6bd899d0a11265e4cb8c1f05ba360265dc54f0a9a4b9a4cec54b0a9e1b1c272849f081a343a4cbd0bb133a31846c0899717c200ec092810905a6335a4cbc99d18c235ac2a58cbb25f6143c4cb89aca5f715344cb89aa9977265c4c749f586a20d8a4cec73f0e6e4b848c58718932f099c65d45098a12265c6c08cef05b64bec60f49979ad6152c4cb850b0a2627d24cbcd6b0a9615344f5851f13dd1436286899713d6148c4f749978a1e145c4fa45099ad614242a5854d0a1a267463085b1220a2f840c58996933b2674677450999de35ac2848c61133b0b5c4cbd0bb183d142667787370a9606cc2a685b1220a2f8485d8c1f031626644cb8509132a19c44ce832321f6264a97ed18d18c14bee39f87370cb61c6416c92e118c14be62a6854b0a6d4bde9798d3ea5eb207c68752f38a9a154488192df17c210446bd52f187c634fa8e0d1c107091f4e8d386368db71b6c3e99258a38347043ef52ef8b06183a972d2e517c14bb63888534a5d3153c2a692e8a5d7192c8a752e982161192973c39b22194b968ee8bbd04622f0a5e7cbcf22be2efa971c49d25b54b862d69110a5bf15342a892dd8bde0f8a96dc54b0a9a1c5c29a52178eaa1be2909d213242d4b6628f86ab22ce464a910c1df067243ea2adc5430a36197c2ad91d9a2ce))) (q (q (ReplayFast.packedGroup 6 0xfd464092df2206322c2098bbe800f001c24c8c8719060fbc6408051177e4b7c2058c8a800f12c464280fd02f602042a685510a1232345be8c83004e4bfc6408419000e2c542c884e919164b6c6434007809a0e3c024854f0a9a154420c88ef16262c54685844b0ff61fcc00383db0ae114262588c8502f602041c780490aa2323c2c9863f19064bfc640841911de0f2c5be85091a16177c3d14509804e020402684b1190a18fc2c980fd02f60e3c024854d0aa223bc6858b150ff61fcc003857100fe0f6c1f58c808963153c2a6839b221a31d428492eb096114262a7854d0736443463a848b09630b5464740fd8a9e153407f80fd190a4b9c63a43d7805e00c441a8c2c842f01641798cf30afe0b0c0a7c2f30e9a070c0a7417b88da05ec10b83d705ae142467084ab0961142623692eb08fa11dc6ae877919d512c611b8b8e8957152c2a786c702e213921ebc21702f60f5c16e8d1487af085c0bd81170a9e15342409161073644341eb421782f6085c25584b11882120463644b188da045c2a7854d0a12120425891608a1311b42a7854d1a0a12c62328c77229d12ae10b846d25d648b462a421782f611dc23984791882345468492b10ef2085a1ddc5b118b9085e5c7823f19c105ee0bd846d0aee453c2d792f9095505ee2368c7308da02042a7854d02f6085c84e84b107761192258c4b1173e11e42aa8bb0896311b497f81c3036608dc5de8c4b18aa03c42848c50842f085c258847318aa08dc5cf44b198b608dc5d144ab895635d423c8d5c895711fc2398d66842f0e54236854f0a9a4434975821708fe0f6663683d785a2337210bcc5b1aea0b4c669417b88da456a0a8c54f0aa216fa040c151010208f45ca41518a9e1544653915f18e102061e28ca701024ac41188c44829f0d441444081878a05446228c7f07b2053c2bf85d10102054462282dd07b1020606c82d305b2020467182f30d0105460a78573238d053e2e89113029e020410b8ce302a2311441a92b105b60f620a8c14f0102085c671911318fe17440bd82d90176036460683d8829f444c63f8059037e1d1415c814f060608520a7d11318fe47940a78151188a4ac416a83d882a30b440a7c749038617448578d1b19364c1469483f11a2d01262e885b70b7a16ec0248b952226053c41a80d90bc20f5c040815105a6338c5db83d887af17442db85bd0b7601245ca9113029e036410b8ce31aa2332c25183d8842f444c692414f8b7a16ec0248b950b6e31fc0bd85e1238e4ac42bb83d905b60b54671814f010105ee16882d70102348467141518ba20b2c1668d3e829f1d240e18c7f05e60b14161801506a242bc10b4119895604aa024c5bb0b7a17446b08d7b07b2012405d883501b22f3c2f0816d00760b4c38f8080809316ec2de8d7b07b22dbc25880290ace15ac2a5854d09020b541cf87e70fde1fac40c878710a2020465d8cf9009203fc09184550ba6199c37685170a760f5a024c5bd0b7635ec1ec82d5010232ec67c8b6f096200a42b38481073e1f9c40c856b023211540a885bb0b7a2dbc2588d7b07b2120416e85e1023201245b3814f0a8216e42b580290ace0e7c3f3881905aa020465d8cf908a612dc41687a10ada15bc0bd80690ee102062a785511a1d01260148567073e1f9c2dd85bd0ada15bc0248771010208045e74d7b846e48b42f04d6ba13e31d26b0c5bb0b7a08fc6714b6f8b7616f41e08b6f19c635441ec849f0b5e332c16b915b0bc1332e2dd85bd0ba202ec41a80d9179e17841658be1199535462e882d905b634fa5b7cb6f078216ec2de8d6107b2127c36385af0cfa193466582d11aa1358616e8d51a0ee17825b7c5d101b212848954b678a9e15445b7915f16cd34fe41a85e09a4b31fc690c05919e53476338836a9a1f332c8af8c7499f3153c2a88c8522be3472606cc0d179d2e562a78551172a457c5be4ce38a9e1544671915f18f1326e64d8b9107b220d467c883507b2343c6164cf98a9e15448af8cf91889343e1698c7499f30b4c6654bcf8a9e15445e74c9b81b205b464d4cef843e08dc5be4c9b81b2042464d8cd78076049264dc0bb25c9308e2c185770c1d17862a785510bc1307e08490aa9837024412a4c0d8212128c84d4be18212426a5dbc6c7176d2f0e118823717012e4606c8b9109c642ea5c8cb9101b12ede0b684a322a52e9e24f923681b3013c41a80d917dd25c62a6855101260faa41ac99d12e220d48c68c22906b267441a8ba7180520d64b38834974f26742a889710a9a440c1fb8c0c96e3152c2a693089637127429b499d906a152c2a68537093a20d24b8c83501762edc24e912b12e1265e084812c92e32f24027823b17851ce60f785910e7120d68c8883492cb056447bd1ab070120d641a80bb0a9a15445db8c231836440c1fd8c0c906b02ec970918d176d0f9624592ea817702ec96f80bb07ca20d44b28971093223da4b8d2ff11ed25961f288350826306a47bc411180520d61f280bb106a10442058d009093198c5a343e58176308c1f28c670a9a15441f18575222120d625092fe87cb02ec0278849106a308c2a68551046e08d45d68cf1006a05a41f288f58036049241ac83517ee02ec41a854d0aa20f8c2ba8413082232dc8ca8ca490934b7c05d48358462013a397c49d25f11c7e0848124876b16cc8ad43b38832) (ReplayFast.packedGroup 6 0x2401b8d1b1c4134862b9873d175a33cc1af4d1b84460b547e88cf32071323e6479099047608f47004c85990a345e0de80ee9a1f44046694d0b818e1892682cfbb0fcb43843f24cf98ec647443f24cef8a661c62675c20101e5338e0f190fa99bb0ac453d4cd3a3d61892665ca8d0cc22a2a5fccbf9024932be0e491ec994f329c150829f1265329e52682b51259328615985d51281323e2b985b10b4e46448588009006e323a64dc23d1ba9323e11e8e251b5a375416a8cf31be5322e980855e9913047c5024c878566248a642c5750ae61d2c6db80ef0b7a03143124c838d0a1aba640c1870a0931fe21c8a8298fb0acc158893298f33f4c1118e2298ef0acc4a14c758bfe29f2638c62f0d5e31be433885498cf03141424c5d907e215c3174c1f853a295a606c62d1f1d2f3e201840b1c892f0e4fd829f14012efe1e585b4977b13645444bad8aea15cc5d64bb7855e29e25d6c27f0426004c12a42c98aee15cc1798cf3002a0b225cfc1d524312e562f983e88ab71d442ad480d8872203215fc061057d2e46949928c97131d4c94449938eaa495a441d2af11051e8614c89928a1f17043d0444b8a1e112a5c2c59522fd1d061b9874096fb0ad488e417d82fa4802042c265010916de34e85b696df12349594b67839e4842434c38d10d11f963b187e4933b045c4ce4007800e322258ac1ab036e03d24e9c0df01c23622460c297051e23024c9c28f111925c601f91ba91df16cc882424da51608b411d8dc0810b02142f1824c910b13bc1f440558122015402c88852412094243bc03502d604aa41cc5c10b861d3a416c68505dd1fa6048808d215d1e8e16b82db1b891e862f585a10b191e1e03386d10b621dd6945874d847208fc94c46818d020b4416e90348d033c6c1698ef48bc3178481d82dd1ded178616982d11e4d174e8a68215027645da2dfc651058d16f62a880c7038916e60e981588b6f122c94345918a86151c5a8456f8ade048408d89c28adf264c08f8a1c85c30aec170456d9e2a15ae7c582dd211d155630d858c8a731d8c43b45358122095a284c7350e7a1c62274c1770eb6073c2879193107a20e441d88670fa21e5435890db05aa0642258c76d244111360f280f4889705e41eb43e5839e06421ebc1cf032507be891846482f70b7416a8c36829f219c3554123856603a207ec64d0cf100ae01580fd20ee4ac45c7823d194903f601581c3036603f40f7817b0246053c646849f01e22f0c1f28bbd18a22dec06e8924829f113462041238056053c6208231046e048c5c7414f805603f40f7800700a2323424f92370896053c1eb84b118960fc462844b1846e0b445c243d798ce08dc5d641ef8ba203645db844a8247323465240fd846a08fc6208c8d16f500ae258823b047e07bc258823507ae03f42ca85d1177a02ec015817b01fe0e7c3f7878707ca0c9409143e58a9615344e983e4896317442258bb701b205ec0178595073e1fbc3c383d701fe1b1c2588345029a048c0b880fd224e13a2258c00708961b1c0a791270ba22edc06c802f0b2a05ec1cf87ef0f0e1f9c1eb80ff01fa1424199922d0962001c040838f0092070c0d9854d0aa22ef461b8c3318b608f40f8864507fa2dec3d28c4b00b2177c07a83eb001601f2284c6c7224e17445db80d9068205340b8812309d32f0c91683e5977a062c62d414f8c9a0bcc16282c3002a053a07ec0fd07af0f941eb823d173e4ac41188c5487af0f9465940fd8ba203f428683d701b22e445db84a318ce33c41658be119b10f5e28680fd09d20f5c63344e98a1a13a4284930d18b514262a692d707ea312a274cbc3046a08c46508007042e12c21ebc231197d03f628685d107ae2edc06c802f010216540bd839f0fde1e1c3f3881901fe1b1c04f8007071e012489380fd024605341a082f30962316c61b808903e2191462587a50bbe25c2258c23105a2327207ec02f0b2a0e7c3f48775023612c431380fc896301242a5854d0bae12c42558b3909b627b2258c9f109b62cfa255c75b23890f5e2258235047e08ec1eb444b994208f41188b89256230ea1edcb19167e10e44ba43d7986607be9588b8081fb18a465740078ba2001c05d883501b22efc616803b01fa323c16982d918ea307c63c40fd837e1d145db8c79060a0b2c6b540078a1207bc64780070c7603f4350867d0b6230b416b8c79095633ba07ec17b09d2001c0f78c8f0a1212c4642854f0a9a03f4599844b167503f60df87450d8e31e4182830d09c626e2003c17b000e31f42e883d70b2a0e7c3f3881901fa12c464284550a121fbc3c3854b0a9a13a4091851507b614e464344e983de323c284814d22a61b1c1928c7887b705ec0038c7d0ba20f5c2ca839f0fce206407e84b1190a11540f78c8f0a2a1c5464341ef82f6001c63e85d107ae16541cf87e7103212c464280fd0c7e115416e83db185a07bc64084e9190e1c5c1fb8c8a87b7001c63e850907b507be0bd8081000e31f42e883d70b2a0e7c3f3838f009215342a8930518de07bc39c87a51916177c2d683eb001642a21edc54b0a9a154429a83db190d14262848c870936323c2aa8c8b05ba47746164555896232140bd800718fa17441eb8595073e1f9c2848c870936323c31f855507ee32022aac081071e012498292df18de1ce46454509800e31f42a6855107b7)) (q (ReplayFast.packedGroup 6 0x15cc8f648498cc221228f6d191216208044a580090c460efc26884c709a60a944c4891f12ea047c33191c59e5209ac71d4853836e214c14251a7830e0da24a5c2a5051e252a8ccc353058d0a465858291158945863e087969b0307546c042938526257c148894a9b031a14099875b1b01453e151828f1561443615380849b03157c41e8c8b8f1a1f244338c8a80c7188c3a58749077e017c0098062991720b40ac82d50d55274e64589d29a7f0aec4164c8b8c5a18ac79249d39e3218a478b47ab823e198c79386291e51037e08f866305c5021606f808513a61cd43d5838b21f6338c54c81df127e26bc14c8a570c462a0c21c83251edd1eae3d583cf0e6a1eac53c82af127e322c54f8d3f0eba01ec4d781d307021f743e0878d00ce1cf43a487431ee6089479888831b022efc15c865b05bd322e2ed87350e861b44337836a8f571cd43d58a7921f6338c0ef893f135e01b46dc824d1a7e176c54f47ab8e6a0abc14b893f14ae03146458a9f1a7e4a2c2d187aa9917176c3c3c7350e861e1c12649d393a60f3c04280df13a6453c03d80df010a274c8a7910d19160e1c2bc85750ae601dc03991610c4a479406380f522df0d048b7917781260f14214516f8e961d0c09c8023060e04442de516181be02144e9914f221a322c1c3834122c2319c06280770af21d2c3a4915b2236071404890a6a2c30e1c39e87490e6a1d0c17c828322b701dc86d911aa29f05c449f829914ae188c541910d1916456c02a83cb229d01563a58749006601f402a9180a2b7295c3118a83127e016403e80390066453e2da912724922a6421c8874a21b1b3c67cc3cb2219322e53c82af052e24fc52b922900f6188c5418c8b14f1274e04280df19f20e1c687893f015e274c72480db1b7943863ad81d50abd35ae10a800925a9346e2668a9099f3021467c833d94f20a5c52b82af127e0314184874b0e922a7c1a2833d1ad61d740ee813d013e07140ba8a0d06c607340c38381152a1f843cc8515032533e60428a79052e295c157893f018a3f0453c829714ae188c5418c8b861226bc0e984dd153210c467c47ab8f563f044d747ab8eba074c1c087e11082334c54c9193141a141c2918c8a810b037c60683cf01be1eac68d873521f6077c6718c0d0b4a168c2ed8ed321c202147ba4d1b81be1eac6068c7d149a03142ed8d1b1f8242aa870cfbb06523b4a3d5c0df21c230341e787aaa2470acc49e47ab870e343c3d5511784463cf23d5cc0d0f56448a797c2d51e5d1eae2ed8ed30b4a168c042c62b0b1e36f488b8f9100520a6c1118f370cc62eb41cf8f430fce1eac05780851c91448e6e18f8f2246188c496512381c210cc49a511d856624da88cc74b0e7a1d2439a85d322320852496c29b056624b25fcc03b17f1268614d89a09a1f15d42b98d0e80c7018c90490cd0509446600490daa2270be410a510d8d8e16d2870cc7d21c2176c52691750689438606f8c0ca1b7023c0584c0da1b630347cd50db8c5618a47c650c794f60a7c52c4d1b99ba0cc47ba862b1edd334e0f285750ae61b2c669485386ae026490446a386ae095a06fc7350e8616c42d386a310a6346c06f86d121f62a7c0ef89af141a0ca408d905f1e0619848b88c8b8a122a8263cc75b1915037e2d885a7070e464485882010012003401b8c8501be24fc70b8c7900da0ccc4d74d1b90a6346a06fc0df127d430e1c089ef0fb9037e06f80e1015e36526aec73d0e6a3572647c1d319f1214e35185a70b621cd43a188530da2323c87d8ce303be42c476980410566244c491832702363c0a7ddc2b31225323e4298c8f0c561a8c2d38c7d218642c41008a4d008200dc06280ef038e077485583291e06046c5008cf91f75430e2d385b10e861cd43688cdca1570ac44d3508f8e961d2416282c306a604340e24853991e1a8c4295035818e3f027e9c09105093eee0f28a0a9af746142af4d218abe047c8c248538b4e16c48c890b10402002400680371a420e1c4298fba9ac30d8416348538aee16c42d382012162003401b8c850c5616cc429866118ee0d841638d7b082241aa429c5a70b62214c2088eac9a4342c401b820118fa35846904fbb8aee0e1c6428ed3066a0b1463c8df11c460b546d54ed38566250263cc5770ae60854162822318f23b4c16a8fb29af73ab471b82d51ce934868588037001a0024100874318fa0cec6db8c85035a0d8c6908307218e319c526c2b105362932351cc8f0c521a8c6bd4df38d0a1aaa6ebc11b0abe20f441d878d0f2a05640cf818c9af7169c2d887430e6a1b4454f823b047a35ec49f8ce31a3729e48588201006e346a6c0d27b060535ee39a8299055e295c53c8623071643ec5418a9903be1d6c21c89af141a2e7c939811d026a2a242638a908d471a8c6474d5d8cc619845448cef154135461ff841c9067137454c46a38c5216c42d98613232242c41008225047a002400680371aa2357454f8d6b070e321449f829914ae188c5418d7b0d46198c54484d5153220cc4064d7b9b3210447064d6b94f20d14157893f1ac307746424d5d866a346c53c4d518aee15cc10a82c51b3a375c16a8dc89a370abc079893e991f323c68d4d3f865a0cc453c9119135d346e2d38d1b0b62425c82e90b100820b6c7924d298e961d24692c1070249346e2d385b1212e15cc8c890b11e4a) (ReplayFast.packedGroup 6 0x10c45b3455788621572267c231056229dc53e8a4d0c4629bc21b875f0c2617fc28f862f0aae216a0cdc0c719a600cc0ccd177016106560ca8199032d062602a80af043206241348e5f04ce2eb472b4189833608bc10c822d125a188c5db85770e6a1d0c49f8a830a9202e4267838b21f62a640d681df087226bc506811b24c606245508a6306c20c0c0418efc899f066c49f892d0c462a0c1178219046208b45db8a0d18f22a6468d84b106662a7c5318d5d0d0a1ab443187c5253e133c5484d1b976e24fc4968623150631e454c89af0236346c54f8d5d1e921c740ad90bd0d593d260af8d5d8cb6357268dc11b03960cd4531813302aa1e243e2929f1a3531e60e580b90a9210e47a489af09620ccc54f8c7914c53d2608d818914c60cd454f875b173d06260e58371026605543c4878f0f1a1f143bd8147107a0bc4072871d031215720cdc22f045a24b43118bb70e6a0a9c159893518fa066c1c590fb127a077c3af84371f761f3e08d8b9e833731f415382b3126a08bc10c8231045a15dc3e7865b0b463d2425883331da624bc0cd87590d0a0d843548c7710d64a34420893d086e2d9a7a4c65b05660a9c63e822f043208c41168fbb02363ecc49783351da61d640af47cf85660a9c1188219126a31f41168f4909620ccc769892f0eb21a143e7893d251a44d4354528d90c61f1494f84cf12711f3e34287590e7a1cd40e78437251a31dc1b087191262141c95487cf0ab94a363308b6722ce1aa27a4c2b3054e08c410c8c7d045e08b47dd811b1f6624bc19a8f491da61d640af91358cc2198c63b8cef126d3ece0e4811b026605543c4878b0f8a217c175929f05e20b4c15d89390e4624c41b08c77226a141c28b8529127624dc22c86f29be30b446f8419b92621cf43a48735125e0b0c15d8fb3110637c20afc6b110d61e440adc15f0336056a931c1cb0a462d9c403883d1076036c3c6879524c5495e0cf8190a403135433d50618e7a1d2439a87431fa60a0a403c52316ce201c0cb4f4998fa0a9c1598fbb1da624f449a811b0eb210dc5cf4c87845a08bc6fd4c7d854e321a496c139125a24fc14c8a56976f21c463e8bb7127d26f68af805f0509245e48b82ad12891e1e15582ad12b5021612f8f4080ab1e1c02a8085137a0f3c84c8b91047648024dec787079e26f2742c03321f6338c0ef90dd07b926f60428055040226f474282218476088479c4e85975a08ec7a449bd9eea3dcc12f8f41175a089479849578eba456a3c3c055010a1e1c4de491792ae0ca4188891692af255c1878920937b26f42d39060937b26f474290619b2e08e49004e858e6a338c87d81df0e8616c4368925720c22eb43a1873519c643ec0ef86d124ae3a1409c81af0c5242c4005920906c20a944c486611315495e15382a513124286198891ea0c34284741825d1fc13a16742826b20c148069488f74a14309ac12f8e5a937b03cc438478780aa1cd43c38ce3015d25164a28329062226ea4a2cadf061e27da149c29305560ab414a89448c5342848288629209d1e1e02a80850f0e16942d385db1c7e21c48a780c501ee07744de82a723fd26f67ba8f6b08063dba3c3c08500aa0804438914f018a03dc3c38843175a48023c3c0c501ee07743c389bd251547fe151916f8662271a7a3c061042936c611c82211b6138fe15182a7161d018e71f8f4680ab018c1e780549a1715d42b9911b1a1603d28adc1d323fd3e0e04780a899f3024c0564bcf93120aa4587494b9f0609ac7224139854e252a02ac0630af215d42b9805524ae0e1c09c862523ca031c07a803300f601cc5e7916e8b6f16dc1a04139870e15e43a58749018a446c019807b179e0d048ad81c505f233e409c525780aa018c03d8bcf068933e60488c66979f426467c4055810a018c84c8c0d10e2495c4a5805507962f3a02ac3870e961d24019928d10a601540b181c5019202b2946c73d0e921cd44418059066601f292bcf431f3e02443ce4bcf979e3e0c2028e4e9f3f3e3c1358e4880c7021403192571f3d31e63428c78a4af176c2ba857324ae189406380f703c6453e153914ea4af031488080f703ba0d123dac7b510b94846585843115e144360c3835e9f3f3e7c031910d010a15d42b992110c4a453c063838701ed4846880862319a60a8c5788b0b0862495a900d221047a3d267a48f9aa22f01941094dc19b6208946e051138d8e0d127e9c06122253e7e8868c0c80c7443403180849e8f3d1c12e8e4e9e93097c7a24063854e018c2d186cf1296188c7a48f9f054a25ac4c48fd3222e37127cfcdbd04463cda7a4c2a700c6252c31186cf0b4615d45d69211244203844b589891fa63e7c12f8f489fa7198c4ba84d52401018e153894b250e4a3403183a3015a3ae60648fd280c74a3443882a712960e1c2b985b507a21b1c89691271d72018a946c871054e4a1c4a58623070e15cc39e87490e6a1d0c94683a321b602b4141801322254a362da83d10d8e44b4893915f1d7312e42638eb925130a944ba5287972249ee11e8d96a4af36f411e8f8ca443370c6d9c25f1b6538fe135825f1c7d48666d08dc4a4233e3c7a1826b04fe306c7245201886226127a1cf8f04be3d0a886cceb221933be39e873519dd47b606f811f09d52b6609a813315b14766342866323b2157a886d10d010a16cc2d383d10b62)))) (q (q (q (ReplayFast.packedGroup 6 0x343c6858077033134fe5848d3f22011d5e3ab92189a7f031458481e30ae60d9c07a495992aa25640998d3e8de31bc439186aa9e230a944c44ef39de6390c12d8e5a9de7099c12e8f40954b0a3c5628aa5154e28540fe82bb0a423d9276ec11b02b1334e16a82dd1ecd2a763308a9c977f04cc3ac9085250a18b43c8886b19052c266698bbf176e2c2403d89af1bdb0a8c4e34b09976e015439a8b0903ca43442b24b09961229343118bbf19a6019c02a85a10b521cd43a18ded0da2134418482a315062a645488763026a10c49054ded9612334c5268623177e0a8c0338a8315322a7c19587631dba2a440338dec9dbb04d421892729bdb131c544918314192c266698bb700ee05345268623018a2efc02a85750ae61cd453c8af11bda079450f80f50aca183426a84dd210602c475c808f0a5e2be471f801b20c22c2408e91ff024e0f5477d4ded80ce16842d487350e862c2c0ea8ded0da2134426c830916062be409a92850f1a20f49088e569d9b1d5428d91929caf14642ac4ded961605340338e3f23fe1d6c6f68b03026a48449054ded8eb6019c2638af92306287a5dfc2b1176e29343118cd300aa0a9c2d085a90bfa1cd4309874314de01ec8558bbf19ba1b4426e84d1061229dc21b8dec977f0cc42ea85fd0c26357453b84cb086629cc3418bbe9abb10dc3f2c1d50fc9334e5db8cd31cae0a8c6ae8a4d0c462a0c54c80550b5a16842188d289caf2edc6698d5d149a188c90880550b5a1684694cd29047a08c46de4d5d856235726f8c133105935761538bb719a601542d085a90e861cd46ae86d1061229343118a6f0bfa184c53b843709a2138c6f6ca7714e642ac3af813503aa482c11e87e49b4f0cc46474da18a0613f40c0914a9abb2edc6698a4d00aa17f466e8a770baa188c53784370c261f940e78a009a533e341178e16856f1d8c15b4d1b823631e266ac75f0abd329e2f08ec298f307248d7815898eb073c638c521236d307e76e825b1d8d2efe3ac8c70975b14bc2814a75a2be0f42149c293194e24fc60f8a78949b453c5268a79052e295a525c11b032901562bd805491ef214c0e24807807634a23f6c685063a1aba3f2c75f18ba157a3ebc3b70c491eee0e9811b11ee056a317c1110389155e53b829f14a910663ad83d782ba42f4355433d886a2a0a164c1490609066e32f86b083130aec49840558312066c02a81e31a15071e088919880ab066c02a81c704d2397c1338bad0432395a0e3c19b03120b2453c829714ae188c0628a8301e603d403d81c703ca26bc5068a990a421d8c218855d108a1f8c8d442c98336062402a8613149a188c062822d046208bc15880f300f6269c53784330aea03d40e381e5140229dc290875f0aba460c41f8a7110ae0e843178e9510ea17fc1f1853114f90ade3f2855c83ff40e41688f24833701540fe81890aea15cc19e81ff033618942b9836719a507fe39a833d0312078c6718055045e08b404f85750ae61d2c3a482c9153207fc1b08a0d14d6073c63c817707ae1e5c3c682b70c4a031c687803321b607140988163135e046c0aa42b78e6a078c506809f18f20d84535817707ae1e5441d81cf0aea14d467185730c46319c541906121b610c4004855d042a1d6c19a8a9e83ff0cf439a818919c6078c2bb85750ae61d2c39e874903fe189460d80c706d2343c01990db06be071417a908e83ff0b2454c818900aa0cf45508a0d039e1cd40f18ce306fa08bc04f80d30aee163c2b982730c46031415b8a830f7607fc3f683670862201c090811b05a22a244d7839f07420ccc8478dec85930cf40c48055045e08c404f829b08320d8416489fb14aa292c3af81cf087a14840bb91b6859315d439a81e306c214d4671857306ce319c83082c921b600ec2ab875783f636846d782d11be9155e2d1844b9be236aa20cc29b067a015411881890c2610644fd8a5b14aa1d4c2ff9261087a317220cc1e30ae6343c1b3c73503c6338c01980b121b601ec048906123010cf602a822d031207ec39a844b03ca0cf453c829714ae188c0628a0d06ce2a8466985650e2a0f3c5df4367839a079404f85770aea1d2c39e87490eae0e043f08799210614ac0c9819502ea05e40e28a950a0a140c089852d22962a2409f87d6867b112c19e8055046208b40c48575056229343118a6f08320d9c84185570a5e29d41ea904a86cf062402a822d067a08c422582b1149a188c537841918ea414219ec055045e08642ba873d0e921cd4225836714f20a5c52b8623150628341b59083067a1c542978533152a2a2466a83d502423c4c7668da705a6220c1798ef2867b1cf439a87190cde444c0b8833c8faf04744d743678896015410c8231031215d41588a4d0c4629bc20c8a0106ce420c2ab852f0a6629d45388cd507aa0484788455783ca133e39a856486cf2804526862314de07942b98a7d06ce17fc3eb8a75030e41847e54419949a188c2ba862b19a6420c1e283cf20fe1064843444b80aa08b4267844b14f22a6414b81db0ec6295c3118a83070228343f088410aae31e639e87350a0e147438c86751511112e04f85750e7a0ac45268a770c461d7c53784371402073c84185210aba20ec3ca819507ae112c0ba8a750a0614c40908a70899f015411684cf14f22a64550829703b61d8c52b862315060e043f08841141a) (ReplayFast.packedGroup 6 0x1d64159838b06121874311873d0e86132c63b893910d61a0c09a882b096a111c224893b0cb21de428084fd030a0f9a466ced30eb2328488e830904060d041798663023e37cc0af419b833613640cd8c851f1d066e88e8f8f0c463d9c310805503361774466893f00da01541e786cf190e080c6de48cda23a3d0c0ea8cd5107a1e34159875f09a224e409a8c7d023a055c11c8d7a911f18743108055111e0acc46588cd227d223e447888d0b19321688e862303aa3d9c7698d5d107a219c3ad8331098e41fc63bc2b3194224e428dc6830d5d066e0cd911d1f1e3d0c0ea86231ece187431080550e6a1d0c28d84d118ee232c4668a91141a163409a811d0a3a19a489a8d0e98ef188c7b3861d0c420154159888f127222342c681350cd246ba28dcf430c463e3c7b3911d1da61d6c198851b127e48fc506451b856631f408e851d1909066e88e8f8f1e86188c7b3819b09a2146c49f8a91154201b409a8325210d146e3118f670c3a188402a87350e8631dc159851b111e24e4446858d026a46bc363864d21f606b4192811f060642f28d7c75f03aa1cd43a186d1061234820cdd11d1f1e3d0c0ea86231ece3b4c3ad8d5d107a219c198819b0ab62a820cdcc771942066a891c0550c1541fe49f8a9100da4a027b3d07f05663d9a88ecad9135d3e3e8918a989da73b4c54f424d849a08e49454f43a23a2a221a6cf8f1e850b7e15d868505be0d343de819f235d0d3616f87bd0f7e1f44432834d0e361aa28d7c7c510594666152828f1299332e3318ccaa313294452c8a490cc61d6c34286ab10d621048b289fa890b1e3c32d8484a2ef025412a513586121b4288cc505036a130a85ec1d51a1e15640cf8133107642f44fe4f8f84d23e3a85ec79507c93f8e3cd81909f1f3f8c12d8f8e909f0cbc4274a4b814e292a378c6610de142163309084a11f29ec14b8a589ba708c410c8dd2a10f1d549054fc986460ca44d34b098cc22c2272fce5f1f9142163a8851f03aa01d603a872325b13f267c682191f912c263a88b089e7347948c44b098a3e07545844e5f8462089479b4df3847a088c1178f389bb7096c6ed4993814e04746f940639cbe018a2adc1d50ab6197c3918992991f0c84647503597421aaa7ddc0a7023637ca74ec35104a50dc6342854506e1053e3a886610a56181437c814f10f137ce302852b032a1e6c37c4d5d8eb6157a687d1850ab1342e0a4830699a71414243853e991308bc7614c8583aa0d84498817718eb48141f24c57927a0a6452a4b09a46a485a2b5c9410532296206bc07b2069015658480d703be015403d8d0e80ab035c26f856b0e6a2c2406b903900aa077c87d892d18ea188c19985ad0b5217f42bb8c85128a0d84161816d18ae1a02642c73503be43ec2588f110666412c33087510612148c90b82a510f225544338df298eb137c311860d153241fc49f8717141a02bc29080a31d39270614789b481af01542d085a90e6a2c246428ce301ae15ac4d7828f136a27041a0857703c6031484785ab0b5a15ec2bc874b0e7a1d2426c89db1a1e342c03980771106201c75c85e1004608940898eca9383188c4e885a90b42421c4fb89af0c1a0d8438b899b138205dc63a924913e131d6053875b086231d2642c0d70ad626bc56fc2a5123d268615389a095b30a9c7dd4a19826e12d22b5c56b00aa2c240cc8ad88ad70a9c2b549a59d7248222b5c735161228640f18ce301ae01542d685a90aea15cc56c83610e2e15ac03d90350666321431291190a6a319a2b5c9ad131e26943af81cf087a14840bb855d10761e542b583e495b3183402a4a19854e035c58480550e6a3eec0ef90fb0c1a0ccc2d685a10b5215dc1b082c302da334a4a2c2a51315221e08d811f145d1f9676382671c751e3e08d8c8881af01543068b0901ae01540ccc71724910396099878d10ce057411e8c8281af066449687e5033240e43f28623110e066402a85a10b521cd43a180e501ae1b4426884d906122b6462b81d5054a25d408f81590f1a20f42ac85212095035e5848199110e188c3f2814d128a1e3c56f8133130e26242a18a470236035c9318ae906c22d823c7c78f12d625542188d808f1f10fc3ad8d810db62862072c1d5127e298c541907f017204cc1878d81153e1364544811f00da05643c7814701ca028c50647e58c461f9236dc1d50abe20ec3ca811b1af62e7c0cf80db03190dc61b886da926b110c7b347e5910e066402a85a10b5217f439a86130e861f943688309054e0acc497893d126a04cc3af8437252e3572443c199110e24b27d9c43f127d221e02a85a90b422c2484381990c463ecc3f2908503322c2419290390356053402a85ad217a41fc15281fd070e221a85ed0390eb6412c08d83250b5a16845cf80671a511f960cc80550bfa1f92843c7350e86418619a86d09f67066458480550bfa1cd487d90631f66066481c9061210b3c4454f50618332188c02a85ad0b42418483f8c57854a315a83fcc7f127d41863ad83091a52019c5cf811b20972834152892aa07326141528a989f67418c31187e58c263d2415382b30fca24f47b3c43712691f9615382b30baa1f9449e4f49854e3b4a653c23d045e329a69fca5f1b022a1a669c6810c5a17862f08ca7994e334c7ce46818d023e4475e82d51ec5066658481e30aea15cc69f8625018e)) (q (ReplayFast.packedGroup 6 0xccc14d918883530ce44d04075839e01d2041c15d010629320afc177223d020e04184dd02ba42f4041815d21821d7c39a8ce306120cd43e68133104e046c0ea843d1af5055614d8a4e81070574526808302ba44d2041d0c103c60574041857f0b061894063814d00aa1cd40af81550aca03dc0cd853322e21e3c1e789d282ab1cd4860815f02ba020c0aa866d02ba4614413415f82be135486081e302be1cd42b28ce30ef209d20afc15d21821cd43ac8ce3061242f4413882103aa01d20aac15f2179020e02a815d02aa431c041831503520bac2ab8bc306e629f40cd81c90d0a04cc3ac814d02360cfc4328cef0cb640d21b9c15d05d6155c342813309aa07243ac87bf0cbe0dc608e903485d710f46c041a994920a7c52e41558106430402a873519c60c240aa82eb14ca04cc0d48361141e29b40cd81c902360dc4677865b09d60b821b8c1770cfa2a2c2848527223e14bc53441a985d6055402a896515461d4c0d4927f1546283c1b481c9023614ac1b88a9702f23f8c92f43718a5a1bcc2468f2083530bac02a8679154625940a68a8b0cca047c09481a885d7055426a805502aa0bac0cd83610eb2020c0a686130cfa1e3c0948509035214bc3318a5f14ce0dc454242eb82aa015433c84d504eb01544b2814d0f1e04a466581a99e5218ac78d41558a1e1cd48608ce30612020c0ae805502aa296454d8a0f14ca0dcc2a181d50266046c461836114da05dc15d83e522ea196c17087c30f7a06a43e2827505d50f960bb85070a620f94534ca970f261f4492c48c3941e046c54d875f1546148c8ad47cd853629220aac7352182078c6718309010605744618a55141629840e4813302362a341b08a6902ee0aec41687cd0f321e443a0818d02aa2a0404f8067221d2a3604187352182338c4618a0b02362984342813303921d641848a9d206925962f5860891871cd486081e319c60c24461873521821d6467188c58612294a461c9fd177e3604033843701ee031c501450f8e6a430467183090a1e2a6c5458a0f0ebe3dfa287c7590e6a430467183090106053402a867d0f1e04a44b281d5151a143c5028f8f13f9143e39a90c106c20b0c3ac8ce306121cf48ad8f7f0a0e23144618a5f14ce1c6469f82bb0a1e18b477b4965950e282c4b28a609f1f04cc7c74a8da23a2a347bf8a10a23b07542ad80751409020e88e84d502ba020c86391930aad46de0fa81f9060146be8b386aca32705743ac8bc3029a3f24529c11b0b6f14848ad408382ba209c0ae8735218244d43ac8ce300aa1704184911d029a1d0c0e4811b230a196c33c912917520d8452981490b6e171c88b83070106274a8c2c15d0e6a4304671811b039244d43ac80550612461485e819b19de20843308ba9098a294a8c2c11b03921d640ae805500ea20848ad850722eb066c2844a538536294a8adc1c9232620f441d878d0f2a495c0ac40758a46198403a4827853627ea410c29b14b5120e42584831042209a88ec14d02ba015488e91350cfa047c33185c102523c9c3168f1a8b8317042ee4a7d94fa0a7c52d50bd85362952432c7bf218e3f2433e812921791efe528829f14e1066e2f5860a82bf1d7c5268ce30612447489a8663033618b4356815f10ca1efc11780dea26b0a6c52c419b8aa605340cd4f7f83aa046c690851d22ca067c7bf511d853629422aac61f0aa943060ae892ca17b198c7835087863a209283fc4d3135d3e3e3428824994f369c53c4c8786120cbc1c58a78978b0c843ab4a6fa54a33ba4b2c1330d0a0724412475783a61d5a412c11f0cc640d23abc11b12c90c565e28314896b07e41cd86570b190616653875682bb05740c29175176d05760c28bb70e6a29bc0f28c87135e29e40e9832b09ba135426585650d962a7c5448a9100ce1d7409a868302ba1e243c8882510d612d494184490cbe2a542978aa0990f06145db8a6f2156137426586cb19ba019c3ac83310562175453990c103922802537cc8714de2a642638a9109b226bc09a818500aa18842ee8a790ec626bc195834504064a2c033915a93df1a0c09a81d50abe482c41e823d13dd29be0c290ab190e188c1588a7714de07543af8437098e29cc66a883d10ce3e3c26c8a7a9f1f0cc4647c5d50a35321e0c28623190e26bc5418a990862323a690c1d5023a46148b24c8f991e29e2643cd21030a188c85582b114ee29bc538875f086e07542688c8714e534866908185135e2a7c1988a7915323d9e5448a0d0a3a3412690c1850c4642ac1588cdd14ee29bc5388ca1866217540ea843719aa20f443386630d59321e09a83251a41057e08f815e990b07dc0fa8c66911f0154101888f023649d263bc11f0baa1d640afc66302bd23363c789a90242263a0c2c18503c60314310911b06ce03da447c1e3018a019c117823d21aa201c76146b18c9619f20cdc7590baa198c356886b10ca21043c887bf033626b408f86a781be08bc0ad419b99aa45940ea898e830b06140cd84df1f1d066e39a81df21f60ccc18484b10c463d9c0cd84db1e85066e769875b0d4e24fc0cd8a628d4f3b4c1598ca1125e198c34286a718f9066e0ec91d8830b066c26a819b09ba3d0c0cd838b061244747698185127e01b4331811f02b61e2c3c887bf10d6037c11886ad8d621c7435641859e864474769862100aa17741c5888f119a) (ReplayFast.packedGroup 6 0x1874311873d0c262c3c588875115e215240f280c509aa2be426580f523fe197c58190830d064a0c435886310561b5c4258ae1088e32048b1482f81f2208406f8083179e0ca441782a91316074c42787dd10ce223c26a8974911f1d7432f9283099625f2417c0f909aa208406f8b1101062f3c07c8af9105e132c581482f92be07443a886f1826a1a0c194882481f3208406f801916ba2d7c5858751065e074c1c087dd0fb6217c07c88670ea21bc23c9c19b14dd0d9e3418135029f2e8435740df81be006404180550e6a0d9c6428ce30612208445789f713e2266c3c984c5033627945378683029e27e23c9c36701be20844cd89f70e6a338c184808313b6198c09080a70a4e06543cb87c103fa0b8a1b3c0df01060d9c56f42e182ee198c09082e122c206321b3cad901bf006406f882116ba0e2c18486231656243c486808300aa291c0e487bf02360d9c447836103362ba4537927702ee2d14094818d0a4e1e4c417817d16b614bc79082691d81223e523811b00aa00645ae808312ca2d8444784c516aa49dc2958135195d223e5b08b450cca23121b3d1052132435206fc62111b20d9c46c88210032290444b836115ce05dc44f8b4f098e236400c88211482046c00c88210e6a338c184808300aa17040fe888f01bd227e39a8ce30612227a06fcb3f01be49540ad4897803220845208083112e2d7a475c26904ce38e246cc8210c3a020c02a85c1040623641b0819b015e018c5c882570016004c03e927a91b3020c825871d112f1d4444b48c5825219ec76382691e51230e32f899286cf0d9c365489f826a346c04f911a912f19847dd40198106208444b80191bd9225e04180191c7e006441085530c46020c44b806723fe227c1519210908709fc42148bba5224a3a44fc75b173e482c08f81351b4e2be42638b02912f006402a85c1068a080c12640198032188444b836786ce446a44bd1010031219629a911a901b09a412d8eda89d734840cf84ea8db70bcc34044eb823a43da00cc08310423c4441084eb0032188c041873d0e6a184c3ad889710ca247c4dd89d105521a144e390fb0356266c05086db101a12ac41e83d313da20a4282844708be28644f24865810621c40ea88970eb6208404182a51256255418e811b10ca15aa44bc82109d6020c56f808310e2020c02a873521f6210c2e0827f04060ca47798e85253921964aa81330cc2262c1b0892b12b2046c965486182661a1464544eb8106208456f80830c460c2441088650f7e13ac35384c710c12196152896a90c31d6c152897d086227ba275c7bf0eb6047c275904a8f7b35743419300896b12d444e82a911d112d615582ad1129106620c88eb0552227a20cc2ab055a225a00cc08300aa1cd43de8019190a44fc4038ce3061221841a084b508312186153890e900f0a9c15188ea8833020c46181d5072a0e6c06281e31042241c34181352202446c033809f100e106445d865b023632bc28384ac90430a9c041401980aa17044108019176e1cd40fb81f5050a06bc419c34121f520863a187cd003344fc1cb839500320f423e6c1f703ea07e493347bd80aa154c04187350e8620cc3e68c8519c644fc71f839b072e218441088c309ca12d426187bd02622192461c2a7115d2196342875b03aa2092410c2a712011f3602a855301061f3441087bc8f9b020c3df831b0f9920ce02a85530682208625a84e48f9b020c02a86a70f7e1f3456c88ad115e44fa3e6c75b026634843e1cc7d20951efe7a48f108f7b1ef489f82a711b11ef615388d6896b1d0c0a484b519b60e5c89f81f503f20c1a25ac61d0c421d0c1cd84b5227e07d4183471d854e2512353c2a725110556105929e810705542718082862b0d845354083810613640aa415d9ba208bc79b4083810626bc54490c102ba29340ae808314ae055439a8ce306120cd4531820b106604cc08f81d502b21e243c687c5107a0bc438e831482ab055426d86a68f3707341c046a78d4e137c0aa46db83b210e42af46a782aa020c39a8a9f15322a243538a79153e0c8c7b346a78eb6077c87d83090666298c34286630d5621ac4208315a2ca28320aac155010626ba0aac15501062a7a0aac15509aa0c540aa808314f228346438a890eba189629381d30eae0e040cf87e10f32447a18ac31509aa05520c8c1910f36450a2b5c1330d0a40d218ac15507160c240418a0d1512072408e831506c229ac293815f06e71e5c3c687c10d4d0c560aa81e701062a24550865f141a0574496811d00aa1d2c39e87490e6a04a433d8203062a453479c4155810626bc0aa815d06e6423a2abc76306423dfa1b9c08306e62a62287d105215200dc07944eb8a3a456a1b9c1551f921d6c0418373141a0f962908d0486e7294c500414586060c040a28212867f131c5034155810626bc0418a9f0106055454c4339837a03da18acec704323b520d4c34119c505560d4808302a90bae0de80f482ab283439a815519c509d63ad8a52835305742b5815d18ae020c4d7808306521d6c49f8a0d087e1b6a0aac75b118901d63a8807481070574526827509aa057486080830e6a338c0d48309134244d485e882706661f340aa81cf0eb20bac2af4155886e035c0aa42eb8eb220f443385d5190509d613a815d0106137c4d042758e6a43040ae808319c606a418489a1217a))) (q (q (ReplayFast.packedGroup 6 0x369e7d6821b1eb5369610f8fa49b030cac19689dc9ad73a5468bcd170806102c1f88e869abb35746b58403081639ea6b5ce7d082240fa6aed051208e10147414d3f84da3d0200ec623073200740b14d2188020fbc8004c71a14a31c472c82611ce1346e15185d29a2f345c1f9840520cd345e74883ed1d31007600e913e9917397c6454d0f8b42182a682c059162133be28a8521166d29f60ea8a7c95bf11e47454a439c920fb472348b195be22c45214ccb9cde087c7294cc78812103c8014caf995e3bbc23d8ee2995f11fc23e900c852f0a5c1588aba99173d5480c821f1f512ad614b8ab493e70cb44f94c879b4235b400d914b22d92e862e4821093df27bc5364aa995520a5c1588ac487571d7c1d54ac197422b02640c48f0769299e5338a6c98bb1d7c62e855c98fb12248b54c799eea3a0c1308fe098e342941318e588a2f073c08e851698af37a411b8f5c979f3f2c87e8e189787075468749efa36a27ba533d1b514cd2efe2d5819a94ff2a24543843714fd2e866f98dd31b812e4677c8f0708ea3bfa5afc2331b8d2d6e70283ed0806384a59ec3ed1f8d2c462e4821296072c0c240847720ad2c0e824847920812bc65788da51b5211d46d74af195e2120423b8e1a95e3383423c8e0695d300ec248919c95832ba46f38ac11b692ba6574919b1e592ba611b821d1f592b866f382351b692b7e52184790902401256cc00d198d2b0611b821f1b8d2ac66f48db504c63762557d01b04c63f62556c1cf240d2aa6585829b155d186e30d90ef11851b5613f86d49243195c4904aa79f3e09a475082671f3d2a8e7ad8fdb04c640a254ec06301052a5e1f8840320012a363af87d293f31d8430189f894fb1d7c53e4a8b82261192542c00f003a02c253ec43d0c0646b2537cf1d08ea3c2a536c761070929a62908e6c8d4b39bc3528e7294cf1d8431a48b191623b9a52fd1d121bd294e3af91ac87570eac2ac4a4798de18c250cc1db0ec647224fcc63510ba1f8c1c149ef8ec218c24f6c43d24d91f5e2e387d693cb12641da49d18a621c624e0c1d9138121be89e906510de104c20790669383028c63849939cfa036c6fd49839152336a31cc5290c711f2e3a889828f731ee43e5496b8a5614542938b3c92c310d4592495d83b235723dec75b0f79248608a8468923314bc38c432386462584194891886470c84191892092b319843318978929306ac2b24945913a0a7c44a4915928a24544a44945928a0a8414e8b02928b2ab415a8ac0922b257414f897c921f003c00e80aa921b43ec0d68304920f1cf43a19118920316a430343818eba0e0247bc48b0a0123662d583d0918b171c1df48c3818e10a2241c663090522be3ad875d1615227e2198a24912f1d74861482180360b1a3f2c75f22b51e6e0d68d16867306b419c4757826a1d5a2e9d211087a10cc57741cd839a1e6c90f818c82c717cc1f340198e6a020c00c85d30fca2084310887103be43ec199816322a220bc14280c90f3a020c84c80550336018a447c08f011a0712403c17121f51f9602a88210c3a182c00c85d3104201542e0808310e2077c39a90fb04061f9431083331ad6201a3f2c0190ba6208404187bf01061cd443881df21f6015410184db02da05943538663105e018c4b287130fca213e09087c2905f1d2c3a4827f050223da07cc74b0e9203e48bb90cc9043174c09c808286a704441a982c0900f37cc6ea82691b811e4e6ed8dc28ba7015400c807b0b8245cc39a805500f6080c0ee80830e961cf43a48a4d19c60ccc0fe80f7036e174c6f98dc08dab17d412a425f83fa48841118f3b04be3caa32cc2bb249d065e04c81c48033020c00c819713422702275c121133113160d5923286e717cc841419781060a3c0cb4291865242120c8c1c90236064213ad1b711a5065e4108019142a208400c8ac709d6020c02a873504ea2b240cb819b014e0a44671880706120d84553811b098a05dc63c813515810a460e48ab10eba0cbc36a829119de196c262811b17522b020cbc8210032072456384eb01061cd455d811d014e149c3128ab119c60c241b981968c4b1d74197862484eb208400c8ac7010609d432c84d5157509d6410801904ea2b1a36ac32f07c90bae0d682ea8cb31d4446144eb8f2600642758083054a2452275c01909d60a4a28bc51d1a1d13ae00c84eb2332020a275c4eb100e020c00c8361015e03e402a82030332018a241c449090513ae041828f100e006404184d50cb2047c00c808309d619620c8c6d50a2e05e40c8480784ea1e4e147808284eb006413a8821158909d6410801904ea285236bceb304be3b1213ac32904e91966152894689d719ec0948019010601541018663118a307c93787e488331d6c27540f98bea094a06fc4371551006604180df003220846f6401980aa106407c801903ca321406280df0c42020c3a5873d0e921cd43a184d509961b2c07a8565100e01dc058852f227e006c0478eb908ca07148a882ff0e2a196200cc82101be006404182a31615106607c882101be00640418bcf08321b5a25ac82b0fc1106604184b5083201543c98083105e0aa40e9875d12ea132c378897c905f020c02a83290c46257c57c81d1033602942658b03026a20bc13491ec905f257c5788435015e3a8236bcb0b0552261207cc08301be208407c882f0546) (ReplayFast.packedGroup 6 0x15142a385430a0e04ec8b583c109aa128424484c7163e2d2493884090de62b941c88c7d10361fcc7858c05179a0b748c68c428723151c2a18abf17ae49bc64c8247151d0d0e16e8bba82770114021803f0b3e04ec2048bb482770b742048bba81af00c4012859f01ae35bc1c8813b10361fcc7858342872311b423f916b0086308209dc0250b3e31f46b1848922d600fc082c40917c5035e0188499076a13d463240318062101401880d70b3e164c08284751a5631f4014881b17561fcc78583c51a4d041608283ed1a81041620083d31ac635bc68984ef0b0612446bf8c2081af009420083ed21ca434469b4031804a34440188bcb07e6102467d8bf11a0d00c601280310c15022e2a48545011617a41c840318a9215142a185df0bde17c467d8c9501160e443ff8815015e034c01840ab8afa182a012c0250b66167c055813b020a30c42d980d70276041440983f105a60b744b88ccf1816129c5f04813880e32d2082c6270a92150c1e5881316f203840828444902708dc16e8b7505b212848958b86827716ac2d9813a8b4b042409544f5879608dc5d543438782349a09dcc65046232f206bc5ab0b66035c632840b1775041640987731e160f0462140d781ae0e841d182dd176a0b4c0968109178d035e2d58231081632f2055c0250b4a02ac5ef85a50b56102c6bc40ab804a00fc2d985a518be16ac6bc85750b3e15242a285470a8632e431581050156034c222881310320b7460e840707e235a469e84a7259e420c6af80d70c7e115c07d8126820b024c1f88d3c804b15d42cf85490a86009463581051a22102c1f88bcb19f6024c967908321de340c27a813b103620541a18d0d0b4e30fc6138baf08890d0e2cf802518d60414688840b179615d41f88cfb259e340c049908321de13d409d881b102a15242a185d10c4e16d4222803d068504162d081051a19328e0708ca2806300c42224d8398fa02ac23c8d82984f034c0498c27015531ae0128c6b1a1a16846888ee7880e341a6c1c03b180131ae0128d07080e3444082c5ad187e08c465140318c5a328a012c031004a04125b2c4031add04160828403080235ba082c5ad080231641188cb480b713545a440478a92151c2a184d5163d00962028d830062167c2bd85790aea163c2a08ee71dfe11d46958c7d004a00a4017881b0fe63c2c20183ed00b616b46108d2716e62eac6a080470209016e2bd85790aea15045b28b7917da310c624805b020b024c8418023020a31aa77fcd831dce15d477f85ad18a64b3c1f68c489dff141c2ba840307da344a773cbbb0b5a100c5f14d83806217440fd90d10b6935fe24084871ac935ce27783ed1a7900c6018859e9acb15142a38543165a132c59b449189224562661c4911985351616e8bf4808f15242a3804700b60ec46934d2b88ea3512018c03108f611d4201840507da34aa018c58f080a100420183ed006234ac6a2c39f234631f2695c5751a2616845ef8d691a7a4b3c6af4d139ade2f8c6a092cf1ac531f62a285470c7e113a018c03118fa16842d38c6498fb00c462f85ad080635e2635c03321de108404984f521960712613c03b05ba300209dc63f16da15ec2bc85450a8e115c22780fb01fe11b4600803b004602ac093813b02ce16f25f3c09300452ebe3158ca28b3f3b9c61385450a8e2ebc689802f080a100420183ed17ce35cc6c18d450bde4b3c6b280ff08ee11443bb87eb073e167c8c68c6a975f0f241e58baf1afe3b9c6138c7d1aca34ac3fb87771dfe11b41da823718d531f663e85750b56360c205840707e22f9c6b992cf1a8931f678e8be7007e31f278ec40b07e610246c18d451ae617bc2478885001645aa788c5ef11090236046809320f53c2e2a4854725a13c1e8d18eff8a8a151c07f84509a57151c1e583c1175e4ad46954ef3809a0ec2773cee71de63512773cee71a260fc41f78efe9de73c1c7798be69e0f3b9c689840b08123bfe6c1930b1ae53bce0498ef29def128420d4ef39dce344c02180b09dcf10141f68be725a6351276accd5244a12da760c75f0ab93a868e3857323c90ade0ed82b6970716a45c14e998a5e492274ac6690cde1552745c3790d261d3a742c1d100da4bb269dc09d1a7539f634886d09cf70d649324e598ca20b0a329ceb505aa3d2a066c287215e033410a464f8ca6193c3a74e478b8a0852324c6490c8e1d3a615c6c51855064e0e580a1032538fe2d8867e8d1f1b8c1af427b817e09ea346c68f0d1a1632706c32b1c19386e30a843b0c6903a60eb80e89c33075c05c87610c2a10ec87140e9a39a03a2709c2b514d9383603682af250a46ac86f4e07826a1a0c3ae83850fba1e3441488670b72212c23c86aa9be71db46714da78ebe369a6f8c7650e3137b61db92709bb71ca431b4da783b2110c2af4da583fa09c23ddc3210f7508a66d28da7046a08a47964dd98b961d3a6ead2ab004645a402c828a92b708641168fb6851b07d4146438383ae0e0a3c3c13d02e50aa64ad8787056a0aa4544495b92b625d415589368f0f29c43c38af8995f32bc803902709023ba26d2cffb1b4a3d326e9c5ed0c1137461e1842c9b8f091c0fe8f3e94bf076c52f402b8056013a06fc29b01bd0afe08682be98e3018c63848af8eb222ba5d6c6e11759370618e8df085931a741644da98b9e445a546ca8d19a9)) (q (ReplayFast.packedGroup 6 0xedc1d8890708be155202dc005000200c4012859f0a9215142a38543120a2d2458f8903165e016c39e855508b6170428281b70851016e2a38543000a2cbc26c8b5109b6278c2a48b1f000200c483d81af029d001626e84cb0b3e15142a38005169a198c02d441b8ece1242002c4d50002001420d856119f6100469b456187da0fbc683441b800200c40128570800b137c26a84cb000200c4012859f000a14bc2b0841b0ace15c684e83c917be0fcc69e4567800200c40128d0d19f60f0c1f8842712ca34422b0c59f000a00042a38567078215822b3c8c312de110459845618062167c1e185c11ae63432248c52f12922eb220dc40108ea10141f684811a6e2f446058ae91a650ec6213907b09720ef40db80470a090ebe4838426808f1b94373858c8003000401883af1ad2011c2008d0c808f0ebc0238031004a0ec45ef84c7231d0ec60008031075e10246b443af804a0ebc20084070792439468843af8792000468384031ade17bc012860a808f000401285450a8e150c1d7804716920f7c1d8841b0792124468384030c1635ba248c5430a8e2cbc2938a36883700c40128d6908021024686918f17bd0ec61d785450a86151c0238b4907be240c00083990062009426d84d913c62d440a781ab035e43b42aa858d074b0ee4216414f8662151c2a1841b00ce47ac036897a808f137c26e84d5000249241d78031004a167c2a28547008e1d9c1d883a5029e2d345aa8b5707be14942ff86071add053e2a3865f13d2053c58243b18e5606742a38b3315e60ec44ea404789be137426a8001249200c4395819d0e42151c8d9804716662bcc4ea896f065e1abc20d886d01c230f2023c0012366137c26e859f0a8e198c4bf8a3b0a4e011a1d2c47f074a0f246b443af800200c43958549033a151c2a18b1f24922bb41d78b2109be27341d8c32f112d0ebe2a385430a92137458f414f865e053a1d2c48108fe341a0a7c72b033a069c390814e8153031c21640018152167c24880010009011e0d1819d034e151c51d89e7023a028c0c7806d23bd00162a485470a862c7c02384dd0a5e2c4c590865f164500062cf80250062124427783a507920004681840321ce358a000c59f0062124427785c124e200941d283cf079213cc05485450a82151c31f83af00021fec3fb877f0eee31f422b846d08ea11e4001800501f62db45c68c01194601bc0a683b10bb220e42b084e487630f3c5c685dd07621b3c63d822719bd0ec62ee821309c62e2a1d7ccf70ae22e4a000c5490a8e0ebc1d88567000201346958b8c874b17042a485471a46357c1d283cb1a1a166c23a8d2b18fa00042eb43a59abe170469185490a8e0f445d283a5009a31f42ebcbb3076117061e083c507862e946868d5f0ae300a427ac59b1a551246054859f0a8a151c2a18b4900b613743318b4c8153167c05485450a86131c26584d1166e11163318b5888371cac0ce81a70e4242fa1c7c743083e130a1a1c30903e30c748648ada8153009401880a903e2100c1a1860b1af10d0e01280a903e2100c27783430c16358a1a1c1f10b3e166c69584d3079e00a4017917116e907c626581f0824f003c010812683e307c423684ef071e167c012803109de07c41d280a907320d0a1d2d1950792357c23c8c1c86870edc2688031004a167c2a485450a8e34346818cf7079e18fc5c6804d07621fdc3bb8457020633240fc8343098606f42e0842c871f02a41cc8031004a15242a183e7210623c4592800b08820e944b48d0d079e0f0c1a1879b098507c627784cb098e07c21a1c5c30d2a16320f8c4d10a92150c58b80310b3e06740d387211682134c1db89d919b62b443f6831d10d6218c3c887c502b20b5441640a98bee17bc2f980a909de0f7c0f884cb0a92150c2638b1683e307c4205850709961344018859f0a9215040d1819d034e1c842a18b270cbe2ca451284d3139e047491187970f1a219c0ac87ed065e2b3c57783790d3a1da43a741f18062167c6bc8d63079234442cd8d2b00520f3c5d540a98996131c29b40318b3e00c420180a903e20d0c1f8840b19f62f2c04983911a060e3c05743918972121c27788850b06118a1c7c4030c4e034c2a48543071e206c40a8444871f18fc2a2854718fa115c236847901f6426c6004343878202a20f8c0a9078200c42018d07080e00c2054c031080602a47738031015200940f880d7880e102c06b916a83e302a401880250b3e11b4203840b0722035e01f8bda8153167c0188403004a035c67b8499081602a206bc0310c4e0fc42cf84030b2600942a48543071e16ec78587f70fea1dcc3f98777102e213422285d70816034c06b81f1093202a20f8cd0319f62f2c0498d8281af164c24380a919f62f2c27792cf124235942ef8cc90cba07c42b840a9a32a42741da834280b715142a3854300b62cb201cc03d015100c6018803901ad04ee2f7858c807300942cf803908da0ed491b841b18e60d0c248847908fe04ea1a1c343176904ee01c846d004a45ac005841b246e0ed409d859e89232dd411b8bec827713d41f982dd1832304c7888c0a807300942cf813b0722002c01f8043007201141e0849118fa13d416e823716e913d65dd8c5318b20fcc7888c488923206c3f98f0b180a0b746214391a2d60f0424c84891a3e356c7858bb318f904ee2cf80250a92) (ReplayFast.packedGroup 6 0xe641cb83ae836b04ec0938005000215142a1849b166d04ee2a281270a8604ec0a78005098e2cda09dc14f0276158425c85668277053c09d81b7084613dc39d84bb0a0104ee0a7813b0e7a0edc216413b8a8200040a781b5077a0f7c1cc813b06861a542c64343824e00142a1834282771504000814f036a0ef409380050a8604ec1a1c34311f106d63258501036a06e41c786488687053c2a084590a0206d40dc838f0e9e12fc216414f824e001400085450a8e150c5a4890512062cbc0a7834316a619b437086750aaa49141ef858d074a150c2a38127000a2cbc000834316a615145a4814f0dc206dc47b4343824e151c2a18b4f0dda053c0028b2f0a8a2d24000844112f6031c1a185610926117a1a1c1270a86151c0a78425169e17fc1a186ed120624142a28b49000215041ef841f1202175c5b985af0c921632212c5430a8e2d3c220897b0bfe1bb42a28b490002230c1ef89011ade14ac51b43438a86151c30f844112f60ee4054414f824e151c2a18005165e15145a4853116a6000425285071206241432d87270e422d3c2ff84410dde25ec43c80c710ce117c1ef814f0b2219ac339868d0aaa4b0c2b8414f8e561c842a385430baa1aa40a7830919c62c02093c001024e126c26581270a0e0014000865b0e561c9c2a287210a8e2cb42978b35166217fc377887909be137443389d516660cc435541e1a5de19da093c4cb23660014093854709aa25ba093c0050a8e110426a8b30800b15142a38005084a125c0938a350a5e46cc49384411471049e0028343084a11b4000865b024e1cf42f48565249206ac0f0863924a61404325914b004215542d785c08c731cac2a2819d034e1c842a385cb06e227822f4c4970e2a0002093c49700021c5409345d989be172a093c127000a0d0c212849708da00042a08565249206ac0d781b103c241ec216864907320ee41e085c10b961b841ef85010b1a00848a545cb8a8a151c57f832f13c1170600085a90bad049e24b84250002049c2d785a90b8214bc2eb45c1884a0d0c002872b0a8a06740d387210a8e137c41289e0824f125c2128001024e106e38a9248824f125c2128005000215142a085470b822bfc47288e30a5e106c09383df0aca191c2c681af0b9610b22e0c72b06861c84000865b000a1094355886d0fc615040ce8547070a17042b291b3035e06c483d842d07722454324915d0c31170624b8425000a15142a3852f05622d2a260c40b080a3442212c425092f0d0c350846d0cf60002212c00508da15142a1854716921b8400087150e2610942eb85af231e035c082c1051add10966d0864b0ac10d0e1a18543000a151c21289e309c61642212c005068616442a18547000228dc2a38543084a2c041ba811d029a11b432d8727034606743908129092e14a45a944978a8e150c48189050a8a2d242a086e11d2a3a2c3a78ad70d6e0c3c5fe4425823a05342a38543120624142a28b4908da1c9c2a081a3033a1c842128b530dc23a54094832116c62ff435b874e868700141a18000884b196c294434389be15142a384dd169a279c51d8527023a0d0c2978565183206ac24b90b68687151c51d89e70cb61c9c0d1819d0e4214a45ab41278dc214bc3a781b10ac900160028127099615142a184d116b1049e2a18721034e06742a2872b0002001426583b700b6134c23680010e5615140ce81a70e42150c4f585c10d421ac466d405b8cb616bc2d183d109a6019c2f489ea800b132c212834309ee016c21383df07321a64348869d038215040008649018e11b42a184d30982163444d88ab1172049c48780048983000432d872b033a069c39085430b5e168c1e8926b00ce130422089530c722472260cadd0c7227c202dc73b0982016a27bc1c1037a15043a783b7098613dc21344258e860d0c0de842509860004325839b0846031c26585430b3e17622f4c32907ad0d0e26885e906860ef42368001076e10a4216865d0af6162c33e465d8732000432e838f0c9613bc2aa813b0d2b16bc2eb465d8dc200040da84bd0e2a14022f4c46d0002134433d45d78bae17a21f0c3e10732050c0118461071d18e618e83d68ae315042eb85710e9e13cc2f4cb651a0d15c65b6840316e5117e83d845f0b3e25942b845298a5248f431c45d78802101c6884343a3aa17a423680010cb61cac2a2819d034e1c842a183990996134c26883b70bae24245ac89eb085a24842aa85af0b460f44033834307ad0ef630f83bd085917a6000872b0a8a06740d387210a86192c2ebc4cb09a613441db89eb16b2336c2e0d08715b504ee1cc85a90275167e00085a90b5e117c2b8cd4107da34420a7c72d033a0cb40a7445f87e2100c67d4445808645aa0a7c2b113dd016e0db84210a09001608e80a3176900062cf85450a8e150c002805b00022d2426884448063109c2148743004b06f42614001800200c42cf814f004a170421384290e7a06dc2824025829e00042eb84270002053c2eb88c30736001401285430ae2117c2ecc5551216110444d45718a8e150c2b88b4e8baf016c018859f07860f04686847b1ae635a22b8c5470a86230c220897a8acf109c214873d2475158627e84ff0e7a490a248c18723f5053e002859f00b6151c2a18549163e13443318b2680b70014000802500b615242a28543098e2c5c47c8b3711f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43ec1a0825103fa17541798eb51eb63d2c1d8824185aa3d7a09bc1311366091c4df836113be04dc302836113be0b8c0c389dd0cc21d444ca86f910f61ecc0fe824084df2ee48974187826209140f18375030e277c4d481fd13b60a9c13780c518ce418c14489b906c2094400a827705823d2a137c18713be26a409883611366091c4df41879352061c4ed4241814e1814138418783fa04c412281e306ea18041538df306120cd44dc818710f61ecc138809f048226cc0628c6721aa01641444241841609020c3c9b906120a9c300875303fa26541718131048a078c1ba92a70dea497c4df87230da6275c2a6818706be0ae41f089b304160bb43e387af23610906153860110f221cc43d87a70f6e1ecc120827b04e2019c4e5809f221d06a684c8cea826306a44ef813103c6418c4ee867b0cc226a40fe89df07be276a0d4c13103c61da44d481a920c607f41b0825104de006430e88651e7d09be0f190fb04a226a40fe9063025203141ba828b215e0bec179911b0fd214d473d85750b061d3c33e8bef02f631b2128d099040243520d4c13103c6418c4ee89db0baa1d644d9861713520a3c0fe860304de1ed4318413193b609444ef89b9035209dc098868b09a2275213bc2bb04ed04c612889df132a04c40bb827786c226fa098c25113be26a415389b903c60c341ba8277136603141b089bf06961f543e482ef05da04c4104885284ef185c10583d704ed06a612889df0ed206a2128c9a913b60a9c12842e38a562652128c9b913b618044ca8753061a07f413787b10f5a1ecc3e087c90f6e1f4443d834f137e094429586f50e4622044d99101132a1d4c300876d0a56497c4eb854d03c643ec09481fd0dda0dd417191a707c20d4484c865285c71b1c1ef425193ba180437683110cc20b8c33d8b89205a3d7c0c5918d1ce504de14789b2826304c409b825103890f860628c67215e07143108f4687bf0a9c3008f5f23ba40b2128c54f13a9065e1288095032d0f5e3dc82ec879b086c10e8dde877b2d7c7d243b18e7a1d2439a883921f10ebe3af8da708861f4a1d2cb0317210e6e20484071d210e5e1cb91a11f090e5e1f984051ef10e3e1c78405082242421c7d079081641aa1b8c7431a0a0c12196c5ef07d10c5e0e98e06824f100c09342e5865a45ba146c9f706562c3a0f8c6030c0a2d1a0dac57d0aea17720d3c5810af617720d1c5870af6181a0cec1f7051904fe1bc81410c5e1a4c1814127873a21d420284011d5101466a5812700a24b7c5ee840b1ae1049e69c81271ae20fc46a54127824e316c8c68d4b07e62f72093c13f024d053e21e8a80827f04fc1e48d08827f154409f854d029e440c69c414f87da352a09fcbdd027e2e8c0a78d09033a323416e8d74833b0f3405d414f97ba0fe469c841125be35c209fc22f196d04ee01d80b0824f013c1188cb6820b10f4760405b81fe11e431f8454804b047c0ea8158800b0dec310874e8003152400080050a8a00942a384cb1639000601284d5020a0094002800100b61d9c37085650356140432581270bae132c64341278c9616bc8b5800d0996452a02dc025000a000432d87270a92068c0ce87210a8e016a082c025000a000432d87270a92068c0ce87210a8e14b4297805b8996137c5918a23162614a44e640318c96124c33b4025800a15242a18547163e13442a385430a92001458f8a25004a0004395819d034e1c845938105162e016c32d864d09a6273c0188370820b00142a485430a8e131c58f40d780662f9a02dc5470a86152458f84c709a219f2018c309063a432456740258b3e00042d485af0aea00148418025000216a42d784c0804b2f8c2018bca800b000400286bf0062009424f849b0bae16a43828678804b000400286bf004a1c1c8924025804a0014000924700b6175c2d487052585016e0028025248e00c400085af231e035c33b87050209009600280250ede016c09384cb0bb10096002812700b615142a1854716920c2439a8733076e131c269802513d624840f8405b824e1a8401880050e6a000432d872b0a8a06740d387210a8e150c09d8b49076e131c269842d13d6031c35583d71302016c43680e10cee1f8c1c28769160d04ee09380050ece1a849008000824f001409385450a8e150c5a4876b1699049e2658005000215142a186bf16b100c600287350e66000432d864d0c96049c09d876b0ede00c4399872b0a8a0674390854715fe2d3462385470a8a2bfc18485cb062e47d456a413b8a86049c2a280050e661cd4000864b0a8e00c45a44127827e001439887350002192c09386f30a0206ac09d81b7085a067439085470a860f042eb85fd0e0a0edc43e8b2f16a628dc572897b0a4e21fa09fc0050002049c09d876b0ece19ea09dc0010cda160c24f89010bad049e00280010e0e1afc8924031876e0096012842c800b00040a781b50c9600141db8030800b000409d849b000206d4325813b029e049c002865b033a1c842a182e5083e0e3c66d813f15a227642688b41063a15ac1a1c11b14590b9632685410a8619241bc820516d22b44172877916d506d609d814f024e00140008543036a0d0c24d88f9072e15541d883df0b1a1a6427b83bc872f150c0938005000204ec24d88f9036a053c2d785a3167e167c2208973018e0edc1e8842d00e601dc1f043438736) (ReplayFast.packedGroup 6 0x19142dd4897803a07cc0fb88cf1b8e238244ac58b0af61b1c33c489383f207cc0fa88931e7a0b447da489383f207cc0fa82dd1e5d091e2ea824683770c3419288a4837306e40dd43cd84320f32417c6e113a11dd603387748a7b1d7429e40f9905e03e2409c17f1025107e199841e9103075c709487f812239ea43ec001181d21ee0008cac90f3000467f487380022e6a432c0011a9d218e0008d4890c300046684855800233a2429c001192d21360008c4e905b00045e947fd8002354a3e6c0011a5d1d5e0008d468e5b00046ab471b80023462375c01104e600748b44311854e2a92170c31105c1039618c80e48cb30c4443042df86220b7a30dc39d16b515ae30d80a88a7b0cbc3ab40f98bea03e2299c33118ed0d262938cee85db18644de422787323cb47a682271b690a865578f54853b0074176829d054223a2176c94500390ba6063907a85cf01b407142859182007210dc1f903ea0cd4395419d8baa18da074c34905ce0ba487940d18d1e0d8a00ec71b01a2321400e80e9033a227421c88f281d307e438d92ab0e7a07dc0fa8285036e0d7c3a187cd190a07cc0078c8b034e03a425891810166086c159889311220aec3968f62843707e444e88df11ae0bb445640e9803a1c6c95587430f9a07dc0fa8285016a32140f9821b113a23a446b82af0ec60c4c059806701d1086e00e871b190a1d7c10d82b10ad5086e0f981f5191617440fc871b25561cf40fb8285036e0d7c3a187cd016a184c642800f01663d547d4863700ce460410d885509a614cc07487c911c6237432c88d2803b1c6c642801d01a207cc0fa81f7001e23c4485889b056606740598f551f52322c0339181043e069c2588e1911cd14ce00e871b01a2226c44c87fd11290bb615d806d1bdd067600e871b01a20bb40ce889a85db007438d80d1088610ec47841a39ec63dbc1668ebc833b10dc44c40d181a2188c0ce401d83ee07d438d8285255606bc05a87350c2632140f9890f0aca007429981a318e2232c459888d0106234405181cb08820bb200ec71b190a07d40fb92ab0e6a0a140d7858b0af600742b2890f016a184c0f9800f22d614f429781a318e2345c46588b3111a020c87588d08a7b003c2bd916b0e3632140fa81f725561cd414281af0b1600742b2890f0dd614f238dca85117a161c2bd860b0e3520967768f5d05a23fc240bc1f303ee243c638471b83e607dc63846f9834e08a237bc6f90e361bda3e5c1cf0f9520562ec8c6690270af41af48078eb6320a3ffc62302c51ff60ed84370c2a1eca3fdc6b50d7e1d3a3f6c09323e51f5623e847720a91f4e80e8ee50f8f0b747aa47c1805e31823dfc7bf1a4240441f690068f7f403c80b83f520051ee628284ff0dc214fa3dace692002104480947b38ec247023d8c59b073d1bd63678ac08af31f7c1bf43bd8ec6297a1ccc3cd077909c60bc851504e10e5619781d31c25007e74487b11d35004600f839500220e642bc86f48f6311d475147ad82363ad23d3c1d51af516ee2ca8b850b76465a3cdc32f12ad1e5e3b48ce28f233f547a682631ff91dae09a85b887030cbc1c04155861a0552396c22f043237220ddc1bb0e9d1cae349830088af151c2a284568e4f431427e4229844208a2390c35106051bd60588d6a8ddf05a42f0412383a201b4091466985f60852181c1df066604f433483028dd71c5c6b546e78bfe406a372c257050d1ac63ac85d51d0916167cc8f65059e3dc22bcc5790b0a182a355c61514a51a6621d80b907f210448ed87fd1c351a5606890ac835b0cd43498303035a418a1d5c43d0bfe0eaa348c1e320c5193e327846886b7469c1ad86ea8a5b05c411045298ace35aa285c50b0a42146451542598bf20d6412c42218a52088429645718d2208642b846919caa08c471e468b8bd617b43a74673949a2edc00c84be8cdb09f490e85e48cd71efc76946698e6643ea32ec8870242266a329c5eb0be2472a323c93f18fe2a6231cc40307e23de2190d25102c60c82318c57516fd18be73d83890e9d0c86859828686170c84187830a8c3f19a4337858c8c0f3dbc13490508bd31fa43ce430b8616271a2ecd2512165175e348869d06810c864dd832115950e3e1c78eab071e3a7c1c784031d1d0efe1df857d07d5172e2e5822504623cea2e5cf9b04323f4214bc29715560a6c57c45c180aa259204ac5f10129167e2cf8f33044a3e022cfc23104323ef22c8c591046208647e245919f0e089479a4571844a39322b5c8e9056622522b3c0c701820f9a2b0d04f080a3a022a0ce43080a3dba296c5291e6208947b945298462256a27bc7e90161094e09889c2812b17941298095051513ce3f48dd489831c4448044bf818a0a2a249c5c50925125e2f88534892704f47a3445f8d3a342a22acff305a23bba212c3b70151108e8168e7304ca3f7a20fc1df0f0d0f7e6be92b487af17dc27983e8876313bc234434f930643221a5c1df100d0bbe2368129195d0bb63a98bea85c7149c0af42778b52182a138c0a7049506060c0845d09fd09462d7916a848f1d643ee87df10ce215c6ed86ae817b02f44f88433139d02f621880bc830f41dc1e84131826202bc0c3891b132a26a405082a51cd5061e098891b0882276a09bc43f138104c64d4818713ba04c412281e306ea04dc0628c67215e04a44ed87350032)) (q (ReplayFast.packedGroup 6 0x2dea304c817180e0b7469645bb902e2ec416e8b768b6b205c68a82dd180516ce60888171ab20b746284217842e02ea1d1c5a90c1104b61178cc0817700ac40b8cf5042633141fd8051017630ec16e8bff02120e8c67084a7008604b21d1c02b074633c4377802b017630ec1098cc5102e33d416e8bff02120fec2da8050874700ac1fd8051102e33d405d8c3b05ba4b8c5ff40bb825e00ac2a68551074602ec61d9105179216cc67892dd19ca41dc1fc8ce08b6700ac1fd80510822279467040bb817600ac40b8cf50a9a0fec028854b05ba4bf45ff40bb8056205c67a8213198a0fec02885b318760b745ff80bb02122f242dac49d213516ce01585b319c20fec028871719e20e8c88286ee8b6700ac1d1881719ea16cc16e9077187516ce1fd8051232a2ffa1d1c817005633d41098cc507f601442dd87170b6630ec2da82dd07462ffc08487a68b670fec028871719e215d42d98ce10a9a15441f183f719c91bbe2088bc88b7715341fd80510a9614ea109c2130b7600ac16a881719e916ee109811705720fec02886ef04260fec028877905aa0ae483b820123ba34545f484110b75084e15c802b07f601441098bff0c861bbe3bc817a8c8704bc06c42138dde190c8ab82128e5f0024925464387f60144321802b05a630d467a46ef87f60144321802b133a1cbc3778cf48e5f0fec61a80508deb0fec5b88050842700ac1fd80510dea45c2015c72f025e00aa0dfc009042500ae397804f106a0b6c0df802b213208fc5d841bf902e1d1418487370da206fc1048305036643ec566481787f6205c02847b3893a21da397c72f07f601443d988178e2a4c1a3d9c7b318da0b6c5f747b385ae0b64614472f87f61cbc02847a7894e04b23d0c7a1005e00a45bb47a19806009c5c7475385e60d02304c5f10e2618221ecc54d0a9e05ec97383d91829190631f864118aa32ec61b4337866e2c5a2d3d1110b4e267237ac6f517dd1be65ff86cf01b11bd60b68c3a8ddf0b4c61d46b3826a1e9a2ddccd905aa36121eccd6705ba31520bdc17b18522fbc1698bfa82f705ec1ec45978b0615dc30544538e2618321fdc4530b760fec2cb45bb87ea0fec1f78d0087f70f2422985bb07de0fd468083fb08a616ec1fe83ef0d662e9c5ea46b387f61acc77b80d88d670fec22985bb07fa0fbc5ea8d5905ba46346284453a5be114a2ddc5970796013c2dd8b988c2316ac30545bb847a32aa025c04b009a02022cbccfd080234c22c0c5930b2e31b21fdc4530b02101c1fd8d308b03350c1f78d5488a715342a8910308a6101c2098bd488a72f942048d54878f031c1e3842c870714bc8d94337887210ec59f40578066015a14ec55313d909d62d991108417042466b41f381fe11dc22941eb814218420ddc4132015069e16e8ef0802f07ac00b81f303ea003c0dd889d0416228413a81a70b7601f45604275841607cc0fa86f8841706ec44e81eb003a07e40fa820b11160a743958891061e09d41c1429d8416005c0f981f5001e01f437a420b837607ac00e81f9066e12c4448829d041616020ddc8bd0376069c01045bb83f207cc0fa85d50dde2b02270cfeb203a0b4c7aa421b9c82398c1698e72837707ac0dd829d0b0207e410d8337003a16ec270820b119e235a2ddc01d016e082c46988d703ae0c7c30b8b7d14ce47c413288be8b0307e40f981f50b75086e0dd829d03d6005c007807d043616022c3c57b0b0e182a10dc06d043516060fc81f31185086e0f981f51582229c36788c68377005c00784b100fa086c0f5801d03e607d414c81bb15821b3c1c1c1f903e60c067ff8f4d05a63f9a0f5c01d0f4207aa13ac295111907ae1c18301003a07e40fa858103d617440d390f90d66137439588c911aa235c448827503b2185c18f87b287070e0c3898581102e07ac0d390f90436232445f4383860200742c581f90af607d433c81eb112a174439588c911ae224446d8617016e1d4c31b885b10ba1e0c3f181230706229425888d28603162c2bd830109ba135433e430183f207d40f581a70d8a1acc18088c911ae2244467c44311a9232600e81f52471231e0f981f507320c7c7a648c39b6a49746ee45bb9f4616ec79648c19dde3b7c1698eb483271e540c948bd8532007245cc5a30cfd22ce3af91d2820b147c082409d813a17ec12a42ab8c2a0aac4fc48ad819e008a13ec35f038a09f48c34491a106124224ac7430e6a1b421d5c51f0755042e021810b092a04aa30fc5c71bb10046008861e81af004406b40478022011a455c0111ba91a36008868c9147004474a455580221552038c01100e1226e008913e9133004488a46df80221b7a44bc011214d050e008814280470044011458d8022163222fc45f1ca1224e71582dd1cc113ce008807709e603d22f1c27f1539178613382691d21117e13382691d5d00860f981f5158208a4010800f08be178475a8169024917860f581f90bc2087c7f782d3205517860f581f503f23e8c2ddc2d31f61117e08b81eb03f207cc44985e1043e09061208f4a83d707cc0fa8ac1045205c40f981f51582225438983090cb6162c0fc80210af6003c36383410cfa0d1422f846d09aa0d84092849f09160f1444b81eb03fa228c0fe88b31192231c08d81c90eb62ea20f5c1f903e607ac0fb8f3f1e963d6c7ae8eb51e9e3d5c7a885e3071a) (ReplayFast.packedGroup 6 0x113414580c91cf6017a226d07700aa1d1c22640e59fba0064335828b035e032424a8e7b0e3a15443a887c3054a0a9c81c8955123e075407245e58eda418c19a88430259093612680ae87c30e1c1f045518ede132c02f44958ed220ca226c49507a109368808071976e0314126807100f647da038cbb7049a09cc00e809115b201c45db80c51f8209362a88125049a0f1422645518bca09361b58bb7012221fc058921b007e00cc2a8824d0d2611ac13f836306a20ce4183424d812202c401e8033068a0932226cbb7018a11349388d1b21662a9c83b8d6a8bcb03cc5db4551976e03141e88fdd24a20a2c339849589a22312235c76502590a8e858820300121c6209ec621092904961bd874f0c1a1c3438087170e2604f41b091450bca140c00580130036165c6bb8d6100aa16ac02780950f9619a40d683030d3a0e2c092846b0efd04f63a782a306f635dc5db857300aa03140ee8551051604f47a342a386c62edc0628d7700aa0a2c30687010e1a0dec02785ad0e261c5c1a882a30d260cec44542a3976e0d1415182a703fa287c2c2852123662c2a446cad919ad222e03f824c8f97020410a40e58f96039441e488385f6013a2efc5df1c4d220623e83fa8ddf0fec2408fce81b70024377401f95e2038406d801e86cb0d641b2485da49a457a428d1cb0e6a338a24ac273003a006430e80118022125241cc85104d620e484b48519d5a08f46cc405f86f60ecc02f4839847a389241ac963086e25ca40bc03d0d91203624583ba8ff70fec578815307491fbe23b84811d491c3e06c914a8d3738c471d84751c651a5e387804e8b1b1a6c34b858c8fd713643f5474d8e9a1b5a156c67b055a117a3f5c74d02521b0236bc80d0dad1e9621e87a48f7339ec0e047a78bee013a3d2c43f19d917862f0894a8f430044284849921391b064758e2704d63b1235bc6b70d82013a3bfc4ad09c91df62f8858c8297006c0a547719e8a0974726475384b6099c44942ad8ee21d4c4bb82ad16891dc63328663131a0ab45b0475392b20ab4424474f86ae02642f2474d8cda0ab43a4c8870cba04c236ec7010e1a013a0e0c6bd0d9a013a0d8c1b1038203da307c60f0dba16323a2c3d10972139239cd0db1b6d1cde75c879c8e3315cc10a46698b9a19a237cc3d109a20bb237ac4c709721ee429b46ef802a22aa36fc73b0e621b4235dc0ad0ca6184235cc3c324e1124630f8ebc87d702442fd914509220faa346c68d00a502b601f80ac8d43194c89191ca81eb078c07a468b8b4235da22ac17b0159090622a82408cdb19b408f8121122119b648d811b1249199e36f87188ca30b5c16d8f5e8c9f0b5c7aa46499ebe428c81646439c9649f47ac46418e02044a317c70d1771187e16b82db1f21115616e84548c1322ec9488ffc8bbf096c71542a1869a0a82083c107058916fe2fb83ea89f313e40dc45bb9152475c97341838306008a2dac5b505ae0b2c77a45b59dfa0b4481745b38b424b0a2d3ce6720060fcc800459da0da166e54b901307da402a2c0c1af240504f61bc813d009915460ee80c50099153e03681d1065647f4440427d83f609f411782311c450186030805d00990d761ae804c829f10cc0a7454d8b3645fa254c4a92135152e01a838c87f70fec2a58f1f08f63c222a5c46f08e23c3a1fdca6f1e450f861ba82fb05f207b404c804c87b31a4c830427d9ebe40ac11b8dea800f001c13e4057800e015a1d9c0070c3d0ea600387fa8727001c72c438d800e3492141c0070cd9085e003868a8427001c32741ed800e18ba0e2c0070d71065e00381968387001c1f04005800e001209fc007027d06ce0038a8a830f001c2df417b800e223a0a8c0070c9104b60038e8a8227001c41c4107800e194206cc007022502ee00382828103001c8a6407f800e220a037c0070d75014e003889880a3001c083404f800e1d3a026c0070389012e184874d049a2b82024c05923c500be2bb85dc80570114963400787f601442a5854d0dea001c2368536800f00ac00385a70c86205c10987490386153c2a6812f213241dc02787a10092020410481ed051600bc6608c9d197e2e04652859325ce012c434838d19661f9c07f863f0f4a1ce43b885df192601fc12a402f83861d24104828b000e42640e181b3040203bc496402b8056013c0978006805717441d380072132061a003c0bb07f6014461a881701760f640158c6d17de001c367804f0b021a841fd805109b200bc4b38c40805f11e432083fb00a2152c2a68b850fd621441d48666800f205c1ec802b17de03fc63684790c82001c1c9817b0a9a154402683cf0796085c0278c4118a230b40248581005e2e140f680530fce1dc43d2877300fe177c1d983eb189501360158bef102e0f646368479000e0fec0288b7b009a009c61980d900de1df43bf87730fde1ec4620849907924bfc0278c5117b2312a037c06f01c2314206cc02b18662dec40b817b017605341118753185900ae0a88817025a02ec16e80d9079e16ec01586f902f6136c3a98bf304462fda0a8c81707b204b416e80d9079216d423a859d079e1e8400385bb073e1fbc3bf804d00561be48a9814d0b6601bc0708bf6825b05441e785bb102e04b20a8c817009e08c466040078a9e15440a8860922be0f0c1e28007043a16ea0a8cc4502a20f0c1e2804f0456))) (q (q (ReplayFast.packedGroup 6 0x42d443f835706a2001a038c01f00be0484062820d00e20d840c389a50d22099c13f91a50385099e1bd91cb10fe01ba106c12100be007c1b586cf030f00643f480c506f600641a0828b23960bec0f6412180be007c367801f036a343c00f921b23c6017c1a0801915b2453c1ba8389220e06d460d888d04ce0d840c3809f0dae048426a83cf06724a84153828f21f220bc1064267a29e007c13786d7024213541538286849f19048974217822643e20cbc07323dd052e1118eca80e3017c1a2805f0d9e007a02fc01f029637cc0da8ce30e6a078c1ba805f018a214414587e904ae17141ab804d1e8e093c880405f803e0f3c00f814b1be61e5c1379107036a306c02f823900e1052e8a7814b0ca6343c00f414b803e0f3c8a7801f220e1b2c0a586191a360d320a5d21b229e1b2c00f910710fe0244058803b007e052c2e286d5042a065c235836a832f007c2ee81b50b46095c1a886810d72346a0a5d14f0d96007c8839251102a346c70282390c0d04c63ac86ae82431d2414a8121055a04c2090c11f0242264204ac2170c1502161f68e9680ef1ba4886405f80be3f8412d8f7480bf09a4042401f803e017c496405780663e0c02b405f889a017c04a801f229e01dc03d844d21320d840f18375003e052c63882eb032d052e0f1844d21320dd400f80eb0a9602c4153828f012226d450a811b0dad025602f844d00e6007c8a7814b0d22083c84c801f054e02520a5c44d003e453c0a580f50182017c039909918e23534135414b889a007c8a781e306ea017c03b807b0296338c398844d2132007c0588091057e08820a5c44d01d6078c1ba90db009a099c00f90990682225c17c80910606025614785cb0c0a2b2202fc60d0e2e017c26e844d244e007c8a783610d22165c161831080bf0064306844d0e1a017c1b0807319c61c041ba804f0cd2025403d81e3092a0bf49138077037a052a133c28f003909760bf804d021a0d7a0a5c2670ae208c4112825d1e55004e009814a84cf1dc412d82671cb9113600f8139089a03ca2adc8870cba276a226c01f089a04e21ecc76d07b11136100844c857f436c058836902f60afc1af444d80be078c1ba833902f6007c058803f02790d2e0c18ac0850f0a3c143430385423034315862d04b63f92156c11b14250a1e5628ac9158e26d43028b08841b2b1450a8ac309562b1a0dec17b0161060e030820e827b0f446d48ac0819312241da40718f2609a46d940638e061a5a02fc01f229d01566d08462803f007c02f805500e2032403180190c4204f4258833522a21cdc2ef4063803e426402f80710bd2018c10680cc8193017c00f805500e2032400c85c109624264031803300fa01648c040c980be007c02a860d213242bc06480710f3a018a038d1cb18ce078c00c862120c6454202ac01f00be09cc00e837b176e03148e58c6700e601dc39e862105120dac09e8cf306c61a3c4098182803f0154038801f037a006419a813c837b01c402a801f041a1da402f861923960a1c85787c3036e06bc0de80c921f60ccc17d82a50176046c38186e10b7e0ab4100907710dd0ab603191f30dad08363b4805f06f61c0438983d900320a1c857804f035e0bec87d401f80aa01c402f860d003e0c0c258841f0032042485786eb008200ec031401f8c1a0154038805f003e1db434881ad07b2193426c90bb1c7e1d3200fc05f0032472c306871d00e20a1c106866b054a0ab41009077040642c402085b10652017c1e882ed0972131c26586a70f56007c2ad8984855b006402f90af23960324306806323e6113436b41258b1a013a02ac05f04e600745db91cb00aa0064310861d024a080c031836b0f42017c5db91cb0c421be400c412580be1a845db407180e2017c15684b1003242bc143805d042a15cc10180c9024a033403191f30dae136c42786a6819b03343b487010e310ab6038805f10e204961bd80c518ce0774092407180be01c40e1834b055a177e02f85e500c60a9406687130f86046c26c81290bbe1d4c12e8eb28e330dec14390af00ba1f2a2f2c203216215cc02a8009042a0a1a066cbb90b8203321a5c05f00e2006414390af035e017424a82150ae62ee4156820300c50ab602f8071015e070e1bd80c518ce078c092c2890386002439c407190e2017c139801d06f603148e58c6705121d0c39a80550032002444d83630e7244c419d86d080bf017c84c807081cb0a9c81c407180be039403d8071096200642f48125055a0da43b4834a855b01ec25883610559039602f8071024a03942f2801901b6093c03e8033006a00dc36082a5089b046c3e142a5854a0a9c48f424f803203140f1807705160f8467187310ed20da41068273003a0dec1a8824f06ae225c00340db8026036a072c05f21320392135c57104d6172a072c44d00e2049438c87eb0e32113409280e48e33113488d8070889b017c0488ca8849b3ddc7b082d51d6d017e038805f0962049412690d50cd61c64226871d040619842d88838855b136c156405f80e2017c3a385e58eda06b41ec85e506a21bf41b4474780e2093486a81250cd61c64226871d0f860a94153891f2322080c330811b0b62471238cc24d024a4a1a2a8c2a5054e4282226c3612162080c00592e881cb245c1a088ba80bf01c412690d5024a4a1c83b83d11fba4944072876d09a2) (ReplayFast.packedGroup 6 0x1b6414982a481bf0d1426e84d9010a0cec1bc86bd0d9a1c6436383dd0612019c2e990b3017a0f9c1f181d30036186c43b82a501be0ac440a888705e6056c03b878b0f1a1e543ee91a9167e2b9c1718a40854b17a491384730482101417982a4843f0a94202821e85270f1493882928e3317cc3d3470386ea020c08346f9945e24942218a2c8ddf49c449646e9818e03d22cfc59f195d1abe04191cb149919fe371867e8b3f13bc458446589de1192181c1fd1d69021684c808507960f3c35783030462167a36dc341224a1b6a042c3cb1ad6434404246d785ae0b64772901d09461b62328c6511d6a0b6477746d5847608b47c6459fa0d6167c840464f8c9e3b92360d01d05b63b9235cc8b108ce0902357c3cb01991ab616c901c889b11347ad40bb85ba3b92002c0051fa602ea353c12d0f95177e2ef8f6e8c931db434986488d473b9416e901c8d4306d4687469f863e0c94129444d889a3baa120c241118104961bc81248b9740247378405203114a629480f48b3f0fe474f45718b96167c208857087ff0ffc90a8e708d2f159c07a43ff87ee0ffa06fcaa90ba6037c2188ab487ff0ffc73342e58c32451434a428d85ca0a3218cc0bd0656174a189c31314ba0c644d342bf94f22a7c4d782bf152100be2bf802e81c3038436e421f843e402214cc29905360acc4a7429993160a64564468b8d160a6c159894c8d172b1c14c8988812b16a43828094843f3e9c10f8f4e815715cc0554289a55e016495680c50511173e006915485db36a42e782ec8d033bac7ad82d11fdd192619a890c88bf117c32442ab88660aaa33bc4770f8119760038da48caf001c551452b8a4214aa32ac007143109c600382708b1b19542c64653839e3b421c1c7670705190621d91c28c73321400b446989de123c2ba83e9003615dc234462b86a215dc2ba882104ad0206104808083db0dd40f640df8562037a310c48b2589187e7708f4d05ba3ffa041c0070105187629585251489169e93c852b1459033606685a7201e0fe473545618ac2411230dc00b21b9181e7a7900b04da399a2f0c0071d6a3bb41368e2c8bbb00cc96a807c8b8717742e14473a01a3d3c16e8ee28387070c82943dd8d9e48a2135c40d202d02161ee808484d311cc440907284bf097c2f0826b044609a212fce05179e088c12f45e98bd239c48dc8e6a8bd317a480186058822406a2f4c40b080a402a2e2c5c51fed17966fd822f1edd17762ee8401080e411a2f0c63907e208bc10c8dce849f093c1958331161915062a08f6a8bbf08c482745dda0a240fc206904c8b8b3ff42018ff48b87416c821840320990446088804c8b8337dc2088e008b233fd42028e6487db322c2c883ed0b3d14ae293852b168514ee7e786ef20de0fea1cbccd30a75084e06c8212810b0e5c89d80848b7f38540a98f148483045c12043cd87323d346dc82231e610e661cc83cd045e08b46e545b1864e0c7c53d458d86aa0b0a2c2ceb5043e3b222a8ca7515810c4e19583131345143e3ad8663235e4592282cda907a1140e370804e81a303441b544958d3a1392249cfc914f60cac4d8420584120844040c205010112462d6850e872f41a489d8e8c860f0de444b8023009a04441834303872e0c0c722444d85ba40aa211cdfd20b208dc7b843dd88120fbc2008e8686bb012c9454317865e0c5a1abc1510ced0d36192831f064e2722188c5030a0a121c8a54303872e290a15fc1350f350ab680e8ee505aa3faa153c17104510a966658e40852b001c7d08f2c851f127c33d41bf840642c42b981be850f15cc2bf867684d72cf47df42698c36382a133c4031e9d097e7dc83f71f85096e2fc804e849f27cc4e2414986f205241ae90c8841b31e410682651a7d083672182631cb504e60038ab08243170c34f40e1a57e0382072c0070f2103860038c91185e2f02066c5a7080a0fb473440719fae399c132900a80bf001c211401f800e3f547fe82651cc9001e00f800700e2168409c887100be0384072833503360332072c0e1000e007c038805f10e212c41528139025e1db42d08017071643ec07281af215e1f0c44d85c10e261c5c1e783c909b2046c3538129183e04843fd851d05b2195c2c241c38922187c16c8f1a830f0744494417382f647ca090ced904b63ada070c0710d16007a02bc03321ba015a038c007003e01c40c3813902420f3c26f83c3154e365c93880e104bd048600f8071000e21c4258866b0032077c09c85d10fd247cc1e784df09b60394353875b02420c2433186ad10d621048b287c2824304840b984930515026604c86a282430f3c2c04071803e01c436781c280e308340388007003e061c1e485e1049e048426a92490d4e04a43bc86c10902117a090c071030e001c00f83cf1b2e2a9c0708121078649c412fc2a719d9093e0388187000e19ac2a888ba81cb001c072420d800e2eda0e1c071030e007c1e78d97047222ea0c3c12f003d0486003892c80af0f7402b4071800e02ba02fc5a104de4254386867306ea061a003c01f079e03cc00f805f00e20774003837509620ccc00c8121018a0a2c85a8e47001206f2090c01f000e0dd402f838900e212c40908187849e09ba090c07100be001c00f84b1036a306c8838333229201ec12f400780e2077402f801f229e1b3c1bd8019036a19cc8e585350b8a)) (q (ReplayFast.packedGroup 6 0x8fc72642ff8bee420a17ec233047e3e5217cc69b0fde2b7c74941eb83b207aa17ac4a325710526097814885d70b5c77242bf9fea39942078ff88557101484484771e310a5650589230872280a142c00705090a264d689b1131e12ac4d542859dda3b5c1328e2c84b74adc12d8534850717046c74097812e0fa2134c1cb123909760ec81cf122108e6395806e845b380c16e8da2844f3604129833115f5088611682391b79084e05380a5124905fe6c78e81046e390a0bdc327061a2992026c213009905467aa8de304663fda0a4c227079a0e646d84141a272264c7fb413f90ba36a2093c1d314d904468278dfb046e3dba076c2ab164d03661d38ed481af155417440d180c2478a04ac325064e26c2047c2cf1e9501fe062917680fb29b41c288af16b9016643a812700b101ce220896080b30e6c83a840b1d19015e219844112c501461a48a2c809310cc58b402385d63fea009c3cf0025008614a8fae802709a402b802106ea008c32484d1009203b40198012804309a40108023149a020c25f40218046008402482010451008602b833b0d260de4134804901d603b4039802300660084183808f012205ec17a80d0808f011c28040138162004c0de402380ae0124019805900fa03b4011876d20c601fa011c0490066016403e80eb01da4abc02b8023000e293404184f30fd242bc02880d90796136404a813f22a20c4c2b985cd02a2035c1d2862915110256024803300b201f407592af149a020c85787e90f71008e02b80490066016403e80eb01da4abc1e584d909a20f1401192ad0512454493885730afe1c3c1f5809481af1b741d640959aee1672011c095009200cc02c807d01d603b495781f5027e008c047809102f60bfc0684095809200cc02c807d01d603b495786cd012a01fe144887f00fd02560fa82f902f60134011817f06c5015e1e5804904d2015c03980d7012a0d046718735040200cc11084f7255902561a08ce30e6a1cc402482010f2e0dd407580ed0a960da404a82930c6204448a884bf069e306c12e41118ae645e206bc26901ae0a141a6804901d603b402b8341006619cc5268083255e0a248a884f30fd2173406c81110ce64544003806710fe0afc03f862f0c51035e024805706820d3464f826901d603b4019854b06d602c404982fd0b3902562bd81f90b1619e41204057809200cc04a83190106015c03981410716338c3cb87330e6246dc3068ad921b613dc06b8397065a0c942e141418092015c07580ed01060f14003837900ce0d345268673239613cc3f4814902820a0c19e405786f2015a18cc095009209a4039832119c61e5c39991b70c1a2b6418c432186f2012407580ed0a960dac19082fd809208043898292812b025400382fd003a0a6c46542fd86f2012404a805700e6080456c80ed06f200cc01180d702f60be41f6405780ae012204ac379009209a407680eb0a9600840248ad904d201cc024803306f203b4100802301ae05ec17a82fd0b3a183404a8240869f012406b860d0b390cf631482be865b001c4d089ae828710c4541411182860f14261410d821a0442190c04915b22a1418cc0d70b390bae3138ffc84d31774024412b80a204aa12bc53b07f611fc134415185d60dec35f808302a212fc1d491510bf215cc33f8256829305241a7430b910a160c1d842eb8512319a109c4f904250b8e8eb88a88527194430f421f8e320fa20ddcee11ffe0b547f3415b88223bb207ac0f51cce06ec80340f581ea10342078e7081eb40942088e6c81bf0c9418f89a6810b0ffc3da406f864a0c7c18689b680930f2c06f8085043e0dd407a82930092446c294857d0aea47948e38e5f00de056a024c29301ea0f1410f837501be021430d82e3221624b4938887507ce0c841eb81b50eda0122037c5f30bee01bc0da42e3852603d4171838f04763572171d09901ea173c14980df10ea1ecc30d892d010a0a4c06f887507ae0f1410f837524e20c843ff83e700b219a40e087190ed21b6a149c21f010a17bc34b861b010a03d41e286ef1ad903d610f8085052603d437480c11ada17a2149c5e901be0a4c7fb92270dae3d52149c5e901be087c1e783c5244e02142f7861b07ce0fa493882e31915087e84c83cf043e0a4c06f86d4843f0f3c14980df0bbe0d1419d86c705d63dec7248f91081e3e2c61a8ebd05aa087c7b142eb81be0a4c2ef83450d8e1364895823121260b7478b4293a132037c7aa82931cd602142f48cc70bde405c26086ac8527426406f8e6b198e405c7aa8ff7068a1b1c8b886a2843f0bcc64540df8796037a0adcdf3036a14a206fc3cf01be0cf4196833d043e0f140ad82eb01be0a4c374927101522aa41b8843d06150a4e19e829306310cf610f80df1aba489c2a082310ac1056e0ad821f078a1bba10fc0df0b2217a42e59227046a087a196c38b09ba0d3210fce41080a3d3a024c0590092178c35340df8796037c1ba83cf0526087c58a82eb03c616f210fc0df079e0a4c1e29271125a037c1e78293078a49c430d80850bd2489c196821f05c70dd402c866923ca34145dc82a58ed2140a149c08502b6446c07a80c10ace35b42be85750bd247948e3857082b7021430d8d6d0bd20e3c003862d067a24fa06fc3dd078a037c938815b0152341452685e9244e087a0adc0df068a136419d86c707ba) (ReplayFast.packedGroup 6 0x18745068a0f0baa186c5464399940e105c1cc8a0b0c3628342ae86830c62248c017898f21c220f443385d5066204c22aeca0f0aba248c017898f0c3b18a430e455d941e28342ae844989c6263a1ccca07073218dc26e8a0e87331cd426f898f141a281c041861309ba283c3ac86830882248c8d984d5140a1754198851b073221ac415884b089228242ff852f142118de26f898f141a020c30987590baa0cc431b8c6f0a3518d626a86f1140918c6501862313f628343ac81d910b22572317c08303b218bc85c842b00da263a317c147107e2572314c61b141a1d7c2688a07064a11b43c786b28abb07543af84431b4e20fc0a3808300da216485c89fb0c46280a264c61b141510ae506802f1246076430d85d5085614641938a050f7a1324503442b885600bc3e1442b864e1d6c30d802f124607642ae8a0d0baa10ac3de8663140e1324502461f8a3e1d5430d892303b2157441d885f0bfe187c37b8661141d187e2ff851f0eaa186c178892303b2157441d885f0dee199430ec4d914090bc63aa851f0c3600bc0f18a0d131e17fc0ea855d107a20fc3e488571be6418c18489fd0266467c391872505e218d41128c5c8c3710f450642778bde09da303c02f002603ca2fcc02f002603da2fbc48d233917ce74e8240847308e41a645e59c5638e41318e268b6b0c94942459d8f7e2e741e6455183c60fec8f545138cbe46bc766450b846e3ad227dcfef1bba08dc7a5442f85f608421f5ce411b1a08dc737434ba4a2188c44142ed993616d2137c4d9025106f63ad81bc83bb39cc208900c837b1d7c54f41b983ca47aa0b2c51312d628aa06bc60b0bde035a0aec48f22d5056e39e887f2395053e290850a8297056c771413d805e26bc54c8ca7153d04ee1f5815c82432c642188b3e8137459c098407b885e026c27d81b8805f01ec271802f03ba03dc0798581018204ea017c0f303ba05940d8802f007a06f2017c1dd01ee031c26290ff036205b407984db0aa204f41998183029e4b0401781b509be134c95c81210696020c176814b08c60a94137908304bd0bb653f82ec869700bc95c859d14fe1f4a0a7c4c503ba43fc0d8834b027b15440ee80f7018e030c87f81b102ca03cc0a781bd007e04f48f184df028602ca2cec02f25721ae22a8c1dd0362059407981bd007e16742a8434b86660d2a2cec00703ba03dc06380c1036a1a841f3859c8aa303cc0ee81b102ca06f401f81dd01ee031c26985508bc736b411b8ec48847410c3ea8f0085fb0bf421144fb89f60fa22efc89f148116d68148e2104463f420d1c5b50345177694a8ffd20ba08c47ba450b8a162a4a2e3c3751b6e43540c1414fa1fe29320a1c14f02862a62215c83d107e219c42b8ddb0d5109a60e4826885db0fac17643798802402a1bbcd9f085637aa1b8c71707990bb67e68f3705ba3b3a083ce2d1ce60b54731406586ee041a002c0050d9e0014271801300c904fe23d846f2041019600284d107a21b3407c91dd1582457c176813f00ca36a431183590d4d05be8ee8ac081f30dd41bc400588a60ffc8ee80050e6a1cf43a5837107a2171c2ee84d302de03e456045dd800a1d2c39a873d06e20f44041860d23ba0d1438b836124920bbc2ee84c7076e04a419b87d28bbb020c1a2924909ca17745fc83cc8bbb12b44548184800b1a842ee816f09a618348ee83d10e1a1c045608da900ca0bb4334874f0009177630691dd068a0d04386870106ea013c1b882fb158103e67e980f905d917663898b8282d305a400945258a4a409a1abc5a906ad173e6c6822b1ca505460a88221844217922e6c5cd0daa177a2e6d0191eaa08d47fb45cb9eee08c482f45c18d8a45ea2d2c4db09c619ea2c8c49f07a1162e0eb91cd01c515c62d392790c39158680f8475204d1556118823d1b35044608885551c2e08d46de4555847e08cc7c642fd85fa387411a8dbe8a9738547c582372115150600386068a77001c53e41eb800e07aa17ac6c305e90a961ba82a4850317d414041f783ee1df2074c36f01d10f6e26586f4866f0f6c19b88348a532bac57c86ab15ed149677482d51fd910ee3238935127a10ec54043dd891a0f7219bc443066d144600588f48a1714545054503814624da12ec1d504b913e62ec809c85030a048bb44f389e613de21e8fb289e724f42208a98897b226c85744b580260d72255c073038510e67538e4b046e364a086c10d05810e662ea839888570b746da405d9fba1a5402e40cf885636a406744358872110421a8b2a88732624219896c880b0034673857f19e5013625e84bb00990dde1bb82c087ff05c400943fb80f6004a1f6c7672365015e02b8975086a2c621f5c223043236f21f1cac105e6061213ec27d1f3a34d46e242e181460b820c2c1850481052e458814b15e10f7e3ac863486f30de419d4313a00a4034238900680a3142c1898050819f10a421380cf16210f7625c846687af05b42d240738f4a01ca1e6c3cd237e405a1e6ccc71cce100473543b19a523d5480c82371bc50eb637590ae80bb36a41078ba100ba10ba039c07312d210cc67640cb819622b21cdd03307f239e21ccc759148e04c21cbc63f07bd0dc6089912e869f1cc44a44349802a33ca19ec4b525450c8629285270a2228fa028c50b00a10c662ea90f0862714442938a3c861b10f41de43079b12)))) (q (q (q (ReplayFast.packedGroup 6 0x5be0b78de91bce2b04109803d0b9e41dc2088de0842742c456041c582da17da09cc13b2151042608484a8813b49c404e841c818728bc51885d5005e26541988759143a09a43ee88670a3628a406184cb1459030e21e8a2e8183084c28180e680ff1b047fb40218402030c010807f018a0a04060825901d7305c0e240c38042030406280eb01863534560402181d604e40108657046e08740d782bb0afa0a8400380c701823d741f883e71ea508760758ac10043305c07581390542001c06380c5018206bc0db80d10042119410e8f5d07e23d4a010c0070041119660b82ff07ce058c0e2c1c5036910c638b85b287b7192c5b7439189721fe21bdc4b9090e119400d8390833b1d640ce4043808639341da84991d4e101c74f430b88d2123c8b5800b001a0c2a021c0431c6e3a7c2038ea706f63ab416b87791d010dee02182dd1c6d010e74f84071d4e010c40f84a71d5a0b4c4cb8e7486b7024405842bb88523ce208cc043023109a60e982ba840b1d9c10240658e8601920e7c1cf04d10d1e12a86c883eb08542bf81f50ae612f410740e9868e03a203ed0df00f90aae20882aa81c303846384173982e05ca188c6711be108163708918826f068409b412186b60812024c121087a0122145c5df087a10c45134255851607942148254851718341fd831104aa0dec01780f32202020c24b86e3051607041a2428b8c1a0fec07984970dc60954062831101060a2c8c6837b005e0f6c25a4311862235da1edc1c5219d0c46303860d01f2095424b80910d760fec88084c5231a00bc2bb85a107a2486c56c83db09f20c443df43db8ae61b8c13f821508d60d1425a43a385b23fda12ac60d0be2095401785110746483c1b085f1245629342f943118dfe14dc1ed831089071b3c35040dd9bce037480c44558b564b0a224cf1b08923ca422a84031e1d11262418ec71dde08bc1188448890716b422a8f0f231a38ec1fc860b0bde3c4a22ac3c908aa0f2c6d744559dde08f479344499b5e0f3c7934033806633e2223c2cb0709053e0a780e6885f001c3218e6d04da4092215c5ef098110a606285f8884b3fa477182d52019107621382810851106e838907d08f23c3220bc02f06890f8626392e6849f0fec07c80f28363093c21e828c81f30f8407c918d0b560a741fd8d770156066c0d891cb0dba10bc56043b3805e12d207cc4d9098e0a741f0802f01f21c34380834507f60f441d990f487c30a74017918d09690f7e4468292853b136435040ed8ba649b414e80ec875717bc30840818e761ccc040842e80cb1ccc17b806487371c4424d84c118462ee42f58b970b520ea42f6860e873300bc0b3816108a90e56240854c872716a46e989650d6e2e0a1c2c3851ed23fcc1c9823120750e4e7f983cf1bea0e141178f68870b41dc81883851cf200f48c6903d07ee46ec8194385813e41dc8188411081e0e6c81e90370b5a2fc21a4c4ef1a750cfe3b48bb68197032c8ea4313a35e4382071c1d701c50bc62be8575245e199a09fc313027e15820bec6c724d104ee2bb85730692339a082d0d70de6496a059c13b0165039e0828a0b01ce137c4c7410581ce263c082842b141d041622480e7941a05f450580e714221d540ea82f114020aec3f0884102090bc6506817d1416039c508861f067e283c0738a1102fa0bc4505433f941a039c508817d1416075419f89fb0732185c1d5433f829a004c0738a11141a17540be8a0b03aa0cc42898a050eaa0e1441e88670a360cfa1c2ca0d02fa282c6d3910112450dd641e878d00da16d21aac35506d1039e0738375141e0cfc198817d141607541c287bd0baa28321bac4d901cf039c1c28375141e248c036817d141628140ea84d1140e0e4c3c6883d1cad0e4e09a817d141607543c78156870b05f426443758662039c491806d02fa282c3ad878f173d039e0be8a0b141a1d7c0ea84c90abe21143f180e714020aee158832b0709039e502814d072a283c3c7812903c61da41ba814d01ce1a44009836113fa27fc1c982bb1dbe43fc1cc439581ce0e545038425140605f45058ca114190e560be8a0b141a1d7c0ea86f082fb05f41ca84d50836137433d817c87ab074c341832f18990e664fd829b141905f626e8a0f09aa05f4502814d0f1e04a43318eee82fb2834413817d072b28042658a07141a1d8419582b1024e1f7443384dd191e283a0bec14d01ce079c3b784dd02fa248c062828b215e43ec14ac3e1068105f650684dd141e1d642658a0703a218d2073c0e702fa138c507417d81ce0e6401784df052a282c501862f1245039e041898f082e186c5018a0d01ce284430684330dcd039e0be80e7124505f63148a050aba263c20b84cb070618743c78a071412141c24140e7931e105c30d8a03141a10cc2ae86290eb2020c30981d101720e54500841d10b60f7c2fe83d50c82202c4048811104620c43c280e70d32104c2238a0902fa0d844ff4447940a105c29784850a110f561ea8e99141110764c784170c26186c501855d141a02e4219873d1056203c20e83d307aa282429784fd0996111c4258a06872b02e40e88433065e0e5453387e10f06203c6a880e68c53263c26a84168c3b15744c784170106492450084cb062e281a1ccc4d30731157650784e30aba283a30dc4cb073115764c784dd082f282c0ea80830c26) (ReplayFast.packedGroup 6 0x103c431405b8e5a15141e483c110ca1c6c78587f70eee3bdc43e82dd00b62134064875681ff20b4431840f10f103a63d890d31e1502b638d809181ee21ca026c0af0c1a03e443d80ff0bde02bc2b392d7173a1cb4048860d0202150c003861910f20e0c5438aa903c6165c30680e9090211d40568bf518261c2c041804d090d03fe30680af02021f3407f8878820303e491b40ff815e00bc39680ff08f611d424088630eae2ba443e40ff8122214c04587f10fce200c3bb872d015e00bc63e875707ea218c574839510f902b623d848118310246396809104aa0d1c40b8c3100763512048c255012202b4003800501fe13741c584df0926215207fd26f000e15242a38543150237b454740f78a92151c77940f1887a2a32077cc09229503662e08709042d02c67008dfb0816363a046c1ef08c501ae14b82a904e60072029c05300d61a7a029c01d128e023455c843f011a2ae4029801d128e01ac4d981d109a22adc0588559107a1e3403691e081631484509408d89ba014a035c4e300a72aec55e805313660ca44d9806b157200744a38da7107e215c41e8867088604ac55e85d5033a01f6394813080d700744a38abd09961ac455b405389be2ae455e8abb0baa00744a3844303b20c9c3de84d3156d009e1a189d8803b03bc043801d004e014c03580d9145a00bc4ec832b024e1f843cc85a7149501ae00e8087087a036450c406983fa1eb2029c08701de00740138761005e014c03489d9145a2cbc09a8bc513b101a6034843d0039014e268805280d303bc00e8603010e036400e802f01de009c080805300d629b43ef88570fc22014533863300d2184c2e8860705d20f4c1fd809f011a10540588051007a1b840e0811080d70cac32a89d880d304043b08a6d14ce1f8430a88410abe2c5a029c02f010e03bc00e8027020203641be822700fa014c2728247087a01246f68ab880a70c345a040278ec20fec06c837d005e13740798227013e014c1f683830996009c28391cf04961f740bc88671676323c596405387f60794079860d0043008407b401d81de021c06c8abb003a014c01789db0656074c1bf87db0f5e03141fd81e501e2027c0f8865c80a713745a2875d06fa0e0c013827116710076043802f13b60cac06c8b3f077a2cfc55d8087005e276c19580ef01b200740298b470a3e1662029c02f13b60cac06c805315a601a46f6804880d32cfc86f87dd10522cc48fc83a724e20122029c02f00a61a4c24a4053805e276c19580d9167e437c3ec87d10fba20a43c68049005e276c19581d311fe23f43118ded24e22cc41d383b9026a1dac95191e1096e12cc5a2806900d61a1c34480ff00a611ac2c786e30dc22b8c59c824923d104060ed81d313b103be0438a5105762a243b0802f135209a43f08841150e2a2421e920c81b3001c1588a88802300442344087805e04a406c8087045200bc0778101096a0d041798abd15761754340812b800e2942043c02f002603640808abb010e078c07b84c5018e034455984330165040608091070c0d040606c81bf043903be017801301b200bc129808703c6284c08d80ef013e37cc83185c70d9e05a2077c0d9005e094c509811b0252021c0f1906301de171c7168d87044638a2077c0d9005e094c509811b02520804528800706050186030848481d300bc0958035007603ba06cc0870187078c21440bf90922d12043caab010e29c4003802f044e2be450e81290ade0dac05f860307062bd428a8eed21a23ba205fc02f04a6287457c8afb0eb216dc57b4087810e137457b408794e2134457c8603087a00bc12981d50aa6001c57981350a7614a439480d924e1009e26e83fb03ca009c0dc8a20804f009c87f8a12804f28bc30a8549005e265450e81d314621d74197836d116e22d405f829f024e1f743f087d90f1a20a43e488670f6e09ec13c80e9142e030c34183d5026a146c42585b923c2211c2c9863d0e82040401385e7010e4902074c245017e152409986851b821d0442382b901d205d4369835f1435030e514820905920c245188a1d024e1f7c42b80c3063109362f2826504da3aca0d3c24d034e11241688384834f0b4c0d344979e0238bc1fe8efa86af1c4c1ab412b982e04aa1cccc1707310e6e60b839a8697305c1a5410d982e04321abcc1706ad013660b804c81a3305c068421f982e087a243cc170e1d018e60b8062890b305c3e54183982e060a234cc170d19018660b8060871b305c1c643a9982e0ea20d9cc170365119660b85bc8227305c0894053982e014a027cc17009d0ad615a84431431107616c844887e336a458880a88727226c8e54217982e085c37e85c08383305c0e042eda12a03f42e542bb83ca10a20e6c11b178a1eec0cf806711120732153c1350ec62f12150cc891b550a6660b8392845305bc009821d054d05a60b7821d045205a412c85851dd50a063458661053109660b780130a5a087684c816f958205bc10e825923ba1044176425982de2b0412c823d044641dc7de425982de2b0412c822520ee373212ccac120ee382210ec21d02de2b0412c82250402362a12ccac10402365210ec16f1582080489b416f958208740b782011cdd05be10e816f158241dc89991dd082240a210ec16f158208ac10e82011ca508760b78ac120ee44cc115841123ba3eba109c64b1019)) (q (ReplayFast.packedGroup 6 0xa4c0d3800702f504260ef90fb0ed212c433d90990385040e1758ff681f72a6450c8a7881cb0b5c20e40cb845e088c75840198dfa1c4c384871501ca03ec08180cb005e006409680df05ee338c1a685c280331c2438a80fb23661c4c0728103019600bc85d864d038e0fec00c85750b4619bc33a83d10e8a13943eb90b704e6440400e8345069a014421140198c9a07e444d81090d8e0062084c3fb06721d0c18285050d86006600c80ac820703ec0818c8d01e5040e38a871300b103fe38a871301e903ee38980fa81cb1c4c07d80e50e2a1c4c07f849f00b103fe08192bd06c200bc95d864d058a003410380e50e260d4407f820d0e121c5400d8105213e07e417888cd07d2125a081d2bd06c200bc95d864d058a003410380e50e260d4407f820d00361c54082909f0dfa0c441d488cd172a125a07fd2bd06c200bc03740e58c9a0b1400692bd040e0d841a88715020a427c38487130dfa027c057802f236601bc01792bb01ca03fc18883a9119a020c77040ff81ca039c017828902361abc77040fb8e2a03ec057805881f7193407d82c7001a016a07dc64d01f600341b085af01fe347412840fba0ee0d841a880af0e2a03ec0418c71020634742718119119a3bb471684131dd1040e32685af01ff127c33e40fb8c9a0b142d787150e121bf40fc812d024a127c17840f783163b92077c2fb01bd0006000879e81d300043bd40df8e121bf402740ad815a406c1bc9024815b02b48018407200d02b6201826a81234034201901c81170f241ae403381be138c2d8402d92260754099831d005a00cc41e808b1286039c08d81590f121f141b081891b81022e32980e680671d6c0ea8658805b1d6c0ea8659126607543ee838080530c24003802903920474019802d127900ce014811d029a00cc2368309000e022c34880130252024454c8a9b05361754331853314aa112411790d501b214347614091823a147420c87e5153d022e014814d0612001c1a2804d0a2e155c09a84d114e501360038a99056229da014c0330612001c014851d009a00bc4d7808d0d22022c4d8408d805e001c85589ae809b0c244898333012100ce2368309000e00cc014851d009a244c0468091856e24ca046c309000e12c449f894101171754287404d800e00bc4d78013065a22cc158883b134e1e5486a88cd013e0652019c0070612020c0a68013006624f454c82b1053629dc52a91cb21aa0d043f486bd03d900ce08e81c9000e145c28e819f02661564497883b0f2a298c0c782b10536027c52e90d5149100b628b851d033e31d2014c93d005e26b2001c48b0ff1000600083c300061c6a000c0030e36022c01980ad011a21344328855078221e4000802d0eae0134237887d005200bc0b0816702e500b601683db05ae21f2000c86501160f0443c8033109a023442a8001005a218c24d80910eae12e41ed846703450246026887d05960242064c48b0721023604683c110f102360458033005a2134432808d10fa01343ab848b0972119c1688860811b44b4016408b90e6000c1e2871a809b11dc783886880531654014839f0fce206405685450a8e08c4658845101f6335a019c02d0a1a02b2001c08d000602b401688790eae00cc2ba85a90ffa0fdc3e6840d259e218a019c08d10f201341fd80ad005a00cc431808b01921ff2045c017073500ce1fd80ad07ea00cc3e6404d805a000c3ab848b0c96023443c83a7015a21cc1e880f70d861fd4962880101161ff41fb87cd081a024c43184ef009a20da045c02d0e0a1bec08990e703ee1f340458852819700fc02dc49f04a1000e0468879000611bc23b80e90196016a074c87d012302b401688610212218a001c0030fce1dcc04840038a8a151c0658451089e000c2b4839e8197206c3f980919e1602441e78864815b20b4056802d08221ff406583f908561f32065c0ad073a03fa052c0a501cd02b643c808d805a127c6468873076a21341e4823710c9016e322810308ad013625d8707043d00b6026872d105a00b4046875700b621e4240887d00761e0202dc72d009a20b402d802d011a1d5c640884d05ba21f4026882d005a016c01f872d011a1d5c1cc8ae8811b11b423a847910f221f401f8ccc805b0134416872d005a21e401f808d0eae31f440e880106b6214c04589710f99023602d804d105a00b443c803f0a9215142a385430616123c0ae857b011a2c5c59b8b2f08c2032a046c02d10f2016c026882d091e15242a3808d09962c4a046c48f0b12132c046914b01de13c408781e508c900b6396802d0ffa013441680ad109a0fdc16e87cd10fa0b4c04991f310c200bc10540ad809a20b401680ad0ff903261fb91bd0f9902b601e83f723761f3202dc02d0ffa218c02d840d10f1016e43180ad0e5a016c43e80c9076a0b7442640c987920f2c43285450a8e21cc24483c10eae0e5c38d405b90c602b439683c909422194064805b0ead03262a38c7d10360f2c3f9887307824ad438d40ad8e5a11b4238847b08fe1d5c43c887d00b711142bb8f9309a6042a026c02d0ffa104443c841310c60f241e589e510ca21cc11b884c805b1cb4026805b10f220b401684f50eae0fe43e685ef1a1e2194056887d019211ec4318597198502b601684f50eae0fe43e6839509021f9c3b980c910ca0f3c1e180ac819300b4074871b06f6) (ReplayFast.packedGroup 6 0xf747f5901d059e3fda031c5d107a2400c2408477203a405410980c91fee045403140d18ba2036c7fb40cba0ee0f32045c11701161de480b40c7a03a04bc3e34063859a3faa01bcff7006e081c03140a581460292062c3fb01ae0edc46c40b5919a04a401440b3825223342498028813f006407e409989be2cfa046c4dd1689022e07b8e6a810f09342f28ec504c23b6a021c40b008502061e0808109aa01cc041804f09e6027483b8c7081070eac5df84268103013c1e580f280f713fc1a784fc80eb1cc42b2404f8796013a031c2db2039013e477808b007f013c01f805b015e41dc01783c9045204ec0c283a10251013e057803f00b641dc01783c9213a128426c83e30681013616c8446805b12c400940299dfa00b477c83c9005a00a477c402d805a100c782402d88024344780402980520f2c6d140299e063bf411b8eb713ca3c0420483ef1c5e25c477d40018052005400380010566013401689130cd60c9c031893d0baa039c28784db024900b6000804d0cd60c9c0318007056624f42ea87590052020c0a681d5005a24bc03a89430ed2039c08d836712721a7402782a50dc624ec274893080eb0134031800700020acc49e866b064e1754330843d0625013603180010052001c01780750f2e01344d0829b14aa29641488a5a80eb018c00080290106001c03d8075053629540df8001053636a401780130052078c0418007098a02a40688a4f086e34a203ac083005201ec0178001002600a40f180630106001c14d825914aa04bc1e38a4f086e02ca031c02901060e2c0318075010201ee03d84be8103018c00082b3000e137c489407b805e472c062829480eb0004496802f1341018e26a806300ea19ac331812480eb053400980010536007408f807500520e2c0009249186a181c087918d13a501d6014838b03ce04bc92486cb186a131406880ca80c7000414d802906fa018c26a80870249018e0a680290716020c236811f00c2036433d834101de0962030c129089100060038029010600540008a9f06c22a8407383270cc21d44030838900c60ccc4d781910236072454a8ba921b2175c548406380c200a400a8341005e018c26f903880c7001c0008029002a2a7c19380e706c201ea030c029002a001c0008a9f064e039c1b08aa1071601d454c4001800e039c0008029002a001c496866b14d601844d78081249a018c0148015064e19aa040c007127e072c535802907160ccc53184d705c20422031c02903be001c49f81cb002a19ac54c843b0eb6157c41e87c910ce018c87d833f00f701d455040638052005433580070666298c4038225255101860038001127e072c535817700520054335892d066201b49268a830172018454c843b0eb61f3a030c00714d60dbc041924900c603a42764001805e004c079800700c22a6404f80290ede001c01789af039229ac0bb836f03c6020c2fc91b3016a141c0008063826604d45318a910d3a018c1b44061800e00bc4d78029002a2a7c19881e30aa61d6c303809f00c217e4063814280c3001c01789af0392375a026c02f00264404014c007176e0204030804d005229e4195800701ce1d8c0e64029976e00a4526827300f6136400e407b810201ec0038061009a155c073407b8052001c03d84dd14ed01ee5db8607005200bc009843d011a441c3678150805301840268029087a2edc003802f0926039c53c8a9f0eba07340404029976e0184003813d00f62edc526808100c201340ea8007005e124c139801301a60ac42ea87bd14e6039c303808d220e131c0a88029003902365db8607005e004c1008d28810302345db407b800e3372030cbb7005e004c3658a4c80bb0174258801302de1b3c2588013029205ba02ec4b1002600543b682a300c243ec1ae81af0d86017414940618eda0e1c03082a30d8e0054258807a80c316341a9806080f709bc120405d8e5e14442428e7b03e900563b684b100260054086822902260a8c1ae8fdd01060e1c02e82e50422060c040857d036e01ea02ec05d06c2026430c82110242060a04cc5fb01320d640304113810604343b6869307b206b409680df06a9043604186cf002a1db487d81af1ba1005608c86cf0eda049c0f184b10026046419a82290b8e0434089801519ae1c0c3638184824f046408984b10026001c26e86cf087634a2092c0071e85046608984b100261db4671838b00e60882089c12f045248b41ec82a281cb044c072822c822736e43d18d9a8197032c6cd82191b39043e2aa82a0821b12140ad820e821707241948edc800348c40004109800e00bc7a140dba03208fc6f14079a4920d1200dc0130036077c87d8769096245f200dc079002612c41c5810f0036036c1a886190219006e009810f00f212c400d80dba132042a00dc01303be43ec39a80db00f20b0c160857f0b06006c10a86e480f3004c0ef90fb0ed2042403c410f802600bc84c892d05250436009802f213212aa084c5a5002501e600981df21f61ccc8fa91e70ed212c4087807909b6042203cc01303be43ec39991f50e6a0af439080790759042600984b103be43ec3b4873323ce47d4087802f071622a4084924d07960432087c013005e4794750857305260a04345832705d904364c38337064e0e92084c1df21f61da425881090b021e1c086867b021604bc15182288217))) (q (q (ReplayFast.packedGroup 6 0x1244ba806b063e10fc29c4055804a015403f4079804a28bc02480af0142023403c40a1945e01244ba80a1000e04a42ad8e2c813302fc33d81290ab61122046c50709be2cfc046817706c22b8a046c04912ea10fc01280a1155901e604c8025000e01244ba80a314d10156024843f12e90126024802f0d3d012602a8af903c60fec8f58a2f00f22cfc01280a70a4200bc4ed81c9009215642ad80ce80f3015457c802f13b628bc2658b31026a13745a292490a0e00bc4ed810b0f161e545258a8880ab00bc4ed8055166228bc03c84dd0a7a2d1203cc055166228bc01789db054e2cfa02aca2f09960f9459f4053945e25d4051832b12ea0abc0eb80cb12ea0abc0eb807900a601b407180b9163249c41d380b70656132c5988055011902de036832b055e2cfc3b1858b034a383203cc0b705cd005600a806a800b001426e84df21a201e2002c005007d02d602e833a800b120c00285ab0022439405d8072815b073c12e8186815704a43368028815300046cf8ddd05aa0b446f5922d1b6901fe29180d080ab074c19e8c38803b015c1e4801d21a2015405484d900fe0f3c0dc8339006e131423281e303620d142e240a980ae01fc1e4801d079e01540dc83c301521d0c19c803721a2166c2f4856b09de130c05584e50d9e176c8829171052502ae24d86c309c901561e4805480af0f2402b859d0159015e02b83cf01e600dc1e480110b36420c1b982ff01d5015e86880370792166c2f490830fda440c2c1807309aa14bc45c859f00ad01fe1e4802f00ab007486880af0bd1007605690e70f7d0016002801188a61834127801d016a161c03f86df0b2e183438b87651cfa00442f780550aea09543cb80db07664b841da8257052e4634909401187f61834055858700fe007405a80110b5a03cc00080fd052501fe05a860d0f2e165c38b83ed005e139400e80c500fe012406680bc80ff02d43068797005e02cc094800700fd03362e981d302860a2c31280ec816b181c30680cd0b2e02d48ee800115b203f46b08240819b1834127802f02520fec05a802f0676477400e80d8818725ac06640b58e260a6200ec4830c0e183406183610e2e1c4c12780b509220fec12a90e70202475c262868f1242095c00e8273052e0a4a061c3630f2e183205ac607005e03e40944061860e08d41198d94801304e40048404804b009426e8108804b042407381030a4e11b40308a9101ee26bc09a8a9901f604341928025016a1e2419a87c50186298c0aa8a56821b2a6407381030a4e03dc4d7811d0392000449f84f3014a156441d883f0f2a051c75f410981ee26bc000810300c22a4454f831714f2039c293811d08da072409a81290216198c224878b0cf61e54086410381ee26bc0818bbd0211040e54484d51532039c29080fb00c22a4407b89af026a046c5e184f30aa2050a07dca7900023df207bc10301ee00bc27b40f781ce00bc49f800109be2a6407d80f7154103ee017893f0396136c5448a990a3a156441d879501f604360af831481f7000407d406180c241fa084c329153d0186030832909a22a7a030c0e709962a642638a890aae29e40a680b50212131c0a680e709962a6454481290236000454f81bd0a1e198c8c18061245a142a084c33500b9040e26f8a9881fb00bc44640f78eaa04dc8a040ef809e0f42074cc57047a08c46e140db8c720e4a06cc3e306b9035e184823881930ffc91380010192004c0b58292803b095c256801c8193004c2d484e309b60322069c6a51cc903460f58b670342064c41d40cf907a20ec3c6879502b2067c0c740cd864205945194021804203ca065c1470af1032638981e0818f020401b40bb819e08a2047c5af02f90136180804d011e3d7a044c43d21190186466806080c70b446cf403f800200da01dc1810e4d00de01d8037203a127c01f849b079a4634056403f807600dc80e84a3093e126c7aa81030d8e022201bc03b007e3d5401b84a1017500de01f8f550cb61a8c01b8f5505b23fdc0b690030cb613841058e6b01e60014302403f8cb600dc01f80632032031c772803700c6455c80c403f806e00ec25084990cb601fc01f80ca81170f3496987be8077022c0648f550d4600dc06483b10192022c270808b019200ec1e485e9079a10c4066403b9eaa407401d83d70745032601b80d100c6406406485fd220e17a2064c0c91dca4b8480d40d1819209d477240c98116031c01b9019076a018a045c08b1dca207c89680c9225a3fdc17a864d1fd60b2c8c58f54819300dc80c80630b99022e04586c30b460f2495c80c90c9a3fac1668ff70a1a30ac1e6408b822e00dc80c80d100c6022c2e640d18b5e0ed4064c1171eaa193c1688ff702fa3faa01bc3ff006d022e36387790113400c7aa8ee5202e0b447f5864d2252103480d403781123b941e780370b9902260b5801280c7400c6f185d107a2018c43480d10fce20640448ee50116196c15685d1221208a2045d003203a022c24d850d0195022e80e8213202a16541dd863b03e612bc3bc8213202a03240a686770a1a022a064c6c709ca4924889408980c603442e88041038a40540b690031bc621a43f3881907a204a426a84c709b2127480b871f0a221cbc7f58c690112139c80783bf08420e341c3841703d1018e2e883d12006018c77280412316407423a9015038a) (ReplayFast.packedGroup 6 0x8458d84a101e900ee01d90770002135402f403b89aa00ec24c800100bf009c02f403b89aa003401d8007029e02fc2b6403b89aa009c01080670076031c256403b801a0f8408384130a490036000803b091a003201dc6e10a621bcc280836303561da487d8005105d0036298800d00764774417876900a2028201dc24121d200ea006c081014a01dc00640a5800a477414940818a6241dc1208293020a00ec00282f712e2081428480e10101003629884ad08e6109422c91dd0b76003407a40778a6220bc3b483630de6117422d808d00ee02942068066814b3ba416d82dd1ff23d64097909919ce408c6f2822b1f55028626c84db011a0d1403c4091882238b2046c091011a4774033409185260014033808d811a024204dc403006d02361e49077079609f2018d157000200840188067006e0f240358266806300c4350406b80ce01ac038c40b006d01ae0fd801d07d5019e0338de90796017a033c06b00ce09d402f4067803a019c046406b80be41dc7ae806b1dda0b744128083205901ae0358de91ffa08fc00e902880d7004c7768171079e177403592b1205901ae009817105b63ff202fc0210bd1011e6fd80471bee004402780b0808f011c70090d100be380c6fe847b008e380401384d5249201ac6ef405f808e38042d4805f1bfa1c5c9618df900e20fe46c7405f80be01c6286801d1bfd017e2078d8e808f0e74010804680a318ac10140478bfa0a0a022c3af19aa1ca404d402d80920ad4016403d80e20a14240805e8017007400540179d6a0b2c76f400b8016011c363835c801719bc85486b50e2a00f43898045002e002c06f816310dd011e646801d078a028201cc199004d00c626e802680570dc43064027804e0a748ee800501920d72013c60d018600040108717004e00ac018851d014e39b2018c02100020304534402b804e1c5c0108001005602ec01b402b8a3239b40528047087a00da013c001004e00c45208441006d009e38b80210b2e030c0008005014e39b402886e1004e138c2698da104ee439c0698038804f1c5c01080010e2600ac1778129004e030471640c38002020605f803680770b8c01d40739ad620dc02c40538baa04c2001c081081601cc02980030032207c1e4801103fe08c4412408180e6014c0018019103e013c00880811c720b4473b408180e6013c04083c900061c542d78c73080e10e2029c0030e2a013c00880531c96101c727405388160044001871508123e5a01cc8ed1681005e00b8052801b003401c402d801a00b200ac00d0029030600680c0817f003427940bd801a10d205dc00d0df102e6006866c816f003419140b5801a246a057c00d123d02b60068936815700344a140a3801a24f2049c00d1225023e006894081130034497407f801a24c203dc00d124901d6006897880d300344bb405b801a25ba02bc00d12f90156006895e808f00344954031801a24a2017c00d1311008600680ae802f005c006c00d005e00841a2800d005e008419d80010c0e0d8c1b586e30eca486c018834b07e21b3c11440318c0e00bc4468201006200fc14580bd00d2050a010c3fb03c6003400280210aa200c40a1803e806307941fd80312202137430381a90372065c03a804f045206d48418229001a00141fd825f00ad00c626e80308087189c0214031882e0032007c5350bea096a006c01d03520eca001c49f000614fc26e91248007127c03d804f003a16bc6398003051e137427186c7001a024c044400d893e01ec02785af18e6207c03f800380b6003c006800b0782127c2d78571018613740018031184a0a1c1f38055008e10b40d584ce80ff023c03f85bf08163c840a98e1e8127028c04983b507821642051c49f0a55024e40f809300fe028c2a5840b087102264cf899b133217fc04440a39e420b5c7cb407f80fe4132047ce351cfe054c6c9407381020ed2008c01100e501c600380708107127c047407b9846318a039c60d00f601cc1e0808280f716ac3b384d509ba066c1ab802a800701ec31084cd00050286271801307a101d66d491e301dd01be0378743028a172406b402780ea009a04cc5e31e49024e252853e811b03a494d407f80fe102c204905a80ff3a0c2038e7e80f306ec030c2db059e3b7a015c04f079601e403f802b07920014030811107560fcc6fc8dbb046a384203fc07f000a013c1e58081076a0f2417e840900c101fe03c83cb009e38546c883fd0756383a03cc5ab224200140278ef7079601fc1e48061011a013c03f80931dee0fcc1d58078812700147218f6f08120fcc7b88f6d0e2e1152046cf911ede0b6c75e407f879200140fd877480f33e2416d8eba80c301840bf4075823e13aa01cc093007101560db81af00ea140200ec0010039014e45180de805b00b400a8af700a604d4024854f12e5014e2688b2e805b138c4ec4015805a13741be84b104a60124268801500a628a409a83751b4d014e25884dd06fa094c056802d002a046c024844306fa094c6d3883d107620fc3c68795028e048c0d081a502ae03540c6401582520df41298a2d02360052016c4b1005a0cd434f80aa805b0df41298951061e02d40554015802a00b2024c04900f2014a016c06d005a367a024ca2f009225d45a3807f00aa2cfa03fc4dd09be0262029c04915f2014c4ed84df145e2cfc2908af9167e)) (q (ReplayFast.packedGroup 5 0x7e26e802b007e0124220806900f6137c2658759017202d402d81c90652007c1b3402d80b235ac2b1802d00e606cc2c18096805b0be4155803f0816106a015c0050072137c26a84dd000e02ca014c02f015e015c18b8054803f001c00a80248033001c01240158c5a01da007c3ff019200841e583cf071e357411d8016801700944d889ad0baa07640224007800e003c3068018800f136c01080290016001c00f80150056117c05883c900e2017a015c4e30cf600540058021003a00a42f08007003e1c54217847d0a823234038835c803f001c00a801e8053008400a816b0062002c0b5816d00961822005c00b00330084016400ba5c2001c100800b001e183400b400ba0ee006400580150a1a00a40038779005500a60039146803300640978007013500660038015001600a47ff82d51fce080400c401589be009a005c00b004e137c03c400b840200d40058014806b0a14028800700160184224402d800e005a00ac007022e0b6c046400b800e002c893802a8017005491680150d8e002c258801d0969002e00a800b0d8e00b4638860909c60d9439f83a901ae09fc037402da45a005600a84e3001d0056032802d0962001c03384d9006a0052016c00700ce010483b84dd09c6136401a80490c0201d40168afc808331c400380670e7e01942a08411043500f61e78030806b001c2fe803d014e11b42fe800700821504035847b006a10bc4cb8c35009901060038041014901ae2fe80070a8201ac2088e40807b32bc458803d06920212058c5e109021502053c00703b902962369171233a04fa03cc00f0c190196003803a803f019c3018048802f00ec2f4400f800e003c08b8017014a003c00b800d0ab6001c30180668033014400f4017800e005c83b850d01fd005e010800f000e1c5405382cd05ae00647a5400f817e003c003802900ca005c032800b0bb20194003850d1c5a41dc0a54065801e00a40038293011a01e405880a500a20a12007c007000a02ec03380c101862b641008eb50482098c0328ed713ea0d443b4800e8187001c00280671c5a178483b84111dc5030600383090e2a008405340bba25a02ea05fd0bb0177003409440b18612001c10083df111a005e00c8016814f00ec07a8005057d00ae01d80f4802300840008037002200aa04dc09b00e208a40049077232248b4212409b800a026c0334071800a019c01b803b04ce01c40fe800500ce00dc313802480e300ec0028067006e100c804403b8076019c0088036807701c41e4804f00760f2c1f540a185ba0232040c1fb06b901de313806680bf00ec1e5835c8077031c1da400d8002135401d800d004e) (q (ReplayFast.packedGroup 4 0x48b425a400d8cb60032005c06d0015001600a8001000a04bc04d4015800200148ee8201000e00cc0184005803a000401d8007004a00cc0178005002a00fa007c00f05bd00ee0078f5a8073003c1214035801e36d2017c00f1e9900867af800f80220074007822f046200ba007c01d0042003c0fd803509f608dc0314035804207ec00e8680805f0084007844a804300841e4800f03f60d740108083002200841e4800f03f600041bb8237089900860088021005e1b1c04f801d027608a2017c01d001e0202010c021006a00bc002800100ce0284048403583f60004239402f801e07ec072822f0525005e00b843d21c220f4078886700f900a6036802e802f07640ea802c8023000400b82750022022a00bc00f002e00f41ae4017807a026a008c01709ba137c01e800f013600447fd838b004239bc06e80b68023127400b803700220054024803d01360e2c01084df0996137414681410051005e0138021002d000e00180210c1a000400b40318076451a017c019005a110401f402d800e024a015c6850636014a00fc013008d000e26a800f0056137400f84df007e00b41da804f00060f041e4802f0252110402180b9013100be094855b004a1124043809d0cc602f2016c02b003e137c094802f040a0084265802c805f1c54015802100b1) (ReplayFast.packedGroup 3 0xc0048007000a00640518013000212c404785d5064e002c1998089002202ac1b080e700fe143c007800d0159002e00980270015004e00c80070012028c0168015011e00042ea8331002d00463308011232244b401040118dda1984046922d22f600ea004c0190002002422180368013001400c80070012009c0058333061212c40008a9b14c21754015886d0f5200e4104801d0451002e0028007002212c4000801b083e05ec017820100610026009800b0052000401a9191000202a401a8009025e08a2005c019000e005404a8001004e007400f802300150056002876d00ba0cd4349801d0da2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29656 : (runProg 6 (evenMask 217) (s29656,get4 s29656 0) p29656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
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
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h78 h84 h86 h88 h90 h94 h100 h102 h104 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R Z7523 u88 88),(R u1 Z3 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5077 u78 78) u86 86),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u38 Z1935 38),Z6131,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2768,Z6827,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R Z7800 u104 104),(R u1 Z195 1)⟩,⟨Z1171,(R Z5393 u86 86),Z1171,Z1171⟩,⟨Z2156,Z6264,Z2156,Z2156⟩,⟨(R Z3017 u90 90),Z6979,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4664 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1389,Z5739,Z1389,Z1389⟩,⟨Z2344,(R Z6544 u104 104),Z2344,Z2344⟩,⟨(R u94 Z3212 94),Z7114,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4894,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1629 u30 30),(R Z5976 u88 88),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2533 113),Z6708,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7254,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7556 u88 88),(R u65 Z31 65)⟩,⟨(R u20 Z975 20),(R Z5165 u78 78),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2016,Z6163,Z2016,Z2016⟩,⟨(R u127 Z2850 127),Z6881,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z261,Z4042,Z261,Z261⟩,⟨Z1192,(R (R Z5416 u86 86) u120 120),Z1192,Z1192⟩,⟨(R u108 Z2177 108),(R Z6356 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3071,(R Z7020 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u26 Z478 26),Z4749,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1406 26),Z5826,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u38 Z2363 38),Z6588,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3235 63),Z7168,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4937 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1752 100),Z6014,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2568 113),Z6735,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3463,(R Z7293 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,Z7646,(R u65 Z69 65)⟩,⟨(R u20 Z991 20),(R (R Z5187 u78 78) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u38 Z2046 38),Z6196,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2921 49),(R Z6903 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4270 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1282 u90 90),(R Z5496 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2229,(R Z6400 u88 88),Z2229,Z2229⟩,⟨Z3110,Z7049,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),(R Z4797 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5848,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2401,Z6623,Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z7190,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4999 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6046 u88 88),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2621 113),Z6761,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3566,Z7361,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,Z7687,(R u65 Z128 65)⟩,⟨Z1082,(R Z5348 u86 86),Z1082,Z1082⟩,⟨Z2122,Z6224,Z2122,Z2122⟩,⟨(R u26 Z2978 26),Z6945,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z372,Z4506,Z372,Z372⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5660 u120 120),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u108 Z2287 108),Z6456,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3153 127),(R Z7083 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4857,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 Z1530 94),(R Z5872 u120 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u108 Z2492 108),Z6664,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3273 63),Z7215,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z791 79),Z5042,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1912,Z6092,Z1912,Z1912⟩,⟨(R u49 Z2706 49),(R Z6796 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,Z7432,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R Z7528 u88 88),(R u65 Z19 65)⟩,⟨Z917,(R (R Z5083 u78 78) u86 86),Z917,Z917⟩,⟨(R u38 Z1939 38),Z6138,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6845,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z212 1),Z3886,(R Z7821 u104 104),(R u1 Z212 1)⟩,⟨(R Z1179 u88 88),(R (R Z5400 u86 86) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2164 108),Z6284,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3035 63),(R Z6994 u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4694,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R Z5744 u120 120),Z1394,Z1394⟩,⟨Z2349,Z6556,Z2349,Z2349⟩,⟨(R u94 Z3216 94),Z7131,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z680,(R Z4901 u120 120),Z680,Z680⟩,⟨(R u94 Z1645 94),Z5984,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2537 113),Z6714,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3432,Z7271,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R Z7564 u88 88),(R u1 Z39 1)⟩,⟨(R u20 Z979 20),(R Z5172 u78 78),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2025 u104 104),Z6168,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2872,Z6885,Z2872,Z2872⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4080,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1196,Z5456,Z1196,Z1196⟩,⟨Z2181,(R Z6370 u88 88),Z2181,Z2181⟩,⟨Z3093,Z7032,Z3093,Z3093⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4764 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1410 26),Z5834,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2367,Z6596,Z2367,Z2367⟩,⟨(R u63 Z3241 63),Z7172,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4945 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1782,Z6022,Z1782,Z1782⟩,⟨(R u113 Z2572 113),Z6742,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3515,(R (R Z7313 u88 88) u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,Z7651,(R u1 Z89 1)⟩,⟨Z1031,(R Z5314 u86 86),Z1031,Z1031⟩,⟨Z2084,Z6203,Z2084,Z2084⟩,⟨(R u113 Z2943 113),(R Z6910 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4298 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R Z5507 u120 120),Z1287,Z1287⟩,⟨(R u108 Z2272 108),Z6411,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3114 108),(R Z7054 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4807,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,Z5853,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6639 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),Z7201,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z759 15),Z5010,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6056,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2633 113),Z6766,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,(R Z7380 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3861,(R Z7750 u104 104),(R u20 Z149 20)⟩,⟨Z1089,(R Z5359 u86 86),Z1089,Z1089⟩,⟨Z2134,Z6230,Z2134,Z2134⟩,⟨Z2992,(R Z6951 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z378,(R Z4542 u120 120),Z378,Z378⟩,⟨Z1356,(R Z5705 u120 120),Z1356,Z1356⟩,⟨Z2300,(R Z6467 u104 104),Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R Z7091 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z605,Z4879,Z605,Z605⟩,⟨(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),Z5903,(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94)⟩,⟨(R u49 Z2511 49),Z6691,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),Z7226,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z810 u78 78),Z5046,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1922 u102 102),Z6100,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6804 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R Z7491 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R Z7542 u88 88),(R u65 Z23 65)⟩,⟨(R Z965 u84 84),(R (R Z5087 u78 78) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1943 38),(R Z6144 u104 104),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6860,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3998,(R Z7830 u104 104),(R u65 Z226 65)⟩,⟨Z1184,(R (R Z5405 u86 86) u120 120),Z1184,Z1184⟩,⟨Z2169,(R Z6294 u88 88),Z2169,Z2169⟩,⟨(R u127 Z3050 127),Z6999,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4733 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1398 26),(R Z5751 u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u38 Z2353 38),Z6563,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3220,(R Z7145 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R Z694 u30 30),(R Z4906 u78 78),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5994,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6724 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R Z7277 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7596,(R u1 Z45 1)⟩,⟨(R u20 Z983 20),(R Z5176 u78 78),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u38 Z2032 38),(R Z6179 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2881,Z6891,Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4116,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u20 Z1200 20),(R Z5461 u120 120),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2203,(R Z6379 u88 88),Z2203,Z2203⟩,⟨(R Z3097 u44 44),Z7037,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z512,(R Z4787 u86 86),Z512,Z512⟩,⟨(R u20 Z1414 20),(R Z5840 u120 120),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2380,(R Z6604 u104 104),Z2380,Z2380⟩,⟨(R u127 Z3248 127),Z7176,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4950 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),Z6028,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2576 113),Z6748,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3530,(R Z7319 u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R Z7671 u104 104),(R u1 Z103 1)⟩,⟨(R Z1070 u86 86),(R Z5320 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2105,(R Z6208 u104 104),Z2105,Z2105⟩,⟨(R u113 Z2953 113),Z6916,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4310 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1296 26),Z5634,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6423 u104 104),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3119,Z7062,Z3119,Z3119⟩⟩,⟨⟨Z576,Z4831,Z576,Z576⟩,⟨(R u94 Z1478 94),Z5858,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6644 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7206 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z5033 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6071,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2647,(R Z6772 u104 104),Z2647,Z2647⟩,⟨Z3589,Z7395,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z172,Z3868,Z7757,Z172⟩,⟨(R Z1102 u30 30),(R Z5366 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2142,(R Z6240 u88 88),Z2142,Z2142⟩,⟨Z3003,(R Z6957 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R Z401 u104 104),Z4634,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1366,(R Z5729 u120 120),Z1366,Z1366⟩,⟨Z2328,Z6488,Z2328,Z2328⟩,⟨(R Z3199 u30 30),Z7095,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u108 Z611 108),Z4884,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5942,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z7234,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5051 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1927 38),Z6106,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2733 113),Z6815,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3642,(R Z7499 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R (R Z7549 u88 88) u104 104),(R u65 Z27 65)⟩,⟨(R u20 Z971 20),(R (R Z5124 u78 78) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1978,Z6155,Z1978,Z1978⟩,⟨(R u63 Z2826 63),(R Z6867 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4018,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u20 Z1188 20),(R (R Z5412 u86 86) u120 120),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u108 Z2173 108),Z6327,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3061 127),Z7014,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4740,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u20 Z1402 20),(R Z5820 u120 120),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u38 Z2359 38),(R Z6575 u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3224,(R Z7156 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z726 15),(R Z4917 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6000,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2547 49),Z6730,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,Z7289,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z7630,(R u65 Z65 65)⟩,⟨(R u20 Z987 20),(R (R Z5180 u78 78) u120 120),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2039,Z6186,Z2039,Z2039⟩,⟨Z2885,Z6899,Z2885,Z2885⟩⟩,⟨⟨(R u15 Z309 15),(R Z4174 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z5490,Z1235,Z1235⟩,⟨(R u108 Z2217 108),(R Z6391 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3105 108),Z7043,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4793 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1439,(R Z5844 u120 120),Z1439,Z1439⟩,⟨(R Z2397 u78 78),Z6616,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u127 Z3252 127),Z7185,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4984,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1797 100),Z6034,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2596 49),Z6752,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3540,(R Z7355 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,Z7682,(R u65 Z117 65)⟩,⟨Z1075,(R Z5325 u86 86),Z1075,Z1075⟩,⟨Z2110,Z6219,Z2110,Z2110⟩,⟨Z2961,(R Z6932 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z359,(R Z4460 u120 120),Z359,Z359⟩,⟨(R u26 Z1303 26),(R Z5640 u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6444,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3138 63),Z7070,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4846 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1482 94),Z5864,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2476 u44 44),(R Z6652 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3269 63),(R Z7211 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z767 15),Z5038,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1886,Z6086,Z1886,Z1886⟩,⟨(R u100 Z2681 100),(R Z6779 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3614,(R (R Z7404 u88 88) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3876,Z7766,(R u100 Z182 100)⟩,⟨Z1153,(R (R Z5370 u86 86) u120 120),Z1153,Z1153⟩,⟨Z2146,Z6248,Z2146,Z2146⟩,⟨(R Z3013 u90 90),Z6970,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4658,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1375,(R Z5735 u120 120),Z1375,Z1375⟩,⟨Z2340,Z6536,Z2340,Z2340⟩,⟨(R Z3203 u30 30),Z7108,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z622 15),Z4888,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5963,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6703,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z7249,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5055 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1931 38),Z6118,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2744 113),Z6821,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,(R Z7508 u88 88),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R (R Z7524 u88 88) u104 104),(R u1 Z5 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5080 u78 78) u86 86),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u38 Z1936 38),Z6132,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2769 38),Z6828,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3881,(R Z7801 u104 104),(R u1 Z199 1)⟩,⟨Z1174,(R (R Z5394 u86 86) u120 120),Z1174,Z1174⟩,⟨(R Z2159 u44 44),(R Z6268 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3024 63),Z6980,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4678,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R Z5740 u120 120),Z1390,Z1390⟩,⟨Z2345,Z6547,Z2345,Z2345⟩,⟨(R u94 Z3213 94),Z7115,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4895 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u30 30),Z5978,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2534 113),Z6711,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,Z7255,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R Z7561 u88 88),(R u65 Z34 65)⟩,⟨(R u20 Z976 20),(R Z5166 u78 78),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2019,Z6164,Z2019,Z2019⟩,⟨(R u127 Z2852 127),Z6882,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4058 u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u20 Z1193 20),(R Z5417 u86 86),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u108 Z2178 108),(R Z6363 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3082,(R Z7021 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z481,(R (R Z4752 u78 78) u86 86),Z481,Z481⟩,⟨(R u26 Z1407 26),Z5827,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2364,Z6591,Z2364,Z2364⟩,⟨(R u63 Z3237 63),Z7169,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4939 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1754 100),Z6016,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2569 113),Z6736,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,(R Z7307 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7648,(R u65 Z70 65)⟩,⟨(R u20 Z992 20),(R Z5188 u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2050,Z6199,Z2050,Z2050⟩,⟨(R u49 Z2929 49),Z6905,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4286 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1283 u90 90),(R Z5500 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2241,Z6402,Z2241,Z2241⟩,⟨(R u108 Z3111 108),Z7050,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4798 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1445 u84 84),Z5849,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6624,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7195 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5005,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6048 u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2622 113),Z6762,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3569,(R Z7370 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R Z7741 u104 104),(R u65 Z129 65)⟩,⟨Z1083,(R (R Z5349 u86 86) u120 120),Z1083,Z1083⟩,⟨Z2130,Z6226,Z2130,Z2130⟩,⟨(R u26 Z2981 26),(R Z6946 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z374,Z4530,Z374,Z374⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z5690 u120 120),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6460,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3154 127),(R Z7085 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z599,Z4876,Z599,Z599⟩,⟨(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),Z5883,(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94)⟩,⟨(R u108 Z2493 108),Z6667,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3274 63),(R Z7220 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z792 79),Z5043,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1918 u102 102),Z6095,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),(R (R Z6799 u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,(R Z7472 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R Z7529 u88 88),(R u65 Z20 65)⟩,⟨(R u20 Z922 20),(R (R Z5084 u78 78) u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u38 Z1940 38),Z6139,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6846,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3974,(R Z7827 u104 104),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),(R Z5401 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2165 108),Z6288,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3037 63),Z6995,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4710 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1395 26),(R Z5747 u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u38 Z2350 38),Z6558,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3217,Z7133,Z3217,Z3217⟩⟩,⟨⟨Z689,(R Z4902 u120 120),Z689,Z689⟩,⟨(R Z1657 u88 88),Z5990,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2538 113),Z6715,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3433,(R Z7274 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R Z7565 u88 88),(R u1 Z40 1)⟩,⟨(R u20 Z980 20),(R Z5173 u78 78),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2027 u104 104),Z6170,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2875,Z6886,Z2875,Z2875⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4106,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1197,Z5457,Z1197,Z1197⟩,⟨Z2182,(R Z6372 u88 88),Z2182,Z2182⟩,⟨(R Z3094 u44 44),Z7034,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4765 u78 78) u120 120),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u20 Z1411 20),(R Z5835 u120 120),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u38 Z2368 38),Z6599,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3242 63),Z7173,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4947 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1783,Z6023,Z1783,Z1783⟩,⟨(R u113 Z2573 113),Z6745,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3517,(R Z7316 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R Z7660 u104 104),(R u1 Z91 1)⟩,⟨Z1032,(R Z5315 u86 86),Z1032,Z1032⟩,⟨Z2095,Z6204,Z2095,Z2095⟩,⟨(R u113 Z2946 113),Z6913,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4302 u86 86) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1290 26),(R Z5605 u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6416,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3115,Z7058,Z3115,Z3115⟩⟩,⟨⟨Z562,(R Z4810 u120 120),Z562,Z562⟩,⟨(R Z1468 u30 30),(R Z5854 u120 120),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6640 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7202 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z760 15),Z5029,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6063,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2634 113),Z6767,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3577,(R Z7381 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3863,(R Z7751 u104 104),(R u20 Z155 20)⟩,⟨Z1092,(R (R Z5360 u86 86) u120 120),Z1092,Z1092⟩,⟨Z2135,Z6231,Z2135,Z2135⟩,⟨Z2994,(R (R Z6952 u88 88) u104 104),Z2994,Z2994⟩⟩,⟨⟨Z380,(R Z4544 u120 120),Z380,Z380⟩,⟨Z1362,Z5725,Z1362,Z1362⟩,⟨Z2313,Z6472,Z2313,Z2313⟩,⟨Z3175,(R Z7092 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u108 Z606 108),(R Z4880 u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),Z5907,(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94)⟩,⟨(R u49 Z2515 49),Z6692,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),Z7228,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z811,Z5047,Z811,Z811⟩,⟨Z1923,Z6102,Z1923,Z1923⟩,⟨(R u113 Z2727 113),(R Z6805 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3637,(R (R Z7494 u88 88) u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R Z7544 u88 88),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R Z5095 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1944 38),Z6147,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2806,Z6861,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z227 65),Z4002,(R Z7831 u104 104),(R u65 Z227 65)⟩,⟨Z1185,(R Z5408 u86 86),Z1185,Z1185⟩,⟨Z2170,(R Z6296 u88 88),Z2170,Z2170⟩,⟨(R u127 Z3051 127),Z7000,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4735 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1399 20),Z5817,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u38 Z2356 38),Z6567,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u94 Z3221 94),Z7151,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4910 u78 78),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5995,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),Z6727,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,Z7279,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,Z7611,(R u65 Z62 65)⟩,⟨(R u20 Z984 20),(R Z5177 u78 78),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u38 Z2033 38),(R Z6180 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2882,Z6895,Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R (R Z4126 u78 78) u86 86),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R u20 Z1201 20),Z5481,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2211 u44 44),(R Z6380 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3099,Z7038,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z518 15),(R Z4788 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1426,Z5841,Z1426,Z1426⟩,⟨Z2386,Z6607,Z2386,Z2386⟩,⟨(R u127 Z3249 127),Z7178,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4959,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),Z6030,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2577 113),Z6749,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3531,Z7329,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R Z7672 u104 104),(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),(R Z5321 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2107,Z6211,Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R Z6918 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z4426,Z353,Z353⟩,⟨(R u26 Z1297 26),(R Z5635 u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6436,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3124,Z7065,Z3124,Z3124⟩⟩,⟨⟨Z579,Z4834,Z579,Z579⟩,⟨(R u94 Z1479 94),Z5859,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2454,(R Z6647 u104 104),Z2454,Z2454⟩,⟨(R u63 Z3266 63),(R Z7207 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z764 15),Z5035,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,(R Z6075 u104 104),Z1871,Z1871⟩,⟨(R u20 Z2656 20),Z6776,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3591,Z7396,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3873,Z7758,(R u100 Z174 100)⟩,⟨Z1129,(R Z5367 u86 86),Z1129,Z1129⟩,⟨Z2143,Z6242,Z2143,Z2143⟩,⟨Z3005,(R Z6958 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4638 u120 120),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1369,Z5732,Z1369,Z1369⟩,⟨Z2329,Z6490,Z2329,Z2329⟩,⟨(R Z3200 u30 30),Z7099,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z612,Z4885,Z612,Z612⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5947,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6699,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,Z7235,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5052,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1928 38),Z6108,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2738 113),Z6816,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,(R Z7500 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3699,(R (R Z7550 u88 88) u104 104),(R u65 Z28 65)⟩,⟨(R u20 Z972 20),(R Z5131 u78 78),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1983,Z6156,Z1983,Z1983⟩,⟨(R u127 Z2846 127),Z6873,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4034,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u20 Z1189 20),(R Z5413 u86 86),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u108 Z2174 108),Z6340,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3062 127),(R Z7016 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4744,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u20 Z1403 20),Z5822,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2360,(R Z6576 u104 104),Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R Z7157 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4918 u78 78) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6003 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),Z6731,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,Z7290,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7631,(R u65 Z66 65)⟩,⟨(R u20 Z988 20),(R Z5181 u78 78),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2040,Z6188,Z2040,Z2040⟩,⟨Z2912,Z6900,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4180 u78 78) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1236 26),(R Z5491 u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2218 108),(R Z6392 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3106,Z7045,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z543 79),(R Z4794 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5845,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6618,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3253 127),Z7186,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4988 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1798 100),Z6035,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2597 49),Z6756,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3550,Z7356,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,Z7683,(R u65 Z118 65)⟩,⟨Z1077,(R Z5326 u86 86),Z1077,Z1077⟩,⟨Z2115,Z6220,Z2115,Z2115⟩,⟨Z2965,Z6934,Z2965,Z2965⟩⟩,⟨⟨Z365,Z4466,Z365,Z365⟩,⟨(R u26 Z1304 26),Z5643,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6446,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3140 63),Z7080,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4852,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1483 94),(R Z5866 u120 120),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2477 u44 44),Z6659,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3270 63),(R Z7212 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z5039 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1891,Z6087,Z1891,Z1891⟩,⟨(R u100 Z2687 100),Z6791,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3615,(R Z7408 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3877,Z7767,(R u100 Z185 100)⟩,⟨Z1154,(R Z5371 u86 86),Z1154,Z1154⟩,⟨Z2153,Z6255,Z2153,Z2153⟩,⟨(R Z3014 u90 90),Z6972,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z406,Z4660,Z406,Z406⟩,⟨Z1376,Z5736,Z1376,Z1376⟩,⟨Z2341,Z6539,Z2341,Z2341⟩,⟨Z3208,Z7110,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z633 15),Z4890,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5964,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6704,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,(R Z7250 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z864,(R (R Z5073 u78 78) u86 86),Z864,Z864⟩,⟨(R u38 Z1932 38),Z6120,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2745 113),(R Z6822 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R Z7509 u88 88),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R Z7525 u88 88),(R u1 Z9 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5081 u78 78) u86 86),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1937 38),Z6135,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2773 38),(R Z6841 u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3882,Z7813,(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),(R Z5398 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2162 u44 44),Z6272,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3025 63),Z6981,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z5742,Z1392,Z1392⟩,⟨Z2347,Z6548,Z2347,Z2347⟩,⟨Z3214,Z7116,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z659 79),(R Z4898 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1631,Z5980,Z1631,Z1631⟩,⟨(R u113 Z2535 113),Z6712,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3399,(R Z7265 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7562 u88 88),Z35⟩,⟨(R u20 Z977 20),(R Z5168 u78 78),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2022,Z6166,Z2022,Z2022⟩,⟨(R Z2855 u120 120),Z6883,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u38 Z263 38),Z4070,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u20 Z1194 20),(R Z5440 u120 120),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2179,(R Z6364 u88 88),Z2179,Z2179⟩,⟨Z3086,Z7026,Z3086,Z3086⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4761 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 (R u20 Z1408 20) 26),(R Z5832 u120 120),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨(R u38 Z2365 38),Z6592,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3238 63),Z7170,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4940 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1763 u102 102),Z6019,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2570 113),Z6738,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3467,(R Z7308 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,Z7649,(R u65 Z71 65)⟩,⟨Z1023,(R Z5189 u78 78),Z1023,Z1023⟩,⟨(R Z2055 u36 36),Z6200,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2932 49),Z6907,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4288 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1285 u90 90),(R Z5503 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2269 108),Z6404,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3112,Z7051,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z555 79),Z4802,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5850 u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6627,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),Z7199,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z757 79),Z5008,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6050,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2624 113),Z6763,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,Z7374,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,Z7744,(R u65 Z130 65)⟩,⟨Z1086,(R Z5350 u86 86),Z1086,Z1086⟩,⟨Z2131,Z6227,Z2131,Z2131⟩,⟨(R u26 Z2984 26),(R Z6947 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z375,Z4532,Z375,Z375⟩,⟨Z1343,Z5694,Z1343,Z1343⟩,⟨(R u108 Z2291 108),Z6464,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3162 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4877,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5887,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R Z2504 u104 104),Z6671,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3291 127),Z7223,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z5044 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1919 u102 102),Z6096,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2713 49),(R Z6802 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3620,Z7486,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R Z7530 u88 88),(R u65 Z21 65)⟩,⟨Z961,(R (R (R Z5085 u78 78) u86 86) u120 120),Z961,Z961⟩,⟨(R u38 Z1941 38),Z6140,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6847,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3986 u86 86),(R Z7828 u104 104),(R u65 Z221 65)⟩,⟨Z1181,(R Z5402 u86 86),Z1181,Z1181⟩,⟨(R u108 Z2166 108),Z6290,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3045 127),Z6997,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4722 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 (R u20 Z1396 20) 26),Z5748,(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2351,Z6559,Z2351,Z2351⟩,⟨(R u94 Z3218 94),Z7135,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z692 u30 30),Z4903,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5991,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6717 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,(R Z7275 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,(R Z7566 u88 88),(R u1 Z42 1)⟩,⟨(R u20 Z981 20),(R Z5174 u78 78),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z2028 u104 104),Z6172,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2878,(R Z6887 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4110 u120 120),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1198,Z5458,Z1198,Z1198⟩,⟨Z2187,(R (R Z6375 u88 88) u104 104),Z2187,Z2187⟩,⟨(R Z3095 u44 44),Z7035,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4784 u86 86),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u20 Z1412 20),Z5838,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2375,Z6600,Z2375,Z2375⟩,⟨(R u63 Z3244 63),(R Z7174 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4948 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1785,Z6024,Z1785,Z1785⟩,⟨(R u113 Z2574 113),Z6746,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3527,(R Z7317 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R Z7669 u104 104),(R u1 Z92 1)⟩,⟨Z1046,(R Z5316 u86 86),Z1046,Z1046⟩,⟨Z2096,(R Z6206 u104 104),Z2096,Z2096⟩,⟨(R u113 Z2947 113),Z6914,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4304 u86 86) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1291 26),Z5606,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2274 108),Z6418,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3116 108),Z7060,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z565,Z4811,Z565,Z565⟩,⟨(R Z1470 u30 30),Z5855,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6642 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3262 127),(R Z7203 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z761 15),Z5030,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1860 100),Z6067,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2635 113),Z6769,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3578,(R Z7382 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3864,(R Z7752 u104 104),(R u20 Z158 20)⟩,⟨Z1095,(R Z5361 u86 86),Z1095,Z1095⟩,⟨Z2136,Z6232,Z2136,Z2136⟩,⟨Z2997,(R Z6955 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z390,Z4548,Z390,Z390⟩,⟨Z1363,Z5726,Z1363,Z1363⟩,⟨Z2319,Z6478,Z2319,Z2319⟩,⟨Z3177,(R Z7093 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u108 Z607 108),Z4881,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5915,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2516 49),Z6694,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3297 127),Z7230,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5048 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1925 38),Z6103,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2731 113),Z6808,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3639,(R Z7497 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R (R Z7546 u88 88) u104 104),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R Z5099 u78 78) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1948 38),Z6148,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z2814 63),(R Z6865 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4006,Z7839,(R u65 Z232 65)⟩,⟨Z1186,(R (R Z5409 u86 86) u120 120),Z1186,Z1186⟩,⟨Z2171,Z6311,Z2171,Z2171⟩,⟨(R u127 Z3056 127),(R Z7009 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4736,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5818,Z1400,Z1400⟩,⟨(R u38 Z2357 38),Z6568,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u94 Z3222 94),(R Z7154 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4914 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5996,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),Z6728,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,Z7287,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R Z7617 u104 104),(R u65 Z63 65)⟩,⟨(R u20 Z985 20),(R Z5178 u78 78),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u38 Z2034 38),Z6182,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2883,Z6897,Z2883,Z2883⟩⟩,⟨⟨Z300,(R Z4161 u78 78),Z300,Z300⟩,⟨Z1202,(R Z5485 u120 120),Z1202,Z1202⟩,⟨(R Z2212 u44 44),(R Z6387 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3100 108),(R Z7039 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4791 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1427,Z5842,Z1427,Z1427⟩,⟨(R Z2395 u102 102),Z6614,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3250 127),Z7180,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4963 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),Z6031,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2593,(R Z6750 u88 88),Z2593,Z2593⟩,⟨Z3534,Z7331,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,Z7674,(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),(R Z5323 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2108,Z6212,Z2108,Z2108⟩,⟨(R u113 Z2956 113),Z6929,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z354,Z4454,Z354,Z354⟩,⟨(R u26 Z1298 26),Z5638,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6438,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u63 Z3127 63),Z7067,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z586,(R Z4835 u120 120),Z586,Z586⟩,⟨(R u94 Z1480 94),(R Z5860 u120 120),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2468,(R Z6648 u104 104),Z2468,Z2468⟩,⟨(R u63 Z3267 63),(R (R Z7208 u88 88) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z765 15),Z5036,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1873 38),(R Z6076 u104 104),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u20 Z2665 20),Z6777,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3593,(R Z7399 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z178,Z3874,Z7764,Z178⟩,⟨Z1135,(R Z5368 u86 86),Z1135,Z1135⟩,⟨Z2144,Z6244,Z2144,Z2144⟩,⟨Z3008,Z6968,Z3008,Z3008⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4653,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1370,Z5733,Z1370,Z1370⟩,⟨Z2330,Z6492,Z2330,Z2330⟩,⟨(R Z3201 u30 30),(R Z7100 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z618,(R Z4886 u120 120),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5959,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6700,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,Z7236,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5053,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1929 38),(R Z6115 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2739 113),Z6817,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3645,(R Z7502 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3701,(R (R Z7551 u88 88) u104 104),(R u65 Z29 65)⟩,⟨(R u20 Z973 20),(R Z5141 u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2001,Z6159,Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z6878,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4038 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1190,(R Z5414 u86 86),Z1190,Z1190⟩,⟨(R u108 Z2175 108),(R Z6352 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3063 127),(R Z7018 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,Z4747,Z472,Z472⟩,⟨Z1404,Z5823,Z1404,Z1404⟩,⟨Z2361,Z6580,Z2361,Z2361⟩,⟨(R u63 Z3233 63),Z7159,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4919 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨(R u49 Z2550 49),Z6732,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,Z7291,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,Z7632,(R u65 Z67 65)⟩,⟨(R u20 Z989 20),(R Z5183 u78 78),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u38 Z2044 38),Z6194,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2917 49),Z6901,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4254 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1273,Z5492,Z1273,Z1273⟩,⟨(R u108 Z2219 108),(R Z6395 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3107 108),(R Z7046 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4795 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5846,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6619,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3254 127),Z7187,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4989,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,Z6036,Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R Z6757 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3563,Z7359,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,Z7685,(R u65 Z126 65)⟩,⟨Z1079,(R Z5341 u86 86),Z1079,Z1079⟩,⟨Z2116,Z6222,Z2116,Z2116⟩,⟨Z2968,Z6943,Z2968,Z2968⟩⟩,⟨⟨Z366,Z4470,Z366,Z366⟩,⟨(R u26 Z1308 26),(R Z5647 u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6448,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3151 127),Z7081,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4853,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1490,(R Z5869 u120 120),Z1490,Z1490⟩,⟨Z2478,Z6660,Z2478,Z2478⟩,⟨(R u63 Z3271 63),(R Z7213 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z789 79),Z5040,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1897,Z6088,Z1897,Z1897⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6793 u88 88),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3616,(R Z7409 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3878,Z7768,(R Z188 u84 84)⟩,⟨Z1167,(R Z5372 u86 86),Z1167,Z1167⟩,⟨Z2154,Z6256,Z2154,Z2154⟩,⟨(R Z3015 u90 90),(R Z6975 u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4661 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1377,Z5737,Z1377,Z1377⟩,⟨Z2342,Z6540,Z2342,Z2342⟩,⟨(R u94 Z3210 94),(R Z7111 u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4891 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,Z5968,Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6706,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z7251,Z3351,Z3351⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z5075 u78 78) u86 86),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u38 Z1933 38),Z6123,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2753,Z6825,Z2753,Z2753⟩,⟨Z3661,(R Z7510 u88 88),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R Z7527 u88 88),(R u1 Z18 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5082 u78 78) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u38 Z1938 38),Z6136,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6842,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z211 1),Z3885,Z7815,(R u1 Z211 1)⟩,⟨(R Z1177 u88 88),(R Z5399 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2163 108),Z6280,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3030 63),Z6993,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4684 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z5743,Z1393,Z1393⟩,⟨Z2348,Z6555,Z2348,Z2348⟩,⟨Z3215,Z7117,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),Z4899,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1644 94),Z5983,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2536 113),Z6713,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,Z7269,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R Z7563 u88 88),(R u1 Z37 1)⟩,⟨(R u20 Z978 20),(R (R Z5169 u78 78) u120 120),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2024 u104 104),Z6167,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2871,Z6884,Z2871,Z2871⟩⟩,⟨⟨(R u38 Z267 38),Z4078,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u20 Z1195 20),(R Z5451 u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2180,(R Z6368 u88 88),Z2180,Z2180⟩,⟨(R Z3092 u44 44),Z7031,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4762 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 (R u20 Z1409 20) 26),Z5833,(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨(R u38 Z2366 38),Z6595,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3239 63),Z7171,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4941 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨(R u113 Z2571 113),Z6740,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3510,(R Z7310 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z7650,Z88⟩,⟨Z1025,(R (R Z5190 u78 78) u120 120),Z1025,Z1025⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z6909,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4290 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1286 u90 90),(R Z5506 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6410,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u108 Z3113 108),Z7052,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4806,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,(R Z5851 u120 120),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6631 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z7200,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z758,(R Z5009 u120 120),Z758,Z758⟩,⟨(R u100 Z1854 100),Z6051,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2632 113),(R Z6765 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3574,Z7375,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z7746,Z141⟩,⟨Z1088,(R Z5356 u86 86),Z1088,Z1088⟩,⟨Z2133,Z6228,Z2133,Z2133⟩,⟨Z2986,(R Z6949 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z377,Z4538,Z377,Z377⟩,⟨Z1355,(R Z5702 u120 120),Z1355,Z1355⟩,⟨Z2295,(R Z6466 u104 104),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z7089 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4878,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 (R (R Z1550 u78 78) u86 86) 94),Z5890,(R u94 (R (R Z1550 u78 78) u86 86) 94),(R u94 (R (R Z1550 u78 78) u86 86) 94)⟩,⟨(R u49 Z2509 49),Z6672,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3293 127),Z7224,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z794 79),Z5045,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1920 u102 102),Z6099,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2718 49),(R Z6803 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3632,(R Z7489 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R (R Z7539 u88 88) u104 104),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R Z5086 u78 78) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1942 38),(R Z6143 u104 104),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6856 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3988 u86 86),(R Z7829 u104 104),(R u65 Z225 65)⟩,⟨(R u20 Z1183 20),(R Z5404 u86 86),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2167,Z6292,Z2167,Z2167⟩,⟨(R u127 Z3049 127),Z6998,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4724 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1397 26),(R Z5750 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2352,Z6560,Z2352,Z2352⟩,⟨(R u94 Z3219 94),Z7136,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z693,(R (R Z4905 u78 78) u86 86),Z693,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5992,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z6719,Z2541,Z2541⟩,⟨Z3436,(R Z7276 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R Z7571 u104 104),(R u1 Z44 1)⟩,⟨(R u20 Z982 20),(R (R Z5175 u78 78) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2029,(R Z6178 u88 88),Z2029,Z2029⟩,⟨Z2880,Z6889,Z2880,Z2880⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z4112 u120 120),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u20 Z1199 20),Z5460,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2189,(R (R Z6376 u88 88) u104 104),Z2189,Z2189⟩,⟨(R Z3096 u44 44),Z7036,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4786 u86 86),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1413,Z5839,Z1413,Z1413⟩,⟨Z2377,(R Z6603 u104 104),Z2377,Z2377⟩,⟨(R u63 Z3247 63),Z7175,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4949 u86 86) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),Z6027,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2575 113),Z6747,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3528,(R Z7318 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R Z7670 u104 104),(R u1 Z101 1)⟩,⟨Z1063,(R Z5319 u86 86),Z1063,Z1063⟩,⟨Z2104,(R Z6207 u104 104),Z2104,Z2104⟩,⟨(R u113 Z2952 113),Z6915,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4306 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1292 26),Z5628,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2275 108),Z6419,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3117 108),(R Z7061 u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z567,Z4812,Z567,Z567⟩,⟨(R Z1471 u30 30),(R Z5857 u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6643 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7205 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z762 15),Z5032,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6068,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2636 113),Z6771,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3579,Z7387,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3866,Z7755,(R Z163 u36 36)⟩,⟨(R Z1098 u30 30),(R Z5365 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2141,Z6236,Z2141,Z2141⟩,⟨Z3002,(R Z6956 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R Z400 u88 88),Z4621,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1364,Z5728,Z1364,Z1364⟩,⟨Z2326,Z6484,Z2326,Z2326⟩,⟨Z3198,(R Z7094 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u108 Z610 108),Z4883,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5918,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2517 49),Z6695,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3300 127),(R Z7231 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5050,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1926 38),Z6104,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2732 113),(R Z6811 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3641,(R Z7498 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R (R Z7548 u88 88) u104 104),(R u65 Z26 65)⟩,⟨Z969,(R Z5120 u78 78),Z969,Z969⟩,⟨Z1977,Z6154,Z1977,Z1977⟩,⟨(R u63 Z2815 63),(R Z6866 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4008,Z7852,(R u65 Z233 65)⟩,⟨(R u20 Z1187 20),(R Z5410 u86 86),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2172,(R Z6323 u104 104),Z2172,Z2172⟩,⟨(R u127 Z3057 127),Z7012,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,Z4738,Z459,Z459⟩,⟨Z1401,Z5819,Z1401,Z1401⟩,⟨Z2358,Z6572,Z2358,Z2358⟩,⟨(R u94 Z3223 94),(R Z7155 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4916 u78 78),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5998,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),Z6729,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3454,Z7288,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7629,(R u65 Z64 65)⟩,⟨(R u20 Z986 20),(R Z5179 u78 78),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2038,Z6184,Z2038,Z2038⟩,⟨Z2884,Z6898,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z308 15),(R Z4163 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1206,Z5488,Z1206,Z1206⟩,⟨(R Z2214 u44 44),(R Z6388 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3101,Z7041,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),(R Z4792 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1430,Z5843,Z1430,Z1430⟩,⟨(R (R Z2396 u78 78) u102 102),Z6615,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3251 127),(R Z7181 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4980,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1796 100),Z6032,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2594,Z6751,Z2594,Z2594⟩,⟨Z3536,Z7340,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,Z7677,(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),(R (R Z5324 u86 86) u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2109,Z6218,Z2109,Z2109⟩,⟨(R u113 Z2958 113),Z6930,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z356,(R Z4458 u120 120),Z356,Z356⟩,⟨(R u26 Z1302 26),Z5639,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u108 Z2281 108),Z6440,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u63 Z3128 63),(R Z7068 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4836,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1481 94),Z5862,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2475 u44 44),(R Z6651 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3268 63),(R Z7209 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z766 15),Z5037,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1875 38),Z6079,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2668 u36 36),Z6778,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3613,(R Z7401 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3875,Z7765,(R u100 Z180 100)⟩,⟨Z1151,(R Z5369 u86 86),Z1151,Z1151⟩,⟨Z2145,Z6246,Z2145,Z2145⟩,⟨Z3012,Z6969,Z3012,Z3012⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4657,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1371,Z5734,Z1371,Z1371⟩,⟨Z2338,Z6535,Z2338,Z2338⟩,⟨(R Z3202 u30 30),Z7104,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),Z4887,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5960,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6702,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,Z7237,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5054 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1930 38),(R Z6116 u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2743 113),Z6819,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,(R (R Z7505 u88 88) u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3703,(R Z7553 u88 88),(R u65 Z30 65)⟩,⟨(R u20 Z974 20),(R (R Z5145 u78 78) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2015,Z6160,Z2015,Z2015⟩,⟨(R u127 Z2849 127),Z6879,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,(R Z4040 u120 120),Z247,Z247⟩,⟨Z1191,(R (R Z5415 u86 86) u120 120),Z1191,Z1191⟩,⟨(R u108 Z2176 108),(R Z6354 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3068,(R Z7019 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u26 Z475 26),(R Z4748 u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 (R u20 Z1405 20) 26),Z5824,(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨(R u38 Z2362 38),Z6587,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3234 63),Z7162,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4920 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u36 36),Z6008,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2551 49),(R Z6734 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3462,Z7292,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R Z7645 u104 104),(R u65 Z68 65)⟩,⟨(R u20 Z990 20),(R Z5186 u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u38 Z2045 38),Z6195,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2920 49),Z6902,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4262 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,Z5495,Z1274,Z1274⟩,⟨(R u108 Z2223 108),(R Z6396 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3109 108),Z7047,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4796 u86 86) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1443 u90 90),(R Z5847 u120 120),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2400 u78 78) u102 102),Z6620,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3255 127),(R Z7188 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4995,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,Z6040,Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z6760,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,Z7360,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,Z7686,(R u65 Z127 65)⟩,⟨Z1080,(R Z5345 u86 86),Z1080,Z1080⟩,⟨Z2121,Z6223,Z2121,Z2121⟩,⟨Z2977,Z6944,Z2977,Z2977⟩⟩,⟨⟨Z369,(R Z4502 u120 120),Z369,Z369⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5650 u120 120),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6455,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3152 127),(R Z7082 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4856 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1499,(R Z5870 u120 120),Z1499,Z1499⟩,⟨(R Z2479 u44 44),Z6663,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3272 63),(R Z7214 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z790 79),Z5041,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1911,Z6091,Z1911,Z1911⟩,⟨Z2700,(R Z6794 u88 88),Z2700,Z2700⟩,⟨Z3617,(R Z7410 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z194,Z3879,Z7794,Z194⟩,⟨Z1168,(R Z5390 u86 86),Z1168,Z1168⟩,⟨Z2155,Z6260,Z2155,Z2155⟩,⟨(R Z3016 u90 90),Z6978,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4663 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,Z5738,Z1381,Z1381⟩,⟨Z2343,(R Z6543 u104 104),Z2343,Z2343⟩,⟨Z3211,Z7112,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z656 79),Z4892,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1627 u30 30),Z5970,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2531 113),Z6707,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,Z7253,Z3359,Z3359⟩⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R (R Z5076 u78 78) u86 86),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u38 Z1934 38),Z6124,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2767 38),Z6826,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3663,(R Z7511 u88 88),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29656 ok29656)
