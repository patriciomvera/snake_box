import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s35970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 8707745985290935238668) (lf 57349)) (node (lf 1826971) (lf 1080983770423492698) (lf 1826971) (lf 1826971)) (node (lf 7315431437) (lf 837765193840148526) (lf 7315431437) (lf 7315431437)) (node (lf 139104396091621) (lf 1004418176631062564) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731907717) (lf 3277173) (lf 8560199058696801173524) (lf 9731907717)) (node (lf 102816082649227) (lf 8265006115321614434320) (lf 102816082649227) (lf 102816082649227)) (node (lf 1761367) (lf 8043744292016778559552) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 97862910869554) (lf 8389566565) (lf 8389566565))) (node (node (lf 44533509398537) (lf 1080971123154092056) (lf 1062942977795948586) (lf 44533509398537)) (node (lf 7852040213) (lf 837753099212242968) (lf 7852040213) (lf 7852040213)) (node (lf 138553499295962) (lf 122608834625599) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980599021) (lf 122609640030288) (lf 16980599021) (lf 16980599021))) (node (node (lf 84122774184073) (lf 1116999921649516590) (lf 1098986069003206724) (lf 84122774184073)) (node (lf 680003) (lf 8855446047466539712540) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1062972117002059788) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 9002812823478508863496) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3359055) (lf 9002956940865608237068) (lf 1335443)) (node (lf 6509830161) (lf 7084234350616960499728) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998050958) (lf 1008901980485746734) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194287) (lf 1004411579695415334) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 3408255) (lf 765702099828031524) (lf 13624254603)) (node (lf 59926672416781) (lf 1134986279256752144) (lf 59926672416781) (lf 59926672416781)) (node (lf 2040033) (lf 1080977167783460942) (lf 2040033) (lf 2040033)) (node (lf 16712130775) (lf 909834883244310596) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 1008895937198424092) (lf 107757508788272) (lf 5570453523)) (node (lf 991287) (lf 1008889885857841176) (lf 991287) (lf 991287)) (node (lf 12987084341976450695248) (lf 1004410478170505224) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1007735) (lf 1062972121699680338) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 878307492936286266) (lf 9003002008747719229510) (lf 10537361547)) (node (lf 12027736546106338197510) (lf 963870381587218476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 882786897200971796) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 9002956938666584981512) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 9002749779680795328532) (lf 11074084997)) (node (lf 1351843) (lf 819734300642869264) (lf 1351843) (lf 1351843)) (node (lf 63227757764691) (lf 9298023804341949300790) (lf 63227757764691) (lf 63227757764691)) (node (lf 111225344864161882050265136) (lf 1044940128319766570) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 702640716170477700) (lf 927848735286345744) (lf 7748515306650433257508) (lf 702640716170477700)) (node (lf 35737416622125) (lf 7084252369413516525592) (lf 35737416622125) (lf 35737416622125)) (node (lf 138003542139035) (lf 1117010363385823316) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283625) (lf 1098986069003329604) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5704458261) (lf 10939433004) (lf 990907372917112880) (lf 5704458261)) (node (lf 12550824107) (lf 819740897712635932) (lf 12550824107) (lf 12550824107)) (node (lf 106994141370981130044981282) (lf 1099000913752653832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 1099005865245966440) (lf 2023647) (lf 2023647))) (node (node (lf 10478164982626875768844) (lf 1080969474624847936) (lf 1062964968028782672) (lf 10478164982626875768844)) (node (lf 127556637982856) (lf 981890277923356716) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175145189) (lf 1004423673115541524) (lf 16175145189) (lf 16175145189)) (node (lf 3195173) (lf 9002677717688710758412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 7231925398996240449556) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 9150368766067990708240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981902380672499858) (lf 981886979388637242) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896691) (lf 122609640030256) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 783715955561054232) (lf 9003074047650059616292) (lf 11745239183)) (node (lf 133603213631667) (lf 1134990677302935576) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389369947) (lf 9150666042126304673878) (lf 8389369947) (lf 8389369947)) (node (lf 16846315739) (lf 1098987168514957382) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691175955) (lf 878301994572759086) (lf 9003056040948131495986) (lf 3691175955)) (node (lf 16913006748) (lf 819740899725983772) (lf 16913006748) (lf 16913006748)) (node (lf 7315726437) (lf 1004410478438940684) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 7748299118475156291592) (lf 8657838145) (lf 8657838145))) (node (node (lf 270351) (lf 1135020368882270286) (lf 270351) (lf 270351)) (node (lf 7315529803) (lf 1117010363385823276) (lf 7315529803) (lf 7315529803)) (node (lf 15906726091) (lf 860285396368900132) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 882782497342357516) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 909804095912099852) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 1080987068958376032) (lf 1564815) (lf 1564815)) (node (lf 12249124504285802430476) (lf 7896071250339426730030) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 138554573168874) (lf 1044940127917113380) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10268844169) (lf 3449251) (lf 1044916484390387732) (lf 10268844169)) (node (lf 1053944579064422562) (lf 927820693713305616) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14430134471) (lf 9298122889031309770816) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028069) (lf 1004423675128807474) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 82209907429036952849055752) (lf 85764860043292) (lf 8117477213021594533930) (lf 82209907429036952849055752)) (node (lf 65424633258023) (lf 8265006119719660945432) (lf 65424633258023) (lf 65424633258023)) (node (lf 138553297944732) (lf 1004379691844468744) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050869) (lf 127550328922192) (lf 17249050869) (lf 17249050869))) (node (node (lf 10805780629) (lf 878307492667850806) (lf 9002956971651933814852) (lf 10805780629)) (node (lf 1728707) (lf 837765192095219756) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 860277698713649172) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 8117450172732132589576) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3178833) (lf 9003056020057410568204) (lf 872488965)) (node (lf 12953329821) (lf 8855121781696298680336) (lf 12953329821) (lf 12953329821)) (node (lf 7583965263) (lf 9150548926545760272430) (lf 7583965263) (lf 7583965263)) (node (lf 16040911023) (lf 1004423674323501094) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 734170311808974864) (lf 9002776810074652622884) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 9150548910053085855760) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136354475983000) (lf 9150548944137946316878) (lf 136354475983000) (lf 136354475983000)) (node (lf 16577781975) (lf 945863686705791044) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 1062957271447273520) (lf 14161191059)) (node (lf 532505) (lf 8043744270026546003992) (lf 532505) (lf 532505)) (node (lf 12987084341976450596896) (lf 1004413776705437704) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 909407) (lf 1044956072647655516) (lf 909407) (lf 909407))) (node (node (lf 14698111123) (lf 981891933633462330) (lf 1044946171204337738) (lf 14698111123)) (node (lf 13893165191) (lf 1116992771199516716) (lf 13893165191) (lf 13893165191)) (node (lf 1621357445551800420) (lf 1004411578487455764) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424537) (lf 9003056017858387312648) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 8707628896098669903892) (lf 13221601413)) (node (lf 1351717) (lf 79170474704912) (lf 1351717) (lf 1351717)) (node (lf 63227623530515) (lf 1008906378532257846) (lf 63227623530515) (lf 63227623530515)) (node (lf 132507192107241) (lf 1098983323848310826) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85771370446980) (lf 1008895936393117712) (lf 9002893903664964468772) (lf 85771370446980)) (node (lf 62126769446959) (lf 9150287705672744402968) (lf 62126769446959) (lf 62126769446959)) (node (lf 8191345281055680184474) (lf 1117015860944044116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315284712) (lf 108858027147334) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 83418980732527781374738436) (lf 123156241842220) (lf 1062970465587003440) (lf 83418980732527781374738436)) (node (lf 16845856939) (lf 963856087935975452) (lf 16845856939) (lf 16845856939)) (node (lf 1876163) (lf 860277698176778252) (lf 1876163) (lf 1876163)) (node (lf 1827007) (lf 1099008059235991647) (lf 1827007) (lf 1827007))) (node (node (lf 88521223348365) (lf 1116998268757762112) (lf 1098999263142838352) (lf 88521223348365)) (node (lf 5302214667) (lf 1135012667535654956) (lf 5302214667) (lf 5302214667)) (node (lf 16712081641) (lf 1062954525352886292) (lf 16712081641) (lf 16712081641)) (node (lf 3162407) (lf 738667310071709708) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 7453367392674450538516) (lf 11208417415)) (node (lf 15637717129) (lf 7896026197850478526480) (lf 15637717129) (lf 15637717129)) (node (lf 51132995625029) (lf 927847081992372288) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 127556167467056) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 878301993096364056) (lf 1062940778772693030) (lf 11745222791)) (node (lf 1089971177395601554) (lf 7600842268271616311320) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555767837) (lf 9298239996915272777818) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 945866978798223434) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893319) (lf 927848737299611694) (lf 8707755023276515573828) (lf 10268893319)) (node (lf 516143) (lf 8265006121918684200988) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 909804096918732812) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 6272631650169745866760) (lf 17249050817) (lf 17249050817))) (node (node (lf 778267) (lf 123156241842260) (lf 778267) (lf 778267)) (node (lf 5033730061) (lf 1117012562409111596) (lf 5033730061) (lf 5033730061)) (node (lf 16846250187) (lf 1004410480049553444) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 990868890009862156) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 8707773006888699510796) (lf 1335429)) (node (lf 2214830105) (lf 1117024662070427760) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929465358) (lf 9150449847353957941294) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211051) (lf 1062972118612672548) (lf 7584211051) (lf 7584211051))) (node (node (lf 1138699) (lf 3375485) (lf 8707809040083765051412) (lf 1138699)) (node (lf 26941055131685) (lf 8855364976076177129488) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430036119) (lf 8855446067257749012544) (lf 14430036119) (lf 14430036119)) (node (lf 136355885498596) (lf 1062947375842844722) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 720655664502898824) (lf 878297595318222876) (lf 9003001993354556440618) (lf 720655664502898824)) (node (lf 135801968320663) (lf 927825091759816728) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 738665112055087112) (lf 778331) (lf 778331)) (node (lf 139104664527069) (lf 129757338239056) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269787) (lf 981891933365026870) (lf 9003056050843736145988) (lf 1269787)) (node (lf 11953940565910645915652) (lf 963865983540641836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 1004393986301149204) (lf 6912794663) (lf 6912794663)) (node (lf 3260681) (lf 909801896888844296) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 6567779561946705330196) (lf 1409392645)) (node (lf 15100813465) (lf 6420169578360718196752) (lf 15100813465) (lf 15100813465)) (node (lf 62127843434513) (lf 9298239972726016966702) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 1099000915765919782) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946263563) (lf 107212047745040) (lf 990882084149395492) (lf 1946263563)) (node (lf 131403384971431) (lf 9150593946049359642640) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626072629275) (lf 9150593980134220103758) (lf 67626072629275) (lf 67626072629275)) (node (lf 2039929) (lf 1004423676336767044) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 107214597963820) (lf 990902974870536240) (lf 14161240211)) (node (lf 1531963) (lf 9298122867041077215256) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1004418174752014344) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 1062970465587028060) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 1116999922454822970) (lf 9002956974950468698186) (lf 8043618171440365453450)) (node (lf 1630405) (lf 963872580610506796) (lf 1630405) (lf 1630405)) (node (lf 136905372803303) (lf 105013293219860) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 666609713886167052) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3539291) (lf 891794094777827348) (lf 1105927)) (node (lf 1368103) (lf 1116971880478507024) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222141603906) (lf 8265105215404137693238) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507124990184) (lf 122608700391472) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1140973575) (lf 1116999919636250640) (lf 945846087204864036) (lf 1140973575)) (node (lf 62125695672337) (lf 864774695634173976) (lf 62125695672337) (lf 62125695672337)) (node (lf 1810525) (lf 1135043453861691476) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 990900776048754758) (lf 8389615707) (lf 8389615707))) (node (node (lf 702645114753925252) (lf 131948912074796) (lf 9002893911361545863218) (lf 702645114753925252)) (node (lf 16980123835) (lf 1134992876326191132) (lf 16980123835) (lf 16980123835)) (node (lf 1892547) (lf 1004396184787566604) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 630578719991365640) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832378013) (lf 113262784577614) (lf 8707854110164899299410) (lf 14832378013)) (node (lf 120410416439435) (lf 1117005965339246636) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 1098959680724262932) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 9002749775282748817420) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188959098322862084) (lf 3244397) (lf 8560172037099036901396) (lf 1188959098322862084)) (node (lf 127554490237064) (lf 7084387473004291375120) (lf 127554490237064) (lf 127554490237064)) (node (lf 46734814781461) (lf 9150512907644345892928) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 134153237332016) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 927848735823216664) (lf 909818389563260966) (lf 1187857)) (node (lf 417813) (lf 9150368770466037219352) (lf 417813) (lf 417813)) (node (lf 8389369941) (lf 9298276029010826690656) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419804) (lf 1044946177043005514) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642899) (lf 1008901980485435427) (lf 8117477227315245695044) (lf 14429642899)) (node (lf 1564847) (lf 963856087936303132) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 945832893937762316) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 8117306057544056471560) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 138551552344148) (lf 1319067) (lf 1319067)) (node (lf 6241787973) (lf 1117024657037197356) (lf 6241787973) (lf 6241787973)) (node (lf 1941613) (lf 909832139095752740) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 801717704855011340) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 1044912086343876620) (lf 1597575)) (node (lf 2214797329) (lf 684626311150501904) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717199) (lf 8265069182209072152622) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449731119) (lf 1004396186532397094) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3506557) (lf 9003001981259928535060) (lf 5033517067)) (node (lf 59926403964965) (lf 981863889644453904) (lf 59926403964965) (lf 59926403964965)) (node (lf 16711950551) (lf 9298276011418640646208) (lf 16711950551) (lf 16711950551)) (node (lf 8121147447) (lf 891820491177246788) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662154376) (lf 927848736091652124) (lf 1062947375842476080) (lf 87970662154376)) (node (lf 1107989974220062870) (lf 8855364980474223640600) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827035) (lf 122604673695752) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 1044950575089516626) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107144219) (lf 1080971125167358006) (lf 1044943972181082182) (lf 6107144219)) (node (lf 56630687948871) (lf 1135002771930857516) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 122605479002132) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 990866690986868744) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 7748371182666264117268) (lf 4630683653)) (node (lf 303139) (lf 8264843985735028801552) (lf 303139) (lf 303139)) (node (lf 62128917192721) (lf 864791189650931766) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084153393) (lf 882798991828877354) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 3020136461) (lf 878304191582781456) (lf 7231925407792333471780) (lf 3020136461)) (node (lf 1071961176664260774) (lf 9298275985030361579536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733439179) (lf 9298276019115222040654) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 1062957277017636932) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1946329107) (lf 105564055535660) (lf 120952453726256) (lf 1946329107)) (node (lf 11584834533905444192282) (lf 9150593950447406153752) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 942183) (lf 1062924286098661384) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 1099000919389798492) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 963877535526600768) (lf 9003056054142271029322) (lf 85837127537679366701088780)) (node (lf 15637995657) (lf 1135009369000722476) (lf 15637995657) (lf 15637995657)) (node (lf 16712016103) (lf 945837291984273428) (lf 16712016103) (lf 16712016103)) (node (lf 3440927) (lf 7748299120674179547148) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 990873288056373268) (lf 4764803079)) (node (lf 11745419399) (lf 7600842263873569800208) (lf 11745419399) (lf 11745419399)) (node (lf 102158438020456222074355730) (lf 9150666024534118629430) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 12818448432) (lf 1990771) (lf 1990771))) (node (node (lf 5301723143) (lf 89620398571544) (lf 1098968476817162276) (lf 5301723143)) (node (lf 1466419) (lf 981868287690637336) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 9298140915524447191126) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 1062958376529264710) (lf 16980599027) (lf 16980599027))) (node (node (lf 85772108734596) (lf 138546786959395) (lf 9002956961756329164850) (lf 85772108734596)) (node (lf 16913006778) (lf 8264925057125391384604) (lf 16913006778) (lf 16913006778)) (node (lf 1990851) (lf 801717705861644300) (lf 1990851) (lf 1990851)) (node (lf 8658034785) (lf 6051198663690790535176) (lf 8658034785) (lf 8658034785))) (node (node (lf 14832345229) (lf 1008919579315667022) (lf 9003074078436385194076) (lf 14832345229)) (node (lf 1053962173196812426) (lf 136347495596076) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255266859) (lf 860280998322323492) (lf 8255266859) (lf 8255266859)) (node (lf 3506479) (lf 8560054939110678544396) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9731907719) (lf 3482023) (lf 9002902902068126203924) (lf 9731907719)) (node (lf 32438747504683) (lf 7600923328666862616592) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045589) (lf 1008911876090396736) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389566579) (lf 891817741525762098) (lf 8389566579) (lf 8389566579))) (node (node (lf 44531361898505) (lf 981891931351760920) (lf 9003074048749571244070) (lf 44531361898505)) (node (lf 7852154901) (lf 819738700702728216) (lf 7852154901) (lf 7852154901)) (node (lf 139103322218715) (lf 105014367084580) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020088513050675347548) (lf 1062960569982378058) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7896026202252887867526) (lf 1080971124630487086) (lf 945863679390908484) (lf 7896026202252887867526)) (node (lf 1597507) (lf 1134992876326518812) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 1044940126306500620) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 8707628889501600137224) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 1080981571400237142) (lf 1826977) (lf 1826977)) (node (lf 6241787917) (lf 7600878309163263246382) (lf 6241787917) (lf 6241787917)) (node (lf 7584194605) (lf 90166329475108) (lf 7584194605) (lf 7584194605)) (node (lf 3178821) (lf 882782498147827724) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 9002893890470824935436) (lf 155653)) (node (lf 1237135) (lf 1117012567442522202) (lf 1237135) (lf 1237135)) (node (lf 7315628045) (lf 9150422825756193669166) (lf 7315628045) (lf 7315628045)) (node (lf 1135039063399416036) (lf 990896932388569124) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731907717) (lf 3252619) (lf 9002920916466635718676) (lf 9731907717)) (node (lf 129205167055019) (lf 8855301925681393827856) (lf 129205167055019) (lf 129205167055019)) (node (lf 12618104422856248672278) (lf 8265105220901695832128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566549) (lf 945860937054306354) (lf 8389566549) (lf 8389566549))) (node (node (lf 82209907356971112272592904) (lf 1116982327987077144) (lf 1098971775351783466) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 8855274908481676066840) (lf 1499191) (lf 1499191)) (node (lf 123160135155868) (lf 111063492976714) (lf 123160135155868) (lf 123160135155868)) (node (lf 16980599005) (lf 120952655151184) (lf 16980599005) (lf 16980599005))) (node (node (lf 10268893333) (lf 1135014320159031342) (lf 8117513256112264724548) (lf 10268893333)) (node (lf 1614019) (lf 9150593952646429409308) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1098983321835044876) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 7453367386077380771848) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3408207) (lf 8707854071681992327180) (lf 1597587)) (node (lf 6510092321) (lf 7600743184681767469072) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998018190) (lf 1080959575597416494) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 1004413778718703654) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3473791) (lf 765702101975515172) (lf 11476787339)) (node (lf 59926403915789) (lf 8043744265628499492880) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843353) (lf 1117005965339295822) (lf 1843353) (lf 1843353)) (node (lf 16712130743) (lf 1004413780731969604) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1008913529384468508) (lf 945863679390810160) (lf 10134659219)) (node (lf 4362526745) (lf 1080947480969510936) (lf 4362526745) (lf 4362526745)) (node (lf 12986944728738600452128) (lf 891817738707189768) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1007727) (lf 1098993770618060882) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 927848738104918074) (lf 9003074066341757288518) (lf 12550643867)) (node (lf 12027736550504384708614) (lf 981884780365135916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 1004410478975811604) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 8707854069482969071624) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 9002758786880050085908) (lf 13221568645)) (node (lf 1368227) (lf 837748699420786704) (lf 1368227) (lf 1368227)) (node (lf 47834460741651) (lf 8265069186607118663734) (lf 47834460741651) (lf 47834460741651)) (node (lf 111225898279995991998988336) (lf 1062954526829281322) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 702640716170477700) (lf 107212048072720) (lf 8117450188125295378468) (lf 702640716170477700)) (node (lf 26941189365777) (lf 702645110390882328) (lf 26941189365777) (lf 26941189365777)) (node (lf 138003407855819) (lf 1008926169741606996) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018101) (lf 1099000917779185732) (lf 17249018101) (lf 17249018101))) (node (node (lf 1946329093) (lf 13086916652) (lf 1062964968028782640) (lf 1946329093)) (node (lf 12550824091) (lf 864776894657429532) (lf 12550824091) (lf 12550824091)) (node (lf 1892581) (lf 860268902083624972) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 1099005860212703327) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 1080971125838446656) (lf 1098993765584617552) (lf 86322065875085)) (node (lf 1663051) (lf 1008911876090232876) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1044940126843371540) (lf 16712016101) (lf 16712016101)) (node (lf 3227941) (lf 6272631652368769122316) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 801722102901522452) (lf 13355786375)) (node (lf 11208532105) (lf 9297942718657935556624) (lf 11208532105) (lf 11208532105)) (node (lf 1089988771729391762) (lf 1008908577555513402) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846332147) (lf 120959097602096) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 783709902542848024) (lf 765703201487142950) (lf 13892722831)) (node (lf 133602945163411) (lf 6715398552731947221016) (lf 133602945163411) (lf 133602945163411)) (node (lf 6241869853) (lf 9298276023513268551766) (lf 6241869853) (lf 6241869853)) (node (lf 16846315707) (lf 1099000917913403462) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838659603) (lf 878304193596047406) (lf 9003074055346641010738) (lf 5838659603)) (node (lf 532543) (lf 9150404801462079504412) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 891817738975625228) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 8559955857719852957704) (lf 17249050873) (lf 17249050873))) (node (node (lf 778273) (lf 117658683621460) (lf 778273) (lf 778273)) (node (lf 5436432397) (lf 1135024762163740716) (lf 5436432397) (lf 5436432397)) (node (lf 15906726059) (lf 1004400584444756004) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 909804095509233676) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 7748542315054057996300) (lf 1106053)) (node (lf 1826959) (lf 1117015863829921888) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 8043645202929371578414) (lf 1695823) (lf 1695823)) (node (lf 138554371817700) (lf 1044925280483532836) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10268844169) (lf 3506553) (lf 1062930883168305172) (lf 10268844169)) (node (lf 1053937981793255562) (lf 7896134284241535614992) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16577650899) (lf 8265123235300205346880) (lf 16577650899) (lf 16577650899)) (node (lf 1135043461982863588) (lf 1044940128856637490) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 79724190736521) (lf 89620667007004) (lf 8707773023381373927466) (lf 79724190736521)) (node (lf 93696104730988573316399126) (lf 8855301930079440338968) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138553499295900) (lf 860268901815189512) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304224653533) (lf 127558314950736) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10268876937) (lf 927848737836482614) (lf 8707854102468317904964) (lf 10268876937)) (node (lf 1613893) (lf 864786790262095916) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 738671709124853780) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 8707745983091911983112) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 9003074034455920082956) (lf 1409359877)) (node (lf 15100813469) (lf 9150269686876188377104) (lf 15100813469) (lf 15100813469)) (node (lf 5436465169) (lf 9150593962542034059310) (lf 5436465169) (lf 5436465169)) (node (lf 16040714415) (lf 1044957720237375526) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 878285499884830736) (lf 801730896981262372) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 8265123208911926280208) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794139) (lf 9298122896727891165262) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 945863680263340100) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 95668450738220) (lf 1098986069003108400) (lf 12013723795)) (node (lf 991297) (lf 8265105198911463276568) (lf 991297) (lf 991297)) (node (lf 17248821469) (lf 105012487913480) (lf 17248821469) (lf 17248821469)) (node (lf 115457138689183988937637950) (lf 1044956066809110620) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 1008908582051905594) (lf 1062960569982255178) (lf 12550627467)) (node (lf 14430036103) (lf 1135007169977434156) (lf 14430036103) (lf 14430036103)) (node (lf 1621361843598311524) (lf 909832138022010900) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375389) (lf 9003074032256896827400) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 9002776801278559600660) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 981863889644126224) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 63228026216531) (lf 1080963973643927606) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303419347177) (lf 105015306240048) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 85771571798148) (lf 1008913528579162128) (lf 891802891542118436) (lf 85771571798148)) (node (lf 62125695688721) (lf 783709901133545496) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675162) (lf 1135030259721961556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 122608834707526) (lf 2056315) (lf 2056315))) (node (node (lf 86321931657363) (lf 123158389325868) (lf 1098999263142838320) (lf 86321931657363)) (node (lf 138001260109995) (lf 1008892084880769052) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 738667311078342668) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 1099008066416705644) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813397) (lf 1116999922857476160) (lf 1062977062656868432) (lf 10805813397)) (node (lf 58829979607051) (lf 113255335444524) (lf 58829979607051) (lf 58829979607051)) (node (lf 16712081641) (lf 1062930883168428052) (lf 16712081641) (lf 16712081641)) (node (lf 3211559) (lf 8117306059743079727116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 882786896194338836) (lf 13356032135)) (node (lf 11141415048) (lf 8264961079325340647440) (lf 11141415048) (lf 11141415048)) (node (lf 64327672045651) (lf 7896134310629814681664) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 127550328922160) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 878304192119652376) (lf 882796791798988838) (lf 13892706439)) (node (lf 1089973376418857106) (lf 783709903683698712) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8389402717) (lf 9298276025712291807322) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 1004418179181199434) (lf 2072701) (lf 2072701))) (node (node (lf 12282175639) (lf 107214061338670) (lf 9002902928456405270596) (lf 12282175639)) (node (lf 1581247) (lf 9150449837458353291292) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 1004413776973873164) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 6567779555349635563528) (lf 17249018097) (lf 17249018097))) (node (node (lf 188431) (lf 123158389325908) (lf 188431) (lf 188431)) (node (lf 7315628107) (lf 1080987063388209196) (lf 7315628107) (lf 7315628107)) (node (lf 16846250155) (lf 891817740586237988) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 1044912086343614476) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 9002920912068589207564) (lf 1597573)) (node (lf 2214830097) (lf 1135039060579942512) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 9298023799943902789678) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211047) (lf 1098983323445657636) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885787659) (lf 3391869) (lf 9002956945263654748180) (lf 2885787659)) (node (lf 26941055131661) (lf 9150512881256066826256) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804116164807) (lf 9150593972437638709312) (lf 135804116164807) (lf 135804116164807)) (node (lf 138554908754148) (lf 1062972119552196658) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 79724123619464) (lf 878301993364799516) (lf 9003074050948594499626) (lf 79724123619464)) (node (lf 855784546461073558) (lf 7896134288639582126104) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778327) (lf 1004392885984198664) (lf 778327) (lf 778327)) (node (lf 16980549869) (lf 134148203995216) (lf 16980549869) (lf 16980549869))) (node (node (lf 1946378259) (lf 1008906383028650038) (lf 9003074065242245660740) (lf 1946378259)) (node (lf 15369543813) (lf 1008901980485435436) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 860280997248581652) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 8707773004689676255240) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3195219) (lf 7231862348601457147924) (lf 2483134469)) (node (lf 12953329809) (lf 7084252365015470014480) (lf 12953329809) (lf 12953329809)) (node (lf 7584096337) (lf 9298276001523035996206) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695761) (lf 122606955397162) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740957921293) (lf 878297594512916496) (lf 1044925280483147812) (lf 24740957921293)) (node (lf 131403384971407) (lf 9298167898639304491024) (lf 131403384971407) (lf 131403384971407)) (node (lf 104575551798932480008470554) (lf 9298167932724164952142) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528440393833) (lf 1044942878508122180) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161436819) (lf 102258474057763) (lf 1062960569982206000) (lf 14161436819)) (node (lf 32439015923739) (lf 8265123213309972791320) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 1004423672310235144) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 1062972122370768988) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 1135014320964337722) (lf 8560280153176907939914) (lf 1286173)) (node (lf 13356277897) (lf 1008908577555300396) (lf 13356277897) (lf 13356277897)) (node (lf 16175145191) (lf 81370236452884) (lf 16175145191) (lf 16175145191)) (node (lf 3522845) (lf 7231790286609372577804) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 909808493555744788) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 1134986279256424464) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102157552558725185994768402) (lf 8265123229802647207990) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663541484) (lf 108864469516336) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154255887) (lf 1135014318145765392) (lf 990882084149657636) (lf 3154255887)) (node (lf 62126769446929) (lf 927825091356885016) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332555817045) (lf 8265123247394833252438) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615675) (lf 1044943978019749958) (lf 8389615675) (lf 8389615675))) (node (node (lf 85772108734610) (lf 131954482479148) (lf 9002902918560800620594) (lf 85772108734610)) (node (lf 16980074653) (lf 7084333436405832597532) (lf 16980074653) (lf 16980074653)) (node (lf 1990891) (lf 105012756086796) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 8559919828922833928200) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537312397) (lf 963883583041880142) (lf 9003002015344788996178) (lf 10537312397)) (node (lf 1053962173398212802) (lf 119852807913516) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255283307) (lf 1099000914557960212) (lf 8255283307) (lf 8255283307)) (node (lf 3309867) (lf 747674509326467084) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188963496369373188) (lf 3285391) (lf 8707745989688981749780) (lf 1188963496369373188)) (node (lf 15570616456) (lf 837748701165731856) (lf 15570616456) (lf 15570616456)) (node (lf 64327135158293) (lf 9298086860234290741312) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 134155384815664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9346855575561) (lf 107212584943640) (lf 1044926379995037734) (lf 9346855575561)) (node (lf 958515) (lf 9297942723055982067736) (lf 958515) (lf 958515)) (node (lf 6241820701) (lf 9298276037806919712880) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227619436) (lf 1044946171204460618) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282159239) (lf 1008901980485607470) (lf 8560199085085080240196) (lf 12282159239)) (node (lf 1581121) (lf 981870486714220572) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1004418175020449804) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 8707601867903835865096) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 981902379597906006) (lf 1319063) (lf 1319063)) (node (lf 7315529797) (lf 1135039055815114796) (lf 7315529797) (lf 7315529797)) (node (lf 7584194667) (lf 909817291058266148) (lf 7584194667) (lf 7584194667)) (node (lf 3506497) (lf 9002812825677532119052) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3375437) (lf 1062926485121794060) (lf 1204363)) (node (lf 4362346521) (lf 6420151563962208682000) (lf 4362346521) (lf 4362346521)) (node (lf 131405532684431) (lf 9150512897748741242926) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 860285396503117862) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722763) (lf 3539325) (lf 8707908119275567382548) (lf 9597722763)) (node (lf 59926403964941) (lf 1008885487811330064) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101255833) (lf 963883575726997582) (lf 15101255833) (lf 15101255833)) (node (lf 7986667575) (lf 891820484734795844) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 107212853379100) (lf 1098976173398310960) (lf 1204243)) (node (lf 9076653868811560468630) (lf 9150512885654113337368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 860285394489851912) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 1044950569250971730) (lf 1056891) (lf 1056891))) (node (node (lf 3959644179) (lf 1116992774085738550) (lf 1062958370958999622) (lf 3959644179)) (node (lf 47834057990151) (lf 864791188308672556) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 860285395295158292) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 1044909887320621064) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 8117306064141126238228) (lf 4630814725)) (node (lf 319523) (lf 8855139796094808195088) (lf 319523) (lf 319523)) (node (lf 12396716473473078771728) (lf 8265006136212335362102) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129454063665) (lf 909832139498405930) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 80999653353768227677749252) (lf 864780748316999696) (lf 801730898994544676) (lf 80999653353768227677749252)) (node (lf 1071961176664260750) (lf 702645107706527768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733439131) (lf 981902372551442516) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554793) (lf 1062957271447494724) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46731190509587) (lf 107215269134380) (lf 127550328799280) (lf 46731190509587)) (node (lf 11585104751532957909034) (lf 9150666008041444212760) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843843) (lf 1062972116733624328) (lf 843843) (lf 843843)) (node (lf 2056415) (lf 1062977068226936936) (lf 2056415) (lf 2056415))) (node (node (lf 10478164982626875818004) (lf 981891934036115520) (lf 9003074068540780544074) (lf 10478164982626875818004)) (node (lf 1908933) (lf 927847081589604396) (lf 1908933) (lf 1908933)) (node (lf 1908967) (lf 1004418175557320724) (lf 1908967) (lf 1908967)) (node (lf 3490079) (lf 8117234002149041668108) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 1044916484390125588) (lf 4765048839)) (node (lf 15503581351) (lf 783705505637187600) (lf 15503581351) (lf 15503581351)) (node (lf 133605361377491) (lf 9298276005921082507318) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 6375997488) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 83567380365336) (lf 8117513238520078680100) (lf 5301985295)) (node (lf 3959873587) (lf 1008889885857513496) (lf 3959873587) (lf 3959873587)) (node (lf 6241869909) (lf 8855446079352376918102) (lf 6241869909) (lf 6241869909)) (node (lf 16980599019) (lf 1062958370959122502) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 138549404860460) (lf 8707854092572713254962) (lf 1237015)) (node (lf 138551351525532) (lf 8855220867485170778140) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990819) (lf 1004400582834143244) (lf 1990819) (lf 1990819)) (node (lf 8658034753) (lf 6567707497755597504520) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117288054694580748428) (lf 1080977171206242382) (lf 9003074085033454960744) (lf 8117288054694580748428)) (node (lf 8634058124478159274122) (lf 138546787287084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 105014366699556) (lf 7181262891) (lf 7181262891)) (node (lf 3522863) (lf 8707628891700623392780) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9731907719) (lf 3506545) (lf 909808493958610964) (lf 9731907719)) (node (lf 32438747488267) (lf 864770298930003984) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135043605) (lf 1080969471202066496) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 1004411580500721714) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175837705) (lf 1008895936929988632) (lf 882798990016774186) (lf 26939175837705)) (node (lf 303125) (lf 8264961083723387158552) (lf 303125) (lf 303125)) (node (lf 123709890977949) (lf 122606687084582) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025498824900700) (lf 1062972121162809418) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1253401) (lf 1116988373152940067) (lf 990899676335702084) (lf 1253401)) (node (lf 565315) (lf 8265105201110486532124) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1044912086343999500) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 74772159791112) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 1117010368419266646) (lf 1269911) (lf 1269911)) (node (lf 7315529741) (lf 8855256906177794457646) (lf 7315529741) (lf 7315529741)) (node (lf 8389500973) (lf 122606553006116) (lf 8389500973) (lf 8389500973)) (node (lf 3195205) (lf 7748515293456293724172) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 891789697402585100) (lf 548869)) (node (lf 1564823) (lf 1135026965952036954) (lf 1564823) (lf 1564823)) (node (lf 12249124504285802479684) (lf 7600923345159537033262) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1135039063399416036) (lf 990882084351082532) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268778629) (lf 3375481) (lf 945837291111841812) (lf 10268778629)) (node (lf 129204361715851) (lf 9150449830861283524624) (lf 129204361715851) (lf 129204361715851)) (node (lf 12618104422856248573974) (lf 8855401031261475225664) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 112434676557187077582389332) (lf 1004418177570586674) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82209907429036952849072140) (lf 1116999920173121560) (lf 882798990822244394) (lf 82209907429036952849072140)) (node (lf 3691405351) (lf 7600923333064909127704) (lf 3691405351) (lf 3691405351)) (node (lf 1135030266232520860) (lf 120959097626716) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719085) (lf 122610311200848) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893321) (lf 878304194132918326) (lf 8560235113882099269700) (lf 10268893321)) (node (lf 1630403) (lf 9298167905236374257692) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1098955282677751820) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 882780299124572168) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 9003001976861882023948) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 684626313834856464) (lf 10805813401) (lf 10805813401)) (node (lf 8781650092016033906830) (lf 1116988373153251374) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 122606687223846) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3506559) (lf 8560054952304818077732) (lf 13624270987)) (node (lf 1433647) (lf 8265105194513416765456) (lf 1433647) (lf 1433647)) (node (lf 16711950489) (lf 8043744299713359953998) (lf 16711950489) (lf 16711950489)) (node (lf 16577880279) (lf 107758515519556) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 1080971123422527516) (lf 990899676335603760) (lf 10403094675)) (node (lf 8120705079) (lf 1116976278525345816) (lf 8120705079) (lf 8120705079)) (node (lf 12987084341976450695200) (lf 891787499385962504) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007711) (lf 1098993765584724050) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 107214866645050) (lf 945866977925791818) (lf 14698127515)) (node (lf 14430101703) (lf 1008906378532012076) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642343) (lf 891817739512496148) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 9003001974662858768392) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 765693303735009300) (lf 10000375941)) (node (lf 1400995) (lf 864770297587662864) (lf 1400995) (lf 1400995)) (node (lf 63228026200147) (lf 9150512902146787754038) (lf 63228026200147) (lf 63228026200147)) (node (lf 111225898279995991730552880) (lf 1062942977796333610) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 79174300680324) (lf 963877532305375248) (lf 8560172045895129923620) (lf 79174300680324)) (node (lf 62125695688749) (lf 8264843990133075312664) (lf 62125695688749) (lf 62125695688749)) (node (lf 138003407855771) (lf 1080983764853276756) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712114409) (lf 909835982755938374) (lf 16712114409) (lf 16712114409))) (node (node (lf 46731190509573) (lf 117660831105068) (lf 1098993765584617520) (lf 46731190509573)) (node (lf 16845856947) (lf 927827290380140572) (lf 16845856947) (lf 16845856947)) (node (lf 1925349) (lf 666609717040283660) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 1099005867393450088) (lf 1958111) (lf 1958111))) (node (node (lf 10537361557) (lf 1116998268757737507) (lf 1044956066809086032) (lf 10537361557)) (node (lf 6107553867) (lf 1080969471201902636) (lf 6107553867) (lf 6107553867)) (node (lf 16712016101) (lf 1044916484390510612) (lf 16712016101) (lf 16712016101)) (node (lf 3309861) (lf 738667307924226060) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 7748434233061047418900) (lf 11208351879)) (node (lf 15637733541) (lf 7084369458605781860368) (lf 15637733541) (lf 15637733541)) (node (lf 1089990970752647314) (lf 1080966172667183162) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662547) (lf 120952655151152) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 878297595049787416) (lf 882796790993518630) (lf 11745222795)) (node (lf 837769598262853778) (lf 6862972505321892069400) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321749) (lf 8855446081551400173658) (lf 6510321749) (lf 6510321749)) (node (lf 16846250203) (lf 111057050402890) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 864786796906020910) (lf 7453376426261984362564) (lf 5838921751)) (node (lf 516155) (lf 864776895999770652) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 891789698409218060) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 8707529810309797806088) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 117660831105108) (lf 221207) (lf 221207)) (node (lf 6241738821) (lf 1008926169741606956) (lf 6241738821) (lf 6241738821)) (node (lf 16040943819) (lf 882810541331480612) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 76971183046668) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 8117477196528920117260) (lf 1138821)) (node (lf 8191210140627507527822) (lf 1117015865977405536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535523139655) (lf 8265006131814288850990) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573168868) (lf 1062954526426628132) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1187977) (lf 3187075) (lf 1098959680724140052) (lf 1187977)) (node (lf 1053944578863022218) (lf 8043708236831480463376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134423) (lf 8855419045659984740416) (lf 14430134423) (lf 14430134423)) (node (lf 1135043461982863588) (lf 1044957721042681906) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88520417976457) (lf 85766403620892) (lf 1044928579018293290) (lf 88520417976457)) (node (lf 100617327796375) (lf 9150449835259330035736) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 666607518017028104) (lf 1826911) (lf 1826911)) (node (lf 17249050861) (lf 129749620490303) (lf 17249050861) (lf 17249050861))) (node (node (lf 10805780617) (lf 107214598209590) (lf 9003002007648207601732) (lf 10805780617)) (node (lf 6778691653) (lf 927837185984806956) (lf 6778691653) (lf 6778691653)) (node (lf 7047274567) (lf 1004392886789505044) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 9002893888271801679880) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 6272631656766815633428) (lf 2483101701)) (node (lf 10805780625) (lf 9297843639466133225488) (lf 10805780625) (lf 10805780625)) (node (lf 62128917192783) (lf 9298167915131978907694) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 1062972118746890278) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1155085) (lf 878287698908119056) (lf 882795691481890852) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 8855419019271705673744) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133398278219) (lf 8265123242996786741326) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 1004418178778546244) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 107214061027372) (lf 1062958370958917680) (lf 14161207443)) (node (lf 991257) (lf 8855401009271242670104) (lf 991257) (lf 991257)) (node (lf 15101304993) (lf 74773166686216) (lf 15101304993) (lf 15101304993)) (node (lf 2105595) (lf 1044957723861254236) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 1008913531397734458) (lf 1098989367538090058) (lf 14698111115)) (node (lf 127008023109831) (lf 864793387331960876) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361844068098150) (lf 909808494965243924) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3391773) (lf 6051198665889813790732) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 801722100888240148) (lf 13221666949)) (node (lf 15369281669) (lf 1008885487811002384) (lf 15369281669) (lf 15369281669)) (node (lf 63227757748243) (lf 1116992771199762486) (lf 63227757748243) (lf 63227757748243)) (node (lf 1153054011731837160) (lf 107764957872176) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 1080953530431176720) (lf 8560199067492894195748) (lf 1171471)) (node (lf 35737416605713) (lf 819738698689380376) (lf 35737416605713) (lf 35737416605713)) (node (lf 9224371956933029609626) (lf 1117024657037197396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615731) (lf 945864779774967878) (lf 8389615731) (lf 8389615731))) (node (node (lf 86321931657349) (lf 131948911886371) (lf 1062977062656868400) (lf 86321931657349)) (node (lf 9224227823600260169882) (lf 1080949679992438812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1004392886252634124) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 5460866824533992112136) (lf 2105473) (lf 2105473))) (node (node (lf 10805813389) (lf 1135014321366990912) (lf 1099005860212703312) (lf 10805813389)) (node (lf 99740291233317385788735498) (lf 1008919572671741996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974505) (lf 1062972117538930708) (lf 1974505) (lf 1974505)) (node (lf 3309863) (lf 8560027917512914272268) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7748515297854340235284) (lf 7305658333200028598407)) (node (lf 15570616484) (lf 8855256889685120040976) (lf 15570616484) (lf 15570616484)) (node (lf 51132995624981) (lf 8265069192104676802624) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 129755190755376) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 864780748853870616) (lf 8560172046994641551398) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 8264925054926368129048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510321693) (lf 9150666047623862812768) (lf 6510321693) (lf 6510321693)) (node (lf 68727732019293) (lf 990902975072010314) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429659287) (lf 963877534318641198) (lf 909834882237677636) (lf 14429659287)) (node (lf 1564859) (lf 927827290783072284) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 76972189941772) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 7453223270889304653832) (lf 17249018081) (lf 17249018081))) (node (node (lf 778255) (lf 131954482479188) (lf 778255) (lf 778255)) (node (lf 6241738765) (lf 1117015860944044076) (lf 6241738765) (lf 6241738765)) (node (lf 15772246187) (lf 891802892548751396) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 1062926485121531916) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 945832893065330700) (lf 1138823)) (node (lf 4362346525) (lf 1135043458626453624) (lf 4362346525) (lf 4362346525)) (node (lf 131405532717255) (lf 927837186387722286) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 1098968476817285156) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3416479) (lf 8560280123490093989908) (lf 5033271307)) (node (lf 59926672416811) (lf 9298086833846011674640) (lf 59926672416811) (lf 59926672416811)) (node (lf 9076798001593970114710) (lf 9298167925027583557696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138555110105316) (lf 1098983324385181746) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 87970662170764) (lf 878304192388087836) (lf 882803388063301680) (lf 87970662170764)) (node (lf 1107989974220161190) (lf 8043708241229526974488) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778319) (lf 1004393985495842824) (lf 778319) (lf 778319)) (node (lf 16980549853) (lf 990907373118521426) (lf 16980549853) (lf 16980549853))) (node (node (lf 1946378251) (lf 1008913531129298998) (lf 945864778902536262) (lf 1946378251)) (node (lf 125357547602052) (lf 1080959575597105196) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577798375) (lf 105013292957716) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 9002920909869565952008) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3227987) (lf 7305649324896429572116) (lf 4630618117)) (node (lf 15100813457) (lf 7600761199080276983824) (lf 15100813457) (lf 15100813457)) (node (lf 6510223377) (lf 837769591886659638) (lf 6510223377) (lf 6510223377)) (node (lf 62129722695729) (lf 860285396771553322) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946296333) (lf 819744752043212816) (lf 1062939679261065252) (lf 1946296333)) (node (lf 131403384938639) (lf 9150666003643397701648) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357961242) (lf 9150666037728258162766) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147497) (lf 1044942872669577284) (lf 8121147497) (lf 8121147497))) (node (node (lf 7748434236364146507923) (lf 102259078152236) (lf 1098989367538040880) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 8855419023669752184856) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 1044940126038065160) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 1098999268176199772) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 927848738507571264) (lf 8707854105766852788298) (lf 51129237020685)) (node (lf 1908935) (lf 1080966172666970156) (lf 1908935) (lf 1908935)) (node (lf 16175145191) (lf 122605479264276) (lf 16175145191) (lf 16175145191)) (node (lf 3359007) (lf 7453151215494289850380) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 81369229557780) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 6715398548333900709904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438002440724053245970) (lf 8855446061760190873654) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541480) (lf 111063492804656) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301739535) (lf 878287699444989976) (lf 1044925280483409956) (lf 5301739535)) (node (lf 11215908654132681342992) (lf 83568521216024) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321755) (lf 8855419057754612645974) (lf 6510321755) (lf 6510321755)) (node (lf 8255332411) (lf 1044943972181205062) (lf 8255332411) (lf 8255332411))) (node (node (lf 83572884127876) (lf 136350381572140) (lf 9002920932959310135346) (lf 83572884127876)) (node (lf 16980123805) (lf 7600842270470639566876) (lf 16980123805) (lf 16980123805)) (node (lf 1925315) (lf 122604942131212) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 8707493781512778776584) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572181645) (lf 981897981551394894) (lf 9003056058540317540434) (lf 121506572181645)) (node (lf 981897982089117834) (lf 123151745450028) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742795) (lf 860278799299035172) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 765688905688498188) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188963496839159814) (lf 3375473) (lf 9002893894868871446548) (lf 1188963496839159814)) (node (lf 15570600072) (lf 9150422809263519252496) (lf 15570600072) (lf 15570600072)) (node (lf 64327672045637) (lf 963875879145603136) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 882810542271004722) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854093) (lf 963859940656201752) (lf 1062940778772955174) (lf 26939175854093)) (node (lf 3422855189) (lf 7084369463003828371480) (lf 3422855189) (lf 3422855189)) (node (lf 68725718556701) (lf 105012756471820) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227619420) (lf 1044957722653294666) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429642887) (lf 1008913530592428078) (lf 8707773037675025088580) (lf 14429642887)) (node (lf 11806492703664705503264) (lf 1008892084881096732) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15906709733) (lf 990868890211549196) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 9002749773083725561864) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 1008923975214694486) (lf 1319055) (lf 1319055)) (node (lf 5436383245) (lf 1135043453861691436) (lf 5436383245) (lf 5436383245)) (node (lf 8389533805) (lf 1004413778584485924) (lf 8389533805) (lf 8389533805)) (node (lf 3522881) (lf 7305793435686459179020) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 1098955282677628940) (lf 1335435)) (node (lf 6509830169) (lf 6715299469142098378768) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998051014) (lf 9298086850338686091310) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 1004400584578973734) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 3359103) (lf 9003056024455457079316) (lf 10403029131)) (node (lf 26941055082509) (lf 1080943082922999824) (lf 26941055082509) (lf 26941055082509)) (node (lf 2040023) (lf 981897974504915022) (lf 2040023) (lf 2040023)) (node (lf 16712130803) (lf 1004411581708681284) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 963877533110681628) (lf 891820483057057840) (lf 3422724115)) (node (lf 532535) (lf 963853888913047576) (lf 532535) (lf 532535)) (node (lf 1827023) (lf 882810539452432392) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 1044957723190165586) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 1116999922186387510) (lf 1098987168514834502) (lf 6107389979)) (node (lf 12027736550504854511682) (lf 927841584031383596) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 1004400583371014164) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 1062924286098538504) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 8560027921910960783380) (lf 9463472261)) (node (lf 352291) (lf 9150287701274697891856) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 8855301946572114755638) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184976) (lf 93464864358442) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 86321394720907) (lf 878307490117713936) (lf 9002812838871671652388) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 6420169582758764707864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139083) (lf 1008923970718318676) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130805) (lf 1062972120760156228) (lf 16712130805) (lf 16712130805))) (node (node (lf 1946361877) (lf 113260637044780) (lf 129749620490288) (lf 1946361877)) (node (lf 11585104751532957909018) (lf 9298239960631389061144) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843811) (lf 1098983321566609416) (lf 843811) (lf 843811)) (node (lf 2056383) (lf 1062977062656868447) (lf 2056383) (lf 2056383))) (node (node (lf 10478164982626875817996) (lf 1008911880586788928) (lf 990907372917112912) (lf 10478164982626875817996)) (node (lf 1613961) (lf 105558753935404) (lf 1613961) (lf 1613961)) (node (lf 136905372803301) (lf 990896931314827284) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522847) (lf 8559955859918876213260) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 1062930883168043028) (lf 9597689991)) (node (lf 12282290311) (lf 8264925050528321617936) (lf 12282290311) (lf 12282290311)) (node (lf 120410953375891) (lf 864793388674187322) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 14965932080) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 107212584615960) (lf 8707854084876131860516) (lf 9731956875)) (node (lf 63225878437907) (lf 1080947480969183256) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725718605909) (lf 9150593984532266614870) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 1062972120894373958) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 138546787147820) (lf 9003001997752602951730) (lf 3691192343)) (node (lf 138551351525532) (lf 9150368772665060474908) (lf 138551351525532) (lf 138551351525532)) (node (lf 8929278100447367282850) (lf 882810539720867852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 7231790284410349322248) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 1080977173353726030) (lf 270363) (lf 270363)) (node (lf 5436432453) (lf 1008923970718318636) (lf 5436432453) (lf 5436432453)) (node (lf 16040960235) (lf 90166329212964) (lf 16040960235) (lf 16040960235)) (node (lf 3211569) (lf 9002776796880513089548) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10268778631) (lf 3539313) (lf 7748542319452104507412) (lf 10268778631)) (node (lf 90068884478223274941366282) (lf 7896071233846752313360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308438262509879316) (lf 1116998268757901376) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389599349) (lf 909832140035276850) (lf 8389599349) (lf 8389599349))) (node (node (lf 44531361882121) (lf 1008913529116033048) (lf 93463857463338) (lf 44531361882121)) (node (lf 958501) (lf 8855256894083166552088) (lf 958501) (lf 958501)) (node (lf 139103053766813) (lf 105015306608690) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245805) (lf 1098989367538212938) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1677893641) (lf 1116988376039227438) (lf 1044942872669454404) (lf 1677893641)) (node (lf 581699) (lf 9150548916650155622428) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1044957718492545036) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 1044909887320358920) (lf 3195139) (lf 3195139))) (node (node (lf 1269903) (lf 1135024766928781398) (lf 1269903) (lf 1269903)) (node (lf 7315628101) (lf 9150404811357684154414) (lf 7315628101) (lf 7315628101)) (node (lf 110016824881924623630630956) (lf 945860936114782244) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260741) (lf 8117450174931155845132) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155655) (lf 3227975) (lf 9002902897670079692812) (lf 155655)) (node (lf 1826967) (lf 1080987066810892384) (lf 1826967) (lf 1826967)) (node (lf 12249124504285802479628) (lf 864786791604420654) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 131957302051044) (lf 1004423674189283364) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1122437) (lf 3424633) (lf 990873288056635412) (lf 1122437)) (node (lf 837765199679471754) (lf 9298023783451228373008) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 103367511432038389123694614) (lf 9150548936441364922432) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028083) (lf 990896933328093234) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849072136) (lf 1135014318682636312) (lf 8560172049193664806954) (lf 82209907429036952849072136)) (node (lf 30239992635415) (lf 864774696976515096) (lf 30239992635415) (lf 30239992635415)) (node (lf 1135030266232520860) (lf 129755190755423) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719069) (lf 127556167467088) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88520954912905) (lf 864791194952532022) (lf 8707809066472044118084) (lf 88520954912905)) (node (lf 1663171) (lf 819750793317302316) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1099000914021089292) (lf 15369543845) (lf 15369543845)) (node (lf 3326211) (lf 7748515291257270468616) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3490127) (lf 8707908114877520871436) (lf 1089541)) (node (lf 10805813393) (lf 8264825971336519286800) (lf 10805813393) (lf 10805813393)) (node (lf 6510223439) (lf 1135002771931168814) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 1004418176765280294) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3539327) (lf 8707628904894762926116) (lf 11476885643)) (node (lf 26941189349415) (lf 8855401004873196158992) (lf 26941189349415) (lf 26941189349415)) (node (lf 2039961) (lf 8265105228598277226574) (lf 2039961) (lf 2039961)) (node (lf 16577880247) (lf 122608700489796) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 1116999920441557020) (lf 1044942872669356080) (lf 12013707411)) (node (lf 8120623129) (lf 1134990677303263256) (lf 8120623129) (lf 8120623129)) (node (lf 106390194929471084095471648) (lf 1004411577682149384) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974959) (lf 1099000918718709842) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 963877535123947578) (lf 990902974870585418) (lf 12550627475)) (node (lf 15503843527) (lf 1080963973643681836) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860044900) (lf 891794096455729172) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408153) (lf 8707908112678497615880) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 765693305882492948) (lf 11074117765)) (node (lf 1466531) (lf 927820693310373904) (lf 1466531) (lf 1466531)) (node (lf 50033483997203) (lf 963870381587464246) (lf 50033483997203) (lf 50033483997203)) (node (lf 111225898279994892218925104) (lf 1062972119015325738) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 85771571798154) (lf 981891930814890000) (lf 8707745998485074772004) (lf 85771571798154)) (node (lf 35737416622097) (lf 8855139800492854706200) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956933029675210) (lf 1080987063388209236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018089) (lf 108864469598278) (lf 17249018089) (lf 17249018089))) (node (node (lf 5704491029) (lf 119859854393388) (lf 1044956066809086000) (lf 5704491029)) (node (lf 12550758555) (lf 85767544471580) (lf 12550758555) (lf 12550758555)) (node (lf 1990885) (lf 1004384090159480844) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 1099008064269221996) (lf 1958079) (lf 1958079))) (node (node (lf 10537361549) (lf 1116998271643877440) (lf 1062970465587003472) (lf 10537361549)) (node (lf 7181295691) (lf 1116998268757737516) (lf 7181295691) (lf 7181295691)) (node (lf 1908965) (lf 1044957719029415956) (lf 1908965) (lf 1908965)) (node (lf 3326245) (lf 7231862344203410636812) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 9002812830075578630164) (lf 13355835527)) (node (lf 15637733513) (lf 819734302656217104) (lf 15637733513) (lf 15637733513)) (node (lf 8929206034056095482002) (lf 8265105217603160948794) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 122610311200816) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 819744752580083736) (lf 91264834207782) (lf 13892706443)) (node (lf 1089973376620322978) (lf 7084333434206809341976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057749) (lf 9150593986731289870426) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 122609103142986) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893331) (lf 878307492130979886) (lf 8117459212916736180292) (lf 10268893331)) (node (lf 516151) (lf 8043645193033766928412) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 1004411577950584844) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 9002677715489687502856) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 119859854393428) (lf 221199) (lf 221199)) (node (lf 7315480645) (lf 1080983764853276716) (lf 7315480645) (lf 7315480645)) (node (lf 16040943787) (lf 882795693293994020) (lf 16040943787) (lf 16040943787)) (node (lf 3440955) (lf 945832893065068556) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 8560199054298754662412) (lf 1204357)) (node (lf 1318945) (lf 1135030264486920288) (lf 1318945) (lf 1318945)) (node (lf 61028197556295) (lf 8855301942174068244526) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 1062939679261450276) (lf 1957999) (lf 1957999))) (node (node (lf 1253513) (lf 3219847) (lf 8117513229723985657876) (lf 1253513)) (node (lf 8633913991695749628042) (lf 8265069165716397735952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16577650887) (lf 9298140903429819285568) (lf 16577650887) (lf 16577650887)) (node (lf 138555110105330) (lf 1062954527366152242) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 720655664502898824) (lf 107212853051420) (lf 1062942977796210730) (lf 720655664502898824)) (node (lf 135801968418983) (lf 9298023787849274884120) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 860277697908342792) (lf 794719) (lf 794719)) (node (lf 17249050845) (lf 129749620613200) (lf 17249050845) (lf 17249050845))) (node (node (lf 720660063086346376) (lf 963877534855512118) (lf 8707908145663846449220) (lf 720660063086346376)) (node (lf 5704818693) (lf 95663149137964) (lf 5704818693) (lf 5704818693)) (node (lf 7047274535) (lf 860278798225293332) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 9002902895471056437256) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 738671705970737172) (lf 4630585349)) (node (lf 12953329817) (lf 702640709660016656) (lf 12953329817) (lf 12953329817)) (node (lf 53331750412305) (lf 9150666020136072118318) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 1098983323579875366) (lf 1974385) (lf 1974385))) (node (node (lf 1140957195) (lf 89619861700624) (lf 90165322580004) (lf 1140957195)) (node (lf 96218744414351) (lf 8855446040869469945872) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033349713947) (lf 8855446074954330406990) (lf 50033349713947) (lf 50033349713947)) (node (lf 9150697582724241866934) (lf 990899676537126980) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 100066497314860) (lf 111056043720752) (lf 12013756563)) (node (lf 8120705049) (lf 9150548914451132366872) (lf 8120705049) (lf 8120705049)) (node (lf 1153045214564941984) (lf 122604673957896) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105591) (lf 1062970471157170268) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 1080971125435793466) (lf 8117513259410799607882) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 102260219002924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361844068098148) (lf 1004413777510744084) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3473693) (lf 6272559594774731063308) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 882786895388868628) (lf 13221798021)) (node (lf 125355399856260) (lf 1080943082922672144) (lf 125355399856260) (lf 125355399856260)) (node (lf 63228026183699) (lf 8043744286519220420662) (lf 63228026183699) (lf 63228026183699)) (node (lf 1153054011731837160) (lf 107758515421232) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973579) (lf 1080971122617221136) (lf 8707773020082839044132) (lf 1140973579)) (node (lf 62126769446957) (lf 837753097467297816) (lf 62126769446957) (lf 62126769446957)) (node (lf 9224371956382669815962) (lf 1135039055815114836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615723) (lf 1004418178912763974) (lf 8389615723) (lf 8389615723))) (node (node (lf 702645114753925252) (lf 131952334995500) (lf 1099008059235991600) (lf 702645114753925252)) (node (lf 12953542813) (lf 1116978477548273692) (lf 12953542813) (lf 12953542813)) (node (lf 1990887) (lf 1004393985764278284) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 6051162634893771505672) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682637) (lf 113255335444515) (lf 1099008059235991632) (lf 121506840682637)) (node (lf 129207314800843) (lf 1080977167783411756) (lf 129207314800843) (lf 129207314800843)) (node (lf 2040041) (lf 1098983322371915796) (lf 2040041) (lf 2040041)) (node (lf 3162411) (lf 8707601870102859120652) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3342697) (lf 8117450179329202356244) (lf 1122313)) (node (lf 127554490237064) (lf 9150404794865009737744) (lf 127554490237064) (lf 127554490237064)) (node (lf 64327135158341) (lf 8855365002464456196160) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 129749620613168) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 878307490654584856) (lf 891803991053746214) (lf 7600842263877932630150)) (node (lf 417829) (lf 8855220865286147522584) (lf 417829) (lf 417829)) (node (lf 68725987057693) (lf 9298240000213807661152) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 1004423676739420234) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 981891932828155950) (lf 7748542345840383574084) (lf 12282159251)) (node (lf 1564855) (lf 7896134290838605381660) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 122604942393356) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 738665111048454152) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 136352529055828) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315480589) (lf 1135030259721961516) (lf 7315480589) (lf 7315480589)) (node (lf 9224444023324234301610) (lf 1004411579561197604) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375425) (lf 1098955282677366796) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 990868890010124300) (lf 1204359)) (node (lf 6509830173) (lf 5756068777307456864272) (lf 6509830173) (lf 6509830173)) (node (lf 113813078204559) (lf 8043708253324154880046) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 1099000915631702052) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 3473789) (lf 8707854076080038838292) (lf 2885902347)) (node (lf 24741897609229) (lf 963849490866536464) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843415) (lf 9150666030031676768320) (lf 1843415) (lf 1843415)) (node (lf 8121147479) (lf 1099000916571226162) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662170760) (lf 878307490923020316) (lf 97861903990832) (lf 87970662170760)) (node (lf 1107989974220161174) (lf 8265069170114444247064) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843423) (lf 74773166424072) (lf 1843423) (lf 1843423)) (node (lf 16980484317) (lf 1004423677276291154) (lf 16980484317) (lf 16980484317))) (node (node (lf 3959660571) (lf 1080963977066709046) (lf 990900775847329862) (lf 3959660571)) (node (lf 1630279) (lf 1116988373152940076) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 81370236190740) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 945830694042075144) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3277139) (lf 738671708118220820) (lf 2483200005)) (node (lf 15101075617) (lf 702640712344371216) (lf 15101075617) (lf 15101075617)) (node (lf 7583965201) (lf 7600923349557583544374) (lf 7583965201) (lf 7583965201)) (node (lf 62129722499121) (lf 882810541734133802) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3020038157) (lf 878301992559493136) (lf 1098968476816900132) (lf 3020038157)) (node (lf 855780147877691534) (lf 9298239956233342550032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357895706) (lf 9298239990318203011150) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121131113) (lf 1044957722250641476) (lf 8121131113) (lf 8121131113))) (node (node (lf 1220629) (lf 107214866432044) (lf 115454224498736) (lf 1220629)) (node (lf 67623924883483) (lf 8855446045267516456984) (lf 67623924883483) (lf 67623924883483)) (node (lf 876647) (lf 1044909887320743944) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 1098999263142862940) (lf 2056439) (lf 2056439))) (node (node (lf 10477894764999764770828) (lf 107215269298240) (lf 9003002010946742485066) (lf 10477894764999764770828)) (node (lf 1630345) (lf 1116994970222805036) (lf 1630345) (lf 1630345)) (node (lf 16712016103) (lf 945860935041040404) (lf 16712016103) (lf 16712016103)) (node (lf 3408159) (lf 666609716033650700) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 945837291111579668) (lf 2617319431)) (node (lf 12282355879) (lf 7084333429808762830864) (lf 12282355879) (lf 12282355879)) (node (lf 102158438020455122562727954) (lf 9150593966940080570422) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663525096) (lf 122609103093808) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5301723147) (lf 83565836787736) (lf 1062939679261327396) (lf 5301723147)) (node (lf 11216124835161333678124) (lf 963853888912719896) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 68725987057755) (lf 9150566962934502342742) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 1044957722384859206) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771907383428) (lf 136352529055788) (lf 1098976173398556722) (lf 85771907383428)) (node (lf 12886425756) (lf 783712102706954268) (lf 12886425756) (lf 12886425756)) (node (lf 1925283) (lf 860285394758287372) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 9002641686692668473352) (lf 8658034801) (lf 8658034801))) (node (node (lf 14832345237) (lf 1008919577168183374) (lf 9003074072938827055186) (lf 14832345237)) (node (lf 1053955576127045770) (lf 131948912214060) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742763) (lf 1004393987374891044) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 765688907835981836) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1188963496839159812) (lf 3457393) (lf 891794095449096212) (lf 1188963496839159812)) (node (lf 1400875) (lf 9297996761853464100880) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 981890277923520576) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306159701) (lf 882803389875388466) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 26939175854089) (lf 963877532842246168) (lf 9003001991155533185062) (lf 26939175854089)) (node (lf 7852154917) (lf 7600878297068635340824) (lf 7852154917) (lf 7852154917)) (node (lf 8389369885) (lf 105013293342740) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025499227553884) (lf 1062960575552520266) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429905047) (lf 1080959579020197934) (lf 9002920942854914785348) (lf 14429905047)) (node (lf 140750441922720) (lf 1080949679992766492) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443580645) (lf 1004423672578670604) (lf 16443580645) (lf 16443580645)) (node (lf 9482761497348356702400) (lf 8560054936911655288840) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564833) (lf 1008923977362178134) (lf 1564833) (lf 1564833)) (node (lf 7315628113) (lf 7084369475098456277038) (lf 7315628113) (lf 7315628113)) (node (lf 68727060930605) (lf 105014366961700) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 7453367388276404027404) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 8117513225325939146764) (lf 1597579)) (node (lf 4362346513) (lf 6862873421732043227152) (lf 4362346513) (lf 4362346513)) (node (lf 999912930287337614) (lf 981880382318870574) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 1004410480183771174) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 3383707) (lf 9003074038853966594068) (lf 11476770955)) (node (lf 59926672416805) (lf 1116971880478834704) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761433) (lf 1008919572671791182) (lf 1761433) (lf 1761433)) (node (lf 16712130791) (lf 909834889686761540) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 981891931620196380) (lf 909834881834975280) (lf 5570207763)) (node (lf 450585) (lf 981868287690965016) (lf 450585) (lf 450585)) (node (lf 1843297) (lf 882780300131205128) (lf 1843297) (lf 1843297)) (node (lf 1056863) (lf 1062964968028889170) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 1135014320695902262) (lf 8707854103567829532742) (lf 10537361555)) (node (lf 12027664488512300269574) (lf 100061195714604) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 882810540257738772) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 1098953083654373384) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 8707601874500905631764) (lf 10000343173)) (node (lf 417827) (lf 783705503087034384) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 9150449851752004452406) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991999184944) (lf 990885382885965866) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 86321394720901) (lf 927831143100301328) (lf 882795692287361060) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 6715317487938654404632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733373595) (lf 1080981565829988436) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130793) (lf 1098986074036666436) (lf 16712130793) (lf 16712130793))) (node (node (lf 46731190542357) (lf 113262784528428) (lf 134148203872304) (lf 46731190542357)) (node (lf 11585104751532957843482) (lf 783712100156801052) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942115) (lf 1098953083654496264) (lf 942115) (lf 942115)) (node (lf 2023663) (lf 1062977070374420584) (lf 2023663) (lf 2023663))) (node (node (lf 10478164980977407000588) (lf 1008913531800387648) (lf 1044950569250865232) (lf 10478164980977407000588)) (node (lf 1908873) (lf 963875879145439276) (lf 1908873) (lf 1908873)) (node (lf 16175145189) (lf 990873288258060308) (lf 16175145189) (lf 16175145189)) (node (lf 3178789) (lf 8707529812508821061644) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 1098959680723877908) (lf 10134560903)) (node (lf 15503646887) (lf 8855220860888101011472) (lf 15503646887) (lf 15503646887)) (node (lf 1089990970954113218) (lf 8265006138411358617658) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 115455096930352) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 783709901133471768) (lf 8707908128071660404772) (lf 9731956871)) (node (lf 102816619585683) (lf 1116976278525018136) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398294557) (lf 9298167937122211463254) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 1098987173548294214) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 819750800632234030) (lf 8707908135768241799218) (lf 5838675991)) (node (lf 16912957596) (lf 7084369465202851627036) (lf 16912957596) (lf 16912957596)) (node (lf 1876069) (lf 882782499154460684) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 666607517010395144) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 1117005970372755534) (lf 270359) (lf 270359)) (node (lf 6241787979) (lf 1080981565829988396) (lf 6241787979) (lf 6241787979)) (node (lf 16846266603) (lf 122606552743972) (lf 16846266603) (lf 16846266603)) (node (lf 3244337) (lf 801717702841729036) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3178869) (lf 8117477200926966628372) (lf 1122439)) (node (lf 90068884532266470469812234) (lf 8043645186436697161744) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12544308438262509764628) (lf 1135012667535818816) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121131093) (lf 909824987639660594) (lf 8121131093) (lf 8121131093))) (node (node (lf 44533509398541) (lf 1080953530968047640) (lf 990885382684278826) (lf 44533509398541)) (node (lf 958485) (lf 9150404799263056248856) (lf 958485) (lf 958485)) (node (lf 139103322218653) (lf 107764958093380) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599029) (lf 115455096930384) (lf 16980599029) (lf 16980599029))) (node (node (lf 10330320810210796666888) (lf 1116988373153112110) (lf 1062957271447371844) (lf 10330320810210796666888)) (node (lf 614467) (lf 8265123215508996046876) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1062926485121916940) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 1062924286098276360) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 1008926176385433690) (lf 1564827) (lf 1564827)) (node (lf 6241689613) (lf 7600896323561772761134) (lf 6241689613) (lf 6241689613)) (node (lf 139104396091627) (lf 945846088077295652) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293509) (lf 8560172032700990390284) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p35970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bd60e2820ca5e700e41c8484590be21123f0c8890fc14bc6310864ea5df08b408b459f8b3e165c36452ed8afe0e52975c5ff0c021572974c1ad02b10ad63a582b504194b9e03585a1075d4b9607480e500490e461bd8390a5c7143c3b08524a5c31d84274813f191a499c96e44638712118a96fc4e925814b7610a92db832e06ea8c2c473230520fe23d84732309077e3ac8513096a10fc4238849113e225442a883f0a4a077c24152d98eb213a464692d7842e21840dd87b38fee1eca960c223258112d60ce86d7087e12d2860c22d031d06e692981b8a07340e4860903308da430a294c50f0a514b5630e861b0ab94b4e1b7816b06254b4610b84e9259f143c3ac85250d724b3642c88879112221a646c50f042e13a42924c8598f6321421f8c8ca5970f9c2009012a59342648c6847123a54b1e39787370e31118e3388462a58b44ac82f84712289118e0998462970713cc2728b82a5871d9491e92b30ab94b0628787610a4a490c1ba52bf83e207ec0c752bd83f2081c0c752bb809e0e5295cc12908c94ade28d851709514ad628c851b08bd4ace2cf859b0e954ac6112818ea1b70b2c608503b871204a42315039a1b640e4234903aa1b711dc23890daa47b1d9491e52af8712118a956c58d00b216ac03992ab90da1e4e4298792a553401c809840d20394a9e8b59177081a4602952c0d305554a8e2f680ab05194a863a7867d0de90af61b882bc849f09042c2824ea53f15942d5529d8c5218942ae5297847a024c13f43778eea0dda94ad295252e3ff41f39022a52f4a5494b83e520014a6e2b28390a533090418b8260a52f0fac94ad011201a0ff47fb529387f20fd41f19170a523012c0a7528f86da198c333834ca51b0fb41f4918aa517090494547ff90a61ffa945c047049d4a262be87130d194a1e38a868e8f4b1fb43d25285828e06ea941c5750b2e4992210c51701c61082940c61706d20b2c06982a8a4ff038408a527d8a1e1d7421c8526a4f749943b1874aa4f30e1428e851b075d49de11a9260a4eb026413e41198bf217d45f74113823207d40895273a4e615c42b69192a4e7431c2b490c8a4e304cc233526f8f1e1fea033c38500ce03b41d7526d81420f523eac89f0fa949ae0fb8209022149a628785270372499e42b87ad912a1eb243ac8751041499636d86d90ab9498e119926181c2045a065c5e50c59031e063800d0195497e05083d6a4bb44f41f3912ea4b70dac3b78376a4b349648bf924d22d9496692c83e907ce406a92cd1ab0802402292bc5e907ae0f4c00e86e10ab93e467c28f9d07ce3e4292ac36b06ed494e0f38104a4a30e14119811700ce038c1d7524f833212da926c3ef07ce3fe290bc51d01da485a925c0a107b14926924917f07fe406a924c3fd08063fe2923d017238e10048bd52458aea178430352438fe6217642f885ca48301143e48024a47f1b5c0ce833ca47b186c3a5523b846e0dda91cc67102660ba291bc0e10466043a91ac6610aba1a7c3485233849648c6038922f8f821e3e447878ea45b1884329522b83b20322914c7650e31489e3bd87f8a44b1c5c30452238522092a910c0c103860724106521f868e0832438c88310e148760e6921b821a030290cc6ad02ee0c5a0c3c18703020832908c5590a8e0e52325c64b0c921d2a907c66f0dd20baa3d1c21703de14943da889f10a91b0643987a28d771aec360874aa413187c329483783ea07cc15e873f0631056636e84ca82a7056400781528d8f027c06046bf8d7e1b1c3a54657870e20da328c6510e62195a41bc5ed01560f5a3e4c1250246083207cd2110f9103de07b80f901e2482441b920ea42f18ac21042bb86e20aea90ac51d0c5610928f7c24723dd484e28e8420906f20dc909480b90a6202a909c02f0056413c01381d30195482607c9209005a00a47e44875913e21d2407c88d101d200e2c392048ef71dec4015211911a21a240fc879103d205e1c18816a41f00b485747cf911a1f3a906c3eb2249482e0b6820ca41303dc90488378b0e0e0c01383948f031e0441b4005800a0004435c58d07411dfe3bf886a8a7316ac29c8684900b1dfc4025209805e00a47f048178b060e5215bc371056d1e163c288168f971f2c44787d0a40f22343e452058482093a901c58f0b5548060948156821304248ffc85b0f3b21e43ce460d844e02fc0ed417182e205d401246098c1a151430451fd82e605bc01251fb82d2059c01251f98dba06942654b0d8bf602dc2034aff8ca615d432a478b8fc6227c448437586c60dd23c4c61708661d7428880d30442149c42a885b0f161e24423879d10ee12dc08283ef0c851a5609382e880f301e404080248d1f1a542a3868e95eb2bfc586832d06422bd2586caff187e0c7c5864aff86560c741948afea2033f6c7ea82a322013f6e14f829d05223f6a850cfc5216a0a6c85051f784860abc14351f5a1c242dc1508fd0a3e70a8c14f8feea3e30ff47cc51ef824e199c17451e9834606848f451ed848600642a88260849708e412551eb8486153c1708260a3cf479c4e188bd0596259a8f3d1e712f20b1c46751e9824e00942ac82eaa3cf0b2416988b2a3cb1cd439991e380ca01a410651e185920b4c53051df80920e528eec04502ad3d3e7a791dd005200b47d651dd9e9e3d640198f4c9e9f00ac01880371e9d) (ReplayFast.packedGroup 6 0x4eee42a8522a773012c0c753b789de1d4c29353b5832e1b4c19f53b38ee214ba9d8c5e305113f5e14e8fd6a75f088c3b08528a417146c90553ad8ee619523f8c8810fe14eae10f82cd016e4cfa9d4c14d029600929acc76726b14e9e3ba928ca74b0adc15e862505194e8e0638fe4a743079c99f539f832e4e760de939b8f5a215c29153998f8e20029cbd1ff0a514e56044822d27024e4e101818ea7231b5c1e284b6a71f47f418c533989de4ce29c6c6e9099d4e2e31093898b9a19529c3c08d26d54e1604692628327064c0dd5339842e10e416880b324fa4ce442d81e70f3a04129c1c69b02ca12129c0c089045a043a9bfc16b062d4cc630a9330a6fb3f247eb82911fc94dee00782e8a6f30b1c069933ea6ef0114061533f86ea4cfc082537581be045a9b9c08d24ed4d362fa875109ee066436883c50dee4d3425b47b78f5a1eda44dc6f70f671ecc44d53718b9a49329b7c08d02254db62e68650a6d7038c08b5369833a1b5c19f5367837a1ebc0825365833a12da9b1c16b06314d8604592eea6bf0e9c2ae43b981c6108c32a83b9022d4d763a984eb0bf64d6e9888526a4a7494c0de5359845613fc2975357834a13329aac61508214d4e0fe8110a6a31b4425b534f876e045a9a6c7ed11314ce610b9338a697088430a9321a642190a9a4c1af0dd213329a3c3a5083d4d1609f81ba8c8f0cfc13b82ba8c83191c38e8640a68708549a0533ba6761fcc42e8528a6831d7c1ba533f8f3e1fca99ec0e105754cee3b08374a67349f499bd26703794cd642e87d8a667038498c52438ec20dd49218526a6630354208532f832e06f2996d12507ea3fa2995c0a101914ca61f98fe0a64f06f49338526a64b1fd443e5323846a14ba990d31d0a514c7e0c1820ca63b217443d531b90421e6298cc62105754c5e31582baa62b186415547af8f3a1eba989c7810ff94c4637b930f9102215a986d27d261747fc083437786d60dda984c86310a94b0e3c38854a54b0ebc1e0405f8452495202ec05d00be083294dc7830f754a361179254821310e4084927ca50707bc4325275816a17d43a882130f43041432187a110f949a630f8422a4af187c326524f8da2220a926c61f0ca949263a984ef2609491e237904ea47b21dc321523b8c420ae23f5c33f0fd62182911c7e306794886099867105d5487612192c2856b0dc415a51e9808a48823d1c50f0f4514e62b185388f1313543c441df8d2e077a453c21724d1229601692328a4b1d6429248a3a492491a450c24723d112d628884b4913f0fbc9464895805e4a6a449c6db24790e561c38394911f0da4952488d84864a0a444c5db24e9220e288924e906f07dc41b48798ee248ea435c37d10d5217e1f0924c90a700f490e484f870e495a3fbc56724450aa61b482a884ff08f413f427d847a09f21e6c37f0799149e2878526873b0df41ce43a386fa0e8a12ac23b04a9094e11d825285570da4155430b86ce0c2a19dc36506750ab61b482ac88ab0e0422a439f86fa0e7a1d0c37d074111461c0845088b30e0422c44538702114a259c511096512de28884b68823145420847b98fee1ee23fac7f70fe91fae3fb87ea8fb71fdc3ed47a18fee1e820f7c85f03dd1ec642f87b0904f217c41347ed90be213a3cfc85f0f3d00263f680088f8f1fb43e347958fda1e523c1c8530f0520be429882e8f2f214c3cb487790f221da412c879104920ee444883a908322244204881912a224a424c895109120e644a8838903b225440e47e5912a1f92431c89f10c51e1e44f8786908f227c423483d913e20f2410c89f10411f8e44f87e290e721cc440482d910620b2409c88310251f7e44187de9057223c41547dd911e1f723dec88d0f791de6446877890632234418472b91461caa44ec8a70e55219e450872a90cb22943954863913a1caa2a0c8650a811ef643185408f77219c2a041ef8f7607ba3dcc7bd03dd1ed63dc81ee8f0f1ed40f740098f0e00223c1c78300111df63be80088ef31de40045307809a4bfa19cc36506710cf61b2833c867f0d9419f44838a26120a243c513090d121628984848827145420944578702115a982c50f0a49148628785208a47143c29152ed87064bb2974c51925d14b8e11192e282b314640ac4377846e0dda8efc38323bd4aee1c192baa5730e2495c527d844249f2981c23324fd49b61c3926ca4e319c4938524b870e492a907c247241d48fe1b2923ea4bf0e1c92f5211809248428fcc4fd23f10ae61b882b8857f0dc415f44258a3a1092143c245050d0a2e122828a851309141445301870e477a263c519098d4bfe1c1839487b70e1c1ed43d5870e0f521e9c38707a51a561238694883f147420f441d8a3a1072211c51d08450c561b7831486330dbc18c431b86de0c6a22fc38908bd0d361b6834c84c3090c130428d848a0a328fbc0a323ed0b9612382e485d3091c17444678712119a230c38908c1125628d849486270dbc189431786de0c5a176c24705d90b9e12382e685d7091c175428f848a0a3a1d7c385075d0f5e1c383d687b30e1c1ec446587121192267c519099d132e28c84ca8993146426444cd8a321332297c5170a5d4b9e1c292e6a56b0e2495a52a3848a4a8a91cc247247148661b79218a5fb013440b52fb8aee1a3297cc6210ca94bde42c87a991121ea23dbc7b703dd)) (q (ReplayFast.packedGroup 6 0xbdc7044e3b86fa197411f836d06e20a3c2c694f30ef61ef477b886b1c86102c2ea83d71c7553ce43485a905ee38343198df69def16341be8ef6a9e30bdc6f54ef78ef61ef443585db0bae102c1eb8ef6a9df34f468782f71a3553b6a0085aaa9d7175c3de5233801e4bfa04ac0951b1d48be3c088088f13067436b87889d8f03ec14e92329cfb48bc1254db1943a0c945104dab850e38d2695c2891c69025673e94e90e8e08241b7837125764bfc005800d001e009c0268043009209842a6854f0b1616ec04a842307ad02561b6836f05da53ac6d5837f012a36c46958ec71bee01641b6836f05da08e4a76877b0ef20e8c08f811d1d0712049578e82a9db1e343df8071016e092c17a85671d1539f6a74836d0e8e08241b7837108464aec97f800b001a003c026804904c215342a783d705da53ac1f18dab9b5637c417a8e7ca9d7350c6ab82f51a912a465578427152153a61b7837129cf16840358260a9cb1534a71c01504c153862f0924aa9bf005406154dd83a6030aa6dc04503aa4caaa6cc58d0739535e25c924a8bfb18d42fe54d58e2e07641ae54d388f60e42a68c58323bd533e1b7837106d653365fb832715cd532e332868aa9930db41b794c7826619c417654c58bc2180a44ecc97064e30f23edc7db1139530e1b68371296953061b7836b1c5f2f1c1918ba89c370db41b893b09bab074c1ab4d8f9baa363c1b6836f05e20bfc7178e1b297f199c17354a98b024a2a6eacdd506da0dac1ab4dd5a97e0db4a548dd500961cf439a836b240a16040eb871906b152fea548dd5297b012c12754a9a9520bbc70d54bb8aee1a42a5cc1d523b952de2bf94a6a96b027c14354b38b1a01641d154b18b1a4a7aa57c489207552b60948154a957160ca5354a986da0dbc17394210cce363c1808e2ea94f010c97f54a58e260d62a1ac6172869528e1b286d310c54cfe3af821f05a64cfaa50c24504860ae2a4fc223044229e2a4ec7732519526e21f83c509b646ba337c76b0b96193a335c66f0cd5526636986f68f130b2c3c45497816a084c0de54958ee24c8a9e7c0db279d4d7e1e7935ea92721743f6852703ba12daa48c4d70da21d4c10b930f276d50a611080d5285214a2a47c1af0dd2132aa0fc753283d523606e80df004902c605881950379503e11b940ea91713541e28427234d5226110842f27c9521e119925aa76b09e49da548589de06f2a41c15f0d2e120a44dc4f7113552063f28866a8ff15cc1c8547d89de17dc44d5241813e09149205477813e032208cd47702322faa99bd33726091fae0cb8217276e1b4c3f5547b864e2e9a859d47b05460a84859547b9fd60a7c7e65479a1be453414e9026a8ef04642fd8ceea8eb19ec96754738bee1beaa38c177092951be368935aa8db05740af8ba0a8d74a5444f9171080246d2098c131025a08329aec6d326b951a615090dc96f313ac27684e516f1519e0058015019151961b78878a8c7518c55884271525518e21a842b196151861b681a30419514e27d852e875303ac30f83a89947328c2178a9ea7b747ac9ed4ceda8a633b2a2fd45f19da2ad42178cb4a8bf517c21c84311961517e558842d1525517631580ed0845516e04f9456a8b3089c9c354578bc60a2aa2ac28b0146027c08a5453884e32d2a28d451156210cc55a5451886a10dc676544f863a29baa26c19909be4a1291ec4f70bea1d4410b8433276e48f49ad544b84261d4405a93e0a4a7084c3cf87b124a5512605a8213086a5112a23c0d5042610bca22d3b7288747fc08253e38eba08849f1539784424e5c0835441807a0302961c50f02be4b0c2945431a86206a4172543f80ae0952a0ac62b282950f615b8203063550c691c943105cd50ee2f5828ca87304f410881baa86f1b4437b54358596190a3d7c7af038150ce05a889aa86319bc265520f8e6e483c18b542f82de0c4aa16c2b7050247f2a15c2df25c950a62089427904a216aa12c2db247d508e273821d283d508609382e4a83f4c14987d30f0de9507606a80d318354d6e3a9935aa8374c3c2935419a5ca0af2a0bc389070e1322a0ac0ed0579504e90b92a30325504600b814ea81f1dd4297540d8e5a1cc4266940b83fa484aa04d2550e5e1cc49ff54078fca1f5aa02c251111d226e0cb86d3113606f23dbc7b7037548f642d87232479500e3d986f4a8031dfc2a0531784ae0ae415b873f262d4ffe12b82bd262f080c18c433d83360cf20c9c0ed262d04e609c8192a7fb023408b53fb82be1eda9d9c22b27654fe61df8654a5db012497653f7a61e4c129fac1fd022d490e1119242a4bb497489053f38a8a154c34853f180824fbe2c09204a7db210442c531ba63610421d4c3a908454fae84591cf08f611cc8bf91c12422125c22f53e99092215a9f3c375037a1ec43f953e581aa04129ccd39907214f8e30a80d50f414f862fa93c0a7bf1dc49c4483d907a2154294419f833e068401253dd84a209ca9edc30d05d14f664248822a797185c069885510b61f543ce887725024f2c08253ab8eaa4eaa9ebcfe91fc20f947f153d587d244a29e9c6a50e954f461e293cf8c321042335c66b0e954f3630c82a8a7970a6c32153c9809648129e3c5ab278b1dfc3e053c3a7860ffc1f6911ea78744941f49130a783034c30b87a0a6374c6c08253bf8f3a216c29153bd8f0e) (q (ReplayFast.packedGroup 6 0x2b8a721c36d06e2390a79dc05700e53cd616c836d06de50847418f2f8602367a76fc2a304953b4e2c680590b5201c421883a09d8f163431985a89d3316346c74deba55616a26c7c63b0b51303e16182cd181d358e2c685a89a470b2c1698ae69a3719949574d0f86462902102c323170d02566c78095040a09941338d631a46346c01d802f1a1d346e1b783710b2e098400b800b04ca346c0ab81d303ae35241ff8e029a370dbc1b8859704c2005c028800b04ce15cc1778edf1a36392c0ab81d31d8e355a6edc1d30191348e6b18d2306de09946f28ebf23de0bbc73a4d639ac60bec1778edf1b35358e1328d8905e23b7c6f04d2384ce0994a748d231ac615bc17e8deb1a1e3624017817d08f653cc6d2d26f0721348e1328d231ac70bf46f24d2386de0dc42cb8261002a0144005826704ca358c691847505fa380a691c56f1b4a348c07894dd05fa376c07d8d489b4b0bf46874d6386de0dc42cb8261002e002c4354d3d807634d69cc824a9a4700bc1c8926f00e121ae0eb8156840b02546c7820510d5342e40587ba840b34d4a84826329d253941028e991a3a0164685886d0f26348c013804b00e605f46cf4d239c6e39343a387350e86093c75f86c90d6e48142c08eb90c9e18d414a8bf09a1753a474c858d2a1216ac35b8ebf0b0a541a102d4e91da60814685802f06de0dc469e8da51a4601cc03b805101f609846b18f198a864a2a691c73506de1d0c1b58d229b4b1cd43a1805929e601c46d2824f0d9136960bd836f06d63694a608e53864e0cbc5cd4da586e20dac16682c3299e304269ec02f0e6a0dbc3a1836b1ca653cc691c17b049e1b2457a4d0b805e53a413194e506de0dc4005804b008e0934130858b1e6a1ac494f886d0f2e342c69180b5016e03eca778e491ca5348e6a18e491ac5342e038807700b205f46d24205840a161490282630096342c76f82f11a35081613182050e6a07dc1b7874306d61b2469e94a51e5e3cec1318d23253e21b43ff839108f63c6279dc263004e00e478ccd0b240a151ca7f82f31a353b4e3ca886f04c63b4c013802f1a46093ca52929e9da71e54437880107223b4c3ca886f1e313cd610281f706de0dac79a4f1984c608140fb836f06d63c643588f35a40a3cbe9dc8af49e330dbc1b8929f0b163b66130800b24093b4e13194e9040a1cd40fb836f0e860dc41b585430b0a1604130824d002e1b2457a818f02ae3b4c79784011e8e3c6476c4f2f9ac6360c78cc6b729613b4e10281f706de0dac57a818f03aa3c641fe8ed31cc53c667a384751e5d3b4e1fe86351e6a3ace35b85ae9a6b54241318eb31a6a00bca858f3b1da61e54a8688010b0a0e447a0847508f611bc200824d1e52370c78c8d79240307649004ed3a9d23b4c1318d3500b200bc39a87432a22161403986c902f653d2a88d4e91da6098c69a8059005e01cc0be93c91b85542ea728e4104c61604a85550f8a9a182aa86c26329ca3904a85d2051cd234d4102820903ee012c0238dc3031e35e4087817d052603ec50c54e586da0dbc1b8828929ca0a1aa84d5091d6615ac79d856f1cf23d02a84c55f0aca158ca83d2051d06012c1788d9e90d7025443595070ace15946f255079d6615cc704486b812a21ac6c755058e8e1cd432a55038a9a180a421c82510854c6e2be931aaa03154c30154ff86da0dbc09382eca9fb0b4c1658c06a9f7178492f54f98afa1c443454df78972117a435cdf710d553de389868ea9eb0dbc1b58af4a9e7016403954a58d6e34f298dc6031e47154c3464df786da0dac76f8df71e46529475f4df79dbe37dc98d8de0a9e3199481d531b86da0dac17994a51c2537de6fb82ef263553be6a18d931b2a03ec04980baa6373b7c74a8e7986da0daca524df780763b7ca7482f71cf23a2c7258df70f8a1f043ff877f072219fca584df78fee386c71a486b90d63b7c7918df71c123bde17b8e8a9bef3bdc6fb8e0c9def3b7ca7482f7007639e47478ef704960a7c7254f239bca38ee17b8e749bef0fcc6fb4d2b8be61ef2435c86b1a5638ea724c0591b5705f40394d2ba9d20db41b88e491d063b7c6f08e8f007636ac2a68ef704960a646954ef78b1a1f043bf85a90c6a392a6d5c03b06da0dbc1b88261002a018468d863104960a646d54edf86da0dbc1b882e705ca153c00b82609d070db41b78ebf297e39d2724c36d06de39e4a5f8ede9c770db41b78f41297e3a2a435c86b1c763aca721c09f051d38ee79d83f31e0d21ae177886a9a4753a41b783710b16163413080611a4521ae72194e906de0dc46f28d0f1bd63834030858d1bb6098431a854f0b5221a443583e71be121ae1bd823f1c7637642eb886b0f79390e03794e9078121ae32f8dfd06de0dc41fe84011c06352425c80a108ca0f6400b854d04c118c601783f308020f9c2c680590f7e1f143e0877b0f261dfc435807300e216a410c80d50c6a18c498d4e3b86da0dc42f680ab051d120631a85a8812b363ca74836d06de0dc404a85430abe15142a385870af2160c2bf826100a2005400b8061051e0bb4a778e3b1dbe3d0474a8e131e8e39241be858d047e00b42eb829904961efc3bd87bd0746197c24092af1e4538ee1b6836f05da0dc41478e3b1cf237847458e351d1e0df42c68239005a175c14c824b0f7e1dec3de83a30cb63a0a71dd4f11c76) (ReplayFast.packedGroup 6 0x399c79c86350d6e33ca719caad0176146428e8d471b9a370493683eb1b5d2ab605d94dd2952351a05dcaad28e202ea438c4011bd102ee05d8aad2a5e10041fd8ea68f2f19fc66745fd80524ab205dcaad1b9a02ec70885190a3a0f4c2a293c881772ab454c85fd10e202ec6e68e330f2e3adc7904e338a3614742c7858d1db91e5e72395370f2e159c11c85190a3a38cc2e883d29c8f54dc3cb80330ace1efc1254e3387021f3c3de92970cbe196c1988e932a7a3d2a05dc0bb1b322ab405d85190a3a0f4c2a28401260e3942438caad2a6e02ec719479785460a5c72345fda8e22ab205dcaad28e22ab405d952f0bfa3ccc1ff8ebc8bfb10042018eb081772a64aa287c310e21f143cb829d0066159c28b85190a3a0f54281850107a602440d986eb0ba202ec07f85fd1e2155160198567053a092aa9fc58725752a9e28d8519154d3c762068f1c9caf395c056820b0a3607e428c8ee7022a03fc5534aadaa8a547ca9f4aa7953a2ab421f8aa6aaa7159c1254edd9dba4b9c716555183ae145c28c9530aa9f178c146554d8b1e1634aa5cdd725ce37ba79fc5170a323cfa227c779089e1ef2aa2d53f1b5e4f5c1f78dccaa7f5514a9f4da98a3614742c7858d1b224b9c6d44a8b881a03f45455545aa8a0fb41fc8ee6aa9300341465397885e03549cb55478a3614742c7858d1d3b387c9738e9c9dc7146c28e8e3125ce3b8aaa2ceef2a8e54e4aa2554787de3ccaaa2c3e91d61550e2f18604aa834c74321553f9b5e0fb46e0553d8cce546e09382eaaa1f1614a84c04124093d1628c851d24d93cfe38a85009e5b1c4c3494f1d80b616441d04a8d88c24ad400b854f24f12a2e28d85190a3a2a2c21f8a8c8f6b21043da4e838cce049c7414f0b80c649e277ac5170a323a360ec85029afb151c9194a999e1635f477a83e11531371e2a1950e9533146c28c8a991e3a0e24938950729fe3a3254ccf3f15324f5c7964a999b8e3d146be8ef5095a11ac54c4dc79e7e3b5c6e38f2c9daf145c28c95089b8f35f477a84ad153211b4234951b1b8d2a666be8ef50416145c0fc85190a3a330c64e8f0b081a10bc76b934f153154ee05681f90402146409b81b503b612b42368b72aa7315fc9834eb78a36146428e83d507a6006c2a984669afb146428e8eb724da35f2a9bc5190a3a54d605585ed07b554ce33382ea9d6f3adca388f3e9d6f1004a978eb6aa631c542834b35966a2cca58ac5190a3a2c5421f8b10966b10b459a4e8d9d1a371c17c8f44aa5f146428e83d507a600342a292feaa5b10cc58c552b8a2e14745908b11085a2c8a06cc71d0a4d035e06b80d90ef11fc63f886f2aa535374a5481daaa4f1614945552586820d62a91d4bd0e3154860268154a79b036c9e64b2d8a2e146c28e8b13165610b4596551f8a32145c0eb8502aa3b1d143998654aa374bf475b55198eba10e493e9517a63a1912a8ac6d729025092a89ce7d00ed54462a9860aaa1b0a9c129550b8a36146432c865b1ae604a423355098e221402a83c51b0a3253d2948c127252153fe33292b4a9eb04a423054ef871249c2a74cd6725ce353aa6ec58127914f0ea3893c327ae35daa38c5190a3a4f9e2f083d2a7af145c28c87170a014f0e1f283ff1ad54e863a986faa6a713dc21b80b504261d4416993a127cd3dc69e193d69edf090c120826c9ed707c49a94f5b80b6094a7accf5b05ee0be47ac4f5b9eb60c047b54f358086013479a8f67009e010c02682fd1eb13db61a0828c9e6b3cd4a38804f00860c041c98f7129aa3db41f18f6ea9ab17849dc4f718086013c1808f7107f23dbaa67c6dd098d53262f1860aa983178c303547180863cd41c99470a94b1aa42ae54719f3e51c47cf85e107c63e52a38c3f927723e927c7c5e107ad3cd61dd8043009e3cd41808f7307f63dba79dc5ed07b13cd6021804f004e3eac7d48f7505463e7c1d88f8f1e47158476393c504953a5628081a50a153a3e280850b1d0f06942674e8386820baa709c4990a0137f62c68059074137c62c685aa9bc31ab4a384dcf808a36f60ab8d9b803603226abc2ef1aad0d6e1b6836b03ae0d6a6c1c4b92571350e6c187491a86360c70987491b7a39e46cd4dc986da0daca6a4dbd9b7a366e6e78d9a9b7b37846fe8df11b9236f2709cd830e9239d417a8d9e9c1b006c0624d439aae0bd46a14dc987fa3722701c21527cd366e6cd83011d29373e17b82f51b9d37f66e482f51d1d37c617a83fd1d0d37861b6836b03b20d6e38a835a9bb315f43494dd58bc2182a6c4c7931e75360e3a48de11bca35241b6836b06b20d5c0e981d91b12375470687131b0537561fe8e029b070be47094d358a8a3c8a630c36d06d6375260fd26f00e51d2669a8d831a9253241b6836f06e20dac172942105ce006c2a98667051e37641ac8dfd1bca3624238873d06da1d2439a837106d60d5c0ec91f91c061c64a708df1095a318460f827917a5360e1b6836f27320b9c2a38e832516360a741c36d06de0b9c2a38f4705fe4a2c6a14e43a40e094a69ac2d91a6a15cc2b88e829a6b3d1c79a8d351c864e646c14e439e6a3d1c69a83011a8534d617d8d349b6f00540624d93801e006c0614d3586da0dbc17394c91b6e4e646e7846f1b2a154c7218d9300760a4469a53b98e2e182a9ccc36d06de52fa7a3c36d06de5082571c325065e)))) (q (q (ReplayFast.packedGroup 6 0x202c713845500a60df406b851d1c62158c32d8e252a5e388c20689cf077a34545468dfd0ba2342a546c02b00a601644058e270cb6158c08e845506fa035c28c851d139e37f464e880d100a00242a0809107960f6c711480b8a3614641c492711c3a53fc17c8e30823b146c28c811f023a389ca778e1c8d6700e401d83a31bad115617d86b30b46202c22a8de908f6385a22ac137151a115470f4a8d826e11ec718845584c61152405ca8d0d66014ca7f8ead1c02389c2b2803904c604dc4058d30951b1acc029847108da11cc6f48e1f1d863ac41318a8b9516158476b8ebc95173484015813710174af495b817d0d624ab2359c0530d66161c2a392b50b06202c77a83bd15151acea5380530a36146495d86b323be2a2c919846095172a2c69884731e7e3502545d52f041607e417d8d4d1bea38040888a8b1bf51ace3598a8d08da38046988f01005a01646d5878d0ef637f4206952f1dd52a3606b8e071a663c142b3853d0f1a1e543bd886f1bfa10a42d4480b90163ce42398f16901711e42368f268d670e0c28d851924e253fc35984791c2e0bd474b46b39c0e3ce417b8e888cbb202c3e2453d9a66119e0158e4888ab1ccc28b851b0e824af436484a880a711546d780530aca3404027855f25fd014e2d184551b5e14f40298467074604dc69387330a2e146c3a085191d96547495e817d09522cb436494ff1b8210fc59a8b1488cf11546d7953f1a020dec29e8d27112a1fec3bf80d70a2e146c23386b30951119e29e85a308aa36bc1d181372579014e2d184551b5e0e8c29e8d2708ce37041c080531dc6161432e8cfb0016013c93c8d010a9e22543fd877f151a1a4267dc4551b5e168c1d180531dc6161432e84671b820e0429e8d2700564bfc680889510021fec3ca877f151a4adc0bd86910a9e36d2546c0d70d671ac494f465d88ce37042388dba80a7119c6e085a308aa36bc1d1847308ce014c6e044678a3614645464053870a19742d184551b5e0e8c233853d1a4e00ac67d850d0702373435886b3256e05ec1d88d0100a622526e6c53d1a4e035c2d5886d0ffe22546ddc3b11a0136be28d851d2a95366643787c72aa511562d182fb0176120422a8dae9a03146c28e8e9c88ab011417784550f6b074c2c5c12702ad119e08f811d08ce370433884548a7b0edc2d18e210b1614f41318def0f6a120412f91ef05de11523dac3b71c42098c17d8dee88cf146c28c811b023e119c6e047a383a64dda2c5c3b70b15197628d85190cb619746e0927108a9162e2c58def05fa3b8a2c5c2631c4114f67858e210a7a098c6f7453d8a7a11542d182fb017636ec240453d9e16388413182ef1bdd035e2c5858f0b1a035c6938f0b1c66163c2c680d71a4e388417d82631b31115628d851d1b99014e3fc880110621e943ca845508ae05240cc807700e6084c02a80530f6a121206bc58d0b1e081c28d87410a3a168c6808ee301ae0e8c2408d9905de38cc97383190a7747bc70e40d780de04dc95e817d0b1a163c6808ee31c8e551c0178cfb0a6214ec29e85170a321474a7f92b71b821ac4238811f07222c845888b1f0ff220043fd80d70f4a1e543bf814900e616bc0cc84d900aa1d743d14e478b1a163c1d88d011dc6160c71982fb25763662719c58d0b1e168c05d83a3090236bc6cc82ef1ace39ea680c5a305fa0bfc7194cfb8a36147468092e719f538ce1d18d989b9b39ec9738e1c9b83146c28e8e2725ce3b3a6ddcd671b5d36d693c805100e5349e28d851d1a4e4b9c68a4daf8a361474a744da9808a074c0a74da38aa6151c3054d9d813e3db26ccc51b0a3a55326c7c09f0515361ea8382ef1d0a359e0938d5583a6477239dc5d5090202ec39d94f7094e351e0e9815299d31e544064c85894e055417781271ab51cee9e18d608bab4bf4240c0bb1a8e17546e6848125da368c28c94e11b5e0f9476b8dc08903374c24085190176351c2ea8dcd29c236bc1bf8a99074636342b382391b5236d439d8da30afe32142a0877f1b3233162b38d8e990b17546e687450e66174432a86068e771464a7083dd1b5d175605d8d470a3214742ea83e11b6917569368dae87470e8c77a873a8903146c28c865b0cba36eca778d9c88831cec1d181d50a2e146428143a38e7602ec6a38a99040e1ccc3a083a30632353caa886c91b0e110435b8d672aa2361ca838d730096120462683051ab6049c435448188de0ec46b04441872e2a641d18d4f0b1e08ec6748d810ac2541c6b983810e661d043648d870d6e542c95b817b0316399c2d5952f10d235ac2ea87bc8213088408443a38a3a146c9738d6719d2360454c87450e6607e492a864f04c6355431a858d0ac2541c6b983810416146c0fc85191a12043c02c848110d21dec1d18441155a35446428aa72a6e0b346b585d5129a1ef2220d5071ae614642258441198933a69e195391ac12ab611e856129d51cee39d8733155a38cca918e33155a02ec67494bd1c8d399e6c08d611a12359c2b0802f2559391e723873303f2361c0e9925506c1391e39981f924aa399c3778e471b01399e6bb8e4783a60d82675c2e9069933a67198aad0e8a1ccc327804b1532145c3a08519049e1b247238ce91ce61adc67884d519d533a60fc873324aa33a431a8f4b0d6e2fd41678c9899d3391c28b851919d213546774e479e66) (ReplayFast.packedGroup 6 0x18b272bc0e11ca3089c08b4e4987e60fec7e34e47813e0312719cb3f05922d0a716c6830cfe2fd2715d19323760fa48154e2982560ba2713c03d01893896113810e9c4700541454e2185620a2270fc21d2585387616593c09c330b449e54d578e92355a225c0330895381e26b946e9c0310bca144dfb80d24f6a6fad0b328f137be3a894729bd310c49f14ddf842e52126ebc7532845373621b944a9b83087c9bc4cdd8b26337247bc21711ed1ed611087b49b7700cc76f4db58aca4bca6d7c5611d8d36ae06d93d09b4b06749c845258a1e1492698c29b1a6132763b9925482e705cc64e4d87805a554a6bec22b28a5225610b93b686f70dec44a4889847a222243cc36b10f1110609b84409ae7038c9344d678a3247e208ec11d1c5535860f881fd0229356e2d4858d0b1e43c487783b307d243aa6a8c3591a9f0d840d1834c9a7701249954d338b0e4a2a698c0930bae09f2697c4b907b134a69d2828690d7012c4354d278f92055a690c03f0316055268cc5930b2a1d2a68ac26b0af609ca689c4fb2765342e04f809b057534262939427082534060d284ca99f707ec0f981da99bb17742ba855c993b097418c4c85844e037c1064b3988ea11ec84a4b358b1e094a596cb2d05ea0c048ab4b2da11a0bdc8314b158cd60baa556c51d01c6083247bc4d9260923d647a88f70ab92a9e287851319b92a365468147027a2c1a546cac102822d92545c219043a2ac226fc43f09be423a4e7d4a90ca120f686983012391202e311855c8f6b0b2c0698439288649f23d2c5f70ea2190a3c8c0d508621854209473b813e0a32360c7310e721c62359c76f25191a3611a81148c8f08949ca8089017e02f48fd818e8c6306440fe86468bab085c0dd453d842e06f21e5c215265d06d61928323167105266be846081af1d6410e883d290502ee2d183cb01ae02ec75e873b01ae0f2c0a482fb1bd10446333868c81770f2c06b8ea70796035c28c851d0b46044405d8d6107c249b475141118796052406b8de900a600dc791829f1ca1035e29e81b50b0652ac0a494ff01ae0bec6fd40d788aa014c10581f923be044406b840d2a5e1d1439985170b4635ac77580fd153610b432a8e5681af035c28b851d1bfa327c544877b01fa10e44348d4d0ace16a229ec5a30ba906d62d185d529fe52ac698858325fe01246848f3f2a5e06d2225c2a31e4506d6699953b1a510526a7f820b0a2e07e428e85a3074604dc22a814929564af4a8e92b7036a112c6988d2f1a32045c31d8aa7194210bc663444b8b4605f41d141b5841607e4591952b24b6045c72e8b0705a628920a4c5a3074611542c283cb29fe04740298ead023e098c690802b02fa39243c886c102924a2c6b081b515163ac21e5c3cb0b4614f4318880b139e14f422583cb0aca035c22a8039023e0e4440087fb0f4a1dfc17d85ab0d661ed24e7c5170a3602ec2408d4d007e062c64284a88c63014c2b285a3005e273c05d84810e7635346c0863104960bbc14c8d5b1d0635424e7c02f00a6159422a8da51c91202e2d18d091a260bec05d453d88960f2c0298565023a035c2d183a304c6115401c811f072220043fd87a50f2a1dfc72485ab1a121ac4943853d036a1ed619681488d67145c28c81b32a6235340da8e068a770d0418b444b879653fc6b985a3017600c4029856508aa0e444008795023a00c47248d3105f6098c70043cb80a60f2c22580390aca11541c887fb0efe53fc08e80d70a761acc69882631c02331478046b38aca0e443fd877f10021e543fc877b1da63c0229dd4ff1cc1112e2d183a30902541c6c38e008797168c1e5844b0a76120439d8e1105de359c749453b88960f2c01c856508aa0e443fd877f01ae16ac2d486b10c5e115c17d8e1088af15f494487132a01112e1e580530aca04742d183a308aa00e41c888010f2a098ca548e491a750f6e6508cc7085e2a721e5c0530aca035c2d183cb0746115401c83910ff61dfc2d48ec70c6a39721e5c0530aca035c2d183db0796120401c83910ff61dfc2d4863505f6377a1e5c44b07fa0f2a225c56501ae00ec1c888010ff61e543e3877f049616ac14f86b1256e05ec0c594f31a310f6e2d1845508d2120402283cb2aa20bbc3da8e8887975544703411d8b4604741d184811bae0f2c17e8e308797081c3a0831905de14ea08ec3db1c62047432c83cb0d621a442c282fb1bad0f2e1e58e1f0aca115402985a30d660e443fd877f2961047622a83cb1c3e168c359856507221fe4418811d1016389c22b88010f4a145c28c89cf029206cc271844b0a0a38a24e7c45500a60f2c70f85a30d6615941c887fb0efe05ec95b86b12961112e22a83cb1c3e168c359856507221fe4418811d1016389c22b83db1c62138c38a8e2887b711541e58e1f0b461acc2b283910ff220c44058e27023a196c22b83010896375c1ed8e23095a38a438b83e71c59112e1e5844b1c3d0f6e22a80530796387c2d186b30aca0e443fc837d01ae146428e95371c3208f455687bd1c5a17442c083db001a4812225c5170a3214742808e2907ca388ca38926d1c5a100c6a743cb9016389c08e845500a6146428e8a8d29563454712802b2a5e388c20683cb193a15842568e2d27ae38a21e5c05906fa035c28d85190a3a10344e78c9b193a37f4225880d100a00241e58540951b)) (q (ReplayFast.packedGroup 6 0x15142a1873f00c20ac4710853b8a760982a83c73124aa07cc94690ef0e7e16142bd82630d920c6495bd52305a2541a607c731256d0ad6a80808d049a0ad4a808c0f1f86297c158946f8b8e09b2607c08d0af61cfc39885850d92098c0208a5f1d5a54742a485470e7e20dc18c8c0f28de0c52a8ed51d059e54ee168952b1f9f0c8453242b5aa02023412695011f9e171c15a5537859e0b4453d552b859e0b4454242b594be09b412b85471cc2023c1de8589056a1a24a834fcf811a3f3aa85c1d906c13f3e1318a5f007a3f3c01e8e47056d540612685450a861cc439f95012a16495487781f3045e3454a95857b1f860ac4710828b0682005418b8260aa573454398873f04ea1614364952b2a0e095c81a832d2a6330bc1618ab4aa570b44162952304ae29841968a1aaa47548c19683211439548e537831f14555476a8e82cd063a29b2a8ecc97064230f2a85c7310e7e044c52f8d150c56095c1588fc30b0e16142bd86c907824b9c24f8af4aa031cc4a8092b7a4aa43bc95b4a31946204f450d5507aa0e0cb41908afcaa0f316418f8b3aaa0309342e382750b0e34541e09501093e4b9c315841b25de297e52f82cf05a20b1452b550184ea345439f87310b0a1b24a7f825715e953fea7f8e67859e0b1473354ffa9de0b041958c2ea9df2c2c1968c969ccf399c853c32d15cd3f0e7e190a69c0f17ec7034b3580b62cd2618cc3105862ada7b6c09d1ed953ae05080c4a85b1cec1a786c6a8572ad41668c969f9f03940624e499c92431c1fa8fcea803435c1508fc8a7a310fc06b52b59922109c6375233835e0d32853d0a705263f3a84dc0e525693da614a8f689f870a8414a8fc29eeb3d647ba507195220b34637842f192140f686b829521451e5e33e87969d5b07f475682b6a06b28a41618aee981f303c101942c981f1d1c3a2873f041a50ac18d4a5f981e2a0c1608a5e9baf18d48bf4b3983324b624a6c1530ba725342e94951a0e22ce484e494d8c7618dc84d45d3a11618d4844424d8e6209349e894850b8e0234047826d149e2b74a758bc506ee49545f5822924662d340478add0b8e25344a8855f0e621cfc35886c90cea160c3448153076e04f45f98bd7206a40f481f90331bae1b34a58858d0ba65002a75c2c7172a53a612b94df86462e9aa42c5c704e951e600594dea8e7436417990baa8df05bc17554539e16512e19693c2a8534de45d4831d178d508e76f927104ae4f8e18f832917354f6e0808429148d4f5e0e980c69edb071c06047cb8a8a150c7b642538f96094a9e8c5c7049a39829e5c09d038e03229e1ca1905962b2a86fcb8705962902730d3c31cc2437a9e1c6370c6a43529e0c49b177d4e4676f808925132b441648aca8a7b065c29e4eeb9dd62f1a7d4c32515993bae1648b969d8f08d42a2854324ee3baa756c347014e4e92749c34705190936398873f0b0a15ec1268e930d9249545f8822f23f13a4e1269288868740a407d8fa8849b15ec2c287310e7e1b24126925521de07cc1178343065a28641658acb06423b1c56643439e162b7c18f8ec717510936126858527224f04196834306562b4411680891d590d0e2a285430e8e1cfc19593791d262b449b1816b26fe0d5c116825706862ab431653c18af6161439f87310d922f1c1648b9701c24f049b08adea7831cfc39886c9276f0ca45e353918af6161439f87310d923d2c9c8832d26f24d8c93853919dbe1cfc39886c91e96095c9bcc32106562e6a984c7470e8a0ba4173834302560832048c09107ad4b360eb8152a587038c97752b5813e0ada749c1d90d823a4a938cad105a628628afc35105d542ce12b947a9e4f0d540634d55827a070234ac4a117d509362bd85850e621cfc79386c9246615ec2c291db0a92093434a82f305fe457c84d8127291a35549c0814f044e045234ac57b0b0a476c39f87310d92151c95a902724e2495494681f30d2a0c6413190b31f4e03ec95dc32d14311a5617982ff22be1a5484d52b58e7e1cc43648f2125694ade11480c6a56b476c938cf4b0cfe29241698bbc9e4f3c9c9385289978a16142bd873f0e621b2493cc32b17e149c62c2857b0e7e1cc4364923397e248cc1958bc4a4674a348fcc32d15b93ab675691ef8406043a7b6d2631dd53c9e7b6808d1eda044c39f857b0b0a1cc43648f6d21de18ec2a380471a2a3c9c39c8731178e0b245cb825705620ad438c81d906ae38a671480c8a1df08cc92a4f6d8af6161439f87310d9218ec7b69255251a07cc877826306323c9c878cfc715bd43be39885850af63db4946873f0d9218ec68a8f2721673c2c56f82571f8f0c7c5d44f6d8b0a18ec2bd873f0e621b247938f4b978e3ce61698a509e4f1adc8e74f21a4aa07340634e298036027467542b585621ce43a287310e7e0d641b081a3039a38a415a4f178dae4c22785ca511e030b2c5cb4ef5a03603ec7ce4eeba6d618b2771cbdb0cfa2f62714ce2906993b7e76f82cb0592291276fcb8b05a628fa76ec1d9018d3b5e1698a529da713841e291b49d9f1a0c5de4ecb82ee3b1e12b83189d7b095c9b14eb782822d1a756c5450a861d1c7b5810f155a03843164e9d885e2f3a74bd2cd0a513a4e2fa8bc89d13038415b4e8590b621dc31e4e8386560ca455a8089167539ee1638b949ccf0b3c1628c109cc318ec86b4e5d8562) (q (ReplayFast.packedGroup 6 0x2b1c59181531d8d20f674187cb107955760b28482907b20f416880910afa15d474195010e624a348388581145643cc50b8153144a3b1e33f8147018e557241ec7311d064a3483880910b0215f4ab1808d2ac23b1c1aa83510e2e20f2ab1c7311d064a3483880910afa15d4a808adf14320b2c565862b15a610c48798abb02a62b5433f81472119426e84d93a4907b2b6c55d8acf0eba085c21984ed032e149c42b87ad107a1752ab0c6090121557e09e814116ed5576820829d1f813ade09e8eb6aab71c5ca07555997da0c9c5d25557863e437aa8ac3672a2944361968beca0e302442be85752a024434838817b256e555a96bd2d70a4d553621c954caaaf02442be85752a0244347e3c32d1f8d443683880910aea15f4a80910d1e160cb4aaad53117e1554e21a8a4e9e170cb4785510da21a02427e8d0a905263f42aa8ce9d149d55362168a46aa8f499c98247cb846602343e54b2d965a436481b82f921753dd602c94b319d333a40384f599eb23dd2a89d0190d6e40725adca3b05862d6aa83d4270f215406398873f0d913c2e78594e9858a0b4453050dfa1be521616282d114a95206a4082d105962e4aa40ca5d058a2932a11c67f259143ce1aa86089d0b1d4c27393049d0743cc7429423011a023c741944b94520b345854e83812215d42be87310e7e1b24a118e8521e6512c1668e82a89743cca118e85011a02442c0857514be512ca154c59865e0c8c62c544b864e09b412b8c3c8677520419d5423a1e63a1404885750afa2f140478add0e621cfc19786c917e14f6e9ac8608a64f0c9c53247a7827e1e9c8ccc7ad037d44362c0857521c5441e52f8edea1e73a1404885810aea15f4398873f21e641c488386c92a55441e16882cf220e023c510510794be0b44167832721c62992879ce85012216042ba857d20e2023c93887310e7e43cc3648f4aa1e73b7c193955321c7095c1365071811a3a123bec78f0ef9409e26684c703524aba7ffca6d059a30f27bbc75d0a513d6e3ae85209eab13b49934f21894649c2786c4f909993bd697383c09d5b297c76f8a4f1cf739ec5e24e85812236ee2c0857504e9356e5688acb05922b726aacd55058a0b3c5734d5596160b045774d319d5a0832126c75d1d0a14a2048c54b01220934124808d29092cd627886fa911313ac5ed47df805a544a3cdcbc30be70b245c942d5805a361c02c92308123093412487311e42171c0488fdb04ea09b4aa382b103e6495452f4091849a3c840488a4f2aae0b542f982c7178a0ddc21a8bea8be72e54315842b179d0b560478add00de1cc416a862b172a0b1c0698bc506ee49545f58229169a02d410c81030f361eb4aa68d5485ab15142a1862d0be615142a1862d054a2f3c0478add0432171c16a82570b530c7c5d342d580de157c30782d50fbe36ec3df87c10f9e1dfc6988d5b0b52163c32b90e28fbf03540818fd30f32163c41085a9082618e643492071eb517ce152808f15ba171c2af901b239655143e187c10fbe1dfc16b832f0b5d17660bb83188123024414f829d0b8e409a07ac13d0569024639885f3251a171c048955506ee03d431a8637203210041de917c81eb18ac813855f0066092c3e0877f01ea03fc2198a4c81eb472ca2585ab0b1a0edc8cd40918b8e15142af85430c5a0a9404880f50c6e18d416a82b1203236ec3df87cf1a62443216ac55f203236ec3df87cf240e34c4879910d1eb6195c8cc91a90766217a07ac5450a8618b415285c70e6217cc1b982490abe183c136837724aa0ac410790270066092c3df87c30f821f3c3ef877f05aa03fc07a91cb1e1e3c3488786390126222413e85370bb216ac35a886510ba209c2948411179902462a285430c5a0a942e385f306e609242af826f05623bd431a94230f7e1f0c3e787df166a3f642eb80909deb15142a1862d054a0dcc2af8f5527b6092c3e187df1dea0b5259ac2a505620b5469880fb1eed17ce12485f3053e0a742e395068be755541de85c71dbe18ac152855f0be600cc12587bf0f9e2cd431a8d3107de10048b98657220d2cd61db8edf0c5641c42e385f30852157c01982a52ab2092c3df92072336472c59a90f48be7171c76f862b054a15142af90270c6a53a47ff87bf0f9e17cc1f38091201e195c7ec5027aa02409aa74c24b1b7600ec7ff4e439c861efaa11c24b1b7600b47a940919a62222413e8091201d3d5601680331ea941c65dd82d3148d3c8683887311e41442e1248274a0e309343989423053e0a4452f862b221653a401e80c7018a027c83854e9a216508c52f862b049a0a4414f85c704921cc413782b1018e41c676e81cd221e14bc838510ba846297c315824d05220a7c16782d114f2442c01e80c508525542885c2d114be18ac1678a7905220a7c2e382490a8a1ce413782b1018e497c76e81c722160f142668a7ea847555ca118bc5149e0b1c5ca808f15ba00f406294e92135508e76f808f007a0314a11909aaab3023ca115557849a55561249484a7b718ec9ed8fa6a3ff47fc0814f5b8b223d6aaa9cb9b05a62902aa8c09f221d3d661248f591ece0bd47c0554d89d22f5aaa5c8471b4906fe0df81dd0381541e6fa95018c76406aa37c0b50569303e0a392d8856b13bc44a92670381019e9738067056d0936398824d2a020ad492a81f32a0e303c7e1946f2a8f) (ReplayFast.packedGroup 6 0x51c55d546f88b6140aa32c6650d21506e7bb8f5b191a08742738abb06aa2b829fbc4cf17cd4f6645888af0ab940f652882c7172d040e0818a4c9d073a0c81e52bb8ea64aea9dfc6d30cf61bd29aec16b26fe063c07ac12710d5024604880f5011e170413a93098b02194219dc2db0675488e44881dd24454aee2758520a1e7022c0894fdb887a133a7e1c0a305153de66d28ef5a7b236aa767c4cf03f61252741c29f1d051ece3d981ba9d8f19f43418c249d07443c14890d69a13089c0644c1d811a127477a826e98334fdca4c4c17878a1b44605d43729262262604c4a115bd2d4e5e3832915bd296639890ee867f0cac1968ad081eb03d404885bf067e1604471c08d04e90cfe2df865081eb238c60480910c422d4c19f80f50582128453040f591c62d4c19f80f509422a12471cc0916a602442e0862111c6296416093bf14c529664718b530122170407a93bf150d238e60480910c4203d45a98a5911c60cfa5fcc2911ef1238e04885c1065e238a59ac74f0cf62cd2471c0910ca215f430f85470a8a29e43a7867d11c628cc689849714fe0f4c53d8bf914f930265a980910c4203d452c832914892fe622f83c5087e46c25a9c0910b820cfc07a862117f20b341618b5315cd30167ed8fc296a718845a993bf18252d4e310861f180a2d4c2508c1096a710ac3a7867d11c62d4c2a384970ca2344c604845f0afa302c603843f23852fe6048833f01ea18840a18bf9058e0244310832d09422e5a5fcc0910c4203d419f8143065a12845e34a5997fe286219fca5901ea024430f862117f2305c60c8c1d05820cfa60ec42714f130663108c1717fe0ca410e861f0c421ce43988a7914ae307460c8a871a12236c542868921e5342642a885710421eb49e78dab078629fc51a8a33017204f427681be98331d4c2fd8c18983b08742f88601150e1d4c60cc4eb0a4e215c44093a10d0629ea60bca81058229725ffca1b058228825fcca45065228625aac13f037d296607a80910b82187c31087310e7e29645aa82cd05862b9c6088c0d180a2ffc5fc8c1297ff10bc10c87530bf613ac293885711021bec3418c0696ab296407a80910b82187c31087390e621cfc0818143086a2b3c46f8b55058e2f1c5fcc6890d912d561948b8a959f08843a9946f09d6149c42c8855107620841948b8b17762d0c6d593cf17820f0c0d284cf087a2ef4767814108f9296607a80910c42296416682c3214d296607a80910c420cb40a14a3589fa4d5a46fcb99058e2f220a1cacb058e2b42081cbc3058e2e4a07ac0910b82040c07a86510c02559c43c861f28c6187c09c873100be050a19fca59084e29720a1c143067e1d3c33e88e31446109c513433f952a109c55941439472109c51a4139948e109c52640f582860244ab38139020617042a388df01ea5194ab58a2b018e28f405c8ec681eb28ac5458ab101ea0d3c1aa8a7526ba2ae207acab114562a2c51e80b9027a13b407a81bf15721eac3d683510fc6215c53a852704f2065c38d833e91bf0244ab3810311be5194a9148e3817204f456748df8286040c398832d144e1ebc02f8a168f5f1d6410b80b909da149c42b87ad037e051c51241438122559c08192bb14a104e608180910c42286c310832d2ace2982081c143058602442e0861f0c42040c07f86510afa1804a80813928ca237c3d7842b15d1237e2158c1a8f5f188430f81390c1e1ebc1a78d13085630745fc8bff182e1d3c34c85112a291ebe2158c1d16aa04f47414139886a10ac60c410382860b0c04886210f5e040cab38af08207050c16180910c421ebc058887915d902c630f862115d2237c471860f04421d6408180b11579040e1a7835515ca4d7457940b18442035405b84ed1a12149c42b885b0f5a1e74058813902051ebe398805f0f5e050c16180c7016e02443108ec710f22d62763c13d2ac13a0e3a7867d159f17ec27b81bf0f661bea3d7c21902860b0c048832d159e1ebc7414acf8c420d3c1aa8229159e496c9ae8c028f5f086416185c10c3e188409e8ec7016603d45679563283a13b43d74ec7827a086407d8ec69d071884ab38b5c959f1884ab38c3291b71d6429441438122170430f81430ca215f4a8088db065a10ac56948db88562f4216bcbd9176e13a4741414385ae02442e0861f0c42151cab2956702862b6ca3282370ca2503c9438581259a2cb417493090036005c0774143aace2b7c110875902862aec1a78355159e2b8436984eb28364a820a1d56715be1d64110861f15a6236c46b80d30c1e02d427685271a12215442b885b10421eb43ce93cf02060f2409cc059038204e40a187790f1a53caab2c73100be5592ab5c34f05ce1944a07857d0b02075c5965565818e0244ab295672ad30cb45a755678b8254042be8650aacb04f405a956182a63eda9dfc6010ca141c69df8102971b04f410c82b50fbb03ec83842d786e6024431782d70fba1f0430f8621171a170421595610ca1558e3449500a8df086409e946eaac31704310855f0afa16042bf86012a022e645cb867d21b2460401d824aa1e71c642688522a0e304f444a84ef10b2215c3d487ad02fe07942ea4ec789da4e6c0e04e83832e4e6c2ea47af8f5e040a41ed3f727411f2e04592c281231cc4741928d1d061f2c838883d1d0602442c085750afa540459d8add21e6))))) (q (q (q (ReplayFast.packedGroup 6 0x222c9db4ad987120e146f0894491bb109c6d5488b867e079639890ef03c920ee10181168fbb182c9b641e581ae079419f82d688fb050c50c42d7a07a2f1a0f2c73100be07043989255041e07945f88a5115be2f645f68b4f0c3e13a409f8bd1085e148c16b885706a21eb45fa87dd037d07960f2832d15b50796398925503e21d640e087390c1e0cb456e8a1915aa2aec30f814709d219fc64692d915a621640cc8e0110762b641e18fdb08f907060e080d703ca394425192888f374a2c9e493948383035c72881e52512129c06b8e510f36035c72888371dd61d7433f843311ba222c9bc80d71ca207949448eeb038208b49c8809102d6063c9e482750b461ae424f941a91bb21742728f5a83cb237425081e48c1b155431641e581ae51ec41b879b043a0794219875d0a5221643d481c111ba0244398873f028238cc5c8817f00de173c3648275251648149e48f6b0e2a1832719c0d728f620dc3cd821d08661d7429488571102437c34184e70bea4e820f2c0d728f638cc3cd821d0eba070441b813f09d2323442c88570f521eb42ea81bf03ca02b40bf806f02252e4606b947b17222372942c19725092e460af849d172151ee46e94870381514e0ec8114a89b1774302541b8d2e2e42a04c243048e0c529e1c5e71b1d4bdea5192318da6224437a4bbf9092219a5c8cb9105922efa883d48d0419437e5e482c91731394652c81c091bb070406b873121de2374775494d805a48c46c34837971e0b245de480b8bba181a21ec6271015070606b87310c5e441c94693c30e7e10f441b925b046e083c0f9822929021d7472884e9027e323442c88570f521eb42ea81c1032e25340f2817f01f6290c18f90df05c20c5a4a6c0d70c5e441c398928d27862534aab4e51967e0b2c517494d8122035c3179107106e496c0f9873f062e091c39887470e8a1ce418c92b31ca21774114928d2786173c75b894ca1e3481413a4e51a7b21574165892c906f035c398862f220e4a34a29443d971e0b2c524431b811a394206bc0d70636024421e862121e21884a438bc529be023441b443d8c42035c18d80e1087a4d8456e443d8c422fc4a3d8ecb065e2f1218dc31b0c42035c2518add0942188406b8bf1065e0ddc5e2431b8122035c18d8621087a43c62538adc887b024406b831b0c422fac3159551129e254c94e87310e7e173c21e8bf321671a1c364443d8c42035c3a9843d1e970ca45e24f2189d204fc29192f702fd0c6e3158621179e2facaa88a4f01aa183c5f882210eb214a442a88210826253c4a9929d0e621cfc18d8add251a3af45e28325174d0c6e1cb8bf102f642cc2548327174e05dc18d8de0925f004c00f80c881af035c250892e846f08dc92d492f81ae4dcc4974e898cfe051c05a8fc0925f035c49783771e4124be497837701ad0c6e338831a948f0964036483781c2095c1358837148d2fa62578de09753095c18d8e8905c21cea5cec04502a1035e06b8b9d17522fa47a584a70b9e023487893e3863a2b32878c25704e53d2e2538ad097d3129c9384ba9973a035c5f4831d17d23d2c1958ba89e971cfc75e8e53867e2b7a5f4c73f15a22f1c75e832117352e7606b8b9d17d24f8a717c31f173524e649c893b0ab92fa6048825717c3173c139950904d92e7606b8b9d17412e8e03782729743394c7174b9d84ae035c0489317106e0acc497808d04d6291e945810e925f3d2c46ec17b067d12c6137928b022512be12383890ce2157206bc731251a188431286290c56024452380d724b608a42578adb12922d2c2e7950117aa1a1c0a9813f0c0a174a257d25b045207c4a438731251a1894314862b01221ce4307875d087a2b4c46c8a191576173ca8086750d0e19945708e0129220f0c257443d9d96496c11481f1041e1894314862b012214a442b87ad063e521c39c860f125e24c45ce8a411682173c2ae8e012a020f0c3328b9f099e51345d140d79d961cc4946955911ba18ac5238ecb0e624a34307850f0eba035c5f08adf17a22ea40af821d06ce1a6c294885910aa21044318483087a12c48778a508963143c39c860f01aa38043c383c3096206442678be881af1cc4877875d11ba18ac5238ecb0e624a3406b850f0e72183c5698acd14322b5c1b381650d32088406a85291c02216442a83c31082218c3c384830962064421e84af899e2b6206bc75d11ba18ac5238ecb0e6249540f88229064e087429488570f5a1ce43078b9d174229045a080d71c0210f41e184cf174612b4257813d03753b2ea048b3984ae20da46ec49d11ba1cfc7658731251a43c246ec62b148e1ac446e4a47948e2f3421893851499291e2168439270a291a46ec73f1d961cc494695592ac21cfc765862b11ba2ce411980e1269d2ce6398928d0eae2ce45698ad51432541ca0d4b398eae087429488551042558a46ec09116722372ab1c32714821e445ce55618e7e3b2c398928d2ac25566aac8adaaac3024446e839716731d5c39f8ecb0e624a3492a820f03e608a4294849510ae116c3d68b3915aa2aeca268ad896730c9c5cf8b41174604fc59c48dd8e7e3b2c398928d0c4a18a4ab0894a91b3236446e855c929725544ab855c927b24f449f855c929325244a5855caac3558494e892f064e2362ab0c8dd064e24c24a0c94112861572a8ac24504863a22a49ceb715aa) (ReplayFast.packedGroup 6 0x1f5c64b847d192630fc60880e1270202b424f8c870d36059406b85f90c5631c42168091138e4a7432c89c9138a31f42728f5b10b2215c420881d09061214203840908860e6c1cc83c707920e3c1c6929a8faf02c43eb87dd81c24d823ebc4af0e6202c4946832117ed1e6e0b583170c5b063c093811702260114a4644b18b26166c13944af8162022496180b105c2035c16282a5012212bc31685dd0bce154c39880b1251a0b8464b80d7012231ec348867f17220a8414a829f1fba4a2c85444af8112164c2cd84b086731a5c97b42e18c421cc4058928d01ae02443a387390e8a1cfc3ee879b15d24d8c9bf833915ce48741708731251a023c2e688a1044a0d5a19cc61b0c3a1cfc9bf84af05b2094430f87470e721d1430782c3058229e445e80db243a0b845388279055a1f5c3f2923f067229fc0cb8d6714652ba630e86210122023c2e682731db209d23cdc0b101221e6a573c967059a22ca557c14715891e2e0f893f483cb179492f40b18f16035c0f294ff14b202c2545c129029d28b6a338260943f186c3054a1d937e109c4da4955808a22a606487af803605423c5c09101621e2c0468eea8f17481494580810225104e38b936c8677109c29140b183ca035c2098a7501620b0c19d8355142e0d440638a1f159e02e413c8a2502a6051c7d7433b8162104c06b82c3058a28a404888a911564b5451581e514ea0cec50b878b12a90cee516874f0c3e288c28a83690c1e0d3c50f8bd10da609e450e869906751e2e20980d701620b0c51582c50f5e28a229ec4ef276a1e2c3f482a10f6214f23d7c61f1446109c3d740b183ca104c06b8a7515e202c41bb8aec8163286c06b8a7505a22bbc30f8ae9085e02c253acbff05860b34573478ba76a1e2ca4c441383ca2abc209832d0fba5552209c0d703ca104c530c32d147b28f453082cd182128f616182c11509104e55781e501ae183c39f8355065a555430f8c91151628f45ae8a61183630ac059813d283a14542178c9d03e60d446018365032e06dc3d588210f0e104c0af815d072e30a45fe92192442125251ec32d01ae0b0c0f28aaf2aaa187c54980db06aa28f4307873f193a07cc1a88a75032e09e4a918319062e094416c8c1c99230794557832d2aaa556c9b64b9181ae02445c84c1d855a501c19c4be18a1e3c5c47b4bd18e622f4492a822906bd2f46398873f05c249540f98316975340b414a903e974713bcaa38dde955f035c0f28e670e6207945574b91a2260a4414990e1251640aa567c5e705112abe8778f0a938332441668aae92af10a41e291aa92ab0ddc5134941853e0a747df493d808e1b1a46fc29f052241220f2c1e515ea4e1446f41e591be0794312873f011a038408b811303e62ea246fc62101ae237c49e942b1d964ada49ec93d11be188406b832d14520b347658b0a91bf035c16888df2a563b2ca9148df91be24f606b8621256d237e06b82d1059e0cb47658a20911723bc193898883cb079404680912a2a4a7400f801301c2045c684811288fb272c1678a1083cb188406b80910e62079423e929d1116237c168899912730c9c48048df916e0c9c455488b94220b44468447d848a090c15b81f524aa11f446682cd138111f616782d111750796310873f1d96070494e81e513860b3446741e5859e0b4445e41c1848a090c123943c81af035c25381e481af02440f281c1111611f404880d703ca070449e84a1020511f604881e5038211f4445c61f0b960234328811325da4a2c60e447d8122035c0f281c1127a172c30f87390e621cfc23e88df0d921a1c4458329177629142178ace91bf070430e861b0122237c49c493d8b96187430f861b24b607cc39f95011ede255418b8229041e08dca43849d12ae250449e894892af496c11481f12a021a1c5f0835f04c2388c947493d9ede23649ec893d0aba51b4217890f23da2e8c79049558cce1a4c2ae802322bd254e3a984e7107907060f284a7038116a61a88bb48383070456e85a903823d2ca4381e48b53070456e81e501ae02445278e7b24b607c40f982290b521d1c39c87450e621cfc18c831725662b745eb8b4d027e254c4a787390e621cfc2e7849d0d922f7c23186670aba1a4c0a985e50e2a137c9fb48a182d6063c9e4827485c71c4430541e585c6128c0f242e397222f444508bed17b2035c0f280910c3618744a582d71ca22d3c4ab895505c650a2728c73f178e1d8411184e9191a215c3d69429250a4dfc1708bb69c67090c120826a91432f44719832b178519ce22d867285c7022411287470e8a1cfc0b58317256205cc171814d1142441a719ce5103ca2e445e88e330c3a187c30d80d701221cfc195937928124dfc5c5893b17760b64257855d05c22eb47b58d671782134c6d284271de93dae5d6867f1792139c36992a12446507a3eec61b01221f723cdc0890f363bae2e682749ca7088421785289ca307945c88bd11c66035c048861d0c361cfc195937926fe50240b9893b16864d8c2ae91eb181e065c5d64e3386562ef25e8cb91293a07925c8c1e503821cc49469279178907965c881e51ca52efe3a7867b25ed2e4619693b703cb0ddc0f2492d8a9e154c316492b8a2a369436b8bbe91bf187430d80d701224f6446f82c71255237e30e861b01ae02449ec92d5058e24b2445c8df14a507960f28e5303ca)) (q (ReplayFast.packedGroup 6 0x1a4aa6fc6df0699524636884dd0de151ee10f82cd06e94c3e3a984e70d061b4c9878520a62b036c98a546d8d3e1a742ae544f8b9a4eb2859c76b25d61a74859543d8c2a10c432145c3846a1dd492a45b78b6e170a8c8c75d2321170e2e19264a8570e94a2e5191844210e42944ecf8e2e076a1dcc76511261d2c36e924a80ef187c3b28227077101d603b800100e91a36070868c9cfb3b3c73e4a558b3a1d2a4a8c32114a906860a6814b06e24b9410681a1275120fe8c8883f12a10afe12182be948f01f4523541f843e0dd22e0c619279e170415547db8a2a0da430c87db0555501e0b5818ea3ab501c8ea941d85a60b345eb5407a80e29eaa0dcab5059a2fc2a03ca9d059e29228eacbbd2a6e31ea8c8d1d5232150065e3952b192d4bde97b9125229611ec82c53f788ee448a9fac5432a054f86218933ea7b344948a0847120b14ede2ef86048b7b1ce439685b50c9d16c62de85b124c9170641387d88b6b16d42e09264817702ec54c53b58b964e863b5865496cf13a42698b669bf704ac6fd4dcd859637320efc4d303bd428660290a08b37179c2cd522383aa488a8ffc5f123fd300e3ac8c029e1b1b747864e218bce388251ac6dd1469176635685d8889f0e04227534b88624d2a9cac43727c14e4601e93590191496692c9011a0220fcc1fd83e11fed4d163158387268a18b29bcc1d512a9491e1df8650a2030fc41ef911ea14342849239101052e3fb29abc9f9140210fc4f651758bca0f4a808d01107c60fd48ba5011a0020f748085345803a4a729a0c5750c0d4cee63c8b6509b231da993c3e520114c9627184ed19854b1610e88a0a43f11cc7fd51d5a3aa11c484e5107a43e441c962532187f20ffc89052f7a5ee417c23a904ea5ef11e423b912aa5d31f9418c52d9a04e3e3c00d92af25d14b0e09f92b5878a4a5621f907ca5131d74aa08f5aa1531d748544e5d9bc212a22cdc59b1cb9491e8508299220148fe2448134a3334d049929198a19f4ba47c74fa18afe202a7c9c56723b53e367c883dd07e63e4a7c3c3dd07e6433a7b0d14f08f6417211dc05b0476026494d4f5d9f0e3d747b0846f1ecd3e1e7c3847b08e23e827c3cf8d08e63e1a911c0451515487e962847308f6448a6cdc00f1b35487689e829921f9377e10b939c8c47188c92589c895ef0c9457b439b85620e6a338c6711bbd47fe2b59272a3df085c45051eda8020a7c80d829d28013ffe1f083f3223d3f3e87d829921591e6e7ff879a9f532e845684bbb97164f3c5dd487d8ebe17e443e4c37864e30da5b1cba11f522b7a55fcabf16c522863ae8fce8f3722843cd51e18262118255fc32f157d3f3e21985f9264106d60da8fcf065e2bea4cec88b1339423e847846f20dd17560cc84d90ba947762768fe891d33fac35b8fee911723a4197888aa3331d7c3215107a48e415a86fc243048209c286dc75d264142a6aa0852291cf0cbc19288e6a0f7088c81ec761267521f6321887d0fea0dd2816d32526813ffe450821b042a2b127edc6d3032e1ece3d986f696c72d8c1918ac89f9f06d462b4faf886633b24cec99d12093e9e2be81109f37023c1394f5584423d527b9c67b09ce507a44fd29528d6227c20183ff22e90cee6d5942706753d5605a8f549ed70f148044f4b80b60952637c42f18dd3c5e27a934497ef17d4a4c4a5597ee2952785c4fb26ad300e3ad8c029deb136c4954eeb885632ba76cc2cb18413b3ea7e8c7b058e308a73eca7b153a0b2452d4c418642310246dc22111b5324644086f097ef2fdc1698c909cf709d4136807d04c1399e8cc88569ca347fc2934be98c460e945f44e23877e09aa6efc13308c936c627c8718945728ac542832d144128ae194832b14552fde5fb8c3c9a6334c47e78a849a630caca274a5594ca29545364a6f94de36c4197932694df2a14515832314dd2fde1658bf69a4719f433f8aa09a1307c42974c91858e2fea52ac2c914a9321e3d881be985330a46438c97058e30ba643d1e121b530a66148ab498b339f40394c3f987e348c51082c9143529a634b8a68987f2c2c51482c715dd30a68f08a84983b004400e80c2983749540f9831898331ce439f8ece957f2b041928abe91d3222c19288e898071d3c64a499d93960c8c4ce4bff89de30625fcc263063118361c2860c97a315fc1e04b918bea47625b4c599075d2ba62fa935a95cf2b9c31d86351f392b9e7cd86371f4d28ce33382e88c1b0e1c30689c981c6107a036c0df00d9271602c88a492ef2bf41928b0a913b316444e48a18446085c10e8ac09077006c17547e583e647ba3eed07b21160f9c83547d783e620ea3cdcb0904222da234dd2b5086610a46364659824e4772306c5510c1918b62f283d6895f027404d820c88fb1d1c3a282b1056634c21e4c7470e8a2b3c7e1921e878f2fe47b9439b8bce0a2a1ccc3c1093e0eba170c0a7041902c606b82e10e6202c4946839914be1cfc75e839b059a0b3c55a832514d90e6e06b82e10e6202c4946839914be1cfc75e953b01ae0b8439880b1251a0e6452f873f1d7a325c1908ffe873302c425180b10fba035c1cc82c1059e02c4044822d05c21cfc4bb89790f36035c16782c105c230bc1928bfa873302c4044822d0e624a3439f84af07323af40b59409062e259c31642b5842e0ad21ccc4af01620b84398928d01ae) (q (ReplayFast.packedGroup 6 0x3ba476294af1b590e4e0288ebb0726357c1f183f91d42535475743938b4601443e183930842181c30587650cba493428a85110a1e497c51a8cac8cbb18bc2d185150a1e031c078843b1052203c97c945b1c720264750932b008e01146e88de68133145428880990bb60f32210c5150a22143c2e885e10bc63a8471c8099079a2044402882b29b23a6c21080c701e21972210ccd91d4228d42104cd98a2a1444289850f19a60e9465644218a2a143c304862f08760f7c0788edd1d5d0e4e02887c30a2a144428983930ba215342ef85dd0bc2178c7508e3901320f34408880529b23a6c21093591e163d2424b84a119b219ec66b4421818e519c2108579892e0eba1c9c5150a22144c303860b26b2031ca4a849709f23294a70861f0841066e303860b0c3e1d9436e874b0d4a529208fc54d0c0d014602885870f86047c0cd85791bba161c1c9819b0af234441f082f7060234fc0ec8d3a9a7f39fc6d6865983b21962688c3f71cc91fde28a85130a1e329c553861f0ed619322bcc6330a2a143c1de82fd1a2204042bc843a83370e4c2bf85870a8a14542878e0f1cde18ec1de8d390202066c01682f70fee3a446ce8e44905f049c0aa47cb8a260ef41d88d391db600b47ba4393872615fc2c387cb07f60fdc6a58d750602075c6a247cb9c1e35fc98f8e6e872715fc2c383931c1e0fec6a5457990521deca6c83b11bd90e4e2bc83930602351417b8157024e35622bcc57f263e0fec737411f80a215e408f8d7b0af215fc1fd8f3c823f01442bc857f1e7a047c1fb81d91e55047e02880490b0e15e4705857f1e7a15143e185150a22144c2878e6b0c6e047c06180f1087620a441883011b8a0fdc1f08f2b1de6535c92f8f1b0f96196c22c811b02a1047e05083e11de501462a287c30a2a143c0288e3f1c9e3aec1fd83e11abe3a8405094d724be492c75584bf023e20cc415882f1d6a15ec6f38e151a7e10ea727c5751d6a16046f38ee11abe393c98fc5150a1e18ecaa280ff03353b8638b81d90c12393caaa87710a153b060808e4e8cbb197421d4d0383b23bf406184731a05385607880a103b238540614eb38a56193271fc051105e3ad42ba8ebb1b170fdc7574d03808a3682417c0510f86393c2af863b1d6618ec28a850f10d221b43bd882f29b210ec74d8101076e347a32ec63b1c9d162632e94d880a31f0c77080510b1133e61f98f308b1316241f983f11e6116262a385450abe16041fa83f107ba38147768d750076497c79b8f1500c652bc1808dbe80c700ec768945d29b2516c4068e3f0f8e1fdc732405187ea162477087c30a9615242a2855f0a1a340c98f846f1e6e3bf4013802f007220cc40294d907e60f7403185811b963b6c6838d391df207540288ec080c7152c2a485450a1a33e46888d8b1bda37cc03181d51d83028492f802502463b0298fc5891a06151498f85811bfe535c1ee8df2a63f13442a283f307ba3c92681cd4b0b020fcc6bf45899dc2168c3e182490b120fd4ab7409d808a14340618d930142026c04e81511a064c7aab7c3dd0abe00ec79b85450e2e1824abc957b018e0754180956eaaf7157c01d8f370a8e15146b88d691a5e12e400d8464aaf318bc2af803b0a2a143c078843b105620bc3fd886d072219fc2d7556f9b5a535c6dc556783aa4dda989c47b1e91486e25c83dd1de53b8677087c29e931444289850f1976125c6614f438602365a028c5150a260144031839f1db53cde2378f429dc33b8423a846f07e60fd41ee8f369dc3157c1fa83f107e60f747708f371e870e449898efc9e6f151479285751af63cac77994d71e353c967988d7f1df2535c78f4efd8a22144c32d84509dc300ec77085750af6383a770c03b1c1616041f98f3c9d8300f49258417014212fc90d820c9c2b01146e8c3011b41047e32d8cff0a961524288851308b2046c08f8da1008a075401280c302a205a40c48aac9b0b02840124d3f8c6e393a3e1c7c31ba214442898d3f1d8200e41fa83f107e60f746c28f371e923bf42f094d71e4a047c23884530f021ff41c885732952385269fc3bb077a34fc7a183b12ade3b84406956700b21e5497f80491b0a55ae07e956aaacf157c2c3857f1c2a559c7a455778bc234baabac09b0142484aa6cc5150a265362ab9d3130a22144c08f8452aadf144c1de83b11a7e52cc770556d82520092a6dc059073d1f0e3e194db1df91f0e3e18ec107c255b2a6dd56f29b63612ab8c7c71b0d55be3e18ec107f655b2a6dc7c31d820284a6d81d51e6e0fdcab6d5391e91536e3e18ec1009a03223e1c3f507e20f746c28f3729b63bf20cdc43b105a1f0a04bc7cf012e09fc0cd8778aad700a40385567901a1dec3e388691b0e17e46b153ed9eee4fb424255658eba149a2e0c0db0b81558e1199386a7231a1c344843ca4ef0dbc351874a95ff18849da468d8ee24ccc346922d15fe49dc685939129913cee0558f3aaac31a8436455598e62108aaabc7710c3e14bc0fa8422aaab024457f4fd19fa20a741488fdc9c1b003c70651e3a3c6098285cc5550a92182a830d0b906020bdc8305551869250ea85cd03305f242e2aa3d54713e219fc50a55478d0619f44f746698cda19a43a555419f1e195ca9dc0e5057554de3b9938aaa4741d417a9150aa0f17c491655038cc619843a541bd842602cc0de54fd8b0a) (ReplayFast.packedGroup 6 0x128c2508001281e144c115865b998231d41978b1c84570004297822b2646128401387c30a2619fc5548b7d086e13cc67085cd1e550e7623c839d07763caa2d3c0010a2a144c2878ca7281e31ac2488ca909460cbc58944918a26143c28a84a1194d0e7e23783bb1d5d0e7623d84791d5d027607184228003009c02887c3013a12e424885cd0001001e28a85130a1e329c25084f9193632a433d8caa80031f0c0288027013a12e424883bb00023aac1f992451e3d00063e18027013a12e432e805109220efc1dd85110a26196c1ce8001101a20243ca87811dfa11642378003000e347c7608070873b3a6c2d38d2480031454289839d073e14c400080591e6e347a248c65d0a2a144c76a8f1b09220ef475a856f08de3cdc77e80010d09124678d865d1daa145428983c11a6e124402c8efd0d0b48bc1cf465d87620edc1da8d371d6a3c6c2d3c02f0b3b15bc79b409d813a1f0c28885130a1e334c03b84a10cfe335a04ec7c3013a14442878497093a330c25fc67f19cd123e05483d8875f1cfc20a8494847f0c9c90c8c52813b125c3e1823f0972027423d846f1b720ebc1fa8d70875f075424f8152813b123c0288027013a08fc1c3850d0a1e27a41f983f5097e0ebc0cd8f3c897f33d46e48d06875f01441c3809d0a1e27a411f83f3091e12e428683af03363c7a1d7c387013a08fc3e183f507e612f41d78d7f097e076428544bf8972359c2b78f37093e0efc017803902a634321d7c7c31dfa20c443f865b00a2143c4f483af0ade14343258603198e1bac38584370d0a1d2c54d8f370d6202c4046802f1a2d123e3e18051004e027411f84bd09720e1c28a850d0a1e0f5c92f801d07e60fd46bf8d7b19ea35c41d7846f0c96180c27c8c9e847f125c11f443b802200840a84395801a1eba11fc4b908760e543e18051004e12e411f8491013a0e1c1e8848e89234c1c1dd8f1b08e63712247c3a5004e01443e185150a22144c75a8eab1d360efc32d84731a3e368402c839f101a20243ca878108b2048473b8247075e12540b880452ad6357a1cac09d070e009c02885150a1e0f5c92f89d7195e003421b8395151e3ad41df83b5075e1f9424a443b897a0274028849f093a10ec25c83870a1e0e946f092690406125435286a90aba282c47d8327132510ee013805107ae00341ca8eb519fe0e1c28a850d0a1e497c4eb8d5f075e10ea11fc4b9092e08fa21dc3fb0c963aea1d7c5950d4a157211fc49d0a2a143c64f8cc9093e0e945908de1064e312204ec5e90bca02741e7823f092e14542878c9e847f125c24e87c30a2a14342878cb10cf632cc24f8b17064e0cbc6218c6d06de1ab43b4874a839f1d94329409d8bc202740138f3d07763aec3e184970a22143c661850307ea11ec6bf81d51b95027604e84970a22143c2fc8be4813b027424b83f307f60eec7468d5e813b125c2f285e10a22143c672864d0eca1402013c7c30a1a168c013863307e608fc2ce85a719fe0f841fd8ea11abe02842e88eab0876027424781cf0bd217943a5852b074a1454286850f195e12744498c9f28c619ec65941cf892233fc286925f2496105c25f820d039e031a04ecea10142174475585f1075e497c92584150a26143c04e8cbd19b61fdc326867b0eca337a04ec5130a5a14ac27d809d0c9a36842398cbe875f1454289850f0a9a179432e83cf075e329c27d94788cbb1444289850f19a63acc66a45d1891212e4697855308bd10ee1f9863301e2145428785d1106620ac21d45d18cb614442898efd08b211cc08d94b91b41169e1d8823e8b3b08fc1d8802707e63abc1fb8026847f009c1f9823f1b16009c11f805108430fdc1fd92ff009235d211fc7c3004e0fcc028823f1d360fec210423f804e18cc1f087c307e6158c02885150a1e0df42c694d91012201c3bd88050f0220b4434843b0b4e0fec078823f08423aac7508d5f0142340a11fc56308423a846af84b929ae19c47a485d11cee19dc11f854088434c1c8ef953f08410ee602480a1018501de28885131975018e02380c0804f018c0138076808717842ae402780a21f0c02192ff2a7e4bb4a9c94a7004e0ec4210859d08e611e41dc4421884235121dcc05125fe0034a9c92ed2a7e0ee43e1459d8a2634346d380fd1ee90ee63e583e3060236fc6dc95771b59010e02887c307724bfc006802700920134021804f0762167477e865d29b220343ca87cb0602351468680fd00b201c23e5cd4b1bfe38141f195771be519767688d651d9a0f8cabb8ec48b3b20cc40294d91b4e0c046f643b980a20ee497f44218602352a1dcc04f009a01243e183b907f235121dcc30107f2352a1c9c3f91afd01de03180512a7e477ca538e0f0f9635fc07e8d3880c70e4c1fa839300c61f0c2b1807708de3cdc77e802f106634e440294d9076e3b6a03bc07707ba3be203bc3f107863c7c7988f250972154c95c93131b95018e3e1805107ea0fc41ee865d00c63bb49dc80770a2a143c38b8edd0c1203c4317843a80ef158c414882b0ef620c43fd94d900ee3bf41c88039084101de23d846f0841018e2b1850d070e1784a70925f0c0e182c30f876500ee00440138047008a3cdc6a183b903362044a6b86691c0a15742ce80629023144c2878f151b7213e423d8cbc8cbb35a4a6a8d7480ef4cac050925f00ee0312210c5530bc2)))) (q (q (ReplayFast.packedGroup 6 0x25467e83051891020e03b8021000e143c1d3839d13d2020c21e839f079e1574354841b0759020e2878021000e00044f483a700ee160c2be857724ae331c25f84371536038c1d283c1084601ec04187c2873b0e241c3838507390e9e01080070a22143c66140778042001c3254021892e001c2898021197e10dc54b84a309422c74660832f2ac631d2010c497000e144c0108a971ae6010e1da924c8043000430f80430a26001c24b8511197635f45b8802109f2143405a83a70cc61994330950303fe33d426784a129a201dc25e43a78c3e010c250868a80ef0004a88868a8043125c00380772646001c0108513152d008629781f1282e001c0fb81f500021434289843713c632fc30f95570086540c9af9212800f001c20c849300020e9c39c865b0a5e503c0f882310fee505c2658665255e008421e85830dc90e9e26180010e2a0e9a404c4a30fed0e9e00384190926130c000850d0a5e503c0f881f503ee08c490984232a060e1c1d383b10dca1fdc36e83cf0996157401092ae8fef14442898c81065e2ca2372c0010afa197232dc4c30926001c00085110a2613e4388920919aa10dc5518235270d19361fd83f51d75124e24984c388321ac434780008927001c288850f0a26334c36e80010e2a1c4c249865d0b064c04210839387263cc2249d0270cca1b9220cc4190a1e001c28984931656129c5534493800e1064553850f0a260004261849319bd130e37585130832143c0038001154e05042618b7b0a22334c32d86930cc619943268d010c3e513466d85f503ae372a32dc0010a26143c2c1857d0aee1fdc66d865b1d76372ca7881d71e3e11a4798465b8c6e18cc735464d8a1a198c33295031a02075c67b44c38a26143c33a872503d2078c38f84930d0a337a249c5130a1e27d44fb851119a6143436e939124ee0c7c6284419800e1064000445ba806525a20cc4a30a22144c2508cd7165e35f45be84f3027e106427c852f1b7e07c4a7881588833144c5be8b2f0cea1c940f481e30e3e1a146714007800e106424b85110a1e127467344198a1e14440038497093e0cb459940438afa15dc3264007892e010c20c841b09161064021841b08b610741e783870d521a84356873704121434000950301c607f428784cb29f2127c249868b0aba359c46488fb124210ec60e80068927000428785770c9a5144249843714d60c9c513449398aa0c9c59b445b8e6e124c22d441b8412080c286874b074a1254261841c88331cfc02182030836125400086650712106407184970c3e143c25f881080871274404865b075a00041d2841f0846010c2a5855b0d21010e1c3800110520ebc33284b9087a010c2c1865c90531b7400081fb091a1c5426548098002127434747cb8a96156c345465d8cba1f2a3e1c3d1070e05c4012845d075d12f6286865d0f861d2c25e87cb99f23aba3e1ccff07e6341a342c4f528063c5a32ec3f107ee3aea32dc5110a1e125c24f849d0cb6339c11fcb330ce208fa1d6c627075a108a32dc497093e12741d28b3319ce37841938c5280870e1c2be8042897f00042be8583097e3be41ee8eba897f0f841f98ea0835306a4012445b83fa105c2674007827e02d46a240018f861444289850f000e196c0008cd3093a12fa028c41d083e1cfc013c2030929000600080270f861a14028865d083a107c39c81fd099d01463428001101210740008685101227241c4800700a2143c30f87cb08b6204621e8a07086e23223e5c5130a1e1f2c66d48098cb6009c3e183b507623ad423a921b1e551f2e289850f139210dc55247af8dba133a372c4c709921ce4a0546e1835e4e32342c0070f86196c289850f0a2a329c24e867f1961196e003800100a2196c28a85110a1e327c4f48cc313d60e941cf8c1908b610f232dc0070c97144c2878cbc800f128424b87c30a22144c0038cd70cfe01da2d3c7670c95001e00080070b4e196c75083f11dd9196e1ee83df1d5d169e000802700a21b82003c4a3092e000401380510f86001c27c865b0b4e1a14370d1df077635ec1f18ef28d0b000401380511d6a3a841da83e1083a3aec30f944c8cb71f0c00380010a261a141d8865a8d0b10744e4861f152e10dc65f465b804e1f0c1da865d24363ad2325c4f91a123c322d3c3f108de0fd41ee847b1dda35a46d692231dd10e7e20e921309120eb40fe822b099d0e7660c841c84571b84372855c8337187c90940018456125c000802703363cac1ce83f11d690e760cd802700a2196c000802703360fe4795419b845601443e1850d073a0fc41fb83f90b4e0eec67f8ebb0bc253841cf80a11f1e53842f08cff070e14342878eab08d6066a2d3c3bb1abd0e761dd800104560e1c02887c31d5e0fcc1fa8f311aea1784a70925f073a53842f080011a0a08ac028850d1e2a0e7e24584c30c96181a1cecd050a1a143c237819b93d2066a115c001070e009c02887c30a22144c28785a70456334c4fa83cf07a232f41ce868507761ebc1cf8dbf1d5e3c541f983f502523cc46ba8045004a0ea430347af8a1e144c65e83f107f213cc6d08d5f03a62dea342c02700a23cac1f883f91d6a196e9808d7a8457128c2508001281e169c02887c30a22144c11587710ece196c3428cd719c2338c1e784f10bea180c79846858a2619ec598832f1911196e289865a8457) (q (ReplayFast.packedGroup 6 0x11361179406870301641c0877b0ef21134a59444380b216341c080290ac208f404985d70a821eec4028783088652ca580cf3b03260f52561c4b908c92aa612b82bc954f1a8c9b14aa58cfa1bea28dc51b27a52a8e33582ec94d7054c97b49f589e64a124f4c2d3086246624f1c57d0c0d12de05c8e0283c30f1436b819d1b4a12dc42681e1104a1042490c58104e923ee3e4815502ae060c97a4897913a2cea449c03f2ad920f61b3815d0f7120e641c8b3708522c5a41cc4272a5911fe982847f1072215a3bac0d527c11db626a83c5096f149c9f484b68cdf0f9c90643a795aa0e9c591883d164a1db43ba80c70cde2bfc575466f91262c843b68ac309da1dd451280b3074e2c8c41e8b250b96034c16194491fd22c9c38a87172a0219ba1d3cad50eea28943b68ac301660e9c5758893164213b43da43a7874e2c84449c83d09422c921d3c775144a0b443b68ac30166084c21c85f909da0e9c6f488571622207420383c3242d20f63ba876d018e224c59187570eea289456a82d1107a1db456180b3042617e470e8aeb1d963fb4304871302a61c5c1a88fef1f623fa417c84e31fbe50c458f48938eea28943b68ac315aa02cc41e953715d60b0c9d1487f8586034c082483d8eea28941bb8435164120ae21a8f548eeb1dd456a480985f242da3bac8090ee9204639892548eeb20ac575827916020d445938811290e2c9433e90ef0eda2b0c3ba877316422c8c10b85f7072520b63a88bf6905708cc92d8829164a1a3c4148b270cfa2b544048aeb046649543b98b230bee0b148a791030bc65152404cecb101120a63b490ee90231db427b8ac290132be4a43832116491db6114876d24b62c923fbc5430a9e1a4a3b6c76d0f870c8457c476d95aa0d54593867d0e9e08a492a8377069e1dcc5908b011646143c1b286d30bee1bcc44b888110ee3b2c5758617058a219c35a863e85c30a1c05182e08e4b0b2c30b875d232210e4a8b46e58eba464421c8e188c9b1934815900307e64072354d12b1fde0fd489f46858ce23782330c43f290519761c1849324b1196e1fc83f72001193632683f50802473a326d19307f64602325c5e107b114de2e586508a6716e42e2855c8a1b355c6a4441987e6106220dc41b1f51130e12490612a4512fe1fa840121ad12f62fc85fb199d12662ab854b0c05124e2aa85490c050afe12282be89231a8c18b4421a5aa193a16dc36f06e20b6c5c3429586462b72129c2531d720db414a92a329863a7c1f78d5c852b094c75c8e4d06da0dbc1b88e3708420a545c48b8709225084249449186de0dc45c3836d1712367c248849385b639d2248c36d06de0dc4a6393991d523afc2398b8e84a7393470d8e3704a60a4424c8de484a7393404a84931a3a015c70d84211c6e39e475f84991bca00b424882531a8512661b681f703fe0daca6e835906ae52a47674493a7e2379473c8ebf1e5e12461b6836f284238ea210c095054e38da20dc37316c510661c588a307ea0fc481144158436087c51343af882a0ebc75844159e0a10547a294711aee0fec79944159dde105479983e11e0910569768f0507c635da1e7c43317990ebe28e83af0a320f3c9368eee879f0f7478243af9aee0ebc77783e31e090ebea388f33080254bc75843ad808a376a1d3c4332ac90e4e3a9883c84fb09f4833846f20c909f623d847122b1094e04983930a6614c4129827c8727092c1c987bf0a6e1f3c13e439d8ace361c9e28df08727390c12541e989ba12d20d6c1f324a905b61b886290e95056696a8654804308cc9fe4007842e4cda000c5150002001c28880210a26125c6524001835a0084000815926b21a3a0acc16d0042001c00081590ece1b7429781f1099619940f4865d092e4b620f4c6650b064bfc0078497255d05660108007000219d4392851503d2078c38f851302b106b60108007093212420b6c021000e000433a87250a2a07a40f1871f0a2613ec27c8159892e128c6558b6f19361a14589408389f20562010c0070a2a143c2898ca7093a144c2878515000e329c0108001196205b4333849f010506a60d681a8847f00f46c2416d8a26143c28a8ca7093a1a42041cb17064e486462140778e26182a010c4bf000215f42c18545000e497c01080010afa160c32640219afe0fcc6af40078002001c361807700421d94345857d0aee1942010c001000e1b0c01087070d1d009e01384a8804300840038001281a020c32e857d0e0a5312041c0070042503403b80010b064c04210868b0e0a0e4a010c00700421dd404184971011008600380830a22143c2898cd30e621cbc1d2849f047e0082041c00701061444289850f19a61db466b4083892e001c00085110a1e1b0c6734077800e1cc439780010cce199403b80830eda1dd4013872f0a22144c66b85130a2232043fb832526fe313a041c50f00ee1444003872f0e6200043328513004e334a03bc083000e1cb439880010cca01dca478d01099607c40fe842303c61c7c289850f076219742f88705074a4d3c65e8cdf16f6319c55284f32865020e00380010eda1d9c3474077800e000438386c30d1d009e1d28021804e108a003c00100ee020c3328007074a0142003c0010106199403b8021000e143c1ce8415075e37840b68c49164212741938cc8873f04f45ba439d8cce1434287950306de) (ReplayFast.packedGroup 6 0x345c4da801f0aaa0e1c1c48989051a1b841a989bb139a1b446bb86210d1a26fc50e85fb09c20f143a98c0a9aef03646b889cd1276345c4da822701c215242aa89c30c0a17dc6bad453070e3b4a4c4c0d90ab2008c99e87391312068c675498981b235c44d0838707124cf439c8e871376262468b89b5284a1fa43f689b709b636926b8c01f0aaa0d3c1468a5994b24cf206cc0d92a6e1524009801f0aaa181c0628d3c9ad3031432ec3870cb9357e1758ca9845e05ac65483169abb05ac90748eb91f21b844754d598e2e49626abc9951bc227da69ec383070e496245bc3c513a121d60cb9438903f22dc6f088c490371d6429047ab8452496a3cfc79f141a1d74508479f8eae1d64504471d870e2784502948b141d1a861f391a68c63244c6f0891c8b4f0e1c1c494ce8823185486d440fa04a3e9407d914a81b30364310879e81b3345c4da88bd070e0e2421580d913421b844dd83c513ca34f41c3900882b74ecc06140d981b226fc45e8d17136a10ac0ad85a71399056e0ad80d9137e22f468b89b50f3e007c00983870da64ecc48b80c3042602d427b8d65201a1eac1e287e30c62505c4dd415b81b226fc45e8d17136a1e7c20289cd1aba056a202c8bd0856169a0adc4d106ca345c4da80d50a2a0e141c383890da6101448b81971aca1eac3f188470f0e36940ad89bb0c62133c39b84951372057c6ac44058da613443b88d17136a10ac06a8d4b137626dc1e28da5109a211c40f88251122104438e95070809036645e8d17136a10ac2ac854907060e141c38389044221d4268881b13761b844d080d90d4227343a986d30a4e215c4408d5f081e355c4e589b70d1619ec37883e722d5359605a932e9aaf1e7c2e4879f1a2e26d443a84d1117a10ac11086a1139a1d4c293885711020e241c3881b13761b846ab89a09abf21d426888bd1a2e26d421582210d4227343a9852710ae220442a8389070e206c4dd86e113421e7c28a94a31a8a272c2e48d578ed652642f892f09a8b0e141c486990d2e26246f089b88d430e241c3881b13761b844d083650a3221d426888bd0442345c4da842b0f3e035428a83710eca359c36e89170e96065c35089cb0eb2335c49d46a1a4ee1a844c489b902ca4ef206cc87509a222f41108d17136a10ac06a80d90e3a104441093ba81b322f468b89b5085621d426880d5044203646a284070be2206c4dd879f0a4e215442b88210f5a10443938d57139a1d949164d5787120e1c37089a109a24cbc48b8e87136e1cb497885a30b9251d44e54d459a2e26d445e80d50856088443a84d101b2206c4dd8383070e0e2405680b5122e28d474389cd136e1b2c3a9852710ae220420285f124b110161c38389080a1bc4586c46f2349206e43a84d1117a088468b89b5085603541e28b0d0be2036469e840681b3206c40f882110b603642084b0d9a2e26d41e2887509a222f4110842b0f3e03546a2852710aa215c4108847103a10446d2893b161a1c8c4d089cd110635261a989169a8b1d343ac92f10b92272a43ac8bd0f3e007c00980c51a2e26d4215838710ea26ec26a83c5201a34f605b893a90eb0e1c1c486e11a12505c26389a1122e07f436e9319139a09dc3f5479f938622f43cf82d11275169e45e801f00260e1c9ac85a7122e030c4dd80b51ed51e7e69e8d17136a270c30a88bd08620e0c1c38d4510ea35743cf887b0c8617d44e6911f1a9213fc3374d49917a007c1c18013122e030c05a8fe08f3f10c406a879f104e04149aa80b5078a355c48b4875886203546a48875020a357610c8d59894623ba6abc9bb1a9713ec6844875886203541f4840126aa21d4a1e4d498c2a1e643cf882110f64d541f386429a8b1d5c69fc4a1139534f645e8d17136a270c2188383070e26fc3ae934b0be2497269cc221020e34963ce885b2321347e05a81089a2f18ac68b4d1d93421b4437089ba9a2f0e141c380ed08493446239906e9a1b187c20e4d09834a505a683c4f109b62812682c8bd12760b0c4b34d0387060e1c44f4cff81da48524f2c01f002603124c6c98d1bc2279267ec6a3062e07cc92d466d8cda117a67cd09722b60be48ec4cf7886617d48544cf5844a5182673c57d194d338e3ac882a99c319a42324cdf8c0e227a66dc7011b8d336639790ee99af065c27680b9000d33560c381da99a70c845d244d9842e136496b4cc1a30232fe846847123852dce26a84ed09ca2dca65dc2e7247d32be277821726b5130e83084c2995b17742ef874a995715cc69e4b318c422cc24a9c68312a532a63979254994f4a742ae85e305753296aaf8147158d32260cf8227041a045405e91fc990317742f1933c98d7293c74e8bea98875054316865705712bf657e831f1885319e332846498ab1a1c344855c98a707d415d4c5198a218ec6eb4c51a2fa18dc8c74c4f9a165102621c31d16153066a00941b2a563ce25fbd4150cad2bf657e832918792df666293c52a892dee1f983e122e52dc63b581589653178c5944b6f9a1603125b1c0e301ba0f5a599c6510162182c598c7650ca92cbe68580c8960f0e9c5834b2b8e5e1cfc32a4b29aa9e0a2405182bc964f038415e4b1fa84e464258ec21709b2149a421c5e30e75120e34b815f0862185406a84111086120a58bd11b05ea417a261c4c321912c4e25c86708f07453c7f7829b2205))) (q (ReplayFast.packedGroup 6 0x4c46880c3086e352c0ea93ea995f28444f7801f00262efc3b38d7126b24c8c50189270186234426d80b5086e405a5dfc5590a921a2c5df4c91870e0e24a4d4bbf942227bc1c18389142a124c27885f5163b47448c5846f23b128763b4928c93430e141c389a091ef1d6447b49f586ca0da44b149f381aa034c48c8d17122119861c283890d2e1982372c2210dc927a60708aa893cb022486049cd870a0e2434b86991aad272e289851113e523ae1c3838911d5270e2a4855507060e1c30589bf925e49624c5c3850712262c6f089d2903f0e141c4881e8cc31a643304961870a0e244b08de112d926ee1c283890d2e1a6431849b993e637844c849b79922215a4dac61513d126860718424931303644ba49678c2a185c4ec8d1712e9255e16982cb01b2077447286b31301180e60b86029277033420f4917886a229a477c0b50f6922f61e2924e91070b340598e02840308043a548198d460c5222cc5130a221162004c00910320f32426c435044241c2412c2c72581208e2b9824a8fd7352c06147af8b223d2a330c99f1bc227f219dc4d51ef1077619d81dd095b0e141c389c883bb12b44df81dd139a0e1c1c48a1d0cc226ec3708d670b4e268448b84d1136e085c29188570f5a27d2330c4ad143a26d44df81dd139a03644b384d5078a36ac7bc88231042268442488551a92220c38d8b1c895b0cec0ee89cd0046004c1c28387071235c44dd84a3092e26dc4e4935911de05444dc89b52586245a19dc33b137e12b40ee89cd003e004c9ac80c2867707744e686610b4e26ec25680ad01b20cec4e18967117a13543da4661895a02b419d89c3117a03644b384d10fd61ed44df44ad917a07744e68661137e12b441284ff0f5d12b60ee89cd0cc226fc6b889bb01b20cec8f38387071221347f184ad1fcd213633089bf0fd6036419d91e71fd11fae0ee89cd1ae226ec06c833b23ce270c4b388bd01a6134427f8917086e084c0cc93668cc30cec4e188bd01b2259c33084d10f6a22f40ee89cd07121fac4dd8d670f5d1fae25580d912ce0cec4e188bd0a3e07744e685030f120d4c4d047af816a245a330c8bd0fd6088406c89670676270c30b91e71a0617c486d433b86761982202c38707121eba19dc8bd080a26fc3f58221109a134406c896712760cec4dd493b83ba27343f5822109a20e1c1c486e11ace268448b80b5273d10160ee89cd182e10144da484d93ca209606c8383070e34147b847eb887210bc4e18661982e26d2283c385083907760ee85fb1275077628389c303ba198460b8a1c8cc319840ee92bb137d19860ee89bf09d61d4c3f593108a0f07744df850709a2198441280d912ce185c49d82c52511141e31781dd137e141c48b86eb01b2259c68489bb09ae124c49d82c5229120961c28387085a2622330c0d912ce185c31788bd23ce088421c90a883bb077428389171a9626ec37586611386124c2fa882513861d4406c896707060e141c39259139202b445e91e72729209624989c3070e255c4da46618a0e245c4db8d4b13761bac2ac8549070e0e2460b89b5078a125c25089b913961a2c21f867b2361077628389171a9626ec0ee84e1136e209460b89b5078a4d4442584a3092e128442088ef137219844e548258a0e245c4db8d4b13761bac1c283870712270c24985f512ae26d402889c9137222f421f843723811fae1c383890da63472283c7eb1a7e1fac37585070926305c4da8825136e0e241c386e1134203644b386190a2a13dc6a28bbe8fd71bac2838493070a0e1c6868cae8a0f0e143f58507195e21346b989c2995f26fc10b875309ee03644b38387071226d450e852710aa215c41087ad110236ac9e789bb0dc2268499783ef2931141e3f589bf042e1d4c27b81b30dd6007c1c18013070e0e2445e80c3086a227c293850710ae1b843d68d651341213606c8967070a0e1c6e689c9117920964dd84f703661bac06c8967078a493c42688251b5610ac21488bd13861424a4a47eb83661bac00f838300260e1c3f589c30ee2496406194950ca2194c00f8013070e0e0c92c80c30a121ce41c38389099e0efc3c54c17870a0e1c68647eb81b2259c1c283871b9a22f43f58989939226d23f5c0d912ce185c3a884f7070e0e2428a934d13761b844d0882d11223674a5140d99a2e03644c48c171aea26d448b89cd0a2a1fac4e186150ea2362c4d086d309ee17d44168429112232bca5189bf1b3b351469f4d8b982e03644c48d75139a1fac4e18d17136a245c1c383890dc24d344dd47eb9312036460b8d75122e36144df8217266609dc4e683870712362c3f589a10dc226ec703893a9b17262406c8d751b0a345c50e4d858c421a32489c321122535fe1a08ca89aeb24bc9814c1781b220a46ba89bb0b4e1c5c60b4d75982e1c5c6ba89bf1a2e26d46bdc387291535de04683c09aeb345c4da8d7113760f144c489170046004c1c38389136e128c24b88ef02a226e409f92949ae313e42d34c179312007c1c18013070e302e06492589313345c06c8d71136a007c2aa8387071224ec60589cd13121884999868d051a26fc50e86e10bf613ac3a98c171375262606c8d71181627344c4893b1a2e26d411380e10a92007c2aa83870712270c30285f704ae4e943708d751375302e06c898901c2007c1a982572749262606c8d711276) (q (ReplayFast.packedGroup 6 0x4c1c2838726b21db4297932303ea08c4061841f103e246c48c88ad09b60f1421591a6903f503c271881f1186274405a842b202d207e0ee84ab0ab215242aa8551103e0cbc47a8c9111e1207e1c283891bc2126c4ce442589560e141c484248f3f0e141c3860f0c2a107448c476d83c24d641c18387125e3562395cff91a7e4052154c1e1003e0e0c009838726b2302c15485490aaa181a154c9e703c20aa425544d5859a0362154c947182e27541c18385070e4d6448f892f01724964389867f2551078625582a903c2279c4ff89470eb2335c272891f09aa231c21a82210f1214a44b7886101b21fd4a3d44d58662007c2aa828d070a35cc1aa933313aa07744b784270582490a0f0c2a90956156401185490706004c1c481e10eb2135439581dd0eda0d54281869102ae508a3c4c4350442236c05b885b0f3a21fa3b6c94319ae0d5448d472b89aa4b8c42a88471b4a305c25589d103be0c944c541e185521cac255875b13d6136c19885590a92007c2aa8551182e27646d281e110a218643fa897512920a34a3d933311951cae4f584db066215642a4801f0aaa15441c380d903ba0a3c4ba8c1713b20f141aa89490a0609e48844443887e5572212c6970d32263219dc383070a35da154c8a109560e141c4833b117a345c15489ed141228044bc88cf03be143c0ce80d3086a08844fc88db1bc221844cc883d093e2402154c33b117a345c3cf836509560aa428886d7084a27344f5897512ce232c395886709b6034c16584370f3a21dc424864326ca12d41f789f7020a127c10c88fc884b067436b85111a2e1e7c1b284ab070a0e1c26a84330a42218442e844310ca183c30b842512d622cc06681df044225844b6883d093e2392221c6970d3225843c4881e85530d942558383070a0e1c1c489e713fe25bc46888c709ca143c219852101a60b2c392861704421ed442a885b21521f54431879d07de100415486d5020e4594221916e86771e7c1c1876d01b20cec30a842903c2279c4ff896f118e139416582211c021ed485480ad10bd1db63cf876d03c2279c4ff8a01118e1394213852104460b4c700885b21521e7448248a18f3e12b445e88a1124e0364070876d03c2279c4ff891f09ca109c111819725c24e7447c80ad2701249e3cf833b0c2a07844ff891f19ae251a19dca09140225e4213833a914312b445e88a1124e185430c8978924f1e7c0f089e713fe28044b784e506aa077416492c091a30e141c486970d3226e2450c0d9095a22f43cf876d03c227fc500822311a222844a348d194020364167894683c3234426a842703c123461b284ab139a3bd44f5476d8e4618545048a010446109c0ce876c917b1e7c1b284ab13a227644ee89d50a1e077c21984d30dae262c290869910ba219430b89690fd70c9406c44ab870e27bc3f58a0d09ca234445e84ab142210cc7ad885510ae211c440894b136220b4493494b89561fac1c383890dc2252c2808bbe92970d4c45e4927942a28d45018da5095a277a255c8bd11a21fac50689ef09ca0e141c383891ae6277c21384ab14061b846b389b1142a1d4c95d88571102526445e83890956280c6b38a150ab215242aa85510bf6252a255c7eb141a0e144688d7313be109c45e822713de139425589270a020d540ee92e310aa20846d5898101c22cc41df8116924f0e144688d7313be1fac6bd8a0c917b23443f58a0d070a0e1c45e85031406249c6b9948b13bd249e49388bd140606644fd87eb141a27bc2728d44917b27ec45e89270fd628344f784e5070e0e243708405032232bc6a2c79f000d32be4d889fb0fd62834493821711a227bc27283851ae6277c213939e93f7249c2ac85490aaa154405c894a917b1fac5068927042e23444f784e5070a0e1c1c48a150a163a145df885510ae35cc42387ad13be22f450186e1282e26c40f881fd265e02b408a48d191a215542a485590aa2252c3f58a0d086a27bc27282210a46216c3ce80b710fe260468b80d913be0b34a4449c9870e0e242678e95098d24161f794888fd7272460b89df13de15642a4838707121faca4a8caf092e27ec4828d4b26b2280c34583c5087e46948d883f51a0b11ec80581d520f924164e489ef092e27ec2518905182e277c0118013070e0e244938151027e34146b892b5140534164e484a3120a249c10887eb292a0e1c1c48a150a121b844d881971a0932be4e48c1713be27bc2ac854907060e141c38caf140635c43458a150d064a9a68ec49b02a134164e48c1713be36144c080db06d214544f784a3092e24144fd93fb1e2d32be4e48c1713be27bc1c1838707120f1468e916e8fd7272460b89df11a210ac00f8013070e0e246828caf234a0f141f48a030fd64052682c9c9182e277c468842b003e0e0c009838722da0f145018d4b124e030c05a8ff8995f27244f7855900461524009846f08e2128c24b89fb087e280c6b88d130d16054484649c993de156400f838300260e1c1c48a11195e341450a9359124e272446880c3086e02d492c90151ff253e469fc46f203927266828a151ae2280c50889ef070a0e1c1c489c913be10a41e291a51a3b10fc24b89fa9a0b28444f785590a920e0c1c2838707121bac2fa868b092634144e489df0852473c8bf846f238134162ac85490dd61a2c4f78493142217d432e8caf003e) (ReplayFast.packedGroup 6 0x644d286eb07120e1c3708501033b15642a486eb0d160e241c38019134a1b844f384e12a8e06720efc5fb12850066255836503f6077c3a780191236109411d8d4b13ce13840f085f10bea27b43b88c1713a224ac30c922d12d507860ef801903f6246c11d8d4b13ce1384288842509561d3c36981e106ca007c00995470de2226444887ed10c6369430789d1182e26846b4423b83c215642a4868b03f6077c255874f0032551c4f584eb12360e0c0ce823b051e42e48c9428f87060e1c2f881d9071908ee369838703d208ec0ec92ca84770e1c85c91ba83d313ac1ee83e7136e4aea0cec5490aaa0e0c1c385068033077c2ac854903c21a2c19884ab0046006400f855506f20e0c2a88385070e0e2433d84f1033a0bb40f482a901b20a3c130838f04750aa6154832513290e3e0f481e10a16077c255867b0ab215243458383070e076485c838d9c564b2c8bb83ef200507a625581e103f6077c0ce89131a960cc4011855905da13c433d85490d16006400f855506f20e0c2a88385070e0e240f480d9051e09841e5823ba36e474c8c691a122ba444487b865f02420e341c785910bb608ea1e5c5490aaa0e0c1c381d90c1649620f4c67b0e9e0dcc192888b1322126c0f4898e833b077c27884ab0cf615642a481e10d16008c1c18013071206741e58d0908b7055c96443cb8c0606741c283891bc2077c27884ab0e9e1b4c0fd83650796352c48e851308b6218c307852b0f3e4e2449243cb833a0e141c48de103c2008c1e589c88c0706741c283891bc212ac0fd8023070e26ec6a58e8707973574254419d8606077c27884ab0cf61d3c36985590a9207843458383070e0f2c34b88d1033a180c8bb83c51316460460b83e10926464a301c3870b864d444238891235a0fcc37845c38a9215541e283e707ba262c30191ce8797077c27884ab0cf615642a481e10d1615541c183870796141e8db918d07ce182c8ec43cb870a0e246f081df095615642a481e10d1614241e584df83b219721e5c9cb09e21d3c3698365182e0f2c4ea845b10c618644b784b58656036222dc67b0e9e48c21e5c4f10cf61d3c0f489d31b4a211c44893be83d313c43698383070e0e2421f81e9231246c442383e711221bc2154c6d304463dca0efc1e1070a0e241e58de113fa07ec49484ab13e2110c1548a0503be12d421f8a0f10962104a4185c2855307844f881fb1252110c1c28389079637844fe8513055212ac3308365070e352c7438507141e1cdc4f08759084e148442a88630c32260c06c832f1d7a241a221c4d11a12341a1e5c1fb03c224a44f883cb141e352c68381e103f624a41e58a0f1a962814255836513e20aa44cf844313c219846d2884b1082116a221c5110cc20e141c383891a2e305c4c18a1309be1d5c4328845088601444fe43cb83c207ec49482a9095619844f88365070a0e1c28787590dae281426981df13fa0f2c42a88630c1e1bd420e89e08deb134c0ef89fd0796552c42a46d789561d6428781e1133e07ec49482a90cc20d94684850709a22784213852110aa218c30c87eb1305141e0f081fb12520e1c1c48e870e72141a26fc6190c2e278460b8a1288b7110c30643cb8a4a087424f890685530e1c1c486cb0dae3a1c50241fb88b61b4c0f081b303f6142426085590a921a2c255801f0026137c4f382a90c621aa406183cb292a1ec44f6889910591aa61c3865d201a305c45b4631815a02d432e949511850aa622d84ab0e9e065c4f5821717fe2e8c2f880ad0551137e3a78383070e0e2433d91b723a6463437a83e908e2321c44c445b83c206cc0fd850909820d942558661140a1b5c26f8a0f0eb223dc5f088550c1e211c6d289e11342116a26fc9f1140a06cc01180130712128c0a88907027e137c306c49713f9170e2518906898313dc27989f083f707ec0d9801f00260e1c1c485c309821cdc26784c70c1a03246b045c3870e0e24396852b098d13061c383890982505c26787390c1a06cc0f0801f0026032431843cb8796170c0ee46318cba4fe4089460d836615642a481e10d1612ac00f838300260e141c380c30cba305c30688c311a6230433d92a9254e0fa41fa91ac8c1b078432e8c17016a13440cb85590a92078434584ab07060e1c92c85f1292e1ec444c860d13e21d3ca4c460d870e0e0c92c85f1070a0e2459a89e108564aa480a846f1ff113060fd81f10a5e007c00981b30c1a030c0ff85190ab215240f0868b070613043a5954701621aa2306c1e10a92155430581ff03f6146431884c10c1a1d2a19cc513067118363b693730c191db6923878a8c6307c429781fb8366078428589c9282e1cdc365845b070a07ec1c484950c6212a222dc01f002606cc06182a90be2065c0f084ab0eda27ac50788cb09e61d3c33d845a8edb065c3ac821710562ffc46942a983c206cc2858d0283c307841c48d67125e0aa40f08d61080918c60fe9360855307842d384d1080a06441c48d671ae20d9425582a9124622b43ac8221260a10d443089f30c621db446a46318a1e0e141c48e1f107a18c23bec77d00e51db6009802302ae023c95f42a98552007c0f080130712359c0618405032235c425585590046152434881571d12303c46542a983c210140c88d71095627ac67188c284630e0c1c3838922e246bc238907e83c30aa40f08767003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27fc4ec83cb192208c44fb82a9893e0d4c0a841e188e20754841419d87060e1c1c49171235e11bc8db415b82b6001c2ac854903c21a440ce41e187060e1c1c48b0d22d906761c391ac82b7001c00c84ab0ab2008c2a4838300260e1c1c4819d02b61b846b88d4b0d1626cc33d9181238611c41bc908c82b706740288c17000e12ac2ac854903c21a2c11d867b0552007c00982c1292a056a160c383071214240ea8cc085530e0c1c782a8847728141e289e083c30674003855903c213fc1768d3d058253e41e2891f0476251a176c4ff125d0b060288c1709fe246400385591a7a53e449f823b81720aa20f0c051292a07a40038023003e0e0c00983872766030c0f0946b0e26055c160846f1a2107a6003801909a2136c27981fb0b4e26a41a9891e833b001c0ce84d10476169c0fd419d80320e1c1c4819d0dc226b40f48389070e0d920f4c4ab00320e241c3819d0dc226b43ac80070ab215241c1868b139226cc365867b03d246020cec051182e0672160d18d07d240920cec019079606744d189d5058212ac3ac80070ab215241c182ed0d16278433d86d103d24632176c0191346001c2558559004615241c1801307121a4433f835308b50b062128502833b0f140ce82ed058212ac3ac852110b61e7422188c68583001c25585590a92124c160868b0a02281433d91c8892712ac468800707060e14281891f01160f048bd85a308de4b42176c389237a140c17685008887251c3c480b712de1354a44419d80a2006460b819d11e20f14475419d8956014460b83cb000e067422183c527a2262a221c385071239744c843cb93fe0f144ec419d864e12aa028c01909560e1c1c4819d135e1b8402883cb26ad10961a9850087970e141c48de11332127c49c40518956001c0ce8019135e0e241c386e11402136c1e58051084a0e0c221918322de45e48c485010e220f848c344438956001c0ce8019135e0f2c21285590a921a4420244258cf60d4c5094405870e0e248d883dd238501461e58389070e00640ce89af0dc2001c25585590a920e0c028935726b21a2c50984930cf6475c8e183f3231101460ce840500a22772202c19d07120e1c00c89af0dc228041e284050796001c0ce8389070e00644d786e11402136c25585590a920e0c8d7916f09fe46943458a1309260fcc33d91ba8797001c0ce8389070e00644d786e11402136c255892503320f2c504842513ba0f1424b935713f212cc42588410946520c4804425833a0e241c38019135e1b842568925003e0e0c00983870712030c46780b500a24d5c7fd900b07ba4052028c385070e0e240284405892e4d5a1e5c19d07120e1c00c89af0dc228044928199000e136c255801f0706004c28f8759191a140c42a8821096a25e446e89dd095a030c46781e1016a3ff42388916871f0fa48c042a987060e2439541fb898213c4221892883c30e0c1c38389235e460c1f4901e833b001c00c81e1033a07ec1c785a71352136c1548713079507ee0ce81e1000e006425585590a921a2c24981fb13650e3e268819d03c2001c1c183890e2a441c20282ed0046004c1c74405826e12ac3ab80190046004c1c48d711ace10144d6891502a206440f881fd0866229c05680b51172062c087419d83c20674212449b86a6140a212c42507120e1c37080070ab215241c1868b0a12441c0ea865c884b0e241c386e1000e15642a4819d0d16341c1e5c3830712452c8a0846f22490e3e281837989460542176c4ab05830d5417642a987060e1c147d1490cde44c20fdc67b0bea453a0f0c007003212ac2ac854907060e1c1c481e10d2e1a640fd86e111a20a3c34584930cc219ec2fa91bb0b86464a147c4ab03c2006434b8699055224c400c82a915b107ee1c28389134e37844c241e1870e0e240f081fb051e0b041b2c6e11ace10140c88019122a001c60784aa858307ec0f084ab05820bb619581dc858315242aa8383070e0d54497850319bd0aa616782c501b207741a88962851f15642a485550aa2252416782c5131108ee27284db13fd07ee0f084ab0eae001c2ac8549070e0e24345849303f61b8468385010476283c219852110b2221c14786352a8e1ae2147c38307122c7211dc67b172107ee2ac85490d1612ac3ab800700320e0c1c389ad136613ac33d85f52376464c8ec81e90a021b2c4e441e183c2124c1bb81dd05a60b242ac85490d16001c2558383070e07ec33d85f52376464c1ee91ce83f7260c9b988d283c300640ce81e101b2258c162893683c3006416982c911724dcc4b1419d8a9215541c1838706a6181c4df4007803212ac4d2819d13e2001c4f6875706a6246c1a881e103ba0b3c4a141e187120e1c37089e706a207740fd8942800f12ac0f0875b07120e1c00c89a50dc2279c4a1823b1236066427180b903f6220c00382c10162230c4f5868d12d508ee0ce89f100320d4c4d241fb8332138c25b41e1833a27c400c89a503bf0d440ee419d803226940fd891b033a0d3c0ee419d895600644d281e1084a1d3c0ef81fb033a08ec60b89d1051e230c21580d52756250a147c363182e27441c483870dc2279c27086d10a2236144b5861910c62244a1b423b92361bac26f41fb83c200644d285590a921bac34581df07120e1c37089e709c2007c00981b30a1218c435480c3292a124caa391d883c3) (ReplayFast.packedGroup 6 0x3372329c007291918c600393a88c4f001c9204623800e4a72306c00725d5180e00392d48bb7001c44645c3800e49ea2d3c0072469157600392648ab3001c8fe4555800e47ea0b8c00702e101e60038078804b001c0124551800e15722a4d4e92a6115062a082911fad150685182931f91142628491f48a7b195c58091752a75142614e829f2055080640490aa83ff07fc10044058ea2101223ec0e9148d0e3e23e838e8463069c11845078076208a20ac2230829140e04f955089ff00046d944e18002396a26fc0011d4913560008d2c898f000478444c180023c0a25bc0011d0112d60008e3c896700046fc44ad800235b2255c0011e1d126e0008ee48933000477f449380023c4a22dc0011d91110e00382a501da4b9221fc2211ca110961088f20880b0b2c9ca43cb87163e321e4c62301390f161b98abe871f179c1e443898c4e2fa21c3c7530a790e16279932480cf064c033433ba43a42ba19ac0e324250c1e21b80b70bf21e82176c8e705da266a138c08d04e10bb619183251205070621a94430a4d06b63a9852881db06b417681c12a2a0cec076842f070623320e0c1ad060e090c122951529420adc39f873103ea070492a88bb063a22d2183c1ad060e528439f81c1048a090c15b81f50e620cd492a8986866b06b41838335048609041358f6f011e23b419385cf138d0cd6a50824504860cce15b830983ea2042183c2ed044206b418383830482090ca50873f0382265c191826b011e23fa076c0ed0486091491d89da860f0b4c81e42ed85da06b407689d70706281c30a8515048e090c122951529420adc464833b0e7e1ce406681fd03ea07041a6899313560c1c4de925b0642282a183c367048e090c12282d30ebe087c88b90fd21ce0ccc19a830706124a0a1c1c243048a48ea1bcd4df06ad0cee17681ad01da0de419d88c886f30bb40d680ed087210c44eb4365a1760bc481b433b885a22fa15fc21f136903b6076862b057d0bb60d695150486091491d94a10e620adc0fa855b0a964d14176852f183a0334307824100224bfc19d84f909324284808894f121622bc06b927512b50cee008854b25fe06b4a8a8243048a48eca508731056e07d42ad934505da14bc60e8d590a110bb6398854b00224d64297849925fe076492c42a9844610cc81e41ad835a2594121832906560c74470897d154e257a0d6c1ad12be0aa418f88e0835b091c121831506261cbc0d642a9848e090c15492d312bd0b063a885f70de50aa6359832112f908ee37d871b0df108c616f834c83f71af4361874a83c30754050937683bf077c880913107ba44920efd12f22720f9489041dd89de1bda0adcfe3223e10048994151886e10a4511401f8ade0e42009d20f098d001e00980070b9e0cea009c007094e001c2e78383070a0f0400981e111fa22ac2ac85490aaa154403788f3003e240460b88f109ca035442680b711b1007e11080070d620e141c3875d2322255c21c885b003e1e74478893b020d008e3b585cb0d91004e0098007290e008a06cc5cf04e5008e19481dc803f0354217930b1ca5004e009832901b1004e00381fb00de056c00f8385070e0ca40ee876f24aa0ddc10781f50452214c009849d0046107c11d402393ea01bc0038385070e127420f802302a222e446288cb115a077c0cb851302be13a409f87b682a30b0c4ba896d122208c44b4402392d60b0c461401380de007c2aa828d02f6001c0118013070a0e1c24e8151083e08ec16082a912d6230c4d280b304f23f52160c911122a22b448c827921fa10bc49142a9870a0e1c09f905120a63ec482a840d0166230211dc5590a9215542a888b1128a25244a1890f127e08c60af842f1e4107ee00385490026173c878415b8652056a0f4c2c726290786250800683bf22cc06d88c0833b1a8c18c415b83ba077c1a789c280a31d4c98240198d9e1b342a04007803212ac2ac80230a920e0c0098385070e0e24003805102b6305c0f4868b046206743708d4b1366268c33d92a707ba1014251847102a2420a0cec00700a2056c2ac854903d21a2c0fd8231033a12ac1c383890a1208ec15483f5058246c40f0901285830e1c1c4846f1a090aa61c18387071245bc8bb867b140a10fc306423b83d2001c028815b0ab215243458c17095615541c183dd07c208ec33d860b2325067600f838300260e1c949819d292a4ecc1ee80c31ff908c600381e903f615642a4868b00a2056c60b801909560e0c1c3838905521b84280871d033a19ec1ee918c83d301440ad8c1700320e1c1c481e904620aa4370849a855326b421389a2846307a40ad80070ab20e0c1c3838904620aa41fa82c12022402ca7c846f20250b069ac892e855308c4028876507060e1c154911f0162194a154c387070608c41c4916f26b207a400385590046004ca7c917708e60de4834423182b64d646b881e900a2305c003855900460e0c0098385070e0e241ee83e305da40447fa8ffb29f2103480189d508e610fc7d98d1d13a507a60f4815b00a2007c1c18013070e4a4c1189359292a030c80683dd1ff908c60ad8383070e4a4c0f48051182e00641608427134608c41ee8ffd06a624ba118c5a700a2056c60b82c1084e275400c89a303d2001c0118013070e0e248d78231087e0aa44e942c180a2305c2d381e9000e00640118013135a)) (q (ReplayFast.packedGroup 6 0x2344b6c0b116dd249e15280ed06e2178c158892692d74c6c7e8896992d625a454f82d1199925ae341867f15720b446794967854a03b41b8828d02e2259a4b4cd2305a21e5a4b3c3470419259648382d12abe32941d349638e021c34240496181220af2104c327161107de0fb8209022d03be05180ee92bf2ff41918af08db3182c36c855092b71aa4364495783060624106494fa61248124a5c3c1091212a2314ca6d06462a0a2e1c6290b852526a8981011ea61adc7ab49478b02550a493c9270c09251657e8943059e0b4418f8a649287250c167944a928728841688b0a927f225c1688a6e9277094404a866b061e22d42a84913878201ac2d0839925ce355424e832d0652244a49cc251012a08342ac874a926f0244945493195ce05f42e9492f8e6e1cb4364492d818a395c064492b894e1aba034c09f00d24dda494c48925cd1bd644e90368b871cfc398809101621774a2686f30d9114761b8857d0dea24943024069813e14740e480690b850b8e2be82e2924f1aa428b49258e0a1f22491cc810c0d247e2e68eac923b023452f465d925a197248dc575298124660c2818d0419245e28c8260922b12bc062491398220b1464b491180160114a038260921f067c10648f3824e0092100c8f30401241e4838141028e285a483ca25027a28da481c55d0e31240617d82ff216d23fe17d90ae91fb0c8461d48fba16e47cc8a748f9948a29041928a5091ef3f2ca3490b091db06a426542ed85da271c4768327130d227617d82ff21b1225e44e8977112d23d66388323188923ce1808b1691e342c487f8299229123be00d86d686773a0c19d4541a6fa02b42a090af052e43f2262c66b05d107fe26281fe899b08ac26648eb85f60bbc83141a78356069c01248e787ca0fc423a91ac91cb15d4a6247338e66519a470cfe122420f8c88f48dda4ba23667ff913307ba44a222ac22701c2115408748d583ea4e4a469c36f02d60832468d0ef04d63454397928b25d1233e1138626919b11cc7cf48cb8cf613d411d48c980d2019410648c78ac6534a462c56324050f3e21483ce918715bc97948c18036055245fc1c3041922f645e88bf212611d483648bf88d211ac83a48bda11e426245dc0a7041922e635186c88bb70f5c1ea85e9099516662ba85db276d014e029859883f7014c0fd48b780a6335245ac053195922ce0298ce08def014c37b48b180a623ea35fc0530d7d0b8602982e0915f014c551416d80a605b2456c05323c121c60298b148343014c0d044af80a612ba334c0530cd11f2602995028e97014c8f1474580a649da3a0c0531a4d061e02981868e67014c64246bb80a63462335c0530cd5189e02994608b87014c313413180a604c202ec05300b9147602991e88a33014c959451780a6170a282c0530d75136602987c88903014c3a5420d80a6083222ac053017e02f42aa822506e203841068cf5033e096484d4441833213621d7cd8f0a8a4a2a1d1c54f0d21082e07d8a3e840f006c14641f986820d7a08ecc3f028239f205dc00b2821014e240805304ca02ec0fc848100a609a44578207031e1ccc92a874106321b1457a40bb8e82081c05d825106321204029857b04d21ccc0fc93c9031e49542e78af481771204029857b2792099471882ff1b21014e2408a9908820e8c17f820b0176047422a953f1d8636d4400879504c622b40298d40841712041d182ff075e1d0439986c9040e094418c84410e8a082c0fc92551ce60af457a92bd13ca010475692050b02193a1d7c51d1e7e0eba240c8af0a3a0ebc45887150a2e146494386c50a0a12040ec82fb05e235346f186670d2637642c188711c2122c64588e1705fe3632458c2fb05fa374a457c51d2a3e0eba029c02b00e6119c02948ad9ba605f46a0487f90fe327a455c42f18d1224e42d879d1079014e02b80529117154c2a38606910f1c4c304451d8a3a221c1ef83e51d4e222c28e888707da0f7c9768d6e8a3b51c428e48879126221c77383f925da35aa450c57f0c0d224e75183f11dcd22360058db691171474443c88707ee0fac77348879df60f7c788451d8a321474936888707ee100c6b748879b020fe4788488389f24c8a0eec7510bee0772423cda5084e211c42a92ba90ff10bc2188cc690fb147c7d746c7839a1b1a2c3c5872791217e0938da890a702cca224851880644a23f6c4350fd9213671983bf1edd212e88b913f05ee42ba424cfc51fbe0bdc7f748458a96155c303483d84420412416c75d0c89208e27688ee903f21748c84811a0be413417b902e901302d499f41bd8f5a06f23f6c4eb24851fae1148c9c8f6f02d4a2347a18afa3cb23cfc5770d251e2605a92528edb067c0ed45ed815617b4145471d8c2a0b3c43e40eb81d6009238dc43904424c3237dc7330e62094404a820d23ca05ac2aa8d0b04c1135e36884d710c6215402845af89d633da2d6c04d295914c62d785310b5916662cc8a54800f001c5b846f9800e329a37bc00719111bd60038ce68de7001c62a46d7800e5062367c007112514ce0038532847f001c11f422b800e08aa210c007084106a600381a882b3001c0ac45bd800e16f20cfc007033d16d600385b48b6f001c2db45b1800e16c2366c00721651aa6003946c8343001c0d0468d800e4e3a330c007272110f6003843c8c8f001c323465d800e) (q (ReplayFast.packedGroup 6 0xa7c7b447038e0625b24b2d4e503ea25924b3d02708bd25967e1854d0e95254e3d1896a929f17fc3b286010e02251e3558480928b1cdc1a2831692870d3c0634569878212745b4406380c618849d6856900c62cc41ac494188ee22f2423c8bd08f64b22335c1f503fa54a22b4c0630ad248ec12d931903fa188415280ed06e2211c3b294df25e219ac306484780c619444a0808f00c615a491d8257108d130e2619039117a0bd413e494184ea018c2b4923b04ae096c98c81fd054a03b42c088ef069a4814007951105d123be2ef86e30aa115a60318621275a15a403188ef0082253a47ec8fd192524de2a9828c91df15a4136825700c6023c423caff15e91d0610e89528ad3018c598856889bb137464545c386920d622b4c0630ca209d42c094c8841330ec1048c9289a72a7c1908a66871b134c2738c8e85030874510417989d6211a031c179050215a403185c3071a3b2c3d5827304b21d0405882bb11aa4ada3a0c0b10576039415280ed0c624ada1c6c179050215a403185c3054a03b498b827304b60964a8e874105761ce404895010c460e343338d508e831d0446a89448e83039415280ed0c622512313c0470189170e2b480e1267a24dc71245698082098c15c80912409018e1408179054a03b40318ecb04e6096c2b4925b03e207d415d80912a02188c1c6928f06bd15a652c80b1057607f40fa92550e5a1da41af834d256e23542afc04b0b15018e0bc953f0502170c1b8835706c21b7c98b827304b60e3499e82bb03fa03941a6923900c6157ca8e8763098a049c46a8943130647522afd28f26f6093a1c6c2a501da02c431286f32a010a863738550850305e414082a1069e0e34020826311dd0e360bc828105421eac1a783550abe189c95185c3246e0e322afc5851a6a5524902438daa7e25a41c642a185023b2c0bc82a104e6157c0fa80e124b609cc04792b685430ac40bc826305023b2c1b8896705421614902800d2aa207ec95b928d0ed21a3a150c1790502098c15889672a7e170c2b482a10e822504359896520e60fd4845494185420a0476585c3256e4a343b4835f12d20d048b182f1213d15a60bc828104c60ac44b3893d2a7e170c4be86b10d661dbcab089650d92054c7e08fbd1f7e3d347d9869d0ad218d4017853110da1ffc1c8894707fa25dc6fb894092fb1d040bc828104c60ac44b3893d1d964adc946876906be25a41a08ff305e23f023a0c17905020abc1b8804b0e811476946822f0a3a1da41af474182a608bc3a04967a46e011c5974673951210b454d4283845619ca140c2811f360a041418257094e54724b0c0471c8d20fe190832b12f91156621925885030a0c0bc85c3050220fc22a8353254654fc477804724b123be15280ed240a151404888ef051920fe0bc883f12c201041394961907e50541ac8349068e0d04141828102f254fc2e182a501da481404886d7057a07d41018d151c8e25840ed8991026a12e4a9a496183ae04a444f8d012a6920fe1418454850305e4141893d06ae0a042e18455107e310c4c8483f84e6115612b8944850705e4070855f050611541a98e250c4f2624945445582f203842af8455008e044a22ac17901c2157c902811301222cba141c17901c2157c15280ed06c21154141455f8082098c4b09204850703841b0822706b2189c140828302f20a9407683711c4a011c49b89670ab22c9c12c80250262157a363c8bd02fa3d722afc17906c20384712952703b254fc0e9928b0abe089c2e19373269e12a435886c7117a20fc7ae802b02fa2bf495685f905fe468a4c8c3bd24b1263e238847b2041263609892ae93073d740be8977054241cc848846f213d25de7d98fc108de3ee24b6c70f0901251e7d98fbf07ce3ed24a0cfbb0542425a363c6c7059e24c458346c798f62c8c1918c4a8b871b1c0bc8581054a03b4902800d1282182438685c318a649524a0c94706a2553a363c17927e205e436394dd0b020a9407683710b8609cc12b9205001e250415d81fd03ea25b40ed87170c0a0d649db855305d2353a4b6c35706c21c3426294de92831604a6048df907e1adc96446ab8d561a9c2a846c7a95205e228ec2a501da0dc414083470aaa08320bcc27502f2238c28e808f0d8e260c3d582cc8d8f09d4047808702f2238c28e896d24b61eac363815312ca0612314c68f12d21422166c96502a625020c2c8df175105e6136825702f214746fa818504ea238c0478943076e12848f6945d12ee18ec1668628831b10cc4c6417991c609d40478185031a0734136825904ae00f41b8849d1c1a03140bc84ae92df17a4240418d854a03b462780910c4654043438360830b09d4471851d054a03b41b88c1912de37d4602826d04ae0964157893f0d6e021428494ab030a06341068347033e0d749518715113d263621a8a9092ef27041678976931713ac67c4081810203224c4c5450e7525064a08fad054240fa45bc225116d147628e8987877a09d24c2cb29057125d62f185508a3b09d415280ed011a023c4ba898304da170c12d8257128a496c3d581f50576178c28e896502a6261414e82fd1f81261681b8fad07ea40ca166c2cd18dd260e13a808f011a09b412b92b6930342941498fcc92fb29941688c3c92f30bdc7f8497785a22a024bac275011a021c15280ed0b862dba4b7c275010e) (ReplayFast.packedGroup 6 0x11520a7c14f077e018a0a7c0890abe3ab41b58063029e1acc14582cf033a301414886bf0d4e2b3a0cec55f01123ab40a786b30516496c0f9806304ca0672167c55f01123ab40a786b30516018c2e285b9251609ac17082cf0ad10b8635987a310be005467e8260829f14ec044855f1d5a0dac031851d045e053c1358c050dc6060c1708d7f068e1dca371d2bf280e1dca0a7c55f01123ab428e928d0e5e018c1329363058602240a7453b8112157c756884d00c61474117928d058a165c4888f6d0df6026c3d188d48a3b157c04483c6858b09ac150cd15251509362f78550830b1dcc135407b80f64dd2044c063049a521c058808905420614119836b193a20a428e834f11de02343f286090589147612690ef0e5e20a41198c9d00c6521c0588089054206142dd808d0fca043c30480df11de0d7c602853b04d50b161708c04811306141268063008a074c36382c5011238cc13586e301c2147452c46e384660dac977878b0ca61dcc0938ca8858b351c0c2c18526dd0a8691b8267164d06164688184853f15bc2b991ff21c10a4e1a686e3054106160318185049a521c0588b2704ce498a0c2c08d049a0ddc4148233193a018c71986e704d6165c0c280bd038e0d3c05f8609296a24e42b480e310723a0a0c2c6e7049a43bc3a68377105208cc64e80ad030a52d414986090ad10616126882904663274304824d0dce09ac1198c9d21de1cbc1bb823306d6018c3c587d7155a1dcc18b8341053e0614741817d10710a4e1498913058a2bb45798ae5042e51f2489c293058a2af2477c57b2791093612690f3049a022403188ef0d8e09ac128809503a6011411680c983060322477c24d11a302243cdc8d525dd1dce2cb874a849b023412681128a0722d4303424d849a018c2ba855f124602342818063049a15d42af877304d609442cc809510161afa281c24d00c615d4945424d811a044c046824c859f530c281424d80c6173c468937300c60eec46880b1164e095c685933d0abe168c72b892d0f3601141da945d0cae23bc41c8897059e17e41048b050c2a0932477c897059e1a6c7c885f911cf05f484548d180c6173c3b945038a064f0c35f47738abe53fa373c0630d8f15ec945459f856209aa2b4c29f02fa0612299c6e30dce14ca2afc5cd00c50e1e35b9180859b0f74806429d8b3e1b24351826085272b1c5818aef166e0e1c59e42918bd6157a048c6e92465018e14886510122023c2b4829d00c62474145925b03e61b1c149809100c624742b487ab011e0a4414e82cc8d8f098c0cec19d12891a9e6028341063e33f41614293812215a4031891d0f560a4a34fc7650c9d15a614886510122023c14e8063078f0a2c196854885270a74063429185261c4c386809100c601fc14883c70c8e4fc4364826d0d3e09821e3c29105261c4c386829d109a018c52f86010bfe256a148c09100fe0a4c38087130e1a0a74426806301620f1c1b5835506a212049f893b104da146413086a7018e18341488548878f02c4149870d053a018c32a8a5e85271824149860901620a740488063275a023c1e3429d811a0242149c76b0525032625780c88123024414e8650878f298453a42919fa21adc148429d81220a743b9884d078e17fc300871312b62cca1e3c091078e0a722afc34905110a76048855f0bfe09d42c09205001654fc14e8b328abf0d641b0806304ea1604902800d28ae002ca6e81230abe213404882731b8e182c47782610bba353c186893b25621dac51e8fa7145602dc4a4429da76a187c2b4429193020a4414e8fd88abf02442af86508bf719f4649455f8246044a262c91309890a4e1498654878f1dcc9d68293aaaa287a0bbc76506c1048ea5482748123018c048812304520d3c0bb925b11a2152413a86c712d105de048812300c6234416187ab029f0c842a441238122018c49888d104ea048c3b4928d05160cb42a48cfd0c8e199c1e3915e82470244498806311a209d40bb860906be239c2fd855f0a921acc67e814f02460d047df82932091157e2af8969865a0a2a4a2c31f05850a1e1438289001a151490242c3a90a0b0a498c06304ea54fc4b4827291cf30c416882c514c523460bb81129173557c6528b228d8f113465493c90a8e546a1e3c00f049d0a2e81a82d1058a286a0a7c3c70d8d048e02593c92522053c2a2801b02460494145894506991b1e81a813d16b5157e226855f19510b0e53682c317f50f1e16882c5146105de048836b12da0f1c13a8377008e549c32380c7018a08a40e984af089a05dc25446478ede22e21e3c96d01220dac0318233290e09d412080472a4e34cc94594a9279643bc468825f0a8a0ddc397872d0ed209746c78983069e02f40ec81d30c8e156449c929916c6488447386c7074e2cdc1e38b3a8d8f1b1c1968ccc91cf018c162893118a22bac473884693074f2c064835f095e37ec1a6496d92da25f6699827492db25b4023897d1eda018c048836b018e08a494585430e9609ca4bec09112da011c9e5823304820dac3eb83c1022e12bc32980c9069e074c94585430a8e32ec928496d80c609bc4b4d4e7078102460318a5f0122044a489c30f04e5237e28c874a8cd71c5c335409180c6297c13a82731a66024411393871225024613a928b012234cc031804704e60324aba8912878f139446f429f878e)))) (q (q (ReplayFast.packedGroup 6 0x2b041938b6a87b302941ec49e7948a29441978a1893cb029410649e18426289a4efc221042e285a4eed57110dd030e25780c293b702e405b8a368d5f1dc435749d987ca44ca4ebc1d5018d1abe3b386088d5706ac1af41ff83fe083218cc6ab0631014e24080530d5d275626c8b9c8e3b1c7465849d3872e4fb23d2c43d06690b063d287230581273630b90da93370bf4451c2f32155196e09582ea8833154c4cd43df914610641ef43ed886e3baa1efc65b23160fec7fe42cd859a0f7c4e683ec93a310a421b8a88915729ec4558c78928325044e88ab3086232ca4e8c42d08722a520aec15d188d0e161c28b74939f10a464f44bf9c9212fa4e6c3ff264d272e90b92e68877074c21d49c98456132a4e3c63320b9270e0e681c70419250655b8cef085e32da097c427179d04ae095812e917b048c30445038a0618220aac4d902a91e0e3c188bd08f22502364c7430e6a1b224e0c57d116a1bf430249bf8ace4f1c12549bd80c632aa4ddd04f08d2415a306cd2f0aa62b0a0ffc1ff0c1917962f283d89347100482e485193463f8442891249347268c1fe83ff1fd9268e8a484011fd1056e4d1815a897f42fc25f8fc893731d8c36449b78cce1a4a4b7c435198d22263b488888bcb17944b749b596ee28dc21c8b7493674bdc25c9106936312e423049afa35a0fa480e43ed9ff20fb48b64901920240bc17e905e8613107c184841c935b23fc82a49aba27e0bfc82a49a98d12145a4d3c76f0d46306a408d055060244fa100c2011021267e4cf85ec934b3f9489783ed2271256e3b1895a928f0dbc4a349a393464f547f649a387ce268a49fc4e5127d268e1f78fe0934312a490c8b131bc1267ea2e8656933b290421c8ba49337151c3024999842204fc27a8fda8a0715f43828502932f142c97b411f8a86047a47dd12b226a0fa47f74069a9ca01a2284c50911f523c603188f08e3b10a438e46f9909a1be20d0c225034125961578964918f00e4463465d8c92197236bc06323dd16f6a5086d687070e0c2de499580c63b7a3d2c0630f49264e10b924891071d9c4414991807651fa23ec431266105a60b4847c931312e42a283d90036151c232483b8682151c2a2883b0519260e043807f109a009229fc6010bfe14664268550860f094428c400986fe0022168c2d1060d0e0629f8380812f08f404b49818e9e2a9206bc06301ad211e42384f1170923865bc884716e9134e26988e1225e0fa47f2496da15a44a41518fe092d7018c817905d05463ec2491c667124525a61fe913892a7300c3a98c988ab30c5ca04855887bf0b348d3901707d245ea166c3df059925062368941231125264a48fed26523f924a4c9492242100489e494987f60fd4894468da8121a324a2c32d18f908261958329164906d60da820892870ca418e8afa825f04bc106493fa2f6421c23d91c8916710046a941ab803606ac675484789e613dc6654783a592211c8c288bc8c1b04c4459455d8ea626dc29342cd8f064a4c166433f867e2d4a28dc6010eca18342ae851a8b97172c3b286510caa1c4ca80493b9f3205f484341599b46056249ccda3000d24c613693f104e524b651a8be4840304dc10049238cca04d248ec5bf0aa1246e05e80bf0049233e3eb88ce92270f847c149118f462f52467c361119e0d62468c7171b4522763e494ba91131b74240483f89d62b823f8c7f106e90de61bc83608fb7523c23180908a33025428c47a389ca22223c1d17b25263ff23b9cb6726751bee2be868a8dd31ba437a43f980363e3a06dc0db0fb5001e3b58b2b000e15f436443df87f20f7c1f88ff68deb4abc26742979fde42dc14b910285f344fc82a82f9222d1b9e1f0900e8dc7150c2a7868a8d4f0764995462987e642b22a4c0630a9244a22dcc5950d5d15a68a386b7229503e607c87ae8abf17344e7454980c63f3a29dc7650c02056228ec251012a098466d891689a723841fa83dd1fc5115687d8fe1053644a2161cdeb00e907ce2b285612251063e031878282474dbc9b6808d0b9a048a044c6f5113a0bf4846406380c60efc044414f843228e2044c55f00c6053c2ba808903e60b0c22a928d0d661cc43b4818f2a860aec072895311a9115603185cf0586115498b855f01125472261c4c305e60bfc83144c3a11a0bc48ab42c383e6157c031814f0aea022475684c306d64a3411786b30ed20b0c13586e3030625ac1e3c4af0f450b0e031855f01123ab40f9928d0d661524397826526c60c8416141f383e60f1c03185cf0162115415d81f524aa1da42af8609029d0f1e04480630abe173c1e344c38986550a0f9c0630b9e02c42af808914be11540f982b889874ec41a88eac88ab053c031855f12350b862f09212859f1aac9bf42918aea182a145c18b04d506760538e92829f018c2e7814e831f15ec13482652792059e46a82bc829f06740a7828b0abe0224148928d0ed218a20a7c291011e0a2c148928d0ed208bc04480b1029e342c3d18ecb033a0dc4426806304d6235495f818f0b2e1bec15d920b02ce012434782cf0e760d7c172855303b24abc7ac8b2d0986040426942cf8112250c14542918112053c1458ecb0abe4ada145c28b0abe06740a7806303e6388a145c08f0abe02240a78c19033a09ac12b883e83e7022412b893e833b018c0a780b104ca0af407286e72a7e) (ReplayFast.packedGroup 6 0x11fa3bcc6b102c228bc0b8cb3d0a3e035c3bc8b4f290e05c23bcc731065e43bc5a14161843a1d7406b860f121a242421c919121b6215442d88610faa1e7443b8645012e2cfc3158b45120a380204bc56108720874287836901a6223c940883d020e015c2c785d70052024c2d58869240e1de404b943f02c21ee230ecb4b01ae242c091861f0c36188430e89f3168a2cfc5ad8b4f0de6008e39f802296b7048c517875911b64e5c42a806f0faa4c542e693dc96a72cf45a5423b865a2aec045949d251a2d343b4823b16a1149e1968aba847713ac3a98b3d145e08842938857110217d45a9823b0cfa2d3a5a9c5f509d61d4c59e9487145e08842938857110208ec3418b46967b10cc21a8b4d024628ba4f1c5e113c524de022803f02250b9617282e7003624da14ac5d704fd081614a82c904092cde5e282958116048c14a8ba6966b077ca7d8a26966745fc8b683eb22f51a861fe86a0891f10742118203091d2cc6132826913d9281e1578068805b00b462c4245829a052c1228025033e281a580c4d3144e13e49f3407180e24aac6f84a619fde100489549c18cfa33222f9c063178617cc5f549a3846a4daa3d2c6070bc21e92236c46d14c124462a9924a87572f5c2148bca82e32d2c83d8b4280db05c41d5806c906f018c04581231ab509562c782548f37018c41b422d9346413a045d0f3011608b40e9879a884f32842138cc6845b022c11646858d0a48620c2c18504e908b6089822d022e373c46a40c9808a032227ac4f509d2139c5a84837906e2f5a029c6fd0e0a014a14fc29f24e513d65f784f5169502a605483d691d72c0448843a38a860e8a36bc6dd204d0d964758364882b1cdc39689c0879f185c36b412f879e04bc5f54281882a0a02540c415166208645404a698d3229a24f0c21113c12cc620a828116112cbe1f891289227244c7c54b2d86a2142a16bc06305ad2ca61fc8a169553035c5548eac963b095ca0a4b178e2e289a589cb1314a12c5606b8ead06e21202589c0631e022fc2588ccd317d92c3641f8ada96173f2480e83011f6d0a061108280960b1d949c44b038a023a5474784890de92c063d184f117dd224eaa085e129c60f5a2edc89311b513262ed84c895ff035c5134afb88ea11a48a24af79116546a572caf716091aa604482fd05e6546c85d416d8de61aa40b64ad984ea09b403f830704c12b1e253868e91c316ec12d826c8e9f1d3c37846e390aa1f540f4422b8dc6532c115484791c22de44234abf957e2a6c2158c9e957f109c21a8a8894bf4504237914a92db2c44591843114492236031896c8e671ccc446497580c64b1247acabf11e9214e031885292cb51e452f48f38d8a52ea444c36b1111179e0fe89648567179c159487f848e23ca37bc24512e9131639784c48dd3084c9b344d78a22135a339c36f0ded001e0038650835f06bc374453b8a7619421edc3db10fe19ca518ca310a8e40ea208cc6918f6104463c4ac397923b5c5f9426f8b760f042d0826e957f0cbc61b495f92be304255bcc6b2a9a29342188bcc956b018c5cc8a5305962fca43fc43910fd2ace1db8aa69563018c59f82cb16992a9e1da8274954b02d45244aa381ae0ae475649e5949a2fac1698bc288cf00ac233847b24de007a4efc21d13bd192e5fb85ec85670acc7e1448f891e27943254a95952a2a662199552952b293421b8bea9527095c2ec48c58d6e2312548ce2304d92a3e2768d1e94eb063404449878776261a1f1d08307c63f02537cf351ea1295620e841f0e622952236c46d08f211ac8424a6d94da10dc2158cb494db2ad42148a9294cb0ef41374a63a06e434423990d894c311b48de8473210d11b684691c308da4722518d4f5034a28c21cecf9721a246541ce91be891b139c23f405d8396071402e41ff891a122c0ff423f81d608fc20f4a5f909a364c11f4a598ece4c8a52ac1f50a5d27464e88a9d08563282207c4e7081d14864498520948f2c8c51282d3160d28f6891912b08d644924e5c9cb0781136e9ec846d27ed0e165b984db070928c681d94f50a9e13321f6c48908c506360c683ec944f289c9969138944f4c847f083f11fc9288e1288094944302947c74a1fa0d632ac81b43ed87da2a3c2148a909283250433e945e81d7039c0754a1b8846039c3254a17a19e4f9a1fcc45f255e0fe48134a15a2aa0fa47f948c1801a230215fcb7716ca28dc15f8b6c8cdb1b74336438596e60e1226dc4db09e62dfa26ec4dd1929284e01a8fc8891f17842474a119f1e0b32507d20f1d0d17a62f4925e915f18c495845eba14e30421a5cfc713dd081e2f5834b040e22ba115c22b099d2836506832b063a31324c7cc41193125de4c78976941b30e41908c7c931f263c90f900290a708844294a0b95020cac5584a098eb23a5c35cc7590d71281e0518956940b43943d7911c91fb23f418e832b18ad280e2aa92b09177028c45d42998532411a500c12710e127fe592832b160d27f61fa91c108e2422a191cc4d064631f24fdc327065e30e22dac5b52451050e031814293f31dac06b8654928741ec4a149f78dfe07ea4fac9f514311fc63aa87f093eb343c52249f3969628bc2178b4493e30b1c83d429b80c60a6a4f7cacd06422b7a4f6c5cd04e50a6e82e904505363ec24eec9dd1ac527ae50c8a51064e29021e2c3c516be)) (q (ReplayFast.packedGroup 6 0x1b9c1fb91b300923bc40ec89a9210222a606188a893532dec37394d1237254fc18090cc8dcf26a41fd86e6935326a480c40c998c20322350c5651ac5156e1f986a08507156c14142078e5a081a4e7c767139d0146273805093ff18849ef42819502147c14049e1842e27824fece470103048c04048bf871623723d9c0450182072463088be898b1cfc262423f807a08fa26ec40113f9135e3a984d6871b0e3426e43c798c20f1a141c54f0505081e39c8206888313bc3ae81990da2110431b87b2939f1b746d8482b83ce20aa028c21d00a115fe2ba85e10b9a181a213c4270866273a1eec3f307e20f748da40818afe178c9b7809f295202044f9d34104e9276689f82fd215d26e68f5855104be0ba2401c08d24d515fe304857f06a64ec22bfc6090afe0d4c421457f844e49fa206c76302da256a1d9cf7d01fa44ea16ac57f1ba900168468005213e0b541f99074800b423400282d520ea0ecc4dc4005800a09d42c082d520ea0ecca548fc107d2181c2f0908285ab0eec16a83bd1ecd0b5616a905e87c755d40c642d5881a42741f18fc10092018c1d8907905aa200c82043e3815a0f8c4ec909f07661ee24ecc3fb21190ece4ec907507760ecc32849d98766427c1f9908c881b040484643b38b9a001413a83b329523f021d9c0051ece173482f80fb07650ee625389f48767417c06b806302464e849d68a5106562912002d05f142a21a43bd83bf213a276483a83b320f21634846808d13e641045be83b91f82001420689fe942b0efc84e89d920ea0ecc83c858d211a27cc8208cc520bd27661df909d13e6410401d83b7211a41e42c689d893ff277484149f384c601044f9864b07c6023472343e387c642324f9c26320be035c82582b927e2417c1319043054e018c1df909d213e18d43288b9493bb00f4a7549d98772417a4eac2ef006d26e61ee9245210526a61f791a88d4b09b41838e7a85071a94141495187fa27624a2c76b053924b676c8cc68e6f1cbc39b873f0b4d23de03188f71fd20a8c8a4490d821a042c4ea8a2304d91b560918b36867b4d6449642dd8daa0b7419e42e38bc20b8a09cc139085610d45e649099536490c53d42b3883a0acc20f4905a0ee11cc8ce48c3a30e464c2399072914b31846a148a1a952240243ecd4712011e9609187a48e3b1a6c676887d0e391ee62f088a08bbb1c441718da31b8e1774a7c85df8afa177c0fd46d994364f9a2efc5df0db1030e04581890306030a3bcc9511851187623d88c2890737c46b18dfd2966120ca7943b980c63664662427d80c6040445240378c3a03c43bc90bd223600dc8b183b922a2455c07f8ff3137a0fc41ee915d22aa07842f094d704f90ee630e911b22ae040448240378c3a03c43bc90bd22361ee48b08063121224348a9915701fe3c8c7f9803707c2419c8aa81d307712436484861d2236455c08083b31f01242648491508c3b18748a8890d1f020234043915707ea0f747f994eb22a924363bc87b9121701bc13a490987e6455a30ec61d120b0ef47c0461d8ef242f488d87b922c2018c16a861c8f73446c1df8f810f721de485e80630ae60ed48ab915302022712064c1890191159e2b389dc805b159c02c802c92071a8c4dc47b9877645423bcd53f22a21de47f980472952458c1fe83e722ba1a9c8aa4779815a54fc8a8840107fe28548b1915d0b0253523acca19063e290239dcedd0e2e22f238cc4b91e7518761d891528c1f1d7441545a7890207ec9f985a68bd717ac2edc32b06522bc22dbd335250108264ff82091289153607593468a4f2c8c5128aeb0f6a2c8227ac84d001e005c706876c874315342a293f3120505c639d817084771c642db810682e306740ed4161947a2bec52f4107925e1c6204bc251012a090c4d4402380460e845a5402380462d3c195823b1685008e2938023065a2d3c08386a327fe025a083c31f1681025e0b08b4b043a13d45a68171145e10e47bb885b10ee1e7442a87d510c20cb404b8b510ea624344848b3f1562185c083872482e355a4a43817089eb0cb45a780232769025e0b880970b9655a204bc4f50bb628bc0b08b4b121a24245a6875d2322215442d88610faa1e7443b831f16823b2c59f8ab10c2e50d4392832d012d176e0b08b5289eb20a40b8c3291685058625095688047008c0b084a7169d058601181610116128c4f98b4b168a28bc06a80d7044218743ac810480472aec1968b4f094e2d3c55d84a10045041e04b943480472d2c0838023169d041e5a580d7020e2d3430f862109ea2d145ad8b3e820f035c0b88a2f232210e442d81070f3a1d64a4441618816187c1d08b4b167a05840838a2f011605c455d4161969e0584517808b1576008e0118b4682c32d3c5a681610a4f129c55d43a1874212845a743a18946149a083c32d168a18ac59f80d301ae2aec2518b4b0bb62aec5a2862b167e034c30f8b4d01ae183c39f8221093e2d2446d872510b2215442d85a510821f543ce888f020e094402b802900e64d8c3c68b410ef60e849c147598eb2183c7008527168e236c42a87d50442035c307873f09ca0fbc11d90a916862d34192862116822cfca0293628c3b1e7442d88da80472cf401144f58246187c4f94023843a147c06b860f0ef22d34091861f0c3a28bc5a28b5109ea03543a985211c02008c33a8eb707d2) (q (ReplayFast.packedGroup 6 0x48c28a850f01ae2f340c9944f020507b624981ed010227f44b08ddd008a3d0a0f6d45b05a227fc0f682d1a8b6018c28a85130a1e2f34a158bdc83db4f6c1b141e38e5214440f181ed0e3e143c5f28aab05a2339222fc5150a26536a160c45f255e13ec6c9427d80b209f20a4c14908bd08de112808b029613d203ec84d010a01f41b74219922a246457582190652301a10cc2c1046e172c6118b8f05822464575823706aa2d5c09e82a914b6086405983511802065c0db87ad10ae12848c88c20846f0b043b78c270b92017c5ab8c2718460b043db823718411ede1548a5b26722e3a2e4c2a914b621e461087eb16ae17243db8c148b93187c16085c92759246625382c0913702c49c442c1984a226c6128919293a309416089198656301a160cc250582226e1968aea8583128c6108c230552296c8c8885b10ee215c4408439251a1da46138ec705822e3a373c3c326910e7e1cf8b2086e3037408b42b7804a117447642a9a6de226c154808b12320adc12b8924856f038415b86e706e12496194831d15f124660468e56922f0ca44a1890f80c62b521b8c0e1164e0dc415b42a991360dcc091879b121e0aa42508c208553048c61182a91135243e0458aeb11360cbc612489b81162c1c487889b065a309248ac063171d23d6132808d058a044a44dd48711e905563a8889a821f022c0aa803f008a043a487d38511e91e5e3cb8ccc91eb301c47a808b041123d647a84a118f123d65de849d024631ec2fc843301162c1c10e851f00c631d40af897508221c9c4e9945c91cb37f402c8ce891bf035c15d8eac9193008c10a82131489025604a8a148e6f025439b4155812a0552061c0950185017604a805c9177025445d45a7812a169a2eec0950bb9177e04a85de891f02542474245812a0912029c09500a5061604a8184916f02544a741ff812a07fa45ac095140122ce04a89f6913b025444e4207812a081a32dc0950cb5179604a85e4825702540954415812a1052458c095131922b604a89c28a070254281451b812a146a452c09512c51c0e04a8702898b02542624871812a255a401c09512311f2604a88de8f8702544924779812a2322399c0950e6507ee04a81fa8e97025445b4749812a22d23a3c09511611d0e04a88ac8e7b025443844af812a12ba334c0950cd11cd604a87c88d9302543a546bf812a2ab235dc0952415061e04a81868d43025435d4131812a04c2327c0952531145e04a85168a0b025428244d9812a1362240c0950901083604a820c8c730b4c21c907a85cf0bf40024017812a0b9c51986df002e120431189168bdb188c99e455b812a1afa286c39526ed0dc6046859e86df0254112890e86db04f42778b8d132603fc73342df801e0b7c2ac4307812a1aec183827286d7025448a43638102031a1adc55b23560f948e342b3a8ba17b415942a18c721a8212fc36306d2301a102c9db154a008a0bcc0952a4e0b6c12080470ca6037406f810b01c603840fa81fd0d8e34cc94582a10a861d2c102813305be097c1ad882921de0ddc1af872d03b234043c18bd317b62f545e58179175d0d6e06e832381160cfa16dc09501c20ebc12080470ca6049c06f820303fa4f240e982a10a860de466c9298840b486495240dd81c2018c102804705b60994a9383231a66042c06e83c084bf521c481835881bb097c06f80e301ba048c9739219091221fc2bc9107084e26aa191c09503ea07f478c874a85eb0bd44fd87c285eb0c8c59242db840a0a8608582a0840b081407085ed00c6261c46e42058676018c06e83ad040a15241f98253a16a0bec82e42058776042c13a41f791ea2b9458d409584a607dc04a8251040a2992129d53f03ed08161dd81f783ee08146a9850d18c2365417f95271ce1081612981f707ea39620fbc1f70b461cf439a874306d60814a828b14840b0b6ca6181f70b46081216dc73d0e6a1d0c1b582db10062c52102c36b06e220dc0458063012a0dbc1b6841b040a1b245c59399054e38d216dc1f70b4654120fbc35b05ea0b6c1b8836b03ee350c0568803123d07de16d835b0e7a1cd43a1836b04d22cc40fb8b1486db0dac1b8883700c602541b78305040a2e6a1adc2f51b2a0d6c9cc82ff1ce10d6e72582f11b290bd616d8c6105ea354c1ad8e6d0b9a094c1ff83e91cc6395438b88e486b7094c16d82f518c222ca17ac5cd18c2200c39e87350e860dac58a42db84a60b6c17a836d06b60ffc794436d85ea39a43a3873506da3824a6e864f06de0dc41b586c90ef2022c57a436d9e820bd47a38ef685eb0db47048dc30e923d049cc82f51d151d261b68e090602370a1b6ce6900c60254128836f06d609cca8786c9011e106a16dce6900c602541b683710e9235e474594c31c820a9c16d8b888a1b22942864a238cca52ba50ac57d0c0607ea4d8c4891a3526a635b8df0883f03ac20f49899fda03f489e48a981f6040480d45d189121742373c04728ed164602c85912a1917464d8801b0ba105760af815c8c1b46b48e783ef203901c602c80708533422c14c90368557185c155413993124bfc006800f0c1904be097812302710fae37389a907c20f9c8be83eb142a26a41f094d100923c1c8e68301211207544544a1b813e48aa1f5c9a907c20fac8e24a15942a26a41f383e122f928564d483e12a7e43524d4d1a916f6) (ReplayFast.packedGroup 6 0x4dbc05f80bd102e02f407181d32a7e022205ec0e3017e02f408a81d320aa093c47f411581be074c82a40df85fe44fa05ec31b0216037c07081fd017e038ca2c884d0ca60d5405e81150b8e09d42c08178817b035c9ac81230be602f405f808b07aa17a427e84c9056e04a43cd84a9116624fa08ac0d706360454085820303fa02fc42686530242074c49195270e261bfc137824c8243074c05f80e3240a022208ac31b01c20d4ca5a40e3844e4e1c9ac822726de0234097811700c603749ac822726de022c09183530e261c5c08a888b1a8e4bb410092f70cb6038c2134115844e52a43358114804f1c4c38683531116009c05494dd0b024fbc17c880b001e1cf2013d359031a009c2c0866b10160b84303402786a64d640c6941327622a5444587131202546c0e9899b004d02a642590af2a36204204cc731018602a2013c063052d00560138123026227742f08291015221341db86d90132069400a83a907a2108c0fa81db0d9e523c9d68358802b02a409883b70db202640d285e10246009c090899f13ba0b543058581052201dc1e183d7144200543a593ad26320a040ba89450caa1d340e18541144e040c16b89e70a52050c42a832f10422eea0e1c12f00c6289a0bac5e10c1616045484121933e555c09040998bc20a440548098824304841e940278bc20a44054802701334eb41b0402782620edc2f0860b0b020a446e380a903a2026468984b916564e841db808f1522009c4d08892826317843058291124102a62f0861f0c9218b40548a21026201dc30585811242035c401890103ae0e52098c5e10c3e497c16a8afe8243503c68984970fb60d72061c5e10c021c5c06180d70c3e18b492f800d25fe289a061c57f0ca9026624793e680ef15f403b409581ae27a441b4035a03218d480d40318dfa0252001c5770e6a1542000c001076a000c22d40018006116c0988099006212cc26383b109be000401a8499024211a427f80c30116060c0c483c6806b00d451182fb09fd000626381310762137c04c84b3000200d40ba84990912288c231836482eb048427f82ef03a904c626a8003076e116a090c4712ae60dea08dc129008a022c545843b0386072448d865302ea0832061c565005e0e443fc88310062144428989bd1cbe114c08d8da8813300d4a938030800704840018031006a137c24c80990a8a15f425583e709360ff4a6b84c08133000c24c812109be02644268031006a07b426081ff0956030c09841ff909a17720f6c08d00620f944ee849a818707640184099806a000c24c86650242137c1cb803109aa0f0422f86c5100e532c409809909560f9c24d83fd0142130425c80c31bed026601a87050dfa1a842bf86f70936026425a40038242000c26f4121806a53440184003800611a423881ff03da04820ffc4ff03ab00c425b86590981000e00187f90ef60752001c5110a2607b42298451000614d41c841ed906620140ead4d903da0efc2634139aa7a162c4178353158d00c62568031006a1004255813907d20b8c24d413980620e2c19e412d816e008a018c13909be12b427f8031006a1454a5584d52a7e0ec425983bb08b6131c096880d11ca1f1c05b8d86827300d497e84de825b536422f8d368243197c09084588187122c38385e4806b07fc24984ad06c600d409684990186137c23d84ff008a4802061c49303fe12b41b1953f09660c0427f81d503fe12b401a83630092124c09684990186488a096c46f08e6137c27f804903aa36f201ac36303fe12b4249803509be012409684991dfa20d44098a1b03b212d404c8d3b093504b61b181ff095a00d426f80490a2a1444289850f02724bfc2a5812d193e330c65e845d0a9904b601a84df06c607fc25685150a2604b424b8c9a825b484424b8149255e0b0425d812d046a1afa01ac363092600d425581ff095a0ffc25983e70602126c27f82f70142559c25b808b10bd0ffe0ff84ad06c600d41ff84aa82630f9c24d80a112ca042c086813100f10ffe02383e70d4e126a1b1c035095613041b183fd09bd0d8e2498363098211ac24983bb098e11e41ff849888f3144c77e8833077a201426a83b12966116a235c49308d611d423c849909be13fc1ffd3070a8e40ec24f85ac83ff00d40ff84aa85a304a443541ff8802137c1dd83bd2a7e131c26a84b30762078c2c4845a83c70a8c6c340358926078c27084df095a00d42ce849907d2126c2f083ff098e07fc27f82d108ea130425c8d830ba20f4c1ec926911150ffe9a082910b661d9429f86490cd107fe01a859d09320fa424d861d08f61fe43bd82d1098e0efc1da81fe85a300d4168845b0ba20ffc26044e1892654e41b1c4ff060254fc259433d895a13041ff84de85a3007c91394d883ff116c0f6c45f09a9078e270833d05a217840f18b6329c253ec24981ed0c124bb428780630326137c4418bd50be608cc4458609021e11ec23783631b2e36e438580d703fe22c219ed2ed0936137c0f1808b09260cf423a846f08f6130424c922309fd0cf60f684b50132203c3fc88150f02124c0f1808b1dfa12641f284c12446187427f41e385a207b40f18609067a53ec0c980c706aa3ab219ec063018e1444287833c86c711d423d8dbe83c70b4430480c726b2078c51a94eb008a011c48042d189c20b443b880d727110b4627081ed00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x549ca68808d04ea1b14058804882df04540b794ab022505be38a871307bd05b638a871310a104563898114802f1c4c08a94bf06a2022c384866705d2003c127824715ea1a2435e86c5002e09c20a1c71507bd045638a811501da0f7a09ccac906562b0208ac667022a04e41754115822a04e60078816822b54fc1a080ed0e2a000c08a80d7214204e42539521292641747d8840320b104e633385830d21045633382e90b061c5438486ff048e1d141d0894681db000c06340e78532287a062d0d705f6422a05ec84d0c05009e15280ed0c45000e01387130005000600094a2813700040f7409980021e1a042c00110cd01f6000886480bb0004431403d8e121bfc2404003807a073c001835500ba0cfc042802680bb00f4013884d00ba161438486ff0b4d0176031807d022a00f4001802706aa0d4c04c801b01364a8c51a87090dfe319c39a805d03f64fcc34882890b06438c05f82f4813700340318027214223c4050881712a2152204cc03d004e02f404c90a10e121bfc02e8e2704e902661a9803d004e0a3436d81fb27e501f601394bd017a000c01e8355013201f475688e1109a0cfc34487370a2d026600188c1004e52f401e83530e121bfc0e981cb00ba428413a826d23ee13644c1407d822a009ca5e807c810b00f4459407d930e012201ec115007a0eec06b8048807b009c03e952704ea0ef413a807d007a02f406b809880fb035c03e8275022a039a03ec115004e1614a5e87390e621cfc001884d06aa0d4c67d950f049e0c1c139800b001e54cc18b864f0c4a103457a400380fa071c0e980270dfe1c24a938225017a213404d8481010a22b446986bb018a027c0508d0b0bde1a942ca8002818b1bfc38484810e6a155401e88b30b7209d204dc07d03a602f409c80858136235404280c4827301f40e3802706a6549c11280bd109a0d549ac88d30272426c310825b0c561894710818d0de60ceca14413991a6200c0c2407d822a009c09c94bd00f904e608a807d004e0d4c11287090dfe071409c90a102860174567838f0302167a0a1c26d04ea47dc0c34139804e1bfc38481390e7e01740b84139838a009c37f8709029a04e4112884d06aa4dfc240818b04ea06142bb862502da50a208ac715004d0176282889c8093012489e8b2f22910126024912107ee4492024c3f312d1009e01381d7004e1c5c05e804906aa0174756802703b22404a9f894881332374a75894880bb104c013c049109a009c02e811501321d942e585cd04da09d4030851d116e02c4480409980ba009c05e804906aa026208ad2c700ba009c05e804906aa2134360814301333ab4480405d804e0124426835500ba02640e88af500fa2bd494581cd038e150c364808f1a290266024802700ba0d54386870129524fbc9f8807d00160c1c13080d915e9017602480bd109a0d5402e953f06a6026475680d7116d026601392f700ba1604024884d06aa52a49f7807d19f6002c007870d01320bac2a9831904ca0a741044099a5ee1244104405d804e012405e884d06aa4b1c36081d12a7e0d4c0a18ead25ee0174945854701324dfc104409985d605bc1048bf92561017697b807d0411009e02e802703a602f4024835501323ab49ac818d227a44e42018fe480bb017401381d3017a01241aa80991d5a039e1de885080bb009c0e581c503a602f4024835501323ab402e811501ce061446988c080bb009c1a981d3258e02f4024835501323ab402e804d10a101760e581c502e64f2402e80a9030905ce2a185471a2a546c2ac86c8815321fc2ac402780920264054870d038a072c38094dd02ea09b43e48903004e1de442693590d5a0c4410680e70c6212a202ec1cb038a01740b9818482eb074c02480bd06aa026475692452a723dc2054c35326b2026405e804906aa3ab40c6888b29ba02a204ccb050b964d6405886c10132187c300930703a6070c4d24171831609d2051d4dd04e901260d28353039205d442680a30d82012415c82bb04b2080c072808f115d01260ba8353039208949518a35033a05c42a98049046e1192024c1c9109a05d41a980a303a2067403e822502e20a140ea804906aa1e0c5064049909a01240478a02833b07140a5814d088621c2051c0a3033a072431281db29ba07140a5814d0886061c4f941db82ea07240f6807d844a076c67d81fd00fa4afa0f6c0d7114106760e4822502ea02f44268985057609640fe820301ca068445781db010a0daa051c1c9044a05d42f18843014606740ed818729ba27ca0eac1c9044a05d40b593171d7a22ec96383532a9d07260ba81c90e7e1b04310862506a6075498b8b3904ae05c457b831483ab07241aa8af50b9e54020e4c17503aa07240f68383245107b60ea81c906a6172c4269359130a096c28d84a883ab05d49ff8257258e0d4c4c241d18ec608ea0e4c17503920744083c7630b9e041a0e8c35515e907261aa8af5114a1c0438685f106a605d405e835526b2173cab0869d282655040c683f9039211b40e995390599072614091d5122e10420d2c765271505d6387871703b20d4c27e922d282614f40ba953f24b105d605e935903ae29d2013c701017a0d543868b15004d050e38185b50d3d04c689583f3227d04a60eb83de824305341b740a38146553a08ad53f10a1038e0b5836e817f136c4dd93d8817b) (ReplayFast.packedGroup 6 0x18c40a5814d01c603ac05280190d1e03f46588c93185607a43aa87d50fde0a0207ec32b181a31b407e83ef1f2903f607d80fd07de170211ec6830bf60cac66440198d1e128c00c80db0d06270206dd01307c2407200cc68f034204dc251808b02f60f5c1ee83e50d060c9c80390291eae3f74111949f06fa16342b08075047a2a1452b82c30f1e1ad431a801901b50f9654f832b14f50f76347813704420c9c10c83dd0dde4c1443087f5050219f463e43dd89d6075c81243278d06139c80983e708fd0c760e9818b00061a3c251808b1a62283447e831d00ca075c193431d931e0c741958c5a864f1a0c2074121893e074c0c1814b029a2134035812125cd074e0c581a104e5048607581208343000c1dd85c70b9a075c0e9832682d321340b481a087af1d844a943d5804a09642de42f5879e0bd2032c08b00c90d6e1ee835a87a721342f643d18ac626a216fc01b05bd0b6e16d93d6879f025441b42838a8e0a0a1e3c36314590f1612189b88753085c220406d801601b2029c7c300a508ae3e5822a8207018c08143a18742062c09943a18316054a154c78305510e7617982ff20610e56002803785e200da1c7c84d0afa371c30585df1a690e0e5288321148106f6429889503ce06f442b437b89d62ba21b8c37102250dbe38a8a5886d74054868839d054647021b2c35902ab000c1ab410d8bea055203cc10d048e01e21b1c12303fd0d7638b8a58868b53bc194832b16750c9e1ef94c5059909c6564832916d5043e10088a3216d004601f80450226043c01f804b04ea09ac2e680111d5a095c17b85cd0946173c17a83271831043e49b810f007e012c13a85cd126e00448ea85cf0cfe3062087c03f009609ac13a85cd0b4600440318ead03a2095c17b85cf076a3064a2e8699064e2adc50482f5029a2322008c045009a0044a4e814d274e4a343b486090689004606b8063009600fc022837704ea09ac2d185cd0022095c087936f04e10d1628583de84e30cf41968270821f1dbc67e8745068a22d2008c03f009609d4135859701ae0044006800b04c20d4c92d81f5021e0aea1a9c06306950cf60318b12867716cc48e4033867600ec0198ff88677284c85f431b9a0202ec4764319909a107a18ac08d0319030e2f0860b0c0e1c3406141f78d461a320dac1b503ee10b444b43118b02105422b8713289a07ea187c123290e2fc20e4d49303910be6426800d1a161db217bc06305d2290217ac06324e22b720e8c06313c906062f3837881c30eec92c40978c6a3d9204ac0d713d2025c0458063012a20a420d409781ae2c9c12d884d012a06044f485cf012e000ca4381d100c6022c96694930ba61b5204bc6890e6e025a04ac08d24c60254031808b01ae27a420d4095a90e03849b9808b00c62b6c0918add08660252087c1ed2876156a070c0e1021e0a9415480d713d206040468e5726e6018c4758023027e521c28590970b9e425431a86d485d71d6c3ab8bc485d32e6c1698ba685cf291421b8bc485c7194454a42e180c62b0a16ace2d1dc50b260318040858316344df429d8cce005c34940f58b06519206fc6c50e2a4bea020c29d13b2010416080f52276037c2f886c71291037e06f905529ba44f2160c0df0b0e415206fc0df053b0b0482a92fd053a23cc333911705de52f4857429da242010414e913a85830b2436294bb0cce0b02164c04122760b24890829d81ea0a72164d53f11fd01061de82c920aa0efc890804105390b261de9121077e0b2489f94bd05390b2617982c9222d0a764d6829d03a60a7413a89ad03162434286429d84ea0e2c4d6818b259a289a099c003000e182207ac0f50b460f04890813320aa52f489f846f226e0fb488b82f3227d04ce2d183c1224211ec238913f226e26c409982c081eb03d482a82c105fe44fc333801729f903d67bd912106f61fec3bf87fd10e603d4a5e913e81eb012c35b853905e60a7488b80f522710b2617f9055058f049c69042c185e2445a020c041049e037a14ec6ef27de44f2096c0b502590a662e78902852f0f044e594e685231d74982931d0c7d04ae04687a5074a2f4204ac08b02462b7456893af10c21fd40958003004602549a1412b81162b4458692c1012b0c7404a8acc821718243518503120501e603c810b0255071e34781c6851b0a3459182c9160d044600b8110851b0aa45234289920e2a3416988b8850b128c6634281858e507a138cadd14322b2c3928ada84df1ee47d0841c84770ef411d424d8602473a11dc3bb12f908de0bc81168387070c20d83c5112e0f3c0da420185fa27520ffc0030c1105460a88b19085628a20f7ca7908522a0a0f6c5330ab5076e7db906b0802422a0eac9210c0d073e07686088397127c49541c982a600120e3c683000905663b8884d02b21942003c0070fd617340018651067e018c0e4953f0b0237540e341c9867e19440318015130e071e269950b03bd001e001936d1b4621342e680068387257c57194cc834b223c12889a680631b342ff86010a9e00c44ad419da25219bc88f418788c6176491c418181024cf2087c08b02a6089c087417597d641ec5e2417387fa0fcc869416f9152262208ac2fb05cd03261ad8b3280cb060c0c484af109a03243d980650c6103e607c8dae802f005c0b79527022a00f41878a90822b1c5408a871302de)) (q (ReplayFast.packedGroup 6 0x162a111d01d12f23f2210dca170599071e37581c6829f27844ef814e842312941ed420f82464dc455f41c985aa0722100c5cd0b9e115a0f4c585136d06761478951033906f627781bc83bf06cc1f541d5816202720e9ce95045614020e2c0df03be0eec0e283bf03aa268c1da809d0e7e1f5c02081d311b225241e484b9092a173c25441e58d8a4a1a0eac3bb03a906d621b8a2a81bf0eec06f8b350091037e0f483bf022601041dd808111b2497c0f285e90ab6154c1da80df0226010404088d9041e04bc0da80dd004106d60458123040206d2107c04111b2044c93684b90116048c295852d1afa0dc44aa91070755080604589a083d30eec0f4922511a2213419d85e10e76134a0f4c041077623644a4925f03c249b42a985cd031a13e43cf89b313a1077e1dd808b03ab07140e98edd1291074e2e69224838b01242bf81de837309a404683b702aa06e41bb818d05c60acc18489dd031d06e68e68041036718d40d7c06301fd05560aa90e1011a098c87c83bd077e0edc8c991db239e468c8a7863b07ea0a8481582a712c2444a0aac249229e018c1de829f2326141c3e0877f077e476c1db91cf1d32468a095c56d1f250206091888702aa048c422812b125e222c30487170ec655840d785e112ce1514481811f011a020441483d304ea5374a9f87830f363dc41e38272835f0234091815503a904ae09186091052222c38b8a59011612a40aa812b035e06860d08838835f048c304882901160d8c19f815300c626aa0d0c69b043604bc197871c82ab4dbc45e815506a21c5c38981a1035e02340408123248a4bb49a4878b29be19c43c182a9054a1e6c4804155917a055441488bc835f52a49b741a1a6de022c6a34183824e54840bac01302ad05a609084a102d104860b4817517ae13cc5f58121290e060a0cfd26725b5060e5f5817517ae13cc0328add027e08440d980ff149e2a54096852310ae216c3d6879d037105a6032816882eb008c0ba8bf103061eac5e241838046000c5f9818309e22f5a0c1c17517e203fc960869482eb01948fc414b843a4c14933887482432f1407f92c080cb052c032808b1531019625180ff02ea2f5c032802309462fac1a78355176a4c3c5f940658116293c07f84a317d604840328bf28243022c527821317ae2fac274852310ae1eb409092850b5104860ba80ff81fe2fac1bb8bc5024249e20a5c4a317d5048634a80ff97ae139409086b102960c3c92d86b30f56293c1078add004612745ef815f01fe03ec080939b16a903fe09f842502fe03fc3d3414d9ec603ec7de414b8242129c5e2832915b904865f88121172a052c5e2814d02d347e45f8414d97ae1394045808f045e4a34527849f0e5e1da411080d317be2fcc29286970cf63dcc42a92cf0e461b4436987d50b462f9c5da8f9b04ea0944156832104ee2e9c9ae87da82970dcc756832f079d04865f8832b178a3b2c1908ba6821b0804a3940e381c6182207ec0c70599038e13780e281d70e5417e839c81c71c5c20e80d703bd036e10980b50219029633c868129d9021606780d10ef901963a9882b2891006611d83c08027052c0a682250026110c3a340138032052c009834f034205c49e485471abd006611281c50316068403293c90a860062032c1a102e1006636482728027129c251800300ca300c090818302d2074c128814b029a022c426801303d200645438c131882097407180eb18e6394c30c88550faa223c0318bc880330cac032401380ca127c33e808506560064251800300ca300c090818302d2004c0e9814b029a21346068c830d2e23f412e80e3033e18c412280eb014a31b430c80db112252446458a0f241e1bd423185530a8e0b3a06dcc0d06d2017400086d118be322c04891eb035d0216032867d0116128c00181d3002604840c18169093e300c19580fd09ce088c53e86971a62022c52b836902960534426825d01c6067c318824501d6029453c861901b61bc4440808481b71b2c36886d314fe036c53842238026019424f832b01fa139c33e8221072503f6251800300ca300c090818302d2074c0a5814d0116213412f821918ea29ec506869704420974071819f0c62091407580a5115631a446d861910aa017426b80010d9631dc62e80db8dea47ac048406583160684051818b0242004c0e980030d1e01940d0814b029a128c112808b109a05ec3a380eb28c6473c8e5901b1f3a466c2b185fc8033128c664832b18f1004e0e980030d1e052c0a684a30116213418e825704ba019431880e301d6029400c80fd03d20f5c00980db19722ae464c8c33085e370206dc67f01b507a664a832b19e1004e00c808b109a052c0a6831d03a6097407180eb04ae094400184a307ae004c65c8ab9193230cc3718e528027022c00181d3063a21340a5814d04ba038c00c84a307ae03f431880a502d604dc195867f150e127c110840108fe13441c68a31002503f6668832b18fd0066045884d03a60c7412e8631029a038c052814b01d6062c122806504ae094409080030d1e04dc251801901fa0f5c0f4823d0802088c246828118f9088e111822115090a0610c8a9f194627c211ec6830dde3b1c54f882518f907a633e884d04ba18c40a680e3014a01942f883fb0c1903f6251823d0116282c001818b0242074c128831d04ae019412e8245109a) (q (ReplayFast.packedGroup 6 0x9b4043849d026e03e49f8853681f34474893825104da046c122863301f202cc182911508c6093c8834245a7e244a208ec3c1023a4394131812a823b0f0412284a70782098c031808d0236097c08e863b05f6431208ec8b90f562bf412b811c84bf001ca494245810e046c13690ed0c7606bc9f7853682570bec85640f18ae204aa054c011015101f634c807c818b03c486989c5232d01d608d8081018a15ac078807502fa0ed481b89c520ed01d607880750fbe1e5481b90d910021872080c101073d08ae2ae87230b5d082e5e4832915c10806816864083cb1d7c1758bc683bb00d4020410da5fa01340c1953f02190756115882e83a716542c988a527e905de3c592610309046e0ee81d522fe020402081dd03a608041318f8503aa45fc2c081e50082035c0ee81772742074c031811b1d5a095c1dc411b82ee01040e9820104c607740ea917f00c61acc08d8a1882ef01040ee81d522fe45f403181770102082c5288457070d082e0ee81d522fe01040e9820104c63e142c081e581f64a2c7fc4177808207940ee80d7275a05dc32a411ba9ba046a100c20b03ba07548bf83a104e907960e9804101ae079410093b5000e004c11282450246018c131855f1f0a501c7fc80fb11f1091610080070026082e83582fb217d080600181dd03aa18248bf41e5800607740ea917f0fd61eac20c931b069e460417f81e50d5107be56587b5143107760e98265217e011417e918083a707740e98e2283bb0754498917e83a71734134857b03ba074ca60917e83cb537483541dd9f0a15ec875804101ae441415c82a7251601040318ff926de082a0e9c1d504ca17c436381d283ab17c4020917d0ca206ca0e9c64b24b106f621593e4836b06d41a241b781a60b2c38d41a585fe0bcc8264189aa7e261a0bfd1cd237e11cc844415f920a465209ec333057104e609c832d04e104060a08aae80db1c84504404583ca01b42e68045077604041008f2707bd0406022815f008a0eec10083df02020ed4a2e818d027a0322080c3b507761b142bb820103ca0f7c080813d02fe532c3458d350cc6492c26581f103fa5564297417f820208041dd81e507be125c02293590ece364c2978d1b03e223cc0418910827b497c2a988f28203173402281e5076a295436283bb0402032453684a302a20efc09e8377038a040419781ee82bf247c0e24045808a0dbc036c6c50d1d01161df8113076a1b1402281d503890116362857702fe15dc36283bb077e02040af85bb0246022c0d081890192195c427925f24da155c022806d22f606941468048834b022c27984e51a6a000c562406d81020efc0ca806d210e0ff48454195a3e23e72036c3bb01020324050808b01e20efc03a878d0f2a481c400819505f605cc1328047095201b415b4195876a466c8e3910f08ee264486b8265038a164487a418982fe0324427925f24da155c022893b02360ff44738f9c82373e140be906a808b022c254804502360c6a0bfc17f0e2a074a0bfd3f324bd057e1df926301021b142bb802126de1f5c3c5823324aa04440bc872f062e06120aec1530312136209ecf910796244a079c84d0b621412073c6610079026e0388c790652129c590407180e212841b986b3160e1eac0a780b3093a026c073919110aa1f541b98b0701e60c7c5b040e78d6612843d58373160e053c038849d0136054c09e80e681e73b2c4d3821904a2185c165888e81cf02cc21c8373160e039c10c8ecb02ba464442c885710b61ea43d6879d02fe06540af81e701e606da0cac06301f60ad40db8197037a0d445ed415f816a20f2073c4390eba0dcc58386b106d2185c16580d3103e1f6443d888f2502039c321882d0bae15842c7815f1c3e1b940ca819704fe16ac3bf87d082bf0c7c62340e782be0b2c30b888f2502094413b8819002e199c073829c82bf173c32340e79032171432381e90f42160c073409b86e62c1c059831f18923b2c10c892d0c2e06945ba8373160e0c7c6248ecb0432034c1b486a3197a057c3ec809b032e06646318cc305be173c3238d1b165a523a0dec31f186901c605986b10d6612841b98b070f56053c54d8a37037a2a844838071093a2a5a038c4ef06e62c1c0af899310b2215c3d488410f5a2204524817f037e07746f780630bee00a439087230d020a440388484837b0d44359824504323b2c0de42458f561acc1528a7302a6241c524806304f206f467e9045002e0a1c48041bd86e62c1c18f8a66816709bc25080b318f609bc19482a081670a3c12f8b77048a2a740b480b300c6031c7d8825f037a333c0a9825f16ee091414280c705010a3e137828f0543129c591428f84be557a137c2a90dd60a8415481bd04de4e9c63d41bd84be2ddc0b48245153a331c14781bc85530aa466742ad89da1482154cccd05520cac63d42a98ed24a341968b228543097c3cb868f02a622e4002425f84be0a84591426f8656333212fc26f04bd0a86150826f18f50a862518cc70006333c1228a9d283a1fb2147c24512de2a72142c4d10946331c142819706a23192142c245153a10d40b480b31bbd0a06142816900c6091454e80b523b909be1378bd683831d4c27581c084df018c00184bd0c12000c114925b0f2e1a3c8a7424581162c8c122825f865231ea122c08b16460cb4a438ccc847b004c958422b8026) (ReplayFast.packedGroup 6 0x520455a826109de191c226833d065a07ba017c0ed004b023403d80250226000c023802f11ea54fc04282c4805f0234089807b0006022c4aa808d022601ec414800306ae0b14945953f11ea02040bc878b0fae083411a8047004a090404a83af00a6027c1cd83d5005e04d204ac6df0a8e000c0468e290225009603d8829011a1e2c040811302f21f5c1068235008e549c03d8021048223d49458d33058a0d94481854504ae097436f8d8f046200940508075066a02c446c4085a6560a5a03dc08d022602040bc807b011a233a03dc081011a08cc11b936e80eb008404581230341019e4928b07063e30e2017c08d011612744a54021811a044c03d808502fa00bc06f80210102022c9bc87dc8043008402088e3008a021403180df01420eb403a402f8042037c08d804111c6018c0408085005e434c2b98ab3018900be08d806708ea0ff40174067823632ac0b990d680430234089804711ea090403d80df00ce0234045878b0fae0104139873300c6025404083c129ce02140be85d305b6008433983232522124203dc07b008102260ed847b0c9901ee04683cf02261f5c040823321de521c010807b095e1cbc0bc88e302ee171c05483170222022206fc3bb11c60434033808d022601040408ae70ba605f41e781790041028e1bb8322810f048c1ae8608810b0234040808500ce01041dd8ae6810b0b2408d808d0102019c045804102262b9c2e7833f032a20a494381d90391019e09182c902d1014e41d9204809b018c22a4033997e11bc23d9084805f01148e7402d8b9a00d200fc02d203a007c0228034805b19d4017401f803e3f2401680a2805f007c077402d809a0e2c016860913c61c44166402d859205a401683bf03b900b6164804520323d4400f8fc9006600b48028ab3003f007c0178035800e1942017c035008200bc00f8113203206cc80d8053067a0c44a894053803e00bc80c80410366406c139803501ae01341c583c10226018c12b80671832106ca89849f00a61822033c01f005e406402081b3203609cc12b804d07160f042d08581010a127c94680670e1a550a042c04106a600d6017804d0716007c02083c10226018c01984a7093a12844fc8a1902420b2c01a8acb0b0209cc12d892700cd00be1db8041011e018c026801f00660e2c01d8adf2a1e544a00fc269008a407400f8fb7009a3d442338084803f007c0268045203a11d480b838b05a21caa00fc265009a0efc7a8802f00663f4c02b8c1f077e0134022901d1ea200bc00f4033865a00ca042c3b5200900ce06f804520320214026803304c63f4c2c7929f10d2481c1db9005063e1eba019c2c901be02147e4804d008a40642b2838b0066092c3e0877f2962021a06fc085077e4064026901d010a028c7e482631fa62314179886d1fe21ffc30e82c71f6d021e1db9004810b05ec7a8817d1f6e4b34026838b02a601dc1ef404d9ff2013404292fd1ff102167db808505f63f22042d53f1ff10136026953f1f9101361248ff9010a2c2c0268182810b09241114077800e07fa021c0070c1100c605a81bc802b051409d8084800f001c2df8042800f00c40018da3002a001c05e808701be010e0c4803100860f0404781328063048c063804301f2192430d80d7006206241e083a100ee042c0ac85811201042e00a8b008063062407c86490062010c1e0808f021500c642680311271042e003804301f219241e083a10e62083c06b84a90216368c389910728de4bda085c007008603e432483c107421cc410780d7109a14ec37d899681f3001c9c48765024600549da93df28c61734043838f0a16211c2b4408780c64f7c09740158086187c68685cd0caa1d9400a4079816a04e2003c08700f2173402080d713f2226c04793df0eca001c28540ef9f92028e17e901c810f01e4043808f000d021e03c83bd0b9a048c02089f911361d9400a80fc80f301e42e6953f04e901e62e683c10087010c0438ab30b02157ca8493ef2a7e27b4005800d001e16842bc80791b463e3c5818a1080870edc05180430ed61dc41d283b5010e248430585e10336235425440a3876a028a043c76526e2021c1db89ec810f0ec409189290006031c38b821a80f31ce4396938880c300ec18a804080770f0401d82631262129c1e089f900c603fc046807900c2174a03cc06329261eac17a814123a901869eb812902a500ee1e089f901f2023403180610d6203fc01d8e610a0e1f043bf8079080206cc0ef89dd203101e68cd94b1239500ee06b83c113f203e4426806300c21ac41d0826d007601e486590d5296221b43ff811f118e177c86c407981ae0f044fc807f011a213403083010c12047c08580030bbe098406389af28ba550201dd089206e41dc01d82c080d30fcc7c383f1097e43740f0903e80c3129c08e8069129201849f883c080d304740309127023601a431994a9225101a608e911d00c20f0413190e5224e046c358853110d21dec9038f1d140a447c18280a1222a01e49eb808680c309d408e9127223a04ac82790ad035e046c1368061011a0e84894863308963f840b4854900d2281c15980ee835f04740038153010f021c827411d823a035c9da411d823603e625083c1011a018c06b8ab7084651740fa925b1d59021e08e82510782129c136808700c6097c0d793f118a1021e1e0811d04a2)))) (q (q (ReplayFast.packedGroup 6 0x99c0fe820311aa08f4008835f0b160d32032c5cd014e018c03286b303be4a3439780e102d60c5c0728127002205d2070c06301d1027e05386b300c61734032809f1afe03840ef80e983b60c841658b8681c3038404f8341008a035c075808f04ca059a070c0a7013e35fc1a3822f031623bc438828b055e061204fc0a7143a027c009835e813f4a8c0538377004a03a4047826511aa34a404f80e081d3029c072804505ca03aa072d28d0e5e11341339362814f018c2e6806501ae047c07281b9032a0af413b81dd04a2099c1328259008a029c95f80e9254603ac16c9239040e133c2ad81130d320c940628bad17824da43f387e90fc22174185919102ca4f045e140e981ca173406b819500c60724a1440a78022004c43880a7024a04740d381b081cb173408f81fd040603a4072808f11aa08f4008887f11de09ac12b818080fb0d9c03e4101842e084c06e40ff8872349441e40fd80861c5c380802526b2001c4458189092e2ca407e40b9867e501ca14408586ee009203bc4391a7101d658b8042804b010c07f800300ee008438b802500ea021427480b91fd102160108077035e477203ac0250e2e000c010800700ee01d409c804080eb001c2728fe9025a01d42198040804b000c03b8007010a00945c084370081021638b80030042001c44580ff00ee02e47f483850dba0404253849f204e278c92288e90109040638b8003004201dc389818914d6054c08081af1f6103fe03b800702f20102048c8a703ce148203bc00700c603fc08881cb00ee0b4c16580430006008c048843909d2524c001871702a6421a048cbc317262b6c765807b863e2e9203bc1cb01ae018c0038077077e0edca5b803b095207dc54986ad0d0a047c444804280ef018c06e81cb018e087400380ff0eba044406b8dbb00ee008c09f84e9191a215c3d680910256175403d412b8dba36ec386871703760c1c0c8812b09961784334851881230444003806301fe03743ae81cb018e01dc0118c8d10ae22042f886052a86037c2f08999015a083403d80910dc2118c465849d01810836088800700c603fc06e81cb018e04fc1d441cb811e001c106811f0396083c2dd825b04e5083e00180071116001c08f8dbb0dee1be40fe88d50022162c1bc41cb811e36ec253800727ea106430295430eee1d2498b81ca841b4a343b480428223001c03180ff022203b403882cb17b208647658321173d07fe2e981ff20b505be03785f50c7a05bc2d18018840b49646fb83de83ff271c020408597063322033c84d00cd007600e808483ef00744f540e7909a039a034c01d00d106d600e81b483df21344e4414f803a053a04dc01d013507b600e8210839f00740e74071803a01c207ec01d01f9078600e948083a300740e841df803a0cf20eec01d05ed076e00e838283b3007417341cd803a0b820e4c84d03d9070e00e896c837b007414441b9803a237a0a8c01d02a106be00e8204834f21340d341ab803a24220d4c01d13ad068600e93d6833b00744ee419b803a1d62081c01d0205065600e8aa8831b00745344183803a0b5a0bcc01d152905de00e8ab482e700745364159803a0afa0a2c84d047d04ee4268292827300744da4135803a0632099c84d128d04be00e899c825721342664129803a53aa091c01d120d0486426865c823f0074756411d909a06a208bc01d1c19044e00e8c18822300748ea410d803a28aa085c84d087903e600e8edc81df007451240ed803a292206fc01d14a5037600e8a4c818f007450c40c5803a2912060c01d14a102c600e8a40815b007452140a9803a29da051c01d147d028600e8a5c813b00745444095803a28da046c01d1541022e00e8a9e810f007453d4081803a29ca03dc01d149501d600e8a3a804b007451c4021818e0076012808d26de020400c802100ea011400e85c7013a10f41e4945d010e028403d808b024612a41418389038502060468aa680eb021c050807b00e90086113808100f600840468094803b0284046808b0486007412390df0b9e028c1d687e506260bb2051c08d21be0904022824701d5021e0468086814301ec010808d046620a402180958fae1e2c1b886bf025d021e2e7802504e901ee9b7808d010e08d408b80dd0942028a033c76b0841016e182805b04a9014e01280c6805f0094076802f04c64a2c2a294a90abe011ca93802500ce01ec02981b9285a04f4042cab50cfa0cf2029c02f00ce01ec06b806304c6157c023802515463ab4a148053285e16f203dc2632516151c2a286c70abe011ca938025125e02144b08aa280cf00bc131928b0a8e1514a9f86c7004a4f5c2af80472a4e01ec4979501010a542c25392f70942010403383e303ed02163d589a7285a1aac060407b808200bca9f94a900f60764024407b84c64a2c2a394a90abe011ca93802506c2030449e835f03720ddc4a095750e7e1cc439c8c1b035500be01280c704820094a9380470abe4f5ca5486c72a7e4a2c2a1802f00f6076404280a103390216012862680f70b147b680ad00c601ec0e681d90ef2021450180951d5a0bd412b831f05d227d204ac0630f560ddc1a7805f0e5e0d2c031855904ae488419e8783065a23ac293408581ae018c07f82f9014212bc55a8261132a0c341bb81df1316520203dc0d700c603fc0568361018251e401183771a16) (q (ReplayFast.packedGroup 6 0xb43618007008a543c1278359001a0d840d1803984e616140f487f729fa04ec1cd8734805b00b4253800a805b062401686b300c600ac01c8066805b018c015804b2a7e12842538039016617dc046802d18fd012e8508063005654940c4888d0802212201fc3bf009d00e603185f1009a018c0258039007e0754087404b80c6012c03a40398be2018c446803908023f12026d2f7220e013438c815a818725ac23d888c80eb4b34a56816080a7002c0214047805617e405940278312252200bc3a1008e01d2005c063004e04dc00b80530312002a029c0270006030c03185f90055005e03180172a7e549c0b64017804e018c17882fb002e42aa013c0e900c6014c0138053000e53dc02980632a4e3ec4a9f822c80a7018c48080372a7e0694029800b00e60a6a074c00302a5014e001806300a621f46a38027802e009a02bc0570555039e0c4885080eb03ac03680e7031201d2073c02506ee018c05380d904e6095c5d040618bea00aa016c02d00c100c6016803081c700b40da40b3805a02ca070c02d02d1036601680e8819700b40ec40c3805a22e205fc02d02a102f60168172817700b409a40a7805a047a04ec02d0b35026e0168118812b00b45774093805a30ba048c2a3047216342b081e30ace34ac3df40878c6600aa007cecb0695002e4808087006e00942c080fd034a0ddc03993ef06ca064ca84800b001e0244498408780d200bc1328093010e00ac012837704ca09a406c84a30411021e04380368127061c883408785fe413c2008fb080d3069401bc901010e00dc1ca8069005600949f7858101fa4fc41bb800b001e24c40c98365012313141e286af0e9100de480800500e600da043c087120101a60348130810f09a40348265058a23ec2bd8a61018600aa034d53f1201016e0168344809f23bc02780470776016c1ef801d2599016e0278011008e0eec02d81a90252032202dc1a9009e0eec0238045053e0ed402d8069010e024c04889bc812709f41f8919e8123029c23a8fa2810f3e2c13e916880d30eec023813700d2431a02dc04f008e0eec02d83bb008a0a7c1f983b507760fdc7c4827d22cd016e1f983f72185013e0d08047005601041dd80390c51011e1dd802509460ed4a6e8d47020209ac070804704ae013c09080430aea00943b38717059a1784099404f805a0ed42bf80e2808f03f4021945d000602ec130403985fa00ac01c83fb008100e61248fef008a09d2015c0391efe0ef401581a1129100e601580391216011c85a804505fa453a023c02b0073161c043402b84a6021c01583bb229900ae027905d00723dfc0be802b076244b4a79879510de0f4440b914e80730ef4129912920ba0efc8a681f30072098c87483b7225a016c3e687ff008e0e4202dc58f0072016c3d79119060648e48a1847107221fec3bf8321253d011e8948949117e01240d0804720ba3d8499584710b0a000c8a186650972532c7098df6810f252407c804880f301e40864081a6b20082039c34105ca0a1c7658364802b0054048405780ae175c049802900e61df43c687cf0f7a0b7414a4071805a05e2030c0b30c72026a026c04d053611ec0c7403d800e041a018c153008206f40ff4007808a001a013d02f05de4132003c007006209d2003d53f0d12549c389800700621c5434386bd007a039c01384b10196227a018c06103f652ac02287150062000c24e84a7076e19b40a9803b017d01863448687021602f4a55804509420edc03040318dfe07ec3438689017a02cc0338081010e042c63480270f36000c5b2807109a200c43cc882108fa0f0c37f849d204e138c63b403180ce00c404340818102129404a832901dd02563448687017a02cc013821901a6025421b8808812b1a24343810b00e202f4059806700062db40ac84030ee9020634486870216019c01380bd0f36109c04d907b0d0e1a2405e80b3013601c426880670216000c043877318d22c7c23e83c3093a1b5a038c0670d0e1a2401380bd0f3602cc10c810b00e20204213809b104606aa040c07100ce1a1c3448027017a1e6c0598219021602040438c690426034c2188095020a1ba43cc81970332208462e8c7708fa13e4373409580ce020404380b500e1020603880670d0e1a2401380bd0f3602cc10c810b000608549a187f30fde1ec43ea8095013a4f3413b84a5024606ec96e80170322537c040409580e21a1c34480bd0166019c013879b26861fcc08580b524a60ca40f681c280e3019c3438689004e02f43cd80b30216000c04a8b6516da056410f875f06ea1dd43f9882707de11f2003c6870d1202f4079800680cf00b40384007800e019a018c2130061044631781e48203001c0e940eb800e073a074c01d05e90396aad802481c3001c2cc40a782aa3eaa04fc17b029d01b6250802480cb07e4075403588660dea00ec4a700ca00d40368a1d00c600740328f9b04ae50a2036c4a300c6007403681d11d962c42036c06d09d600740328063011e2b1c7cd827505aa095c01781db04420e4c0d9834280db018c00e81cd17ea3b2c1908baa803b027c1bb8063293a05a40f08a1d0d66023c0538023020205dc4c98857110213bc0ef801d13024a840d9863700d9029e04f86b3293a077c031816900261134070409f80ca00d408f4065814e4a343968a1d01ae027c032813d0576) (ReplayFast.packedGroup 6 0x17a013c035069e014c04f821900371d4c273814100a21a0c3a0885708fe1eb42008b5500d5005602980590029005e194801b0072005c024805f00ea2bb400c80268093128c00d832b002b30ac00a8070802f006c02484a3002e000c0388c2c802f128c00d837300aa005a024c5db0037128400d80730d62012200dc0390c72006a024c03906e630b408180a112e625c42fa821f086e08048cc87230c22184c05287f0806b00d40028acb0d66012401a80051596012c03884a31725012e00c835500462e4c07080a3032e183a01ac03500de012c039c01900a5012e01c817b00ea1d7428f8025009201cc01e84d1000a052c025407380de00d60028067006a2e4c114925b00a900d6024806700721b4c04f8073006a2d62039c04900ce00e403980db014101ce369803480cf12841968066809300145c4401580ea05ec00d809312f625fc03981830432000c5ae84e908721d7405a8a8f002a012203ac5eb00e7019c02cc05900e30154037c00517310166196805880d7001401140598ed24a3402c405580aa019e0028b9680c300145c5405b819a2354037807680ab015401c851f004a018202cc0051595015600e8063065a2b2a029c005172500fe110821d00bd009e57993531579006e00280a2802f30341958c2a8023006c01d8011001a34549e440118b0e003413283c104ca00940d0800d002e00441d8806b0b420f7c92c81d70762054c0ab8399082e057200dc00d007e09d200bc0270942128c01f800d002e0ddc0d08feb0766043200bc0270082005c00d83770946128402d4027804a0684013404797da0884060403b86ee00ea021c5b7232100c67178ad080170014005802d8b9e0cfa005c02d000a038400c8025000e0a6400580308043003413a401f828e071a007c77d00aa01649f6400980720024007800518122b6a007c02100be007c169800f0032011a007c021003e003c02f800500464d4c5704021801217d42fc8adb00322b8200fc009003e00840028ada80430064010800515c100861d3801900861ac402f800f025a0084278867b20464a1c815401f801e017c0048437158203645848019161e13dc029400f800a002456d801900862b842fa802b00be0b2c06c87ab15963b2c4f7400980be007c00480b700e2019c06c87ab001d019e02f8009016e147c012806700c22b82038c05f001202dc00f82211596185c16585af00062b82004c005003e017c110843711ae019c570883f0bea06b4202885910ae2b2c420881d0812101c1e18071081633fc1cb83a515ae01cc0e0822b0b5e07ac06780d10ade1c9c3098611090e042407b800880e7036458e87ab069501c602f84370442019c57081ad10b621dc42a8821107e147c012875d15a6035430a8791087e0e5c0b740678006007e02f8437025a008400f405f800a031a029c7890bea22644c0404f8596185c3ec887b111e191412885a3009b0034139404b86aa008a024c0b5055900261bf8049079a002440787850ff21eec22483908093113c3fc8391088e111494d4047804a00aa019c88511221ae4319874e803306249ac80470096128c0a98019139e008424b804880331c5400c84a30942503c0714019a6b2128c0a9804b0942011c3b3804d0236006401984dd27e6007c38a852f06b607c4041924a80330134023804f0286011400693591b3626c400c404f809a4d6425181530096011c4e7804f1b36125c230404f8112046a026c4a1008e013402784970291013e11d801f26b2128c0a9800d2a7e3d3c1dd83b10096011c027858314c605fc0af805f00a623347af405386fa016402981e301220a8c3df8381015e253202fc37d003e0dac8e08f97238619dc048404f8476007c9ac84a302a60034a9f8f4f07760ec4025804725fe013c531817f02be29bc078837d00b2014c1f781e301220a8c3df87c50f8225343bd87930efe02bc1c0848280a70934845404f894208ec00f84a30e2a4d64a078078809b1d9c27c89cf0a5e0e8c2c180f503e207ba025c08109424d6402581af003d012e05984370116128c19680ee80930f7c92c852d009208143a1855307b101264bb84dd02360fec461404781ca00ee25184a1005900e600280e0803718ec043400d80360034002807080371284047800d06ee038a006c01b010a006c04783bd001a0edc1df804124b200ec1ef800506ee26841a5402d800a0cfa00dc08f076e0ef41df8005008200ec19f400d877a0034075819d01f20322006c07f011e0edc08b81450176128405e80bf065e03e4a0780050195002e0cd80e1025e10e418f8ada800b00140058043005a08ec01680f900c60122002c03900360014023800d009614240c480c28097129c347800d000a00e4022801b12d6011c38a88f708ee2234a558274807300e4023c063001a011a01cc23b0036018c01080f900062b1c97b401b8316013c0b88005800a006c0d0802c80375374002400d89460092002c005004a128c0294005805e0014006801a800b0a6c0398063001a0694002402d80c6009a00dc063026e0bfc01b400d80c6003494380e6801b00b402280070d86006c92a805f03e2012ca87824f001a00e41af404ba14200b400d86c300be001c022826d06be0d041a48cfd03f60ac456c401b805a001c022804b2142170c0fd827504da0e6c04e800d003602ac1db83188097))) (q (ReplayFast.packedGroup 5 0xd44268814b0159001e00080050f56000c02f80dd007e037c00d80ec800700e40008003251a1da4398874d003a0044003803500b6005400c8013158e01a2003c001000a004400186b3003a2fbc5f6867d158e00da001c0390002001400180070eba00d400a834a800f00148868ada800700e4000800308721d7492d81f5001600d400a804101ae00640098009000a004418f8bab000e130a001c005000200e40058adb063e2e94001801505960712005c0050002003c00a834b0002001401c8011001e005400b8221087206b442b87ad0016003437580250f56008c1af802f003e035c1b681c9004e243a00fc039000a48f4011400f80721d4401a86eb004a0b2c04d802a80170004002800b002a0d2c00080110dd61eac92d835f03ea003c06b801900ca0d240fd400f800a0044a49800e802f001403d8ada801700e416581c50041000e5f78029174900060028003003a05ec0e28f9b094e000400b94288007002c00180630059002e001801f00c6013400b800a8007001419f806d0056000c00280e10bea082a005c03106524f8a001c003001500a60038902804f051c27481bf029a03ec04b4001854a000200fc2a5014d00567658014801f003c81740198576005200bc2570029004e1a082e4801f004408a8045001a442a000c4a7000200e40028111001e000c0118015014e004c01a80c525be03b2009c00500322f0c1958bec801f0004002800f011e089425380130171003e1b0800180022874004400180121acc01c80170002003c0248005069e008c06e8dcd0029003e0008015001e00141988015003a007c06982210872464407f804300ee273442a85d7252e00a43ea87d31b120aaa00fc0ed069e004400f8022801f007400280df01a603fc1a7812c8003005430b849f003a005c1b4804b0eba0004013800517c625645fa895d01be1a5c06982210872464407f804300ee215413d802900ba003c19b81630131009e5dc86e50151000600a801700961d7430b849f003a0da4000800512662ec449a80ad176e46440698221087203fc34b8855139a0174376802680030054002804f093e1e8c369875d0c2e014c1108047016203b4028807d0cf6000442e80331035014e30b801d0b5d01460c680c0809f023c117816b280e08f409b8005004623ac4c98217033d012e30b849f000a23ac5ea8bef17da2ecc5ee867b0ea20ce2024c00517dd00d621c881f009d009e069861724fa54640db88550ac216943ea87e300ae4a0200bc4a3001100560138015002e4e9c004402780ce005200bc01700c1005600b8061006a0d4403780150d66009c01a834f00a62b2c55e80952672) (q (ReplayFast.packedGroup 1 0xe4002800100060094003801d00564a343b485f501bd001e002800300be001c19680c0800f001c01c8001000a1eac011800300be03743ae8025007a) (ReplayFast.packedGroup 0 0x76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35970 : (runProg 6 (evenMask 217) (s35970,get4 s35970 0) p35970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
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
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z6999,(R u1 Z3 1)⟩,⟨(R u79 Z750 79),Z4700,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1943 38),(R Z5447 u106 106),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2790,Z6212,Z2790,Z2790⟩⟩,⟨⟨(R u84 Z179 84),Z3847,Z7149,(R u84 Z179 84)⟩,⟨Z1063,Z4855,Z1063,Z1063⟩,⟨Z2189,Z5738,Z2189,Z2189⟩,⟨(R u26 Z2983 26),(R Z6423 u104 104),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z372,Z4112,(R Z7409 u88 88),Z372⟩,⟨(R u26 Z1308 26),(R Z4995 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5918,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u94 Z3212 94),(R Z6632 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z593,Z4364,(R Z7753 u104 104),Z593⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5187,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2574 113),Z6096,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3324,Z6817,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,Z7026,(R u65 Z31 65)⟩,⟨(R u15 Z767 15),Z4740,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2027 u104 104),(R Z5490 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2841 127),Z6260,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,(R Z7188 u88 88),(R u65 Z227 65)⟩,⟨Z1092,(R Z4888 u106 106),Z1092,Z1092⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5820 u106 106),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3050 127),Z6539,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4174,(R (R Z7524 u88 88) u104 104),(R u1 Z426 1)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5038 u106 106),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R Z2475 u44 44),Z5992,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3237 63),Z6668,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4472,Z7793,(R u79 Z646 79)⟩,⟨(R Z1788 u36 36),(R Z5346 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2636 113),Z6131,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,Z6873,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,Z7052,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4786 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2086,Z5607,Z2086,Z2086⟩,⟨Z2882,Z6338,Z2882,Z2882⟩⟩,⟨⟨(R Z294 u86 86),Z4020,Z7251,(R Z294 u86 86)⟩,⟨Z1184,Z4910,Z1184,Z1184⟩,⟨Z2331,(R Z5841 u106 106),Z2331,Z2331⟩,⟨Z3108,Z6567,Z3108,Z3108⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4286 u86 86) u106 106),(R Z7553 u88 88),(R u26 Z475 26)⟩,⟨(R u94 Z1478 94),(R Z5075 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2524 49),Z6028,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),Z6706,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4542,(R Z7821 u104 104),(R Z697 u30 30)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5368 u86 86),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u84 Z2686 84),Z6156,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3489,Z6900,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,Z7097,(R u65 Z117 65)⟩,⟨Z969,Z4811,Z969,Z969⟩,⟨(R Z2131 u106 106),(R Z5688 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2940 113),(R Z6380 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4062,Z7292,(R u79 Z334 79)⟩,⟨Z1274,(R Z4951 u86 86),Z1274,Z1274⟩,⟨(R u38 Z2356 38),Z5860,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3162 127),Z6599,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4320,Z7631,(R u15 Z524 15)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z5120 u106 106),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2542 49),Z6064,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),Z6742,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4648,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1927 38),(R Z5406 u86 86),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2732 113),Z6182,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,(R Z6949 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z7009 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z754 79),Z4712,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1950 38),Z5458,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6222,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u84 Z184 84),Z3861,(R Z7155 u104 104),(R u84 Z184 84)⟩,⟨(R Z1071 u86 86),(R Z4876 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2217 108),Z5742,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3002,Z6436,Z3002,Z3002⟩⟩,⟨⟨Z379,(R Z4125 u86 86),Z7464,Z379⟩,⟨Z1356,Z5008,Z1356,Z1356⟩,⟨(R (R Z2399 u102 102) u106 106),Z5956,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u94 Z3216 94),(R Z6643 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u108 Z604 108),Z4428,Z7758,(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5315 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2593,Z6102,Z2593,Z2593⟩,⟨Z3335,Z6844,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,Z7035,(R u1 Z36 1)⟩,⟨(R u79 Z787 79),Z4748,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z2033 38),Z5497,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2850 127),Z6280,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3974,Z7201,(R u65 Z238 65)⟩,⟨Z1153,Z4892,Z1153,Z1153⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5826,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3061 127),Z6546,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4188,(R Z7529 u88 88),(R u65 Z441 65)⟩,⟨(R u28 (R u26 Z1406 26) 28),Z5042,(R u28 (R u26 Z1406 26) 28),(R u28 (R u26 Z1406 26) 28)⟩,⟨(R Z2479 u44 44),Z6000,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3244 63),Z6690,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4496,(R Z7800 u104 104),(R u79 Z657 79)⟩,⟨(R u100 Z1798 100),(R Z5350 u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6136,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3434,Z6882,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z7080,(R u65 Z68 65)⟩,⟨Z864,(R (R Z4792 u86 86) u106 106),Z864,Z864⟩,⟨Z2093,(R Z5634 u106 106),Z2093,Z2093⟩,⟨Z2886,Z6346,Z2886,Z2886⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4034,Z7256,(R (R Z298 u86 86) u102 102)⟩,⟨Z1191,Z4919,Z1191,Z1191⟩,⟨Z2343,(R Z5848 u106 106),Z2343,Z2343⟩,⟨(R Z3119 u92 92),(R Z6575 u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z481,(R Z4298 u86 86),(R Z7562 u88 88),Z481⟩,⟨(R u94 Z1482 94),(R Z5082 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2528 113),Z6034,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3262 127),Z6711,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z708,Z4547,(R Z7829 u104 104),Z708⟩,⟨(R u38 Z1875 38),(R Z5372 u86 86),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u100 Z2690 100),Z6162,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3498,(R Z6910 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,Z7129,(R u65 Z128 65)⟩,⟨(R u84 Z1012 84),Z4832,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2141,(R Z5725 u106 106),Z2141,Z2141⟩,⟨(R u113 Z2952 113),(R Z6390 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4072,(R Z7318 u88 88),(R u79 Z343 79)⟩,⟨(R Z1285 u90 90),Z4958,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2361,Z5867,Z2361,Z2361⟩,⟨(R u127 Z3166 127),Z6607,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4340,Z7739,(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5144,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6071,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),Z6749,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4658 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1931 38),(R Z5410 u86 86),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2743 113),Z6196,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,(R Z6955 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z7014,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4724,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2001,Z5462,Z2001,Z2001⟩,⟨(R u63 Z2808 63),Z6228,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z194,Z3873,Z7161,Z194⟩,⟨Z1077,Z4880,Z1077,Z1077⟩,⟨(R u108 Z2224 108),Z5747,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6443,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z401 u104 104),Z4132,Z7485,(R Z401 u104 104)⟩,⟨Z1387,(R Z5029 u106 106),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5963,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3220,(R Z6648 u104 104),Z3220,Z3220⟩⟩,⟨⟨Z618,Z4452,Z7767,Z618⟩,⟨(R Z1736 u36 36),(R Z5321 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2610 49),Z6108,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3355,(R Z6856 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,Z7040,(R u1 Z40 1)⟩,⟨(R u79 Z791 79),Z4753,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2040,Z5507,Z2040,Z2040⟩,⟨Z2860,Z6292,Z2860,Z2860⟩⟩,⟨⟨(R u38 Z256 38),(R Z3988 u86 86),(R Z7211 u88 88),(R u38 Z256 38)⟩,⟨Z1168,Z4899,Z1168,Z1168⟩,⟨Z2315,Z5833,Z2315,Z2315⟩,⟨Z3071,Z6556,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),(R Z4264 u86 86),(R Z7542 u88 88),(R u65 Z450 65)⟩,⟨Z1447,Z5046,Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6008,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),Z6695,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,Z4508,Z7807,Z669⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5357 u86 86),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2678,(R Z6142 u104 104),Z2678,Z2678⟩,⟨Z3456,(R Z6887 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3741,(R Z7086 u88 88),Z88⟩,⟨Z917,(R Z4797 u86 86),Z917,Z917⟩,⟨Z2104,Z5639,Z2104,Z2104⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6364 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z305 15),Z4044,(R Z7272 u104 104),(R u15 Z305 15)⟩,⟨Z1198,(R Z4941 u86 86),Z1198,Z1198⟩,⟨Z2348,(R Z5852 u106 106),Z2348,Z2348⟩,⟨(R u63 Z3127 63),Z6587,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4303 u86 86),Z7596,(R Z507 u106 106)⟩,⟨(R u94 Z1530 94),(R Z5087 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2532 113),Z6044,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R Z6724 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4624 u106 106),Z7838,(R u94 Z713 94)⟩,⟨Z1912,(R Z5395 u86 86),Z1912,Z1912⟩,⟨Z2700,Z6167,Z2700,Z2700⟩,⟨Z3519,Z6916,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3813,Z7134,(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4838,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2145,Z5730,Z2145,Z2145⟩,⟨(R u113 Z2958 113),(R Z6398 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4092,(R Z7370 u104 104),Z353⟩,⟨(R u28 (R u26 Z1291 26) 28),Z4964,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R u38 Z2365 38),Z5871,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3198,Z6618,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z551 79),Z4353,Z7744,(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5172 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6079,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),Z6760,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4672 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1935 38),(R Z5415 u86 86),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2753,Z6202,Z2753,Z2753⟩,⟨Z3615,(R Z6964 u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R Z7019 u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),(R Z4735 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2019,Z5484,Z2019,Z2019⟩,⟨(R u63 Z2826 63),Z6236,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3878,Z7169,(R u1 Z213 1)⟩,⟨Z1083,(R Z4884 u106 106),Z1083,Z1083⟩,⟨(R u108 Z2274 108),Z5752,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3025 63),Z6534,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4160,(R Z7499 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1392 u92 92),Z5033,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5976 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,Z6662,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z622 15),Z4460,(R Z7779 u104 104),(R u15 Z622 15)⟩,⟨Z1782,(R Z5326 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2632 113),(R Z6116 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R Z6865 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,Z7047,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4764,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2050,(R Z5601 u106 106),Z2050,Z2050⟩,⟨Z2877,Z6311,Z2877,Z2877⟩⟩,⟨⟨(R u38 Z267 38),Z4004,Z7217,(R u38 Z267 38)⟩,⟨(R Z1177 u88 88),Z4903,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2326,Z5837,Z2326,Z2326⟩,⟨(R Z3092 u44 44),Z6562,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4270 u86 86),(R (R Z7548 u88 88) u104 104),(R u26 Z465 26)⟩,⟨(R Z1468 u30 30),Z5052,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2515 49),Z6023,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z6700,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,Z4532,Z7816,Z693⟩,⟨(R u100 Z1854 100),(R Z5362 u86 86),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u84 Z2682 84),Z6147,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3463,Z6895,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R Z7091 u88 88),(R u1 Z92 1)⟩,⟨(R u84 Z949 84),Z4805,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2109,Z5650,Z2109,Z2109⟩,⟨Z2912,(R (R Z6374 u88 88) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z318 15),(R Z4058 u86 86),(R Z7277 u104 104),(R u15 Z318 15)⟩,⟨Z1235,(R Z4947 u86 86),Z1235,Z1235⟩,⟨Z2352,Z5856,Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6594,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4309 u86 86),Z7622,(R (R Z511 u90 90) u106 106)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5098,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2537 113),Z6051,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3270 63),Z6731,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 Z717 94),Z4636,Z7851,(R u94 Z717 94)⟩,⟨(R Z1922 u102 102),(R (R Z5401 u86 86) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2718 49),Z6174,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3542,Z6943,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3830,Z7144,(R u84 Z173 84)⟩,⟨Z1025,Z4851,Z1025,Z1025⟩,⟨Z2155,(R Z5734 u106 106),Z2155,Z2155⟩,⟨(R u26 Z2972 26),Z6414,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z360,Z4104,Z7397,Z360⟩,⟨(R u26 Z1298 26),(R Z4984 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2377,Z5887,Z2377,Z2377⟩,⟨(R Z3202 u30 30),Z6623,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z562,Z4360,(R Z7748 u104 104),Z562⟩,⟨Z1659,(R Z5177 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2570 113),Z6090,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,Z6791,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),Z4684,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1939 38),Z5435,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u38 Z2769 38),(R Z6207 u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3632,(R Z6994 u104 104),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7000,(R u1 Z5 1)⟩,⟨(R u79 Z751 79),Z4704,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1944 38),Z5452,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2800 u102 102),Z6218,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u100 Z180 100),Z3854,Z7151,(R u100 Z180 100)⟩,⟨Z1064,Z4856,Z1064,Z1064⟩,⟨(R Z2212 u44 44),Z5739,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u26 Z2984 26),Z6426,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z375,Z4114,(R Z7410 u88 88),Z375⟩,⟨Z1341,Z4999,Z1341,Z1341⟩,⟨(R (R Z2396 u102 102) u106 106),Z5923,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u94 Z3213 94),(R Z6639 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u108 Z595 108),Z4368,Z7755,(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5188,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6098,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,Z6840,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,Z7032,(R u65 Z32 65)⟩,⟨(R u15 Z768 15),Z4743,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2028 u104 104),(R Z5491 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),Z6264,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R Z7195 u104 104),(R u65 Z232 65)⟩,⟨Z1095,Z4889,Z1095,Z1095⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5821 u106 106),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3051 127),Z6540,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4176,(R Z7525 u88 88),(R u65 Z434 65)⟩,⟨(R u28 Z1400 28),(R Z5039 u106 106),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2476 u44 44),Z5994,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3238 63),Z6670,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4484,Z7796,(R u79 Z647 79)⟩,⟨(R Z1789 u36 36),(R Z5347 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,Z6132,Z2647,Z2647⟩,⟨Z3417,Z6879,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,Z7067,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4787 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2087,Z5628,Z2087,Z2087⟩,⟨Z2883,Z6342,Z2883,Z2883⟩⟩,⟨⟨(R Z295 u102 102),(R Z4024 u106 106),Z7253,(R Z295 u102 102)⟩,⟨Z1185,(R Z4914 u106 106),Z1185,Z1185⟩,⟨Z2338,(R Z5843 u106 106),Z2338,Z2338⟩,⟨(R u108 Z3109 108),Z6568,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4288 u86 86) u106 106),(R Z7555 u88 88),(R u26 Z476 26)⟩,⟨(R u94 Z1479 94),(R Z5077 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2525 113),Z6030,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),Z6707,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,Z4544,(R Z7822 u104 104),Z702⟩,⟨Z1871,(R Z5369 u86 86),Z1871,Z1871⟩,⟨(R u100 Z2687 100),Z6158,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3491,Z6902,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R Z7100 u104 104),(R u65 Z118 65)⟩,⟨(R u84 Z999 84),Z4812,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2133 u106 106),(R Z5689 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2943 113),(R Z6386 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4063,(R Z7300 u104 104),(R u79 Z335 79)⟩,⟨Z1277,Z4953,Z1277,Z1277⟩,⟨(R u38 Z2357 38),Z5862,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3163 127),Z6600,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4324,Z7632,(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5125,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z6066,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),Z6745,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4650 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1928 38),(R Z5407 u86 86),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2733 113),Z6184,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3589,(R Z6951 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z7010,(R u65 Z19 65)⟩,⟨(R u79 Z755 79),Z4714,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,Z5459,Z1977,Z1977⟩,⟨(R (R Z2804 u86 86) u102 102),Z6223,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u100 Z185 100),Z3863,(R Z7156 u104 104),(R u100 Z185 100)⟩,⟨(R Z1072 u86 86),Z4877,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2218 108),Z5743,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3012 u106 106),Z6438,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z380,(R Z4126 u86 86),Z7466,Z380⟩,⟨Z1367,Z5009,Z1367,Z1367⟩,⟨(R (R Z2400 u102 102) u106 106),Z5958,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3217,(R Z6644 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u108 Z606 108),Z4440,Z7764,(R u108 Z606 108)⟩,⟨Z1712,(R Z5316 u86 86),Z1712,Z1712⟩,⟨Z2594,Z6103,Z2594,Z2594⟩,⟨Z3341,Z6846,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,Z7036,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),Z4749,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z2034 38),Z5504,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2852 127),Z6284,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3976,(R Z7202 u88 88),(R u65 Z239 65)⟩,⟨Z1154,Z4894,Z1154,Z1154⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨(R u127 Z3062 127),Z6547,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4254 u86 86),(R Z7530 u88 88),(R u65 Z446 65)⟩,⟨(R u28 (R u26 Z1407 26) 28),Z5043,(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨(R u108 Z2492 108),(R Z6002 u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3247 63),Z6691,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4498,(R Z7801 u104 104),(R u79 Z658 79)⟩,⟨(R u100 Z1800 100),(R Z5351 u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6138,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3451,Z6883,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,Z7081,(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R Z4794 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2095,(R Z5635 u106 106),Z2095,Z2095⟩,⟨Z2896,(R Z6350 u88 88),Z2896,Z2896⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4036,(R Z7258 u104 104),(R (R Z299 u86 86) u102 102)⟩,⟨Z1192,(R Z4937 u86 86),Z1192,Z1192⟩,⟨Z2344,(R Z5849 u106 106),Z2344,Z2344⟩,⟨Z3124,(R Z6576 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z486,(R Z4300 u86 86),(R Z7563 u88 88),Z486⟩,⟨Z1491,(R Z5084 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z6035,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),Z6712,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4548,(R Z7830 u104 104),(R u94 Z709 94)⟩,⟨Z1891,(R (R Z5390 u86 86) u106 106),Z1891,Z1891⟩,⟨(R u84 Z2691 84),Z6163,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3500,Z6913,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R Z7130 u104 104),(R u65 Z130 65)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z4834,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z2142,Z5726,Z2142,Z2142⟩,⟨(R u113 Z2953 113),(R Z6391 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4076,(R Z7355 u104 104),(R u79 Z344 79)⟩,⟨(R Z1286 u90 90),(R Z4959 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2362 38),Z5868,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3177,Z6608,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z544 79),(R Z4344 u106 106),Z7740,(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5146,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),Z6072,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),Z6751,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4660 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1932 38),(R Z5412 u86 86),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2744 113),Z6198,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3596,(R Z6956 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,Z7015,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4728,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2002,Z5463,Z2002,Z2002⟩,⟨(R u63 Z2811 63),Z6230,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3874,Z7162,(R u1 Z200 1)⟩,⟨Z1079,Z4881,Z1079,Z1079⟩,⟨Z2229,Z5748,Z2229,Z2229⟩,⟨(R (R Z3016 u90 90) u106 106),Z6444,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4140,Z7488,(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1388 u92 92),Z5030,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5964,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3221 94),(R Z6651 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z619 15),Z4454,Z7768,(R u15 Z619 15)⟩,⟨(R u100 Z1754 100),(R Z5323 u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2621 113),Z6110,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,Z6861,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3699,Z7043,(R u1 Z41 1)⟩,⟨(R u79 Z792 79),Z4757,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z2044 38),Z5508,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2871,(R Z6296 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z261,Z3992,(R Z7212 u88 88),Z261⟩,⟨Z1171,Z4900,Z1171,Z1171⟩,⟨Z2317,Z5834,Z2317,Z2317⟩,⟨Z3073,Z6558,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z452 65),(R Z4265 u86 86),(R Z7544 u88 88),(R u65 Z452 65)⟩,⟨Z1464,Z5047,Z1464,Z1464⟩,⟨(R u49 Z2510 49),Z6016,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),Z6696,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,Z4512,Z7812,Z671⟩,⟨(R u100 Z1848 100),(R Z5359 u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2679 100),(R Z6143 u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3458,Z6891,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R Z7087 u88 88),(R u1 Z89 1)⟩,⟨(R Z940 u20 20),(R Z4798 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2105,Z5643,Z2105,Z2105⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6366 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z4048,(R Z7274 u104 104),(R u15 Z308 15)⟩,⟨Z1202,(R Z4944 u86 86),Z1202,Z1202⟩,⟨Z2349,Z5853,Z2349,Z2349⟩,⟨(R u63 Z3128 63),Z6590,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4304 u86 86),Z7604,(R (R Z508 u90 90) u106 106)⟩,⟨(R u94 Z1536 94),Z5091,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2534 113),(R Z6046 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),Z6728,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4628,Z7839,(R u94 Z714 94)⟩,⟨(R Z1918 u102 102),(R (R Z5398 u86 86) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2705 49),Z6168,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3524,(R Z6925 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3823,Z7135,(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),(R Z4842 u106 106),(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨Z2146,Z5731,Z2146,Z2146⟩,⟨Z2961,(R Z6400 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z354,(R Z4096 u106 106),(R Z7380 u104 104),Z354⟩,⟨(R u28 (R u26 Z1292 26) 28),Z4965,(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,⟨(R u38 Z2366 38),Z5872,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3199 u30 30),Z6619,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),Z4355,Z7745,(R u79 Z555 79)⟩,⟨Z1606,(R Z5173 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2551 49),Z6080,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3299 127),Z6762,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4676,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1936 38),(R Z5416 u86 86),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2756 38),Z6203,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3618,Z6970,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3671,(R Z7020 u104 104),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),Z4736,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2022,Z5486,Z2022,Z2022⟩,⟨(R u127 Z2834 127),Z6242,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,Z7170,(R u65 Z221 65)⟩,⟨Z1086,(R Z4885 u106 106),Z1086,Z1086⟩,⟨(R u108 Z2275 108),(R Z5817 u106 106),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3037 63),Z6535,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R Z4164 u106 106),(R Z7500 u88 88),Z406⟩,⟨Z1393,Z5034,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5978,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),Z6663,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4462,(R Z7780 u104 104),(R u15 Z630 15)⟩,⟨Z1783,(R Z5341 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2633 113),Z6118,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,(R Z6866 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,Z7049,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4765,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2055 u36 36),Z5604,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2878,Z6318,Z2878,Z2878⟩⟩,⟨⟨Z268,Z4006,(R Z7220 u104 104),Z268⟩,⟨(R Z1179 u88 88),(R Z4905 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2328,(R Z5838 u106 106),Z2328,Z2328⟩,⟨Z3099,Z6563,Z3099,Z3099⟩⟩,⟨⟨Z466,(R Z4272 u86 86),(R (R Z7549 u88 88) u104 104),Z466⟩,⟨(R Z1469 u30 30),Z5054,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2516 49),Z6024,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3255 127),Z6702,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4536,Z7817,(R Z694 u30 30)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5365 u86 86),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6148,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3465,Z6897,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R Z7092 u88 88),(R u1 Z104 1)⟩,⟨(R u84 Z950 84),(R Z4806 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2121,Z5652,Z2121,Z2121⟩,⟨(R u49 Z2920 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4059 u86 86),Z7279,(R u15 Z320 15)⟩,⟨(R u26 Z1236 26),(R Z4948 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u38 Z2353 38),Z5857,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3152 127),Z6595,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R Z4310 u86 86),Z7628,Z512⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5099,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2538 113),Z6052,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3271 63),Z6735,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z719,Z4638,Z7852,Z719⟩,⟨Z1923,(R (R Z5402 u86 86) u106 106),Z1923,Z1923⟩,⟨(R u49 Z2719 49),(R Z6178 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3543,Z6944,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3831,(R Z7145 u104 104),(R u100 Z174 100)⟩,⟨Z1037,(R Z4852 u106 106),Z1037,Z1037⟩,⟨Z2156,(R Z5735 u106 106),Z2156,Z2156⟩,⟨Z2977,Z6416,Z2977,Z2977⟩⟩,⟨⟨Z365,Z4106,(R Z7401 u88 88),Z365⟩,⟨(R u28 (R u26 Z1302 26) 28),Z4987,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2378,Z5890,Z2378,Z2378⟩,⟨(R Z3203 u30 30),Z6624,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z565,Z4361,(R Z7750 u104 104),Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5179,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2571 113),Z6091,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3318,(R (R Z6799 u88 88) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),Z4688,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1940 38),Z5440,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u38 Z2773 38),(R Z6208 u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3633,Z6995,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R Z7002 u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z752 79),Z4708,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1945 38),Z5456,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z2801 u86 86),Z6219,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u84 Z181 84),Z3858,(R Z7152 u104 104),(R u84 Z181 84)⟩,⟨Z1065,Z4857,Z1065,Z1065⟩,⟨(R Z2214 u44 44),Z5740,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2986,Z6428,Z2986,Z2986⟩⟩,⟨⟨Z377,Z4116,(R Z7446 u104 104),Z377⟩,⟨(R u28 Z1343 28),Z5004,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2397 u106 106),Z5939,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3214,(R Z6640 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u108 Z600 108),Z4424,Z7756,(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5189,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2576 113),Z6099,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3326,(R Z6841 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7033,(R u65 Z34 65)⟩,⟨(R u79 Z785 79),(R Z4744 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2029,(R Z5492 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2847 127),(R Z6268 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,Z7199,(R u65 Z233 65)⟩,⟨Z1129,Z4890,Z1129,Z1129⟩,⟨(R u108 Z2287 108),Z5823,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3056 127),(R Z6543 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4180,(R Z7527 u88 88),(R u65 Z437 65)⟩,⟨(R u28 Z1401 28),(R Z5040 u106 106),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2477 u44 44),Z5995,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3239 63),Z6671,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4488 u106 106),(R Z7797 u104 104),(R u79 Z648 79)⟩,⟨(R u100 Z1796 100),(R Z5348 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2652,Z6134,Z2652,Z2652⟩,⟨Z3420,Z6880,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R Z7068 u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4788 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2089,Z5630,Z2089,Z2089⟩,⟨Z2884,Z6343,Z2884,Z2884⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4028,Z7254,(R (R Z296 u86 86) u102 102)⟩,⟨Z1186,Z4917,Z1186,Z1186⟩,⟨Z2340,(R Z5844 u106 106),Z2340,Z2340⟩,⟨(R u108 Z3111 108),Z6571,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z477,(R Z4292 u86 86),(R Z7556 u88 88),Z477⟩,⟨(R u94 Z1480 94),(R Z5080 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2526 113),Z6031,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),Z6708,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4545,(R Z7827 u104 104),(R u94 Z703 94)⟩,⟨(R u38 Z1873 38),(R Z5370 u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u84 Z2688 84),Z6159,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3495,(R Z6903 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,Z7101,(R u65 Z126 65)⟩,⟨(R u84 Z1000 84),Z4827,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2134 u106 106),(R Z5690 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2946 113),(R Z6387 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4064,(R Z7310 u88 88),(R u79 Z340 79)⟩,⟨(R Z1282 u90 90),Z4954,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2359 38),Z5863,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3164 127),(R Z6603 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4326,Z7733,(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5141 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6067,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),Z6746,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4652 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1929 38),(R Z5408 u86 86),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2738 113),Z6194,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,(R (R Z6952 u88 88) u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7012,(R u65 Z20 65)⟩,⟨(R u79 Z757 79),Z4716,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1978,Z5460,Z1978,Z1978⟩,⟨(R (R Z2805 u86 86) u102 102),Z6226,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3866,(R Z7157 u104 104),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1074 u86 86),Z4878,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2219 108),Z5744,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3013 u90 90),Z6440,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z390,(R Z4127 u86 86),(R Z7471 u104 104),Z390⟩,⟨Z1381,Z5010,Z1381,Z1381⟩,⟨Z2401,Z5959,Z2401,Z2401⟩,⟨(R u94 Z3218 94),(R Z6645 u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4444 u106 106),Z7765,(R u108 Z609 108)⟩,⟨(R u38 Z1729 38),(R Z5319 u86 86),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2597 49),Z6104,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,Z6847,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,Z7038,(R u1 Z38 1)⟩,⟨(R u79 Z789 79),Z4750,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2038,Z5505,Z2038,Z2038⟩,⟨Z2855,Z6288,Z2855,Z2855⟩⟩,⟨⟨Z247,Z3980,(R Z7205 u88 88),Z247⟩,⟨Z1155,Z4895,Z1155,Z1155⟩,⟨Z2300,Z5828,Z2300,Z2300⟩,⟨(R u127 Z3063 127),Z6548,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4256 u86 86),(R Z7537 u88 88),(R u65 Z447 65)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z5044,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R u108 Z2493 108),(R Z6003 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3248 127),Z6692,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4500,(R Z7802 u104 104),(R u79 Z659 79)⟩,⟨Z1808,(R Z5352 u86 86),Z1808,Z1808⟩,⟨(R (R Z2672 u20 20) u36 36),Z6139,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3452,Z6884,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R Z7082 u88 88),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),(R Z4795 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2099,(R Z5636 u106 106),Z2099,Z2099⟩,⟨(R Z2906 u104 104),(R Z6362 u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z300,Z4038,Z7269,Z300⟩,⟨Z1196,(R Z4939 u86 86),Z1196,Z1196⟩,⟨Z2345,(R Z5850 u106 106),Z2345,Z2345⟩,⟨(R u63 Z3125 63),Z6579,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z496,(R Z4301 u86 86),(R Z7564 u88 88),Z496⟩,⟨Z1499,(R Z5085 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6036,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,Z6713,Z3264,Z3264⟩⟩,⟨⟨(R u94 Z711 94),Z4552,(R Z7831 u104 104),(R u94 Z711 94)⟩,⟨Z1897,(R Z5393 u86 86),Z1897,Z1897⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6164,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3505,Z6914,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z7131,Z139⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z4835,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨Z2143,Z5728,Z2143,Z2143⟩,⟨(R u113 Z2955 113),(R Z6394 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4078,Z7359,(R u79 Z346 79)⟩,⟨Z1287,Z4962,Z1287,Z1287⟩,⟨(R u38 Z2363 38),Z5869,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3185,Z6615,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z545 79),Z4348,(R Z7741 u104 104),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5165 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6075 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),Z6756,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4664 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u38 Z1933 38),(R Z5413 u86 86),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2745 113),Z6199,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R Z6957 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,(R Z7016 u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z4732,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2015,(R Z5481 u106 106),Z2015,Z2015⟩,⟨(R u63 Z2814 63),Z6231,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3875,Z7167,(R u1 Z201 1)⟩,⟨Z1080,Z4882,Z1080,Z1080⟩,⟨Z2241,Z5749,Z2241,Z2241⟩,⟨(R (R Z3017 u90 90) u106 106),Z6446,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4144,(R Z7491 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1389 u92 92),Z5031,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5968,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3222 94),Z6659,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z620 15),Z4456,(R Z7776 u104 104),(R u15 Z620 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5324 u86 86),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2622 113),(R Z6114 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,Z6862,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3701,Z7044,(R u1 Z42 1)⟩,⟨(R u79 Z793 79),Z4760,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z2045 38),(R Z5591 u106 106),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2872,Z6298,Z2872,Z2872⟩⟩,⟨⟨(R u38 Z262 38),Z3998,(R Z7213 u88 88),(R u38 Z262 38)⟩,⟨Z1174,Z4901,Z1174,Z1174⟩,⟨Z2318,Z5835,Z2318,Z2318⟩,⟨(R u28 Z3080 28),Z6559,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z455,(R Z4267 u86 86),(R Z7545 u88 88),Z455⟩,⟨Z1465,Z5048,Z1465,Z1465⟩,⟨(R u49 Z2511 49),Z6018,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z6698,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,Z4524,Z7813,Z689⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5360 u86 86),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u84 Z2680 84),(R Z6144 u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3460,Z6893,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R (R Z7088 u88 88) u104 104),(R u1 Z90 1)⟩,⟨(R Z941 u20 20),Z4800,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2107,Z5647,Z2107,Z2107⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6370 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z309 15),Z4052,(R Z7275 u104 104),(R u15 Z309 15)⟩,⟨(R Z1203 u20 20),(R (R Z4945 u86 86) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u38 Z2350 38),Z5854,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3137 63),Z6591,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4306 u86 86),Z7611,(R (R Z509 u90 90) u106 106)⟩,⟨(R u94 Z1542 94),Z5094,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2535 113),(R Z6048 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),Z6729,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z715,Z4632,Z7841,Z715⟩,⟨(R Z1919 u102 102),(R (R Z5399 u86 86) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2706 49),Z6170,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R Z6932 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3826,Z7136,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),Z4847,(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨Z2153,(R Z5732 u106 106),Z2153,Z2153⟩,⟨Z2965,Z6410,Z2965,Z2965⟩⟩,⟨⟨Z356,Z4098,(R Z7381 u104 104),Z356⟩,⟨(R u26 Z1296 26),Z4980,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2367,Z5879,Z2367,Z2367⟩,⟨(R Z3200 u30 30),Z6620,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),Z4356,Z7746,(R u79 Z556 79)⟩,⟨(R Z1630 u30 30),(R Z5174 u106 106),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2568 113),Z6087,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3300 127),Z6763,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4678,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1937 38),(R Z5417 u86 86),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2767 38),Z6204,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3619,Z6992,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,(R Z7021 u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z765 15),Z4738,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2024 u104 104),Z5487,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2837 127),Z6244,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3880,Z7171,(R u65 Z225 65)⟩,⟨Z1088,(R Z4886 u106 106),Z1088,Z1088⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5818 u106 106),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3045 127),Z6536,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4168,(R Z7522 u88 88),(R u1 Z414 1)⟩,⟨(R u28 (R u26 Z1395 26) 28),(R Z5036 u106 106),(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5990,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),Z6664,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4464,(R Z7781 u104 104),(R u15 Z634 15)⟩,⟨(R Z1786 u36 36),(R Z5344 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),Z6120,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,(R Z6867 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,Z7050,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4766,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,Z5605,Z2083,Z2083⟩,⟨Z2880,(R Z6323 u104 104),Z2880,Z2880⟩⟩,⟨⟨Z275,Z4008,Z7226,Z275⟩,⟨(R Z1180 u88 88),Z4906,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2329,(R Z5839 u106 106),Z2329,Z2329⟩,⟨(R u108 Z3100 108),Z6564,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4282 u86 86),(R (R Z7550 u88 88) u104 104),(R u26 Z471 26)⟩,⟨(R Z1470 u30 30),Z5055,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2517 49),Z6026,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3256 127),Z6703,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4538,(R Z7819 u104 104),(R Z695 u30 30)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5366 u86 86) u106 106),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2684,Z6154,Z2684,Z2684⟩,⟨Z3467,Z6898,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R Z7093 u88 88),(R u65 Z115 65)⟩,⟨(R u84 Z951 84),Z4809,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2122,(R Z5656 u106 106),Z2122,Z2122⟩,⟨(R u49 Z2921 49),(R (R Z6376 u88 88) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4060 u86 86),Z7288,(R u79 Z328 79)⟩,⟨Z1254,(R Z4949 u86 86),Z1254,Z1254⟩,⟨Z2354,Z5858,Z2354,Z2354⟩,⟨(R u127 Z3153 127),Z6596,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4311 u86 86),Z7629,(R u15 Z518 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5100,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2540 113),Z6062,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),Z6738,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4640,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1925 38),(R Z5404 u86 86),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2727 113),(R Z6179 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3546,Z6945,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3832,Z7146,(R u84 Z175 84)⟩,⟨Z1046,Z4853,Z1046,Z1046⟩,⟨(R Z2159 u44 44),(R Z5736 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u26 Z2978 26),Z6418,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z366,Z4108,(R (R Z7404 u88 88) u104 104),Z366⟩,⟨(R u28 (R u26 Z1303 26) 28),Z4988,(R u28 (R u26 Z1303 26) 28),(R u28 (R u26 Z1303 26) 28)⟩,⟨Z2384,Z5903,Z2384,Z2384⟩,⟨Z3208,Z6627,Z3208,Z3208⟩⟩,⟨⟨(R u28 Z579 28),Z4362,(R Z7751 u104 104),(R u28 Z579 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5181,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),Z6092,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3319,(R Z6803 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1941 38),Z5441,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2775,Z6210,Z2775,Z2775⟩,⟨Z3637,Z6997,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3645,Z7008,(R u1 Z9 1)⟩,⟨(R u79 Z753 79),Z4710,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1948 38),(R Z5457 u106 106),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6220,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3860,(R Z7154 u104 104),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1070 u86 86),Z4858,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2215,Z5741,Z2215,Z2215⟩,⟨Z2992,Z6434,Z2992,Z2992⟩⟩,⟨⟨Z378,Z4120,Z7450,Z378⟩,⟨Z1355,(R Z5005 u106 106),Z1355,Z1355⟩,⟨(R Z2398 u102 102),Z5947,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3215,(R Z6642 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z602,Z4426,Z7757,Z602⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5314 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2577 113),Z6100,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3327,Z6842,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3686,Z7034,Z35⟩,⟨(R u79 Z786 79),Z4747,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z2032 38),(R Z5493 u106 106),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2849 127),Z6272,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,Z7200,(R u65 Z237 65)⟩,⟨Z1130,Z4891,Z1130,Z1130⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5824,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3057 127),(R Z6544 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4184,(R Z7528 u88 88),(R u65 Z440 65)⟩,⟨(R u28 Z1404 28),(R Z5041 u106 106),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2478,Z5996,Z2478,Z2478⟩,⟨(R u63 Z3241 63),Z6672,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4492,(R Z7799 u104 104),(R u79 Z656 79)⟩,⟨(R u100 Z1797 100),(R Z5349 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2668 u36 36),Z6135,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3433,Z6881,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R Z7075 u104 104),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4791 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2090,(R Z5632 u106 106),Z2090,Z2090⟩,⟨Z2885,Z6344,Z2885,Z2885⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4032,Z7255,(R (R Z297 u86 86) u102 102)⟩,⟨Z1190,Z4918,Z1190,Z1190⟩,⟨Z2342,(R Z5847 u106 106),Z2342,Z2342⟩,⟨(R u108 Z3114 108),(R Z6574 u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4296 u86 86),(R Z7561 u88 88),(R u26 Z478 26)⟩,⟨(R u94 Z1481 94),(R (R Z5081 u86 86) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2527 113),Z6032,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),Z6710,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4546,(R Z7828 u104 104),(R u94 Z705 94)⟩,⟨(R u38 Z1874 38),(R Z5371 u86 86),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6160,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3496,Z6907,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,Z7106,(R u65 Z127 65)⟩,⟨(R u84 Z1006 84),(R Z4831 u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2135,Z5694,Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R Z6388 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4070,(R (R Z7313 u88 88) u104 104),(R u79 Z341 79)⟩,⟨(R Z1283 u90 90),Z4955,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2360,Z5864,Z2360,Z2360⟩,⟨(R u127 Z3165 127),(R Z6604 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4328,Z7737,(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5143,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),Z6068,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),Z6747,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4656 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1930 38),(R Z5409 u86 86),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2739 113),Z6195,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3593,(R Z6953 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7013,(R u65 Z21 65)⟩,⟨Z758,Z4720,Z758,Z758⟩,⟨Z1989,Z5461,Z1989,Z1989⟩,⟨Z2806,Z6227,Z2806,Z2806⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3868,Z7159,(R u100 (R u84 Z187 84) 100)⟩,⟨Z1075,Z4879,Z1075,Z1075⟩,⟨(R u108 Z2223 108),Z5746,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6442,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4128 u86 86),(R Z7472 u104 104),(R Z400 u88 88)⟩,⟨Z1382,Z5011,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5962,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3219 94),(R Z6647 u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z612 u92 92),Z4448,Z7766,(R Z612 u92 92)⟩,⟨(R u38 Z1730 38),(R (R Z5320 u86 86) u106 106),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2598 49),Z6106,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z6855,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R Z7039 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z790 79),(R Z4752 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2039,Z5506,Z2039,Z2039⟩,⟨Z2859,Z6290,Z2859,Z2859⟩⟩,⟨⟨(R u38 Z251 38),(R Z3986 u86 86),(R (R Z7208 u88 88) u104 104),(R u38 Z251 38)⟩,⟨Z1167,Z4898,Z1167,Z1167⟩,⟨Z2313,Z5832,Z2313,Z2313⟩,⟨Z3068,Z6555,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),(R Z4262 u86 86),(R (R Z7539 u88 88) u104 104),(R u65 Z449 65)⟩,⟨(R u28 Z1413 28),Z5045,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2504 u104 104),(R Z6004 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3249 127),Z6694,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4504,Z7804,(R u79 Z660 79)⟩,⟨Z1817,(R (R Z5356 u86 86) u106 106),Z1817,Z1817⟩,⟨(R (R Z2673 u20 20) u36 36),Z6140,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3455,Z6886,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7085 u88 88),(R u65 Z71 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4796 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2102,Z5638,Z2102,Z2102⟩,⟨(R Z2907 u88 88),(R Z6363 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z302 15),Z4040,Z7270,(R u15 Z302 15)⟩,⟨Z1197,(R Z4940 u86 86),Z1197,Z1197⟩,⟨Z2347,(R Z5851 u106 106),Z2347,Z2347⟩,⟨(R u63 Z3126 63),Z6580,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4302 u86 86),(R Z7566 u88 88),(R Z506 u90 90)⟩,⟨(R u94 Z1529 94),(R Z5086 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2531 113),Z6040,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z6714,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z712,(R Z4621 u106 106),(R Z7832 u104 104),Z712⟩,⟨Z1911,(R Z5394 u86 86),Z1911,Z1911⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6166,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3517,Z6915,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z7133,Z141⟩,⟨(R (R u84 Z1019 84) u88 88),Z4836,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2144,Z5729,Z2144,Z2144⟩,⟨(R u113 Z2956 113),(R Z6395 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4080,(R Z7363 u104 104),Z349⟩,⟨(R u28 (R u26 Z1290 26) 28),Z4963,(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2364,Z5870,Z2364,Z2364⟩,⟨Z3194,Z6616,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),Z4352,Z7742,(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5166,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6076 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),(R Z6757 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4668 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1934 38),(R Z5414 u86 86),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2750,Z6200,Z2750,Z2750⟩,⟨Z3614,(R Z6958 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R Z7018 u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4733,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2016,Z5483,Z2016,Z2016⟩,⟨(R u63 Z2815 63),Z6232,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3877,Z7168,(R u1 Z211 1)⟩,⟨Z1082,(R Z4883 u106 106),Z1082,Z1082⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5750,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3024 63),Z6448,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4148,(R (R Z7494 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1390 u92 92),Z5032,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5975 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3223 94),Z6660,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4458,(R Z7778 u104 104),(R u15 Z621 15)⟩,⟨Z1765,(R Z5325 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R Z6115 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R Z6863 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,(R Z7046 u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z794 79),(R Z4761 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z2046 38),Z5600,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2875,Z6310,Z2875,Z2875⟩⟩,⟨⟨(R u38 Z263 38),Z4000,(R Z7214 u88 88),(R u38 Z263 38)⟩,⟨(R Z1176 u88 88),Z4902,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2319,Z5836,Z2319,Z2319⟩,⟨(R u28 Z3086 28),Z6560,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z459,(R Z4268 u86 86),(R (R Z7546 u88 88) u104 104),Z459⟩,⟨Z1467,Z5051,Z1467,Z1467⟩,⟨(R u49 Z2514 49),Z6019,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z6699,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4528 u106 106),Z7814,(R Z692 u30 30)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5361 u86 86),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u100 Z2681 100),Z6146,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3462,(R Z6894 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7089 u88 88),(R u1 Z91 1)⟩,⟨(R u84 Z948 84),Z4802,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2108,Z5648,Z2108,Z2108⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6372 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4057 u86 86),(R Z7276 u104 104),(R u15 Z315 15)⟩,⟨(R Z1204 u20 20),(R Z4946 u86 86),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2351,Z5855,Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6592,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4308 u86 86),(R Z7617 u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5095 u106 106),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2536 113),Z6050,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),Z6730,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4634,Z7842,(R u94 Z716 94)⟩,⟨(R Z1920 u102 102),(R (R Z5400 u86 86) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2707 49),Z6172,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,(R Z6939 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3829,(R Z7138 u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨Z1023,Z4848,Z1023,Z1023⟩,⟨Z2154,(R Z5733 u106 106),Z2154,Z2154⟩,⟨Z2968,Z6411,Z2968,Z2968⟩⟩,⟨⟨Z359,Z4100,Z7394,Z359⟩,⟨(R u26 Z1297 26),Z4983,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u38 Z2368 38),Z5883,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3201 u30 30),Z6622,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4358,Z7747,(R u79 Z557 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5175 u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2569 113),Z6088,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3316,Z6790,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z745 79),Z4680,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1938 38),Z5432,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2768,(R Z6206 u104 104),Z2768,Z2768⟩,⟨Z3620,Z6993,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,Z7023,(R u65 Z30 65)⟩,⟨(R u15 Z766 15),Z4739,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2025 u104 104),(R Z5489 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2840 127),Z6256,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,Z7172,(R u65 Z226 65)⟩,⟨Z1089,(R Z4887 u106 106),Z1089,Z1089⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5819 u106 106),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3049 127),Z6538,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4172,(R Z7523 u88 88),(R u1 Z415 1)⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z5037 u106 106),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2454,Z5991,Z2454,Z2454⟩,⟨(R u63 Z3235 63),Z6667,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4468,Z7792,(R u79 Z645 79)⟩,⟨(R Z1787 u36 36),(R (R Z5345 u86 86) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2635 113),Z6130,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,(R Z6868 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,Z7051,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4784 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,Z5606,Z2084,Z2084⟩,⟨Z2881,Z6335,Z2881,Z2881⟩⟩,⟨⟨Z284,Z4018,(R Z7250 u104 104),Z284⟩,⟨Z1181,Z4908,Z1181,Z1181⟩,⟨Z2330,(R Z5840 u106 106),Z2330,Z2330⟩,⟨(R u108 Z3105 108),Z6566,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z472,(R Z4284 u86 86),(R (R Z7551 u88 88) u104 104),Z472⟩,⟨(R Z1471 u30 30),(R Z5073 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2522 49),Z6027,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3257 127),Z6704,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4540,(R Z7820 u104 104),(R Z696 u30 30)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5367 u86 86),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 Z2685 100),Z6155,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3488,Z6899,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7094 u88 88),(R u65 Z116 65)⟩,⟨(R u84 Z952 84),Z4810,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2130 u106 106),Z5659,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),(R Z6379 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4061,Z7290,(R u79 Z331 79)⟩,⟨Z1273,(R Z4950 u86 86),Z1273,Z1273⟩,⟨Z2355,Z5859,Z2355,Z2355⟩,⟨(R u127 Z3154 127),Z6598,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4318,Z7630,(R u15 Z519 15)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5116,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2541,Z6063,Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R Z6741 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4644,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1926 38),(R Z5405 u86 86),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2731 113),(R Z6180 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3547,(R Z6946 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3842,Z7148,(R u100 (R u84 Z177 84) 100)⟩,⟨Z1048,Z4854,Z1048,Z1048⟩,⟨(R Z2162 u44 44),(R Z5737 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u26 Z2981 26),Z6419,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z369,Z4110,(R Z7407 u88 88),Z369⟩,⟨(R u28 (R u26 Z1304 26) 28),Z4989,(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,⟨Z2390,Z5915,Z2390,Z2390⟩,⟨(R u94 Z3210 94),(R Z6631 u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z587 u44 44),Z4363,(R Z7752 u104 104),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5183,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),Z6095,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,(R Z6804 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),Z4696,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1942 38),Z5446,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2781,Z6211,Z2781,Z2781⟩,⟨Z3639,Z6998,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35970 ok35970)
