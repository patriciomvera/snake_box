import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s35039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 7674674290458467172394) (lf 57349)) (node (lf 33537050976269) (lf 1135012670153392192) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557171361) (lf 860277698176778252) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274567) (lf 1004423677142073424) (lf 7047274567) (lf 7047274567))) (node (node (lf 1188959098322862084) (lf 3408193) (lf 6936804531906789441586) (lf 1188959098322862084)) (node (lf 15100813457) (lf 8043483061248158040088) (lf 15100813457) (lf 15100813457)) (node (lf 120960239353996) (lf 1044957719029415956) (lf 120960239353996) (lf 120960239353996)) (node (lf 13577380159482921549904) (lf 1098953083654111240) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 11745222791) (lf 3309923) (lf 9003056057440805912656) (lf 11745222791)) (node (lf 12684927117) (lf 7084369475098456277038) (lf 12684927117) (lf 12684927117)) (node (lf 65426915254343) (lf 122606687453222) (lf 65426915254343) (lf 65426915254343)) (node (lf 66527500640313) (lf 6936714443421567451156) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838675991) (lf 878287699444989976) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 9150593972437638709312) (lf 66524279136281) (lf 66524279136281)) (node (lf 2072797) (lf 1044957721042681906) (lf 2072797) (lf 2072797)) (node (lf 974959) (lf 7674692301558441803812) (lf 974959) (lf 974959)))) (node (node (node (lf 1335431) (lf 3359007) (lf 1044932977064558640) (lf 1335431)) (node (lf 121508719730829) (lf 1008926176385433690) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630687948871) (lf 909804096918732812) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 127556167467096) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3293511) (lf 7674692312553558081592) (lf 1138699)) (node (lf 1315106069256880132) (lf 123155503644696) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092566125297862) (lf 891817740586237988) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 7674692286165279014920) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907429028706310520840) (lf 3482023) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 131403384971407) (lf 105565330604086) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426882073) (lf 1044940128319766570) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315186360) (lf 9002812830075578630164) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 31337759301641) (lf 864780749122306076) (lf 31337759301641) (lf 31337759301641)) (node (lf 33539064487979) (lf 122606687084582) (lf 33539064487979) (lf 33539064487979)) (node (lf 106389051217826615441096736) (lf 105015709368376) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1958111) (lf 8560280132286187012132) (lf 1958111) (lf 1958111)))) (node (node (node (lf 303109) (lf 3309863) (lf 990895278289027120) (lf 303109)) (node (lf 1319055) (lf 8264843985735028801552) (lf 1319055) (lf 1319055)) (node (lf 15638077639) (lf 122604942622732) (lf 15638077639) (lf 15638077639)) (node (lf 7181262891) (lf 1099005865245966440) (lf 7181262891) (lf 7181262891))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 990893079266000952) (lf 7453250302387237781643)) (node (lf 8486322024707295297670) (lf 9298167903037351002136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206673) (lf 1004423674189283364) (lf 15101206673) (lf 15101206673)) (node (lf 16980549875) (lf 738667310608580620) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570224147) (lf 3391869) (lf 5570224147) (lf 5570224147)) (node (lf 102816619585683) (lf 117661569302606) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410684874907) (lf 115461539381296) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 9002947938064399990804) (lf 16846250203) (lf 16846250203))) (node (node (lf 88520954912905) (lf 12483584058) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150620029082) (lf 765686709819359240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13060808272824844976162) (lf 1099000917242314812) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 17249050817) (lf 9002812839971183280166) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764917767) (lf 3277107) (lf 114356457701424) (lf 4764917767)) (node (lf 4362346525) (lf 7084387473004291375120) (lf 4362346525) (lf 4362346525)) (node (lf 14698537163) (lf 828743701672427540) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 6936714436824497684488) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155205) (lf 3178845) (lf 990895278289256508) (lf 1155205)) (node (lf 1400875) (lf 8043744272225569259548) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 860288695038050342) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 9002839847275296391180) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944596496389) (lf 10939924496) (lf 15944596496389) (lf 15944596496389)) (node (lf 30239992635415) (lf 8265006136212335362102) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 134153237332016) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419772) (lf 891802890870849572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107389979) (lf 16644595832) (lf 6107389979) (lf 6107389979)) (node (lf 16980091037) (lf 1004418174752014344) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 1004417079669555274) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 8560280133385698639910) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 8560226092389193351210) (lf 90119)) (node (lf 85835946946058649289785356) (lf 1008919577168183374) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9445602264933595545760) (lf 747674510333100044) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798631) (lf 122609506025552) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731907719) (lf 3522881) (lf 9002839868166017318962) (lf 9731907719)) (node (lf 303139) (lf 6715398552731947221016) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 1004393987374891044) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 9002812823478508863496) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 3260777) (lf 127550597431384) (lf 1187857)) (node (lf 12617859212) (lf 8264979110216524578862) (lf 12617859212) (lf 12617859212)) (node (lf 65426780905495) (lf 122606955397162) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643491687329514818043960) (lf 765693303735009300) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268893319) (lf 878301993096364056) (lf 10268893319) (lf 10268893319)) (node (lf 1405189058262908952) (lf 9298122896727891165262) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1826911) (lf 1004406083345154104) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 8560181053094384680996) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597587) (lf 3490079) (lf 891813885987192880) (lf 1597587)) (node (lf 8117414157133615939724) (lf 1135030262339436640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468229558850871302) (lf 1004418175020449804) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16712016103) (lf 12818677848) (lf 16712016103) (lf 16712016103))) (node (node (lf 2885804043) (lf 3244363) (lf 846777892263657528) (lf 2885804043)) (node (lf 30239724199943) (lf 7896071238244798824472) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 1004413778584485924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 846751503984590856) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059469) (lf 3228021) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071961176664227982) (lf 138550679928886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248486510616) (lf 1098983323848310826) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8389615723) (lf 7674674278363839266836) (lf 8389615723) (lf 8389615723))) (node (node (lf 48930482233365) (lf 1008913529384468508) (lf 48930482233365) (lf 48930482233365)) (node (lf 32439015923739) (lf 12818571352) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345474209) (lf 1099000916973879352) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658067577) (lf 765703199339659302) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000375941) (lf 3260715) (lf 108857557303344) (lf 10000375941)) (node (lf 1269903) (lf 9150368766067990708240) (lf 1269903) (lf 1269903)) (node (lf 15570960582) (lf 860277698713649172) (lf 15570960582) (lf 15570960582)) (node (lf 16846250155) (lf 134148204101727) (lf 16846250155) (lf 16846250155))) (node (node (lf 1206973497100812292) (lf 3408215) (lf 1044936275868319800) (lf 1206973497100812292)) (node (lf 12416508041) (lf 105563585773596) (lf 12416508041) (lf 12416508041)) (node (lf 63227757748243) (lf 105014367191076) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549861) (lf 765688905688498188) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 138552290541646) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029609626) (lf 6376063024) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 9003001981259928535060) (lf 2072701) (lf 2072701))) (node (node (lf 720660063086346376) (lf 13087801408) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222026781) (lf 801715506838388744) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 1004418178912763974) (lf 1876163) (lf 1876163)) (node (lf 1157563659344150720) (lf 8560118003799113007142) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 115455969345584) (lf 11208302727)) (node (lf 6509830169) (lf 8265006115321614434320) (lf 6509830169) (lf 6509830169)) (node (lf 14698504331) (lf 1004411578487455764) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 6936723444023752441864) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973575) (lf 3318163) (lf 8560280145480326545468) (lf 1140973575)) (node (lf 10994736881380117200906) (lf 9150593952646429409308) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832787605) (lf 909832139229970470) (lf 14832787605) (lf 14832787605)) (node (lf 16577880247) (lf 936825694213242892) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243008891726479364) (lf 837759150552727568) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 93696104730989123407757334) (lf 9298276005921082507318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810651) (lf 1004403883919212594) (lf 1810651) (lf 1810651)) (node (lf 141304224719037) (lf 90165859450916) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698127515) (lf 864791194952532022) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 1004423672310235144) (lf 516155) (lf 516155)) (node (lf 893029) (lf 1004423676739420234) (lf 893029) (lf 893029)) (node (lf 3260681) (lf 828755793683021866) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 9518673074317735018500) (lf 3424537) (lf 8560280135584721895466) (lf 9518673074317735018500)) (node (lf 86322065875085) (lf 1135020366734786638) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 122604942131212) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 122609640079442) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731907717) (lf 3227973) (lf 8560226096787239862322) (lf 9731907717)) (node (lf 1351843) (lf 9150368770466037219352) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929432590) (lf 122606552743972) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986896979) (lf 7674674271766769500168) (lf 7986896979) (lf 7986896979))) (node (node (lf 44531361898505) (lf 3244397) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189349415) (lf 9150449847353957941294) (lf 26941189349415) (lf 26941189349415)) (node (lf 103367511432038939215052822) (lf 860290894329774122) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456441) (lf 846758097833033748) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642899) (lf 963877532842246168) (lf 14429642899) (lf 14429642899)) (node (lf 12416639129) (lf 8265123247394833252438) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 936849883938816056) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 8117504231320823922724) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 990893079265738800) (lf 1409359877)) (node (lf 516129) (lf 6420151563962208682000) (lf 516129) (lf 516129)) (node (lf 15503843527) (lf 122604942458892) (lf 15503843527) (lf 15503843527)) (node (lf 16712016101) (lf 134155384815704) (lf 16712016101) (lf 16712016101))) (node (node (lf 10403029131) (lf 3359055) (lf 7674755362948341383224) (lf 10403029131)) (node (lf 10846928735012479320070) (lf 7896134288639582126104) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465169) (lf 945860936114782244) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867123) (lf 936823496532164616) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7674566190327676371080) (lf 3375481) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3288719377) (lf 136351925076026) (lf 3288719377) (lf 3288719377)) (node (lf 51133398212635) (lf 105015708942384) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255332411) (lf 828743702544842772) (lf 8255332411) (lf 8255332411))) (node (node (lf 48930482233353) (lf 13087653934) (lf 48930482233353) (lf 48930482233353)) (node (lf 94905178124558541550665754) (lf 666607518017028104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9445746397716005126304) (lf 122608163684412) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1056889) (lf 891803990382477350) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1105927) (lf 3408175) (lf 111056580591664) (lf 1105927)) (node (lf 1564823) (lf 105562780467216) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 1004393986301149204) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 7674476113383164837896) (lf 8389501029) (lf 8389501029))) (node (node (lf 10537246859) (lf 3211609) (lf 8560181066288524214332) (lf 10537246859)) (node (lf 15637880997) (lf 123155772080156) (lf 15637880997) (lf 15637880997)) (node (lf 1522279352254488594) (lf 1098968476817285156) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 8121147495) (lf 76971719917580) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 138552827412566) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555816989) (lf 122610311200816) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019261) (lf 747687701318516772) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 828750302635262088) (lf 14362894422) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953559227) (lf 1004403881100640264) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 1004423676470984774) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 8117414160427787976742) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 7248478256) (lf 11208417415)) (node (lf 10805813401) (lf 8043708236831480463376) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478159274122) (lf 1004418175557320724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449976881) (lf 801715503818473480) (lf 7449976881) (lf 7449976881))) (node (node (lf 3154239495) (lf 3473761) (lf 108858899628102) (lf 3154239495)) (node (lf 12550758539) (lf 105564793733166) (lf 12550758539) (lf 12550758539)) (node (lf 14765670548) (lf 1004418176765280294) (lf 14765670548) (lf 14765670548)) (node (lf 9150697582724241866934) (lf 1044912086343942156) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537345173) (lf 927848735286345744) (lf 10537345173) (lf 10537345173)) (node (lf 7010591510958326464662) (lf 9298140900131284402234) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 1004417078058942514) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 1098968476816900132) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111115) (lf 1116992774085738550) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 74774039224328) (lf 1564859) (lf 1564859)) (node (lf 827429) (lf 111057922941002) (lf 827429) (lf 827429)) (node (lf 3195149) (lf 93464394334250) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 846774590507466800) (lf 1335429)) (node (lf 103914654638221) (lf 1008923977362178134) (lf 103914654638221) (lf 103914654638221)) (node (lf 21744091140) (lf 828739303625916428) (lf 21744091140) (lf 21744091140)) (node (lf 16577781959) (lf 122609640243282) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268844169) (lf 3162439) (lf 9003056040948131495986) (lf 10268844169)) (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (node (lf 131405532717255) (lf 860288694903832612) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 8560117987306438590472) (lf 7718199347) (lf 7718199347))) (node (node (lf 44533509398541) (lf 3285391) (lf 44533509398541) (lf 44533509398541)) (node (lf 91277957943850287122169870) (lf 9150548926545760272430) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1108007568553853078) (lf 105014769680426) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284712) (lf 1044916484390125588) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7896026202252887867526) (lf 1135014318682636312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136902151184537) (lf 9150593986731289870426) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827023) (lf 122607895248952) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 990882084149723172) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 909830483788398640) (lf 2483134469)) (node (lf 188431) (lf 8264825971336519286800) (lf 188431) (lf 188431)) (node (lf 15503777927) (lf 1044912086343999500) (lf 15503777927) (lf 15503777927)) (node (lf 7449976939) (lf 1099000919389798492) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3539279) (lf 936849884811231288) (lf 13624270987)) (node (lf 11745419399) (lf 9298122867041077215256) (lf 11745419399) (lf 11745419399)) (node (lf 15101206735) (lf 90166329540644) (lf 15101206735) (lf 15101206735)) (node (lf 1675405039932162148) (lf 9002677717688710758412) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 936836693155217544) (lf 3539321) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 63225878437907) (lf 119859653066816) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961290) (lf 111063492804656) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 9002857866071852417044) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210760) (lf 1116999921649516590) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001394393259) (lf 1004392885984198664) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 1044957721713770556) (lf 942181) (lf 942181)) (node (lf 1056833) (lf 91266713255974) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4764803079) (lf 3522863) (lf 1098989367538040880) (lf 4764803079)) (node (lf 8191210140627507527822) (lf 123154966773776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1486237360290619402) (lf 122605479002132) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 909391) (lf 7674512142180183867400) (lf 909391) (lf 909391))) (node (node (lf 10537279629) (lf 3391835) (lf 8560226102284798001212) (lf 10537279629)) (node (lf 127555698213028) (lf 9297996768450533867548) (lf 127555698213028) (lf 127555698213028)) (node (lf 14430134419) (lf 105014500917286) (lf 14430134419) (lf 14430134419)) (node (lf 7986896951) (lf 7674674273965792755724) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161436819) (lf 734172510832263184) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508531) (lf 136354475212896) (lf 65424767508531) (lf 65424767508531)) (node (lf 1567305453124927516) (lf 7248273456) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727329366077) (lf 765702102512386084) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 15033720928) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 1004411577682149384) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 122608834936902) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 936839989206581286) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3506491) (lf 1098999263142838320) (lf 1122313)) (node (lf 10805780625) (lf 9150593946049359642640) (lf 10805780625) (lf 10805780625)) (node (lf 14832771213) (lf 990873288258060308) (lf 14832771213) (lf 14832771213)) (node (lf 7315726385) (lf 936823494652854280) (lf 7315726385) (lf 7315726385))) (node (node (lf 11745239183) (lf 3162467) (lf 8560280153176907939914) (lf 11745239183)) (node (lf 8633913991695749628042) (lf 123156980039726) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16376365204) (lf 1044940128051331110) (lf 16376365204) (lf 16376365204)) (node (lf 70926621122649) (lf 1044912086612508684) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1237015) (lf 1008913528579162128) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8043744292016778559552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 990896933328093234) (lf 15101304989) (lf 15101304989)) (node (lf 1056887) (lf 7674674287159932289060) (lf 1056887) (lf 1056887))) (node (node (lf 15944730714125) (lf 927847087293972544) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222010417) (lf 1099000913752653832) (lf 35738222010417) (lf 35738222010417)) (node (lf 134155989721252) (lf 114362027802704) (lf 134155989721252) (lf 134155989721252)) (node (lf 3326221) (lf 1098971775351783466) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 828755795830571050) (lf 90117)) (node (lf 51129237020685) (lf 963883580894396494) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197728441) (lf 738667311078342668) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 1044949469739343952) (lf 7047274535) (lf 7047274535))) (node (node (lf 1188963496369373188) (lf 3440961) (lf 828760193877082162) (lf 1188963496369373188)) (node (lf 15101075617) (lf 8264843990133075312664) (lf 15101075617) (lf 15101075617)) (node (lf 14765605004) (lf 81371108990996) (lf 14765605004) (lf 14765605004)) (node (lf 13577380159482921549872) (lf 6789203534629336137736) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 13892706439) (lf 3342691) (lf 1098992666073202768) (lf 13892706439)) (node (lf 103365502861452) (lf 8264961095818015064110) (lf 103365502861452) (lf 103365502861452)) (node (lf 48934106488855) (lf 1098983323579875366) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950943320) (lf 738671708655091732) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691175955) (lf 10200834072) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023577) (lf 8043744299713359953998) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810589) (lf 122607492759602) (lf 1810589) (lf 1810589)) (node (lf 974943) (lf 846766895805202468) (lf 974943) (lf 974943)))) (node (node (node (lf 1204363) (lf 3408159) (lf 97863783039024) (lf 1204363)) (node (lf 6936696433977169445004) (lf 1117012567442522202) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834057990151) (lf 936825694683004940) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121032807) (lf 127550328922200) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812045835) (lf 3342663) (lf 7748479288848530505784) (lf 1812045835)) (node (lf 1351813) (lf 136349643374616) (lf 1351813) (lf 1351813)) (node (lf 8191291231262545068174) (lf 891802892548751396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 7748479262460251439112) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072140) (lf 3506545) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 855780147877691534) (lf 117659958689846) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769369) (lf 1044957720505810986) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410180968632) (lf 6936804515414115024916) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 48929945346057) (lf 927831143905607708) (lf 48929945346057) (lf 48929945346057)) (node (lf 67624059232307) (lf 122608834625599) (lf 67624059232307) (lf 67624059232307)) (node (lf 106390194929471084095537184) (lf 101162318291000) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 990882085223497764) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 1044938474622779440) (lf 9463472261)) (node (lf 1564833) (lf 95667175669776) (lf 1564833) (lf 1564833)) (node (lf 14027382921) (lf 1098983321835044876) (lf 14027382921) (lf 14027382921)) (node (lf 16040943819) (lf 1099005860212703327) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3293523) (lf 1044936275599753272) (lf 1155085)) (node (lf 12416508069) (lf 95667980976156) (lf 12416508069) (lf 12416508069)) (node (lf 1728595) (lf 1044940127917113380) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 747674507178983436) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422773267) (lf 3416479) (lf 3422773267) (lf 3422773267)) (node (lf 133603213631667) (lf 119860592590926) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 122609640030256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 1044916484390453268) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715631349909) (lf 13087752250) (lf 101715631349909) (lf 101715631349909)) (node (lf 9224227824150619963546) (lf 105012487651336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 936857580520210502) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 6936804525309719674918) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4765048839) (lf 3309875) (lf 1098992666072973360) (lf 4765048839)) (node (lf 6509830173) (lf 9297996761853464100880) (lf 6509830173) (lf 6509830173)) (node (lf 15772278987) (lf 1004403881905946644) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 738665111585325064) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286285) (lf 3244381) (lf 1044938474623008828) (lf 1286285)) (node (lf 58827831894059) (lf 8265105201110486532124) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605092909203) (lf 1004403883113906214) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 7674692288364302270476) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182728842672787832836) (lf 13087408144) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 8265105215404137693238) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101305051) (lf 134148203995184) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658288700) (lf 909817289648767012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 16912449571) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730652) (lf 105012487979016) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 860261) (lf 111063492919370) (lf 860261) (lf 860261)) (node (lf 3178761) (lf 1044926380263669798) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 936842188229836842) (lf 155655)) (node (lf 85837127537679366701088780) (lf 1008919579315667022) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231151776) (lf 1004393985764278284) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 1098992666073096272) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268778631) (lf 3547567) (lf 8117414167024857743410) (lf 10268778631)) (node (lf 319523) (lf 7084333434206809341976) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 860280998322323492) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986913395) (lf 6936804508817045258248) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 3309929) (lf 1099005860212703320) (lf 9346855575561)) (node (lf 103365502861452) (lf 9297996778346138517550) (lf 103365502861452) (lf 103365502861452)) (node (lf 103367511432038939215151174) (lf 860285396771553322) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445145505848) (lf 6789167512429386874900) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282175639) (lf 864780748853870616) (lf 12282175639) (lf 12282175639)) (node (lf 12953526455) (lf 8265123242996786741326) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 891813887665029176) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 891802893421166628) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 936849882931986480) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 1135030264486920288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468229559387742214) (lf 76971720040460) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16712016103) (lf 7248535640) (lf 16712016103) (lf 16712016103))) (node (node (lf 2885902347) (lf 3260747) (lf 9002857885863061717048) (lf 2885902347)) (node (lf 56628540203047) (lf 8043645190834743672856) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 936853736860024868) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 9002857859474782650376) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697043081) (lf 3277173) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959233624260750) (lf 105565599039546) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 1099000916034355242) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 7748461254658811691028) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 1116999920441557020) (lf 31337759285257) (lf 31337759285257)) (node (lf 67623924949035) (lf 127558314950719) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564942032) (lf 936852082962071612) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1056893) (lf 801731996492890150) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 1044943972181000240) (lf 11074117765)) (node (lf 1564827) (lf 9297942718657935556624) (lf 1564827) (lf 1564827)) (node (lf 13960265864) (lf 1004392886789505044) (lf 13960265864) (lf 13960265864)) (node (lf 15772246187) (lf 134155384815724) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206980094371930122) (lf 3424599) (lf 9003056044246666379320) (lf 1206980094371930122)) (node (lf 15637880999) (lf 113260167282716) (lf 15637880999) (lf 15637880999)) (node (lf 1522279352254513235) (lf 90167202013220) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 1135043461982863588) (lf 828739301008605196) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376620322978) (lf 119861129461846) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 14965997616) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 1044916484659019796) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 828750302635278484) (lf 13825064995) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723839311931) (lf 1004400582565707784) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 108864469663814) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 828753598149492774) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 1098993765584617520) (lf 13355786375)) (node (lf 4362346513) (lf 9150449830861283524624) (lf 4362346513) (lf 4362346513)) (node (lf 15772246155) (lf 936830092729516052) (lf 15772246155) (lf 15772246155)) (node (lf 1076488969238724782) (lf 765686706665242632) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3154255887) (lf 3375457) (lf 1044938474891575356) (lf 3154255887)) (node (lf 12550791339) (lf 9298275991627431346204) (lf 12550791339) (lf 12550791339)) (node (lf 16443400341) (lf 1004413778718703654) (lf 16443400341) (lf 16443400341)) (node (lf 16577781975) (lf 8117504218126684389388) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243008891927830532) (lf 864780748316999696) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 101717107957927) (lf 9150449853951027707962) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 860290894866645042) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 990882084149395492) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627475) (lf 927841589735833654) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 1044909887320743944) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1044946177043005514) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 846770192460939306) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 990885383758381098) (lf 1106053)) (node (lf 103914386186389) (lf 981902377450422358) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 801717705861644300) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1004423677276291154) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268778629) (lf 3260741) (lf 1044932977064869938) (lf 10268778629)) (node (lf 1368227) (lf 9297942723055982067736) (lf 1368227) (lf 1368227)) (node (lf 114912858300615) (lf 860285396368900132) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986896947) (lf 7748461248061741924360) (lf 7986896947) (lf 7986896947))) (node (node (lf 18143082815497) (lf 3260781) (lf 18143082815497) (lf 18143082815497)) (node (lf 26941189316623) (lf 9298023799943902789678) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108007568553951430) (lf 1004411579963850794) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283577) (lf 936830091722620948) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 981891931351760920) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 9150566962934502342742) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 1004417078461595704) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 8560226089090658467876) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 1044936275599491120) (lf 2483101701)) (node (lf 778273) (lf 83572547584016) (lf 778273) (lf 778273)) (node (lf 13893165191) (lf 990868890211549196) (lf 13893165191) (lf 13893165191)) (node (lf 1908965) (lf 1044957723861254236) (lf 1908965) (lf 1908965))) (node (node (lf 11476770955) (lf 3440975) (lf 936849883469054008) (lf 11476770955)) (node (lf 10847144907794593103878) (lf 8043708241229526974488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6510223377) (lf 945846088077295652) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867109) (lf 1044909887589253128) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 936828446616682632) (lf 3424633) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477585) (lf 138550948364346) (lf 4362477585) (lf 4362477585)) (node (lf 67626072694859) (lf 122607894986800) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 846758099712180244) (lf 8255135803) (lf 8255135803))) (node (node (lf 48932092846089) (lf 878307492130979886) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550600218) (lf 1004384089891045384) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564843680) (lf 990896933999181884) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658034785) (lf 936839987327270950) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1006706695) (lf 3440943) (lf 990902974870536240) (lf 1006706695)) (node (lf 1826967) (lf 113259361976336) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 860280997248581652) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441399517284) (lf 666607514862911496) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537246859) (lf 3277145) (lf 891816087560699964) (lf 10537246859)) (node (lf 15637717129) (lf 136349911810076) (lf 15637717129) (lf 15637717129)) (node (lf 12470512453668972421138) (lf 1099000915631702052) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 8121147479) (lf 990868890009862156) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 127556167467056) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 8560036937906308562980) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269787) (lf 14631067738) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 860290892048072712) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990891) (lf 1044943972181205062) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 8560136018197622521894) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 134148203937840) (lf 13355901063)) (node (lf 10805813393) (lf 8043744265628499492880) (lf 10805813393) (lf 10805813393)) (node (lf 14832771275) (lf 105013293285396) (lf 14832771275) (lf 14832771275)) (node (lf 7449944113) (lf 828737101985349640) (lf 7449944113) (lf 7449944113))) (node (node (lf 5301985295) (lf 3490145) (lf 1098987168515063878) (lf 5301985295)) (node (lf 15772115115) (lf 113261375242286) (lf 15772115115) (lf 15772115115)) (node (lf 134155184259220) (lf 122606687289382) (lf 134155184259220) (lf 134155184259220)) (node (lf 2039929) (lf 76973062422540) (lf 2039929) (lf 2039929))) (node (node (lf 10268876933) (lf 963877532305375248) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 9298167921729048674362) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 1004418177570586674) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606779068) (lf 801730899531415588) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698373275) (lf 1116999922186387510) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 122604674187272) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 122609103372362) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 990885382684278826) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 936846584397054000) (lf 1597573)) (node (lf 103914386137229) (lf 1117010366271782998) (lf 103914386137229) (lf 103914386137229)) (node (lf 21744091140) (lf 1004403881369075724) (lf 21744091140) (lf 21744091140)) (node (lf 16577781927) (lf 1099000918718709842) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268844169) (lf 3211591) (lf 1098976173398786098) (lf 10268844169)) (node (lf 160531180961796) (lf 113259898847256) (lf 160531180961796) (lf 160531180961796)) (node (lf 113813078204559) (lf 828752497765449764) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 828737105475076104) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398537) (lf 3375473) (lf 44533509398537) (lf 44533509398537)) (node (lf 91277957943850287122137102) (lf 9298140893534214635566) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798001593970114710) (lf 122606955724842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 81371108605972) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1253401) (lf 10469269532) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9298276025712291807322) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 1004423675531460664) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 1044925280483475492) (lf 2023663) (lf 2023663)))) (node (node (node (lf 106501) (lf 3211559) (lf 936852081955274800) (lf 106501)) (node (lf 86441664369572614215221262) (lf 9150269686876188377104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486173319) (lf 1044957718492545036) (lf 127007486173319) (lf 127007486173319)) (node (lf 8255283307) (lf 127556167499880) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476885643) (lf 3162451) (lf 9002947957855609290808) (lf 11476885643)) (node (lf 15503581351) (lf 8265123213309972791320) (lf 15503581351) (lf 15503581351)) (node (lf 123709085573265) (lf 122606553071652) (lf 123709085573265) (lf 123709085573265)) (node (lf 1675407238955417700) (lf 738667307924226060) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 11289668611578869858322) (lf 123158187999296) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104576584825608357357961242) (lf 122609103093808) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 936830092259754004) (lf 16980598971) (lf 16980598971))) (node (node (lf 84122774184073) (lf 12214255651) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260109979) (lf 860278797419986952) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 105015977803836) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 1098969576328527910) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617368583) (lf 3162419) (lf 114355115524144) (lf 2617368583)) (node (lf 1318945) (lf 136349106503696) (lf 1318945) (lf 1318945)) (node (lf 1486246156383641610) (lf 801722103908155412) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 909359) (lf 9002677715489687502856) (lf 909359) (lf 909359))) (node (node (lf 1187981) (lf 3440987) (lf 936852083834486844) (lf 1187981)) (node (lf 127554490237064) (lf 8265006121918684200988) (lf 127554490237064) (lf 127554490237064)) (node (lf 16309248211) (lf 122606686961702) (lf 16309248211) (lf 16309248211)) (node (lf 7986798647) (lf 828739303156154380) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 878287698908119056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 138553498501216) (lf 31339772698647) (lf 31339772698647)) (node (lf 12839492374438441861148) (lf 12818677808) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329235005) (lf 801730896981262372) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 15033983072) (lf 6107144219) (lf 6107144219)) (node (lf 12953559197) (lf 909801897895477256) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 1098987168514957382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 990883183661350950) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271623) (lf 3522875) (lf 127550597431344) (lf 13745036271623)) (node (lf 12953329817) (lf 85772107743256) (lf 12953329817) (lf 12953329817)) (node (lf 14765654218) (lf 1004423673115541524) (lf 14765654218) (lf 14765654218)) (node (lf 8657936433) (lf 74772696662024) (lf 8657936433) (lf 8657936433))) (node (node (lf 13892722831) (lf 3195235) (lf 1044949469739286608) (lf 13892722831)) (node (lf 12684976293) (lf 136351119769646) (lf 12684976293) (lf 12684976293)) (node (lf 1761367) (lf 1044926379995160614) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 9003056020057410568204) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1677910035) (lf 1116999919636250640) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 8265105220901695832128) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 1004423675128807474) (lf 16980386013) (lf 16980386013)) (node (lf 1056879) (lf 828752497295687716) (lf 1056879) (lf 1056879))) (node (node (lf 33537051025429) (lf 963875884313002048) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788228421268288241696) (lf 860268902083624972) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 114355585351760) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 8560090984400371990570) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 8560118005998136262698) (lf 155653)) (node (lf 51131384569877) (lf 963883583041880142) (lf 51131384569877) (lf 51131384569877)) (node (lf 869299194305118368) (lf 1004392886252634124) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449927719) (lf 1044957723055947856) (lf 7449927719) (lf 7449927719))) (node (node (lf 1188963496839159814) (lf 3473729) (lf 8560118010396182773810) (lf 1188963496839159814)) (node (lf 8265006124671490523280) (lf 9297861658262689251352) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14765654156) (lf 122605479493652) (lf 14765654156) (lf 14765654156)) (node (lf 13577380159482921353264) (lf 6936777487219280986120) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 13892968591) (lf 3178857) (lf 1044956066809086040) (lf 13892968591)) (node (lf 12617859236) (lf 9297978763947629002798) (lf 12617859236) (lf 12617859236)) (node (lf 65426781003847) (lf 1099000915765919782) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943288) (lf 9002749779680795328532) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 10939990040) (lf 5838921751) (lf 5838921751)) (node (lf 1405158271937331224) (lf 8265105228598277226574) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16980353181) (lf 1099000916571226162) (lf 16980353181) (lf 16980353181)) (node (lf 909407) (lf 8560136017098110894116) (lf 909407) (lf 909407)))) (node (node (node (lf 1335435) (lf 3440927) (lf 1098976173398310960) (lf 1335435)) (node (lf 8117288054694580748428) (lf 1117015863829921888) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1468229559387799623) (lf 1004417075508805644) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 8121032805) (lf 127558314950744) (lf 8121032805) (lf 8121032805))) (node (node (lf 2885787659) (lf 3162443) (lf 846777890921480248) (lf 2885787659)) (node (lf 1876133) (lf 138548666662936) (lf 1876133) (lf 1876133)) (node (lf 8781650092566125297806) (lf 1004411579561197604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 846751502642413576) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072136) (lf 3539313) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1071961176664260774) (lf 123157516910646) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1549304248956297302) (lf 105014769844266) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2056315) (lf 7305739396888977145876) (lf 2056315) (lf 2056315))) (node (node (lf 18143619751945) (lf 963877533110681628) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064422427) (lf 122609505796159) (lf 33539064422427) (lf 33539064422427)) (node (lf 106390194929471084095471648) (lf 122607895412792) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 1044925280752042020) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 103361341259824) (lf 10000343173)) (node (lf 1826977) (lf 6715398548333900709904) (lf 1826977) (lf 1826977)) (node (lf 15637995657) (lf 1098955282677751820) (lf 15637995657) (lf 15637995657)) (node (lf 16040943787) (lf 1099005867393450088) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559947) (lf 3342675) (lf 101162318233656) (lf 15944059559947)) (node (lf 11208532105) (lf 100066027552796) (lf 11208532105) (lf 11208532105)) (node (lf 63228026216531) (lf 1044925280483532836) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980582645) (lf 6789149493632830849036) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570256915) (lf 3506557) (lf 5570256915) (lf 5570256915)) (node (lf 133602945163411) (lf 123159127523406) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 5906096176) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 81371108933652) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094446217) (lf 12885426211) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227823600260169882) (lf 74773166424072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1004417079401119814) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 7674674288259443916838) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9597689991) (lf 3326259) (lf 115454627168304) (lf 9597689991)) (node (lf 2214797329) (lf 7600923328666862616592) (lf 2214797329) (lf 2214797329)) (node (lf 13893197963) (lf 860290892853379092) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 747672308155727880) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 3277149) (lf 103361341489212) (lf 1171471)) (node (lf 10994736881380318601250) (lf 9298122869240100470812) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8929206034056095482002) (lf 860290894061338662) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 846753701665669132) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243008891927830546) (lf 819744752043212816) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 65424633159703) (lf 8265123229802647207990) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103322218715) (lf 134155384815664) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 936838887815643172) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 16912769148) (lf 10537361547) (lf 10537361547)) (node (lf 1564735) (lf 122604674023432) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 122609103208522) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 1098969576329019430) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 8560235099588448108586) (lf 155659)) (node (lf 85837127663781805736280084) (lf 1117005968225271886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231119008) (lf 860280996711710732) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 1099000918584492112) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268778631) (lf 3178821) (lf 8560136024794692288562) (lf 10268778631)) (node (lf 352291) (lf 7895990173451506008088) (lf 352291) (lf 352291)) (node (lf 43435743043599) (lf 1004396186398179364) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679251) (lf 7305739390291907379208) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175854093) (lf 3178861) (lf 134148204101720) (lf 26939175854093)) (node (lf 12617810060) (lf 7896071250339426730030) (lf 12617810060) (lf 12617810060)) (node (lf 103366625961301253300994070) (lf 860288695306485802) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955257345633878072) (lf 9002776801278559600660) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429659287) (lf 927848735823216664) (lf 14429659287) (lf 14429659287)) (node (lf 106115288719513) (lf 9150566958536455831630) (lf 106115288719513) (lf 106115288719513)) (node (lf 778331) (lf 1004411580903374904) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 909817290588504100) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3178789) (lf 945857082320945200) (lf 1089541)) (node (lf 8117414157133615890572) (lf 1135043458626453624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736550504854511622) (lf 105012756414476) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1908967) (lf 14966161496) (lf 1908967) (lf 1908967))) (node (node (lf 5033517067) (lf 3293515) (lf 8560181064089500958776) (lf 5033517067)) (node (lf 56628003266567) (lf 8265006119719660945432) (lf 56628003266567) (lf 56628003266567)) (node (lf 6510223439) (lf 936838888822538276) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 936823495189987336) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114909770817677) (lf 3309941) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737416622097) (lf 119859250413626) (lf 35737416622097) (lf 35737416622097)) (node (lf 51133398278219) (lf 105015306240048) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 8117396136133673811988) (lf 8389615675) (lf 8389615675))) (node (node (lf 48929945329673) (lf 11677319203) (lf 48929945329673) (lf 48929945329673)) (node (lf 67623924949019) (lf 860264503768612872) (lf 67623924949019) (lf 67623924949019)) (node (lf 1013431976714698912) (lf 945860937725395004) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658067553) (lf 828753594659766310) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074183301) (lf 3326251) (lf 108858899480624) (lf 11074183301)) (node (lf 1826971) (lf 100065222246416) (lf 1826971) (lf 1826971)) (node (lf 15570878600) (lf 860278798225293332) (lf 15570878600) (lf 15570878600)) (node (lf 1126030764498567338) (lf 6051162634893771505672) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1206980094170578948) (lf 3490135) (lf 1098979471933669432) (lf 1206980094170578948)) (node (lf 15637733513) (lf 117658213859356) (lf 15637733513) (lf 15637733513)) (node (lf 1522266157846519826) (lf 122606553235492) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 2023543) (lf 846753699786522636) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177395601554) (lf 123159664394326) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 120959097602096) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 9003056024455457079316) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 828746454143238280) (lf 13825761358) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570860061) (lf 828737102455177224) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 108858027212870) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 7305757421183091310630) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 120952453791792) (lf 11208351879)) (node (lf 6509830161) (lf 9298023783451228373008) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 1004417076045676564) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449976937) (lf 6789167505832317108232) (lf 7449976937) (lf 7449976937))) (node (node (lf 5301739535) (lf 3408225) (lf 9003056046445689634876) (lf 5301739535)) (node (lf 11745452171) (lf 100067235512366) (lf 11745452171) (lf 11745452171)) (node (lf 16443482261) (lf 936839988334166054) (lf 16443482261) (lf 16443482261)) (node (lf 16577781943) (lf 8560226075896518934540) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 878307490117713936) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 9298023806540972556346) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 1004411580500721714) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975708) (lf 1044925280483147812) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 963870386754863158) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 1044957718224109576) (lf 516143) (lf 516143)) (node (lf 958565) (lf 1044946171204460618) (lf 958565) (lf 958565)) (node (lf 3326217) (lf 936842186350526506) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1044928579286925354) (lf 1138821)) (node (lf 103914386186381) (lf 981902379597906006) (lf 103914386186381) (lf 103914386186381)) (node (lf 2654308) (lf 1004400582834143244) (lf 2654308) (lf 2654308)) (node (lf 16040911047) (lf 1044950569250971730) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778629) (lf 3293509) (lf 8560280139982768406578) (lf 10268778629)) (node (lf 1400995) (lf 100065759117336) (lf 1400995) (lf 1400995)) (node (lf 114912858300559) (lf 801730900001177636) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255332435) (lf 828737104132898824) (lf 8255332435) (lf 8255332435))) (node (node (lf 26939175837705) (lf 3309933) (lf 26939175837705) (lf 26939175837705)) (node (lf 25841409253391) (lf 7896134300734210031662) (lf 25841409253391) (lf 25841409253391)) (node (lf 999917328870719638) (lf 1004417077522071594) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641238713) (lf 81369766428692) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 1008913529116033048) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 9298140915524447191126) (lf 12953526425) (lf 12953526425)) (node (lf 1827035) (lf 1004418177973239864) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 936838889694953508) (lf 2056431) (lf 2056431)))) (node (node (node (lf 73733) (lf 3309861) (lf 101162317971504) (lf 73733)) (node (lf 221207) (lf 7084234350616960499728) (lf 221207) (lf 221207)) (node (lf 15503909063) (lf 1004423672578670604) (lf 15503909063) (lf 15503909063)) (node (lf 2040041) (lf 120953527591004) (lf 2040041) (lf 2040041))) (node (node (lf 13624254603) (lf 3457359) (lf 8117504242315940200504) (lf 13624254603)) (node (lf 10847144912192639614982) (lf 8043744270026546003992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712335) (lf 1004418176631062564) (lf 1712335) (lf 1712335)) (node (lf 13724936103172250681444) (lf 666609713886167052) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 936836693155233932) (lf 3449251) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1466419) (lf 113262583201856) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 105015977410608) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599027) (lf 8560136008302017871892) (lf 16980599027) (lf 16980599027))) (node (node (lf 84626873552489231146975240) (lf 927848737299611694) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124557991190806554) (lf 860277697908342792) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843877) (lf 1004423675799896124) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 91265371078694) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1543577607) (lf 3457327) (lf 1044946171204288560) (lf 1543577607)) (node (lf 1564815) (lf 117657408552976) (lf 1564815) (lf 1564815)) (node (lf 50033081278475) (lf 1004396185324437524) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 6789068426640514777096) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 3342681) (lf 8560199080687033729084) (lf 1155211)) (node (lf 15637880969) (lf 138548935098396) (lf 15637880969) (lf 15637880969)) (node (lf 14698602707) (lf 860280998456541222) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 76973062094860) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 136354072559706) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 127550328922160) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492573) (lf 747687705345048612) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1946378259) (lf 14631329882) (lf 1946378259) (lf 1946378259)) (node (lf 12685107357) (lf 846751503112175624) (lf 12685107357) (lf 12685107357)) (node (lf 1925315) (lf 1044957722384859206) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 846767996659007526) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 1044956066809086000) (lf 13356032135)) (node (lf 12953329821) (lf 8265105194513416765456) (lf 12953329821) (lf 12953329821)) (node (lf 14027415693) (lf 81370236518420) (lf 14027415693) (lf 14027415693)) (node (lf 8657936489) (lf 846751500763267080) (lf 8657936489) (lf 8657936489))) (node (node (lf 9731956875) (lf 3514795) (lf 1044946171204403274) (lf 9731956875)) (node (lf 15771984011) (lf 117659421818926) (lf 15771984011) (lf 15771984011)) (node (lf 16376283284) (lf 990896932522786854) (lf 16376283284) (lf 16376283284)) (node (lf 66528440295513) (lf 1098955282677694476) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10537312389) (lf 981891930814890000) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 7896134310629814681664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843421) (lf 105015306551346) (lf 1843421) (lf 1843421)) (node (lf 1139548161054572732) (lf 9002812838871671652388) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8043618171440365453450) (lf 927843788759089210) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 1098983321566609416) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 945870277333106768) (lf 15638241445) (lf 15638241445)) (node (lf 3260685) (lf 1044928579018031146) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 945853783786012720) (lf 1138823)) (node (lf 121506572181645) (lf 1117010368419266646) (lf 121506572181645) (lf 121506572181645)) (node (lf 21744091140) (lf 891789698409218060) (lf 21744091140) (lf 21744091140)) (node (lf 15503777959) (lf 120959097602136) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187977) (lf 3227975) (lf 7305757431078695960632) (lf 1187977)) (node (lf 160535408844834) (lf 117657945423896) (lf 160535408844834) (lf 160535408844834)) (node (lf 131405532717199) (lf 1004403882979688484) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 9002839845076273135624) (lf 16846332147) (lf 16846332147))) (node (node (lf 82208726765350394861289480) (lf 3441009) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 96218744414351) (lf 9150593962542034059310) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526963769431) (lf 990896932791222314) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284664) (lf 1098959680723877908) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13745439023113) (lf 10940022812) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780440) (lf 9298276029010826690656) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332555800657) (lf 1044936275599810616) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023647) (lf 90167201955876) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 945859281344233520) (lf 2483200005)) (node (lf 1319067) (lf 85771570872336) (lf 1319067) (lf 1319067)) (node (lf 127008023044231) (lf 105012756578316) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742795) (lf 127550597431391) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624369291) (lf 3195219) (lf 8560235107285029503032) (lf 13624369291)) (node (lf 12282290311) (lf 9150566928849641881624) (lf 12282290311) (lf 12282290311)) (node (lf 1843409) (lf 990896932388569124) (lf 1843409) (lf 1843409)) (node (lf 139104933028083) (lf 6789140486433576091660) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 136352327729216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357895706) (lf 114355585286192) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 8560226080294565445652) (lf 16846315739) (lf 16846315739))) (node (node (lf 101715094462613) (lf 12215148598) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010609527555859234970) (lf 747672311309844488) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 122608163848252) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 8560090982201348735014) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764852231) (lf 3195187) (lf 990906273405468720) (lf 4764852231)) (node (lf 2214830105) (lf 138548129792016) (lf 2214830105) (lf 2214830105)) (node (lf 1486246157188947978) (lf 1004400583371014164) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7449927759) (lf 738665108900970504) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537246853) (lf 3490139) (lf 8117513251714218213436) (lf 10537246853)) (node (lf 127555698213000) (lf 7896134290838605381660) (lf 127555698213000) (lf 127555698213000)) (node (lf 14698569875) (lf 860285396503117862) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 8560117989505461846028) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 878297594512916496) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 138555109113976) (lf 65424767508519) (lf 65424767508519)) (node (lf 1567320846287716380) (lf 7248535600) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68726792364093) (lf 828752495148138532) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644179) (lf 16643981347) (lf 3959644179) (lf 3959644179)) (node (lf 16980123837) (lf 936823495659749384) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 1099000917913403462) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 1044926379995103270) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271621) (lf 3350935) (lf 1099005860212703280) (lf 13745036271621)) (node (lf 15100813465) (lf 7084252369413516525592) (lf 15100813465) (lf 15100813465)) (node (lf 120960239353996) (lf 1044940126843371540) (lf 120960239353996) (lf 120960239353996)) (node (lf 7315529777) (lf 990866690986606600) (lf 7315529777) (lf 7315529777))) (node (node (lf 11745222795) (lf 3228003) (lf 114356457766992) (lf 11745222795)) (node (lf 11476967565) (lf 138550143057966) (lf 11476967565) (lf 11476967565)) (node (lf 48934106587207) (lf 1044957720237375526) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 1098955282677858316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910023) (lf 1134996725959720976) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558553) (lf 9150548936441364922432) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304989) (lf 1044940128856637490) (lf 15101304989) (lf 15101304989)) (node (lf 1056863) (lf 8560118002699601379364) (lf 1056863) (lf 1056863))) (node (node (lf 51129237069837) (lf 1008911880586788928) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788228421268288176160) (lf 666609717040283660) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449944167) (lf 122609505861712) (lf 7449944167) (lf 7449944167)) (node (lf 3440913) (lf 9002812842170206535722) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 8560136020396645777450) (lf 286725)) (node (lf 51131384569869) (lf 981897979403911246) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151800) (lf 860278797688422412) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 114356457824336) (lf 7986798663) (lf 7986798663))) (node (node (lf 1188963496839159812) (lf 3506497) (lf 828760195219259442) (lf 1188963496839159812)) (node (lf 1335331) (lf 95667712540696) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 860278799299035172) (lf 1695823) (lf 1695823)) (node (lf 13577380159482652917808) (lf 801715507710803976) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 120953527566424) (lf 7600842263877932630150)) (node (lf 11409850508) (lf 8043618181331607306286) (lf 11409850508) (lf 11409850508)) (node (lf 47834326425623) (lf 105014769352746) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 6936723450620822208532) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268893331) (lf 13087473688) (lf 10268893331) (lf 10268893331)) (node (lf 1405189058732695606) (lf 9150548944137946316878) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16980353181) (lf 860290895269298232) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 891802892078989348) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335443) (lf 3473695) (lf 846777889042399280) (lf 1335443)) (node (lf 8117414157133615939732) (lf 1117015865977405536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1468220762757849094) (lf 945832893937762316) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1621361843598311524) (lf 7248478271) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 5033271307) (lf 3195211) (lf 8560136028093227171896) (lf 5033271307)) (node (lf 1368103) (lf 7600923333064909127704) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 909832139095752740) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 8560136001704948105224) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849055752) (lf 3178869) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1071961176664260750) (lf 136351656640566) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549291054346977304) (lf 122606955888682) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8389615731) (lf 7453313349478921994260) (lf 8389615731) (lf 8389615731))) (node (node (lf 31338296188949) (lf 1008895937198424092) (lf 31338296188949) (lf 31338296188949)) (node (lf 67624059232299) (lf 14965997631) (lf 67624059232299) (lf 67624059232299)) (node (lf 106390194929471083827036192) (lf 1098983324787834936) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105473) (lf 1098968476817391652) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3244331) (lf 1098981670956531760) (lf 11074084997)) (node (lf 1269911) (lf 7895990169053459496976) (lf 1269911) (lf 1269911)) (node (lf 15638077577) (lf 1099000914021089292) (lf 15638077577) (lf 15638077577)) (node (lf 16846250187) (lf 134153237332076) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 3359063) (lf 990893080339775544) (lf 15944059559941)) (node (lf 15637733541) (lf 102265050841116) (lf 15637733541) (lf 15637733541)) (node (lf 50033618214931) (lf 1044957720103157796) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114405) (lf 7674593209172499939340) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570453523) (lf 3539325) (lf 5570453523) (lf 5570453523)) (node (lf 133603213598867) (lf 136353267253326) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 12818513968) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 990873289130475540) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6789122479188201341064) (lf 12886237248) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548349) (lf 122604673695752) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 945864779774967878) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 828753596807315494) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 990907372917112880) (lf 10134560903)) (node (lf 4362346521) (lf 7896071233846752313360) (lf 4362346521) (lf 4362346521)) (node (lf 15772377291) (lf 891794096455729172) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 6789149491433807593480) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973579) (lf 3342685) (lf 1098981670956761148) (lf 1140973579)) (node (lf 10994736874783047434250) (lf 9150566931048665137180) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443482323) (lf 1004411579695415334) (lf 16443482323) (lf 16443482323)) (node (lf 16577880279) (lf 8560136003903971360780) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243006692703223812) (lf 878301992559493136) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104730989123407855638) (lf 9298167919530025418806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 860288695843356722) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245757) (lf 945846087204601892) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550643867) (lf 16913031292) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 990866691188293640) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 990902975072010314) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 801734195516145706) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286731) (lf 3375385) (lf 1044928579018358826) (lf 286731)) (node (lf 85837127663781805736280076) (lf 1117005970372755534) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 105012756086796) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 115461539430482) (lf 16577798375) (lf 16577798375))) (node (node (lf 1122439) (lf 3195205) (lf 9002857882564526833714) (lf 1122439)) (node (lf 417827) (lf 8264925054926368129048) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465358) (lf 105014366699556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 7453313342881852227592) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175854089) (lf 3195245) (lf 1099005860212736104) (lf 26939175854089)) (node (lf 1433647) (lf 8265006131814288850990) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 1004403883382341674) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554745) (lf 828743699055116308) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159251) (lf 963859940656201752) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 9298140911126400680014) (lf 136902151184567) (lf 136902151184567)) (node (lf 778327) (lf 1004413779926663224) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 936838888352776228) (lf 2105567) (lf 2105567)))) (node (node (node (lf 872488965) (lf 3195173) (lf 101160975794224) (lf 872488965)) (node (lf 270351) (lf 5756068777307456864272) (lf 270351) (lf 270351)) (node (lf 14430101703) (lf 76972190007308) (lf 14430101703) (lf 14430101703)) (node (lf 16712016101) (lf 134153237332056) (lf 16712016101) (lf 16712016101))) (node (node (lf 9597722763) (lf 3342667) (lf 891813888537444408) (lf 9597722763)) (node (lf 56628540137479) (lf 9150449835259330035736) (lf 56628540137479) (lf 56628540137479)) (node (lf 53331750412305) (lf 1004417077119418404) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 8560226073697495678984) (lf 2007157) (lf 2007157))) (node (node (lf 720655664502898824) (lf 3252619) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362477615) (lf 123157785346106) (lf 4362477615) (lf 4362477615)) (node (lf 67626206978123) (lf 122607492284464) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332443) (lf 8560117993903508357140) (lf 8255332443) (lf 8255332443))) (node (node (lf 48932092846101) (lf 11678277678) (lf 48932092846101) (lf 48932092846101)) (node (lf 94902964506261946789871642) (lf 630578720997998600) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1153045214564941984) (lf 105015977639996) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 846767993437683750) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 738671712145571973) (lf 3359023) (lf 936859778536783920) (lf 738671712145571973)) (node (lf 1237135) (lf 102264245534736) (lf 1237135) (lf 1237135)) (node (lf 15570960520) (lf 747678908379611156) (lf 15570960520) (lf 15570960520)) (node (lf 8389501035) (lf 6789032397843495747592) (lf 8389501035) (lf 8389501035))) (node (node (lf 1206980094371930116) (lf 3178841) (lf 8117459208518689669180) (lf 1206980094371930116)) (node (lf 12416491657) (lf 119857237147676) (lf 12416491657) (lf 12416491657)) (node (lf 1522279351986053138) (lf 1098983323445657636) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 8121147507) (lf 936825693676109836) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 1089973376418857106) (lf 136353804124246) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057755) (lf 120952655151152) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019293) (lf 1098959680724369428) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 828750302635278472) (lf 13826023502) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311901) (lf 828737104602660872) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 122608834773062) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 7674692302657953431590) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3178809) (lf 127550328864816) (lf 13355835527)) (node (lf 6510092321) (lf 7896134284241535614992) (lf 6510092321) (lf 6510092321)) (node (lf 120410416439435) (lf 945837291984273428) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449976913) (lf 765686710691774472) (lf 7449976913) (lf 7449976913))) (node (node (lf 3154239499) (lf 3440993) (lf 1044943972181147718) (lf 3154239499)) (node (lf 15772016811) (lf 102266258800686) (lf 15772016811) (lf 15772016811)) (node (lf 16376365266) (lf 1004417077253636134) (lf 16376365266) (lf 16376365266)) (node (lf 16577650871) (lf 936825695555420172) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312403) (lf 927831143100301328) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 9150566947541339553850) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353243) (lf 936846585403932722) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975676) (lf 90167201628196) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627467) (lf 1008913531129298998) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 105012488142856) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 1044957722653294666) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 945849385739485226) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 828760191729549360) (lf 1204357)) (node (lf 103914654638229) (lf 1008923975214694486) (lf 103914654638229) (lf 103914654638229)) (node (lf 2654212) (lf 860288693293219852) (lf 2654212) (lf 2654212)) (node (lf 16040911015) (lf 1044957723190165586) (lf 16040911015) (lf 16040911015))) (node (node (lf 1122437) (lf 3342661) (lf 1044932977333436466) (lf 1122437)) (node (lf 1466531) (lf 102264782405656) (lf 1466531) (lf 1466531)) (node (lf 114912858267791) (lf 1004400584444756004) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255332403) (lf 8117396129536604045320) (lf 8255332403) (lf 8255332403))) (node (node (lf 44531361882121) (lf 3342701) (lf 44531361882121) (lf 44531361882121)) (node (lf 91277957943850287122169894) (lf 8265105211006091182126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108007568553951382) (lf 945860936517435434) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956185273) (lf 990873288056373268) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429905047) (lf 1116999920173121560) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 9298167937122211463254) (lf 16711688377) (lf 16711688377)) (node (lf 1827031) (lf 105015709204536) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 945846087607533604) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1098979471933243440) (lf 1409392645)) (node (lf 778267) (lf 7895891089861657165840) (lf 778267) (lf 778267)) (node (lf 14430036103) (lf 1044940126306500620) (lf 14430036103) (lf 14430036103)) (node (lf 1925227) (lf 122610311331932) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3490127) (lf 8560226100085774745656) (lf 11476787339)) (node (lf 12282355879) (lf 8265105198911463276568) (lf 12282355879) (lf 12282355879)) (node (lf 15101206735) (lf 105014367027236) (lf 15101206735) (lf 15101206735)) (node (lf 13724936103172250681444) (lf 6789068428839538032652) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 936836693155233928) (lf 3506553) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 63225878470707) (lf 117660629778496) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626072629275) (lf 122608163455024) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599019) (lf 846758101054357524) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107210772) (lf 1008913530592428078) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399648939) (lf 738665112055087112) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 1044940129527726140) (lf 876645) (lf 876645)) (node (lf 1056865) (lf 990883183661023270) (lf 1056865) (lf 1056865)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 111057922768944) (lf 2617319431)) (node (lf 1826959) (lf 119856431841296) (lf 1826959) (lf 1826959)) (node (lf 1486246157188972619) (lf 105013292957716) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 909415) (lf 6936642379230459625480) (lf 909415) (lf 909415))) (node (node (lf 10537279629) (lf 3359067) (lf 8117504244514963456060) (lf 10537279629)) (node (lf 101166211170440) (lf 8264961085922410414108) (lf 101166211170440) (lf 101166211170440)) (node (lf 16309215443) (lf 1004396186532397094) (lf 16309215443) (lf 16309215443)) (node (lf 7986896983) (lf 9002812825677532119052) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161240211) (lf 878285499884830736) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796951) (lf 138553095848026) (lf 31339772796951) (lf 31339772796951)) (node (lf 1567320846489067610) (lf 127558314950704) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329366109) (lf 7453250307880231714852) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378251) (lf 15033172003) (lf 1946378251) (lf 1946378251)) (node (lf 16980091067) (lf 891787499385962504) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 108858899685446) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 8560226090190170095654) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 120953527566384) (lf 7305658333200028598407)) (node (lf 15100813469) (lf 9150548910053085855760) (lf 15100813469) (lf 15100813469)) (node (lf 14832722061) (lf 122605479329812) (lf 14832722061) (lf 14832722061)) (node (lf 7315726417) (lf 909801896485978120) (lf 7315726417) (lf 7315726417))) (node (node (lf 9731956871) (lf 3539297) (lf 111057922883658) (lf 9731956871)) (node (lf 102816082649227) (lf 119858445107246) (lf 102816082649227) (lf 102816082649227)) (node (lf 134155184259220) (lf 1004423674323501094) (lf 134155184259220) (lf 134155184259220)) (node (lf 66528440295481) (lf 8560280119092047478796) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 702645114753925252) (lf 1008895936393117712) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 8043708263219759530048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 122607492595762) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609204125884) (lf 7305739405685070168100) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1286173) (lf 1135014320964337722) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1098953083654496264) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 1004418179583852624) (lf 16443547813) (lf 16443547813)) (node (lf 3293453) (lf 93465736511530) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 990889780730806320) (lf 1204359)) (node (lf 121508719730837) (lf 1008926174237950042) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630279) (lf 1004411577950584844) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 122610311200856) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1253513) (lf 3260743) (lf 7453331383668640809016) (lf 1253513)) (node (lf 1315106069256880132) (lf 119856968712216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532684431) (lf 860290893927120932) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 7305757404690416893960) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907356971112272592904) (lf 3457393) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 131403384971431) (lf 102266795671606) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348761) (lf 1004423674591936554) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531563521933496) (lf 6789203541226405904404) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 48929945346069) (lf 13087506460) (lf 48929945346069) (lf 48929945346069)) (node (lf 1531963) (lf 122606552866852) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537232) (lf 1044957721445335096) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023615) (lf 1098968476817227812) (lf 2023615) (lf 2023615)))) (node (node (node (lf 172037) (lf 3260711) (lf 103359999082544) (lf 172037)) (node (lf 1319063) (lf 7084252365015470014480) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 76973062479884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 127558314983528) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3227987) (lf 945857084065988664) (lf 13624500363)) (node (lf 15503646887) (lf 9298140881439586730008) (lf 15503646887) (lf 15503646887)) (node (lf 1712273) (lf 990882084351082532) (lf 1712273) (lf 1712273)) (node (lf 16712114419) (lf 7674584201973245181964) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570207763) (lf 3375485) (lf 5570207763) (lf 5570207763)) (node (lf 11289920815357025861650) (lf 138551351017536) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439179) (lf 122609505796144) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 936830093601931284) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715094462601) (lf 13087719478) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150620029098) (lf 1004393985495842824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 1098983325056270396) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 801732000385220646) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617434119) (lf 3227955) (lf 1044949469739221040) (lf 2617434119)) (node (lf 2214830097) (lf 7084369458605781860368) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694858) (lf 860288693830090772) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7449731119) (lf 6789140484234552836104) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246853) (lf 3539291) (lf 8560235109484052758588) (lf 10537246853)) (node (lf 127555698196616) (lf 8043708243428550230044) (lf 127555698196616) (lf 127555698196616)) (node (lf 16309182611) (lf 1004400584578973734) (lf 16309182611) (lf 16309182611)) (node (lf 16712130803) (lf 828739304498331660) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944596496403) (lf 9663963152) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424767508503) (lf 7896071254737473241142) (lf 65424767508503) (lf 65424767508503)) (node (lf 1567320846489067548) (lf 14966161456) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 114852675792889672658419804) (lf 846766893926055972) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107127827) (lf 16644333688) (lf 6107127827) (lf 6107127827)) (node (lf 139101174472861) (lf 945830694914506760) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315726437) (lf 936859779543466058) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 91266713583654) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9739988966106397196292) (lf 3375425) (lf 134148204101680) (lf 9739988966106397196292)) (node (lf 12953329809) (lf 7895909108658213191704) (lf 12953329809) (lf 12953329809)) (node (lf 13960298636) (lf 1044916484390510612) (lf 13960298636) (lf 13960298636)) (node (lf 7047094321) (lf 74774038839304) (lf 7047094321) (lf 7047094321))) (node (node (lf 13892706443) (lf 3260771) (lf 1044949470007853136) (lf 13892706443)) (node (lf 12684976269) (lf 6863008546213539004462) (lf 12684976269) (lf 12684976269)) (node (lf 65426915254355) (lf 105014501408806) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528305946681) (lf 6789140490831622602772) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691192343) (lf 1135014318145765392) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 9298140903429819285568) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218653) (lf 1044932977064927282) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 828752498637864996) (lf 1007711) (lf 1007711))) (node (node (lf 18143888187405) (lf 1116998271643877440) (lf 18143888187405) (lf 18143888187405)) (node (lf 96718788228421268019740704) (lf 1004384090159480844) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7986815079) (lf 990906273606893648) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 6936804527508742930474) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p35039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2a930c9270d71233647a88cc90d324d4434525f8e8a2d5292ec2eb0779496e0f38222a4b31ae420e9257912a24b292ac13d246d494e13d840aa4a3202c496524f80ea187421f524d820203f4015524b8b161eec2d152498aee16ba78bcf1720820804769511983de4462923c18d246549160ec820ca487098c47b820d103f222c40f523184de48c2920c73b077d169e2c585a6a47f0fcc0c58370a47b23bc499c935126548ee09c888ca4731e2c3c9876ca46f00fc0b3841b908e106a91ac41309e948ce2cb86eb086a1462918c58b0f76168c8d883fca45f104432585da87830fc41e0522d8c7e02942e082e71206213643e884ca457489c1388247044d186e30d86170f4948a617583be867b0a3c19e522784e2071a588c3311621489639d83c0a447180402c86270106459e48587eb91d21faa427d167109d4886075831aa43f182434983630b820ad43f08902a43b09cc1ec858724310f0e1f883c2a4370fc439d83c2a433079c114432987ea0ca290bc3ef04ea101290ac5e30c4d484e19292118cce198c2ed520f89fa14a2906c28d014a0ba2905c44f22561132206c7c7081948262f1841aa40f457c3f75205a40a39cc08b8ecaa40b046408d8e4ea4073c3c73981ad205d4806900920316420e0c593520386fa0e0459e520195462a541bf8a98a3ff01340bb51fd8f261e2439051fb8f561d8a8fcc18d0a2d4546320915123e147de01d8418a3eb08f412381c8a3e70fc434e86a1077d47c614680ad05d147be8f491ed8d3e13c28cac5e90c7e0a34052803b232922564748894a3d708f412381cea3d317dc36548339066059a405c8e91015479e10188fda312469c423c897101b21f4406483d8f821dca3ffc4b304da1edc2c5865b07da03ac1cf88eb11e2252c4908821109e25243ff891f23c60c6c09181250d0a1a1c170860300ae0294017863f0bbe0ba4425884711d224bc3ed88fd107a00442e082b503061b6411d878703a61c941e151e58f8e0a0c20551e38cb60fb419880eb0631478607c813487bf0f7c8efc7c1081547763d783faa3b7162c3db84b30b4910662f48418a2b3179c8ac51d9a3821ef43d251d7881e16642cb843e83a31f1c0e8485b8e221c5c3d245b3815a0b9a09cc93b10b504ce09c8241026507462c982830b6504c607d8130839b073411f81d0a3ab0564272436787d60d9a391c723111d46be1f391aea3a700d420c51d1881e01bc082843ea39f00ac89d834506e947362cb913d0056078c12c51cb90fe47264a5884e8417162c2d2820b238f23b440bc943102d47160c681cea2ef148c8bb51c38d0e459c45851c18e6e1cd42ed51bf8c8619aa8dec3ef0f8a0e3c20651bb87de10328dcc27f027146de0ed853c894b166408284a4a36b1cf426d8546a367162c13791af0b4a46c644388f391ea23ca8d7c26f07fd46b60c5827b071a073a8d5c73303c20ec28d4c6ab02b20d32116c0f904fe04ba115c22b047a08b28cec5c1233a194a8d3c13d02d146963058063085520be14f80810fcb20bc391c93d0fc91c7e391878b0e3d20c68cb8830a34711d422751a1918e252c407519f8eae194a488c89911191f7620a88950fba20d414f47d592221f544488414a33b243449d88f885430a2401c82a0a33710648ccc6531122465e4978910a31b1d6435d4845a31a21123ecc7d912561aea8cac2e90f9b21143e6888d0839464e41a91918fba225420e518f8dde065c1ba48a5914a463649d888ca3173a5408a902e837707040dd8258a31317b48c3c03f083946163548745069d460e2f782a0a3031bbc0cb8516a2ff098c11d85a31042252c47548339066202648c8808904708ec46c8943104545f606688a512761fba8bdc81311ea24da8bcc241047e0ca43cd8376a2ef0fac0bf86d506d21c2c433894b126145d639c8546a2e7164c2d95171a2c209640de8176a2df18f4329516d800e00148b651618296052412c48398c06458c3bbc62722c220e2252c66909490c9e1fa83268eeb1dd43c48776a24f0a5c893516d8d1e0cf2421c59909491f863f08842a2d72104450c8e91141452e8a58844a2d31e1c343894922cf252c48d51659276229244cc7cd1131458e00380010c060aca8b0c93b12093d5e31f863d1ead457e49d8844a2bb226c45351538c7e454a8adc007000618fc17351598eb2194a8abc52d09fa2e0a460c7d91181241e31387d18fa2241a8aac6270b7a1ad2430c7d910c1226e3e8889aa2a72434329515188b6453e456884aa29b22948a5c93b121920ee49e883a86470fd419148ad8fba22b28a4c7b10e0d451e49d883890df20e449d886ea28b217c8a1c92f108d4506478913f92421ffa89ec191032a00aa89dc193031e00aa89cc189030e00aa205c3ef081544de39c81e90a8d44d6075832d024944ce43a894b127d0ff61f383fca26305341a6512f81120244015512d8f221e341768326a25712d421f51298cfe19f48645127829a1a841a65125847e091c11451238316073a890c241049208a214fc289053d447e14985cf06860b0288cc7910f120bc41e149b38f221e240f383c092db44644b683311365447688e867d0cee410a88ed0450cfe43aa88dd11b204619fc84b511b8cfa19dc8105119865e0ccc4ae511780da01c412c4a49865e0ccc524511585860c32889c39103160732888c26f07f5) (ReplayFast.packedGroup 6 0x1cfc0f5834707894c961758326a60f4c7c52d84b1168e2d7456984ab078e4c843c4878d0f8e2cf41f18333073e4b9c443887f10fa47242ba932316aa154c983532388c207cc2a45307968e12ac914907720a6210c252866f12a6039498353218aea16aa98fc0db26314c763b2931b903e251a98cc4ab262f0274099531583c21ccc1d953138b0613ba988c1e10a7948a6228846124522d52987c241049e0722986c18b06ed4a5e94b85a4a61706040dc457f84ee15fc2d853098af616c2983c31915f54c1632c848ea60712fc25a8a5b25b72d1c32c92daa6030a042d652ff83b6154c97ec72b0a794bee2308548a5f30a844188652a5a7098c96952f784e205c411252f588c21292979c9230d0d4bc623092ef83e61d142a452ed885e128a975c42f094e1e6c28c52e981b604d2973c26125cb1ee41fe52e3897e04d2970c801110d4b7e07c8326a5bb1eec1fe52db81da0f1c1ee8b3d07fa221c40088b70246123c96cc0c325af114424152d58d921db2969d1db238e083a968c8f310ad4b3e3dd83fd259b46c42d252cb81da123a964d2b50d0d4b1e48f8686a58b495c20a52c381b61212960cb55257f1ce42a452bda51e048a95dc88912494ae63e5888ca56f0a0426085b0a56b4abc2d352b39026221a958c5a5255f23cc49152ad91621fea955c669064d4aa632f831aa54f22c424852a591da205c4758875078e0f4459881d90e5a0ecc10782e101860c1a951d2770d0d206e89f881aa5432304449529f8e5614ea94ec17109f14a6e12781cea533168c94bc765252b24ac4765293a3b64a468a08124881b0fbc206528f81da2d1a946c41d25172254414484d909a20aa944c16d03954a1e0c081b6a50b40d47f491951d954a0e47f88eaa50307a45aa527f8fbe23aa033c06500ce096293ec7db105149ee11d8902a4f3048c34292779006249292cc5ed24b149d62a684f8a4bb09c4934524981a600aa916c42f0a3148a63958940a44303b4092521f8f5a484e2aa85a2a3cf12f48b951dd90f623da8e7c1590d560d3a8dbc7630bce1d923ffc3f10ffd46ce146922ca33f0fcc8e7517f8b1645fa8aac5e122a9460e145921ea2f30fd4909420b84c6082a417c033105d45de2f3919ea2a30f9c8d95135870245da895c3f124b944462c9924892ab00d49044953815a45424a8c3ed2441253e1fa922892970f9c8ee4943807e479a2d9c6410b6525062c691b6927b090c8bc493b807a460a49ac5ef053d24be01f91a69243179414f433b851e0cea14dc28905350ffe1f383fe86330fb418c42e5851a0b92174c28d05d10b9e14682e691eb09ac89a45a58b1616921b4c3eb06d10ad614582b485670a2c15942b185160ac218dc3ed06350c5e1f68316853b0a2414e433f851e0cfa474c3e722210fee1f383fa91bb103c895488b807e105a29ec58d0a79123e2c8848e8a73163429c482591162092444c88b111121ee445887a90db222c436485991162162401c88b100508ee47a823a903b23d440e48b791ea22da43ec8f511b9200647a8800902723d4409401190fa004241bc87d106d1fe643e87f88fdb21f43f6486590fa21923edc8e90fb51fde47487f6918723a4461491f9242247a45ac921116921564908854919724d4465492b9286250246cc94311b121de4a1887691ff252c47f47df92961f7a46bc94b11ad231e4a588c69163252c4584875929621d2433c94b10cd246648c892a91cb246447248d39232234a439c91910e5238e49788e2915324bc45447f3925e1fca468c93d11a121c649e887091f324ec47c47cb92761f2a45dc93b11751e1e4a88786929b25543c34949929a1e1a481c9530f0d24064a7878691ff25243c345c191fe170247dc8fb0b8123e647c85c09057240c2e048299202170211dc8290475209e413823a904b20ac11d4821904a08ea3efc821047500463ef80108fb71f6c00847d78fae00423e9c7d300211f3e3e780108f971f2c008527388e249c62498484876b0fa41da43af87d20eba1d8c3e907610ece1f483b28a77163429d450b8b1e142a287c58f0a1d14362c7850c8a23163c28844918b2212422d1c58b0b45167e2c5859e8b43162c2d0524b84de492a920c3f1248145d62ca9174881b0a0c20651f98b2e47e2917c295245d48961f89224a43b036490e51db84da476a8d7c7bb235d47c632091f0a3c309fc8f051d58d564752150c5eb0541461614b9184a3570fa48d551b58b2a46d289bc573226d0c961fa832486570fd419544a98b3212a22a1c5950a8511c62088470a2630a5c89844a38b32128a250c5990941129e2cc84a686e70fcc1b9437787e60dda1bcc3f306f10f161f883c4877f0fc41df43bd87e20ef2160c29305810d2614b8348869b0a5c1a644e58826139228dc5970a3514662cb85188a2f165c28b437187e60dc21bac3f306e944b607e912c86a30a5c1a8434b852e0d2a1a7c297069d0be614a82f8887f103c21f45138b2e144a28ac5970a29101e1f7840688130fbc204440587de10122d7c5930b5d152e2ca854a8a8f16542a345458b2a15122a4c5950a9116b62c985ac8b57164c2d545b18b2616c2927c40f249d0f7e13a83dea303165c8c051a9852e46a28c7c3f3231d49be2f986caa4db06dc935c8ef102324d4408526982e20722933c4bf0265106e20d8168a4cb04fc91b52638b9e)) (q (ReplayFast.packedGroup 6 0x12fc4ee535f879a4d7a9a9c1d303b64d4a9cbc1e904514e5689f8826a727246c342539183ce486a9c4c78b0f261dca5a7c7f9122d277652d8089169e27748f28333167944ae9b48241225527765ac8b4f14b64e1c4ee808906660cc459e8afb04ea485c1ef840b07160e545ae9365164e2a8c59883eb02fe162c04480e3096a4a045a391db01da23ac3ef81d303c208a42b88b54a257079c89582eb26d2088c0a68303009a49325a7c4bd169d4dee37387a4a633197c24746a58d4a1e9296bc65f06312d3e96b8a5b270e4dec5ac87b7169e2d744ee83df167a296c9c3808913c2277c071858704564484186804d02e24c641ff8887100212d495e4b4fa5ae2d643db8a5b270e4dec4ee80e3169e2cf413a92810b063b4a96bc0c316b21edc52d938726f6277404489e113be4e2459e8b4f16ba161c1159121061a01340b8931907fe221c45b92d6a7171e341944b4f81124e2c890936916620f2c96792dd169e4e3e443938d91e6169a9b4c1e726d14e2e044854d259e0c241e582eb16614e260618a5b270e4dec4ee808904ea485c205878d0b06448488a8328915b22b44145387811209ac1368b3d270b47945ac537b95f612f49bd53838e860f0a9bdca5b13ba2d64071937aa6ff030c9bdd37f167a1edc075808926fa476c2d3854d224a4dec42b91c9100221fc09291af00f20dec0d98aa304e2073a5a7c0890a9a4494940854f047a09c45aa8aa30a3e2d3c9c0c4d50a8e1e4c28b537f81c60f7c5ae827501124a049be91daa50302242a6854f250208a29bec8eb23924dee8f182e106114de6075865b24f14dde0ec83c9041d4dd61e787af07f94b063df92c0a6e71d141e1537181d60cb4091536f8aaa1eb42d249dd93ba2b4a9b6c7c124a54d9617587890f1a0f0c124932493bb12f44ee52c18af61dca4eecb5914b64b0459e935d13ba2d72947c0890a9a15443b9873916a927765ac8a5b04be02244ee8333251e0f24598936515f603ac3ff91db040e15440918b550ff607cc8e4921b26d70b848f153658e760bac90d8309049211e4992878d0ee54a3e52d833316b21eec12f91b925ca153444388b725ae030c25a928ea6bb097c1e7855523714b06044935d047a09ec551936516ba1f04203838b164e05fc1f580890b0212d45a392c103b607645aa8b3122ea46a491252c181da19642c5825f104e1f7c45a88eb091e476c228855125814d969ae8241047a097c2aa87ad0b4a23ac43a91c9011227749b2936b079a2cc43ff936915f51ffe19887fea6d71554044904106622bec9b18b3126d30bac9b3d3250f2a0f0a9b1c55503b24b4c0619362a6cb022423c9363079a2cc418482eb05c2478c57d536381120c2417091e315f60bac598936183b24d7e39683b2a6bb162c12f8089081610143c487c1072a0e2c5ae8aa3164e15541f5817f23b623ac45884b5168e196407687df091e074c0ed81d908a22d54598854b23520f029adc3fd0eca4d664958880a6af21f429d528fa51e4ca29aac8b712054d4e2a48b54a6a31efc25e857ea69f1f1c983534d8afa09dc098c7c70b5d022609884bd01111fc606686270fa21fc2044c089269715f49a2c2770b5904c65ac813126894bee0f492fa8263022425584b3095a296c5a3827301b202740985345a68a02249a4c0d9097e4c5a95ad2b50d094d165ac8089078e296c1369345167a46e4199854d25ca221c45b80e3090a4b5e52d84b5168e196407692d7091d4d1e26a91f8a68b0f6c0445343896a4bd29a0c5a724d606e299fc0df02ea089299ec451091d4cee3df857b0b554ce62f8933780821f72999d1c90ff54b6e12781c68db70bbc3264089a5b602245ac86db0f7e0a049999308a66b4acc0dc531986f6480415b832306520bb43cd8091a2760dda044d2db263e4b6c36d83d716620f7456989e113be4c642a6855116aa036c9998133090202240488469005607b426e9174a66712fc96d533181e6124298ccb3d0f72076413083c70b4a4b3c47588ed11ee0cbc43a881711122bec10788e901f2030c1bd809924020adc191832905c21e6c1d7833506e54b6e36d92db26071efc2bd84bd0b554b6e1e38ad30db60f7459e8a5b06661ee41308b59096646e42a6855116aa4c0c23d846125b54c0e36d8b5914b612cc981530784f60e548dd52a5a2760dc2930c6dd030a144236dcad316ba4c1c5ac855504c60f1c36d8b3d07c646e452d80db26320f1c59e91b914b61eb42d292cf11ee0cbc4448afb12960bac07c8323056e480404cc09923c309e409751b989660ccc96746db8aaa1eb4131858b07a22cc41f481d90e5a498436d8a5b04fe036c97491e123724c64072824f15f602642d2865b154623ac95288ff0fbe0b3c16286cd02fe0ddc59346db87a22cc439681d907d215543d682630b160f1c4ee86db23b5498639681d907d215543d682630b160f1c4ee84ab0b4a1b6e47588ed10ea205c49583b3076208343b291fb236e18fc347813d0db64982997c18b06e91b6e09c88f9067a1b6c32b88fea6471b6c19e530796ba4c1c56983c7265a2cf41f1932f14b60ccc9738887116e15d425e905d0aa62d543a281f3264615245a3845125971964965532f8502130406d813501ca03e407d8afb168e196c19792e7110e22dc247857508a21202996c4bd03a14cae19680eb26530ff49708122a64f) (q (ReplayFast.packedGroup 6 0x4fa610b9160967b2cf420e539187b24e4296ec26f25b94c463999310a7cf079c91253e584d6478c3dc91c910fe0ffa9f1c58127c3118423d539391fe4e4a9efd14102454f760b6817300554e569ca8122a7b709b42c581250ff644fc3ef88f1033e169a9ecc4d50a2d4f5e2c5851f030249fc2d3481983b20fa412f88190412043408a8821102206d240cc819102a20443ef810f03694f5602b82b4a7a7137427853b98cd24ee29e8c323279f093c1bc53cd86621a129c3d3870419063e0c78370a797123c45ac8b511e1486607183d524314f2625e85aca78f038c11153c5829a0d229e1c1970a314f060c68518a52b168c94a8762a52f1eb494b53bf85720ca29ded24d06514ece9d984d50f26151a9ddc413082215129dcc10506514ede2c1817107b64926071822a830f160c1238189030e4bdc99f9248a76b08e409253b389aa151428b846922794ec61ed840aa75b12f49d65289a512073c0e6817322714a26045809322724a2401553af803e05da9d6c5750b594e8623093a0a757209445c53a9830a1b7493d53a7903a08329d2c079024916c63e385b0a7431e243c685490492210a5b7c72d0e562dba40dc125103608329cfc38b23764e6e3c5878d263d4c6e98d820ea70f207443c485190ee21429c2c65b054e254298ec1d90e5a4c74107537f80ae180c93e537d8ad215229bbc451018611fa9b9c2ed064d4d8e0c6922ca6a70fa443a87df076205e419a8374a66b09242a448fba42a1f4447d52cf856e0c94191879b259d4af62b4878d0f12041423083290952150c15d82b9257922b6248848f0c0222b422e531f856e0ca4967c24f06ed4b0e26a9180a57b135446e52b983ba0ec2955c3d126c54a3e1759281820a4aaa93cc41d24bf03243fc8896a2574ae420e50d7912e107282ec2e900ae2d763ed884a967b189c52dc7d1111d15fe03c82a70c420b72044c08914b64c7c2bf408981120ccc82e8b3c811315fc255808916ba038c2424ee3a66a0ffa5aec58301112d563a182f30785019e022806700552cc694a85a281130224598857f09564b0a569c249026d02262c08ad301122cf41308b5d26ea22044958887103a21f43d783cf0a9a15a45aa81db0e5608343b1853b02ba1abc5acc4c309e92cc65988ee314b615fc25584b316b21efc2d54ee39662296c2bf857b09662d62598cb5d14b63b8c86b8b5915a6022459e826126ea221c40e887d0afe12ac2588b472256030c598855316aa48a623085ad0b5608f43c4854896630f3c1309229041e4ddc0ed935324be2cc2895c57f09622d1c7718ad3095644ac2a98b5508fb118423e512b8afe12c45a38ee315a6022459e826126ea221c43e84ab24521202771cee321af12cc2bf408981124e142bf84ab21ae09fc2568b4701f64ba286bca5b20bb15fc25584b303a22d62775c26f259d2776178939a8aff15fc06d857f13ba4c5a771c57516b13b3e46588ee964f09c41144afb91b223b24f0c3fd041e207444349df81da048a2bfcb27167a296c771833301c62cf44ee89df16b227843df857e93c309dc4ee808920762d741e58b310afa48624efc9dd011240ec59e89e113be3b3c57d912b16620f2c7758b5ca09f11442524eeb93ba161c2424ecf93ba3b3c9c3937e9dc72c9c59e8a5b06662b4c5938b3d14b64e1c4ee808920760f3c1e48b5d16623b8c0618eeb15f60bac7f6921b049207cc0f7832716aa1954331866908e22d1c3dc904f01da114c8f8812324f2457c400890d1246194c2ef86869dd7296c5698b27167a02244ee903b079e2d741e48b311dc6030c39d938726e244fc4788eeb25822d62775c08913ba40ec1e48b31079e2d743dd85a50a9a15441028b551e2607cc8ba84eb0ee93b8e04489dd20762b4c767820721ad2c9e52d8ee3011209d41ef921706f647945ac938720ba0e2c1ca8b2715460fac0bf80e316ba162c044928123b623bc4758811251e27742c18eeaa51f043408a87df036a074c0ae8222a0bb022413a83df23ca2d640718b5d250227742c1905c9dc73b8c52d50d78b024172771cad3257a3b8c061808923ca2d64947808926fa2bec9b18b3123ca2d649c389dd23b64e7c86b5363a6ca0bac205823d04824d9a9afc7952649435e8ed88eb13ba022486b92d326c6074c0ed81d926e62d52771c08923ca2d64947808926fa2bec9af8b3123ca2d649c389dd23b63b8c9cfc8eb2742235c076939f168d4d7e9b2935f2747090420553a1811247945ac858b07d207641e687df16ba4db43e08aa3080e05fc1c58b26a6bf4d94175840706060b0c1914ee3811247945ac91db11d64df457d89dd1dc6435c08a8ea126c60c0c9af82cf048210129b1c87523920b841758b3103b24d8c1d98b5d0e6615bc5aa52bd95a64df457d808923ca2d649d0937d15f602248f28b59257a4a3e2aa928ea57b030c9c389dd23b641744788477227e129495e53a18112277481d8ad31d9e081c8ed88eb1162235c9cf8b470cb203b4247845108fd4e7e2528669020a1144230932516aa2cc43998940a6fb02248f28b59270e2774075833126fa030c091913f11e2476c9b7928f96ba1f04947537d866240ec767937d040e476a9cec8c711d6169a9cdc34100554dce9b98b30a6bf0c8c16283028faf05f40bd833d10c21f5a0f2c1d926bd078e0f181e500554e6615382dc93bb) (ReplayFast.packedGroup 6 0x47c28c6c68d231952361f883f32789522e1f883f528e5520e02b8082a9031bf435c546d912e248641b8920a8bf21a43fe51778c7e45daa0bc0a70a5a11727abc7010c4d1fa60d78166826f04dc02087e8826f1fa414d8835112a107409b87e90532520267fc63f0c7a3484a368dea995719e46614ca79216328644a8414951703345a7916e9227212c3fb8ce88fd3244c3f44a6186620ccc5454913922604dca4147e9826e330c6478679199104de48983f307ea0b1c30982cd05960b04028813714c22ed464c8c4928be06aca4687dd81061fa440481668bdf04fc0b3413792260b341638137194217bc3ee4ca1826e244c1f983f50c260b0402882cd058e328464f8bb5191e17b4a48841d112e1fb4040948b023632ac23a847905fe332465e8f570eae466a650cbb5191e17b4a48841d112e1fb4040948b0236525465548318eba20c2532c71d240104de09b8a618be2244c16382cd0fbb52443ee413787e6244c1fa82c7059a524430982c100a22ed466781372916505c040413787e6244c1fa82c7224e324c30982c1003e004c16582cd026e327c10d948e826f244c16682c7176a33fc65082cb1932323ca4883f10f46095412183ef07f252542538cab026e046c5308a6507421224645946d194d525623a8479194e32f4664863d292717a43ae919aa923010401a8bb4a91f094412181cf02ed523609e813f1926321c658548b991e04546005489806a10743918080909b190442691f0a90f00d444b888f0fda1f440418381242952163f68082a9070b1467f844ca903178c2f88cc2904321a4410547fa2f606da427c331279a213c4a8547d80b2020aa3dc6fd011151e62e986caa8a3066ca28547789d632c2a3ac0590356020aa39c0b305f151c605280c8a8df22548e9546d87e20fd4a35c64b017e0be2a34c8cd1205519e0198920a8cb202c0b454638c82116aa2fc033006231229c6d38d10d551762918b90a4a317849284a799182227a53ac5210a4629d253bca771476147c53c543d8b2203cc11d47cf91361f3a928c68f19b1340e49087db106933fe1f983f519f3187403a82c0906317ac14f883122dd33d60d9808299cb18042124ce1815a190422e4cd98df61ae2643c3f107e631360ac86ab06a1301e42c894c97770dfc1be816724a21ae2489ccd9122650f46438cf505a600d45dd491399fe33644898c4d180e3394a1e8c8705a20b4c6708cf9177533fe66c8cf599ea33fa67cc25104860fbc1bd83f90356071c54c4c07922650f46438301180e336467f943d190e33e408a8d03177533e666c8cff287a321c67c8d0385a633d267cccf919c23134128825504862eec0e3812f035628ca67cccd919fe50f464382d119eb19e467c4cdd8486092c2c1822496db1a841a5491399fe33d45b68d0307e21e643c883ef122633943b78759167e2b5466ac3c91665244e5b68d0319ea0fcc1f893c519ba0fbc1f1945d19aa1d242f3863f0ca6244c48c868f0d7533d667f83f307e24f1466e8b6d28ba3354a1e8c8703ee340c31f945f0602087c6038cf5014a45dc5a780cca8bf340c3cc83f10f2233943b7875907422ccaa2ecd03287a321c3cc879107ea0fbc17d8cd919fe1dbc672875928772cfc1978afc99d302940664b6d99fe5174a1e8c870bd21064446889122be465c5b6830105f6301c66a80a50c7e50ea5b6cce5287a321c1f983f1278a33741f7945f180e0bf466c8cd5074218fc8f882e519d2518c2768cf50eba0cbc5b654638f321e4423b8772a8bf3394a2f84ed19e9518631f920ca8bf030c3cc87910486092c2a682070eba08a43b98ad4a8bb33fca2dc7f928b3225c20c543387e20fbca19543da87a516416a8bbb006617c43ee545999f2515e2f291938082464c490545595922b1c1e58ad4a8a71bec04454518de60e72a27c601289b0164215544b8c024852a23c37f165550f6a23943ca8931bfc044544784a2090ca22c09f039d510e34c8147099d50f667083f307de480431a943ca8832a84a1fca9f0a9e2a92a1ec29905b150ee1f883ef0ca60334a1cc74903ee0f8aa1bc68f0d7150d63c8879f0e3150ce36283e2a79b196c9e6450f8a42143aa18c3e90e5a23fa9e3c24104924f1aa17c7b904d60ccc994542d852a0a4c192542b89c6146a352c6a90d4950a63968764a6e700ac9269372a84f00f414d54258d821b249085423864e0ca417782bb0bb550861208842a74b188433c93a50899507e07993188b8323042e053cb84da03b49e585a6a83b03641398228a83709ec202541980ae00d404194178e46105aa0ac1f30e8a151a94ac7bd0d8a1c7207bc7ad252903d607a80f7005515e62bc940b8f86502a984c27d0f7e4c22970d2e107fd504e0ec872d076150461eb921a8b630a0c2d8540f8dda0de2a06c7ad0a9e1692a05c2770b5d277e13684af13bd502636e818506d1501e1cb94068a1f0604369850ea80f1f148dd531d879a4c72436c86d11ed055e1c08156a80b0e040bf86d506d1500ea0190c90dfe443aa01c6fb0e024332a00c65911fd4ffe0cb851aa68309a49a04a858a9e2a129fec72b252d4fee13481b8a7f31b4c383415782fe4fd20a9c15702a609629fbc4d50a254fd63d982690a464d029f9c3f103ce09629f8c1e707854fbe2338548a4d309c40c39268a7db19a408284a6a7d717b420e92570d69)))) (q (q (ReplayFast.packedGroup 6 0x17a491b450795463892282c5070a0a1234245927a9547355c3c7879d1546391455d87190bda510428e8997082a224c48c86b90b2e1654262868f1c2e47546c054418b262a82551d4ad15452af6404889311152aee2c985951576355c3c7879d1c4a1c6455e53598666527a3b0d3590ec12b062cb859526b52afe011801f029a475c6c085cd181a11c42968dee8bd717ac99b4abd8a3a2af2551caa30f2e1e3c3b68e330b261654a204a8195022b0455d8555157d2b062a8855315812a8e7198d570b2616545508a9f0a9e2a943628aa30a3a3892a57c14d07aa0d3aa45c4fd1ba9355e6ab948aa95b13b42738c811c2e00fca55c13f2953222c64ccc99112d4b5e07992d69aaf355c129824528892b96a5285970b2a2b92a53d2af0b492b965ca855115c952962cb85950a9e15545704847908e058aa51c527294323444474d579aae522aa4fc7b90cb209ac258949da58e0ffaa4cc7b70966476c957d2af0d0d355e1ca94991aad1f4e3f987d2a933095c2cb9499293a0ccc59b549d8b2e2952a4cc0db013152462c9859716994b1e9638884a917165c54e5477829e1392a32c523286714845a653ff829a47fa629c68f027a10744468897112604e44068c52a6b7104c8ea4bbb9776020291dc74503e60f0a8c8c7af0e564d6a8c6c6970e5a0cfa8b6c27b073246ea542c29305220b62540ca81150a2a0a723c39106ed39062f18f569b5b29d453b4da78a42133a694c0630565345e2df84d08d2b1a5434c83b08feb20243fa4d1191762012461c8c310c5333e267800b0855332639c8542997b029c0644cb181461f2a655c60300ae0aca653c0a70c7a116a64fc60327a93266406816699271bbc9ff4c8b887e01ac227482d85e207bc1de429f828e0cfc416829e98fb0fc41f7821f182d31960e482d50395317e3dd85a498a7246419f892f079a1aea624c3111a8d310e99c80a8905b04e44164c3da6ea1f7c43f49e184c22782606c14718190a762f8829c982f1dac1f14c0d8d321342600d43d12052fee0d6808297eb003419f4bbb86620aca5b8c5f100821072438c63f0ca521763da870707fe0aae4448938815308846498c0101520aac6248c9f026e0fc41fa887119160e8442e4871993e04f44384ad996e22dcc2a88ad88563329c90a42ab87e202a464f8221192630041588c990556322c1d0813707ea21765dd8aee8557522c31b8c8f05561a3c34c9477199d0aae66485e9193e0fcc1f782ab199e21741ce871519550aae09b828b0f321e441f983f50d5e1d643b78afd233a0aac5944bb58b721072415c33f10ca20aa5d6c5e9007e466a532c7b507fd21c6a458cc90c6e17a45d640a984420ac464c8c0110e202a46244871999217a41f983ef043621c442e9433073921c666485e90f220fcc3cf83ef10ba0e7431a871890bb04dc0cd81c5176a524402b838481533004054891507e20fbc17f8cc9191617a431f80e307c620ee3a48652815300fc44a84191991016e14580a900b6004235bc3f107e60fbc58f8b2107922b12158c2b10bd23322158cc9317ea3124158819b06f61e441f9879f07de299409b835509d632c40a38bfa856331241bd87910f3e0ac40a38cb109d6333c65b871d28910e1620e872301050ac6624813706aa3004158838517f6333a1c2c13706aa1a3c35b42b1826e0d540008bfb199e45b442e883b10e2323c158838506220fe464582ff193d2fee2758cb10d320cf491d841497eb324c09e9237035e32da35bc33d2322218a110d3391c8e1adc1108c00975b00fc1f883ef083a225c448880d232e05a432983cf079a2caa110cc8707e20fcc1fa83ef06924f141a580231892174c35082f9199e322c5d68bfb07c608845fa8cbd0eae33225fdcccf18921d245faccc90c7e2f4ea4c89150ca52eb61f885d307ea0be46458137193e2eb45ddc311191d2eb61f883f507de2bbc57884f707960f2457e858515851ade723813705160fc41f983f5292a30f41a4834b00461a242e982f90d6e310c69483010c7e36fc6b08311125a369c16782d117ea4634720492d87ea0fbca4e46b787e20fcc1a4834b0ba60fd401182f90d1204ec61e9495291a391c09b8bad17a61adc1808c0d181e0c445dd46b7a91a525461e83f307e20d2c2e983f50692008c17c8bad17a61a2409d8e47190e1e643c8876f0d6e345c4968d108d6f04dc31f86b70eb22eec1888d34977700fc1f983f507de2bb45dd8af08d6f04dc14583f307ea0fbc57e8b3f16520aac1bf88f9124e1ada5e9c1370f321e441fa8bfb18a60c043b78c65182e315a5d6cc3d291a2eb462f82d118ae19e463e4bad87e20fcc1a4834b0ba60fd401182f90d1204ec61e94951c8e321c09b87990f220fd45d683010ede2f4c6a08dad1a2e305e188875915f92eb609b828b182e303416782d10c7e2eb48c68c3697a704dc14587990f221dbc4968d871a220b3c168863f17a636dc8c6c9551a4b180c945492d807e0fc41f78759231a2ccc59f892d0792519261ecc3d2942368409b83f107e60fd41f7834b0ba6522c1808d251b76527c6ad54a1826e0fc41f9834b0ba60b3c168948b17de38ec6ad8d2500ae25543018311111a451c159549f862252761fc8af09c8f17b41f883f30bd22db4723549b883a4a842675499912a4622a4bc057291152561f883f316d9523e31f8653079a) (ReplayFast.packedGroup 6 0x316664280070cf23162719c5970b32180c3008c51249e31a2712ce250dfa1bec6cc4e259c621c046d44e17a756123a667c5bf0b76333a702c4c708461f2a6f7d24f089937762cb859919e6493c6e74dd58b2e1664682924f1bb936e62cb859528ed367e2cb85990c0618046c0ccf7249e3742691c5970b32493c67b844300ae2fa2640c03b187703343fc90d697db14b46064bab829a0d3a551c6f32429236e0618482855300e4a3641a986d6449a003c1a9000e164c2cb85951c4a2d2c28f8b5283530aa461d803b11b6001c20b8897106e06a471984ed190238940d781ad1b3e2fb414e8aa283530aa461d803b0352105c44b87f9014e236c2968e1709d6320410180cc83530aa461d803b11b637bca5a8d23014a06a470b84eb09ce32047198203082e225c411c7f9019906a61548c3b1bde52d469180a5051a00ec46d8007175616246c08e3309da320471281a9033e04fc71f8419111a225c3e587f9014a00ec8ca80cd01920784399894101d2208a6c0c2a9187652d469180a50076105c44b87f91c7e17a431f80cd0aa6466a6abc20319d1331ea2d8ce885530aa47124ae58e062406499890095772304a4f42a991b6001c1548e331576223471f85e909ce385c2c985970b2a166423b84791bde381431e8ae50a3e13f4a458dd50bf6493c67e828b11f213145a94ae58b26165c55f84ad16992afe2cb859916812aee46d84ed11163202154c8db000e066c2ca85992982223445d82a915762b9427580491c2e13f46ea8abf02ed2b9600382a90a3e1484a608897101a15342cb8595190213c420991d515ca36025cbc20502d12b9646d85930b2a24bc04486c516a6154c5ad4abb800e0aa428f94c11126239444b880d0a9a165c2ca81f70abe2aec64084f1007e104c8ea91a71b012aee10d8db90eba38fa154d4c1111a22ec003819b0552012455d817704362b9255dc8db09d6385c09d814d15752b9671f854d0f2e1e3c2c985971b721dcc3ae8b9701c62b925a3c75d0c7e17a432942a9800e32040d68bed035e367c44c82a908860b246ea91a519f90aa62ca854d09e2165c46d869f09ca008c640841323aa360409e828f007e1e8412b82530b261e742cc8e050b3a2e145c88449249e322c67e83790b9a2d8c2388def08aa1f2c1548329162d10a6031860b08512aee6c08699099d236e71288db1c8a1e3c3ce8719157651246cf4abb806a2fb40208aa3859e331a46fd23d0e15236e00385930b2e236ca328e2491b7391446d868d24b1236e72285ed083a224c48c85970b2a385c20991d51b021a3c71286b9000e148429194908a0f1a3c40685ed125e04f435d86b904ba076c8c6833f067a154c29d83cd02fe236c46f886910f62094a02805b26c113462c985970b2a1484a2e4007954637bc71f863d000e38cc55d8e170a5a46642838e450d1a1344006800508ba229645284188a0f2aec70b80071c662a8c6f7852d1c7e46646068d81168e320489385071aae331a8ccc63d117e2304454889308ba000c20c45078a0e094c122879d0722391c16281ce9aaf2d1c64080071c662aec70b8aa31bde14b471f85e90c7a010420c888d1122459445d919708ba30340568d811a461a840a6834f076e36e464cc75d0ca52d1e0038e331576385c5518def0a5a38fc31e803f027e1064446889722ca2034a0b845d02c630ec05682051a460bfc6dc4abb9c7e165c2ca841323aa360455d8c81007e04f464c84189577001c7198e3f0bd22a8c6f7863d09d639143ab800fa3321052003c0071c2e13a45a38c80800f2a8c6f78007014e30ec00794c1111a38fc2f4863d1aae2aec64084ed1c8a1a3447c85fb08f2522a55dc007001a000c64c94c0800f530444691651c7e2a8c6f7863d0a0e094c122845d000e32045a38e171c4a2aec0e44b47807e530444b880d0b2e165420991d5168e360255dcd57297a13f470284431ba9001e5518def1c7e18f4a60888d22ca11742f48d570f1e1e7427484ed1c2e389438c8e45098e131427e8abb1baa001c01a88f917da17eca61c06b23ad530671f94bf8bd21052a5ece3f0bd2355c26384c5297a2fb4a5f888d082952fe71f85e9154637bc31e85970b32459422d84891baa493c0358cfd23ae0a2c2fd88f8a97b38fc2f48aa31bde18f42cb8599006a474c446916508b612246ea924f19fa0a2c02b87caa2fb45f422e47d98fb2224a5a3c13d02cd2aee2cc85971aae13f46ea924f19fa0a2c45d868d154637bc28384d10f96014402b91d717da17ec0e288f91b3e114c37f8b469547165c2ca8599296a348c55d8e17154632040a784e909d613947198e450ba617b423880b5187600ec20e8891232e45dc71f54b78ba61392551c5970b2a104455d8e1723aa360409e8aa31c7d2aee6ab85990b2a2aec61d8475016a11c42e6948b8b2e16647128c8b29152aeea5a85071576320471f94b71c6652f4a5f4b1b865e2c6aa5fcd2302e252fc6dc875d040e2b52a5fc1710f1e4c1c8ca839f07c552f671f94b51a4618fc3a4803b297717a48cd54b79576320471f94b71aad52e648a889523ed52dea5a8d230c7e0a342cb859909da11cc7128e450bd247dc27e868d111a375447c85fb191552d62ca8599296702fc3258470a9630534a56c6a1069d2aee55d8e3e90132024a4fc893082d510601b813f108e47da55dc13f1547)) (q (ReplayFast.packedGroup 6 0x112427e85e319ae33ac5ec8415111a22648b2842b199e002422e852d08f233da66bcc85083e18846c18cd68b8317042674d8388e6112266bc621190a107c6ab8c0b19ae003a6abc4750891335e67b94b519ae321420f86210892178c01f841d08ea225c60587f91aad34be68286fb19e5339e175941099b700c4a3a4c858bc6336c5df8d2f1a6e188440f8c8519ce48da69dc621089934de2cb85991c7d34be66d8bbf1a5700cca36895499cf06b46ee4c85827e04f46958d270d56321266dccdb19ce515c6524ce799b6339a695c5970b2a04ec09f84e51a4d336e2cb8599249e110c677867f19b5339e1628ce69a371c0459e47e9827e1fa268ac4e509e932162cb85991a5d2f6630086031bba18043018bd91a2a37525eccd1b0c02180c2da85fb0b2e16546428d2709d61a7c71984e50276007c91b91d7035a339c1648bd8990b180430185b51a5613b4719813f246e06b45df8d1b0b6a4cdc1678c849a57130c2da862109e2057440f93371909346e3108d1b103e32142da93369a37180c3008d1b1bba1c043ce86210f1e1c841298597048a16542cc815d035e072c4cb8d2b027e04f469391d51a5f35b49278cde9a5718043018ddd1a3606bc2da92369a4f165c2cc8cf1249e37225dfc5970b322f649278bbe9a2b1abc30086030f1e1e743108d149a37165c2cc8d8d249e338a68ac71928a63772684d1470fc5322e02480e302ed32162cb85991c8931ee14683110b65310660894331541304628e852315392fce2cb85950e0213f45c94b6f8b2a166405a84709613515c003481f800e207c5848b6b190a11e433b8c6c96d7001c40f8b090bc62dac23c84ed16de2fcc6d28e4b0dfa0ac25b7c0071612207c23c8b6e97e7165c2cc85fb16ff322c2244b6f8cf22dba5b5c81f161211e458dc2cf089d2c260078c10960f22648d2481f801e001c3cb878f103e1dcc1808b7e903f316400780070f421e5c12b8593049a165440f8b6b18220c0417e832707862c6c5f994b1058631ec71b8d011abe36f46938d8306220e84583854f161130465bf800696d7001c5b58b7f988219e46084b6b8f3a1e3c39082530f3a2dfc1bb80070f2e1e3c122824d06020bf48dd83c316362fcc8938c7b1abe36946c18e2d1b7a349c1fc83a10e022daa63dcc7b0eba19e46a84c7b8cf234da5f9ce4b1c721d746e04b7f8f1e09145bf85f7058a46ec62a8bf3183636946cd83010eba362262ac78f0f3a1c825f9c253048a1e7436586a106ea073c9004b7f9636311c7258e390eba0c046e04b1b96361d5c3ad8c41060236f258dcc351c6e1d641808db4924314b46c7481f98b2003c00389211636207c33c8e3696371e8412b878f048a165433c8c4106020bf4205832716362dfa40fc9210b2e165433c867f18823764704830105fa11d46de8d271be6207c146841323aa36e46c186890742178c42649219822357c6a8830105fa177c69b8d09124234ec23a8b6f8cee34fa490c63f22de02b4486915f22ca47c422e83a10a5a34bc5608d42903f37cc2968e189037051c34c882a801f206c007800717e6207c33b847318d9207e0078bf3103652d462a80071c66177c2288c7b0076346c59e400f97e6248440d94b5000e003c646881f19823594669803b0c7e02942ef919b083a46544468897073e22ec3fc94b1019a325c2a98c0d09d632d240fc4730cee32ba007c00710362fcc007881f16dd344e0d9941896df52d423986771a29207e0038bf30bbe00ec40d800f083a225c3fc888d22be344c2a6878f0b121e742ca828d014a18fc27690d728c203248cd8ce911f21c641f4839f16de07641e6825f0cda19d42ff820d103e2532689c4e90bbe52d4344803b083a22348af8d130d1a1a642768d851a560534a30839f069d344e33b84731bed1d5652d9214801f001ca5a800f0eaa00ec2ef85970b32107444787d1167a512c3018d13249e335a35ac7570d691d5600780070eaa16f42ef803b16791d5600780070c7e02942ef8589007645dc2fe85ff0c06367c20e919b232a223444b87550e9e0fa48af87f9129a0b9ca38867910b225428bbc63f051a177c47d4e1fa51647da68dc63f014a00ec2ef85930b1216542cc919b21ae10743aa874f0d9e223444b915f0ff251841738ce928e219dc1f485530aaa03ac3368b8b26aa4c62007d4b5000e003c37d8d1b1c3e3596a5c9176801f001ca5a8d65001e19e4684400f8bee001c37985df0c7e46343658749001d4636344803b21af18fc14685df083a223431188f897e7001c2f1803b000e206c490841d111e1f446668dd90c4e52d469380a51c5a1c046d282cf1abe46345f94dd98b2e166430186011bb1248601c80070bca435c01c8921000d469e0a68176903700ec003881b234e178420e888f0fa238b42cb85990df64854a2586031bb149e62448428a34f236c62c881b09da392a8c6c5e3022a49e240dcc5911b6001c40d84ed1acb19e46b2481b800e206c31e918c9037001c40d918d8cf234ea40dc8db18b2001c2ef84e90a9a029c20e881b111a225c44886770cf219b403c91650ff2465c6a18ca708ba32f406691590a6a03b4089844d041a107c95388149037029c2ef841d111a225c44886770cf245943fc91971a86329c22e8cbd019a456429a80ed04be206a6eccdd9249e3402722c6030c0238fe644924f1949) (q (ReplayFast.packedGroup 6 0x151a925c555079e492aa79c4bd264148a60bf83812452033a9a0c17f26814b360bf90d691d31eec96688e8a9e31ecc9c654ef8da614429c6c269271953b63db85a6a9d705fc0db459f8f6e167aa74c2b707390da64348368a71b5014291938ca9cf1b541c0870aa9cb10bc3355229a2f606e27f1d2290cfa3f8c1889014a9c71d2c47f442d8c1610b2a70c19706ed537e8af91d4a9bb450408f4d298c1634a2a6dc23f0a31252e13083cf1295536646c8880a9af160c97b4235846a08320ebc1d70fb553560448a330702293285bd129217219e485b54d38ade1db2a68c4bd089d3e6e7cd86791f39529607e94a4a99f0fec155870a9e7f15a426a84ee9e7b3cfc79e4f4ba1f619e487e4f3f8cfe19f47a54f3d9e7e19e479e54cd82323b02a65c7a929931b540bf927aa98f1ecc13485230b4d531644b87ed28f9228642088a123493e4ea62867d1f2553167d2867f1f29530601a94baa97b1484985538f84de4e3a7c9c6791f2552e608d9488a917099ca4554a581660c8aa4dd26d0b4d51663f69458a923107c226548b8a464e3aa40d15f0b6551de8b08176a8eb0454a44546d849e04ba925d24b236223a29c7c7bb271e23a2a32d1670101517601d945b8c064f0aa1ec05929114a0e399928282a7054c27248df91be169aa19c2b706ed391e15b8e46819f1b5438540cb819e000c065542ba47a169a480c9010e15508e07c8322a82f23c448f8680a8270c7c3354d099a1202028b1d16308394ff6347813d067d4f2e30193caa7cb04f45d053d792621c1a9e5c0351777255402b888d112e451c3f68bbaa787178c59e429f8d320a7a9b9d42d26e54efe9089422a76309a49eb537982024efa994c33126f14bd61359328a57b4af497a519f8bae467a8c6c6e723194eae2f094808d6b179c35a539d8a9e4ff29bac4af2795213e32d884e830f08fc0c3532b84d64caa4c8c2631321367e1368d9e9a0b15446824a758a3a29d29b8c5e3230d39063018e40a6df00ec20e53698bd245ba9b0c3ed28794d5619993e4a67f0f549b453198b064cfa96ac58125a946e61359370a26b09b48dc4dd98f6644d20c9c1931bb1391e0c58e46a5f71b9ca1552a7879a504a946c26126e944de131936ea22315c497d493b8f7e44422d9c28d0b650a26144893a91d31eec4744db5896e36d25b5c15d16d533f62ca913680bb017467e5229a0120c447eb51d5814a18fc173519b8bda10728c6c5d90bae44f401584370a3145de23280ff094545b637793c2a2a309d49d850d78daa0d9a722c5a5116a124271fc1e90a8d38ce123823f044937ce32184709bcb01bc12c4dd9857a0dda6eac6030565370613381b6932315442d1498f931e26442ed4d0184c209ac1338a2e944b147468048bf91c622fa50dca1b0a3e28926dec3c915a1198633085da9b6b158c9144d9f866203ac25993df23b5366e3dd91509b0703b42588659092104c614181309aaf1e343ca876c9a871ef438c4d3b8f8a45b2697c659293134160ed8d049a37098c1064d1784da12bca064d0584c6083a680c7b327f133de47b8889235d33ce122824d0b0a08925d0c68f067929d63d98269273a143a2e0cbd90c42178c53a800f103e31642758ba10b8230c465d8e2d1c2235dc14480410d324a3431b863d16de37922e0cba10c4229d462c84eb103e003c2f18c850b8230546148c050d32051c27e8041293517065d0862114ea31642758c85103e178c02e841f17b211346ab85c100821074446888f11761f4416484eb17b2485438084ed1b2a363c6b48bed1b35170664b8cb5199a32a414784fd0d32051c31e85c099af22ec2674bf389fa510a5d0c62114ea316440f800f00ba449c1b58ba117e6335a675c5c90d95335e2f18bd9180a306c0208d1a97e7321420f862114ea207c62c805d224e0dac2758ba10bc62f646ab8bf3193a36546d28d8f008213f431e841d111a22648b2842b0012117429684ed1b352fce642841f0c4229d440f8c5909d60174893836b1aae2e843ce878f0e42335c65a8ca917e614b42768cc099af1c042f18bd900822cf25d0c5e3266e32ea53acba114ea178c66b92551aed335e53a85e3158249947084ba1974232142f1803f083a29d45ec8ccf911a2264215800b246d2e865d084e7190a13f46a186791c312e860ae8ba109e2165c2ca8c0b8d3e13925d0ca750bc604ec91b4a7594ea352c33c8e2c94eb32142f1803f083a223c3e88a750a42512a53ac1af00ba2e8464285e3007e107444988d3181614943c785930b2e0914164809d1a6646ec53a833316f5302e2f1803f083a223c3e8852328952e86642841f1a752b8e35086ca918f231c498405d80ba33ca29ac52d1a2e505a02ec59500ba165c20991d519be32142f186210a6a1074449891919ae223c3e88ba118b24944682813d17b233ac2738ae3246e178c2908b3c95c733dc20e8891232e225c406888d22ca2264215800900162b8c0fb816895c7164c2cb8d0122de18f4a52845d0aa62b8a5d0cbd909d634bc90a4535807e010440f8c8880bb178c6428bd919e213f402e88bd1182226c449842b00c3000420e405d990a33c427e85e30c42335c6758ba117b216246678c0b001e00dc053841d027e223444b84cf099a22643fc86910e5e14d4215842500c201742458d01019a07fc11d86751205333e642841f0c42) (ReplayFast.packedGroup 6 0x9bc3dd85a723624b72ad1c1ad1e451a0e3dc86832b434aec972450b8da6142aacfc40f08995676207844a950755d413382611505566e0ac84f4ab170bac1eb8304aa4f1cac0ed85530a75547e0a786aca3bb44dc8ee81e4a9cb1854a72470d8e1a547a512c7b30a3a50ac51254f9813e0b72909c247049e030489c4b0d81021e349838a911619297e1998a5e963307a497b4b0d96621e34a7c8080927f1b545224931813e0b5a43bced9022a3a42433c877254d204e03182b4819f188406740818f1a02048a88a9101022cc43c6915116310206598878d0f360204aca838b080e46ec20683d107ba096c11f8375066a219c586881306622b0a409c08906622bf4533881315dd219e5198a3d0112293c52e8a5910274a9c8ee81d78f52148c90940819662562c1e3959507a20f740408089161a075c1988aec83af0e040eb952714cd02065198a4d0caa02243c680810a4653cc52c4081811253540408a59147a1ec452e8a43149e219c498893f019e19e4a14854d026102064098a3d01022972433c86710ea501418881e4a26744cc0f2558baa4e562aacbc23f0b5d562e3c6958b06f6101c900558bab16299cac58b0d2b1602240ebc4b303ad562e5988a5901122cc4a6a8b192b2e28ca522d58b14890db616f836d05b5566633f867d221d540e15593f8947f099c12e8a3e94db09bc2d34a4b949629b2a7cd30716314e3629187b30b4e4fd4478823929f1075e136950311de24cc43488eb0a461ecc2c58331135a2b0c57683eb02fe204c9c692cd019e526c087807b00fa32ac09e87df03ae2102acbc5230f1a45443ca8655147a293440980812b222972ac5c3332b155656598959395222c62ac8c3dd0b0220f2a6ed4dd0b49237e3d986d30a3a237aac7c08914a20e0c519558d94a202241bf8a4ca9b723fc3a587029627536c8b94a5f86622c4a216c063085929165228a5eab170cc4580558987ba20f2aabca5d079e28f2a95c32f12d529161978a44963354ac5214a9186660cc45784a4b865e292a53bc13108f20742535ca6b06622c645479551152129ae6d68a77151e147451b4a6786622be2523ca6b14ce291aa95c32f14a129ae1988a6a962328cc586c331150d29ae1998b0c94cf0cbc5334a4994d629245884a9195220cc451d4a6194c228d41978a30961f555c5348331161d2a3e5478331147134562b48d1494d729245354b1d8f3654ac3304b19962e2c7428f8b18962f148c2908b169b5b066c6d65587829e13baac2d1cf296213c2ac1c43300ed3cee8dd823f06ed3ab67568f3b216517ae87e85eb1f1d376633f8dd8ab031a7c8f44b31813a3ac225dc555166104d617880c081f70a0407d84bb026955fe3dc83faaae30b3c1628376aadf52b4ab1d1cf09e955661ba82c906f155563da83faa5070fa49414a8daab25554ab7851d15520cbc54655558a461484aaa5559aab255c428f9562a1b3185421f4eb3a1b619e486c4eb1897e5582757ceaf0cfe19e47584eaf9d5e19f4759557d8d420d32a67c7b5299d55ee2f49496a95f52bc9ff5579a18a19e4861543d8bd250f2abbc4d90a2d3d2e7a5867f0cfa4422abac26f04c609a453e4f3b83563ceaa36c23f28d955ce010801d00260af489d8076aae32abc1978a90aadf2ab41978a8ea33f064c8cf4779aa3a1de2ab6c9c901120e0c4c3556b955a097456d5569854a17e2ab3c29505220c1aab2c7950f1a15ac3b9556396320cbc5be5555aaaa2c5aab0c0db02652d8e36a8b629aaf1b246ab555f8da62c8aaaec5e92911556e1e283e2aab32e041978b1caaaf0cbc57c5555865e2deaaa9c6a123d102be05880af04b1554628e8a8c95a708f4569450f8a1e130ca0a554f89e213e434f86caaa9b13bc0a78176aa9715a42a15133a26650a2aa4c1db04754a0e2c592831321551e2a881db22fd55162b49414aa870e045765541919a221aa3fc6d3030251fc38543af84c60764a7691dd075d54a62b69528a47b0e0491e53d1852a0a4c14b93d0aa7f22dc443553d84da12bc2d3553b8b9e174c335423584ba0fec44188871022207411a550982fe1b54a845517847e145a8d0d1a10a1d48f61349503247a545aa9cc8790761545e29187b32a2d54de11e840aaa6b091c8ba4863885e144a040c52304d2162c36a817f07d61ec42aa85a311de23ac4088869286223fc0db90d7280a1c9c0af8031067e015c04087eb10c554ce0248176aa6313540e98546aa5f160c115552d85260a5c1b94709a47a1c2211ac235036d4e1e95383cd03b24e1aa95c42f2a211986332866085070a0ca03552989b638faa93c78d29e5549615c8076aa470adc1c994e0aa43135c28b551987365462a8fc5db031a104c207851aaa3b104c2078512aa371afc2ed539f87164e7c15b893caa331e343cd86350e41545e9c681570afe033aa8ac37f019d544e39981e10a7547e614a829328451de689e85188e1b135c8fc47098e1a1de4384551189ae144a5acc15d16b1543e1318a3eaa1b15bc2a445a184d205fc2d0550b8b061212598cb312851522e1c1948a8fa71f4c0665509a8fe1c1aa83c6d5286154161bd82deaa07148ca80c7b30b4d49b6011801f020d168693685a0a9ff065c1bc5243a4861692a7ec8b51b0553ee4508d28902705fc3d8815727f619fc4098937019d53e689f811ea9ef158c2d554f5847a))))) (q (q (q (ReplayFast.packedGroup 6 0x444421791112a222e1c88884a30b1a162c9be922d143e28842558661094e093c23195fd0bb54df611b84ab0be61122916c4ab08f5128e88884ab08c210bc2515111a2222e1c2c5858f0b1a2e4425593e090671cf42ed846d0a9100f6a13803d027a20ca888cb870b1e162c2c6856917212e1e2ba8b869aab139c2a04b87895616aa539c58d0b1e2de41c18ab494df355471e4a178d3a1a7c71f478583e61d141e04399873209ec20446838e8a44422eec6e324590aae1ff82ab0e09150621793a688df1044b154237895629cc23794f7046e11bc53984ab0f1615849ec823f0b590fee3c6878b2bd908de2378a730b22163c11b83fb0f8636d45c343fb895611bca7b8a72846f12ac23781d114e6588cb0787850b2208dc119877d0b1e15045ba8561267658049a285ad17122ac456e828107060f3c53783fb0666221c341881d0eae08340ae84f88a8311bc6da8a7288df11bcaa58a7288df58b453985dd0b12163c2c584ab08264df422584d5142e137426d86610942129c23785410a7e090412a806709f14df6209962d14e617742c7858b095610bc2188a170e7a136c33085db08da210c124937ca6c710bc9b1879b094158ce0f6802aac63162c2c8858f1e7e2e12b16c5910b16163c5c28f3f14e5552e2b484ee8adf119c2b7847aa6d7119caa54ae1a3924daa24dc2490936152a539c5910b1a163c2c584ab14e62b845c88b8b1aba4e9e28a8513049e1e6c2534b958f8653ca570ca730aea13ba539c58d0b1e12acb1693a714e64cec5ca4a73895658b40e8858f0b1a4e9c5bc96232c1e1e14119934b15c20f3cb18854d0eae16b43418281066629cab18c58f274e1634b1684ab03a22de42ba85ad050229cc1998d4ea74f12acb169631085e16442c693a726762e3a9d3c5910956583cb11962d2c6210bc2c693ad04fa2acc1408a7126962b7c0e88b770f0a08dc11983cf0aea53cc3e184f9171a05741c183332aaa1a0c4438757274d58c69d6823f0a321e2ca79562f8b2216342c7823f048248cc5c1866588621994253562d8b16163450f85911716163c5c884130bba12ac6ae8b1d094e093cafe922d0f361b9c250962b88c6176a99ac24f0a35128e25084a30f2a4cd239ec73d0e82176ab11c6772c1e1784b118e2aac4f16442c69626ac5316442c7858b170e2e14b10c7c30b5535762c8858d0b1e162c5c8842f1715355633f8d5c8bbb583c2ee8d552c465882b13c89d113222a444684592c4b000c20e56238b1e162c37d841529421492b10c6771c5558762748c269aab5874319867d1aa9587699c961d1c79587e2c6858f0d1a132ab0ec5f5199522fe2c6858f0d1a155c45f84ca8aaf16342c58556ac3702d401552a18b1a163c34692a10831155e3ab8556a5434a8426556198b22163431e845699cb16442c78ce4ac2f234c29356158b1a163c09f84ccac27053c015561180b2109ab07cd630cfa3922b06d15f01560ba40ee87ca867b1a6419e55cb8b0e572ab05c7c1080d521e31e845c9d9f180c02b888d290e451c9ea4511a9da3b3c28856098f6e1692b03c4b309622d12474c26f11d158161f986e50f49580ea1085acac0309f42d655ff8f1a129a88bd117058157f637585188d4f1a941a546a38d4e1a8c3d255fb8d3a1a6c3d2550384d61ed4a8183feabf31d0c32583c2a55305bc0ba924c9b3303cc9544d979b32365c12c46df8dc21b7c2ed55f78cb62542afac65909621a12970c26b25c157ce36985210e1557c63718718abdf1b8caf6c42f245a093c25352e1a5c204925bdc33316f553be0c0852129dd4ace9598b7aabd718a4af555e38f6e578aaf5c62f238157a63de876cabcf10bc9f655e58f6212ccaf188ef11e224cc48f87030f021a1aaf1c26d0966169aaf0c383235d021e3718518810b021c0008084abbf18643d255dd8f8616ba195c2930655576e13595a8aa4b022ca9255d98822120a605c4f9181613c2aebc26b07f9301e2c883ed0cbe301c18d47fd92661ff2aead2e10245574e0c581c6aba315f4ae7c27727915736258942eab970f843ba55c98b021dd281dd11d2075571e3628d428b834b5ca0f88b710ad05ae2e0800682cb05ac0028164a94f1edc13194a6ab8b080c1038f10ab8700c420e46178c8a185a7d2c5f11f4928fe1328a3eaa431b9ca9055238dca548a966c381259954463739510a663197c9985529806a466aa70c73d2a514f9e37794e0a5f7064497d43d987b24f9a9d2c677274914162c885049c2f164470b482b851e20aa9d9d3bb27654f8e25a93e28faf05fc3eb520bab3e482aad6d5ad29d957063d985a2ab7f569c37f870120f956f6306866a9ecb4ce47b255bb885e45b2adcc2470a8d505e2ab8b8191c62242583cb0711192ab65568b80a5631edc9588684a5774aec5bd54138f6e505c2d246178c2e504a964c26f259151b6a3681c8ab534b9495dd2bb2b51518e05694629a13015c684429b8fca0a6a7d2c5e90bc63e9292cc03524b156de8cc8c0cab6b1a3435d55b3a6723db2abac3c92ae956c63db94a6a37f12648df55af807e496240dc28d0742206aab5c6450cd52a0e541956aab5b1edc95752c78f724b1c973557583b22782a84c3812a1155aeaba956a96f71ee41ff4aad96f614845564b638da62d8aad5d3391ed156a63dc8684ab4f40bc83786fd20e54ad63db92b4ab4b) (ReplayFast.packedGroup 6 0x7dc1568c2d014e30ea0efc03b008230b417e8cb681ef03dc6d783f507e251ac6f180111c5e17a409b825104aa090c12581df055e30b414f8cb71a8e0a846cb83e586aa1ada150c137059e2f8c02b9474853f029c31e82a125f220d43fb80cd079a13ac14f8e0e855f03dc6d783f507e251ac6f182fd196e20c46a38e1d0cfa11e46fc41df81ee36bc1fa83f128d6378c63981df055b030c17e8c4283bf17a461680a7040230ea07bc3f507e251ac0088e2f05fe03dc1f2876b090503de0088e2f07ea0fc4a358de3026e0a2c17f81df18e618f42f480f716f2383c121824b09ce089207bc3f507e251ac0ef8c73027a0bfc61683c7002238bc09b84830ed60f9422e82af055a03da22ec3f507e251ac6f180a7007617a409b828b225503de2a683f107e60fd41f78aff160a2c042be872d160609bc07b43e587e20fbc1f141df9bc600447178c7d1c3a13ac707852d2b6d00462f483f107ea2e4c68c946b1bc618f45f48c2d007647dc053888d112e224c8b2880d12321174653801118e622ec31e813705162ea41f281df1aea321c707868d027e133cada85331c0a23e435c81670da653bc3a9860528d1077e09c828b0d1e04f447c87cb055e2e82008c13705162ea41f2948d1aea1a3c47c860b0c0618243028dcb1c4211145f180570022051c0ef86b90d761ea43a5875726ae240a5f4c2fd267232da5c9cb9317d230d47074b938c7e17a45d4813707ca31cc68f91f719822e4c6ba4d1f98e618fc2f48ba9026e0f941108d752312330609e868f007e0a2c4468897112604e447c880d00b624645d0833f0c0a24bc0b386b90d7607641d5825d29952fa66608be9185933066b284e91c392fa699c8cb70bd204dc5f4890d122a351c8af88950622456c20e4c35a67232dc5c98d750d1e17a409b8147186a10748fb8c2d1a8e0c448ad915f121a2fa261ac63f0bd204dc145888d1122457c47c919717d230b405291d5055a00ec3e54be98c7e45641808dae972718fc2f4813705165234643822118e6383c01d80a523ee04fc346888d0f96457c47c82ad23a92e3e1ee840a971b221c45b84b10cb203b499e80ed0962221c4008123018612025c4c59726f52e1e26a9544832f065c37782b706f107b60f684dd0a892de68c38699251508be7f490170742409a093c0452c250486090822f024d2dde1f5817f10491d7e121825103911ace35986510ebd2dd63d781db0aa6278256fc0ed2b9914f62d28afb0a792b7625a95e695670f74b054ab1871e2a46372872095130cc432d8a738f6e578c25992ae867b051c19e4a718c5618c42ed432b852a0caa501c6e506e9236e04f81cc91b30d5457648c9806e080406647f5804600540bb47a187422bba3bfc35515111596ae28eb5040a3b32270c41524ae4eaa250ce37094219f46a844a19c02159400385e32672330440f803f083a225c3fc888d0efe37a42708c350f42347c05684a08f434ce417e8cc089c3159400385e32672330440f803f083a223444b87f90efe236a250d3391982159440f803f0942001c5ec85e3051a19043e588f91a4613846e88e3900c605aa3bfd15f267233042b2881f007e52d423a8d1f186a38dc8ea9471066235423bec28d014a1f2a2b2ce370bd24ce466082d317d215943d082570f1e091416382d129120ca46a891bb15211d863fa81668acf497c8e945658b2e166402b80591b01128609f813d09411386347868d094335ec5608e128937578c8d88b7a855708fc8dd428191b2232211bc6c72a3508ce1fa86670f49010e53980430aea164424d858d095629cc0e88b77046e1abc3bf82330efa16b4b0093450b560a045598adf0f861efc5388b8d171e0ccc1c183cf05560ffa021c4ab14e608dc2b285c90b9617cc2b38761047a08fc13e8a030b562e1c3c587890a9212842708519090a113c21b80429407158c539476189562de45394567895629cc5bc84ab14e608f45c9858f095629cc2b3849b0b222b742708563046e15942f984ab14e61124227806b0b9617242d587890a92010c2424565895629cc2b3849b0b22163c5018b79047e09f42b2923315b9159691984a1895629cc2b281d1093608dc357877f0b2208cc3be858f16ea2e2455883cf0ac258a41c184a085570aac3b04a03895629cc11b8a030d3a1a7c2b094f50b59159e2b39344940712ac539849b0b22163c6aa911109aa280a888c4ab14e635542098b79047a1cf42ed856127dd15963df85650b5535565bc823d172715845c3c5470f1216aa5bcc5610b5929ce24d858b0b222d120f8c1f12c65010e021961a94df1b8c3e28720943f063413881c8942b2e042ac47c791321092251d31b0ec5126e24d84a3095615a49d044a185561d84aaa449b894612ac50f849b09421f1c1fd84ab14e6284e2ba96008f0709fc20244a18956128c2c6858b0b1e128224dc4a30b1a163c2c584ab093612861fd8b908937287c2c784a30b1a12843e38b79055608dc24d85f314dd126e2c7858d14262854251849b0f1a12ac9d685752c5e58acb0142ab846e1abc3c182330efa19dc33e82aa943f128c250858d0b1e162c5c887c31725128625184ab07f5126e24d84a10b1e16345a544a1894608dc34f878d0f1612ac2178a1e893708dc34f84a30f1a1e2425584610942126c4214a1fa66a129a251c4a3222208dc2558d548947)) (q (ReplayFast.packedGroup 6 0x2acc15281d107de0a4418082fb18fa020408c878b0f3a02246ba95fb0d95046685b8023081e0244a6a8089066242dc7a58d750e021b2c5718a930ba604642718fd721222c5c3bf4d759e9642dc38094030dfe19f48804d55a23a3aca6a8c4d909e9351e1f183089a47009c0118017254934561aa82b4908b211433f8d15108a178c221867923263e5268fc6190dc610fa68acd150cf2211268cc5e308293456207806b0522011c01588450bc6110c2228d151fb243f43018d1f0c4e24144859147112a3464059900b0622458a68fc701059e42da68cc5e326de3bba68ac67f1089340e188863f1baa00241734cc1843654ca422d33910892a4e77c867d1dd92116035840f19820a44023802b1a06110c207806b0522011c0158d15088a110c207806b0522011c0158fe3013a2112518c3dd26d921167a580a1013e0b3c85b8d19146229840e88ab3151e2a4c25990ff2012193c32882e7108a105268cc1af1e7a47fc0688309043e121268ac0bf016611fa681d24d05da0c8a679d1f70076497a660c443088a3e4a65bc43f0b9a11c263ec40f064a4a041918b930f364364271924c98e700ec08c94709727174c5c94c4984820ca261acfc70622400a271c40f086a064428b84e30bb52fd668a84f897d315d42424ba58f16545a55ec30d01660c12459c03f027a06bca54480f87422fd417444ff807e2af43f44491912e222a20dc03f083506d68e7918e8073110c0da80391676027404f8a99058a0b3c24893ad29e608fc120878b0f1a1f0cab883292402564c8154039813e2a6401c851f085e2cda248ca51096212cc59a8b3b085e53cc59b87c30467148404441b5888611140da8f4b20de19dc83841b59e96416a01cc1b50072027c54c41b589fe1114035841f00f22cd40da809f013a47f454c8a5104d212bc248880f166e10fc28f861904661e9ca7e953c901f03b4257826923fa164437195230e422c843d387bd0cb2360c7228b3f117215342a78b772a622ce2248ca5101da2bc499888b91006564c09241b5966a022420f809f013a2a645288523095e53f45d4403980f22cd41bd81b5011200e459b8181013a2e949fa41b586f609a420f8079166a0e4c590817f0922147c59b86e317d2027459f8a510f5a12bc0768d83116622e44588811100623ac0da811f1a2e169489b815d01862ce42a68ac91c664f62248c393164205fc1bd841f00f22cd49fd880f102222c4477809d14a212bc07684912a7900e6164819b073a2e840448445166a46040ac8523059e0dec134806b00f227244e289c70886025c04e802b14a20284257938d27ea43ec7c7803902f605f46814ba5895e2942284c6e30a2d13fe5d285951672165c59b84ff14a2166459a80ed0cb230d43db93752bc623ac4588d83083e578c478913f11d61edc136858b174e14242508479186238b49d280072932111c08a8be48a1314bc29888ff0a121f7a61acba50b322cd427f8a51095e165c59b85951672147c28e8a99011230d447588b11b0613f462484a10b02160c59f8ac90e560abe0ed82ae9893165c59b851d0112147c54c85951672094c3ce85510a9e2b2459f925d088e571a61ac7b70b322cd427f8a51095e165461a8b38974b166459a84ff14a212bc2cb8b370b2a2ce43db8ba50a3e147454c8089189222c44758c35a3b630d4616854d167e2b24362929c9893165c59b8ba50a3e2a642cc8b351b06107c61dc09f08952e962cc8b35095e37f227fc597166e166459a82530f3a162c3db8659095a30ec4758ba509fe0a9c62488ff0da61b740448b2107260dda624cc490942165463e8b3889ff166459a84ad187623ac5d28c490942165459c8c73159213fc63ec72b0b022cfa27fc5951672076c13188d70b322cd425686590f6e165c59b858b12820abc47f850509fe37725d2c4bf174931ce12b824501b303649714c49987623ac43a88ef1022166459a86590f6e165c59b85951672094c126879d0b1615342a8854f15922cfc90e80d9283a4bdc6798b2b078e2a640ae83e90e6646ac134851f030206dc47f833506b20dec1ba8b209877166459a84ad0f6e165c59b8595167209141268c35167e30b456480d90b0e08940b88a9904d2147c2d34c358b322cd42568595167244dc2a78ac90b061282616c2630aa216923bdc1ab153112463bd849097d3571c16a929497c708dcaf84ba984da54025d0c6ef29fd1d563aa89549227244ca304b9385de45e25bcc6031ead2c160d9947c9607015c67a44c980b222643e584c9289d2c06b0b889e891f03b413083e70b222dec9ac88872a92123a57fc24f048202540b981c8906309f40c583912889123e442891f110e22dc40083330f7209acafa865901da177c24781230c7a0314329914d290d20860bf882125991d4e1ca941a8d6f0f24973460586fa0cbc95d45338ca6452c8f8445d83b20f3410743998f8a0e62157c2630aa2582457d853a8543027c04e8a32853f441433c9106853347b436541df86224752008c0111c5103de1888aee80230fc41f980111c5e03dc5b68d7481ef03dc68c81df053232dc1808daf074204dc1f883f518922bba14cc1df01860a6462141df985a00ec07b8d190bd2077c0fb8309026e0fc41f783e30e9221c46a3890d0622537a0efc13719d21fbc8af8c4923a903de2f483f107ea51ac6f181df01ee) (q (ReplayFast.packedGroup 6 0xb148388fdf066234a24b6c1e70779259e96286b892c743ecaf149478c82251c4b18ed1060240fa4b1c0f905a6258c1808ef10cf23bca4b1c0f905a62576871867921c9251e4ae864101f20b4c2078449013e0b3c2eb8029078e258c4a3956d2c16485c8f491ff2469258e01484131da211e407191ff09e1257632080f905a60b3c4add579205d134e2c7858d09a5255e7028cd490271eb4aa34641a67219044098f8308223e342eb85c91ed23e7431e94bb0e921d647cf86cb1f361c544a38f7a90273e0c07c8029003600ec01f8ec11e063da40718177038a07047bd8405102519063208f5912ae00ec17f8ec092af19047ac82ff1ed210447c68ec1014e105c44b87f90192372c07c84471f3519062078f8708263e5c2088f8d0bae00a414680ad0c82255c42591f1073e0d3c7b983a11f06256c0a38417111a459445d87cb08b6108ca21495b81f200a400d803b007e3b04781821b013e05da4abc895082a17a47ce4947878e0fe44e4893d8f8a101a409c3f913911a0627a876b09e1197627684828b3f17a48e942738cb619645078e3713710616488841c81f3103c22686352b3a12f487f84b5097e188425580f9030a09cc04c895d136a19744db4273881e03e48248e7b00b2113431a959d097a43fc25a84bf0c4212ac2cf827312e225e4aae865904de4ad22cfca0f144e19649644273830a103c07c90491cf60164ace84b5097a1134310859f141609cc1bf93588b3f09ac01a849b2bca0e0c2f6838484e7282c4db89ef26b20adc1bd8383127a448c4ca4185881e03e48248e7b00b2113431a959d097a43fc25f86210956196c343891d126606144bd948904e617b438141859512276a07cc40f089a18d4ace84bd21fe12d425f8621095606144b680f912f20cc44db40f981f22a244d840f98b1625c44bd895d0cb20fb413986810b3e531c07c8957146225fa340c8ef11d623c4499891f0d021c2ca6d837b156625fa139c6cd0da654744b94185881e104c04c833312f625e413794ed11de24cca8a8967192606144b9827312ad1976af18659255d0f7e2968ce084ff182c40942738706237a0c2c5d700520e4415b92cf247e0bac1a740f98a9a15542a7895a81b315d425596008133061406c8273139209fca0385d70b921b2c00d8029013205dc91a409981f24c1c3a980990f1a0bfc96f4273830a10442c084bf08f503660c2827301f203620c2c3df030a160c4cf418593920f7c7108185273e26fa1c6c0c308b906160c292ab12c638dc4f389c304be07644e7859101da2ddc47b85750ad2276c68b89d4830b258c71b818501da273a0c2d2ab12c615340c289870bae00a41a789bf04f60e340c58daf06e9061671b851b255606140ec89c28a37103c209858f0b2226347668a04830b4aac12f8185130e34ec7f183eb0fbe08ec40a88791386279c4a383eb1c6e0c3c39683cd08ba07949538337139e02243d486d51d6646dc4a6865d236506161f5825f104a05e40c2851aa20b1e6c19250fd9df227427f1c18502f2274420784130a29146e4c3840f08264c1c3c5851b13a138862c083de92eb1f148a843df87be258a4adc95b1c4225d21efc9c91fc60f7c87e50ff8f621edc51350fd84ea501c80550fba282277a805c5d70b92104c36584ee9fc72724aec8fe3133d3e56014801b08263e527f1c5d7005217242098fe323ca4d3c14183dd2a661b2c27b4fe3a556030c4ed89c321f63f8c87e855113ce402c4ea50fd83b2162c9cf825f1c6e43f41e3875321fe169447b89bf139e261c0768b76a1ff1e9c3d98407072e022287ec1d925a53f8e0ec8fe3079a4b4a87dc411245942463c4840aa01710442098cc8a0131f041e9953724493f8e4cf855513b53f663e587e301053f5e371951c9f2b05dc2784f91a6723e427c9c58108f53d5e2c084829e7b18d4acf4ef9881e104c766c18d0a293ace1e694289c7309f449d4e378cd2103c2088105095138be123823f044d38a607184829c4307a49dd4e1d93be4ccc96b4e13871e1b941ba823f237921b613481d710da4b32707c27127e538161e7945499ab3354a2a4e01879623a26fcc3cd226537a6a3584829bc70f5492d4ddd8aaa098c94b40bd817a11c21dcc64907720be26eac56927653746291817f07024fea624cc490815372ea668f8e9b5f1e2c8dd4d818f121ab26bdc31f060d00e6221844500722a3a6bac5c528f1348e0ac918098fb09043c6832696c313642784b5f85de0c12284c1910a111b0e3cd878d0e411af635e86c30bb52ac61ed9216951f4ce47c948458f8a2ac2040d3391ef500e604e82cf008e0a44221844500d6103c04f82c5108a02047a590b71a46480438f85f700722a3c0d78a451e7a31f45c98149029e0bec36f85091aaa1c841fc87c316be147c5b04039808e11141678443216e020404f806b05220b144228f4b1a46480438f85f714c231f417d8d5507f200e2691d0b70046103c9f38d230122053430c8f3d087e06bc9dc8a60962f0644abb4a93832213642844a8f86fa00e23bfc463087d020616282cf00d611142218047013e020442241198a460222040c291081e020438f91fd0f8a17dc203872105f61e6c30c86e30dbe10fc231864c810342dc7a581d1054a2acc0408405080e08fc120878b0f1a0ddc19494d501120cc46ba86cb2a422c5caa88a8e8103) (ReplayFast.packedGroup 6 0x467a426c28d1099075e12e81d69457040cac14a278bb2172c38a86ca9447021c198952b010d286e8e4895093331edc4cc4a0f82e249224ffd2dd23960c6a4fdc551128127de1b2823a85c70ec417183b293e3193c47c49ed808636aa4f4c1e90ada4bda4d7d3df0b49262e1cb893c91bf09d49cb430b81860c2a171c2e32305021e4fb89d9135e0a4c14a9423010d0f663c693a2875b0c8c3c682412375033e3db86592546277a043c0870f6e26bc06784ab05260a5419180e512c20ccc51389ef25e90eae5c08414810f1edc4d780cf09560a44149942d0f364f441d5896b13d209b41ec837b010e262c04f951905b627fc310844111be4f044fd4087819e12ac4d7942d0f364f444f4837b052a0a4c191824f13ee0a440cd839d0c6a0b6c03c84432682021c51143ab92c226bca16878d260e09b44c28295052626bc1918241285a1e348dd837b280e033c14b879504920f143cd93d1049e039432a87b709560a441d682db00f2110c28c89f107564fd40c089ec93e3033c25589f713e2286c9a043ad8f6e033c25586210882146404483ab11be27b21d5d4c711de21a447b88eb0b160fac36a92cd16ee27041d688fe819f26bc06791f9141d033e4d780cf0755281e2a88eea875747e44b040cf935e50b43cd93d1019e26f21b1c51913d9033e4d783ab06c6033c4e343d985260a4416b8a85013e01e44c581570c6a27fa067d42d052a0a4c19182410f1a0a448dd9307280e0dec4c280890f6e148c0ab94c700f223bc16d8933019d0d8e1d5826d0212162c4d7832b05260a541ec8333140e286496e8a2b285a0c8c3cd865501ca4f441b189ea940f0f641998297052a406c1d08fec87b326bc1d5826d06560a5c1998a271dd64b7451589f503e6281c2a8854f13460f645084a2b8a9a0ccc5c64a2785220a541e38304875727dc4ec436387d60a5c149829506661ee4135901b1fda3ecc1d4836187560d841b1927a944727f44c5851f13f5288607692e0941f27dc4d7832b144225de5078976944327dc4d7832b143b12cc2588a08943344d47758a0f895a25ba505c5551dd528161e595d686570414334832a93ef26bca168293052a0c8c120878d23cd27ce14b829507ae49024f7c0c32acd279e1f089d493b70f744eac291052a0c12155c37306e21e2c1554745877a08f484883be83e707cc3a249d18f6a4b824e7c01b0d8a1e4caf58d42939319644d248c7abe6231ca7749c38be2178c7b64847807e211a4dfc79b0f1a1c62370c6e10c3d211e423841c937318fca6045658aca3c5a4dbcb2b079a2cfa4dac26304c2097c5344745852e0a543a283c49363098412f896a9357006c12780ff0206073c09381ca935306ac0d78e7a934b1ee4a4e40c980361afc36393be8037006c064499f84ce4acc6e0499984da265e2599328932b0cc473945d78f76175a4c9c4c12ac1264631a82dc931f03b425792912a7926261f381db1879261e37283768b471eb42d149818f8a0f442034385806a0e12014c591005125fe1c1826716f525ce197837f235d24ee21084c724f9175e67b8a6c8ba309a4a4d440984f61f041ee84088b931ecc4c84585a4d657022bec26d2521104e1538d98881f0e0c4a54273879a4912014c65f1801006e0148fd70112006c0148ef90a46261a00dc40f082600a428a823f003654743c585af13b500a62be802904e6276a2bec9d10a3a02244c080288a371f045c742738826006c27785d70b9209f4aee893b0d9500a600d89730052286413993512816402a139c01b1f2900a600d8f95003600a41399351201500a62bc89da803700a400d840f08f230ea014c02912fd09ce4ca8521144d00a601481f71df23f5c2be827288b74ce47ae402988263be47eb801b0bae00a42e485810d9654cc27a40998d32116a00dc51b0132262428e8585003626922c2c51b1312147437980990b3616142e8498d848e072a4c4c0990a3602244b98981813e3cf24bfc51b12e7274428f89868bab528420b451b8aea276a254c30d060e0f4417c44118f720cbc34340999fae3be404c857504e709cc4c085230b0626a2139c58313550266207951d0f3610442098515049e12a412387930a9625fc1f586cd1df23f5c2c089730a3643fc04c8a271446283c51682730b161cac256890311e630b204cc25d081e104425483eb0a460e045108a0b145616340ed86590e56532447f80f310fe02644db451b882226544cb8993131a146c4cc87b30e56175423f497b895a1964a0945d5895630b4a0088ea8ba328642eb85c90baa174450e8523131e05c44bd401b8b021bcc0fb84131312006c27a49898bae33aa4c0c583130125cea8e878b081e104c4b98514813302644a5955507924c944fb497f881e104c77c8fd7192626244f985230aea27ba4bdc4130d9613d24bcc26103b6083200dc029003643f40bb4973847e479a4b8c6e506e5251e8a3827e8c831c7c04440f98e3e51ea064c4110192190407c82d321ea414433c90f688b7051c1d0833f228a47c2064c64101f203242f485e305a64422064c9710c7a251c053803b0c821074a5d888d112e22648a391650ff2116ca4380c9019a1cac0ed825f0f5603e4207841305a60b144b9904920ca35147da8505234925ce33c833121de34a47ee4971928e029c01d864101f2103c878841d111a225c8a387f90192)))) (q (q (ReplayFast.packedGroup 6 0x9b404383310f6e162c32d92cb1b06208c14392b1256a14bc2988364850f021c427845308aa03ac198828705c6476c7da8d9f1a5e23ac01780590bbe180446b8653233a2434397960d099214ea171c087109e09b419885510a5e14c417189df0a0644fc47894ec85c709b404380eb06621edc2c5865b13aa0f1c1f68363151253b44c785df11d600bc02c91c910ea23fc48982e306350d8e20f87b70b16021c32d83ed052e0a4c457868722d2248c48d86cd0a024d848e4817906c60c6a457c5df0c0245bc4868915121e22643fb87d119d2189c000851d0855213e22a826d01d60cc43db865b23c6387442b91c911e6200448d8c2d024a4f34343802f0bbe2a2a1b2c41f010e0cc432d83ed052e0a4c42786852726248c366850126c205e41b1c36506f20d8a281c26d010e03ac19887b70b16196c1f689df272a1fec28191c911fe0c6c1b288a090471b5c32f8879259615ec04383310f6e196c41188571246478c9e688a78d0e177c345487990f22752411c08713aa208c43cca1107ba27e2411c26d01d60cc44008123024a00bc3db88f30b4a578c2c583ed2596360c05388790a0608ec0fe855d1046239a43cc0eb0662196c43c891b2392478c18d8ce122ba469243cc3310cb64f34343948722ba513a36bc65f13aa25f436b83dd12d51fc626a85148daf197c4be896f0af6021c32d89d5078e0cbc50c92dd04de56a4443887f110a22dc8e4891f283e4b5c20885df13ce25642a8868b99c245948a9465f92c215ec345826d0f6e021c36b899701d60cc432d868512462004092802f1236472445b92b10aaa27541e3939d256a197c3f846d78dae021c2aa89ef1b3d1b5e04383310cb603ac3db87f1115e4bcc043833101d6196c13688af10ae0c6c8f1864f0ca21edc2c586d71172200c092812300ae21e236bc087066203ac32d88af10ae0c6c8f1864f0ca21edc2c583ed050e4b2c6c180ad00c6229c43c89df1b3e1fec2a7874f11fe22b436c86d71141229e043885723c64b2c056833101d6196c18d86030c9e19443db858b07da0a1c7da854f0e9e33844568903114e1b3c483487990f227541e3808707da0a1c017891319d21cb43f789032c1a0b8a457c64f04da23cc40088b7281a0494091802f2596029c8be47f193aa268c1ed89f88c0f1944198865b04da03ac3db858b07da221c43f88f310024724af185a5024a048c8f1831b0e9e00bc05286030c0e23fa345c0870662196c2bd80eb0f6e162c4ea83c707da4d74aed942f1432569496e89ff0ca21d3c443887f110a23fc40091c9123e182447a91e3082200bc05286078dea1fc22bdc08713aa0f1c4b080eb0af6181c34589fc8c0f15ec043896101d6181c4ea83c72ba21a2c4d0457b8c0e15ec4ea83db134d15ee303934d133912062bd84bd0901181e30389609103076404380f30b2227541e38297052626c44b583fd110e21fc9b091c9286205e418d86cd06ca0de44b2460793aa181c1ee89c7109b021c07589d5078e1a2a303c607109a22049968a08910327942c8825f010e03ac32d87ab13822764141c72d03b210349a78283071626140448c011379213630381f707c62752345c9ef285d181e4ea83c7010e181c345833104be0f444f98a29140228443dc95d7097a15d45c6468b93aa0f5c4be460792c21d240fb89d507a2181c4e6465fa83e4cc496b8d9919c222bc45387ed113651f428f91a48c0f021c32f8591133a097c4f289d5078e0fb41f189c7073e07cc19687af251a274c443887f11021cac2a9919110fa22dc8e488ff12561d8c2f392ff26624b5c303868b109925de50e89769fdb38140e44de589ba05bc278407380e63792033c06704493f8e081802a9fbb13549ec856b2a693f5e0ed929f29b2252a29ec1db04c614f27dac4b304da4a4a7cfc0010016059a7cbc07700553e56395854f11fe23ac2d14f8d8ac216bc11f93d897f70f8411548a1914209fa29cc03117f5142e30a95de8503142c14085388d7b137c350815a8037006c35e4f8380364ef25c9c01b17252f8e00d8be2824f006c0934a71803629c211bc01b046d20ce00d88328e7b006c39e41f1803607c27bdc01b2551078e00d81e28dbf006c36f4091803602427b9c01b2425277600d89dc963b006c58e4f6d803655ca330c01b0cc13da600d94249eb3006c9b940f5803603d279ec01b277d3c5e00d92689e07006c9ee4ef9803648420c3c01b030d019e00d80669da3006c9444e7b803645e271bc01b23b1388600d91cc9c17006c8e04e07803644ea702c01b2271380e00d913c9bff006c897402b803600aa2edc01b0bb537ee13e93c89beb160c90c4ddf98820222244c5951a6e32ec6548caf196a12248ab482b827a1a3c41544bb84c612ea502c7af1409104632d841092af0fdc4ab4b75879e2dd26e5c73929a5126e137849a9b870404a924a2d8bb228b2536c7c326411eee3dd8a6c9b831ce4a864daf8bda4dba5bdc26b16f531ae0218c6a9a7b010c69e4bdd80862f726d5c0431c0536460218dfe99db010c6764d6f808635ba6a2c0431b2132b60218cac9847010c6114d438086381a68bc0431bbd33de0218df499d7010c7054cd58086370a61ec0431bf530ee00d830f010e4932283c58d0a0d30061f594c8971f098c9214a8584da537225dc7ad09751f5e14787d694d30decadf4a2d8dd2) (ReplayFast.packedGroup 6 0x13bc21587e103e6248449a9127059a4ce465a8c9717722fcc01a8aba926b07cc129879d06ee33c4644912716e2337c44688bb17e52486129878f048a1e74163863505a60ddc0e7884da37648023f0c54d09de13c420f81f304a61e741538377224e1f848d2892112de21341aa827f1082225420a85e91c3124862a684f109de07cc3ce8253054e0ddc8938d7706aa228c20a894711191f862a684ef09e2226444687e1082a228e2f48e2c8fc32264446889f118207cc3ce8253054e0ddc893841f0fc221346b98415082e16e400284ce8fc3228c3f0835504fd10ae0f9825704a609141268d97130a10ac6b4892119c624d44b48d94926b07cc4908ce3130a25dc2758db91b52174c2f68415111a225c44c87f9126a364c93c8d8f296a2dbc6878c1b18e634ca49ac1f312ee13ac6d485ed082a22348a389851242338c031844717a234a4a4483311a6524860f9842b1ad2094c4c28977049a095c1228d97059a2f4401a8417111a225c45d883717e636542758da9058e24d464e442b930a107c4bb81f3049a095c12982451b2e1cbc2a685970f3a165414b935b029a13bc6ca912729621a8427e8377073e184c16385db193a2dc44468899117624842238bd100b210ac2de84cb0a5a363ca5a84751a1e306c8ca8da4924307cc126825704a609146cb85930b2e16542258d9300d201142ce802b172211ac490498da6b6449c277498583e636342228bd10882364c30891d700a207cc6d285e9297234ca4bbc1f30a9a165c2ca85991816007c4bb8d8d12fb184421f497783e6318c44588970fda00fc4bb84471b2634cc33e8da492ef07cc126825704a609146cb888128fa2f424b4c4fd12de29e4a21490f861a0c1c17983e29173095c1298245049a22e2397c5f30e5d07ce99c81f28e5f15342e3872e8d6b0b445b541f383e61534487872f058632ec66985ed082a224c48c868912d2001c37d86b492d30b2c0f946b58d6a3332487c1f3054e0b2c0b5483b8b2e16542cc801d003e2026a5b84708563178c15841f383e6243c99c8007192219e46664797807e20240b441f38f3a094c2a6883b09e22b041bc81f30e2a17cc3cb82992b22094c122839d05aa072241dc96903e613ac38a890f267232246668cb5197625842f48415111a224444c919712de32944b28b6f107635d24b7c4fd234925a60f984eb121e25a499c896b991233346528c05196a32ec8fb84fd160d25a62a684410909249e08b856690534ce466941f3a67225ac0f9890f19a632246668c4b0bce249c145896112de25a4650882892cb15344b2496f99a633343ab89270bce15344b78ca50882121439785d316dd25be4b0828b0c1646724b5c15d24e91786346868f0bc232d24b4c54d0c1632944b2c44108f5258631e863f195252d464649598d7616fc8ac49278d121a346dc8cb48bc32b0464b41f3800e243c49385e1267233343ab81f31975254e99c8cae924f001c2f0933719a5243e48782d116d649d2487c2d1103e2dac003890f0bee15349b8888f0fa22f645518298921f091428d82d10d8a09141678b6b0a9a094c2cb879d0b2a07241ce8379120f4d6c27848e7a67232ea45ccd9717ca06ac63b48af8c5a176a440c1ad035e2f4243ccecf12a9213e046802a909b35cc27e8d6c90470cbcad4480f995214b465a480383021742397c4f91b7213ba2f2c11d16b517862f085e519a51b5e77c8f828c0f0994a02945f0245140e34785e70eb218fc35d892722be04e4407410381fe040c7814287827e133a141c5f30e2a2b8a0f9c6fb082a224c44789190fa2455208ecad10aa62d4a021c96103e60a0c4f289d507ba271c1f0899d078e4b9c4438801103a0f5c4e081d904d6021c07583ed109a559c25580430966030c11d89d904120474984819d13090a0e043832d138e276c4f241f383e6021c198896083e72584141872f03e60a1a243c885123e1eac32d84b326ba4f34303868683e7021c075848713aa0f1c4e3865b0f5609ac972888710fe222443e91c923c625440f983d501c62704396850313a615c423e4503810e0fb414b82930b1a078447f823b0dae1b340bc8379137907ce3a489d507c626741cf81f312a64bfc4e94283810e03ac397828713aa0a441ed83d11a7a26744e0865b0f56097c14189d90966140a3f5c72507891cbe25a82868daf27dc4a6465f8fde33a22bdc57509f114c6061932a8a5f038ca6b4503896a3d92280c27125ee05c44c644c984da048a22ac7b70d0d0d8e2a98fd6850f0a1c255897706c625bc22a930312f91156043865b0f56074451181d1052e0a549a594f3275a25643c4823d11020f144b44363810e196c02184ab066212c49818a110f560d8c0e889f886c727541e395d706c621fa1b2c27d27590d8e9818a1106c629b45064363852e0a4c14a94f3275a1e2c3c4823d047e0de41e289eb2a0e27d2143c9d5078e021c1f6865b0af6162c3db865f0dae0cc4075826d05c60a1caed942f25ba27fc443887f110a20048e4891f11ea478c208802f00ae18fc2ef86030ca6243448a890f22be451c3f587f70fa2518464f808319d2189c0ec836110410b8e13680eb06621edc2c5865b117222c442c88031236478c18d812502464f343438057005e18fc2ef8653121a24548af91470fd61fdca308c9f010633a40ec8b76850f197c36b88790af6)) (q (ReplayFast.packedGroup 6 0x1f4411984e702d60b3c7208d948467207c01f80070f1e1e7438c94531c362b046c2813d0466059a2c4c069094230a42738ac1188e494460a403980d212842c480391b8a11e460f403980ba110c01c8d3e8b1316240038c850bc6017401d841d111e1f4472094570b32110c6c982cf195d16660039457194a001c64285e30076107444787d11c823634167805c8b1301742228dc5088e0172246cabf091a16242cc800700ba4ce4654881f059e1be40d78d8e8b33107c2c48599089116262c4805c8df3178c5ec8ccf26e116261668447157e12346f08cef03e646947048c25113222348fb448d891a16222f7c3cf11d1162602e85930b2e022404f8c40891b123402e85ef013e017403484a10f1e164c2cb85890f3a2d3454e85830b0209a45668b5103b644dc47b888916ee2c8c37c872105a6111c4a946f98b2e0dec1c7894b166d17be2cb8595169516660348473094101fe30588f880bb4ce402e80690942166462584ed00ba2ee465d807f19a6178437f92588b3301745dc8cbb00d212840ae85ef09ce2b042cc8cd28bdf01745dc807f197606cc018815d196a17bc09f92651a2620142dc884d19ad1ad62f095ae83e701a423b84a080ff01fc02e88e680ff01fc02e93391771051634c833e80ff07cc0a2807f00ba01a425082530b26165c122808918820724276882880ff07cc0a280890b2e164c6208253048a072499c8069094213a40ae805d00fe13fa2cccc97189606b425744ff80d2128465a84e91895051637981450e2a4ce402e8cd30bc249620a2c05d0f1e1e7438c8947035a01a425084e7000e051465a89470bc649920a2c00702d60514a3341f383e601762cc879d00ba1e3c27f86f88b33017435a85970b261664126825704a609146208d968df31c7404446b580ba1e3c12291bb0b3213fc02e82530f1e1e7438e8089240238941bb82c7000d166602e8253048a073a27fc0690942139c02e84ed0b322f445d98be109fe2f922ccc069094213b439784e700ba095c1298245049a16646ca8d9718c62204a55459980d21284276872f09ce16646388e1109222c0c66d8d2689231fb4248459980d21284276872f00ba166402b8d1318ee22e409f87dc8b33017403484a109da166463b88b9027e228c91b4599848a094c03484a109da072c2cb8599036613fc628924f18d213f454e405d84a6164c2cb82450d6a0b441618007103e01745ec803f0bc61c8c5dd81c917ca310459e44af8bda49520a2c7e5028300cca41407f977254a444988d3112e1fb444688bb113200d40cd9483173e1a3403485891a6e213402c920f099e109c293807f0df205040a280ed095e09b493f85a4928f01a425084ed18b11c8e0038bc71a96015c2f195c30e4614e249aca39146e147451d492180264eba483c7492975213665a84fd1a6d20ee022809f234d10ae38093c283e74ce464e4069885601a45b5800703e620eca2b8c9c907701a4215883b16d6001c42688e68857153421584f8901f2ce459d854f167d10ae4838069000e05ac62c880f035e07cc2a685970b2a22e44908cbb1816251c9b8803f02760d544468897228e203413f81691b9e0814221842b1b6124860348b08920f01a462c800703e615342cb85950bc6302c09d8907266e3272483c069000e07cc9b888970ff200fc2a689070602306c2418203296a33a4687490783e601a40039371112e203401f8b971b1121363808088901f01a40039457101e00fc034881f000e178c4268414901f01a400385e3083a223c3e8892116d624d440789071c82251e2a684f1158235da483c06916d607cc2a685970b2a241c6b4480f80d2207c4078006926b01a45b5854d02d613e2490c069000e178c20e884d83e6327444787d100d2001c4268e41197521360f98c9d111e1f44034800717b205ac66986fd242920ee03481f318a9203e2f192548a6b459445d8534823b04742aa854f159d1cbe01f8035176517be65a85ef189510ae2a68301090901a60f982530b2e1e742cc842b00d21cbc407924f088a12241bb8051109a20ec2758921126a25940208b71111a04e44b38be11796251c5df496799ea239a4b2c7ed112e2dc24a3c355067920ee40784890a9a13bc41d8964926b32ec69b8d13177121362a685970b2a2632407c069085607cc99c892119491cbe034842b0a9a165c2ca8c0b0276007c2448c69101e373a244c5970b3225f2034c72f0b2e15342ca8489181604ec0348ac1085621344078c5c909b1cbc2cb854d0b2a1224605813b03e6091412981cb0f3a01a4560837508564ce44078c4b058e31441aa8a9503660b4c5d9480f835e1f8601f94a88e5f165c2a685950912302c09d8c770f2e080c1028c311b620c04473448980d213ac6dc8689091238c42f684151126246435d87571c591226244854d0e5e111c23d472f80d236e434484eb08561cbc5fc8e4b036600d4a6284188e5f1bfc2f68966891301a456084eb1b72174c5b7879d03e61e3c38e825306ea10ac2a68245090a111c0e781f30f1e09144264069885607cc49088e726721cbc2a684f109de10ac3f081f3124224d4149861304a61e744a383750d42176ca58814d0b2e166465a84fd101e01a42238045005611ac244480f83e6094c2c98597048a16540e78bb903662adc55a854f0aa2203c55c8a7f296a4e424a3c54d09e2) (q (ReplayFast.packedGroup 6 0xfb401449898b1a2622410c3eb1041181632d8604964f0a34b064b238666576a359c7b10d65277614b89dc816702cc17f947300560d1e0f58346817702dc05d81ba936f255c4db9454961351ac23f45978ba6165a583c47f08e215a42424afb96b62cec1e78ad0959f0dd4a968e0695830c1c17c83b7860e0edc1864091aa5a024255fc3d7239e1a0255dcb35283e2bc255cc2fb2ab52ade17883c4956b2cec550837d16492a8e1eb82f8868f27541a383c2951705540354a7f967636f45974a79872e0f8a1a3c2f3068e0f0251dce030a2d28de05d82f893f72bec4fd405b8aa2016a4d8c9b100fd12ee1e684ba945311dc2a346b58d6a176a511d3391ebd287639c807e94331e543b9454583023b8a108c137042107c60f885449423091c0608e0687770eec0aa83508d4f0f0c0f586a7077d06660cc806a81e703cc60347b58f5a4a6228ac7b52ae906460c88514941b0fc4035401b93aa006c3b74a09886e00aa500c05900ae3f32307c60f0de127f61328a4093f3093c12081ca93ef11fc2428563296527d64b3837884a709ec1f791ad23d6094a28ac4d90a29138e8c684e325f51c2e3d8870a93e717cc12b86ca84a7184c129471d8f361e3438e49ef8e7e1d0c53849eb9a46463a461c8c32885279e39f83c493cb1e4c3268966833300740cc49db88ca210a097c24304aa04ba4ecd24f036b06d48c049d38b0212124e6cef10dfa3bd24e3c25723d127064b3807e930b04044c249bda6723afa4d8cb890dd6176a4d3caa113470e0459249a196520e04552499d94a228cc1be8a4c932f022455294051651263e18780871ef512861fa84a123a126363de8dca930b3c0c0e449778b0213ba4b5cedb0df63b724b3c6ed0dd2176a49acdad12692596276848492c30c3c04386670cc608dc4df46478c8e01fa4a9c6c90bb5251e387871300fd0666011819882b7056c61d48659ef60892119c233042e084c43249419bb253c2473c8e7117306cc45c4927924e250487686ff21c5250637e870121cd15ce2b990a8925f101420382412715249e85590a70df64292473ce57035e3a9245cc1ab1e65228e74595a3214915ce2b990ea910334a4a378840844f092412082268e371e4c3c4871a90cb06640354347868e176a42dc6df037121363e08c4882b3056427b482984220b0240fc1e300d520160a6802a8fcb1d5c3ae90468fbb076c39584a28d4b1cf435247a58112550c543479d83e2151a2a1c73d0a851e3e0fa806a8ec3380c28a472f91a61492391c79f0f221c7237cc23700711ad68da84708d4f09141a646a58c8e11c2299c63f0a651a8e85a90a10eba42e234ad1cf25de4d6a346c0370ec232f230dc1f108d203022f0c1ef0b3307ac01543b384824b6a1d8d4c72362578202dc73304c6148cae088eb11ae25040ed853b11da205c43a88ef10d20fa43d98d051a360ecc1d88695014e05840af87d7288645fc462805b10ca501419e4597a45e11fa2cac4d526d5164e17b81ef26cd01c6249924e80db01c4036806a8b1300d449345739e6e3aa48698cdb0fda225c4aa8ea88a33011424443d38e760f4c3b8450b8a461ecca73917b1ba1141e05d806a89ff01ac0f1848889a31b8c390407388861462003c00700e51286003850a80cf001c033448d800e1a9a244c00728ed0aa60038e0e815f001c0574259800e1a8a12bc0072bf5094e0039116849b001cb0241bb800e06ea122c0070d4908ce00393e88423001c30d41f3800e216a0dcc0071c6d05ae003917082a7001c8b0407f800e1e92035c00704b101a61f081e90ae62c9a02ec0070d46054a01cc6df0e39003e003821128ed001e03484a100ba01ac00380c3001e111499c8039189613a4166896a80730174035800705a6003a003c16b267200e42f185e9000e01741698ccc807300e4003806b103e1054449891909fe316403484a1197613b4669868d19b100e602e82cd00ba11140dc803900fe32920dcc07f191100e60f9807f007232a420a891124f105ae035805d17fe4ce460282d316d501ae445805d00d606e4169888d11324ce403484a119a6139c65a8cbb00ba1114652896f059a322203fc2d300b901ae02e81b905a606e499c888f0fa201ac0b585ed111a01742f08ccd12c20b34644828b00fd06e601c80070cfe19dc6af406b8bda00e402e94c300d612242fd80070c4e19fc37d8d4a82d72e8c35788931232225c4468139007e373c5ac8dc9158235b434784af0a0e1344ad740398072017412b8253048a09346fe8443088e373c0038bd90bc606e4708823324ca4dc4446888f228e1f445ac816b28ae32ec1678d97242a0e0413f423380d212840078479186106e602e80391bfa111c0038ba700f201a425085930b2e165426184e709d22b047188c771aee00fc9b882330d1e223444b88932b5e04e440689190dfa141c9f2892f02ae05fc12e8b91234206e2119c0690942139c5608e31095e35da01cc05d0466111c01c848d09fa37dc01c848d00d2128427384e9158238346b88c6d0d1e12bc29095ae846701a4250823308f200e420f8448846700e424684fd00d212841198c59001e13a461442338072123427e82330b32001c9b88893123216241548cd30df61ad2154c2a926e1166600380690942139ca2b8cb48467001c01c848d09fa017403484a1103e4dc444b888f101a) (ReplayFast.packedGroup 6 0x29ea87dc7a50662535287bca1106e9396616582c9089d28be0d781b31cb10d2e1348a2e82ab0d341a5815524353af699c8ebca1eb0e44ae950f1856e4f9a193cc3b1df20c9a848d0910111213e04a884e9b1f1e2c6c750ef84da2942876c26d2a1d439e221916ca1a70dcc1b8878b2b2d42d61a68347069542ae226844f097210fa848caf107062a1a832cac9070629ea828c4350a25412e08e8b50a0931984421436389860d8a805d11900553d6615c8f589fc7053c3b049e797120c8c12489e69faf0bacac94f71829205bc7b84f61a6723d827e6c0ff094d39765248e5d14c13e665868c5c9f2f025c5ac8f8385da39824edc02b01fe276a7c0c4ad1b613dce13a8df49ee30e748d395589ed709048b94f3d9c6226da79dc4030f91297e36a955e9497297c5254f3397124c9c73043d986460f64192422b8b0608aa25dca5914ba28f425d8a4e9e2b047452e4e1b8686386a77dcee102b53bde5878a490a462982778d58709f135a66b4802a9dc72b442598a3c9dc32e2426f8e609db72b1453d94f115a13b3e5c492fb1cc330ec1914c73a67239825cec52318e52e665cc8b9c9d7f0ae40154ebb963e2a5ca788b2e9d6b1ec434247b38f661c1a5f9d33917e539ee27c84ef029e47fa72ec521148d394e06a885b81c200aa2b3c0090acd0c7e14a82bb063e216a725c2db072633e271fc333167533660ba8cd89c6f034406e802a9c630124a9991a702960ef2716d3391ee1389602682c31bed387699c8eba9c3720b46d64ca1a08639d46508fae9c330adc16d4e11a7fe47fc0a483789c1f35d44fa839c82b70c8c124824f02b5088e1208222868b44141a24e0d889e125c2264e09a9d20b6a6fec961064937de1928b8906461e6c3ca8c3b029a547a6f2cc3b064d378699c8f6a81eb03d48f04dd99f5e506473a49858646090412780fd13090d165c48323049e0d1461d4dcfa24e46a42784dcb8b06283a6e4c6ab09dd371632d89028423084403f40ff81fe3f8a6e1d241282207acabe4dbd8f1a187a108c2110cd536e637d8db68d534f1489886a927e136c699c8f809b5b381c1bc4da984023bda6d2d54129dd36668c28e3e9b2f063428b848d8f1612324d8ca97154a0f2c54c47478e8e2cea246c7930f3626c20a8c151069654ec246415187861a9c124953b02a136568b5827e9b272d6c56883cd165d363e3c9879b0f3e26c2506ca0d069936360448a9b07062cd26c4c6ff0e023bea6c2c08916760dfc5924d778f6650ac6b9c7b30e0535c601f80351cad35b6705876e9ad3381403b4d5f92ce4c326a5d339191d34fe08183b28a0f02dc2834d3781be034c7024d33a3163b6a693d46b0611348e82390450eae410268dd55714a1344e99c8f7e9423093c5084d0f83565062432c24110c933d60448b3b07062a82678c0e32a1528e612f8a38945f09b41318a2e9733154c5cc49538d82254a677c0dd01a2024229fc53f26b5338e4ee941099c3279c17f83c0892b12540834cdf816a0bd43264cdb81c2013a66cc16f1eb1335e0608f731f2d32ee74881ad1e5126a69018cbb135105460a8834c92fb25f42254cd384824a6a667c43700ed333699c8e5c935340bc4d48f14998f14b45d34877a40a21dc8154cbd92ce0dca294c5d50a5132ee0d981af1ca532d62f185e9219132be01a803f1ca932a679790cb095e4212397c8930df61cba4b5c96b1dc13296308844a9943180c3aa4c9d896a57ba64bc6591689324632d92b4991b05441a749478f364f3a29fc4f50a7e13e23a3cb2f07962d6a12bc71304ae1d1a450c4fd11411d1e3a3894699134604557c66921b12aa6554851d155d11be218846e8e731ce4ac84c1587c6288a10ccf611ea230547ad42158432085403549e58f362792642c5c324c531de0488a8b8f16101a0a8c15115152a463e18a9098e72a9453d91dd152d31c6603823684570f6c1154c6d94b228cc28f8a54984b0c1c612830c98d30f741864bf3911a22ec5f94a0d82aa0544506834a98c729a4044478f87de10041e8878e97e73d847b38bf31eb531766ef95aa98b3182c8254c5585f624ba628c307061a0f5ca3546f98c521be2625c629046d28763e08a1c8c8f54ec12b46438c86191a624c3db11bd311e2b493d2868b0d141bc4c31807e00ec75a44adac0e294c2568a5898530e0c0444c2585d60f8a60fc14d2b350e3e3e286e5071d306e1db834e982b25a47b34c078c9219144a34c05876e52b24e0c3f313812efe0208bbe8b2f17342e285968eff1bb4377877f12cd2ffe81a902b0cee40ca5fcc46316fd1c663c987890e312f96a35878529652f8626d854292531fcc4944bd985e200aa5e8d3391f3129a653495a720661bec81b4bcb8cc2129a5e3cef906512efe01d8eba9777259c0484bb9982202225d9c8bb18192e9e2d9914f19c10e3e1c78f3a84a70b3412948038a3e200a29ec5510a79121e1998486819f12b406740c996d603224d5c2411355262613089888c0b099c30248fd807e23f2171c4b305c52e8e2b68de4973f50b47c14b938b8a2e4a5cbc03b198d2e365b58f3c97132dac73d474184c6487a2cac7410b29164e07e859287a71f041e94b6f89624b2a0c4c1891b850eee35483ba96d747e40214b59812e023c04e8043005508461538210967b163c9d4448f8962123a270c5ed09c1159e01a85668053)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17b41d087590a6509563ad82550486130497447718eb61e4495b879101864ce405483010eda1e643b885af05fa08841f883f507de298c52588fb136e2662531cd351ac22c2c69645af84861d6c3c8821d0b5d23ee061933911f602a23adc0c30eb61dde1808c428eb71d6c3b682510f3e0fd41f78a630eee13a400885170e462a36546809b161e291c28e8a488e471c8c168943494c7030c110933901520bf45318d2d1a6a2c2e68385031ab5298e3b68d608eb7030c62180c304421db41fa83ef05fa0c0406d95930eb526666df87571b751d6e3c887990ee20fc41fa8d611a5a35346838d350eb60e842818b7314c626645854d1d87422c2a47dc2fd0186088409b83f107ea34746bc8d4d06220c043d08db28f5f36e46df476d81b61ddc3b682d105a60944121879f0022073c27585170c6a0fcc1fa83ef1cba1eba3b6c77711f60bf4180809d07e6449c2758ed7026e0fd41f795931aa634b46838d5b1a82178c301876c9daf0fd41f795931a6923ee06d8137054e1ddc16e82fd07e6449c14583ef1e42354c6968d071ab63b5c30185df0c7e066c275839d1a821bcc34c88fa9e430fd41f795929daf04dc6a98bc31ab6015c2ef838499ff33fc71d4ec38c7e32623bbc0c318851cc63bb8c9e86731cc419c92b89d130ef45aa83430bb60afc6af4b47840a106a154c30105fa409c7f48b47206906fe7dc8fa9172e3b0a0c3c27102e206fc0e5809b0086061a0dfc1711dae06fc74482a89daf026c0218f168d53079c35483bc9d130f549e34ddd8bda1aea0f1c3db13aa09d40ba8b9b01a2078a4a7d35f129d144e061830c891b12342894d6d942227941bb4851840a05923bdc85112a10ece1d993391ee90ece1d9830105f6426c76b90251ffa45e4744802f022a51c43f7915f03be19e47e082c721310ece6ee8ed705fa45cc84c82c71ada42248128ffd1f820c441d9893d283631f415587a48767377476b91732132409417e82c70bea0b4c847804b0766036cac943b39d1235b4844902507f237dc1918f2107661dea6eecddd1d1245e6169909922e7409433c909a9bbb426c8128679213237741638fc09bbb426c81281152af535b684d82d1213219e48124d278e020ac23f9c0a522861fcc8cb9461019a0f344384cfd8e5a0f346ee4cef890612d4a59473781c6349c24146db8e6e1b6a5fdc6e519de44944c34b81a5a2478a2c3c9d50f7a18ac3188d6c87c3572c1f080e30612161c5fd84eb19fa2e04a599171896a12125c0c0e31ead1c26a6385230e1128263bc881ba25e28221a8c02b057a0d423b6c63f10351c6e3b6871b0e6e1cd45384b4f9702107238dc71b0ed916166748b4f10e1129e2c284a69ed712d49754b138dca4c7a42ec2670a421b4c1c1885c8af70574357857a894f12e421783fb1ed6129a2c2c4b9085e1e343cd8b12836f148c1348585036d25f64be844ea2df01240229266a2d718fc1745169865e56842085109860e2af417883e28f5f480469847658f5e1d9250cc78d143121361ee884c97c718bc5f14f8d88a22dba083c56109aa3e342d7879329e901960328106a127424c8844d818f1636028b1c3db061920a603f836f105145864f28378a2bb52ec7b7507984c2097454c46158c2a46fa3f2c75b0fca41fa83bd0770eb241e28adc52d0d15455e2f385df20f9455630182b4a07751943134d559aaa40ea3b7c7bf0edd454e5d0940f087d453e314956b03e517e64ea85f91ad9453616182fd064531466288482a28b3fd483e90210a0641ea89eccc903e93d7e149807500553a067408e7e9b87370c8f986ca97a7179c5e942798d8a572201ecf111ebe00f480c409b81b6026a07ac56908d2120a04dc09b04f205b40b9913d052203d289ec27902da05cc07a8295060d44ee3c58793271213b43b747d98bda1f6213cc27928d944e675494191fa92d9ea358f5696cb381478181ca95af2d9c56b855316c90eee1dd8150a127403c88585032125157e101855e8cdb19b4a714fab9f563ee47dd85031f5128e612e8a38a2670bcc182405d80ba49b42724e819cd639d474085031ce1337e66f82f5061144be01184d9147544ae31a844ea2470adc9dc475f87de1d7a250c4a1065134065a8851f16b529f66808a7ca22f38b4a24845aa1df54446ef508ba11602225c2c58b0b1e16445c250e186aa2c7a2ced031205e167481550dd8966433e55089a3011136f6011834705f1047e132811e946f0b6422382d6905b1e2c6de4599a1de2cea1dac3bd105a16620ccc1d9076902de17c8a37016e0662845ca590a3a29527e8d0e12116437486789691fa14146716845b289256aa05dc0bb1e051be636f86f90e411d7e3af839ca0170d048054f959422261a125c6350e3d003e125800e8e1b363c386422b81c608aa670c73f19c12f1e5b58bc68dd71bac82844d18f86134250ec3ef14392e4e5b58b92900b0a5c402436187d20d82059c2950165138e2e384e29bdf16347ca47dd8aa61f72007c23d001d2cf61f58b3c80371ef400d4b999bde0b724edc4b513b52bae5ac844a95d319a44edd10513b52b9e5cc8ae915d6153c5734077888201da58dc2d116354446163844ea20b10cc7e64c7d880e31f420250ff880e10143c6942084530294674920705cd078e0f18228973705d40b7802a97332e642aa8551173543f65668ad114ea) (ReplayFast.packedGroup 6 0x44bc3c9879b0c9a363a028c75327fe014416782d321fe2dfc2fd80f721260ac47a58a6881ef40fc87d90a480a3248422782d121fe25f2001c0e30602006c17e804901a213bc89387450ea6262c8f282a5008647fc09d81490296014416882c3059e0f6400181c114d625740d881b901ee3f7a0e0c149225e548489d91e881ef03dc73793cb202903de1d080f6837304ec2f48679082a2234448915f1176465c0e0863f037232647f041c1a01a403c34c84cf09f629aa0dcc63f06220e8417241b183623ef433c8fbe836306c484b93cb1d0d06c62f484151122465c33c85e9212a3b0c7fd40038372070400190231fce407c0d88e70838339947dc8fa91f6e06c601a863f2925000e001906920e241ec73f86991a32180ca0c80350361000e0018e6b1fe23fbc7fa9419006a1a642f484150c0606c644693c31176369a001c3a10c7e17a420a888d112e223c448915f228e1fb43e8919705ca45ac64c88710cb60c5400180090156353c83690751cfa1eac3a880830362180c64f8c01242906e68228feb207a40647d79043051a18fc34c85e91a4a1052028c921224e1d148f28c7d2c163214365854b058254840dc81c12062407c7db805121c10706573811d15b2268411741b9a1f629ac86090a5218a400c8418c350eba3472068c7530716485c3fa93ff013102a67128c7c81330e2c5458ace80a3410480f83a11fe5006e00d82c3054a0bf4021804900a2564c8a692811c4a0d145c483251cc25294071824909da449c35f91b51be605b412a405180a2006c16782c305a20a9417e83010086004404c80a902e206f40e1839b02da26140578f0301a20c9c0cd94d1089a28ac3b887c90776001a068c0112b9216046e184eb089e113423a913d000d02a61ce80e304f23cf204cc2c305fa0c041c880e31c2244ec79e405180360b3c1808e7505a20b0c0288099073a066c6ec40998602410c7d78353193e1b6c420405185a20c0416182cf0de6328200dc2a50602012439e801b0152038c02893ff23fe1fd4490814901a2409c0dc86f3140618d48218099056217ec16041b9a40228b4567913b0d95034627687f506020bf471893ff009226dc362913b159e48041a78fe9045e40c415485e9121a24548af88952c4a45aa04cd027207e3ebc82186031a4d0146021804900a2070404580d516c9014606887490e7a0bf41808051208a3fac4dc8e7480a30344180913b01520bf48f5941129624cbc27684eb1c721b143a4819b01c61cf40218a7f01aa3c0c028834f013211d42ce958d089e12cc1638fb3283239e204cc1b901310d3e3b69022837306e407c8e76837306e480e8fef074217a429941b98a5a06e47f3919917d906e629685e90d15026680f8ff320a6026483340d181aa038c0cd873d05fa0c040218f0300a2022c8f581b9136e03441de4327833647a478191f300a2022c4db81b99cea411407cc5e9070902a639e80a90602411c813903f0dfe092c04440a981520c04ae480d1829a012407c93c5069e26dc0688a2c81f3038c15282fd0602010c9ff872323d61302054c2fd0602010c02480a9076a25b471883bd011647aa054c3012b921dba00dc73d054a0bf41808049061e4b3c3cc801b1fd240d40548df7206e0ae428180f9202d02a67f4863f224e13b4117903105ca17a48a58c9880371e6418082fd01c64b3c1528043009206e415c80f90eb626dc00d86c1015205b4193401b80920c0417e92cf054a06e415c80f9058a0b1c3cc873d228a006c74040f9900a164c9e2401b8f22012417e82a5259e06e415d82b9058e1e6418080e325020c3c39e804301f23fdc83d907f0b661bf482b8089016a1a9400d802b068e26da07cc04905fa0a9496781b905720b1c3cc80e3061e1cf4021879f01f202a47fa8f030c7e0284173479f80923fe431f82e70b660b9405090590742201423a911b203503e602482fd054a4b3c0dc82c701f11e6618082fd01c64b3c187873d054a010c0249027208a3fac31f81b9058e0b1415c90431cea1e4417380a11e0602a23c8c84b0db722544aa41b99bee2e2473086bf02da480200dc0430022382c0dc801b08ee198c36d476da06a3fdc1d08089288e2c7a39ec0d52b260bf402180490eda1cf4124814b1d7e0c8a3b6c0432b261e4417e824106460ae4781473d8086564c3c880491c0a00443b6806a8a97010c39e8a290a951e46ac980e301530bf494082a50602010c02491ff0f221e64054913b2b921b045c4912f058e2e62054c79123fe053c9ff80a88f3347fc0a5814f029224843fa93ff05fa4a0418782a5060201241628df717120c9427686c1236a54846f990d91e7a427c7e88fff198e428a3c8d1ff05fa4b3c021804924022a4c3c88799058a37f23ccd28117311e4615282c70c5637dc5c98236815347fc0a482fd06023cf41528791058e2e2419180a90b9e54848e847919e7a409c853867921511dc67408dd928323eaa3b7c0e3136d1db60b68c3a8eb70ed4080894e8e47012404580d5100916be07191fe89830f0c744873f226106e69c48a19037109568ff839d02924582054d0a521023f0c85189692139004606183ef07ea1e7c3d183f10f321db4110875b267202a414882fd060216bc3b8825508ee1dbc32684c109d21ab40088723054a176c52489b70c5a1eba260cd351ac234b46838d5b1a72)) (q (ReplayFast.packedGroup 6 0xef633c8f3487774ce478082d11e6e17a48e988970fda00d499c8f01058e3c1c02b808311723c8a1d0c60108550cee55283cf14f50c2e1758f3286070ccc94642ad8ac637ea107c5530e56076c1308887103a21f44bc820f25fa14ec09f868c84a30124242424385e60bc45dd41ef87da37120f5c2eb077a09244a741c78c061cc20d3c9d505d6164c1e1830303d60a8c110802a82a305444db83c7038e0c220a8c9b7078e03840088795038e0f0c0f781eb047a0efc3c6879b13aa00ac1108151034e064a110c2b91cc101de2238076838f0bac17995bc834f1834168830522660bac3354137872e146c8f4412f93d63d7a066c33101d61322056c3bb147e29f2008c13707e20fcc05680cd1a6200441108c0f188634b415683551a0e0c0469a83a1163d00460088137015a0334698812f10f22f0a097c0ad0076004409b80cd1a62180c1f983ef013e480437993c2819b033416780ad1a95033605681370022180c2f183f307de2f0c02b875528a20e12056cf2112b2030c6218011015a0b3c09b83f307de042404d839d0de6240433c8bee815b02b404e8f20815b00443109399026d004609780ad0022033469082ad186e00ec71d8cff120e04bc0568011019a0fc46db83ef136e04bc0568011019a348471d85e907ea0fc4a358deb055a30dc05381f71901033606682ad12b1033618480c30442310c06d81a6802302b40978d531a0e0fd41f8946b1a7234d409b81c70022303c01d80a7048607dc06687ef0ff21fdc09c8917106a23eca4682d11a5a34c46ad83550c7a456419e8d6109d63502121c1c70022090c168830c848734d40e381371a6252341f28d2c838f071c1288d3118ae2f0c0d5824284a30b442898c42848704dc5e1805701f2356a0e3d33905a6323a056c0ad1ab6090c0e380ad1c7604dc18882d1125a3682121c0ad025e36ea0e3c2e1025e0c2c62140ad85c204bc0568011061102b6170812f060a0b84097813707e20fd405682d11aa636dc188841b018608843d08d7c815b0b84097813707e60fd405683110836030c11081c71b0e23646b541c7826e0c441f883f5125a1e846b340ad825e09441f8824307e60fbc6a98c571a6a34c416980ad1786071c69681ab24022db42c389b0815b0b8469a85e9026e0e841aa813d06762d1c184885f1a9a450c23b80ad1a71106e184812f92761624097841b060225620d3c2d11a16069c686441b9886030c1f883f5060e51ac23f8137054e0fcc2238a370c6a1d7a0d3c13707e60fd41f78355148904be2c48c5712760f1c09b83f30eee030c09781a7083634b46a582d11a620b4c1aa8bc3115e045c526441b87e20fbc64394951a82358409f85ed2312224c48c841b287256d20d3c777018604bc62b83ef1ab607fc0d38c871a82510466e8a3e834f352c6968c570eee07fc09b825107e60b4469881a706aa2b1454a82d3244d1dde3bb8c0e91f70a7464745898b1225b46a54589802224ec4b68c0f291a34b409783c7026e0fcc1f782d11ab60b4c69882fb0bd22f0c1aa8d07014a162459088fb149925b600889599e4204be04e812e9277354c49d89592672330a4acc03b12b125763e681de92b304dc1f883ef05f638ec69085e903be212c8af87f7121a33a4a1c887092771ddc61b4915a402026cac6490180ae00d42f18603207523ee13588af87e60fd41f78aed22d22c82419ced5022e41823f2cd8f14751f6606d80028fab045408d8eee8f9f17b462947af8bce0e8c31d882a8f470fac36a89008efb17a45a3475b807e1d6a029c1d928524c746fc89450efa014c11d479f85fa4042056c3a1015a45aa3ccc799040a080c77347999b5243a23c7c78f1dc91e4667784848f1f3bd43ac8ef28ee312d49f6476f8eb2179c4ac47518ea216fc5e9476d896a2ba23adc7d923351d462f386bb24ae47da3a2c3a10a651cf63ea887086d30da4429431b8cb60c6a2cece0b0ee50096012859c89c7174c27145cf806a2c0a296c017225d0086010852c8a07173c281400f8492003a391c1ef156d1bf61318a388db709bc2cd8a83013643b2211cae31c1d0ea6211893a86c30ea41b046a787b61e3a352d52d21ed186e4ea8e1a863f0fd418f45c79c960b7a2d7c3f10d4d167600e861a89c71764271454b8f5a37ba296c0132209140e2e38be08853365421440ff84824c6407f44cf8ae2038c624443b85460a9417989dd0686259c21d44c18d8a57a21c6d13723ba23b41708817071a0c1a21dc2a52ae2176c21d8f6c88ab18cc45743bb84ba097c1308a34869b447c2ed82bf06990d3e14a941528d607c21a2c7f510090956092927708a908be363862f0e3d08761868aa3060d07068fe86c30c99058e01b841d112e2034640800d02c506e67a78f1d04aa070472d8f1d1e9e17a40dc8eb9022a08ba0dcd3391e0a08747a785e9083a22448cb81b905fa0c047a08f0d1e7218fc64c84791e91087601a821d1cb50c9e2f1822e862b46d441942e596f2459c58142a98e0206cc91142558cf23d32117c5672911087678e81c11e9a19e47a741c1888e3d040dccf4f0cfa3c720d8c0590f9e513a068c17111b502a62028ba5080d014669187e520ed006e167921680070c0400d875300a2000c0a785ae80a30124180801b01a2262c3a991e5054a0bf4021821d08ee13b48ff80a908f203dc6ef805081ef) (q (ReplayFast.packedGroup 6 0xb36144818508ea16442c6858f1202109c2128009000216d420e888d22ca11642238bda830b350c2f48185082a223444c842d059a33b20c2c59f17b9018664f8c4e800b16442c6858f00c213342658005030901862c8858f117a230444d8893084a109c2da8060830b002c2dc8185084d0a2614484b50b16164414484bd1689041e083878b0bcd12de09585910b1a163c2c584ed096d1bfe09594b1224e16442c6858f0b1612de275941523022e4425b8b82851304ac144896518d50a2609586ff19ee139c144803b0b1a162c6c882030ab22394a4f46ff85125854460889323ee350a2f3c7890ea91756672890117d50a2644f8c1d0dfe179c613828917fa308c09585910b1a163c2ea872f18062dc444691651176303426584cd182616fc00694b11b9e117ca0a91811842124c5c1472f913e30742f38c2711c230bc1448bfd0b1a163c2c593ff1826303446288bd11821fb446888930e5e149461c870112aa30641678bae8bab227c60e8c2303ee241c20b80350ba9241e37f8c330b1a162c50a489f920e2264446889f11820a245fe812b0b1a163c2758c27099613342dc80050839241e216890119ca30245d782cd1871238661785910b1e162c0cd88e1183a1f1e45585270b6a1f1c46748e1985e066c2c7858b0a4e235446987ed11262dc4601872f1a3230e2397cc2f088a0b1c1688baf1812173c60c46ff85122ff4276812a89a71a640a384d28bcf0a245fe84eb02550a26611858f0b1630bc01f82891872178c20e8557112630744698527035a17562218bae851330bc611844708822ebc1448c1c8aaf241c9b843ab835a0a762ea85268513163c2c581ad16022402095c6ff053a0a2449d86ff0bce04ac71a855718f2000c65f80410755155e37f8e350bce00fc1d5c8a5125904ae2f3812b075600fc4708bf10aae04ac01f88e10e5e38aa1d5c93b05120eac4a08cb9000631d24a0c12b0082238471543ab8bce04ac1d58c8317e2000c66580410e5e155e2238e3c875704ac2f683aa851304ac2f686ff051230fc61983ab8756155a49dc93b01b60a2404e8bae92771bfc14ec29d006a179c095893b114a2384496c4751bcd23862f6892c853b00d40958e2b2a5223843978897036638f441b8da305a20a74665493b825617b41448c3f186624b65a78556922f00d401f8bb091c3163c2c594a32a5122ae2c8858f0b16149c46788d31132224c49648a5914a586237fc5e7051204ac23c8473187e3084b0c88ab22ca2304446918917fa587cb0e45e78dfe04ac6a185e70512308c4708cad0082245a470c6ff0512308c6a1812b11c22f7401a85e7122f245c20e48e18512308c37f812b1a8623846359189122f22348b2961908ee345a470c289184622fe04e80028dff04ac6a185e70512308c6c888bf0aae33dc47088e522ca224cb0c841d16e2462468b8035195a31ac05a8bdd0522000c0a78dfe851304ac4a08d43051236443ab8916851325040958d43187a179c01d841d1276224c6d588d305121bfc65642898076179c20e8897106e256467b828909d231aa37fc58f0b16149437f82d11a89256601d92a0929f13545c2442d8b22163c21649418b2216342c584bd096a58c45c5493b8b1e162c37d852529423462496c061084d1cbe2c7858b0e5d245e2c6858b282e36ba488cd8f27ed241e4888ce48e5f1cbc8cd412b9c92358c675812b0cf2241a095cddb0b3e2fdc48b8899111a04ac8fb8c44922f24b4675412b8b3e2fdc99c8cd119d604ac00181b9122e223444c892d99ca111c7214917807e10622cfc5910b1e01642138899111a167a483c4411c8524062c8858f2c210da61b4895090ef116c43b8ebd11f64ce47bf85678bd2159caae445b8882116c75e88fb022a4ce47bb943d1efd23ee99c8e5e8b272deca9f8d82812709acaea408b8136010c049808b0b252366261952691730dec55848afa712187c2ce486d9c120b7a3bac73b2b21141e357877480230044283448d80221232414c0111051217e008914e906b0044638405d8022017205dc011017502de00880b684230044108482b8022365a12bc01104ad207e0088c8c8fef0044603421580220852321c0110c85191e00886468f9b00444f947a18022271a119c011046501b6008806c89ff004427f451980221462003c011000d019e00880668913004424440af802202ba12cc01104b106ee00881ba848b004412241f3802207ca3bbc0111c4105ae008816a82a700440a9407f802201fa035c01100d51d7e19984b32b491d569ec84d52b711d462aa8263226e471c22e473f8022141c17c415582aa4902398ca2f1d59097612e94ea8e5305c450f4589802a1622346c3d505d61834182466b87065552306c2c3054a0a8c18545ef8c6a032438f4593802209c440f458980463e0a2c3cf59173d158e2aa85ee8a771b8c9ec451387162aca0dbc5230e8223bc499865b11e623ac2aa858b0f620e0443686d502fe2504a739431229207bc0db86030c4a1ca44154341802e0d0456741eb83d626da215c2eb182d106e237904887eb1d643a841638406058a1f9c29517b10fc667c9181249d090e4ee82bd04850ef62f487cd0b650eee79b8f1107760ef21f7d15f228e340a1ddc3bb1e02010414e8835112a106479b43e593aa176c17c873f1b790eee1dd82d31cad0eee79b8f110776) (ReplayFast.packedGroup 6 0x43140408035205e1c9c2f4841d1122465c17e83012006429431f8c990cfa430423c90b28e4f02048628727218601e4699957b058e3f1a393d0c50cf240ba358c6cf0e4e1ac43d4818527ad1c6e7718eda8dff29ac2068e5c8d7b11849b1468ba4020e7429341078ac2041a034c0e300d10cb619695d68d130a2c9bf466d813e47aa0f7c1ef066624d219ec8c3067919860088de481fb03f478189f88be30924432425584da0952299c3cf1415149e79885330cc23ca429384791d6d149e2938f0e8a673c3c79885331d6e149e29386791e5d149e3308f29088e110472a85271e4914ce7968f310bd2198479484751e4e18f42f882fd06023c2c791875d0a661d1434594bb22b60e7c78f852b195e3cac62690e726b51986798867d1e1d17c699c8efe808300ec01a80411c9907d62e9814f09d2136c0fa86b50905179e1dc885e8b8b1a3cad741538092054c7af45c38b8617145f145d593de47f22dcc51d2bc514b68ba8c84887b186421e852d005516de5c98bba8b3f4ce47ce406d82e201b22c8c30d060e0f5410f8de88b1f1af4365458d876e0f8a28cc2cb277106ee0dd82850a31162e3ea88328ab7022475d89a71db647744d04557ab564ce47608e631f3a3e1c293c115287914960448ad10a3a2b32269c66100c913363c8830689970f5ca588abe896f0e4c16b4495999a00d499c915c88bf4ce47b741e183c21ccc2164459a282578a113c30f010e3be2045c171245638bc113808a83df2ab4554851f0a462df2002c00503dd115e00287a280a700140294445800a19b21b0c00506c110b6002927a884f00149c94425800a20821fcc00516ed0fbe0028ae487570014a18436d800a20621b5c00526a50c5600288268477001411d42cd800a1f7a14ec00510490a260028786844b00144a64215800a25220e4c0051205061600288fe825b1da43b3807e82574d240218d37042904a689087d9044d04263de871a80db38cc13881c9044a0924045406b80d601b416d406b90da0db403580b90929035e3008fb080c316546c7400b9dda19e4777400580c20014005844118790016002800b1b990186030800b267232e2030c28900c236ac06b847518fe37b401f88a51c7901860058d490cf238aa005c58f0b16002c01f8109025204b4095806117d633140d682c30a4e33ec46a80572909018609582d100c204b414e412b825a01840c2812b053b1104656412b8016042401f828906020a745e78bd5035e04ac5ef96151a221fa2095c109001604ac2c6858b09ce2f9c4288205100e238c2ac429d801600fc2c7858b0755061609481090016163c2c58beb035a149c46a880d0fda3e7c29c412d80c204a4084812d17d611045ee412d801606b416641298212002c01f9209030a22340d681af179e04a4a2b8bb682530a2416182fd177a2f145e083ef17e104260058109025a04a46568dab059e06140d78d44830b002c01f858f0b16528c904412d821204a4a2b8daa8253110c0304109888a0186002806117ae33540848ca3088e515c6e94109800a01845eb800b007e163c2c582cf1b1606bc14e4061800a002c01f858f0b1606b429388d3112610742f48dd6801704ac00584eb18d612f40028c671aba002c4a784b518d5002e002800b18d6319c221800b000a319c6358061088231fa030c00b1762245c637818500c206cc6304061825616342c78955111a451c45d84cd09a604ec62d957d06a60dac030400b800a04b42f8831503360fe40948b71111a22ec2128109085a109c2c6858f099a002c417442d82560014144858d0b1e33dc66a84cd09a613b409d8d6f260254cc6cc8d5c884b04b45b8888d1176459409581290be60c540cd8289009200142c8858d0b1e010c2128cf719aa133426584d30c22003409d85bf0d1235bc0078cc108be176ca5895f91a2d10960948315033604b4002858f0b162dc4446889322ca22ec46988e50a4a1bcc21284278882371a212c5910b1a163c26684cb001a04ec2df868908be0a24095858d0b1613b4a99926f03ee1d242ad892c825304b4094812b1c2a36ac2768b71111a22ec26986ff1afd0fe6094800507f210946e984431b5510961fc8005084a111466a4425888e0fe6094800517d62f742208bd6862b04b4166c58f0b16528c5b841858b1e162c0c28526825b04a41448005025616442c682cd1b56335465685f30c220a44180844505a2000c4f68bdd1a7a04b404d878315a60fe40d98aab154e13b418a42cd8252001406b8cc50882328a0c2c58d0b1e233c46988bb11262ed42654129800a04a4a2b81851946110c6564185917e0a22096cc9b01ae3512094c12b0b1a163c1668bdd17be035c5db8b71111a22ec26684d3027606145e440d785120124001809b025a04a406b8488859b178c1448035083a223445d8d2b0fb204ac2c6858f195a32cc26684d3027632540c2d4b1096e55f2002c185000a175444c888d059a36ac4aa8bdc859b061400284250ba900160c2800502560b342138e1509d631fa213c2cd000a04ac2138cf709d631aa213cce5084b0a2423a8424859b061416685571c450b360c285910b1e162c2ab82cd198a0b3c6ce81af0f8d0b362ab81850be22dc4455888d035e22646ce842d059233ea0c2c289030a11d4166842591322234212889d115216442c696270b6e115a212d4bf1be1)))) (q (q (ReplayFast.packedGroup 6 0x12f40004245924200b41a2422d898a0ea210ec6312ad108662f1856083e748fc3748baa807309841358a3c805b08b400cc049009a0c340228019002e00540098173005a13b427483070432112c227803903e6087412283b916120f44179839d0c6611544b386ac848b00541778245085e2c1a122c6110026146421f421d889e0edc165821d06924ee48c0897c83e700e4022802d0432113c2258049009a0c1c27484ed061a006400b801500261c5c0f98a71058209141db821d19120d220f9c6450c9207ca160c711003229c4356873513de29e201cc045005a08642278049009a0c1c27484ed061a006416085810b2e00e2160c02d005201342769050843300b4276802904320b7c160844118c50b0616f8219005a01342768029222e0b0216fc5c5043312d401685810092013418384ed061a011400a801304320b7c2f3839718490b7e2268719137e347c03f87c5184a171a10cc02d009a00a4ad584ed043238b4a2995b2843300b42c08049009a0c3425e8f3b005256ac18384e9002e004c22082190ba619141778649183620a40fa4219888200b402680292b5612f42748173003218cc2468dde807318bc53880390f8a16346c041f5a6720862016c049009a011400c802d03ea113418384ef0f22120c26d864b08a907d6016804509d605cc024804d0052006418381f50f210b0602680450092155a0fac307089a17cc22581330c96244425e8c4b18b904ce2f98543199218a4642402d8092121402481f509d6013400b8c05060e00a401684410f2214ac4e1813283eb012402681f5008a0944241844100e20b6a0fac049009a13bc26a84cc8267107499c888d1eb62ecc7b34029805204cc1c981f484a7273c2c084c083eb00a4099804d008a012400c801504a60e2c70c82b7224618b43198b93060e176c175822d184a254c0fa897684a701147588029009201341868015060e0ee41298b0d00fe1e9c2c8813307220e2c00b821d008a057405682c105b60afc0268049060e04cc02280132416460496184e90f210b061c5839114c229241bd862105962e845238e5d28fd094e024804d005216441838133008a00641b786e90dda0e2c16d863308aa48bc7ab890e843b306c2e98ac0805304cc02680450092006400b801505ae0b7c15b86350c662c340148307043a174c2cb8c1b0882463c2ab84bf151a094c535421d861a0c1c1dc84a9138208743e440298266011402682d7056e01242c88133081a011402682df0c6a0b5c15b80490032005418388770052192c240890e80530c1c10e82f9158200a2099c04d008a0124099817305820c7c20682df240221da18fc13302e60b04996839c858304cc022863529a104ce0b98049009a0b040998045063e45bc0ae84af26723e6a257c30d073a0b6c18383d107ba458c17083c706f612bc2558e58895f0b6c15380890e363aec5ce8aa114b212bc592431f82e60124099804d05960c7c9dc8b930582011400c8015160e110422a90ef0aad0c7e024804d060e0b048b78045063e165c22081730aae156c3adca6714b1156e044852316210c7e0998049009a0b0400a84a902e60e72160c635009a01241838045009a0b042e3844c8583011402682db02660124175831d045a03241869569063e29e2116c019002a004c5cd4133809a0114024801305ae0b7c30982c10b8a156c04d8133045a480422d455b8b8a011402682df009221dc2ad817329a9156e022804d05be012443b85c50ab631a40b992008ab7011402682df0c66004c16b861305820124183831d171a35ec2e2875b04b21f2455884e90026011402682df05ae184c1608049060e0bac17088770b8a0a9c24284ab02e6156a3adc045009a0b7c2e28049061a21dc00982d70c260b0418382eb063a18cc5c6801706920b84153875b090a12ac0b981750ab51d6e044821f09da0f8c6c093070ab612cc4d345c5808a01343d144af82fe0db218fc2ef063d0efe59c8b3f2a4e2b220ffc2f3077d02463728090825f4f9c097877880a71a3c01d8943027a1d6c8c488fd0b8a12bc44681ff0f52067409c805327f91f1e7a286791e8519860e181bd16d605cc781816d0cc10426362858102111ef6255912a8f4718d416f4787a1c6439433c903e8f070904aff46a593ca1a923a2c6c30dc11cc6398852880033d9400082d30e8900063a280011e2600fc82d905f0bc63d94167902b0ac20b147d94745889e416c0008f131cf206b43a28f648e6313ec5fa4001800239e48308f6520b61cc482f82d1058e40ac7d981b300ae03e2398c73100033d9482d878320be0b3c8158787058a3ecc7208905228e1e8c000915506a60d54893901a8f47416c7b282cf20560b147d9878320be39044858895083241823c3cf65059e40ac82d878320be418c37d837b0c811e0e1698f648e8b0b1ca0c8fb28e6318842274315862a215418c472f9d5a1cc465d456196f2296c9044095811a02542f041d781b64c5a07dc6db136a2b6a014d593013650ec1bd9201212202248c783ed0f52419432d832f20f22a6459b852103021b4c0eb8b3903b61cac2a5802919ea03ec59a41d78136158467a81d711de232c2b4850e8ac31584a0a84dd1bfe264a393c783127a24bc87d44d380863be426940818e4e020486190b30cfe40ba393c7271d2a111c4ad408181021c9c1698e948e4f) (ReplayFast.packedGroup 6 0x3841b7845483eb1c540ad82cb05a20e7400389d50be62af418680e11c0e108c2c093892b0a0de20adc0070e2a036c9378d750d3e1a6c168815b10c62af4a88844109b60384583415b8e2a4cb46ef40db800e27542f985810f8218b42ce402788fe185424c89e705ee2c1a003c2d11662001a009c1f52b55001e38a85f3004e0f7416582d50d961a7c20187cd1aea289c20086fd0c42001c127801319b6036c24694e50b121f9206dc715004e0f742f986fd0802188451384030f9a0b541658007049e004caa78569265a31745868669064652cc17f847f0882036a009c02d0911001e1ee932d0d961a6c34f8d7507a2100428b8013003e001c17f873f155e036e6ef8556800f004c00f801707ba1b2c34d869f0a2e4cb41c5869d190a1004254837b0d5e0c1c06180db02ba13b400784890f3a0394003844b0956056c6ef859f17a219ec5738a810e121a64a848ad682b70decad58de1126a2b9c5408265024630443d88b630ffa1c1206dc15b1f31004e20080130032394c183401985fe00440158019009d004e1ee8d75190a100c2548013003a2484515954f069a15a477d83210d4d009e38a85f309521bf41ce82d505962e8438882ff004e035406d80e1008616446d68e0708ee11d438b89670846007c2b78c0a804f0e7425482ff0fea00b46608921004e36b42c887178efe11d422547118e2a18b416582d5073a17cc25486fd2ace0c1c38b87110fea00b46d684830d3648ba388d5670e2a17cc3888c5119b62e4c2c489671b591c46ab387108e2f559c254876b09da1c4602786cb22121a6c6d646fd8b0617cc38a83e10d961a7c278871507c217cc36582d1142e038c3c8821a8df32c3c5248a25148d1a4686e94d48c2732f4900445b8cb2116a2adc0ed0cb2470c9824559833a0b32245c65b08b71ec43434287972e39b2006c00d1d223a6c33e8e72801b2f34357845b1c9e00ec040800d0a9a11cc74d8e8f014e18f422091f729763a3444688970f56459445d87f9194e521c245872b09da139c2938e93119213f414391fb0d22156a006ce9b08b60034241445b91f63a6c18087d91ce63a2c65784191122465c22d8e970eba4da4747867d08ea3a4222dc4790cfa3a42006ce4f0bd217cc23986f926de223445d800d0c2648bc34f86a11d263a0c606852b0f2100362f48e4f08e63a5c9b7889311ca223444c86f91cce116c640800d08821e440408e8d0a5625bc8d285591d26147c27588470a4d116e72782071d160bec22d46f99ce611d4727803b0bd239b437c895d1ccd1be616388fa8dd3177c456420982160822373c26d135d1b5e36a83810f651af60ae90f48d5b18d41cb8a6e8d331bf41a589fc8ceb04ec3cb46638962488230dc66f0e96089224fc7c50c3505964068164800f001c24f843e8203207443e8d0526ee4bfa07ec663264a040407e46638cc61c74333823687330f441cc4649a38e1922335c6e31035099e1338da514c91926130855118bd179e2f3928c87673abc08a800a8743107c3b8429183420492147c6590f6e4dd210ac1c3050906e6396930d247e1b3419a88670429049e0ec872d08590276093830123ca0b4c1d082cf013e0b144c58405080e08fc3c59571013a0a3c0398ddf0ce902760938301059e101411f84070f1655c4162809f013a0bf416981b907410a3e85d8727000106e60dc9129206d06e63c687c5064a43ec32441278cd60b4c04e804705220e84167808f013e0b1412582a515621034559867503721fd48d3812707660a3c3568a6b125e0bec6fb428f851e19d483e903714d2455c7dd906b16f2180c1aa8699120a27c45b441b98cd60b3c16281b88d5b0b4c04e80470cf219f4865910121f61c9c22182fb1d9d19d68398679221506e616983a1037213d48d483b30cea19e481b9073186208647dd4675a21622cc865466b859e027c1628ab105564ffc33a823f2ae21e2c33584068ceb027c16782c505562ac49ff84050cd70f44ab146498cee41f22dbd2cf05da16da1d0d3391f4e0b4c99c8fa70c920b3c866809d00063bf401d910f0cd6440c221910d074243ca335d59920fd192699c8fa7058a3f940dc910d007e0b3c16990cd0432443a323c323128e0c92322c8e71145135e32d88228753363c3f28b1709ae0ea2319c68f0eb2377220dc41b179518c60c88aea8c5f4ed49fa425d87020972314c4bd2c41186e36f8720810f0c3c0438f690259184607188de8c1f0c0c2f3d4d925fd17662b493e08b9719f43b245c792a2417418c45c5896a00022e1c0e30b0601b22cbcaa114f61554552459193ca36b22c6c0231fc5086e182821b060d1586003844c83e707cc1bb455b925608522a1c5d30c1e190a281c02b05722e7a274c09f2255138e25a86bc8443172c2e140cd896603320cac195199d00960098220802b005401244db8dce138a0ffc74303fd12be362898c8953132c571434180460d02240c2670cd5008600f802088771764281400f8092003a1a6c6470bb50a5e14b843a85270a4c1a64259802e3dc207bc01701ed017612c805c86a30a5c1a8447d896a11f2222c67508890ee64ea900a876f08bc37c43b593aa0ed21d4cb6b0dad0dbe374861a852b0a5441a40bb852a02ea195c32b0ed90d1611f824f103d0c7e25c933a85bf4ab44ef4095812a47aa115d1510f1a4de466c822a8583)) (q (ReplayFast.packedGroup 6 0x29322abcb3114a9150e5988a588a772cc4519402b808600aa296c0430bb5145e5988a42897f2cc45294489966228f2219cb3114810d9e5988a5680872cc402143638ada18421aad437125251c21a6c3630a2d0c461f4834c85cb0eec7d79043204e40fc01f821884a329a432041af89f6482a0b2cea902ca000c33c8e7482cb31cc1688e8b058e39a40b28ea5035e094475584eb08823a8c74f88a106a60d548938e8484a33a9431a82d128923a2a0d7c63502ca110474f8ea905a207347528e75058e39a425f8d710bd210744468899228e12220b2cea11cea19f4754412fa98e23c489f862e822b05fc36c81850d2e0d9a05ac5df005e0b92031cd09193d006e23d8485016a13e477884ef04a200ac2198808800714b400190a7059e3a9c87581151aaa3b9c23a85571aaa006c2a183ba8037401c8218003214e43ac01f8419111a457c86a85b306223f4c99c82c31f09000e001801b0a59000e00183bb21c600fc8758419112e20343f490df035e059c09e908d0d5604ec1bd89270e61006e00183bb21d600fc8718419112e20340d78167027a423409d87e921be0dec6aa89d50bee55f400d8ee708ea11e417e804b0d2a279406a812e8037000c1dd90eb007e438c20c8897101a06bc3f490df02ca030c27387988007006c03190eb1d4e2cc40018ee7022b410c08a856680c7541400dd0eb003614b41628fd31662000c7738d550886027c8fb90d127fe2234031860b211a451c68a401b966214ec186837b2086006c0b882c507c2011459889d50ade17dc01986c32b263dec194456f86f6275438f892714920a942db92008aaf0bf42964543897e14ee001852da6723e1226dc08906fe2c7a059c8731211002e4de800100160b4476c8ee905a639441638ec70b9e02cc777449585a61902244d1a51a5213ec18786fe885707a429d8dd5047e4c6218ac3ed0629106e32b91b286b703ac112842d10b20d6c4a8440394ba29642a78a568137026c0218023003e2d920bec17b02fa1f6a111c2eb07aa079c99f86a904450f9623c92ee875b2acc1ee82c306090de615182a5056e16da1b7c54d00db038c036434d83b208ea191c9d919f10c868fb91d31c9d013e016804e850f3a6c1438e4e85f3554c55c4145828e051217bcd0115490b5e42093d4853702945ae91d4853300b440241d783ae564c000428396de22d48ed4255a16e2ffa0fac9b70616564a0c4d553108a2db20b5c5ab0f0616b20adc0eb06623ed20a8c393057e1d120a0c4a92c162b8a099c3ad0649040e000872f14c1036e04d82d70006073205ecac914f60df456240b3806a516201ec23b10ae0c6a019cae31aea184a013c65b01d612cc12a401980660a6c0a040138d9626dc34e83c0800f02cc003839505aa006416584ed261e00f400983230b0610aa009c03d000e1c542f980bd05aa006427691f524de139c6ba8283072a0b2c1688b0d0b060f8c67080130882009a01ec0bd0f2a001c16a801909da47d414183c1072a0b2c168809b0086066c78b89b7227200f418684790cfa36c205ec00701660d940fa40b38b02006600c91ed01660064003823d048e3192059c0070be61c543658e390166006416582d10136010c1bd86af146202f49c48305157a036c91692bf09e2038423d8441088e1de49878fed26b62f1c12d92250df2056ca3940db8be618b491740bd800e17cc38a86cb01660064165809b00860bfc3b4876705aa0e4422a8b89261e02f405a8543032a2d8442d40bd85aa1c543268b0d02b502ce16880070136010c22a83070c96120a058c4b50835006616580070136010c0e281bd038605c40b98019020628ac0b58f03016245c200cc0bd01b602cc003816d02e2070c0de81c509d60b4404d804302a21214183830d088204cc0c4801882a3001c1ca817302da070c0de84eb0136010c38a80af005605442208ecd03122a320a8c00702da05cc04d8043037a070c057802b02e20e5431681c50e2a0b2c168844b086e01bc546832317262e7c17f895302a23e0205ec0db000e026c05e84ad000102f606d800702e605b40e181bd038a0b2c04d8043088202f40578d6902b630ecade81f50d8211520fac0070e2a1f341ca87c8817b001c04d844102e605b40b881c3038a13ac2f987150596010c241815b017a03d46b482490a5a1ad20adc2d10e2a18dc6ba8749092902f605e8471017205aa099c4830c961cfca0a879081b737ec00340b3800e37ec003809b05a2071438a82cb2b5605cc0b6817100861abc3108395095a02cc2f58589187611046b440b3813612b45878a4907221b6c49f8d76800f02cc25e80b3275a02cc2f98715000e0b2c06d85a929e5036e8f289d50b5a16ac11f87bf084502ce2f987150dfa001c0ad82d1061a0b2c31680b308822cc40fa8abd060a11e406d81330531036e38a80db1ae90a664ea85db05f20f9435090092a660a62099c2d102b602cc003830d08f22f4423a85f30e2a1bf4165862d08822cc40fa84ab13aa0dec357862116be176c34f869d026620f45408ae70e1217920fac4ab157a27541bd86af15060e748b680e12b56381c37c8b5f0bb61a844fa40b3966218b416582d5000e0b440ad87150be60c14059922f1f261b2a059c5eb08960c3418285d30d3a12b421993b901c202ca0adc71502b60b2c168839d000e07d44ea830d2266) (q (ReplayFast.packedGroup 6 0x1712124c353073a48f211ccaf12b2a57da08fc5230a422cec2538b3681cf2cec0718ac908ea11e406a84ab018615b425a8b350472277c08f913f153223c40734239896a2cd432c856d01da038c56480c3095608b41878b3b0f6e11d423c80d501c2166411c8283150a391499c824912f60b7c31a808900b20c3c2f48881070a53c42918b21056e3f6a16fc0350779092631086790f3e1f9211ccb3b0aaa154459f8b391b8210ec0f682490a06355c5c6411f8ada03b459d87b70b862b2408f86e7019e15443108b39089a07b4021422d96761edc2cc856d15e256549948d9f0cb603342aa85510ff6200459f82e31672472449193e31576229c8f141fba2462c820cfc19f0ada030c59d84b30b3256540868771166a19640fc8b2b07d207642c0825309060224228828f0506385c28e855102f22cdc3f88b3883f30f5c39d81a6833f030c0fc8b35033e094c04441f9896a274a0cfc41f0ada030c59d87b70966166407686591b063914458854d0aa223ac59c85b909062cdc2338435032f1cc479f40c58ada107c59d87b7096616640448197166a03b432c8e450aaa15440624197967615b425985c4823f107c59d856d096616640cb8b35085e2cdc08f8089015a2cfc2aa87511b3e2cac9478af0815b2cec2b68279078e0f5c59581d925a61544056419785be360a08fc4b30a3a1b4c28882390865039e3db856d0966531c89b8c2d0112031659f80ad895e2ce202dc59b0f6e15b42598a99015a06b42d388f701ce2cd4076805b165607e406283c703f60bac1fc8305164218341bc40e7953215b43db84b3015a06b42d380e700b64a3c59540e7953215b403d815f02c2271407387cb111a105a02dc8f1227e23ac45888f707d20764116830f0f6e15b42598a9927620b341fc8b37033e06745909523023e0adc044819704024ee402d8335166a0ebc5d38b6e845b1edc2b684b315322bc4aca80eb27b606b40ce85a7053a23da0fcc74916761edc2b684b3153203ec1168af107da03ac17181f9167215440ed8c2d02b61564475422d8e762cec2b684b31532160426080890a462ea447588ed1162205c0fc8b39045a341406183d7034d08b639d8581078e4d943b940c58ada2cfc2aa91db11da205c47588b1018a34140fc8b38818b15b459f855523b623b449588eb116212cc3d680fb03f22ce4395939d236e03120fcc56d0ad24bc49778f8d1669031659f864f0ada03140fc80c305d615548ed88eb11ae23dc0af816101f62ce41df92ff08a208b4086830707f20a94151860d16421c343829432845b15b48ed88f1227e23ac45889c5251e2cd43318d831a5e08b40d846998aaa476c476892b102e23ac43a88f709661eb41f48eb3254e076422e872d23ba03143b1868f0fae0a7416680e9053516be3ff85a480ff093403f85af05e61aaa315ce3f0a8508ce0b8823281370e4c5894017802e026a013c331004d0546315815084cf0e0c133458d807e1f3a006c0070019132600b858c804b007c01243cf83361a62107c3cf041d09660b6825883d70f1c0f544b78a4251fa07fc24901fd0d7615b84b707260de201ec3ed06ba0d7c01e449995c21fea22cc4990ed910ce2598459099103ee36f86db086603ea3fec4b30f510f4e2c083d28afb12cc2be95e28fd325ac6c489cc8c831b8c32047e5a6723e8c33c8fa08e8b1d1411b479f92aa0bf4446948120250ef633c90f91f420ef43cf411982321d823efca8d0ea61d2a14ec3ed01d60a72218c43110590f062f083c08fb709ec1ca809f238915862b090aa886709ac219479d94321e723eac2c91f2d010e021884e8037010c00d44039662100a215c04308551f360218d3e86f3010c1bc4033808600ca3dfc04314111bfe59886fe83df2cc40f741f5966207d2081cb3102051a465988690842b2cc410a449f8086127a34ccb310d31025602180948cd7010c33540fd808603f22c6c0430b191d6e598875a84a7010c12945038086140a1d4c043075100e659880388d4b010c3524109808604222eac0430ba903ee59880fa8f672cc493644d39662134a2f8c0430be11ea65988f14887b010c21e41bb966206ea3d3cb311fad1e8e0218e3680d72cc4035479d808622ba030c04300c1090e02182428163010c05840ad966202b207fc04301fd115602184548b3b010c2ce45e18086178207bc04301ed1e660218d6c891b010c2464065966201923c1cb3121150176598805c8eff2cc477b477980862e6a2cccb310b311dde0218f94876f010c1db476d8086276a3b5c043197907c602181f08ecf2cc487d476596623b8a3b0cb31162112ee59884ba8e972cc4535474380863f32211c04308451cfe021882a86972cc41a5446f808611ba398c04312a51cbe0218d5e8e3b2cc468d471b8086335a38cc0430ec112b659884ac8e2f2cc4636471580862eea388c04314751ad602186b48e1b010c4f247058086284237ecb31133913fe02184fe80cf010c03346f98086273a36fcb3113691b6602189aa846f010c11b46ab80861b7a354c0430e191a9e598958e8d372cc4523467b96622c3a325c0431639190602187788c5f2cc4524461396625352308c0431e05182e0218ed08be7010c3bb45db8086382a2e7c0431c0d16de0218e028b532cc44af428596620a122c8cb31149d15be5988a5c8adb2cc452845679662) (ReplayFast.packedGroup 6 0x188401a8441010500d602980350fb2117a01ac3210b1600d420b88970fda41c40d9808481070ce482640538356014c089907a80a706bc2f1836503563c6c73f8031230e223444b9147106e519c7b7805305863ee4145805728b6327c655810b28320d4c0758ed5034a04fc17e84250f9602ac7fb40538bc60d9478d9187112e20dc73f808320fe519c7b78d5900a6163476a83012089020e35785e306ca3c6c8c388970fda22348a381af03560dec73f80311ab24ce47b782a91f720a2c02b945b193e32ac085853901061ec41a986d501d63b540ce81a5027e1c1c17e87cb126e3fdc055823a855306ac99c82c31edd06be22f81ab058606ba029c58d00a506be2f183651cfe525c7dc413f827e04f483491a9204506ae83883651cfe3c6c81a803103563ee42488b0283570aa4826903503564ce41638f6e83573c6c1b28e7f0c3a01d40d5803120f61c040d7852885530d9473f82a9056641ea154cf1b06ca39fc81a80310bc60aa21b2d0711e3600fc1b2903526723dbc16282d31f72086483d4365859e117a19cd07b20e20ace01a82b320fe17b420e88970fda2c14190c11320690ace02c8035000e40d483881b3160a0e143f187ed0b6a226444b944d111613f478d84eb20d1044e168845e8217180c0858113022e00bc02b828b1ab2178c9e191d3070a1ec44469147193e0acc0bf93cd123a248c434823b259a050c658431f8ade150c24491dd0b210be61e5859081af180c06b42df8872187a157c39d24020202143c47507c909fe16795b284fb02040d6800d0cea2d62124ca0329621c7a11cc473216d046608c875a841b1f84293400d9d36083400688fa841b09f43ec88fa801b083417d816511f6092410685e9064222448cb8e4f04fa003474e91590c7a3a3c05f863b0c7218dc2df87591cce01344498919111a451c44c803b0c664fac74187b105ba18842fa82390e2a3a348d4827f1d2625bc22b427d84fa0a1c74e800d801a0b72143c8fb055e059414382fb04190abe29383f51c9e0a1e47d852704fa0b740068e9d2312224c4488919232e1dbc180816484fb23ec124c2491ce508e6739867d08823a42106c20d1d3a003411c8e98841b09f47368e4f1aca029431f828d007617a48fb9195050e33cc446889104be07648af91970fe608348ea8871102a0cc4075865b0f564e1c8e483ab0d1e0c6c3048e1e84fb393c73680a5231233cc446915f132a4752124c679058e3a6211cc6791ce508b6362871e809f161c151804e80f7196c07583ed04da53b42be8c91151210cc47588f700f601f48e491e312a218fc05281fb01cf2c9c073865e83f70fe416681d5993e05f442040e781d6039a08fc05700b5039e0ec81d50b8d016e31f80a5005e020c7ec87e30fce457c47c87f3067245aa009c0e70a9a15b408f8ac904be004c32c84b101da15d42c0856916762cfc59c87b70b4a391439581db11ee107c15784c300b607ec54c83f91642324c59b818127620a741f48af116560bac612860d259d07ee02d80e70aea2cec08f8ac90ada004c25885691672160459f872b055e130c2a6865904be03b43db8e45083e0a0c22981db138a3b3459b8421098a13f42828e271856067e3288e1e80b7039c2ba8b3b023e2b242b68013096215a459c8581167e1cac15781db0f6e153407680c3150a08b4105805b027e066c3f040e7833e07ec59f80e7023e2b240cf8b3b0472154459c801303f62cfc08280890ada1144233828f0a46147454c8b37032f491c0cb423983f62cfc0cf8b3b002615b4141845101cf120c0738f9283f7067c59d811f1592004c2b685550506114424180e708f5067e0cf9303167d067e08f8ac9033e154c59c8107166e15b400984b10e9253cc9d684bd0c5237ec3c4823d17d2022454c854701c24ce429084dd02ee3e3cac084f8833f15b400984b1023e1d2425e86291bf62fa47c88e7b0fb247ba08fc1fb0af22cec2c183e10ada170c54c8013023e203c2158b370a3e067a08fc1fb0af22cec2c1856d0026047c14141fb8b060224ae8856d0026170c54c8b3b0a46067e147811f88a238a2082c6f9098102b61ea8784802715b405684ab09662cec9a5810501121ec42b680ad09662cec59a8db51672129c2558ac904be076c06c93ad063e53cc2ba8a99047a2cfc3c4816b17d2047c39585530036030c5e886af05f20a94aa98013094504162b680ad09662cec062c4ab14d902b659a81fb172a0b7c2cc8b3b0cd204140568ac90b862a6425a8c9d0ee2008433284a5166e107c23284630302147ca7688ef1196143426187790b0608dc27940ad8de608e4062819f01590316062877084732cec9a18b3f0f6e2ce4395853d096a413a0fdc1fb166a09249008239167612e489181d6847302240fd8b3504922a641c0920106f6531c47788eb1196472413e8b3729de10a489182390ad909f62b693e721e20a9c11c424986f6092459b842f031a3b3436c8f6a8493022416f856d06f6092459d85b90a3a23bc465912316420e849304249a50212e413e84a5017e182a0fdc089166a07ec25c84a700022cdcaca912327724fb459082a7083e502443588cd29de0d9454c41fb966a022459d824905be4ee415383af11de21a456e8b37281207ea1d7c5c315921ec42b685b9185a2cdc2718b3884932cd40448a9904922c8489182dfab2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1972014c4ed090a012c1648041008a06a400384eb09da00740148de12b66387499c8f671eb648240a3888d0a6a22ec7b1944309f601c2014c0750906124c03883f11af6198401487f502ee16dc0a593810999012e022800709da121422182da808b13ac276801d000e01ac1648045011e20ec025808526723e2433c8f8a810b4ce47d28415060e1e441a7830f111a451c6948f550cf23d4a025c0352b562efc5f98418803b012c27584ed02e20f8400382cf058617dc00e857904ee04c4642839d084646041238560803b038c32e80830bee0b0c27580e3010a1c4c38786bf0726190c296801d08721de200ec01d017e02e418486eb0465021627683e123d235d4a709273003a16240f186150f921e82041c2cf00d7001c2264067a4e21972025c0e3061a0f5410d821700961fdc14a84eb02e20e4c03386eb016d019e4c780c88097038c18682170426086c8b1816f09da05c4003839d090a120c05f806700d500c633b8034804b0c1400fc01f060216049c495c90d820354012803504f20bf402587d9010a00ac07d803105a20b4c0c981cd02aa0d2404140318602012c00f80250b02572436080d5005603ec9c482a5006a09e417e87d90062064c0aa83490156236c90040318b024e2450c95c90d820b0c16782df234600c207dc2a515661f0416882c30b3a10e43ce4085803e0c0417e813b0e92009401a87d9010a03ec2c0803f297618fc3be8ff281f73fac31f8bac810748040554025803e00947c9801f0602160450c82fd01aa57240128083064a4e2402586c10bee1f6407d81030c3e044c0478b590f7e11bc6238cb68227113c081c2d3194903ee2c093892b921b042fb85db0a5a4b04ac8846301f60b4416988db095a040a07dc7bf16fd020e1629110804b007c18085811432012cae486c10bee035417e87d908ea00c401282c30576582caca4025ab9217dc3608581143200c49c48279064a0094316861f0f7e12d431786af07c212f434d84ab0cf603ec512844306f62e62018c5db0c9a14b2012c58114320c949c4827923ca2acc50e82d1059e04643df87df181604ec3e3829f040a1e5a00fc2fd00960c043ec82a5003e03540718145004a5654018898b027d00961528083004a07d44db802b0576044a018c031022e035400f82a505fa012c18087d92b2a1d4c4c58405080e08f43c483c302ca056463b811a82b356543a9811b145a0264365815906a10596aca84070f122c343a984770c9a046c5168c77057e14b208dc767216d00c60a281170236038c06a801f054a0bf402583010fb20b4c16381f501061d4c4c58c770ece149c006803102ca42e47e29001083218fc44694bb22be1a8c63d8477216105963ec813e828b045c08d80d5003e0a9417e83010fb20eec0a282d3058e05940ce90a91a1e3f520cec3010fb20eec17e82a5003e035408d8117028a0b4c0b282c7033a42846878fce833b1f641698165058e1104500864501f105163ec83bb0096000c0a282c50cf2436c2b9847500ea3d7c30e80f711b90516001867921523f5401f82190f0d045e00f830105a20b0c16781170233059400186790231045e00f82c3054a012c07181f507160c044c5875305fa020c8f2837b0236035404480530eb6045c3d8834b29da23bc4798933028a4524385874d0ce600140e483eb15d9051636687bf14bd04fe23c954e823712ac58d80e3003e0a94025830102360b14169813f03ea447209fc11b01aa2d6425582a506021f648f2898b080a12b411e823f048204fc87f411b81c6035400f82a505fa012c18087d902361ef40a291e503ea56544db82bb004a044c01541458956012c3ec84ad25025654586840521fe1db411e823f048204fe23b858f0162137c27b411b895604fc89581650236236c30986a718ee0b1c88e413f8cfa42a208cd3cb1fa90146199856e803f0bf418087d901c6007c2ba847908ee0142089c5e1022501460288119000200d433b8ff520aa17a420a888d1122457c8cb948f0ec9046600082d1095a43fc38e84b315f5014608c8d54803f00d417e83010fb2007c1dd8feb208218fc01f84192976223444787ab00a21d3c8af91650fa204646aa800308ea40e4a3185b307be40f4ac086f3242a516c2ff80f282330b4416982c71352376200fc0e301aa00d415282fd00960c043ec801f08ea553c000898b2c4226dc57d923b0c6a1ff433b9074803f13e4278869f2b02262c4db923b02321a54272801f076904663358640822f56543a9811882274c9c9c1852c815702ac818410b8b9e0dc2055d0270a4e405c09e877c810b3c242f4873c81070f641618c7c80a72bf4198856e806b117c01a8e7f058a41c47dc80351cfe014c3ec8ed500760b3c81a821905a641ea01ac45f006a0b0c0419034806b00d47dc805308be1f6476a907b0bc6042ca4b4083810600d483d870120e1020e042907f00a6117c3ec8ed5005e00d483d8083206a4f0c2de84e0810b00d483d845f010640d443c8fb912aa223c3e8944b209a01d402987d91daa00bc9e185fd0bfe16ec446813922be01346ac84eb20d20c9c2c58117010a0bec82280ab204605341f994b0815702240a2893d0746004c3dc8426810b014c2fb87d91daa01347fb80a505ce4834187839f19f20c8ca5884930d49020e22f80530fb23b54017803520f60b0ca2d8fb8806b) (ReplayFast.packedGroup 6 0x22cc78c401585a60b14047809f003e01c42fb82cf008e0a1404286c524020de49f383710ed6042c1b9824f0ba60bd43fa878b0f3602c400a830900ba1a02042c0710bee0b3c023803323fa25c437e8ab50966000422184b5010a1d1400f8309059e2e4c0ff8be5136e19741724085957217841f1402781060b4c16280710bee0b3c044893d093e0bec0e08027010a110c239809d20e9009e03882cf156617dc169809f0106103455882c5011a022424f940704b624f417d81c10d5a02a401384670f5102a623385e4804f114403c84b30002110c2338a81096a009c05480ed15e502a625981250afa1fec28f88b116de2c52013c027013b035c158408d98aa04ca041c2c5013e0b3c041808d05561c9c3b382fb0265023631783792401020e16982c5013e01c42fb82cf0d8647f44b88083088602340e887c309a21284aca408d803e12142a6847f08a2023404e849f0d5a17342368b7e813b565437e8ab527720ccc1418b34811b0214aca8b93277216242384085893e1ab42e68bf8810701c416782d3045a1b0c16285f70d5e11242558083078e0bec1929595081a2ac424f940707a2070412d805388ce014c3ad811d0f565824476892b0ec61cb43958b2c81070b4c1628071059e262caca8b930e8901d665a91870a4d01c6023807100ea020c0478085234e0a6417891cf26250216038807501060b1416782d30e3e0bec128808d00463bc40a7818f013a24bc0548084813b0a94162801f008e0abc04e8b93075215d40f7409d808e02143bf8719094e110c4fb408d858a0b3c8ff8f9715625652041c08d017501d604f807105f6020c169801f058a0b3c12582510112249c3f480750276008c6a8818f010a24bc3459201040209f410640858dfe1d9c040407585a60b3c12882c51f2e565403a809c810701c40238c1f011e0fccab74071859e020c00f804700e213d48d482c5054a4f9c29f879880e301c40418047013e469ca57821f1b91020e04182cf0929020e16780470106027404282d314d20b141528efb2b290216041809d059e0b4c5349595008e0b141528df681070b3c04182d314d21bcc02382c5054a37dcaca82c5008e0a946fb809f05a60b3c2068ab1055647fc73d8767010208e407b874a81070b3c02384f505a6027c16282a51dc201d653486f32b2a1034155875b0ece020437d8523195101c600f8308806319fc018406f8b760ac2035c56f16b6258c5a44067954212cc29d4065903a0764104831080ab12cc3db8c2d11e2247c89f88eb10ea472447b81db0aa209b41f6865b01d60a7418d91e3019a056c9e6949900aa180c05280c70bbe07ec02d404d809a160c0718ed2809b038c2a6803503ee17a4a5f8893112223948cb855d0a561e444388ec88093177c03e8584808b037c06987be808312ac6784029883e164a007c02d001e553200ec27102e2072a008c2cf000e3d84ad980350cee000425e8d19267222347a88899234a13ec6ef400f800e007400880490fb213ac02091a7008a019c00780292b5609fc5f98d18801f13ac276801d008224840088049008a001c033844908ea07c425e84b505921fd400786c70d8a1afc1cb81bb00ca134c5c9830b04ad00a627584ed003a01044908011009201140038067089211d40f884bd09560b243ec86af00d600a43f2804d150100a6364802880d700740208011009201140038067089212f425a8c8b09920b248d387f5001e06ec12c839d03de01943768b930c8e1cc417f81eb0f0d019e003804500221f642218a8f008a110c003803504fe19dc00040458022007402084eb09da1f64003806b008a378422782db0c3a0a9c3ec95ab19161fd44908049018612ac23a88dd03e214248c0871119f20e743c98a77255656245408ae70f52148c56b8d930c0e288c072840102a5011600887d9000e0b6c02284eb09da0074020892100220124003844f08ea07c4255806b19161fd43ec86af0c3a237428491810e220e743c98a772b121f94026c37b15ce17943848523009719e42cf404589d613b400e8041124200440248007089e11d40f8806b19161fd43ec82db0c3a237428491810e220e743c98a772b122a043f24041800e00443ec8049037a070c0e2816d015e01ac7af82da80530f743e0879c802300440418028802300a4275801d008201140de81c307220e541cd912723d235d434e84ed0022012ca0a92730cb9012e00e8029008201141ca819b000e0b0c16789b707c604646ec401180221c8c6a34045808200a4026801d000e2484122817709da052402285fb190a0e5c025821509fe019c24b848480cf0e5c37987b30c1a07ac53c82b10005012e01482cf000e5342022c02909d6010400e804d02ee05240338921059e001c022804b09fd019ea90850923d1012e706843e808b00a400e804d124205dc0a48041059e001c02291e92a42482a022ca93072e44ac21f84b90429010602084ed00cd010602086c10d8a00a416182cf003a01144908391032a10e439886f10cba119c32194b30ed20c22022c4ed0d8a00a427585f7009a007402291810096176c3989589073a197423586108097173421e873f0fe9011601486c10bee01045c684ed09d6013421f90d90c3204b4184834f0f21010636086c500520b0c167801d000e0904127806f026e0104122839d1c1a454a020c6110172)) (q (ReplayFast.packedGroup 6 0x12b42ec83670a86006c01f8551004100fe255801b1f2611442c080170aae1b4c3798783095a17641b38543220e19dc33e803f11de23ac49988d71ae64c4435785912b920f4c1e39231002500fe2e4802187c21d9200dc0170aae1b4c3798783095612b42ec83670a8615bc201872b003600fc32a865b0042145c3b884a5083e11442328281098e01743b289fb0e8101760fb85830ef21e5c7a3403f895612b42ec840306ce00fc2c19106807f15bc39585430eca12ec131854b0f6a0fb401f871c8037005c25584ad0bb20d9c2b7872b0806155c36986f30f06150c3d8867d0cde006c3ac8cf124621d94009928302021644002803fa556145a00dc7b10cee19bc6b983ef126e08c447985a2802f12ac01f84ad0bb200fc25684ab002e10bc8bb8630802f005c199826b07ce0fdc259803f169a2d4c25687b10de612ac678876503b6010400d8aa1188233d44bf81810a8a221c088823a80830fdc23d847f1f2615340618afb13c1006e5a9845108c6183c5ad8581013e113c225862d0e62006a00bc03f09662d4c009805d008200fc25684ab002d0106259803f169a1b4c25687b115423104132818100821d940ed80310e0624dc49c88cd053a53bc1d08af880bb12ac67886af007e004c2598b4d16a612b4255876504be076c02e8b5b00e2019c00bc27b072a027c8dd88db0f9a005c225878d005a116442140718da600fc25684b30f6206040188071273e1dc44d1841f118d01c62598af90eb60fb414e861b006901761ee95c8807f01fc03a930309621ec42558db5010a09ac199805d142615d40b59171083e006c06186af007e01c41338acd16ea2d42038c33b14f61f74552403f807e01c4a818b4a810b12ac041c1d1002501fe2ba807509622d0437984ab0b6237ec0098a9b1b1a0ccc290885d030215ec4cf4075a60612c425584a716920744009934b06662b2c03a8107168501d65ba93770bcd01c65a18a9f094e14845a5405d89564d2a029c3dd04f1011e04a9224807f0e0c54f4025804a0c2201ed23f261a132c91c403b81c611f2019c65901da2cf436e81d30392152445b8f8c804f09940e4842d10020a42011c65b01d60cc41f6803d06b5005699c80150006009c22380231ef9009e0018f79002a000c33e8f5c804719e47ae40159a26000e01d94bf000600cc01d8679059e005401182c505a6009c44688bb22be000c019803b0102007c7e48edd217a077c4b48c0d200a42b429584430f2208e423f4003807601c4167801505a632d42fb809f058a000c04084eb0d3e560429380750e922acc01f889109ce465ca5d887104aa4c0c31b84430e6220b43ce82fb17121dfc7f4403b80e20b3c00a82d3196a0b140018081003e3b7c7e590c90c0600ec85f84eb2b02149c03a87491126223c27388e50fa2431c90a81630a46157a01dc2cf002a0b4c1628fcb0046421c0408969215e110c12a403385a60b1400a8023059e020401a90171f5a40cc8168677000225a42219028804f421c8428679202d000e03886c500460b3c00a85f70d5e011c16282d3013e023c8fe802705f60f0403880470d5e0b3c2fb801500461b1416282d3013e023c01382fb1316007c37980530d8632d401980032b2a26dc1948583025100ce019803b1d8a20e418795948067516c33c8fca804f007c379805323fa009c0194053a0663eb4a2e8eca8067007c18483c70d860c94aca8761081a2ac424f83cf038244a402940278bc20f12011c027002a007c03885f7059e011c1628b6d05a60e7c185803300ba01c404182cf05a647f436180272afa008c5b682c5003e17dc17d82f300fe0d1c3a2843108862c1a041c071004e554c2c08dce804f01c41678015003e17dc02380270d420b1404782d306f200cc041955309520c244ee8b668107007c4c38083047e093c40f839f00bb5654942402780e20b3c00f85f7008e0b14013401580ba0054379801f00e217dc1678047058a027c01392010c261034559808d2b0235d43b387a501d61bcc30980790d220004221848d134e30442be402786e21dac0858247049e17342e982f5004e030202ec0150de6007c03885f7059e011c03c95530952027c047960b0612480435389dd06f25614848854d0aee056c67a4015802a022403882cf05a600cc04782c50d42007c2fb80470d8647f402e830901062db485a81a700fe20b421895950f86110c25680008107261c4ee834480bb01c4167809f058a1a8402394af00ba2db4ab780230121017617d807107aa020c6e7854d00b9020e03882c505a60b3c361832523fa00cc350801f0bee011c3bb80911522093401381510862110c25681d680bb01c416282d3059e1b0c1928033013e1a8403c95950dfa373c02e8575156901762cd8fb5050a039450640338bee2acc0a089810311009e235852c802b01c42fb82cf013e0b14013801500662e54900403392e2434c2bb8032802b009c04182d3058a023c04f801f00e217dc167801507c200cc36191fd12e21bf455a84b30002110c370805d046e337c3bc952e80bb0b14038809f0bee0b3c0138083002a0f8401982d312e21bf455a84b30002110c3a282c500e20b3c04f85f7004e0f84019808312e21bf425980010886007c17d808303ee0b1403883e1037e027c2fb82cf004e00cc16981c1011e11ac3bc8c3128b631649e1906f2042) (q (ReplayFast.packedGroup 6 0xe541cb838b1542022459282650f621b541f5817f001600445a2865901da006459792ab07a22be43ad8025006a0b8418a91e30b82028c42988572392215431e8869116e246c14490d708b614dc34b86e88033150c0088b4501da19640068015072a2a841c58b2502fe0fac1cb80890daa1ec41328018802312d400580c30022003400b854300020ecc28c875a8017003400b8029168a12d4000800b0eb6007c9dc82cb151d00a60068015072a2a841c58b2502fe0fac1cb80890daa1ec42a182650cb203b40148b2f0033006456884cf03c22d4a014c543001a00541ca8aa104ca005c95583d115f21d6c0128499024500662a180ed0cb2003400a839515420e2c592817f07d60e5c04486d50f6209940ec8021085a2d6c3929590802b005c2a180130c561ee40008015012603b402e4015802e18ac000854300262dec44388b70f72275c25a8b4526b2164c5108b6f00b200bc053801500323f640c081b0803300340bd818315420e4459240158a86275c009862b002a006400b8af9000212d45a287b9144200a45bd8887116e2dbc053802f0b26016407680c304d60f9c006823b007e2b443e9868d03ba2cba01fc01915f2150c0098b7b10fe21d400681f7091e07943a48b2f0c1a3092014cb7b110e22dc5b7863d005e4d642c9860100b2177c076887f10ea0a6c1148ba700b605ec4c4848e803300542a1801316f6221448f887f10ea4724443880104d60f9c315801713ae196c07588f526aa10444a891b9005e029431f85df0c06015c02d8019059a05fc0be82d68033254402b80a5005e039a00ac62b0069004600b854300f20044009862b0f72288402e80008023000c0068543013e0b541cb838b15422c9413280110eb61f5454780890f62000c03c8443002a012c91440158322377a008c00d05aa000c00b8001088656ccad5839701120b2404f80030df60044716400d802a01d400c8aa1008600340148080801b010c04487b1007e0054006854300322a84132815d002e4e7c59283eb0daa05fc55892ab15662b445978d9316b61cb4032836d0392000425a8c96808700fc31a80430026501c038c2410bdd00fe00a80710026021431a803f108a33e44c8408581121ec42a18af901d6196c1f6875b00322a84132815d002e023c1538085096e122c5a6891d123624949f3886923922c948f186d5259a0fe41708361030a0cd40e987eb165d023e04480710026150c57c865b0eb60064550826502ba2544429881110d250145928ab1048a463c5a68ddf250d02163108015273101c62a18af901d6196c3ad8015001a0064550807d04ca057400b89d707ee1ee45bd9355134a024c43f80a50c42472402189510052267c0bf81d480330054006801713ae150c0cd807101121ec400c80130c562dec443887f110a20048e48875123e021457c865b08224d544a891b9279a1894311811e810b0064009862b002a150c0b88ad102e605b4042862106562d14a488592810b150c12f801713920cac5a2401980e2022400a827b238a2d3436987b102e22b442a191ad039e182c592817900fe2be43ad865b01d60da41538015235a2c941f5827b039e05e40cd800d0a8600642048f5d16b6506c06d82fb00424a1203fd12d260d01d60408527001a07340d68aa080e318d40218d3b0025019e20f8d8300bb12d45a24043802a150c5bd8887116e00fc38f841f1b0608bc35f8b451c1a02c201fc015089900a6009819b1bbe00a41ce803e8053150cadd916d00522d1201fc0890a42066c6ef854300262dec43f91c90c56006c0d1803f164a43c49f3938515f100fe2a1807d0c56005c0098b7b110a247c44388b71002220c434887f0f720f9c1329405259a00fc32d80eb091618149aa91b9022a08ec312863f014a050c344403f854e150c57c94fb2772360c5a2401b802618ac2a18265033600c467a8ab5007e1fec89f91c9110a4b941e3801b04f22bec1ae8af90cb62544153858317f5006e37281930c6a004c2a180970e4208b45ad801b06062cbc56883b9136500fe009819b00622ad4315854304ca005c47a922115f2448c5a24031802a0032010c25f024d006e2a180130c56281200bc021006212cc25684ab0086129457c80eb0cb6005c044801b169a00fc12985d916b611ec5a987ab0e56160c3b2825f03b62cf459286351089010e00b8089006200fc256846300831f141cb83b6807f12ac6788031004212cc25584ad0bb22d4c00b808904a62d6c00987b90c561d9430781db08a20102018c017018a0222010c017011212ac5368017011212ac256854304a617642b7836708061cac01087c5002633c43b2871d0202221c4a285cb25b9008600b85430956022425680210aae17641b382530ade00c40338717030200fc1bd822f076e174c23180b1094a11ec07285170b060fb44098764807f12ac04484ad0042155c2ec871700ce094c2b78543080609a42d188ef10224c2c03c912a8063005c04484ab09d1008664e83fb0442192a00dc5dd049e4bb200bc01b0956074400980172696122413093030e3a00842ab86d30de6036429d86a70a4200c4a674021802e006c25593030ade1bcc0e88a13020e15d400986a726960d9c2d585ad09121e2c11f834c8037005c25584ad0a86006c21795bb22ee11240c8844b0ace188403c80430a16019a00dc0170956) (ReplayFast.packedGroup 6 0xbb41758013002e002c4d882f70762022402686351526030c4b08b59009d01be0068013066600d4020854d002e002c24d875f06f60f1c3ae8015004a2b5459482eb01160df44d8400d80260ccc020800b26ba023c006875f040e01aa006c0130666023c005935d16921964020855116ae07dc01a8017012e022431a8961013600340f58adf258e031c03794ba812f004c00b800b076214745528b51248e2e1c2ca86a912ae0f8c1528a22811f002c009935d008215449a18b5680cb002c044851d0a4a15445a540418082005c005939f00260ccc6cd837b00290106020808f16520194048c3dd23be0904ac895c90e6a1b245c640658082002c8ed88f71112023c59483e1158a004c19991350d6e0f1c0328b1e811f010400591db11ee22240478097158a4edc0484097811e002c8ed804111da24ac40b88eb061e09b43db801726ba004c9558d3b0ea62c7c04483c70e5a021c22e8eb323ba46dc04b408f8016476c02088f7111223b4495881711d60c3c13687b7002e2a54047808912fe004c9558b1f0e5a1acc1158ac5010e117475991dd012f1b4436791b2811f002c8ed804111ee22240478ac512ea0246009833301c6088c5028b1e811f002c8ed8041137623b440b826d26ba004c955898b163e0f1c139815f0139010600580170082004c19991351b360f1c1bd837d06fe022413c83c700260094175895701a226c203ed1db11da24ac40b88eb10ea09b43db872d08ba3acc13991dd254e0f348db91fb018e04f48ea833710962124405891902ce1ae4038c07d29e1010600591db11da24ac40b88ef10d223ac136808f0082024404b8089280e0e5c038409da3b623b440b826d0d32058413940978572005c00586d529e2025c13a83db15624544012837b222a44b418e940901ba17cc54e4097802e1bcc9558ebb05760c3c0058edb010e265c1ee87c115660eb416182cb05de1cc42fc408790ea1edc22e872d254e3acc1d583cd010d024613d9307072a0236896860a810f477435991fb0d1e106a020c08f0016476c475808d010e0104044408787d6005c00586d529e2021a020cb930081023e1538b9300820a9c1f5800b23b623ac187801701121b5403e8087011b0e540468930810f4ee4955800b0f6e2a5c54d865907560614552873307ba2134ab28a9e80fb1b541f591db11da24ac477893310d2204447587b70a460e049668dd10b421b5ca73868f027a01f43128cab108220fc405891910c205a435d833f088a3aca042d2a704e604f422e80370d3101fe1ea806480970094025830c80ef0f2c58f407586f61224199801701120dfc00a8ac4805f196c47588f111ee472489f891f1112254447a84110d0a02d41ff402381d609bc32d87bb0afa29cc648843311d600bc2ef91c90b0a478a002d60911d6472447988f70cb64ac4ad887b71b3e056c8f18951005e244c1d283a7053a001401181a10dee0e244378c9e80b30c3c0058263002e58240fb80132b2a3bac29983c704f21c744f187ff12ad014602c805080131edc32d84111922189437b80050c76194c486915f228e01d4174800901de455418d407586320c5c07882b480cf196c0ad8a890afe2542032c2eb004901863118657294d01763ed8b5080b300fc1e4859080af06342a09363085e4bac26c849d15fe1d0a025c2a307e501161bc82b7126100fe1eb803e808707a4297403f8f4e0092016c0ed0f6e0a0c96c86e6805315bc2a68017003601148b88b48804f15c42414021810e1b24030401d8a9a100c0958b188037002c3db826d11e6200445b85a513be2dbc2a692d8802312245b78aca801b15348d484ef0a9a373a005c00b06f6005c2a1800d002618ac0088aa119ea2ad400d838306fa1b9400a863500f2064c57c801d078e09e4390874722320d0401582a3005a336a00ec65b04d61ee41fe84d722d221fc2ef81c714350046006800b002236140c5837b003a005c315801515f2196c0448543002609ac04f866d19a600641538951239221fc48d92e509160f1c53f8afb0c421c04023921b00420a5c25a85ea804300342a18af90c56196c4a88857116e2d14a488d828033236c0c581f3247e0d0c46d814d013e334c336818b00020b7401680db0882115403b802b13ba11ac38d401586f20adc51b80008023150c006801304d61ee4315801107fa221c45b85430c6a027c2268067225500461e3827915f6061c3a3400d80160dec00c840916b61eac00a8ad1002200345a2854328360f44597872d03b20084592802315f24ee403f82b90c22236a010c01700410066008800d168a002c00b8019219e00869cf875b0b890066005837b15662d6c3d5801515a200442a1898b0f8a0f44597872d03b20064592802315f24a0417783b68033150c9cf8e13071e2be43ad8335054e196c3bd92a6802b22e400540118a86097c1328ad1276e2a82006c54301da19641fb800b06f6005c0068b2f07d22ac45688ab303b22d6c6c987ab0e5a0044592939f15f21d6c01a8651002a009c0798aa1054e06e200ac37b0d9a0dac48d86870dee17fc1c380b30c4d004639681d907d200441af8359047654e2008c72d07d20894010887b06ae4a9a006d2ab07a2002c1bd898b2836101c2028025219e1e2c88c823f05e60ddc1ba819306820a4c14c83b916b20a9466d400b802e275c2a1800d002a)))) (q (q (ReplayFast.packedGroup 6 0x153c01d8af6801f001c006800b00222b0c56a8a7b017a003c0d9851f02b62b34961811c802300a41e380108053001c00695950026002c13687b7002e44d43af92e5110e2214400891f0d0e1c040448029090e23d40d98aa48053001c0058afd150e153c28f8af7004f10ac57a401186f6001c00680130022424457e8a8707960df45778aed01c654bc372816f0326012a008c007001a5654005826d002e00142a6837b001a004c00889b101c654bc614837d224a18d41248077165100462a6837b000e0034aca80130016005c0718011287e30a42ea879127e10046071952f02ea0deca708683004e02b491d845108d244c440282e10b820af45fd8d8c801b00345188032801b00cc008800d00161edc00b8d3b072a022401488f30b720172019c01106620034005801700660f744f18aa500f60bdc29186ad011100ce008800d002e002c0198aa51316009404482e11702531a019c0530022002c28d823d047e009417091e310ae23cc40091db2bc603342a68bb901864e043c84011801a001c00b800b15fa014c1ee808900662a1ca63852311de144c4998aed00221b5c2a685068067001c0068a3115f9006e25a8056801b001c00587b7002e00340448d3b12ea262c1e383d1003626b45438ac315de15540ec809d02be2e3a00dc00d01120e5c4ba800b0f6e005c00d80298662196c42b892312a21a1c153862100070b6400182dc801b005c00693b704f61d4c1ca9307078e0f443c580290066196c00d88571246254424582a70c4253e200dc017001623cc40088b723b644dc066854d023a030c00d4033800e002c13687b7002e2b0c577855500fa07641c68aed171e000c35e4029800e002c136801706622b0c5778555226e1cb403e81d90ea223ac576810d06d50036003800b04da005c0068ab10052531c91e88eb11da21d440b8033066226b45768ac30aaa013457783cd010900ce00b800b0052531c476892b102e23ac8e4800d247a148c558800704da003c2aa806715da00cc0438aef009b0f44012840705e201063c58193068200ac070804a8067002c13680170f0256b437b8080805300345588749000e005c0058a870ec2165c53d865b006a476ca5388eb239200a437a8066801b1d24003800b071600343b08a95006a1b5401488eb23b6165c267943e8053001c543865b07da260c005826d0f6e005c1d58185152e1d3c1e885ae801b005c00594c711e2247c47591c90a460dec3db800d0a9a160c008800f07da196c1988d9f23c64f343588061051a18fc0cf400d8016148c003800d001e09d41ed8df50e6d003600b800b298e23ac8e485230aaa00448f1828d001900460038017001601c4576400f800e005c005899b15860036198807a800f002c3db80170082153400692ab0022001c1ee800f06f600cc2aa8ac7273e0e5c1ca8ac50112165c36a817f0a46531c2e888eb02ba0eac32a8028806701042a6800d0022001c1ee8ad525562ccc0ec83e9001e0dec005826d0f6e005c9cf8397072a2ca4044859702fe148ca6394f102ae174447582a704060b349dc810f00d5003e006800707ba01042a68011002e002c0198ad50aa22d5c9cf800f1652022491e8aa504f602349834033808215340068011023a002c2aa800707ba005c9cf8ac5001e022491e8597008215340068011001615549cf8ac525562b1c39683e9023a09b43db93070f161e2495e9347159600cc566400fa80e08f412091b5019208745c64007808200342a68011002e002c0038ab3127a24bca0d859701120a9ca78939f1652155476d400786f6003401280410a9a0044026879b0f1a1e5450c86670cd2185c929840b0b2e08f411f800f00ca001c27c4065802e002c00680410a9a00444c58089298e23bc408802505da0bbc136806500da0c3454782db08ea01e40398549297a412a036c01f054a1ad42414065802e002ca6388eb1162003401280410a9a0044136812f00f20b6c00f856500361e42026c00d131600343a9800d001e0244020854d001a00449cf8029802e002c0448597298e23bc499852306f615340148a5f22921abc27b84c314ea43f42aa8b50805313e42788b612b02161c3ea8cda801f0034020854d001e00468a883db0f1a4de466c9248801b003400b8013066600d4020854d001609b400880c3003e562c02688871002048c09080e9020a02241d880f880230034020854d020a002c00681f9009a221c47995e3116e00a41f080410a9a0194036855115ba120c228801080db01042a68add09063e345a1404d801a0f840098333002e2dec1bd80150212136c35b8074805300340fc83e100260ccc00b800b095e0224014888716f64b741bd837f00ea0f2400a8b1e8053005c0098333001600342578089076201042a688f3116e16e4241845108ce11845b78b41032e2a6a00dc04f090500360098333006a01042a6800b04da003403780290eba4b9444388b7003604740268c25054a0a8c027843b03da089c2c3404f88a21184008404d802e000400f82871829006e020854d00da004c005826d066600d4020800d00de00a43ae92e5110e1d5c2a78017000215340268017003612d45a1404da9c2038c2f88b8d054a2e8c07a8e2d0d8e49bc5ac886c8053004c2a6800b002e2b5402692e5110e0dbc55282f7076202243718028809b0f1c50783c7004a) (q (ReplayFast.packedGroup 6 0x664a89820104ba200c19e401d800a002424480070186002c2b7801525560f4428b898b0ea6009418682a50546022429d82f1036e159c1c5824301310056002856f002e002c244913711d621d42aa80070b521edc2c8831f03b20f3467e863f171e194433883ab006e4a9c3499471027a1fbc09c932311f100264ba80088023001c0618005002e002c0099595002215bc2b18489001e0034138817113d2378c2018e010b210046aca8013000a005c00583e1007e12242c883c911d24e3c2a6855106ce12bc3c18fdd004200ba003c005002e002c00384890022022400e83f7002a008c01685630f06148c2b7853b007e491c2c883c911d215342a8802706cd00b60118015003a0fdc0058005000e122413180170f7623dc444924b00a255fa011c01d07ee0054aca8011000e001400b837b0d4e2454723939b259e0adc3c982e10f4e0bbc39792d5063d005600e83f70022001400b800b004600b42eb837b002a2452016c02d0046001400580070912007400b85330ade004404483b10a761e0c01783670aa214546cd859106f60254673402f8ad64e247ee402d8046001400580070912007400b85330ade00441e38eeb2b4a15342a8878306ce3f74010c0212471008e002800b000e122400e80170a6615bc0088089076214ec01183c71dd65694014c54d0aa21e0c1b39247004f13542ca873109dd008e00280170022022400e800b076214ec00384890a2e196c299856f07ce0fdc3db80230f06009c2b3891512e61b546cd887f030a15342a8872527121d541b34027813e0e440da91132b7645b437793e7231e025439d8b5502e6084421b83b88047001400b80110112007400583b10a76001c24485330ade0fdcad285d707920dec48a859111b6006404a804702e60af4671401d8022022400280070912002c3db8017002600742b783dd0e720d9c2a881db185a082c47788eb11da23c44348933102e247c682802300c2009c28b83ed0cb63ad49b685130a76159c29186d5259a1b5c3d78184804f004c002801d012215ba011c005002600742b78091000a00742b78a310a76002c3db8017000e122439c8367185a23dc0ed80110112098c28b85130ace53c418983f8803b0044044800b000a001c24480170ea2164495583d10a2e00943a982e105e214ec00e81b70ace0e2c0208406803b00140038489002e002c89b88eb2392000496b84b5097d00460058005000e122400b80110ade1d442c8801d003e004c1e8898a803f001400b800b07ee14cc2b195950f4e0dec96786fc803b002c2aa8005002e0e6400980590ac6145c1bd80fc802300140038489002e002c0298279095e004c1e383670c923412003c005002e002c00383e10ade003c00893b7030e004caca859107963bac021840280230014003800f07c215bc00883d51ee656542c180e324923b4c201842b282a1c5c275878e802300140038591002225d40094011800a003c28b83e10ade005c005832f07963bac00895a4803710ac38b400f800a01fc2c880e30b0617c4007837b0bdd003e002800b12ea004c1f0856f0796003c00b938f11d2004638b842b0805003e2c180e307361402003c3e1001600349db8013000e001400b800f078e160c07185f1003a009c474400f9b9600360038089000a005c005853b0012004ca4583c707c200942b782eb05f10026115800781120014005851707da196c003853b04d2148c004827515620f6c28d838b06c615bc2b383670daa152a004c0170016004caca83b0800f001400b800b03364edc009959505420344394837b0f06175a002c005000e0034aca801300161edc00b8581020a02241f08011001e00142c08007002e002c0048af315ee2b0c25a91710aa2007c7c84009802e003400980072b2a002c0028581020a02241d88749005200240118a7b1596006c29240098aa20022014c017001a001caca800f0b8a2d0a007c005095e02242c08007001a5654009800b0f6e005c00780118022030c241845116de22dc147855b110e1c045bd401181da1edc04984330e02033a007c00527c6005c0068013000e565400584af01120ec42c0874907ce09b43db8af31536272c32d80eb00d22b2c004800f0ebe4b9459192c7265627fc443887f0bbe180c38081fd047621d49aa89d100be016a007c00715e603ac00b800d0026565400583b1153600141e38207271210cc9a3851d1681002613687b723b6367c03091351b3623ac47888f3005e0f241bf91c9123e0022002c007001a5654009800b002e00149ae8afd13c601540088b570ad2003c0168b488023002c0068013000a4d742a88b570a9a001c57e82e303ee1edc00b800f1692507c22892ef090626dc298400f896a1762002c0050022003a002c007001a5654009800b04da1edc00b8ac315aa121c1968b7b136e00143ae854d023a4f349778923116e013a008c011004f0dec0684011800e0034aca8013002e002c1b78d9a801f001c007802700222b0a013c00d00262dec442891f110e200400b800b0f6e4d5424380cd11ea4f34208804915490046003800d2b2a004c00b800b1b36175c57e8a870a9e0ec428f8af7004e0222007c007001a004c005837b001e196432d8af321222bf45618a8706fa2bb43728193002244d41e383cb15de0d043d181e72a5e03fc3bc846502690046003800b0a9a) (ReplayFast.packedGroup 4 0x175a001c00500020f84244800700161edc00b8ab307ba1ce4518837b004100060078035000a005c005856f00020dec0018489226e14cc47788eb11e2004c499891f00120224008851707da122c1c583950ace14ec36a8523088a4522004c0050ade005c00580030912003c2998013072e0002001c00106f6001400780070186005c00580090026366c2eb840313d2006c0064001800a003c01a8007000207dc06587f9112e47da000c0010de6003c01a80050ade19440038017001612241318555226e14cc47588ed002621d440b892b127a0f1c1e88591063e1cb4953827323f600dc1aa4001800a003c01a856f002e00040058089002a122400882630aaa44dc28b88eb0cb64724ad88621096a000c20984be802b03440064011861e00142b78651001e001c00b800b0912098c2aa91370a66018447588ed002621d440b892b2556164418f92a7010e1a4c8d9400f800a00441bd801d2b2a003c35380451229003e00280230ade0074aca801300220dec0078489002a03f400f4023803a5654008837b000e030c002810906f61a9c48a8379056e0c342c0803c803b00441bd8ab300390046003800500161edc00b80110012122400e805307ba1ce45188089004300941b3853b05c21544616852311de23ac408887511ae1dd42c88733262a))) (q (ReplayFast.packedGroup 3 0x1e000819b260615bc4a5820f055a0d9a002c01300024c0c38e84890112005c29d86a7000a0e7416083530026122400093030e3a15bc207888710fa220c499881100721eacaca82b7000e155c29095f3261608d433c816100c63f7a003c001260615bc083918111b20d9a002c001260615bc2078887103a00c404081ad0a4225e42ab810706cd000eae88001801e001400b800b00020f84244800304f212bc02983c706ce281c0094003801600140078035000e005c044800300260ec429d800906f6245446d801902e605b415e802b014233ca004c005002e0224007800b0006004c1d8853b00020f842448d9b0052) (q (ReplayFast.packedGroup 2 0x4c400986a707ce001400384890e3a103c2a9888310fe0d9c49981070aae148436995f327f2111487240078002000c2a695ce800b0004ae880890002000c2a6813100260f1c240888311964c0c2b7848907c6154c1b381070009000e001932d0001001628785568007000c00280130002122400388311229) (ReplayFast.packedGroup 1 0x84bd0002020c0018001002e0ccc160400380022e5400080030a9a00146fd853a800b000c2a6808900024c0c2b787ab0336)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35039 : (runProg 6 (evenMask 217) (s35039,get4 s35039 0) p35039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h56 h84 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,Z7427,(R u1 Z3 1)⟩,⟨Z688,Z4550,Z688,Z688⟩,⟨Z1644,Z6034,Z1644,Z1644⟩,⟨(R u49 Z2597 49),Z6640,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3615,Z7567,(R (R Z164 u20 20) u36 36)⟩,⟨(R u79 Z793 79),Z4916,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6160,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u56 Z2880 56),(R Z6805 u88 88),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u79 Z343 79),Z3773,Z7831,(R u79 Z343 79)⟩,⟨(R u86 Z1119 86),Z5432,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2197,(R Z6288 u118 118),Z2197,Z2197⟩,⟨Z3091,Z7042,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z519 15),Z4052,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,Z5748,Z1404,Z1404⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6440,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3241 63),Z7241,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3460,(R Z7498 u88 88),(R u65 Z26 65)⟩,⟨Z717,Z4696,Z717,Z717⟩,⟨Z1782,Z6071,Z1782,Z1782⟩,⟨Z2647,(R Z6678 u108 108),Z2647,Z2647⟩⟩,⟨⟨Z194,Z3649,Z7636,Z194⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4975 u26 26) u90 90),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2024,Z6198,Z2024,Z2024⟩,⟨(R u113 Z2947 113),Z6832,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z376,Z3830,Z376,Z376⟩,⟨Z1171,(R (R Z5510 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2252,Z6338,Z2252,Z2252⟩,⟨(R Z3122 u108 108),Z7106,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z573,Z4146,Z573,Z573⟩,⟨Z1452,Z5890,Z1452,Z1452⟩,⟨Z2476,(R Z6486 u118 118),Z2476,Z2476⟩,⟨(R u127 Z3260 127),Z7287,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3505,(R Z7518 u88 88),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u79 Z744 79),Z4764,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1850 100),(R Z6096 u118 118),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2719 49),Z6706,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z244,Z3703,(R Z7678 u108 108),Z244⟩,⟨Z969,Z5053,Z969,Z969⟩,⟨(R u102 Z2071 102),Z6220,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u106 Z2997 106),(R Z6912 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z421 1),Z3874,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1273,(R (R Z5560 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2339,(R Z6378 u88 88),Z2339,Z2339⟩,⟨(R u127 Z3164 127),Z7157,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z602,(R (R Z4374 u26 26) u90 90),Z602,Z602⟩,⟨Z1496,Z5971,Z1496,Z1496⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6532,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3294 127),Z7331,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3559,(R (R Z7550 u88 88) u118 118),(R u1 Z103 1)⟩,⟨(R u15 Z761 15),Z4838,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1899 102),Z6123,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),Z6753,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3742,(R Z7723 u108 108),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1023,Z5178,Z1023,Z1023⟩,⟨Z2122,Z6246,Z2122,Z2122⟩,⟨(R u127 Z3049 127),Z6981,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z470,(R (R Z3994 u26 26) u90 90),Z470,Z470⟩,⟨Z1355,Z5604,Z1355,Z1355⟩,⟨(R u106 Z2375 106),(R Z6398 u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3199,(R Z7206 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4416 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1546 86),Z6008,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2543 49),Z6604,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,Z7392,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z7471,(R u1 Z8 1)⟩,⟨Z692,Z4634,Z692,Z692⟩,⟨Z1655,Z6039,Z1655,Z1655⟩,⟨(R u49 Z2609 49),(R Z6648 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3619,Z7577,(R u84 Z173 84)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4953,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,Z6172,Z1978,Z1978⟩,⟨Z2912,Z6817,Z2912,Z2912⟩⟩,⟨⟨Z353,Z3797,(R (R Z7846 u108 108) u118 118),Z353⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5450,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2209,(R Z6296 u88 88),Z2209,Z2209⟩,⟨Z3095,(R Z7068 u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z543 79),Z4072,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5827,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2401,Z6452,Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z7262,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R Z7503 u88 88),(R u65 Z32 65)⟩,⟨Z721,Z4718,Z721,Z721⟩,⟨(R (R Z1788 u33 33) u36 36),Z6080,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u100 Z2681 100),(R (R Z6682 u108 108) u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3665,(R Z7641 u118 118),(R u1 Z206 1)⟩,⟨Z934,Z5006,Z934,Z934⟩,⟨Z2029,Z6204,Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z6837 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z383,Z3845,Z383,Z383⟩,⟨(R Z1180 u88 88),(R (R Z5520 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6346,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3126 63),Z7111,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z578,Z4176,Z578,Z578⟩,⟨Z1464,(R Z5935 u108 108),Z1464,Z1464⟩,⟨Z2496,Z6492,Z2496,Z2496⟩,⟨(R u63 Z3265 63),(R Z7293 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R (R Z7534 u88 88) u108 108),(R u65 Z66 65)⟩,⟨(R u79 Z748 79),Z4811,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z6102,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R u113 Z2744 113),(R Z6711 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3718,(R Z7685 u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1004 84),(R (R Z5104 u26 26) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2099,(R Z6226 u118 118),Z2099,Z2099⟩,⟨(R u106 Z3008 106),(R Z6932 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1282 u90 90),(R (R Z5565 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2345,(R (R Z6383 u88 88) u108 108),Z2345,Z2345⟩,⟨Z3177,Z7169,Z3177,Z3177⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4380 u26 26) u90 90),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1503,Z5979,Z1503,Z1503⟩,⟨(R u113 Z2528 113),Z6580,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3316 u120 120),Z7340,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R (R Z7555 u88 88) u118 118),(R u65 Z117 65)⟩,⟨(R u15 Z765 15),Z4855,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1906 102),Z6136,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),Z6768,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3756,Z7727,(R u15 Z305 15)⟩,⟨(R Z1048 u22 22),Z5188,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2169 106),Z6262,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3057 127),(R Z7017 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4002,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1366,Z5652,Z1366,Z1366⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6404,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3216,(R (R Z7210 u88 88) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z648 79),Z4426,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6016,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6616,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3355,(R Z7399 u88 88),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3434,Z7483,(R (R u1 Z18 1) u33 33)⟩,⟨Z702,Z4646,Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6048 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6656 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3635,Z7615,(R u84 Z179 84)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4964,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2002,(R Z6180 u88 88),Z2002,Z2002⟩,⟨(R u49 Z2926 49),Z6822,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z360,Z3813,Z360,Z360⟩,⟨Z1130,Z5462,Z1130,Z1130⟩,⟨Z2214,Z6306,Z2214,Z2214⟩,⟨Z3106,(R Z7084 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z551 79),Z4100,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1428 84),Z5853,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6467,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z7274,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R Z7508 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z729 15),Z4736,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u100 Z1797 100),(R Z6084 u108 108),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u84 Z2688 84),(R Z6688 u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3680,Z7660,(R u65 Z225 65)⟩,⟨(R Z938 u20 20),Z5030,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u56 Z2040 56),Z6210,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2966,(R Z6867 u118 118),Z2966,Z2966⟩⟩,⟨⟨Z401,Z3858,Z401,Z401⟩,⟨(R u56 Z1192 56),(R (R Z5530 u26 26) u90 90),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2304,(R Z6354 u88 88),Z2304,Z2304⟩,⟨(R u63 Z3137 63),(R Z7116 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z583,(R (R Z4316 u26 26) u90 90),Z583,Z583⟩,⟨Z1470,Z5959,Z1470,Z1470⟩,⟨Z2504,(R Z6516 u108 108),Z2504,Z2504⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7311 u88 88),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3538,(R (R Z7541 u88 88) u108 108),Z88⟩,⟨(R u79 Z752 79),(R (R Z4815 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z6108,Z1871,Z1871⟩,⟨(R u56 Z2764 56),Z6724,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u86 Z281 86),Z3726,Z7702,(R u86 Z281 86)⟩,⟨(R u84 Z1011 84),(R (R Z5111 u26 26) u90 90),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z2108 u33 33) u42 42),Z6231,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u63 Z3023 63),(R (R Z6954 u88 88) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1287,(R (R Z5576 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2352,(R Z6388 u88 88),Z2352,Z2352⟩,⟨Z3186,(R Z7174 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4400 u26 26) u90 90),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u86 Z1528 86),Z5984,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2532 113),Z6588,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z7349,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R (R (R Z7559 u88 88) u108 108) u118 118),(R u65 Z128 65)⟩,⟨(R u79 Z785 79),Z4878,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1923,Z6148,Z1923,Z1923⟩,⟨(R u56 Z2863 56),(R Z6793 u88 88),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u15 Z317 15),Z3761,(R (R Z7789 u108 108) u118 118),(R u15 Z317 15)⟩,⟨(R u86 Z1057 86),(R (R Z5420 u26 26) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6272,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3068,(R Z7028 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u106 Z498 106),Z4020,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1388,Z5701,Z1388,Z1388⟩,⟨(R u102 Z2383 102),Z6424,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3226,(R Z7214 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z659 79),Z4462,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6023 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6623 u118 118),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3373,(R (R Z7406 u88 88) u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R Z7490 u88 88),(R u65 Z22 65)⟩,⟨Z711,Z4680,Z711,Z711⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6055,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u113 Z2634 113),(R Z6668 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3642,Z7631,(R u84 Z184 84)⟩,⟨Z864,(R (R Z4968 u26 26) u90 90),Z864,Z864⟩,⟨Z2015,Z6186,Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z6826,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z369,Z3823,Z369,Z369⟩,⟨Z1153,Z5497,Z1153,Z1153⟩,⟨(R Z2240 u108 108),(R Z6330 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3118 u108 108),(R Z7092 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z562,Z4120,Z562,Z562⟩,⟨Z1439,Z5864,Z1439,Z1439⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6476 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7283 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R Z7514 u88 88),(R u1 Z41 1)⟩,⟨(R u15 Z735 15),Z4747,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1801 100),Z6091,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2701 49),Z6700,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3688,(R Z7671 u118 118),(R u65 Z233 65)⟩,⟨(R u84 Z949 84),Z5046,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u100 Z2061 100),(R Z6215 u108 108),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6900,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R Z405 u88 88),Z3864,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1254,(R (R Z5537 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2316,(R Z6370 u88 88),Z2316,Z2316⟩,⟨(R u127 Z3153 127),Z7127,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z590,Z4364,Z590,Z590⟩,⟨Z1482,Z5964,Z1482,Z1482⟩,⟨(R u49 Z2511 49),Z6524,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R (R Z7318 u88 88) u118 118),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3543,(R Z7545 u88 88),(R u1 Z92 1)⟩,⟨(R u79 Z757 79),(R (R Z4822 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6116 u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6741,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3735,Z7715,(R u102 Z288 102)⟩,⟨(R (R u84 Z1018 84) u88 88),Z5137,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u106 Z2113 106),(R Z6238 u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3031 63),Z6975,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3978,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1345,(R (R Z5582 u26 26) u90 90),Z1345,Z1345⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6393 u88 88) u118 118),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3195,(R Z7197 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4406 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,Z5996,Z1536,Z1536⟩,⟨(R u113 Z2538 113),(R Z6596 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R Z7381 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3595,(R Z7563 u88 88),Z141⟩,⟨(R u79 Z789 79),Z4899,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1965 102),Z6155,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u56 Z2872 56),(R Z6799 u88 88),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u79 Z334 79),Z3765,Z7812,(R u79 Z334 79)⟩,⟨Z1075,(R (R Z5427 u26 26) u90 90),Z1075,Z1075⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6282,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3083,(R Z7034 u118 118),Z3083,Z3083⟩⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,⟨Z1393,Z5738,Z1393,Z1393⟩,⟨(R u106 Z2387 106),Z6434,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3233 63),Z7231,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z676,Z4522,Z676,Z676⟩,⟨Z1617,Z6028,Z1617,Z1617⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6634 u108 108),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3380,(R Z7410 u88 88),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,(R Z7429 u108 108),(R u1 Z4 1)⟩,⟨Z689,Z4626,Z689,Z689⟩,⟨Z1645,Z6035,Z1645,Z1645⟩,⟨(R u49 Z2598 49),Z6643,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3616,(R Z7573 u108 108),(R (R Z165 u20 20) u36 36)⟩,⟨(R u79 Z794 79),Z4917,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R Z6163 u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u56 Z2881 56),Z6806,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u79 Z344 79),Z3774,(R Z7832 u118 118),(R u79 Z344 79)⟩,⟨(R (R u86 Z1123 86) u88 88),Z5439,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2198,Z6290,Z2198,Z2198⟩,⟨Z3092,(R Z7048 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4065 u26 26) u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1413,Z5823,Z1413,Z1413⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6444 u118 118),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3242 63),(R Z7243 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,(R (R Z7499 u88 88) u118 118),(R u65 Z28 65)⟩,⟨Z718,Z4704,Z718,Z718⟩,⟨Z1783,Z6075,Z1783,Z1783⟩,⟨(R u56 Z2652 56),(R Z6679 u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u1 Z199 1),Z3651,Z7637,(R u1 Z199 1)⟩,⟨(R u86 (R u84 Z902 84) 86),(R (R Z4977 u26 26) u90 90),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z2025,Z6199,Z2025,Z2025⟩,⟨(R u113 Z2952 113),Z6833,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z377,Z3831,Z377,Z377⟩,⟨(R Z1176 u88 88),(R (R Z5515 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2261,Z6340,Z2261,Z2261⟩,⟨(R Z3123 u108 108),Z7107,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z574,Z4158,Z574,Z574⟩,⟨Z1454,Z5918,Z1454,Z1454⟩,⟨Z2477,(R Z6487 u118 118),Z2477,Z2477⟩,⟨(R u127 Z3261 127),(R Z7288 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R Z7519 u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z745 79),(R (R Z4799 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1851 100),Z6098,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2738 113),Z6707,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3704,(R Z7679 u108 108),Z247⟩,⟨(R u84 Z998 84),(R (R Z5088 u26 26) u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2083,Z6222,Z2083,Z2083⟩,⟨Z3002,(R Z6918 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z423 1),Z3875,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1274,(R (R Z5561 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2342,(R Z6380 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R Z7164 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z603,(R (R Z4376 u26 26) u90 90),Z603,Z603⟩,⟨Z1497,(R Z5974 u88 88),Z1497,Z1497⟩,⟨(R u113 Z2525 113),Z6575,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),Z7332,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3560,(R Z7551 u88 88),(R u1 Z104 1)⟩,⟨(R u15 Z762 15),Z4848,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1900 102),Z6124,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),(R Z6759 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3745,(R Z7724 u108 108),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1038,Z5179,Z1038,Z1038⟩,⟨Z2125,Z6248,Z2125,Z2125⟩,⟨(R u127 Z3050 127),Z6985,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z3996 u26 26) u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1356,Z5639,Z1356,Z1356⟩,⟨(R u102 Z2376 102),(R Z6399 u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3200,(R Z7207 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4417 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1549 u90 90),(R Z6010 u108 108),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6610 u108 108),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3351,(R Z7395 u118 118),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R Z7472 u118 118),(R u1 Z9 1)⟩,⟨Z693,Z4636,Z693,Z693⟩,⟨(R Z1656 u88 88),Z6040,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),Z6651,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3620,Z7584,(R u84 Z175 84)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4955,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,Z6174,Z1989,Z1989⟩,⟨(R u49 Z2914 49),Z6818,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z354,Z3799,(R Z7847 u108 108),Z354⟩,⟨(R (R u86 Z1127 86) u118 118),Z5453,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2210,Z6298,Z2210,Z2210⟩,⟨Z3096,Z7070,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z544 79),Z4078,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1425 84),Z5828,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6459,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7263 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z7505 u88 88),(R u65 Z34 65)⟩,⟨Z722,Z4720,Z722,Z722⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6081 u108 108),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u84 Z2682 84),(R (R Z6683 u108 108) u118 118),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z211 1),Z3666,Z7642,(R u1 Z211 1)⟩,⟨Z935,Z5007,Z935,Z935⟩,⟨Z2030,Z6206,Z2030,Z2030⟩,⟨(R u113 Z2958 113),Z6838,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z392,Z3847,Z392,Z392⟩,⟨Z1181,(R (R Z5521 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2295,Z6348,Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z7112,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,Z4184,Z579,Z579⟩,⟨Z1465,Z5942,Z1465,Z1465⟩,⟨(R Z2501 u108 108),Z6507,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 (R u56 Z3266 56) 63),(R Z7307 u88 88),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R Z7536 u88 88),(R u65 Z67 65)⟩,⟨(R u79 Z749 79),Z4812,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z6104,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u113 Z2745 113),(R Z6712 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3719,Z7686,(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z1005 84),(R (R Z5107 u26 26) u90 90),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z6227 u118 118),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R Z3013 u90 90),(R Z6947 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1283 u90 90),(R (R Z5572 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,(R (R Z6384 u88 88) u108 108),Z2347,Z2347⟩,⟨Z3182,(R Z7170 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4389 u26 26) u90 90),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1504,Z5980,Z1504,Z1504⟩,⟨(R u113 Z2529 113),(R Z6582 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z7341 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R Z7556 u88 88),(R u65 Z118 65)⟩,⟨(R u15 Z766 15),Z4857,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1907 102),Z6143,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2855 u120 120),(R Z6779 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u15 Z308 15),Z3758,(R Z7730 u118 118),(R u15 Z308 15)⟩,⟨(R u86 Z1051 86),Z5192,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2172 106),Z6264,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3061 127),Z7018,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4006,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1369,Z5661,Z1369,Z1369⟩,⟨(R u106 Z2380 106),Z6406,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3222,(R Z7211 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z656 79),Z4438,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6019,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6618,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,(R Z7400 u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R Z7484 u118 118),(R u65 Z19 65)⟩,⟨Z703,Z4674,Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6051,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6660,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3637,(R Z7624 u108 108),(R u84 Z181 84)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4965,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2004,Z6182,Z2004,Z2004⟩,⟨(R u49 Z2927 49),Z6823,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z364,Z3814,Z364,Z364⟩,⟨Z1135,Z5463,Z1135,Z1135⟩,⟨(R Z2236 u108 108),Z6316,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3110,(R Z7088 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z555 79),Z4104,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1429 84),Z5855,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6468,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z7275,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R Z7509 u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z730 15),(R (R Z4737 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1798 100),Z6087,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6692,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3683,(R Z7668 u108 108),(R u65 Z226 65)⟩,⟨(R Z940 u20 20),Z5031,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u56 Z2050 56),Z6211,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2976,(R Z6881 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R Z402 u88 88),Z3860,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u56 Z1202 56),(R (R Z5531 u26 26) u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2312,(R Z6356 u88 88),Z2312,Z2312⟩,⟨(R u63 Z3140 63),(R Z7123 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z585,Z4328,Z585,Z585⟩,⟨Z1471,Z5960,Z1471,Z1471⟩,⟨(R Z2505 u108 108),Z6518,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3270 63),(R Z7313 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3539,(R Z7542 u88 88),(R u1 Z89 1)⟩,⟨(R u79 Z753 79),(R (R Z4818 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,Z6110,Z1885,Z1885⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6734 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3729,(R Z7703 u118 118),(R u102 Z282 102)⟩,⟨(R u84 Z1012 84),(R (R Z5113 u26 26) u90 90),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2109 u33 33),Z6232,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u63 Z3024 63),(R Z6955 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R (R Z5577 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2358,(R Z6390 u88 88),Z2358,Z2358⟩,⟨Z3188,Z7185,Z3188,Z3188⟩⟩,⟨⟨Z618,(R (R Z4402 u26 26) u90 90),Z618,Z618⟩,⟨Z1530,Z5986,Z1530,Z1530⟩,⟨(R u113 Z2534 113),Z6591,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,Z7350,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,(R (R Z7560 u88 88) u108 108),(R u65 Z129 65)⟩,⟨(R u79 Z786 79),Z4889,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1952 102),(R Z6150 u108 108),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u56 Z2866 56),(R Z6794 u88 88),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u15 Z320 15),Z3762,(R Z7796 u118 118),(R u15 Z320 15)⟩,⟨(R u86 Z1058 86),(R (R Z5423 u26 26) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6276 u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3071,(R (R Z7029 u108 108) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z500 106),Z4028,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1389,Z5704,Z1389,Z1389⟩,⟨Z2384,Z6428,Z2384,Z2384⟩,⟨(R Z3227 u118 118),(R Z7222 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),Z4464,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6024 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6624 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,(R Z7407 u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R Z7494 u88 88),(R u65 Z23 65)⟩,⟨Z714,Z4686,Z714,Z714⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),Z6056,(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42)⟩,⟨(R u113 Z2635 113),Z6672,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3644,(R Z7632 u118 118),(R u100 Z185 100)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4971 u26 26) u90 90),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2016,Z6187,Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R Z6827 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z372,Z3826,Z372,Z372⟩,⟨Z1154,Z5502,Z1154,Z1154⟩,⟨Z2241,(R Z6332 u108 108),Z2241,Z2241⟩,⟨Z3119,(R (R Z7093 u88 88) u118 118),Z3119,Z3119⟩⟩,⟨⟨Z565,(R (R Z4133 u26 26) u90 90),Z565,Z565⟩,⟨(R u84 Z1440 84),Z5868,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2454,Z6480,Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z7284 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3500,(R Z7515 u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u15 Z741 15),Z4749,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1810,Z6092,Z1810,Z1810⟩,⟨(R u49 Z2705 49),(R Z6702 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,Z7672,(R u65 Z237 65)⟩,⟨(R u84 Z950 84),Z5047,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2065,(R Z6216 u108 108),Z2065,Z2065⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6903 u88 88),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨(R Z1256 u26 26),(R (R Z5538 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2318,(R Z6372 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z7153 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z593,(R (R Z4369 u26 26) u90 90),Z593,Z593⟩,⟨Z1492,Z5966,Z1492,Z1492⟩,⟨(R u49 Z2514 49),(R Z6526 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),(R Z7319 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,(R (R Z7547 u88 88) u108 108),(R u1 Z100 1)⟩,⟨Z758,(R (R Z4824 u26 26) u90 90),Z758,Z758⟩,⟨(R (R Z1894 u33 33) u38 38),Z6119,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u63 (R u56 Z2815 56) 63),Z6747,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3737,(R Z7716 u118 118),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R u84 Z1019 84) u88 88),Z5144,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u106 Z2115 106),(R Z6240 u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3036 63),(R Z6977 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z455,Z3980,Z455,Z455⟩,⟨Z1349,(R (R Z5583 u26 26) u90 90),Z1349,Z1349⟩,⟨(R Z2371 u42 42),(R (R Z6394 u88 88) u118 118),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3196,(R Z7202 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4408 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1540 86),Z5999,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2540 113),Z6599,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R Z7388 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z146,Z3596,(R (R Z7564 u88 88) u118 118),Z146⟩,⟨(R u79 Z790 79),(R (R Z4907 u26 26) u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z6156,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R u56 Z2874 56),(R (R Z6801 u88 88) u108 108),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u79 Z335 79),Z3767,(R Z7824 u108 108),(R u79 Z335 79)⟩,⟨(R u86 Z1107 86),(R (R Z5429 u26 26) u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2189,Z6283,Z2189,Z2189⟩,⟨Z3085,Z7035,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z513 15),Z4044,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1394,Z5739,Z1394,Z1394⟩,⟨(R u102 Z2388 102),Z6436,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3234 63),(R Z7233 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z677,Z4530,Z677,Z677⟩,⟨Z1629,Z6030,Z1629,Z1629⟩,⟨Z2594,(R Z6635 u108 108),Z2594,Z2594⟩,⟨Z3392,Z7420,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,Z7431,(R u1 Z5 1)⟩,⟨Z690,Z4628,Z690,Z690⟩,⟨(R Z1653 u88 88),Z6036,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2607 49),Z6644,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3617,Z7575,(R (R Z166 u20 20) u36 36)⟩,⟨Z810,Z4920,Z810,Z810⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),(R Z6164 u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u56 Z2883 56),Z6807,(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨(R u79 Z346 79),Z3793,(R Z7843 u108 108),(R u79 Z346 79)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z5442,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2203,Z6292,Z2203,Z2203⟩,⟨Z3093,Z7052,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4066 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5824,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u106 Z2393 106),Z6448,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3244 63),Z7245,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R Z7500 u88 88),(R u65 Z29 65)⟩,⟨Z719,Z4714,Z719,Z719⟩,⟨(R (R Z1786 u33 33) u36 36),Z6076,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u56 Z2658 56),(R Z6680 u108 108),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u1 Z200 1),Z3661,(R Z7638 u108 108),(R u1 Z200 1)⟩,⟨(R u86 (R u84 Z903 84) 86),(R (R Z4978 u26 26) u90 90),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z2027,Z6200,Z2027,Z2027⟩,⟨(R u113 Z2953 113),(R Z6834 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z378,Z3832,Z378,Z378⟩,⟨(R Z1177 u88 88),(R (R Z5517 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6342 u118 118),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3124,Z7109,Z3124,Z3124⟩⟩,⟨⟨Z576,Z4168,Z576,Z576⟩,⟨Z1455,Z5926,Z1455,Z1455⟩,⟨Z2478,(R Z6488 u118 118),Z2478,Z2478⟩,⟨(R u127 Z3263 127),(R Z7290 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R (R Z7520 u88 88) u118 118),(R u65 Z63 65)⟩,⟨(R u79 Z746 79),Z4800,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1854 100),Z6099,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2739 113),Z6708,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z249,Z3706,(R (R Z7680 u108 108) u118 118),Z249⟩,⟨(R u84 Z999 84),(R (R Z5102 u26 26) u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2095,Z6223,Z2095,Z2095⟩,⟨(R u106 Z3003 106),Z6920,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z424 1),Z3878,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1277,(R (R Z5562 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2343,(R (R Z6381 u88 88) u108 108),Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z605,(R (R Z4377 u26 26) u90 90),Z605,Z605⟩,⟨Z1499,(R Z5975 u88 88),Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z6576,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),Z7336,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3561,(R (R Z7552 u88 88) u108 108),(R u65 Z115 65)⟩,⟨(R u15 Z763 15),Z4851,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1901 102),Z6126,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),(R Z6765 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z3746,(R (R Z7725 u108 108) u118 118),Z300⟩,⟨(R Z1045 u22 22),Z5182,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2135,Z6250,Z2135,Z2135⟩,⟨(R u127 Z3051 127),(R Z6987 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3998,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1361,Z5643,Z1361,Z1361⟩,⟨Z2377,(R Z6400 u88 88),Z2377,Z2377⟩,⟨Z3201,(R Z7208 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4418 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1553,(R Z6012 u108 108),Z1553,Z1553⟩,⟨(R u49 Z2545 49),(R Z6612 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R Z7397 u118 118),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,Z7476,(R u1 Z12 1)⟩,⟨Z694,Z4642,Z694,Z694⟩,⟨(R Z1657 u88 88),Z6042,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2621 113),Z6652,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3632,Z7585,(R u100 Z176 100)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4960,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,Z6176,Z1990,Z1990⟩,⟨(R u49 Z2920 49),Z6820,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z356,Z3810,(R (R Z7848 u108 108) u118 118),Z356⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z5458,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2211,Z6302,Z2211,Z2211⟩,⟨Z3097,Z7081,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z545 79),Z4092,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1426,Z5830,Z1426,Z1426⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6460,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7267 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R Z7506 u88 88),Z35⟩,⟨Z723,Z4732,Z723,Z723⟩,⟨(R Z1791 u33 33),(R Z6082 u108 108),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u100 (R u84 Z2683 84) 100),(R (R Z6684 u108 108) u118 118),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3668,Z7657,(R u1 Z213 1)⟩,⟨Z936,Z5008,Z936,Z936⟩,⟨(R u56 Z2038 56),Z6207,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2961,(R Z6864 u108 108),Z2961,Z2961⟩⟩,⟨⟨Z394,Z3848,Z394,Z394⟩,⟨Z1190,(R (R Z5527 u26 26) u90 90),Z1190,Z1190⟩,⟨Z2300,(R Z6350 u88 88),Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z7114,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z580,(R (R Z4313 u26 26) u90 90),Z580,Z580⟩,⟨Z1466,Z5954,Z1466,Z1466⟩,⟨(R Z2502 u108 108),Z6510,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3267 63),(R Z7308 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,(R (R Z7537 u88 88) u118 118),(R u65 Z69 65)⟩,⟨(R u79 Z750 79),(R (R Z4813 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z6106,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R Z2750 u118 118),Z6714,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3722,(R Z7687 u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨(R u84 Z1006 84),(R (R Z5109 u26 26) u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z6228 u118 118),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨Z3018,(R Z6948 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1285 u90 90),(R (R Z5573 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,(R Z6386 u88 88),Z2348,Z2348⟩,⟨Z3184,Z7171,Z3184,Z3184⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4390 u26 26) u90 90),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1510,Z5981,Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R Z6583 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z7344,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R (R Z7557 u88 88) u108 108),(R u65 Z126 65)⟩,⟨(R u15 Z767 15),Z4858,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,Z6144,Z1911,Z1911⟩,⟨(R u56 Z2860 56),Z6781,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u15 Z309 15),Z3759,Z7731,(R u15 Z309 15)⟩,⟨(R u86 Z1052 86),(R (R Z5418 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2181 106),Z6267,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3062 127),Z7019,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4008,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1375,Z5662,Z1375,Z1375⟩,⟨(R u106 Z2381 106),Z6416,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3224 u118 118),(R Z7212 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4446,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6020,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6619,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3359,(R Z7404 u88 88),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R Z7486 u118 118),(R u65 Z20 65)⟩,⟨Z705,Z4676,Z705,Z705⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z6052,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2632 113),Z6663,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3639,Z7627,(R u100 Z182 100)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4966 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2007,Z6183,Z2007,Z2007⟩,⟨(R u49 Z2929 49),(R Z6824 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z365,Z3816,Z365,Z365⟩,⟨Z1141,Z5482,Z1141,Z1141⟩,⟨(R Z2237 u108 108),Z6324,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3112,(R (R Z7090 u88 88) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z556 79),Z4108,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1437 84),Z5856,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6472,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7276 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3495,(R (R Z7510 u88 88) u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u15 Z731 15),Z4740,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1799 100),Z6088,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R Z6695 u118 118),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,Z7669,(R u65 Z227 65)⟩,⟨(R Z941 u20 20),Z5042,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6212,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R Z2986 u42 42),(R Z6887 u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z403 u88 88),Z3861,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1235,(R (R Z5534 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2313,(R Z6358 u88 88),Z2313,Z2313⟩,⟨(R u127 Z3151 127),Z7125,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z586,Z4340,Z586,Z586⟩,⟨Z1473,Z5962,Z1473,Z1473⟩,⟨(R u49 Z2509 49),Z6520,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),(R (R Z7315 u88 88) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,(R Z7543 u88 88),(R u1 Z90 1)⟩,⟨(R u79 Z754 79),(R (R Z4820 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1886,Z6112,Z1886,Z1886⟩,⟨Z2806,Z6736,Z2806,Z2806⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3732,Z7709,(R u102 (R u86 Z283 86) 102)⟩,⟨(R u84 Z1016 84),(R (R Z5114 u26 26) u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u106 Z2110 106),Z6234,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3025 63),(R (R Z6957 u88 88) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3886,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R (R Z5579 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2364,(R Z6391 u88 88),Z2364,Z2364⟩,⟨Z3191,(R Z7186 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4404 u26 26) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1534 86),Z5987,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2535 113),Z6592,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3322,(R Z7351 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R Z7561 u88 88),(R u65 Z130 65)⟩,⟨(R u79 Z787 79),Z4890,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1954 102),(R Z6151 u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u56 Z2870 56),(R Z6795 u88 88),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u79 Z328 79),Z3763,(R Z7809 u108 108),(R u79 Z328 79)⟩,⟨(R u86 Z1059 86),(R (R Z5425 u26 26) u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6278,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3079,(R Z7030 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u106 Z503 106),Z4032,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1390,Z5726,Z1390,Z1390⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6430 u108 108),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R Z3228 u118 118),Z7226,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z669,Z4482,Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6026,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2571 113),Z6631,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3376,(R Z7408 u88 88),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R Z7495 u88 88),(R u65 Z24 65)⟩,⟨Z715,Z4688,Z715,Z715⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z6067,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨(R u113 Z2636 113),(R Z6674 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3645,Z7634,(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4973 u26 26) u90 90),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2019,Z6188,Z2019,Z2019⟩,⟨(R u113 Z2943 113),Z6828,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z374,Z3828,Z374,Z374⟩,⟨Z1167,Z5504,Z1167,Z1167⟩,⟨Z2248,Z6334,Z2248,Z2248⟩,⟨(R Z3120 u108 108),(R Z7094 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z567,(R (R Z4134 u26 26) u90 90),Z567,Z567⟩,⟨(R Z1443 u90 90),Z5871,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2465,Z6483,Z2465,Z2465⟩,⟨(R u127 Z3258 127),(R (R Z7285 u108 108) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R Z7516 u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z742 79),(R (R Z4754 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1811,(R Z6094 u118 118),Z1811,Z1811⟩,⟨(R u49 Z2706 49),(R Z6703 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3699,Z7675,(R u65 Z238 65)⟩,⟨(R u84 Z951 84),Z5049,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6218,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z2992,Z6905,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1259 u26 26),(R (R Z5540 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2319,(R Z6375 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z7155,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z594,(R (R Z4370 u26 26) u90 90),Z594,Z594⟩,⟨Z1494,Z5967,Z1494,Z1494⟩,⟨(R u49 Z2515 49),(R Z6528 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z7329,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3555,(R Z7548 u88 88),(R u1 Z101 1)⟩,⟨(R u15 Z759 15),(R (R Z4825 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6120,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u63 Z2823 63),(R Z6750 u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3739,Z7719,(R u86 Z290 86)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5166,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u106 Z2116 106),Z6242,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3037 63),Z6979,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z3992,Z459,Z459⟩,⟨Z1350,(R (R Z5586 u26 26) u90 90),Z1350,Z1350⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6395 u88 88) u118 118),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3197,(R Z7203 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4413 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1541 86),Z6003,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2541,Z6600,Z2541,Z2541⟩,⟨Z3326,(R Z7389 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z152,Z3613,(R Z7565 u88 88),Z152⟩,⟨(R u79 Z791 79),Z4910,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6158,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u56 Z2875 56),(R Z6802 u88 88),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u79 Z340 79),Z3769,(R (R Z7825 u108 108) u118 118),(R u79 Z340 79)⟩,⟨(R u86 Z1108 86),(R (R Z5430 u26 26) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2191,Z6284,Z2191,Z2191⟩,⟨Z3086,(R Z7036 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z517 15),Z4046,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1400,Z5741,Z1400,Z1400⟩,⟨(R u102 Z2389 102),Z6438,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3235 63),Z7235,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z680,Z4538,Z680,Z680⟩,⟨Z1630,Z6031,Z1630,Z1630⟩,⟨(R u49 Z2595 49),(R Z6636 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3394,Z7422,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,Z7441,(R u1 Z6 1)⟩,⟨Z691,Z4630,Z691,Z691⟩,⟨(R Z1654 u88 88),Z6038,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2608 49),(R Z6647 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3618,(R Z7576 u118 118),(R (R Z167 u20 20) u36 36)⟩,⟨Z811,(R (R Z4952 u26 26) u90 90),Z811,Z811⟩,⟨Z1977,Z6170,Z1977,Z1977⟩,⟨(R u56 Z2884 56),(R Z6816 u118 118),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z349,Z3794,(R (R Z7844 u108 108) u118 118),Z349⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5449,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2204,(R Z6294 u88 88),Z2204,Z2204⟩,⟨Z3094,Z7057,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4068 u26 26) u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5826,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u102 Z2394 102),Z6450,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3247 63),(R Z7260 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z7501 u88 88),(R u65 Z31 65)⟩,⟨Z720,Z4716,Z720,Z720⟩,⟨(R (R Z1787 u33 33) u36 36),Z6079,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6681 u108 108) u118 118),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3663,Z7640,(R u1 Z201 1)⟩,⟨Z917,Z5004,Z917,Z917⟩,⟨Z2028,Z6202,Z2028,Z2028⟩,⟨(R u113 Z2955 113),Z6836,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z379,Z3842,Z379,Z379⟩,⟨(R Z1179 u88 88),(R (R Z5519 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6344 u118 118),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3125 63),Z7110,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z577,Z4174,Z577,Z577⟩,⟨Z1456,(R Z5934 u108 108),Z1456,Z1456⟩,⟨Z2479,Z6490,Z2479,Z2479⟩,⟨Z3264,(R Z7292 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3521,(R Z7521 u88 88),(R u65 Z64 65)⟩,⟨(R u79 Z747 79),Z4807,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1863 100),Z6100,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2743 113),(R Z6710 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z3716,(R Z7683 u118 118),Z258⟩,⟨(R u84 Z1000 84),(R (R Z5103 u26 26) u90 90),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2096,Z6224,Z2096,Z2096⟩,⟨(R u106 Z3005 106),Z6925,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1280,(R (R Z5564 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2344,(R (R Z6382 u88 88) u108 108),Z2344,Z2344⟩,⟨Z3175,(R Z7168 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z612,(R (R Z4378 u26 26) u90 90),Z612,Z612⟩,⟨Z1500,(R Z5976 u88 88),Z1500,Z1500⟩,⟨(R u113 Z2527 113),Z6579,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),(R Z7338 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R Z7553 u88 88),(R u65 Z116 65)⟩,⟨(R u15 Z764 15),Z4853,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1905 102),Z6135,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),Z6767,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3749,(R Z7726 u108 108),(R u15 Z302 15)⟩,⟨(R Z1046 u22 22),Z5185,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2168 106),Z6260,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3056 127),Z6989,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4000,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1364,Z5649,Z1364,Z1364⟩,⟨Z2378,Z6402,Z2378,Z2378⟩,⟨Z3210,(R Z7209 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4420 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6015,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6615,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,(R Z7398 u88 88),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3432,(R Z7480 u108 108),(R u1 Z13 1)⟩,⟨Z695,Z4644,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6046 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6654 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3633,Z7587,(R u100 (R u84 Z177 84) 100)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4962,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2001,(R Z6178 u88 88),Z2001,Z2001⟩,⟨(R u49 Z2921 49),Z6821,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z359,Z3811,(R Z7852 u118 118),Z359⟩,⟨Z1129,Z5460,Z1129,Z1129⟩,⟨Z2212,Z6304,Z2212,Z2212⟩,⟨Z3101,(R Z7083 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z550 79),Z4098,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1427,Z5831,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6464,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7273 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R (R Z7507 u88 88) u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z728 15),Z4733,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1796 100),(R Z6083 u108 108),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2687 100),(R Z6686 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3670,(R Z7658 u118 118),(R u65 Z221 65)⟩,⟨Z937,Z5010,Z937,Z937⟩,⟨Z2039,Z6208,Z2039,Z2039⟩,⟨Z2965,Z6866,Z2965,Z2965⟩⟩,⟨⟨(R Z400 u88 88),Z3854,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u56 Z1191 56),(R (R Z5528 u26 26) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2303,(R Z6352 u88 88),Z2303,Z2303⟩,⟨(R u63 Z3136 63),Z7115,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z581,(R (R Z4314 u26 26) u90 90),Z581,Z581⟩,⟨Z1468,Z5955,Z1468,Z1468⟩,⟨(R Z2503 u108 108),(R Z6514 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3268 63),(R Z7309 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3536,(R Z7539 u88 88),(R Z87 u98 98)⟩,⟨(R u79 Z751 79),(R (R Z4814 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),Z6107,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R u56 Z2755 56),Z6719,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3725,Z7701,(R (R Z273 u22 22) u38 38)⟩,⟨(R u84 Z1010 84),(R (R Z5110 u26 26) u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2107 u33 33) u42 42),Z6230,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u63 Z3019 63),(R Z6952 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1286 u90 90),(R (R Z5575 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2351,(R Z6387 u88 88),Z2351,Z2351⟩,⟨Z3185,(R Z7172 u118 118),Z3185,Z3185⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4392 u26 26) u90 90),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1516,Z5983,Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R Z6584 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z7346,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,(R (R Z7558 u88 88) u108 108),(R u65 Z127 65)⟩,⟨(R u15 Z768 15),Z4877,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1912,Z6147,Z1912,Z1912⟩,⟨(R u56 Z2862 56),(R Z6791 u118 118),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u15 Z314 15),Z3760,(R Z7788 u108 108),(R u15 Z314 15)⟩,⟨(R u86 Z1053 86),(R (R Z5419 u26 26) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6268,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3063 127),(R Z7020 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4018,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1376,Z5700,Z1376,Z1376⟩,⟨(R u102 Z2382 102),Z6423,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3225 u118 118),(R (R Z7213 u88 88) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),Z4456,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6022 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6620,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3372,(R Z7405 u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R Z7489 u88 88),(R u65 Z21 65)⟩,⟨Z709,Z4678,Z709,Z709⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),Z6054,(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2633 113),Z6664,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3641,(R Z7630 u118 118),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4967 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2010,Z6184,Z2010,Z2010⟩,⟨(R u49 Z2930 49),Z6825,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z366,Z3817,Z366,Z366⟩,⟨Z1151,Z5495,Z1151,Z1151⟩,⟨(R Z2238 u108 108),Z6326,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3115,(R Z7091 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z557 79),Z4116,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1438 84),Z5859,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6474 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7278 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R Z7511 u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z734 15),Z4745,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1800 100),Z6090,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2700,(R Z6696 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z3686,Z7670,(R u65 Z232 65)⟩,⟨(R u84 Z948 84),Z5043,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z2058 102),(R Z6214 u108 108),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2987 u26 26),Z6889,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z404 u88 88),Z3863,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1248,(R (R Z5536 u26 26) u90 90),Z1248,Z1248⟩,⟨Z2315,(R Z6360 u88 88),Z2315,Z2315⟩,⟨(R u127 Z3152 127),(R Z7126 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z588,Z4356,Z588,Z588⟩,⟨Z1478,Z5963,Z1478,Z1478⟩,⟨(R u49 Z2510 49),Z6522,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7316 u88 88),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,(R (R Z7544 u88 88) u118 118),(R u1 Z91 1)⟩,⟨(R u79 Z755 79),(R (R Z4821 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6114 u88 88),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6737,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3733,Z7714,(R u86 Z287 86)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5123,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u106 Z2112 106),Z6236,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3030 63),Z6970,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3976,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,(R (R Z5580 u26 26) u90 90),Z1344,Z1344⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6392 u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3194,Z7194,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4405 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u86 Z1535 86),Z5995,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2537 113),(R Z6595 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3323,Z7380,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3591,(R (R Z7562 u88 88) u118 118),Z139⟩,⟨(R u79 Z788 79),Z4892,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1959 102),(R Z6152 u108 108),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u56 Z2871 56),(R Z6798 u88 88),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u79 Z331 79),Z3764,(R (R Z7810 u108 108) u118 118),(R u79 Z331 79)⟩,⟨Z1063,(R (R Z5426 u26 26) u90 90),Z1063,Z1063⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6280,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3080,Z7031,Z3080,Z3080⟩⟩,⟨⟨(R Z506 u90 90),Z4034,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1392,Z5727,Z1392,Z1392⟩,⟨(R u106 Z2386 106),(R Z6432 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3229 u118 118),Z7229,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z671,Z4512,Z671,Z671⟩,⟨Z1606,Z6027,Z1606,Z1606⟩,⟨(R u113 Z2576 113),Z6632,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3378,(R (R Z7409 u88 88) u118 118),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R Z7497 u88 88),(R u65 Z25 65)⟩,⟨Z716,Z4694,Z716,Z716⟩,⟨Z1765,Z6068,Z1765,Z1765⟩,⟨Z2645,(R Z6676 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3647,Z7635,(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4974 u26 26) u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2022,Z6190,Z2022,Z2022⟩,⟨(R u113 Z2946 113),Z6830,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z375,Z3829,Z375,Z375⟩,⟨Z1168,(R (R Z5509 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2249,Z6336,Z2249,Z2249⟩,⟨(R Z3121 u108 108),Z7095,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z569,(R (R Z4136 u26 26) u90 90),Z569,Z569⟩,⟨Z1447,Z5886,Z1447,Z1447⟩,⟨Z2475,Z6484,Z2475,Z2475⟩,⟨(R u127 Z3259 127),(R Z7286 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3503,(R (R Z7517 u88 88) u108 108),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u79 Z743 79),Z4757,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,(R Z6095 u118 118),Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R Z6704 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3701,(R Z7676 u118 118),(R u65 Z239 65)⟩,⟨(R u84 Z952 84),Z5050,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6219,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u106 Z2994 106),Z6910,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z415 1),Z3873,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1260 u26 26),(R (R Z5541 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2326,(R Z6376 u88 88),Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R Z7156 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z599,(R (R Z4372 u26 26) u90 90),Z599,Z599⟩,⟨Z1495,Z5968,Z1495,Z1495⟩,⟨(R u49 Z2518 49),Z6530,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R Z7330 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3557,(R Z7549 u88 88),(R u1 Z102 1)⟩,⟨(R u15 Z760 15),Z4827,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1897 u33 33),Z6122,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2826 63),Z6752,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3741,Z7720,(R u102 Z291 102)⟩,⟨(R (R u84 Z1022 84) u88 88),Z5167,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u106 Z2119 106),Z6244,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3045 127),(R Z6980 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z460,(R (R Z3993 u26 26) u90 90),Z460,Z460⟩,⟨Z1351,Z5602,Z1351,Z1351⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6396 u88 88) u118 118),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3198,(R Z7204 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4414 u26 26) u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1542,Z6007,Z1542,Z1542⟩,⟨(R u49 Z2542 49),Z6603,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R (R Z7390 u108 108) u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3614,(R (R Z7566 u88 88) u118 118),(R Z163 u36 36)⟩,⟨(R u79 Z792 79),Z4915,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6159,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u56 Z2878 56),(R (R Z6804 u88 88) u118 118),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u79 Z341 79),Z3771,(R Z7830 u118 118),(R u79 Z341 79)⟩,⟨(R u86 Z1110 86),Z5431,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2192,(R Z6286 u118 118),Z2192,Z2192⟩,⟨Z3087,Z7041,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z518 15),Z4048,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1401,Z5746,Z1401,Z1401⟩,⟨Z2390,Z6439,Z2390,Z2390⟩,⟨(R u63 Z3239 63),(R Z7236 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z682,Z4546,Z682,Z682⟩,⟨Z1631,Z6032,Z1631,Z1631⟩,⟨(R u49 Z2596 49),Z6639,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,Z7423,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35039 ok35039)
