import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s18443 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100062001020968) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 630578717038575624) (lf 100617059360903) (lf 100617059360903)) (lf 12839492374438441861148) (lf 3522847)) (node (node (lf 11476770955) (lf 927841585239539766) (lf 11476770955) (lf 11476770955)) (node (lf 135801968418983) (lf 828739301008506892) (lf 135801968418983) (lf 135801968418983)) (lf 16644882660) (lf 3359067)) (node (node (lf 46731190542357) (lf 1098953083654496264) (lf 46731190542357) (lf 46731190542357)) (node (lf 2105537) (lf 972885281584218132) (lf 2105537) (lf 2105537)) (lf 16712114419) (lf 119857706909780)) (node (node (lf 121506840682645) (lf 1098971775352168490) (lf 121506840682645) (lf 121506840682645)) (node (lf 102158438020456222074355730) (lf 972885283060613162) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1056887) (lf 864774697781821464))) (node (node (node (lf 2483101701) (lf 119853210615848) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 828737101985251336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 12987084341976450695200) (lf 3408175)) (node (node (lf 10537246859) (lf 105559559405632) (lf 10537246859) (lf 10537246859)) (node (lf 11511308769138242289688) (lf 9002812825677532119052) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 62129722712109) (lf 3342691)) (node (node (lf 5838921751) (lf 1098955282677751820) (lf 5838921751) (lf 5838921751)) (node (lf 1035945575865442498) (lf 765703198936973348) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16577781943) (lf 79170474704912)) (node (node (lf 86441664369572614215221262) (lf 891820484734795844) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 64327135043605) (lf 9002956961756329164850) (lf 64327135043605) (lf 64327135043605)) (lf 2023647) (lf 85769423487004))) (node (node (node (lf 2617319431) (lf 927847081589604396) (lf 2617319431) (lf 2617319431)) (node (lf 16040452263) (lf 6789203534629336137736) (lf 16040452263) (lf 16040452263)) (lf 1892547) (lf 3506497)) (node (node (lf 13892706439) (lf 117654187327572) (lf 13892706439) (lf 13892706439)) (node (lf 12550758555) (lf 1062968268711362572) (lf 12550758555) (lf 12550758555)) (lf 16040943823) (lf 3252619)) (node (node (lf 119307280507029) (lf 1062930883168428052) (lf 119307280507029) (lf 119307280507029)) (node (lf 14698504331) (lf 1062950674377408548) (lf 14698504331) (lf 14698504331)) (lf 141303956054201) (lf 7084252369413516525592)) (node (node (lf 2214830105) (lf 118760544133190) (lf 2214830105) (lf 2214830105)) (node (lf 16644776088) (lf 990910677626093624) (lf 16644776088) (lf 16644776088)) (lf 17249018049) (lf 837755298235498524))) (node (node (node (lf 1677860873) (lf 119853210615852) (lf 1677860873) (lf 1677860873)) (node (lf 12282388627) (lf 972892977360420872) (lf 12282388627) (lf 12282388627)) (lf 15906676933) (lf 3162443)) (node (node (lf 1319057) (lf 630578720997998600) (lf 1319057) (lf 1319057)) (node (lf 532543) (lf 7231889370199221420052) (lf 532543) (lf 532543)) (lf 16846332147) (lf 107212584943640)) (node (node (lf 10537361547) (lf 129749620613156) (lf 10537361547) (lf 10537361547)) (node (lf 61028197556295) (lf 1099008059235991588) (lf 61028197556295) (lf 61028197556295)) (lf 68727329366109) (lf 864774695634173976)) (node (node (lf 303139) (lf 1004423677276291154) (lf 303139) (lf 303139)) (node (lf 9224371956933029675162) (lf 8707854102468317904964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457297) (lf 85769423945756)))) (node (node (node (node (lf 1106053) (lf 102262098051112) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 7231754255613330292744) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16980353181) (lf 3309861)) (node (node (lf 13624369291) (lf 1135007169977778230) (lf 13624369291) (lf 13624369291)) (node (lf 9076653868811560468630) (lf 118756651335692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315742795) (lf 3293533)) (node (node (lf 10182981046451145187332) (lf 765688908842614796) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 680003) (lf 8117459186528457113620) (lf 680003) (lf 680003)) (lf 1135043461982863588) (lf 684626311150501904)) (node (node (lf 14832345237) (lf 122610043469874) (lf 14832345237) (lf 14832345237)) (node (lf 1089988771729391762) (lf 8707755008982864412714) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1007711) (lf 927825091759816728))) (node (node (node (lf 4630618117) (lf 138546787516456) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 1062924286098178056) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 876645) (lf 3359031)) (node (node (lf 702640716170477700) (lf 981890278326222912) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 136901614297241) (lf 7748515293456293724172) (lf 136901614297241) (lf 136901614297241)) (lf 13429788193594314407980) (lf 3309933)) (node (node (lf 14429659287) (lf 765693306889125908) (lf 14429659287) (lf 14429659287)) (node (lf 8486466157489704943750) (lf 1062940778772611108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13872528070710259515448) (lf 927820694518611984)) (node (node (lf 1564833) (lf 1004418178778546244) (lf 1564833) (lf 1564833)) (node (lf 135804250415315) (lf 7453367412465659838520) (lf 135804250415315) (lf 135804250415315)) (lf 8658067577) (lf 837755296490553372))) (node (node (node (lf 10134560903) (lf 105560632983596) (lf 10134560903) (lf 10134560903)) (node (lf 12953444497) (lf 7748461248061741924360) (lf 12953444497) (lf 12953444497)) (lf 8929278100447367282850) (lf 3227973)) (node (node (lf 1224988445433233416) (lf 1135026961187029076) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 138001260044443) (lf 9003074034455920082956) (lf 138001260044443) (lf 138001260044443)) (lf 16040714415) (lf 3506553)) (node (node (lf 119307280490633) (lf 91265840758820) (lf 119307280490633) (lf 119307280490633)) (node (lf 1941707) (lf 990899676335603748) (lf 1941707) (lf 1941707)) (lf 8389615707) (lf 9297861658262689251352)) (node (node (lf 2214797329) (lf 1062958370959122502) (lf 2214797329) (lf 2214797329)) (node (lf 51133398212635) (lf 9003002001051137835064) (lf 51133398212635) (lf 51133398212635)) (lf 3219847) (lf 864776897878818844))) (node (node (node (lf 684626317392527492) (lf 136347495825452) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1466517) (lf 1062968268442927112) (lf 1466517) (lf 1466517)) (lf 1958119) (lf 3342667)) (node (node (lf 5570453523) (lf 1004393985495842824) (lf 5570453523) (lf 5570453523)) (node (lf 1581247) (lf 7748434233061047418900) (lf 1581247) (lf 1581247)) (lf 16846315731) (lf 85767544659996)) (node (node (lf 14698373275) (lf 1004403883113906214) (lf 14698373275) (lf 14698373275)) (node (lf 16040714443) (lf 972878685722312742) (lf 16040714443) (lf 16040714443)) (lf 139105067245805) (lf 83570400264216)) (node (node (lf 1368227) (lf 120960775348316) (lf 1368227) (lf 1368227)) (node (lf 53332555817045) (lf 9003002008747719229510) (lf 53332555817045) (lf 53332555817045)) (lf 3277077) (lf 102258474057768)))) (node (node (node (node (lf 1204359) (lf 1116998268757737512) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 666607514057605128) (lf 22542605918217) (lf 22542605918217)) (lf 778331) (lf 3375401)) (node (node (lf 15944059559947) (lf 963872581281824826) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524816023607) (lf 6789149493632830849036) (lf 66524816023607) (lf 66524816023607)) (lf 16846266603) (lf 3408225)) (node (node (lf 86321931657349) (lf 909804096918732812) (lf 86321931657349) (lf 86321931657349)) (node (lf 1728707) (lf 972892978165727252) (lf 1728707) (lf 1728707)) (lf 7986667575) (lf 684626315713904656)) (node (node (lf 778273) (lf 1004410481391730744) (lf 778273) (lf 778273)) (node (lf 64327672045651) (lf 8707854088174666743850) (lf 64327672045651) (lf 64327672045651)) (lf 2105595) (lf 83570400591896))) (node (node (node (lf 9463472261) (lf 864791188308672556) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 7231871349203642138632) (lf 59926403915789) (lf 59926403915789)) (lf 106994141370981130044981282) (lf 3391803)) (node (node (lf 5301739535) (lf 1135012667536048192) (lf 5301739535) (lf 5301739535)) (node (lf 136902151184537) (lf 9002893890470824935436) (lf 136902151184537) (lf 136902151184537)) (lf 16980484325) (lf 3408241)) (node (node (lf 14429642887) (lf 891794096455729172) (lf 14429642887) (lf 14429642887)) (node (lf 1663051) (lf 891806189405683748) (lf 1663051) (lf 1663051)) (lf 16712130777) (lf 1134986279256752144)) (node (node (lf 1564827) (lf 1004423676336767044) (lf 1564827) (lf 1564827)) (node (lf 135804116164807) (lf 8707746009480191049784) (lf 135804116164807) (lf 135804116164807)) (lf 8658034801) (lf 963856087935975452))) (node (node (node (lf 13355835527) (lf 113256140750892) (lf 13355835527) (lf 13355835527)) (node (lf 12886327440) (lf 9002839845076273135624) (lf 12886327440) (lf 12886327440)) (lf 7315693605) (lf 3162439)) (node (node (lf 9731956877) (lf 981902372954128470) (lf 9731956877) (lf 9731956877)) (node (lf 16980123835) (lf 882786895388770324) (lf 16980123835) (lf 16980123835)) (lf 1657395039200723052) (lf 3391869)) (node (node (lf 7969822190145161576596) (lf 108858027065380) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1941701) (lf 1062958370958917668) (lf 1941701) (lf 1941701)) (lf 16980599019) (lf 927825091356852248)) (node (node (lf 6509830161) (lf 118760812568650) (lf 6509830161) (lf 6509830161)) (node (lf 138003542139091) (lf 9002920942854914785348) (lf 138003542139091) (lf 138003542139091)) (lf 3285391) (lf 963856087936303132))) (node (node (node (lf 83572548509830) (lf 864786791604420654) (lf 83572548509830) (lf 83572548509830)) (node (lf 2007225) (lf 6272559594774731063308) (lf 2007225) (lf 2007225)) (lf 16040911047) (lf 3490127)) (node (node (lf 12013723795) (lf 909801897895477256) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 7453313349478921994260) (lf 1581121) (lf 1581121)) (lf 68727597867093) (lf 4496654376)) (node (node (lf 10478164982626875818004) (lf 990883183862710310) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16040714383) (lf 1062968270456193062) (lf 16040714383) (lf 16040714383)) (lf 141304224719085) (lf 7084369463003828371480)) (node (node (lf 88255274378863047984037892) (lf 134154915053663) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51133398294557) (lf 9003002015344788996178) (lf 51133398294557) (lf 51133398294557)) (lf 3424537) (lf 117653515894824)))) (node (node (node (node (lf 1335443) (lf 6443139112) (lf 1335443) (lf 1335443)) (node (lf 1333096278779019272) (lf 972858892499451912) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 1827031) (lf 3244331)) (node (node (lf 9887580933094851559428) (lf 927847081992372288) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737953443865) (lf 7748398199865981878284) (lf 35737953443865) (lf 35737953443865)) (lf 16846250155) (lf 3514795)) (node (node (lf 1677910035) (lf 122610043158540) (lf 1677910035) (lf 1677910035)) (node (lf 125357547602052) (lf 990910675210174484) (lf 125357547602052) (lf 125357547602052)) (lf 16712130743) (lf 702640713149677584)) (node (node (lf 188431) (lf 990893079467360312) (lf 188431) (lf 188431)) (node (lf 64327135158293) (lf 972885283597484082) (lf 64327135158293) (lf 64327135158293)) (lf 2056439) (lf 1134990677303361560))) (node (node (node (lf 13221601413) (lf 864793387331960876) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 6789167505832317108232) (lf 11745452199) (lf 11745452199)) (lf 1876163) (lf 3375425)) (node (node (lf 11745239183) (lf 963883576398102606) (lf 11745239183) (lf 11745239183)) (node (lf 11585104751532957843482) (lf 972892977628856332) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7584211023) (lf 3506545)) (node (node (lf 10330320810210796666888) (lf 118757188689940) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12175328519691862294538) (lf 1098971775351734308) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16712114361) (lf 79172354179088)) (node (node (lf 1826967) (lf 909835982755938374) (lf 1826967) (lf 1826967)) (node (lf 9076798001593970114710) (lf 8707773031077955321912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8657969217) (lf 1116978477548273692))) (node (node (node (lf 7305658333200028598407) (lf 7516880940) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 63225878470707) (lf 8117450172732132589576) (lf 63225878470707) (lf 63225878470707)) (lf 1941733) (lf 3342663)) (node (node (lf 9731940489) (lf 1135026961187078234) (lf 9731940489) (lf 9731940489)) (node (lf 2072769) (lf 1098959680723779604) (lf 2072769) (lf 2072769)) (lf 7852679251) (lf 3359103)) (node (node (lf 3959660571) (lf 14496292900) (lf 3959660571) (lf 3959660571)) (node (lf 1941645) (lf 129756868476964) (lf 1941645) (lf 1941645)) (lf 16846250203) (lf 1116976278524985368)) (node (node (lf 12953329821) (lf 1098989367538212938) (lf 12953329821) (lf 12953329821)) (node (lf 138003407855771) (lf 9002956971651933814852) (lf 138003407855771) (lf 138003407855771)) (lf 3244301) (lf 1116978477548601372))) (node (node (node (lf 5033271307) (lf 837769592691966006) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 8117234002149041668108) (lf 31339772796967) (lf 31339772796967)) (lf 15503777959) (lf 3359063)) (node (node (lf 14161436819) (lf 122610043125768) (lf 14161436819) (lf 14161436819)) (node (lf 1441222253865320480) (lf 8707691946493453205524) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 13724918087124272316500) (lf 5637693484)) (node (node (lf 121506572230805) (lf 909820589593149482) (lf 121506572230805) (lf 121506572230805)) (node (lf 102158438020456222141603906) (lf 7231952432688632627242) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 17249050845) (lf 837753099212242968)) (node (node (lf 30239724216359) (lf 1098999263142862940) (lf 30239724216359) (lf 30239724216359)) (lf 68725987057693) (lf 3440925) (lf 136347495268392))))) (node (node (node (node (node (lf 90119) (lf 100063074762792) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 6124949611188743929864) (lf 127005875364007) (lf 127005875364007)) (lf 16980353243) (lf 3178789)) (node (node (lf 13624254603) (lf 100062001266742) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925158) (lf 882782497342259212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2031846) (lf 3178845)) (node (node (lf 10182981046451145187346) (lf 1099000913752653832) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 565315) (lf 8117450179329202356244) (lf 565315) (lf 565315)) (lf 139104933028069) (lf 10939531348)) (node (node (lf 10805813389) (lf 1004410480989077554) (lf 10805813389) (lf 10805813389)) (node (lf 133605361377491) (lf 8117450191423830261802) (lf 133605361377491) (lf 133605361377491)) (lf 1056879) (lf 864774698855563288))) (node (node (node (lf 4630585349) (lf 7516979240) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 882780298319003656) (lf 837765199679471754) (lf 837765199679471754)) (lf 12987084341976450695200) (lf 3162419)) (node (node (lf 86321394720901) (lf 105560633147456) (lf 86321394720901) (lf 86321394720901)) (node (lf 16711622839) (lf 7231952416195958210572) (lf 16711622839) (lf 16711622839)) (lf 68727060930661) (lf 3178861)) (node (node (lf 10268893331) (lf 81370236092436) (lf 10268893331) (lf 10268893331)) (node (lf 963883583311200390) (lf 882796790993436708) (lf 963883583311200390) (lf 963883583311200390)) (lf 16577650871) (lf 79171280011280)) (node (node (lf 1319067) (lf 909834883244310596) (lf 1319067) (lf 1319067)) (node (lf 12618104422856248672278) (lf 1098997068280528946) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1958111) (lf 1134992876326158364))) (node (node (node (lf 4764803079) (lf 105558753935404) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971431) (lf 9002812823478508863496) (lf 131403384971431) (lf 131403384971431)) (lf 1892515) (lf 3522881)) (node (node (lf 13892968591) (lf 1135024762163740756) (lf 13892968591) (lf 13892968591)) (node (lf 16845856939) (lf 1098997065730392076) (lf 16845856939) (lf 16845856939)) (lf 16040943791) (lf 3375481)) (node (node (lf 119307280507017) (lf 1062972117538930708) (lf 119307280507017) (lf 119307280507017)) (node (lf 8634058124478159274122) (lf 1098979471933243428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16711884985) (lf 702645110390882328)) (node (node (lf 2214830097) (lf 122610043633734) (lf 2214830097) (lf 2214830097)) (node (lf 1794139) (lf 1062968271664152632) (lf 1794139) (lf 1794139)) (lf 141304157634752) (lf 7600923335263932383260))) (node (node (node (lf 2751602697) (lf 1135026961187029036) (lf 2751602697) (lf 2751602697)) (node (lf 16308986035) (lf 8117513223126915891208) (lf 16308986035) (lf 16308986035)) (lf 16443547845) (lf 3195211)) (node (node (lf 1204243) (lf 74773166325768) (lf 1204243) (lf 1204243)) (node (lf 516155) (lf 972870987932844052) (lf 516155) (lf 516155)) (lf 16443662547) (lf 89620398997528)) (node (node (lf 14698127515) (lf 129757338239012) (lf 14698127515) (lf 14698127515)) (node (lf 12322920488879339945998) (lf 6789167522324991524902) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 14020102025499227619436) (lf 927825091356885016)) (node (node (lf 319523) (lf 1062964968028889170) (lf 319523) (lf 319523)) (node (lf 9224371956933029609626) (lf 9003002007648207601732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490065) (lf 1134992876326617116)))) (node (node (node (node (lf 1138821) (lf 927847081589604392) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 972854494452875272) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 138553297944732) (lf 3326245)) (node (node (lf 13624500363) (lf 8043645209526441345082) (lf 13624500363) (lf 13624500363)) (node (lf 1515577) (lf 990868890009763852) (lf 1515577) (lf 1515577)) (lf 7315742763) (lf 3342685)) (node (node (lf 86321931657363) (lf 828739303625916428) (lf 86321931657363) (lf 86321931657363)) (node (lf 1614019) (lf 9002902902068126203924) (lf 1614019) (lf 1614019)) (lf 8121147479) (lf 7084234350616960499728)) (node (node (lf 14832345229) (lf 1004423675128807474) (lf 14832345229) (lf 14832345229)) (node (lf 1089990970752647314) (lf 8707809052178392956970) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 974959) (lf 927825092565123096))) (node (node (node (lf 2483200005) (lf 819750793317302316) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 1098953083654012936) (lf 24741897609229) (lf 24741897609229)) (lf 942181) (lf 3277113)) (node (node (lf 1140973579) (lf 981890279399964736) (lf 1140973579) (lf 1140973579)) (node (lf 12953526425) (lf 972885281047347212) (lf 12953526425) (lf 12953526425)) (lf 13429788191944845590572) (lf 3342701)) (node (node (lf 12282159251) (lf 1004403881905946644) (lf 12282159251) (lf 12282159251)) (node (lf 4765294601) (lf 1098969576328445988) (lf 4765294601) (lf 4765294601)) (lf 1693423836756623416) (lf 981863889644453904)) (node (node (lf 1826977) (lf 118760409915460) (lf 1826977) (lf 1826977)) (node (lf 119311441748119) (lf 7748515317645549535288) (lf 119311441748119) (lf 119311441748119)) (lf 8658067569) (lf 864776894657429532))) (node (node (node (lf 11208302727) (lf 1116998268757737516) (lf 11208302727) (lf 11208302727)) (node (lf 12886327440) (lf 972878683709046792) (lf 12886327440) (lf 12886327440)) (lf 1876069) (lf 3260741)) (node (node (lf 1224996691971784716) (lf 7516979284) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9224227823600260169882) (lf 747678904554389524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1076488969238724782) (lf 3187075)) (node (node (lf 119307817394313) (lf 122606686879780) (lf 119307817394313) (lf 119307817394313)) (node (lf 1663117) (lf 1062957271447273508) (lf 1663117) (lf 1663117)) (lf 8389615675) (lf 83565836828696)) (node (node (lf 4362346521) (lf 1098987168514957382) (lf 4362346521) (lf 4362346521)) (node (lf 67626072694859) (lf 9003074058645175894072) (lf 67626072694859) (lf 67626072694859)) (lf 3227907) (lf 9298023790048298139676))) (node (node (node (lf 684626317392527492) (lf 138546787516460) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2007219) (lf 1098997065461956616) (lf 2007219) (lf 2007219)) (lf 2023655) (lf 3359055)) (node (node (lf 10134659219) (lf 1004403881100640264) (lf 10134659219) (lf 10134659219)) (node (lf 1564859) (lf 9002812830075578630164) (lf 1564859) (lf 1564859)) (lf 16846315699) (lf 981874339434151964)) (node (node (lf 8043618171440365453450) (lf 882796792805621798) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13893197967) (lf 8707691956389057855526) (lf 13893197967) (lf 13893197967)) (lf 139105067245789) (lf 1116976278525018136)) (node (node (lf 1400995) (lf 122610312216668) (lf 1400995) (lf 1400995)) (node (lf 68725987057755) (lf 9002956974950468698186) (lf 68725987057755) (lf 68725987057755)) (lf 3293461) (lf 105557411594280)))) (node (node (node (node (lf 1204363) (lf 1135012667535654952) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 6789068426640514777096) (lf 31338833174537) (lf 31338833174537)) (lf 778327) (lf 3424553)) (node (node (lf 15944059559941) (lf 981886979791339578) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339772715033) (lf 6789167508031340363788) (lf 31339772715033) (lf 31339772715033)) (lf 15906726091) (lf 3440993)) (node (node (lf 10537345173) (lf 1004413776973873164) (lf 10537345173) (lf 10537345173)) (node (lf 1613893) (lf 8117513229723985657876) (lf 1613893) (lf 1613893)) (lf 16712130803) (lf 9297843639466133225488)) (node (node (lf 221207) (lf 1004411580903374904) (lf 221207) (lf 221207)) (node (lf 51132995624981) (lf 9003074050948594499626) (lf 51132995624981) (lf 51132995624981)) (lf 2105591) (lf 1116976278525345816))) (node (node (node (lf 10000343173) (lf 100061195714604) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 972868788104249352) (lf 1433647) (lf 1433647)) (lf 1892581) (lf 3506491)) (node (node (lf 5301985295) (lf 981897974504915022) (lf 5301985295) (lf 5301985295)) (node (lf 1116998273120780440) (lf 972886380558991372) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 138554371817700) (lf 3441009)) (node (node (lf 14429905047) (lf 909808494965243924) (lf 14429905047) (lf 14429905047)) (node (lf 12175328519692063694914) (lf 945849385739436068) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16712130745) (lf 963849491537641488)) (node (node (lf 1826971) (lf 1062957271447494724) (lf 1826971) (lf 1826971)) (node (lf 118211661586583) (lf 9002893914660080746552) (lf 118211661586583) (lf 118211661586583)) (lf 8658034785) (lf 981870486713892892))) (node (node (node (lf 11208417415) (lf 117653516222508) (lf 11208417415) (lf 11208417415)) (node (lf 12886327440) (lf 7453367386077380771848) (lf 12886327440) (lf 12886327440)) (lf 7852564549) (lf 3211591)) (node (node (lf 1187983) (lf 117655261151318) (lf 1187983) (lf 1187983)) (node (lf 1532061) (lf 945837291111481364) (lf 1532061) (lf 1532061)) (lf 202318730371182) (lf 3416479)) (node (node (lf 7969822186296669536392) (lf 122608834625572) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613965) (lf 990907372917112868) (lf 1613965) (lf 1613965)) (lf 16980599003) (lf 83568521183256)) (node (node (lf 6510092321) (lf 990902975072010314) (lf 6510092321) (lf 6510092321)) (node (lf 121510733439131) (lf 972892981386952772) (lf 121510733439131) (lf 121510733439131)) (lf 3293443) (lf 981870486714220572))) (node (node (node (lf 83572548509828) (lf 95663954755630) (lf 83572548509828) (lf 83572548509828)) (node (lf 2007189) (lf 6789068428839538032652) (lf 2007189) (lf 2007189)) (lf 16040911015) (lf 3162451)) (node (node (lf 14161207443) (lf 945830694914506760) (lf 14161207443) (lf 14161207443)) (node (lf 1441187619047669792) (lf 7748461254658811691028) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 112434676557187077582389332) (lf 7516520483)) (node (node (lf 10478164982626875817996) (lf 1004423674323501094) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8781650092016033906830) (lf 1098997067475222566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141304224719069) (lf 819738702581776408)) (node (node (lf 10773348921001831055364) (lf 134155385634932) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 68725718605853) (lf 9003074072938827055186) (lf 68725718605853) (lf 68725718605853)) (lf 3473689) (lf 119852807585832)))) (node (node (node (node (lf 7158066364012550996100) (lf 7516880936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8117233999950018412552) (lf 1400875) (lf 1400875)) (lf 1827023) (lf 3309867)) (node (node (lf 9887652990688889487364) (lf 927847082797678656) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524816023593) (lf 972870987395973132) (lf 66524816023593) (lf 66524816023593)) (lf 15772246187) (lf 3539297)) (node (node (lf 1677910023) (lf 990868890211549196) (lf 1677910023) (lf 1677910023)) (node (lf 1630279) (lf 1098997066267262996) (lf 1630279) (lf 1630279)) (lf 16577880279) (lf 79167790317584)) (node (node (lf 778263) (lf 1004423675531460664) (lf 778263) (lf 778263)) (node (lf 64327672045637) (lf 9002893911361545863218) (lf 64327672045637) (lf 64327672045637)) (lf 2056431) (lf 85764860084252))) (node (node (node (lf 13221666949) (lf 102260219002924) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 7231889363602151653384) (lf 11745452175) (lf 11745452175)) (lf 1876131) (lf 3408193)) (node (node (lf 11745222795) (lf 981897974907617358) (lf 11745222795) (lf 11745222795)) (node (lf 12550824107) (lf 8117513225325939146764) (lf 12550824107) (lf 12550824107)) (lf 7584210991) (lf 3539313)) (node (node (lf 10330428900450345598996) (lf 122610043224084) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 99740291233317385788735498) (lf 1098976173398310948) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 136905641107641) (lf 1116971880478933008)) (node (node (lf 1564815) (lf 1004413780866187334) (lf 1564815) (lf 1564815)) (node (lf 136903762043033) (lf 972892980581646392) (lf 136903762043033) (lf 136903762043033)) (lf 8657838145) (lf 1134992876326191132))) (node (node (node (lf 1122313) (lf 138546787287084) (lf 1122313) (lf 1122313)) (node (lf 11289920813158002606098) (lf 8707745983091911983112) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 2007269) (lf 3375433)) (node (node (lf 10805715085) (lf 136347495825504) (lf 10805715085) (lf 10805715085)) (node (lf 16980123805) (lf 6789149498030877360148) (lf 16980123805) (lf 16980123805)) (lf 7852679219) (lf 3383707)) (node (node (lf 6107144219) (lf 14967046180) (lf 6107144219) (lf 6107144219)) (node (lf 15906414733) (lf 134154915053604) (lf 15906414733) (lf 15906414733)) (lf 16846119099) (lf 1134990677302902808)) (node (node (lf 10805780625) (lf 1099000918181838922) (lf 10805780625) (lf 10805780625)) (node (lf 138003407790235) (lf 990910678431400004) (lf 138003407790235) (lf 138003407790235)) (lf 3293453) (lf 1134992876326518812))) (node (node (node (lf 5033517067) (lf 864791191529979958) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 8707529812508821061644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16644882660) (lf 3424599)) (node (node (lf 1220629) (lf 990866691188293640) (lf 1220629) (lf 1220629)) (node (lf 1581241) (lf 9002839851673342902292) (lf 1581241) (lf 1581241)) (lf 13724936101522781798484) (lf 7516553251)) (node (node (lf 10537361549) (lf 1004413778987139114) (lf 10537361549) (lf 10537361549)) (node (lf 102157552558725185994768402) (lf 7453313361573549899818) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980549869) (lf 7600923333064909127704)) (node (node (lf 56628540153895) (lf 1099000919389798492) (lf 56628540153895) (lf 56628540153895)) (lf 68725718556701) (lf 3490077) (lf 138546786959400))))) (node (node (node (node (node (lf 155659) (lf 1116992771199516712) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 6272523563778688778248) (lf 819750800901554310) (lf 819750800901554310)) (lf 14832853149) (lf 3227941)) (node (node (lf 11476787339) (lf 1135007169977679926) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 891789696731217932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2031844) (lf 3244381)) (node (node (lf 10182981044251920580612) (lf 666609717040283660) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 581699) (lf 8707745989688981749780) (lf 581699) (lf 581699)) (lf 16980582645) (lf 119857706958938)) (node (node (lf 10537312397) (lf 891810589130145842) (lf 10537312397) (lf 10537312397)) (node (lf 1089990970954113218) (lf 8707746001783609655338) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1056863) (lf 9150449835259330035736))) (node (node (node (lf 1409392645) (lf 136347495694376) (lf 1409392645) (lf 1409392645)) (node (lf 1053944579064422562) (lf 118756382900232) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1585337444088922144) (lf 3277107)) (node (node (lf 10537279629) (lf 1135012667535818816) (lf 10537279629) (lf 10537279629)) (node (lf 106115288719513) (lf 972878683977482252) (lf 106115288719513) (lf 106115288719513)) (lf 68727060930605) (lf 3244397)) (node (node (lf 10268893319) (lf 122605478903828) (lf 10268893319) (lf 10268893319)) (node (lf 1035941177349128326) (lf 118758396182564) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2039929) (lf 79172353753104)) (node (node (lf 1319063) (lf 1004413780731969604) (lf 1319063) (lf 1319063)) (node (lf 12618104422856248573974) (lf 9003001997752602951730) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1958079) (lf 783712100156801052))) (node (node (node (lf 4765048839) (lf 981890277923356716) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 7231952413996934955016) (lf 131403384971407) (lf 131403384971407)) (lf 1990891) (lf 3547567)) (node (node (lf 1187857) (lf 119853210615892) (lf 1187857) (lf 1187857)) (node (lf 16845856923) (lf 8707854071681992327180) (lf 16845856923) (lf 16845856923)) (lf 16040911055) (lf 3424633)) (node (node (lf 88520954912905) (lf 1098983322371915796) (lf 88520954912905) (lf 88520954912905)) (node (lf 1663173) (lf 945863679390810148) (lf 1663173) (lf 1663173)) (lf 9445854497302812229816) (lf 702645111196188696)) (node (node (lf 4362346525) (lf 990900776048754758) (lf 4362346525) (lf 4362346525)) (node (lf 51133398278219) (lf 1098997068683182136) (lf 51133398278219) (lf 51133398278219)) (lf 3162371) (lf 864776895999770652))) (node (node (node (lf 2751668233) (lf 7516979244) (lf 2751668233) (lf 2751668233)) (node (lf 8929061901273685835922) (lf 9002956938666584981512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1892455) (lf 3244363)) (node (node (lf 3422724115) (lf 122604673597448) (lf 3422724115) (lf 3422724115)) (node (lf 516151) (lf 8707628896098669903892) (lf 516151) (lf 516151)) (lf 16577880275) (lf 85767544397852)) (node (node (lf 14698111123) (lf 134148203995172) (lf 14698111123) (lf 14698111123)) (node (lf 12322920488879339913230) (lf 9002812839971183280166) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 14020102025499227619420) (lf 83568521216024)) (node (node (lf 352291) (lf 1098993765584724050) (lf 352291) (lf 352291)) (node (lf 9224371956382669815962) (lf 9003074065242245660740) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522833) (lf 95660598984744)))) (node (node (node (node (lf 1204357) (lf 105559559241768) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 8707493781512778776584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1826911) (lf 3162407)) (node (node (lf 7453250302387237781643) (lf 864793390553235514) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558569) (lf 1098955282677268492) (lf 35737953558569) (lf 35737953558569)) (lf 7181262891) (lf 3318163)) (node (node (lf 10268876947) (lf 882782499154460684) (lf 10268876947) (lf 10268876947)) (node (lf 1630403) (lf 7748542319452104507412) (lf 1630403) (lf 1630403)) (lf 7986896951) (lf 684626313834856464)) (node (node (lf 8117288054694580748428) (lf 1098983324385181746) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8929206034056095482002) (lf 1062968270724628522) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 909407) (lf 981868287690965016))) (node (node (node (lf 4630683653) (lf 95663149137964) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 6272640657369000624136) (lf 59926403964965) (lf 59926403964965)) (lf 876647) (lf 3309881)) (node (node (lf 1140973575) (lf 105560633245760) (lf 1140973575) (lf 1140973575)) (node (lf 16711688377) (lf 8117450174931155845132) (lf 16711688377) (lf 16711688377)) (lf 13429788193594314358828) (lf 3285391)) (node (node (lf 14429642899) (lf 882786897200971796) (lf 14429642899) (lf 14429642899)) (node (lf 22012280840) (lf 828755793682972708) (lf 22012280840) (lf 22012280840)) (lf 16712130805) (lf 79171280338960)) (node (node (lf 1269911) (lf 122610043617348) (lf 1269911) (lf 1269911)) (node (lf 135804250415303) (lf 972885284000137272) (lf 135804250415303) (lf 135804250415303)) (lf 8658067553) (lf 927827290380140572))) (node (node (node (lf 13355786375) (lf 1135012667535654956) (lf 13355786375) (lf 13355786375)) (node (lf 1573038) (lf 8117396129536604045320) (lf 1573038) (lf 1573038)) (lf 7852630117) (lf 3293509)) (node (node (lf 1224996691971784712) (lf 138546787385428) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1581243) (lf 765693303332306964) (lf 1581243) (lf 1581243)) (lf 1657395039200723052) (lf 3219847)) (node (node (lf 6789122479188201341064) (lf 107758515421220) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15906463885) (lf 1098986069003108388) (lf 15906463885) (lf 15906463885)) (lf 8255135803) (lf 819738698689347608)) (node (node (lf 6509830169) (lf 1099000917913403462) (lf 6509830169) (lf 6509830169)) (node (lf 104576584825608357357895706) (lf 7748542345840383574084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3252619) (lf 927827290783072284))) (node (node (node (lf 79174032212100) (lf 819750796135940142) (lf 79174032212100) (lf 79174032212100)) (node (lf 16443138197) (lf 9003001974662858768392) (lf 16443138197) (lf 16443138197)) (lf 1892551) (lf 3440975)) (node (node (lf 10403094675) (lf 882780300131205128) (lf 10403094675) (lf 10403094675)) (node (lf 1564855) (lf 7231952420594004721684) (lf 1564855) (lf 1564855)) (lf 16309182643) (lf 89620667432988)) (node (node (lf 1286173) (lf 909818390569893926) (lf 1286173) (lf 1286173)) (node (lf 16040714439) (lf 9002839861568947552294) (lf 16040714439) (lf 16040714439)) (lf 16980599021) (lf 1134990677302935576)) (node (node (lf 1466531) (lf 129756868477023) (lf 1466531) (lf 1466531)) (node (lf 53332555816989) (lf 990910679370924114) (lf 53332555816989) (lf 53332555816989)) (lf 3326229) (lf 113254932512808)))) (node (node (node (node (lf 1335435) (lf 113256140750888) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 7231790284410349322248) (lf 31338833158153) (lf 31338833158153)) (lf 778319) (lf 3162411)) (node (node (lf 24740152582149) (lf 102262098362426) (lf 24740152582149) (lf 24740152582149)) (node (lf 66524279136297) (lf 7231889365801174908940) (lf 66524279136297) (lf 66524279136297)) (lf 15906726059) (lf 3473761)) (node (node (lf 10268876933) (lf 945832893937762316) (lf 10268876933) (lf 10268876933)) (node (lf 11953940565910645915652) (lf 8707809040083765051412) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16712130791) (lf 702640709660016656)) (node (node (lf 221199) (lf 118760075100216) (lf 221199) (lf 221199)) (node (lf 64327135158341) (lf 972878686527619122) (lf 64327135158341) (lf 64327135158341)) (lf 2105583) (lf 1134990677303263256))) (node (node (node (lf 13221568645) (lf 100062001020972) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 8707610875103090622472) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1925349) (lf 3522875)) (node (node (lf 9731956875) (lf 113256140800078) (lf 9731956875) (lf 9731956875)) (node (lf 1531963) (lf 8707754992490189996044) (lf 1531963) (lf 1531963)) (lf 1957999) (lf 3457393)) (node (node (lf 1253401) (lf 945837291984273428) (lf 1253401) (lf 1253401)) (node (lf 12175256455500754599946) (lf 118758664650788) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17249018101) (lf 981863890047156240)) (node (node (lf 1237135) (lf 1098986069003329604) (lf 1237135) (lf 1237135)) (node (lf 9076798002144061571270) (lf 972886383511781432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658034753) (lf 85768349777948))) (node (node (node (lf 13355901063) (lf 119852807913516) (lf 13355901063) (lf 13355901063)) (node (lf 1573008) (lf 7748515291257270468616) (lf 1573008) (lf 1573008)) (lf 7852564517) (lf 3227975)) (node (node (lf 88520417976457) (lf 1135024762163822678) (lf 88520417976457) (lf 88520417976457)) (node (lf 2072763) (lf 990873288056274964) (lf 2072763) (lf 2072763)) (lf 202318730371180) (lf 3473789)) (node (node (lf 7969822190145161576584) (lf 111057050353700) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1941725) (lf 1062964968028782628) (lf 1941725) (lf 1941725)) (lf 16980598971) (lf 83569326489624)) (node (node (lf 10805813401) (lf 1004423676739420234) (lf 10805813401) (lf 10805813401)) (node (lf 138003542139035) (lf 8117513256112264724548) (lf 138003542139035) (lf 138003542139035)) (lf 3318163) (lf 85768350105628))) (node (node (node (lf 1138699) (lf 1135002771931168814) (lf 1138699) (lf 1138699)) (node (lf 134152768077972) (lf 7231790286609372577804) (lf 134152768077972) (lf 134152768077972)) (lf 16577781959) (lf 3227987)) (node (node (lf 12013756563) (lf 1004418174752014344) (lf 12013756563) (lf 12013756563)) (node (lf 1441222253865320504) (lf 972878684514353172) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 13724936103172250681444) (lf 7516741672)) (node (node (lf 86322065875085) (lf 1062940778773078054) (lf 86322065875085) (lf 86322065875085)) (node (lf 1695889) (lf 8707854085975643488294) (lf 1695889) (lf 1695889)) (lf 17249050869) (lf 9150404799263056248856)) (node (node (lf 10773348923200854310916) (lf 1062970465587028060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 68725987057749) (lf 1098999269853921372) (lf 68725987057749) (lf 68725987057749)) (lf 3490073) (lf 6442811432)))) (node (node (node (node (lf 872488965) (lf 138546787287080) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 9002677715489687502856) (lf 32438747504683) (lf 32438747504683)) (lf 1585337444088922204) (lf 3326251)) (node (node (lf 9887652997285959254020) (lf 9298086860234290741312) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 66524816023577) (lf 8117333081340843999244) (lf 66524816023577) (lf 66524816023577)) (lf 1941613) (lf 3162467)) (node (node (lf 3691192343) (lf 1004423672578670604) (lf 3691192343) (lf 3691192343)) (node (lf 5839118407) (lf 9003001981259928535060) (lf 5839118407) (lf 5839118407)) (lf 16577880247) (lf 79170474672144)) (node (node (lf 516111) (lf 1062950674377728056) (lf 516111) (lf 516111)) (node (lf 51132995510293) (lf 9002902918560800620594) (lf 51132995510293) (lf 51132995510293)) (lf 2056415) (lf 85767544438812))) (node (node (node (lf 882786900221427845) (lf 102261024309292) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 16040452267) (lf 972870987127537672) (lf 16040452267) (lf 16040452267)) (lf 1925351) (lf 3440961)) (node (node (lf 13892706443) (lf 113257214640206) (lf 13892706443) (lf 13892706443)) (node (lf 12550824091) (lf 8707809035685718540300) (lf 12550824091) (lf 12550824091)) (lf 7449927727) (lf 3277173)) (node (node (lf 10330428900450345598984) (lf 990873288258060308) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 14698537163) (lf 882806686598234148) (lf 14698537163) (lf 14698537163)) (lf 17249018073) (lf 1134986279256850448)) (node (node (lf 1826959) (lf 945864779774967878) (lf 1826959) (lf 1826959)) (node (lf 16644776150) (lf 8117513249515194957880) (lf 16644776150) (lf 16644776150)) (lf 17249050873) (lf 783712102706954268))) (node (node (node (lf 2751537157) (lf 117654187327532) (lf 2751537157) (lf 2751537157)) (node (lf 11289920815357025861650) (lf 9002893888271801679880) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1876165) (lf 3424585)) (node (node (lf 1187981) (lf 138546787516512) (lf 1187981) (lf 1187981)) (node (lf 2072733) (lf 9002758786880050085908) (lf 2072733) (lf 2072733)) (lf 7718199347) (lf 864780748853870616)) (node (node (lf 6107389979) (lf 120952655151140) (lf 6107389979) (lf 6107389979)) (node (lf 1062970471896088716) (lf 1062970465587003428) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 9298289549712696230074) (lf 783709901133545496)) (node (node (lf 12953329817) (lf 122610043732050) (lf 12953329817) (lf 12953329817)) (node (lf 9224371956933029675210) (lf 1062968272469459012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326221) (lf 981870487116922908))) (node (node (node (lf 9597722763) (lf 9150449851752004452406) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 9002677717688710758412) (lf 135802102669479) (lf 135802102669479)) (lf 16644882660) (lf 3473751)) (node (node (lf 15944596496403) (lf 1004423672310235144) (lf 15944596496403) (lf 15944596496403)) (node (lf 17248559289) (lf 7453367392674450538516) (lf 17248559289) (lf 17248559289)) (lf 13724936103172250566740) (lf 7516741676)) (node (node (lf 14832345243) (lf 122610043404330) (lf 14832345243) (lf 14832345243)) (node (lf 102158438002440724053245970) (lf 972878685990748202) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980549853) (lf 864774696976515096)) (node (node (lf 88858040197222780681601030) (lf 1099008059235991647) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12839492374438441861204) (lf 3522845) (lf 864791188308672552))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135007169977434152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 6789032397843495747592) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 139103053766813) (lf 3260709)) (node (node (lf 11476885643) (lf 100063075106870) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651826838) (lf 945832893064970252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925227) (lf 3277149)) (node (node (lf 10182981046450943836164) (lf 76972189581324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 614467) (lf 9002893894868871446548) (lf 614467) (lf 614467)) (lf 16712114405) (lf 5756068777307456864272)) (node (node (lf 121506572181645) (lf 1004418177570586674) (lf 121506572181645) (lf 121506572181645)) (node (lf 981902380672499858) (lf 9002893906963499352106) (lf 981902380672499858) (lf 981902380672499858)) (lf 1007727) (lf 9298023787849274884120))) (node (node (node (lf 2483134469) (lf 138546787385384) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981793255562) (lf 990866690986508296) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 843877) (lf 3309875)) (node (node (lf 10537246853) (lf 963875880890449984) (lf 10537246853) (lf 10537246853)) (node (lf 136902151184567) (lf 8707691942095406694412) (lf 136902151184567) (lf 136902151184567)) (lf 13429734148749317144620) (lf 3260781)) (node (node (lf 12282175639) (lf 747678908379611156) (lf 12282175639) (lf 12282175639)) (node (lf 1035945575395639430) (lf 990883183660941348) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1693423836756623476) (lf 783705505637187600)) (node (node (lf 1319055) (lf 945863680263340100) (lf 1319055) (lf 1319055)) (node (lf 119311441748167) (lf 9003074055346641010738) (lf 119311441748167) (lf 119311441748167)) (lf 9445859000902036996286) (lf 819740897712635932))) (node (node (node (lf 9597689991) (lf 105559559241772) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 7453313342881852227592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1990819) (lf 3178821)) (node (node (lf 18143082815497) (lf 119854284357716) (lf 18143082815497) (lf 18143082815497)) (node (lf 138001260109995) (lf 9003001976861882023948) (lf 138001260109995) (lf 138001260109995)) (lf 16040911023) (lf 3449251)) (node (node (lf 119307817394325) (lf 1099000914557960212) (lf 119307817394325) (lf 119307817394325)) (node (lf 1810635) (lf 118760409694244) (lf 1810635) (lf 1810635)) (lf 2056315) (lf 702645112269930520)) (node (node (lf 6509830173) (lf 1004423676470984774) (lf 6509830173) (lf 6509830173)) (node (lf 67626206978123) (lf 8707854095871248138296) (lf 67626206978123) (lf 67626206978123)) (lf 3187075) (lf 864776896805077020))) (node (node (node (lf 84122371432583) (lf 138546787385388) (lf 84122371432583) (lf 84122371432583)) (node (lf 1515699) (lf 990910674404868104) (lf 1515699) (lf 1515699)) (lf 6912794663) (lf 3260747)) (node (node (lf 5570207763) (lf 747672311309844488) (lf 5570207763) (lf 5570207763)) (node (lf 516143) (lf 9002776801278559600660) (lf 516143) (lf 516143)) (lf 16577880243) (lf 89620667334684)) (node (node (lf 14698111115) (lf 134155384815652) (lf 14698111115) (lf 14698111115)) (node (lf 13893198023) (lf 7231952430489609371686) (lf 13893198023) (lf 13893198023)) (lf 14020102025499227553884) (lf 83569326522392)) (node (node (lf 417827) (lf 1099000918718709842) (lf 417827) (lf 417827)) (node (lf 1810525) (lf 1062968272603676742) (lf 1810525) (lf 1810525)) (lf 3178773) (lf 100059182366760)))) (node (node (node (node (lf 1138823) (lf 105560632983592) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 9002641686692668473352) (lf 31338833174565) (lf 31338833174565)) (lf 794719) (lf 3211559)) (node (node (lf 1155085) (lf 102261024522298) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 6272640659568023879692) (lf 35737953558553) (lf 35737953558553)) (lf 16040960235) (lf 3375457)) (node (node (lf 10537312403) (lf 891789698409218060) (lf 10537312403) (lf 10537312403)) (node (lf 1663171) (lf 9002920916466635718676) (lf 1663171) (lf 1663171)) (lf 7986798647) (lf 684626314640162832)) (node (node (lf 270351) (lf 882806688410271800) (lf 270351) (lf 270351)) (node (lf 51132995625029) (lf 1098997067743658026) (lf 51132995625029) (lf 51132995625029)) (lf 115457138689183988937637950) (lf 83569326850072))) (node (node (node (lf 4630814725) (lf 95663954444332) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 6789149491433807593480) (lf 59926403964941) (lf 59926403964941)) (lf 942187) (lf 3359035)) (node (node (lf 3154255887) (lf 1135012667535917120) (lf 3154255887) (lf 3154255887)) (node (lf 16711622809) (lf 8707745985290935238668) (lf 16711622809) (lf 16711622809)) (lf 16980484331) (lf 3375473)) (node (node (lf 12282159239) (lf 1004410478975811604) (lf 12282159239) (lf 12282159239)) (node (lf 22012264456) (lf 882798990016725028) (lf 22012264456) (lf 22012264456)) (lf 136905775554777) (lf 79172354080784)) (node (node (lf 1269903) (lf 990899676537126980) (lf 1269903) (lf 1269903)) (node (lf 119311441649815) (lf 8117450199120411656248) (lf 119311441649815) (lf 119311441649815)) (lf 8658067521) (lf 85767544471580))) (node (node (node (lf 11208351879) (lf 113255335444524) (lf 11208351879) (lf 11208351879)) (node (lf 1425552) (lf 8707691939896383438856) (lf 1425552) (lf 1425552)) (lf 7315693637) (lf 3342661)) (node (node (lf 1224996691971768328) (lf 138546787516500) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12953542813) (lf 828743699055018004) (lf 12953542813) (lf 12953542813)) (lf 202317723713644) (lf 3375485)) (node (node (lf 7969714099905612644488) (lf 122608700391460) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1810629) (lf 118760543928356) (lf 1810629) (lf 1810629)) (lf 16980599027) (lf 864774695634141208)) (node (node (lf 4362346513) (lf 945866978798223434) (lf 4362346513) (lf 4362346513)) (node (lf 121510733439179) (lf 8707773037675025088580) (lf 121510733439179) (lf 121510733439179)) (lf 3260675) (lf 927827291588378652))) (node (node (node (lf 83572078723204) (lf 837765193840148526) (lf 83572078723204) (lf 83572078723204)) (node (lf 1515669) (lf 666609713080860684) (lf 1515669) (lf 1515669)) (lf 1892519) (lf 3457359)) (node (node (lf 14161191059) (lf 1004410478170505224) (lf 14161191059) (lf 14161191059)) (node (lf 1564847) (lf 7305739396888977145876) (lf 1564847) (lf 1564847)) (lf 2007157) (lf 2953117731)) (node (node (lf 51129237020685) (lf 118758396649510) (lf 51129237020685) (lf 51129237020685)) (node (lf 13893165199) (lf 972885282792177702) (lf 13893165199) (lf 13893165199)) (lf 16980599005) (lf 783709903683698712)) (node (node (lf 10773096719422698307588) (lf 129757339123820) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 68725718605909) (lf 1098997070428012626) (lf 68725718605909) (lf 68725718605909)) (lf 3408153) (lf 5637505064)))) (node (node (node (node (lf 1597579) (lf 119852807913512) (lf 1597579) (lf 1597579)) (node (lf 1333088032240467976) (lf 7748299118475156291592) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1827035) (lf 3195179)) (node (node (lf 24740957921293) (lf 1135009369001033786) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524279136281) (lf 7305676342096147333132) (lf 66524279136281) (lf 66524279136281)) (lf 16040943787) (lf 3490145)) (node (node (lf 702645114753925252) (lf 118756651819020) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 15369543813) (lf 9002956945263654748180) (lf 15369543813) (lf 15369543813)) (lf 16712130775) (lf 702640712344371216)) (node (node (lf 778267) (lf 122610043519032) (lf 778267) (lf 778267)) (node (lf 46734814781461) (lf 9002839868166017318962) (lf 46734814781461) (lf 46734814781461)) (lf 2105567) (lf 83570400690200))) (node (node (node (lf 10000375941) (lf 100063074762796) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 9002758780282980319240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1990885) (lf 3350935)) (node (node (lf 9731956871) (lf 113257214541902) (lf 9731956871) (lf 9731956871)) (node (lf 11585104751532957909018) (lf 9002902897670079692812) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7584211047) (lf 3482023)) (node (node (lf 31337759285257) (lf 1004418175557320724) (lf 31337759285257) (lf 31337759285257)) (node (lf 12175328513094792527882) (lf 990885382684229668) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712114393) (lf 9298140877041540218896)) (node (node (lf 1564823) (lf 1099000917779185732) (lf 1564823) (lf 1564823)) (node (lf 9076798002144061472918) (lf 972888582535069752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8657969249) (lf 85769423519772))) (node (node (node (lf 13356032135) (lf 6443139116) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 972885280778911752) (lf 1466419) (lf 1466419)) (lf 6778560549) (lf 3260743)) (node (node (lf 9731940489) (lf 119854284406874) (lf 9731940489) (lf 9731940489)) (node (lf 1581213) (lf 1062930883167944724) (lf 1581213) (lf 1581213)) (lf 1990771) (lf 3539325)) (node (node (lf 7969822190145161560200) (lf 115455096930340) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1810573) (lf 1098993765584617508) (lf 1810573) (lf 1810573)) (lf 16846315739) (lf 83570400231448)) (node (node (lf 10805813393) (lf 1062960569982378058) (lf 10805813393) (lf 10805813393)) (node (lf 138003407855819) (lf 8707809066472044118084) (lf 138003407855819) (lf 138003407855819)) (lf 3178765) (lf 85769423847452))) (node (node (node (lf 2885787659) (lf 963865984212058158) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 7748299120674179547148) (lf 1499191) (lf 1499191)) (lf 16577781927) (lf 3277139)) (node (node (lf 14161240211) (lf 118756383383560) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705568800) (lf 8117396136133673811988) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13724936103172250681428) (lf 5637505059)) (node (node (lf 10537361557) (lf 1098969576328912934) (lf 10537361557) (lf 10537361557)) (node (lf 1687696) (lf 9002812842170206535722) (lf 1687696) (lf 1687696)) (lf 17249050861) (lf 9297978751853001097240)) (node (node (lf 1368103) (lf 1062972122370768988) (lf 1368103) (lf 1368103)) (lf 53332555767837) (lf 3391773) (lf 7516553256)))) (node (node (node (node (lf 1409359877) (lf 117654187327528) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 765686706262540296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1585320401457348640) (lf 3359023)) (node (node (lf 86321394720907) (lf 981890277923520576) (lf 86321394720907) (lf 86321394720907)) (node (lf 66524279021593) (lf 9002776796880513089548) (lf 66524279021593) (lf 66524279021593)) (lf 68727060930667) (lf 3228003)) (node (node (lf 5838675991) (lf 1062926485121916940) (lf 5838675991) (lf 5838675991)) (node (lf 98531217821735768159698950) (lf 9003074038853966594068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577781975) (lf 79172353720336)) (node (node (lf 778255) (lf 1098979471933562936) (lf 778255) (lf 778255)) (node (lf 64327672045589) (lf 9002920932959310135346) (lf 64327672045589) (lf 64327672045589)) (lf 2023663) (lf 85768349745180))) (node (node (node (lf 1105927) (lf 102262098051116) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 8707628889501600137224) (lf 11745419407) (lf 11745419407)) (lf 1990887) (lf 3473729)) (node (node (lf 11745222791) (lf 1135020364117311566) (lf 11745222791) (lf 11745222791)) (node (lf 16845856947) (lf 9002956940865608237068) (lf 16845856947) (lf 16845856947)) (lf 7449731119) (lf 3309941)) (node (node (lf 84122774184073) (lf 1004423673115541524) (lf 84122774184073) (lf 84122774184073)) (node (lf 15772377291) (lf 118759604289572) (lf 15772377291) (lf 15772377291)) (lf 17249018041) (lf 702645107706527768)) (node (node (lf 8191210140627507527822) (lf 1004418178912763974) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14564376728) (lf 9002956965054864048184) (lf 14564376728) (lf 14564376728)) (lf 17249050817) (lf 819740899725983772))) (node (node (node (lf 22541666230281) (lf 117655261069356) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550856883) (lf 972888579313844232) (lf 12550856883) (lf 12550856883)) (lf 16443613413) (lf 3539273)) (node (node (lf 1187977) (lf 122610311200831) (lf 1187977) (lf 1187977)) (node (lf 138551351525532) (lf 6789167512429386874900) (lf 138551351525532) (lf 138551351525532)) (lf 16577896691) (lf 89620398899224)) (node (node (lf 10537361555) (lf 122610311200804) (lf 10537361555) (lf 10537361555)) (node (lf 1695823) (lf 1098999263142838308) (lf 1695823) (lf 1695823)) (lf 2072701) (lf 819738698689380376)) (node (node (lf 12953329809) (lf 990907373118521426) (lf 12953329809) (lf 12953329809)) (node (lf 8191345281055680184474) (lf 1098997069488488516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440913) (lf 9298140883638609985564))) (node (node (node (lf 10403029131) (lf 9298023804341949300790) (lf 10403029131) (lf 10403029131)) (node (lf 100617327796375) (lf 747674506507878412) (lf 100617327796375) (lf 100617327796375)) (lf 1884388) (lf 3490135)) (node (node (lf 15944596496389) (lf 1062924286098661384) (lf 15944596496389) (lf 15944596496389)) (node (lf 1581217) (lf 7748515297854340235284) (lf 1581217) (lf 1581217)) (lf 139104933028083) (lf 105564055797824)) (node (node (lf 88521223348365) (lf 1004423674591936554) (lf 88521223348365) (lf 88521223348365)) (node (lf 102158438020455122562727954) (lf 8707691958588081111082) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 9445872513900345131228) (lf 8043645190834743672856)) (node (node (lf 88859811084653856798556166) (lf 5460866824533992112136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12839366271999406669852) (lf 3359007) (lf 927841584031383592))))))
set_option maxRecDepth 524288 in
private def p18443 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x105c1f243e1882e0f821efc41707bd0f8e20b83e286530c341944c6f855231ba62ec31118b9313e0f58c4e81070bb40414c798d2617c636385f08bd71a342f581048c271b1c3094811825220440a7467f8d3219fa63bc4f918eb193435f4c73847602141134c7198721afa194c05708f20ca205fc0bf0176006a637c2ed0a32049c1424c6b881e16ec21042958b760fdc0808295172a31aa5e9cbd307320e545804bd396220e845e9438986220e22636c3f70ee131ae0e28c6982b205c25eac39917a902d60b380b5037d319e22c848098cb071c3fec69b02e217f632285fc8ee3074c402474d83b60532212c40f08490c6601a83188d8b10641de42978d8e1b1214ac40f038e0fdc2104291852a0a5c3a782910e990a5e14e82970ff90a5614f829505361dc223ec46f08f92fc6120824c90fb2c745f1839717e11e162c985990afd0e2627683888eb31e143ac481188321a5c62f851f076d0e2607c8388900b103c2dd84210baa3002350c1a3035a053230ec48b00ee10c410f86a10c6e18723c2c78505320a3c402478590220a4c43e4775835606e40a647598eea1d64146878498c703bc1c54c6198b6317e025820a98bb105c20c838498b711dc23985a684b7079c12d4c59862203bc1c44c5786220e2262ac1db02a901be019814900dd314e186846d064931460f4846f040d313e24d808b0451130e26384c3089108860f280770441313630a85d6989700a4624c44f06291936346864c988f068c0d68154987b039c0158399183a306c0824c398d1a17aa2f6c6370bd9298e5318a6d072a2962619c43d087e1572615c435086e157234bc4790d2d153e22c846f0a9d303e25d82e7015e08d2358c6d10da61ac217cc5ad05c2074c17c4c038b5e0bda211c40f0b6e108a5fbc4510916079403b81f1043e2f1630a86029783153c2de85a696cf14cc29f85a6967b01ec10f46238d96188a591cb3d042a084c5914b3d96ce084459e415782ae11542288be482af2d2c2268b4c82a7054c0d28156977703e41c64bb785c22fda30fc6db0c3d2e5634885f78da617da5bec1dd025205522a7c5510a9e1122104c1e904111a5e0f48c028cc312ec26945d58c8209ee34c8696846f0b940fc84bb046e066413d45cd806e03ac00d45c7824e0774152815483eb0e84072810681ab036403640178896117459f8bad03c200bc00b81f5167e11645e1845b08ba2eb400b8c470b9a2a9421d8439086a26544cb822d1856303c61c8b7d16d2089c16082110476292c01880d51866035c0df8c0500d1005e22d8bc50c1217543268c49172a136c30185c70cc2188c22e8bad08b22f0c1818b3f005e0784225843b087210dc21a8315187a005c1ca8bc117762edc1c5848907860ce4002807b04ba2df415a8228989311745d6845b06062f14610826915e9311e22e8bad167e00bc0f0844b03e5303e21d8435045a30ac6078b7c985f1a943024bc187420e6c1ca8af517822eec0778c2e988b15842554c2f887210dc1ca8c2e988715841cf84fa987310ec21a822d187107c60f0802703e1310624484a6987f07840fa4c3d8606308418a8af5072a03bc5dd4c3b891608bc2534c3984522df261ac0a902ea05fc0df4c338092011c00480d518630b040df46a58d821a9206ac18301aa02a22e8c5d10d7a13ea2e6cb3f0462009c5e281e1089607d4181844b087210dc30186090b8e1754330864d062a30841cd839515ea2f045dd80ef07160f0c1e78bb700f2122419c41f1846207d2041c52302660a1200bc017176e022c0418b7d154a07c41158b3e83e3005c5db8c310c9a175430486490b9a17640418aa51866112c03a81f10135005e619844b002e19342ea8609186930de06f806c986726544cb8029005a008c5528af51496308e03f8c22802f005c22d8bc4802f0c0c2258315086e005c0098995132e30841ca8af517760e2c0b38c37176a0cac6198a4b18462a9261bc017086e004c1c583c30606112c2198075001e0c941af83350cc2171c3018c3588b22cfc5e181e1185607d2619c3c3060601d41958a4b185211640628b3f178630ac244809b18320ce2618c303089610dc00b801301062a94014831508b62f141cd8395178230be5dd83cf071530b633086cb0c8d07c60418aa50052022c5be81e5185a07c459f4c2d818a003c005806300da292a615c22d04622df40408aa49853003c005806c984f19843658602984b005c00583189847003c005807d01b201ac09fc145027e06fa610c453005a0e8418a4c1f8732039c0834c1d88aa07d260dc6070bd31ab42f44c198cc21b2c2eb4c178a5a14d42d34073810202a2038c073001201c260ac47b095b14c429e85a6895312b421484a8982712242554c118102303e11c822681d703b407581be981b106c26483728cef1b2c33046518b8e194230ac6cb0c29194e2e886768c4b174431245c98b92194a366c4ab0c2f198436586a28c1f183c366861698170c2c18c460d8d96183230cc6c10c3130260678c078d2a178635b85e08147075c051818c826304b4098801a825704bc095801a980b0494091801a9807015c105419d833a06542a582b90ace18bc36d86ce98030b8417c4bff87360e3c5df4bfd83c207c25fdc04f00a606fa4ffcbf913fe00740108a6e93ff2fe4508802713fd2fe600f8025005628025fbc1d305ed) (ReplayFast.packedGroup 6 0x88a60dc02b020a306c0f94cfd874e316267dc3a708da0c3267cc6870c0d323e231830a97ef117418546d385da0bbc02582048cfb0b8c2a5858e8cf3073c64744eb996a2ff2273c4eb09cd159e2a585668cdf16b40e38bf70da5160e058867d0cf219bc34783650b0633ba1f0c1690ab60f8267bc15919eb152c15b4cf38b5a0fac2104cf18b7633be0e8842482e70fe40b943a3823e142c1d1481d87f220722e6c08103d61732676c3f307e2233263dc1c702b60fb463d4ceb99d6218c1f687ba99d70fac1fc87b2877304cc1dc40f7839a04f2079c0f701e606fa65bc1cd196d0aae155814c99d3058c19f83e2999b125411344858b1e3332241c48308661212065c6d3180e032a08dc5b703a2046a658c1d119620332673c0310151339624c822899c7071c3694c0f8a92159a318c63102e12fde5fb8564833b08740ce4c038b5a300a310c21d181e188415c4cbd8682059c1f1466d997a19b2319c127029a016c06646318bf618ca310c6310c411b3e25286ce8bfb17f42b24ce1806e02a266fc257050933762ee864e800f001c30d4cdb80661d6400d4cd997ee108266bc4750619335633d86928db3072402f80cc823712e405886d88233046c08c825b0c4a173a669c15f02c2006a668c11d0279179603184cf0bca033a667c1bf04fe091a335c66b199b1abc2684c1d80c63072665c4ab0bba1aaa28dc51b0b4d139e27385a6894f070c25386d2999316b42104cc78d2a1a7c3304cc582b2152c15c4cc3892a0892660c463181532fe34e863a82170444085801a997b19ec1d24cbb80c2033265ccc6b09a132de2128c7902791b5e2dc86d68bbf17c42ef4cb58c16193a659c061019e32c66038424995f06d40a64cad87f23182402c1c507f22012630c1c7012e108c6308695032a178406546a3863a12f628881210749129e2a5815905c60fe42d681c7081e1a3c348862f0bee1a7415c82b702e205cc2b385650da201dc24584db01ca129c35186150c4617fc10f825b0a1e12f42c74cab824e0a12642c4b9190932a60578c8f9802323c06546d7992a1aec26845fd8bfa1b5a2a6c15d0a9a0ae254dca9b04622e32653c127050d32962378ca380960822650c46f0411327e2d78c00993b058c1f14c9b88f20c32648c54907993226228823103e2321e61784aa98c3071c643436399120d8a367c5ab1922108a11ac6af0c3e18bc6308234833b152c2b3819d0d9e187c11a4c99867a325e0b4855b07c513560808170899f13542c184ce992b07146494c918d221a5434e869f1921324e2dc8c009923159c2c384d0991f178c3204c8d83a616ec6008c8b8c8209ec2124c8986620d72643c423172a05ca642c0b106c5320e2f080cc990316dc25c8c6b09a531fe34f84d298fb05640b94c7b82e631ce5ca84208d77190c35d4c6b988a10922fac5f50c8131860ca82b898bf12e42694c498842311613d86b8988717940664c3d81be01c261ac46f18bd307606685e509a53046329864a8d631ac42b34c09836a0552601c4210ace2fde34e8690967b02940c6481180be025c0674759808e01240df46db9812108a36cc0cb09a217962f286ba80d3003c03446d38b5a0fe421046358c6a1a6a368c565089a159a365c037186918760f2861c8d8f07a440846c183d2318235ec44d18851ade2268c44816b105c05a429185221d622a7c1e90a9d1ad61708c028d5b078461e469986063122346c23117ed19c62468b3c8c8b00ac60e41f5805a07d21bec03101a90cee0f58c1083df07840f7423585ce08d210fc1e5043d07fe183833a83c7078c0ff41fd83c607f219bc307066d07ce0f081f284bb079c12e42f785c20bda17ac2e105e90bce17082f2862b0c0c18a431f86120df2182c305063d0de6184837887030c241c0437b86120dea1e6c41107990d8e20a8362834319140d046438c8a190a31ac6450c69179632285e48bf71a642fd46378d3219c22f1c6990bc517d634c85f48c1718dc30545dd8c6e1772003c68d000d1a2634686888bb71a342ed469f8d6e1ad2337c6b70cdd19ee363867a8cbb1b1c32e469d8da61b42318c6d30c61163e36d858e8ba71b6c2e946818db61a0233cc6db0cf119ae36d866a8c5f1b6c31746298db618a2343c6ad0d791a1635686868c571ab431546738d821a12332c6c10cc9176636085d88bff1b2c2ff45c58d961712300c6cb0ce5163e36c858e88631a7c21845ff8d3a10c20d0c6010341174e2ff81a0800f174c00345cf8b9e001a2e5c5cb000d17162e28006856f0b8c15b42b985c60ae21d1c41307450e9620983a486cb10541b24335860e0cd219cc30706710cce183833286ff0c241bf4421881e108220ec40f0839107e207841e98c707ac639431983a631aa185c30b0631317e0f48c5e98430c44631442383a2108a5dbc5bb176d2eee2768bba87bb0c0c61041f188a207c21c6c45d1815091e177824686e7106c1b9422383d6088a113c1eb044d08960f582248687105c1ee430f861e0d0a141c2ed05050a1e176828685130bb4144438586220e12165c2eb0595082e0f4820a840f07a4103420d83d20832114c1eb04510e1e188838c864f0c441c3420583d20812186c30d064d0ee620c83b8876f10641db428585da0a12132c1ed04c90c96186832486430c341904323861a0c8a1c5c31107150ed620c83b487cb)) (q (ReplayFast.packedGroup 6 0x133435d8c929a0308ac6804e3582d606fa0e2ce2b039607143a2463599c618d46624e3386562aaa26ac3fb09a915262a4888a9c63074c2124df581f20e2a022c0451be938360138e0c99b30fe466c4e2f8b720bda716c0ef022d02de05b80589c57074c0e381cd0e8138a62388320815310cc0544e278202228a712c78103821f1a054c435099501fe03f807d037d00e601c80a8986316942d18e1506ca30c2711c497044d388604381be9c3f311420e4e1d87ee0c622fdcc050bf6006a70dc013022d386614e813a9c2f15244494c7387f231cc0b94e15892e0892709c46908fd17ee086814c827704040e583fb0d6a18f432085f10bf604ea0c9c285050604bc104413b832604ea318ccf702b218c2708c46908f537062628dc098f331e409c4e0f824e0aa462a4e0d88a22ff2705c2cd0fd138260b1818c8ffb100c1f143b5838e0fdc3fe412d876e04b41da4365810a089a07bc11d01ed02ce059812106c9336666c856686cb0c742888364993b04742d68cb6880f101c64e47fd8ffa107a703c25f0105319663284209c0b0b34336c26504e90d9633683649c07073465c412d825a0e2a700c11d196d37fe0e38c7c9bfb0f8c1a1816518ad37ee2db8424883b16dc20e4df9805e0c5265cc5b7197137de2db8cb69beb119c1824df382660a1a6b2c02f03e534e669c86028c6f119c6b2436384f618dc20e842507ce063c1b14d01804e34b46808bfc97cf29a45eecbdd06562f9a6f8c5430905309e61383389bdf0aec13a4193832605c26f6c3a11a8d37ae15d82de9bd3014c10548038eae203c14788029bcf120c15880708c1f01fc30742cb82d20b2a6f2c05704110ebe02a83af061937764118ddd101d378e0328a209b1307342124b4f80123622307c17b0151078e30781e280d3002c0344b47944a2d1c1958b4e803f007c5114de1858208a26efc1d31bbb16ec645cc8b176d376e0268c528487090c2654d3d9a7a041a6ecc0e51b6932ce00782268a570e642954ca9839232ca408c1c310211876117861c89e711342794173838e05ca369c1cf19511b0636986c09b9311a46e44ce781ae339a69ac0271a69375e01581f29b5b117c6d64d3f872634fa6b1c1e11ac5375601483149ba7113c6094ced87da33b2155c1dd055537461178dd09aa700bc6a94ce9880a33a2625c1c5193d19c61818c4a83cb07943384d1788ae0e7468b4dd180ee122c10f4dcf88b614dc23e4dcd88d211ac2d34d5d88de357207bc065052603da6e5c055064506960d681a50319372624784590891371e23883249b8b01440df4dc3839604ea6e0c4c1089136fe25285ab09a136f604082289b7716542cd857e9b731fbc02f87209b6f0abc0a84db589b6096a69fc0e71a7d36ce15281509ad735ac3ea4ca384720aec651843d044931ee22f84951b5916ce2d98c7a81ab00c402580d4978b08e4111464583c219145e286709b630e7c4f94daf8726277229dcd6f01f60e4c29d89dc9b5b15ec2594dab830a33826b3c62303ce17fc12e84871acd36a601581049b4f1dd46c34da58102089a36dc1d10db5368e1f98da187f22312279c56109e525ee03a8cb100f201dc4bd4cdd99ba02726c5c16d1b1535160198c369a4300cc6904cb1892a08a218cc1d30b760bdc2ea831898e3052461e46c9816232c2361c0df06ed0ca64b98329138d19fe24a84b28a77118c185853b1b0d0f161e28d448a5713646388c1e86c3142c29586c90d8619fc2c783610749367e1178d029b3b30b434c4d9b8832105c1938c5d001a10dc605453b8eea14ec3624d9988c600ee01d8c0a9b2f17443254d9585f60b7a35bc22f0d6d35566aa864e9b27105c3ed88c907da23326c8c4170836363e045849b061d363630581f09b17157c2054d89801e02a26c3c419077d35b62af8d6c997f32fc2b14d81882e36026c2c419082e0c42275c02f09d60c52638cc7109f5360e138857e9b031e343c783ed0e8535fe0e38d7b084135f663f82f69af731142694d7981ba35de17d825498ff31fc31f4d75818a0dda6b9ccbf0ac935c620c8417177535be2718c5c977703bc193431186222eea6b6c189081535ae3ed8d6987d61f4a64dc0571935359e15a82289acb01140f14d638462191251fc22b147d358615d8c4e9abf0aec1144d5d847208226adc079013535661e08517077d355e03c833789120cda110c48b045e08826aac5ed02090ee629183b88d9b01e424486cd066d354e01380211411354660883149a9f174c31c4d4d990e07ca6a5c22d091612aa6a2c0e91a89352622b802f187d351e22b8d17805e345c61f4d4388da350a6a2c4dd06fd345e68b86088d4f1a1c3534d4386ce0c826a0c4450a1134fe1e2837e9a7b17142f34d3b8c9a0f7269cc60d03c534de27c8c71020d34d61188bfc8d6f122c35b4d33809601aa698c53708f534be06c806b806605240354d2d80ee026a695ccf90d7934a62288c3f185e304a693c45b08fd349603c8d238c12176c04e4d2181be01aa68fc3a71a3b01341864d1b80f2027268cc5390905345e32683149a2b181c34384f49a27138c2844d1188b614dc284843f0901343e07c84ed04c9343617782e90499342e01d838c9a1307bc67fcd0101350bae17582ef19fd341e146879a84970bbc17480dd0495341617582ef1985340e03b809c9a0317643024cff8102) (q (ReplayFast.packedGroup 6 0x38ba730c27304e2054272dc26b0105395e236832082cb059c0b24d1d88da34722fec3fb0bfa1352726c45b0a1105e60bc81169c970ac4129416582ca006a723c411081e23122acc5570ab2112271dc60b1581386e0058e1a9c6b105420788b49c5733f421f8d1e9c4f0e6c4f44df782de123633381ff8d0a0ffa03dc415082201ec24681fe99cb371c6728de49beb004408b4df38466093a6e1c4150822370a6f2c411081e37921bcc411082613641bc4de78022315a608c41108260e5426c8c110d3137962b083fc982330441bc4dc7882a104424483329b8701e419a4d8382de0ffa1bdc4110826039c1bd4d7f866a339633b868299ab0e3c6a3406780ce3152653c48906712fee25c83f716b50ede1dd83b6874b37ec66a83a488f30bb428c85a680af015c23c420d97f6083223cc47906492d4e1618ce4890310f421a848089cb13a427285a6968b0e445a24997872a2d4a270c46f0415137e27084df0b4d26564cb8995037d322e2dc81d31915145628a8513089116d615784828a530aa465343a39ab630646ab4297823e142c2da82f70c7a17c433d82971b860e8c1cc852898d731ac3304cef80ca37da2d8c5b719dd162e2de857e8a4f16c467786930d2a0a5c34f85270b16134a1d9c3b300aa0c321dbc517076d350623a85a69a6b373423d4d31989e091a696c1cf1c6d0c8e028832299d3073c6004ccf8b62134a665c127029931e664d82469893117c6a084b2971f12e471b4b8d85ae0952219c433087a12ca5bfc229048d2dee026806c82131244259410388ae0e5c0738c1a80030424000810296e3379c12a4b6d88da11fa5adc5b71afd2d662348d30966b16dc2d688b0915322bc1f988a88487125c1214b2f830e395a594c49d1c552b062288d34880f154c2034aa98a4637ca54cc4791bc92a562ac8ce8951f0bbc6674119823a0462544c4c9049928fe7138dfa945b0db46e34a2384622cb250fc1cd18f1280e23487c588ba11fa2fac5f5046208bc59745f5952a08b4541446188d2132a185c8a10f8a0fb444f42f388c20c2a09ec13d0bea0bca500c04b1c691aae18a86a987fa1916339864880bb037c02e45a387322aa2263c4c71cb62b62263c39507422b4a255ca89158111ce2398206894321ec1498782889716dc62484d0848711cc121405d8c8a0b6472880dd0abe03142cd85950942120c282857f08d211fc225845d098e2a3c1268b29146a08cc1a384ab1aa601745008029144512ae2558a2d1406287c6658a008957168c25586a90d56176c3058c3f165a34b454045a38912122c5bd44c78c8a1284234847f08ba112c16c8e5101ba157c0628a8f165228d45028a2d147e2cb41178a8089430b64728859b0b2a120c282857f07ce393432282d9049a13242ca859b1ca2120c282857f07ce392c263847f08ba10dc22582d505ba149405c8b2901ba157c0628b35094203842018df50b462d647238a98966b0b6424185950b363944282857f07ce392c16e84b51c762db43cf464581ba394424182ad0a0a09bc4ff82d505ba149459a8d830abe0314547824d16520384069823309920d3c1a384031c56168c5b88543168e30fc30386050d0e1a9432284ab16b610bc27a4b718a862a225acc23109422a6259ac2d91ca2120c59a8543151e2d625b5c0650f052cd624182dd055e071459a45a39b8e003c2d14b35851612d45c74a2d842608545918b2114fe008c66547f98fd61d2c14e87f89407083c516868d14052ca611e824c946b28d45a08b29145128d659a8b29041e28d259aca4f04222daa594c21504262ca254dcb41154e08ac5bf4a3f846228fa502cb8d140928fe1088a3e95132a6c59a822f15112d665348b7104222d625c6c22f0462287a560cb8d158208ac5ac4e5f88e20db42654b7396e60bca72ec065027938f63f58ddf0fe937761cd8314971f39746ee4b738d7638f2322ca25141628f4115864496b72dcc5ad8ac3171e08446844a6587360e3c5324e5d9cba32e43cf4e5d99722db636b880c965708541088b6c95ab084c5954a5f96a62b541cc8b5e8c8b289451e8a6b14be191450c4af395da2bec1ca8af29c6b11cc10445a588e6090410445a38b4a168c00880551c692efe72e83a1072e2efa72ecbb307322eaa50bce5d142a285c1ca8a1c9cbb39741d0839714c9397652e839914a9396e1cb8b569cb3136c27d4e57806e38b272ac4d909f5394e5a28ad107322d32728c4691c9f116423f4b6994962cfc1088b689c9b1fd43b887ea9c97208c724c771101d2a3e12082d904992816502822d140128fe1168a8e941b283451f8a28953708b454d4e3f980a05526facc211bea38fa723ce47005200745114e479996391a54cca991aa63922723cb31143e0cac5974c878462321a54cce471c562a64724ce4914012a6672086070c0a1a1c35284ab045a2a7c54c84d909e93926541832b1509391e5068ab506562aba722c4ed1be9342603b822b1a11390e0158a149c8311440f94e3f8afa09d2665c48b045e01dc665809a9c57113c0ab4b13947208b451041c5838a2c4a6c1c59b0b2a360a713c5b71af531fe2dc8c7f192938960a6815302520ef2589ce2b1c491b8e0e981cb0dc522ae589839516050ed61da87831c4e1f221dac7c9114622ac456815b076938f62dc84d09c77107462284ce9c7314142a24e378b72) (ReplayFast.packedGroup 6 0x10e46024131887204c200dc4390035112621c8448870f13a41e883868efb145c3be83bb04e61512552c2fb04992a4653f822f164104f60e5813c92ff06c44bf41e7838e079a220c1c708810f161c783c4825f170409746db839a1b6a47ec1d31cc51ff622d8b588dd708f43754705805e23f2381c5bb1c610dfe274837e833b03d40ce461d8aa61ff2286c4530a190a96152861c80cf049403347018b762cd237fc08116a502fe21c843b017d079e2d68cd88233079c08c46ed804e342226ac1c109a91bae24b8c308dc712e470146dd8dc61bfc0e686dc8dcf084c59243b782520eda1f8c6e70e0a0fc437646e78e021bac1f486e68e030fb41fb870087e30fc43814a0d897227860e5829913c128165488a810422281a351c1d31c6d13365878395161910ee21d844308fd08d62d586a2843b087425d8235099928061d38c9a93f708e412649f79a5e03646118049008e1b2a17ac5af1ae60bd24f5c3f107f60fdc46c49e18b7235f24eacb13149d271e1348c6e9363281450645198a320a1a3bcc64707b917562d685d482b7056c3bc499b8a3215124c5c5af05e925fe0d985a6878b00bc22b83c492e708c455243c59aa20f124afc4571ac924fe28c82828703104c208838089d7115c275491d86be0dda213c027084d11062d68c72887310e4220847e91fb115c5fe48df8b3216442a247c58b7a38e23cacbd317be2c6c1cb8bee8f27047c65b46a3894a159a2c1c31d0b061a8a2eaccf10baa33a22d2c0c3181904be153851905da0a1414181b9025e16942d341938a320a0c237819283ab0754704478d82ba32423c4c2a31c0d1df609483bb1b6d05f6006800b02fa05aa1ebc5a707ae17d23bcc1c707da31923b7c3f9038e300a044c089061d1d0e24784910b4d02ee17780bb011206fa370cab9072a2b0a08dc11b0ef91b7e237867c865b37ec349865d06591b6e2db8c6a8cfb049c6f446278c4e1c6c03287088c4f018c030874a8c3b077466545ff86ce015a2fac4e5071517661088ac08b7f10fc21b847a8b6711bc23f452986ce0c9228dc5190a51143e1478cd08a1b0e6c6ea4503888a0e2a27fc4190a3513ee273826482e718bc1fc854b02b2331433e85670da205cc286850f0c390cfe11f8208833b0af4132418f871e033e22b8dd4819303240c780ce82371e443b2819d049e067438682d70e86025c0e1811b0f2a12942d9411b8f1e13ec3c985c105ae1d0c17486df0dc216fc1f383ed0f1a105c2a9811b0afe140c27f84c30b4e145c28a833f1bf9046e16b87430b7e0fb43c68553082e0674386809709f61e4c2e082e90dbe1b8424e84af0962046c28a87890992169a2dfc19d0e1a0b5c630874289f7067438682d70e861d9404b87910f1e1d4c27d80630db513ee3c88753033a1c343b282d70e861e3c65687950b7e025c1f383ed0f1a13ec2a9849d0afe13bc29345b38bca1d4a0cec2d90f2a16cc124876f0eca1e442d584bb094a06742ec45b385ae16cc3a145d9859a1de22d9c3f90f1d16a625c8cb889f707442f244bf84460214710448785362eda1e5c4bb0b6e0e166bd85b086ff0f441c24361977e2bca19dce4507710ca62cf8a01050d0a5e0e582968613146414243078bea2e145a5822b155d0ad61b38dda816712fc059425d8a6e0ef20f0c1e112bd07d620c841b1cad07860f081f506a626c20fac1f5056a23f20fac25d03c3106c0f086c311f907860f089d5068a0c1a0f0c1e113f6115448e81f5042225cc23787c5060f0ad44d841f580f2009c0fa841b17fa18242ed836083c3078420c841b0082010c19441e1923a0c1c4ea8d9112fe01dc6b789e10612078457480e906fe24fa183c91d060e01e415a89b103c22ba419d437f84da262a0f0c02703ea078420d85cb0bb20d866ba809a8677118c01d893e83eb07d44f5831f8a6e120a15ac41908360cac72b89c684bb106c06c837683eb07d44bf822d0456399a0fac9fb1a72115463a81f5123a08c44fb849506a226c41d08dd50c961a1c27d855f1cc907d64fd8c7515d236444ea83071a72115404081f506c2262c19d86231ace0974232831f056a2f144b9433b8056115430181f307960dfc19d897287971154015860303e60d840dc85a1087a10d41bf89730472081c14289eb0a8611f21bfc21117ee23f21b0c081005636444ea83071a7211540f08d85057627841148223090e10f411c8973063e17fc2f38603183e07cc0b6821119cd0c7e20c841b08ce0c844e341f58102023c4fd8c7500562ba46c889d51a72115446f840d083626c41d081f51316361415d89e11962088c4fb86990472191c327864b12e618042f6860b0d0e0c7c1bf8c1f1b5207cc27d84f9023e0f2c2d9820f0b520d8445a41f598ea27ec1d0802b15d234e422a859d0b2e189c4fb857f0d32191c32786230bda182c6da825d03ea36a40f98293056a05b46ca899a8c4f32c415a825d1a76189a63ac9fb1cd2125449f84551cca157c1ac891d06a226c463a8d7113c131d61ca8dd518ea3952734c93f13ee08c448e8081030a03746704ce799ce23f2733c91d06b227da732c45909652ba607380e515d134e626d84d915d3262c6c289e0885310a4575839515d110a61d083971741109e03b81e39a7210a421381e3043d34e65fe8d390c0610b430a821e9a7334e45fe466f87f219ba731c5b10baa)))) (q (q (ReplayFast.packedGroup 6 0x455c42e18002305a148c001182903ae00080ea84bb00042d341bf800206fa0fac00100aa0c920f0c46d1a3d06e634283fc80030b8400041b3859a08920d5c1f1004e33fa071c43f086e11fa000c4190002097418e4001800223e40d9828b0832038c1df8d0b0ee9038e00089030356106447781b91ae223d41f583bd09b2149407141b983660a2c6d34001863a06e40d981ab042a0084145800103c2106420b83bd077e14943ba81f51ae2342c1a6845503e6181c34382911ada13d2148c4c509b20cac4df41b9908a0c720d5c95b03660a2c0dc81ab052203ec0a68d868523239449281f51a160a444a941b3863a0f240d9431d878e0c720dec4b916b506ce0de81b9035606cc1f880fb029a361c4ca43f191d624ac0fa8d0b13260cac4c843eb920623d41ca88ee863b07d418e43c98832150c1de431d863a270a1e3c001069e07821adc01304510d3648189b70656273218ec8f9065626b2188c2db04a90c2e11c824e85230cac4a7427785b20942133c4551cb105761ee802d1aa9053e06e824e80030004133410792be115c65a8df880030b8400081f7020e053c0dc85a104ee0a1c282827305b205743ba829111d5000600082e188361b0a000c00111d2041c22d847d020e14140a74001820e053c2828277020e105c00083f1037206ac2d0815d04da0a14170846f0416002400780110d8a2c3408b42e192d208544a5415d820e06f40dc81ab03661dd4422815d127604dc4ca427784e2041a0aec15d00023602133c15d0002105c3ce881907da205a0aec107083205741c9826704ba118c01d893a84cf05741c78393020e09cc497415d820e35bc0ae89a9073a09cc49b415d820e35bc231815d007624da0aec53b020f165c2ce83e7029e15fc1a48106829f00040a7815d1b25053e20b89eb029e0fa41f787e2829f105c4f587df07ea1f72083c10705c2053c6b88277073e099a13bc947073a09da170c391071e09de1a889b6829f279c1cd83511351041e24e8001082e106c0ae8d93020e053c3ea87cd0fa61f5c1e383c909721a8c18582d10f820b8c20d87cd09721f542db84190fa206e420685a109a21214357850b0a2218bc3ec87bf056e0a9c66f414f893a105c20d814f093a00040ae8d931196106c45a84b905b21b5c4504107800205740838d9282bb000420b815d1ad21f520aec4171b45041e4ed81070832230420d88b5063a395c4dd4107893a105c20d8107029f0fb40e388b30b52231a083c49d0002105c20d87d70f9a0d641a88913134a1434014864f0bba029404c897b05a2323418540a5897216dc3358c8480031cdc0008d6f020e02946d7893a814b06ac16b82dd07ce06cc39b818d014a105c0ae814f118a227c2ea872a82bb0b5c16e88cd191a22920a7c001037206ac0838e6104e21684135828505a60b5c1f381b30e6e06340528419081a106c1f5872d1142223c45a88c111061e3c0e482e10b5e33a40ae80b10242353a083c84500031cdc0dc84190356105c0a782770002251c1df83bd0a4a0abc0a6892504ea0c4449b84d901c62fdc49740e388a631dc6fc400181c6053c13b83e7036606ac39b818d02da06e420c8417077e0ef409a8525055e00040a685e917ee192c13a84f307ba0c4426c89a881c7053c13b8737037210640d580e30bd2192c08383bf077a0abc0a68bf710aa259a083c02b12cd038e071827702da041c01685e7136d038e20c841701c6039c19389e684ef0f9c0d981ab0e6e0634133839f073a0d4c4db4267928e0e441cd89371b3624ba0a7c737029e36c449d414f87ce06cc0d58737031a10ec05380a1069a0a2c133852b04ee053c34c89f302da04d40008c390d7e17a432583e7036606ac39b818d09ae0f7435e89ad06b627ba34cc3e7036606ac39b818d124a251c5fb84d7125e00bc34c8359128514ae39b89830a4a05b42954855936e115c18a45e787ce06cc0d5873706a60632279c5e91872192c35f83dd09f213cc22a896306b6253a26bc4d709b2136c62e89868a5727cc4ad8989073e115401580e509b634da13bc34d04ce0b5c39b816d13e624ec4ad8989073e00ac07281070bce188c15982771b690d361f381b303561cdc0c6816d13e624ec1cf8419082e09d44ad831108aa00ac4ee852b183e13642b085e70bd227bc300864b069a0d6c69f831513491cde39b818505ba044c42a8d8712b608c411589ef12fa218e24a8e6490ab10641df8918908b14dc36247378e6e211442a83ef05ba219a42ac845082e2182422c737082e0fd41f48c8d10c60b6c4224737882e215439b82dd10b51cde1f588568e571cac1fa8736930724ac2a1893a898b136426d89a91b0a260a260c59f0b2a131426085010a892e4e1388e5a95932b241158b92976f12bc258851496b30b5c12645018a0e1404224469988a60e6c2b08d970d31032e04b80ca969708bc5b04b3d8b6e134a0a7c4e9029d2c9620281631649015602a8dc4966b2c4c0c6449b8116126c1134b2583ae2cf2590c0c100351e1620b8403182e1e142d34443888611bc2368059003515666218cce88e311c46a04439887215620b2c43902c92c4e21c8cd28a2b10e428a4b0d887238fa2fdc4390bf52bce21c8dc095d310e46e4410b8872042a2e6c4390b99130e21c84c2958710e466d454f8872153a55cc439178104ae21c812a89d3) (ReplayFast.packedGroup 6 0x14aa1e3c0091be90af628e8282833b357411c8cb2813f09d425f88df08de067404f83c7009e014c5a786c5057a258c4d685c1083107d61ba80e103e91f1629a87c505c2106c24b85008f8b1174289cc2516a5062e5468b4b1671060e10a8213164d04ae4ed845b0a5a14d428288f88147120c21e89cd1cc9027e16b8b590316060c0bd8255047e028c04f812a878f0f1c48984e0833b0b643e288ab04aa144c6f4819d0d89279e24b849905c113ee27d8d0e93bb062470d49db897e11aa185c0dd061526b62e082ff08f2045e078826481b70614068c0371276045c06880db01d5244e2e0891293270b644c1c255049a034c12344fd9b7a091a27bc45d0b6628d2215c4fd085613da44bc081112b08f4711481d8fde1e6c5fd87ec8dcf2074373489395b60844509483d96562d0a17cc64305f11f7e2e082548eb729342b08a4e8eaf11745b646e78dce2892235c43d08b212cc23f846b0dad02e605c83648ea31d6c3ab87550ea21d3c25281d3171d18ee4f583f50fbd18e622289ac898f131c729454d915e129442342358c761a7431c862f107a225c11a88950a9a235a11ac4a5046a224a44bc8970a9a236241ec8610a9a20f243ec9c3187d03d60c1817b037d03c607880f489eb21f427a839f132515a622f84df0ad212ca281c66f13050c3e281830e878f11e41e349c3805e270a4e6c5150f8925a60d383728eef0a641468776900f201c400475f8ebe25a221ec43d086a11fa3afc75f10620a4c3b04913922609d24b3c02912cd270e013802b14e926fe70088309377325c16f49b78db620da3ffc7510ffe0a3c40549ad886e12ca4d4c79b0fea1fec0f387e8896312c402e86d68efb0abc3be44278456109a3fcc4511a95179e2dc8c5e82cf059c2f345fd838217f214dc29b0ff126965ed8bdf073e2c024cac19d04e9264e1c9889f17b1264621e800f041126265f1898797d20cac53640f581ea06fa400c8010f0d201e403875a9127303c44946b58b5e32fc35a487d90fa147c5ea84f480b304c41d38058930703cc26c44ff89fe09722d0c67d03b614ac2d0820892ff09d416a82648ebf0a64146875e92fb0a646ef497b9bbe1d9a4b9c115021a006a425c07703551dae3f58c8d0fe90a7e5918a4485370a6c42582990ed50a6e14d829f0ec125a63f5874b051e1f9a40ec215041e28ca0b2c16507bd204e40e879c8a13117c284480190260a4c43f413d823a04f23d1c755101a0a3c40042c5858a0b7c0b18c2a853b0fdc1fa87a2852f0a7414b4967805a29ba3efc3e90fbd258e0bd82bd05bd256e29189b1042a084c5488a3492a7126412e494f940e28841188a4e9297209c4a3cc8d1025148e54d8523045e288a291ca81045a2a4a144cbc312e62cfa099c1330a46097c144474d83b617ec3a6494383921c6249dce1b1b5524de0438de0841b1a84665820c82bb0e840ae492f835206dc0a6492b88b223e2095c46f0a5604aa492c45308ae2ca45b0420d88de08322fdc1150bf524665058e331565134622c8c67086615dc2b684d0820704dc081491384be0b7a25fc59f0b2a1512160c2c1097d05f616283d502f9240e13488e905bd23e626f84b291eb126447a42cb8ab60b2a258c4b1095e147247ac2c3044923be2628c5691d71294371400180020c32474c1d7031915e62b78578850b166415f828491cb013c10548b380ba0b7a455c5bd08f1201e1478806878f0f1c10548a584fa097244fc39d09e9147e27a83a110f913fe27f851f0891222e2b38c0f1115223e55b8ab10656283a441c39707422afa42ac4c5108b03cc62b4817962a0e5458f47e594ea29f41ca8a768af315e412e47d9831601ca3e9c7d3073a0e7c5d947d3975e0e845e4477587362bda3acc3a1073e2f6a290cb0916060cac50d451d8a4214742244743943e3622160c2c1037d1b5e2b6857704b90eb61d6825c8923319c14884910dad1cde0d381b5017e0532395c141028e06fa36bc31d09651b2e09b8ae28257082c589812b037d08a62408228863b145418e414b8286052c0df46c581b603440df46c3897231fa360cdeb04e91afe21c834283df348c0f745198a320a1c235847a8d7b11546eb40b38fce1fb43f880b30fc91abe2288455163d1a8e0138d5a835708c40d546998912309a2eec5dd0d322ad41158b888d3308b41188a968cdf0f644bf42c9859208a21f1c43907c519ae03c81aa8beb05941a0808c8bd30ac42e085448bcf0d041ef45dd950a2d441178b308bab2cdc545822f16b917360d38cae85db0bb409381be8b4f0734032832c817f043408a80be8b43076c05c81be8b3b11645b6459784ba0004516457f88ae37e229dc0bf048d126e11c849a8a57014c02781be8a17037c5b844fb95520e220bac175037d13d627a84fb162e0e6c57f44fb871e0e4458344f591562c72279c087037d139e2a5866e821302c425c8c1c80ab11642a781088003000402a4471800211c2272c00113ed02ee00080ba89bf00043a143d780020f5a26cc0010be912b600084ac897f000425f44d7800213ea268c0011a6901fe000807e898b0004272447d8002137a106c001041911e60008478827f000409f441b8002373220cc00109cd105e00085cc81e70004079440d80022b0a1f8c001151d0fae00087588793000436543c78002316a1a6c0010d810c960008b66863b)) (q (ReplayFast.packedGroup 6 0x210a1f0c3e1068e0f923f3c2411149090e121825c8bbb26c4183832b0bb902261ba835d087a02222cccc9b048e1b1471445698b3216442b447e58ff60fe43fa41a9838206a23f1c22d153d1f765c28077155d1f4e1d384f48f8b343447c4475881e104c20a88b8853b0a7423a88268c77152c70b420d842a285a0bccca5041903b607681788a3f147c1f3863a8cd708c4335479f8b6e1982122c497048905ce2d6817280b3002402c47858b7a1e12106c92f041904f6147813c8a3f0c4c28f463b8626227a281cd6b0c76140a3bbc895058d1dd666182d10cfd1d8e64b8553197a32c23a8c3f910ad02360d681b501190e6653c8ac707322aea373c0771a06313410f41ef804e07ba371c89504b91b865ff8bb2899708f426546df8f561ed43db88fd0e291b2e4bd8760858f0b1c12e415b839a056a122c24506c90da60148cdc86c70da41b145a18b42298a2e1ca51148a0e5452442058d2e169410244ff96322fd41cc8bec82570eac1d4812a85fb164c27f8cd684130bf42e14111822208221d2c51107490a7614e85448d77071c2124473804600b4508420595320814239804f06e502f605e8b208bf7137c72f825c84cf354c22a8c3f19f2099a098c0f109ad023604681308b8f115468a8c3e8b47106c63345018b4614042e345e9898a31622e3cb451699168e5af8997169116865328a55072229722c1c4fd1c5d151640988188a3b1b8c40545038fc60fbc3ee44ff8b32167c27f450187360e3c5ab44fd8d76133a279c6c50d2e1692274c1770d41134e3ea80970e590d6e04382c8858f1264163835b09ad13063f288830b462ac223ac3fb0f3d032e0e880ca88d734343954441832a110220bc1dd1c49029e04284f28143029c05084e887af050403f8ce081b70b7406d436f87120d821b1c3a907ad0bae62b8360851321346ef8866836f1f4c576877515f506ce17589531b7906a60e1870e82b707440e3870682ab2cb45b1821114710446008841881b720043bb88068167015c23a409f899231e42d2407584e6054a033c067013e06a41b7406780ea027c03383750512095412781dd0992055436f824680cf01d4241809f0512036c0888e0f00ce3154270812902b60d8c25582470165056e06e811180ea120c04f828904aa093c0ee85c702aa04942708363048d042e236837280eb07ac04f81a90512054c0ad806703b6105c03a81110216022c2354075813e311c0d4815b03b606dc1d9848306c60a24033815303d6140403a845d0366027c62381a902b6076c0db83b301c60a240338153082e315409180db0982134c1ae83e7168e1dc427e87ea8a030dcc04585fa80eb027c0a9803b00e9134e62783471b1e315c1f044c190461e7c40686c3102901d604f8153188e06a40ad81db036e0ecc5a380670512105c06281eb0bf624645f38075035506ce0ad843d049206ca1e4c1eb13ce14020adc1b70906027c0a981a90512036c62382550792093c0ee823d0766134c22e815b059e0624627835c82b7171c07d85030fea1fdc260879b0b6e0dcc0ad833d0fe5140e1e48b4709fb24641188be689a710f40f5851504e617a20dbc09f02522df462a8254835306a40db815489831fd43f387f10e36160c3f643c983d600dc04082eb09d20f22186c30111ea0972144c1a71811036e04f82891a1a311c18680da88d706241c6835c8513027c0ee85c702aa049414443b388da00021b7ce5108d50d8e25f845b1c250c3623785a104a90b865998a87045e2d52144c4e101b509e61078a3083eb13242d280c31a61027e04f80a388b210ec051409f813e07d4189845d08fe11bc06d87f50e961fdc0e685b7084a09e4349865d065e0dd431341f585120dd414480dd013e07d413c80c501b601942958a69141628944258a3c8513038c241809f0876189c12a824f06ee295c2e084c9051216941a3833d14ce289466a8d1714c2308450c4289887a120c686846d0a0215145358a250a2e351c1868395002223bc53042798fea1fdc3f681cd190107f63fa881d0fed07d63b387690ec616dc25c84d306c61ae2095c503037d027e04f8351013e04ac2958353095504ae04f845d0906343406d812b051212ac0f581f511be10f423f8937139a106c2e08255069e0dd43a881fd127e097c48141fd90061e8c40388eb0ffd07d60f587c483d3106c224412b86a6027a06dc6e716d1027e241809f1a1a04aa04fc1f50a5612ac0fa846f0906343404f850708fd027e0f480db013d07d6241891303fa343437384ab03d610f449b827914d207d45ee4279895610f449b8c6303d634341708d5308a23904118860915562464326846d062a140437088df076609e40df80e104a90b8621e8d0d168e07d6236850111be09e40fa825484f3170417f85970a2e00020fec4831a1a10f426081fd14d208b451e86ff1b4a36f411e82e1057614720fec4831226130421e86e700420dbc1168e4109fa2e043018b6f1b4a36f4306804104660aec0fe827917310dbe21e836f17b913f6373895f0c0e18ac21e822d01ba149412a82f105ae0b34150893b1b7a1b2a260c43d168e0dbe21d80dd06ee093c12a84c106de0b3427e491394962eb400b832b08fe11b45da48ab86ea015a23acaa90642372c23a82868d8b132406182468a5708e412682cd044a2644111451d81b609d220cc00f02d6) (q (ReplayFast.packedGroup 6 0x19dc2ed864d00aa2e9c0978b9b005e15fc0288b9f00b2290c1958ba3173a053c0c78ba1071e2e941ab8aa10462090a0c7c46d01de33f41d38327086e155c72b836d0521053e09f86090c9a2cec0978b9b00b2290c1958b9d174615fc4c68aeb08520e741d38ba51cae0dfc1b684ad0779016606f813f0c12193459d812f173615fc61e848301c601b45d18c710776315c2144051967604bc5cd813f0c1219342bf8347174a0e745d18aeb00a231c45214051887604fc304864d025e2e6c1a58aa1068e2e9459d8ba3031e2e84029805b0656053c5ce800f00a201646a1414f86560bf45ce412f825e0d4c550412f80aa2e9c0978b3b08a204fc30286a50c0619dc1a2834f173e2e9403c8c1307ca0fcc653405586a201541ac8aa080ab2e6c02a80c503c9015659d814f16ee08ac047813f0c12176c1a4805483cb014c5b28b9b029e2ddc59d81e5148601046f9842683cb04fc301860d00a62d9406f859d173a37cc31b414f827e1824326849503d62cec4c684591cca0d241aa857f174a1d8c1c7839d17422bac610843f029e0c3209fcb3b027e2a845608ba706a2257c5cd414f84ca132a09fcb3b01ba0d4c5cd84570e0a0d645d3822d16ee02046d58dd715d504be59d8353154208c41a88ba680fb00cc0a48e2c80ab2a8459d86a3173d014e02a80530a16290a029c05500a635e4550405588de01f411c8b77048208cc4c6812f1542053c5218067027e2e9c6338055095904fe59d8b97042a0084228822d17fa180c30a81e506962e7a097c07d04722ddc11980531486012c097813f174d04be61a80df08de319c12a8055025d026e0a3809a829f012c2858c37006609d209fcc37167600c43468aa0813702241eb407d80fa053c550407d994a290c029c46f00fa081c650825300a60c24241407d967604fc5d38231004208e403e8b770c36185403b85db0c06026c0318ac084a7110c17d825288872cec09f8ba70042031459d82310886026c2eb8615154a01f6119823900f9110e03c8077173e126c5bb413f88de393a03ecdd116ed01a6018860f1b5601f409f806883d3116c29b8e4d0ae615ac23e81e882bf06bc0af8442892711742d94487898609421d6c5a50d8a13241d68c9a8247048c0df44198c8a0c521f4c0b307710f960138d25058909165a9824504b90546019815082d70b340b5438581be019a1b4c2fb00cd0a1614287b4865b022412a42858f6e0cb414287b905ee1cfc044871503a237ec34d86430f36121c16c87aa865b1eec14287b905ee1cfc04487150a4e13c43d7428585ee1cfc044871503a237ec34d86430d2a1784347862f050a1e9c19687ab1a0e1b7a196c2d905ee1cfc044871503a237ec347862f0d2a178434d8643050a1e9c349867b0f760b343d4854b05ee1cfc3dd85c103ba0b9434085b7081e1ea43be87b10a2212f42c7831b097612e43d287ad0b4a0cc419e87b319d61e32142c5b705ee1cfc044871503a20e1409382a918de095c19681dd0b8211e42a382850f520adc13481950c650cb617b873f01121c5467487aa85ef1edc3da84190f7616b40e68d890d36190c196879b0db60bdc1f287a4865b1c5403087b508321eec2d687b71b121a5434f85e10d2619743cd832d0db2133c654832f0ce202ac1b443cd8d2a0664641432d8e2a017c3da81cd0f6e16dc2d8832d198e0424347869506361e943d68a3f0d0217842d285870db20cc419e81950f660fa41e6441985b21ed43db85b71b121a6c32181cd0f561e6c17bc29905ed0fee08f8e5c87cb09243d543858f6a1edc1f2873f01120e1438a43e58f6a1edc2db84b51af636221c2c5b7096a0e121f1cb530dc50f862498dac874b29c453d822d14dd0d964e1896683df05bc0f7429d853a151219dc07100cd0c3622c831d18cd0bf6236852885db14fc24142c7871e15fa162c02717f909f61328d050cfe12540f586d704fa169417e800f05aa32c213ec49503d633341b2800f05fa0dca132c4c90eea0dd412842439aae356c1af8d7480db0034008806c841b09f412141db81120efa0b4c61d08660f8a091c3ab1089022668680df011216d403340898906038c04481db0a8614dc27480d30e5606fc09182ed05a619b20abc451190e2b02044c0df0b6a022403341418b420854280412182420e92094c20d098d049609882748113037c04441118676020a05ac0b507ee0fd43dd408981ba0222075c92502ad02d643383fb0f69022604480d301d6050424185310a7a044417480b482233434126843d0e5608f404382c904b903ae0448df103b6389429b85310a7a24bc1ba80eb04920c34054c0a91c2503ae0ed892f1996093411e82c704e902de4118c8d101d02d60ed82490581022618f8d0d01a604943958089090616cc05a846f0a6234346f881db016e03ac12482cd022103ae5f882c5095902de0b482df04d209246558c50816b120c2378d0d01a6076c07582d917e212b42a985550832271c10540899a1a034c092872b028237c40948265090610f421d83bb1cca0dd40ed8e57016e022405a874c8113102c04442659a160492094c2d900ba260a092cdf103b605340928ccb025210f42708e5113263992094cdf103b60534094812301c6315c68686a107663894665827512fe099415f82cd07c212b42058a0309ea17741f243e18ab60f821f2c857191a) (ReplayFast.packedGroup 6 0x224250808905320a343b942cf90e60b3c6468870859f074c3938873105a0b3c43782d705b21ef420d8874859f074c39382cf05a21ef443a80cb812e1104065441b812e08da1fac111077d074e1fa81d3103202243a981cb1036324c320827b84f61c0a0e9c3f50112074c3c8840d92fa232a0e9c08907ea074c2068299191a1e3a0e9c1d303961e3a206c3f51c5e18fc34f864104f61c0c2f3837511690fd6044811b00a2228c45081cd06ea320444c43f3894a112a1f7c4511a990fae1d2822f04622b321f4c159056d0f8e0f58227045608c41f14125824a13fc020839116210f960538b5287c72b945c883931715045e6868116879334341e441e39a1a078a103cd0d040d063e686818e80d3343403440d19a1a0342053cd0d014d07a668681e8875b34341d643db9a1a0f8a106cd0d04190f5e68687e6878b34343bb412b9a1a04aa1b1cd0d06c50ece68685e88263343409843999a1a23ba1bfcd0d076503c668680f086d734342b440f59a1a03d21b2cd0d0af100066868000829734340a5431d9a1a0c7219fcd0d0b2d0a9e68682a68673343423843279a1a137a192cd0d09b10c8e68684ac861b343426b407f9a1a01fa184cd0d09890bf6686841a81e7343407942f59a1a1032177cd0d07d50ba6686832484bb343412e41bf9a1a06fa155cd0d10a9048e686812285530cf42d242618a0633b44f58da1119108de1fc81c719c62e5463e4193873a064a0e4c1c9197505e6093851b18de0aa40448261065a17040ee877d04d211bc1558179009e328c614824107e211e40b583db013e0dda112c1cb0a1d086668682f483fb0a3c35a41f9867a0dca0efc6470ce1064e1cd804082af3434248410f849a01441274019803200440878b34824b13fc1cf839317dd02d64d28759073a2fd2028c483055a0b3406f806705b20b5c1ba80dd04920ba40f1812504d2064c6288d0b087a089404483c718a6077c4ad80b500a208da05ac089016a08643b3815703f1077e2ee81fc824b0ba40ef80d306ea120c15680df00ce0b3412480a90a6e170404483bf02560fa409242d59b7e12942d586b0846f086442b408d807a02320fcc08910ca20bc3b3883500ca07e430886130c3e18a43598236843308640e6841f0d2617c407b89b71055086604487690eba1074622879e83f30a4c0fc8218846f08dc2c08660849700440068c36802b085460d400f802a003a11cc451061106ee0dd82388137092c04d41b1835e06c20f2c49703c904fe125813e8593113c620409f8186027a162c24b09c90a461fa8290809f013c19f41a986260d920bfc1c7035105d60bf824b02e905ce2078172801f003c2fa42a78aa61e12148c1cd1991089e1cc822700820e4c55f422787220e7c53b41eb94be07ac56c839316ad07ae1c8839f15a5069e06f81a706d209340d3849506d2341404481eb047a019c22c867f0dae12c428a82b2834f218c0d3823d05de120c2b684ac834f2a9424a82271986069c63d80891c3637ba0d3c2dd10c505ae16b816a82af0a4c0d34051850a02d43a8885a80832c6c56c805105fa0b2450e8291061a2c1c0208b1f046213ac1958b0b02ae11b45878367068e1f4c1904051854e2c3c1868b07059228740118041163e0cac585846d02ae29f41ab8b1d00a20b14148c2150906150c57d405186ae2c7423683af00822c7c1868b07128a08b457380810dfe2254148843518c636f407a82bb169e014467d83c5162d0b16244844f17fa13ac30186050cee1a946e984f507de0e9c199835f0641055e0208b1f09120b2450e830d160e113c11880791be22bec10a8309058a055c1f28b1d0c06157c0b6867708160f0c65342a7859228740208b1f061a2c1c1958b0b08da17fc1b38add064208441a58347074e29f428f827d846213aa0f1c20705b215dc2b682dd05aa095445984ad0b45010602080dd14fa037c50e80c5061a2c1c56c8457128a11642d98b1b15ba081c1088375095e340457384d10ada07942564041854e0b2450e8ad9042a0a2c22c835914fa0d24587807908760c34583802f128a16cc56e804100ce081c26884af0aee15b4256851504fa2b9c11581e304660cac2fd8b0a84fb116413e81e4861b2b641a28b0f069e2c741a88b1f06a629f418686af06110c361648a1d08ba08442d98adc861301e45608699091208c41f283f302ad0bf606e8a7c85eb12b4192806685930b245fb8b068593037c58d824f046610f424180e301be30a4038806d062625141dd8c571a3a0ddc2d2836b09920d241a58347029612b458f8a7d09ea19c432386151ba20b2457342c1868e1692153cd7715f5099664d86c506461662085ce11021611ea129c2530dc22f22129c253177a0e545d7425397fe0e445d5418782920f0204dcb2f030e026a103c4590866081c23d42458112392a121c63b05e908e60428244843b0ac419642078a7a14c449541e5847a11820d8c1ad03620b020a8c08902a21d3a0d3c889106a221c43688790b5612942a5821c82a3203c28e880c829f1704153899a827f061c068c09b01a102760f886090bb6180c33b8027091201e419c8c89013a0f0c6c5412f848e14ec0d381b502a1040e0258035806a30da02cc2150205015622a8021042a07ca029c20f1bad014659d805316ca01441088a43041e142c5cb40519676263409f86030c12))))) (q (q (q (ReplayFast.packedGroup 6 0x3be2088413081e235420188d0808b1054209804480df00241d08171031e03bc0cd806f0876045405e846b07a62eec61083bb0b7d01be0cd83bf074e01ba0cdc4150822103c45f8403117501be1a385a500de0dcc0cd805d04ed066e0c8819b033e103c3cc828d06ea1cf2037c3c10322066c0cf840f01a60dc403785bd0f320a3439e418f828e010c004818f000105c60a38043001200040b8818f935e014c0148c11031d05c60048043082a10440cb81910336103c0d581c90f1622ec20287cf020205c42fc85f10272019440a41c98012000402181ab0b1a10440c8819f0b0a103c1ba81c9080a0bbe39a82d191ae307441041c9881e0b44177810103920bcc030872285e7129404b873885df0bdc25287e08393065c0c8819b033e103c09c85ef0be617dc2f0817103921c62168c58d0b12103c3cb82d50ecd07fe03e83a711e20cac4dc41ab835613c42c68191033e1614207808907761cec46d8c1d104906ae2c68191033e1614209840f077e022439988d3183a207a0c0c14b1879051e0218001069e105403dc95d03e2180c33b8d57068a274a021c0090002113420a856107360e441cf80430006269c1a2803392ae00cc4e7404387361584226841513560d144ac803313a1000e00080090ac20f9c226808f082a000c021814712460d1403d4147882a0d1401d843719fa254401989b8808700fc4d080ed06b9000e2b0844d028e25342b08231004e163420a8191033e104c0f88c890c061814216842f0ca21a942e383050952000c02185590355051e1a284151a160366491807b926600ce11886cc800300fc0048001136600cc1a789f5073e342c4a04033807e00044d984150822342c4a0834f13ea0d144eb80791afe01ea000c03f13da0024229803f0066272406c89e3074e03b44eb82c905e60e6c4a08c5913ea2eec21f83bf07a6051c00040ed874e0d9c23a40d9807e0024229839505920de44eb8653068e192c28689f4806700a40048453007e00cc4f183951aa20de2019c03f065623fc06f800908a603644fa81ff074225040a4807d00d600cc076818105dd07fe208840f059223141e789d681b300fc0048411081e14341cd864b0d0a0ffc0b6816f00fa2502039c3d3024501be18483b318420ea41e8825c807f0d4419982d1001203641ac890d00e624b41aa89af1b86199c33186530d0a172421d803f134e0e441bc403f88b207fc4d089af071e00fc037415784de263a037c449091e055a01fc41508261194182803f008601bc476438f8822103c2228437071e23b403e816d0802157c259438f886e10542098043060a119c18ec5b312d507fe67e83a703fe10fc2228437088e0c841b6831d07790cce16880d90012114c19982c9072a0e6c1aa8053031f277c1c7818f13890e3e1958c7111f50cce16880d900e60d64004890506660e6c1c7433386660e3e1aa891a8707037c4704333882a1044209840f06fa191c32586510cee1804342833506660de41fe8003085a24542af830503fe243a1bec57f120d0b4606c835106b200241aa89ab08a6389c164891681b301cc1a8834906b2002448889a3126603641aa89d281b31044207850d0736191c32586010d0a0de41ff89cf02da0b444dc832b11e201f406c42d185a20e6c28686470c020de44e7855f13a207fe31c8cfc80e700241ac834906a201ca03dc411081e360a039c38303fe2434488845906aa0f7448d86470c9619dc342807b00e624242af867e83ff0e0c208840f06fa268c1aa83dd13a607fc325438387420e7c1aa89ae86fb0df422982c886fb104420783551b8637dc4d741ff82de07fa179c3a105910b46208840f0a1a0e6c35442c99b8630b46ea40d988a600a418a86470cee370c4e840cf8c161a2a039c411081e0ff2029c39b074224f2004c965001227f4029890106a226d41a489d906b224846e186770c8e0cac4e5835513f2033c163819313ca063c4f84053801227f417989b500a6259403989d906aa0d644fc89211b8619dc32380cf058e064c4f28e2b13e101ce004834913f9014e4e5800913fa10542098359069224844ec8dc30cc6172422c85b3008a25da01bcd570c2e0b22004c96501b20df44da80090656272a004c009124208c406c8021082a00dc4ec8d57074619a40318e3a806f03641be89b508da27c4004892104620d9c2ff8347064225dc4fc83a7042213ac1c789e48013002430186771b8e0b42004c0d90042114406e800917fa08541c1400981ba114411680731302002401b8d5d008225dc02983839aee267a1bec37d06a624821bec45d06fa036420a8d570cd216cc30585d912ed0df61a289d881b3240406c8921046210545fb89b506fa0d1c4ec8d570cd2182c6a4437d97ee26d406c8921046227e44f88c711a2e010206cc0d905a30d2c4ec40d98062036420a84110826122419986630b922dec1be89cb007e012c182846712ed01ce20a8411081e08b41a5898113b201cc1a981850fb212240b689b513f20ccc0c9848c851b01840e485df0271036e2a5854880af037c02b80dd011201443af80db13f616cc34b849308b2177206dc05101c610ec06d81a715d2260a06dc28b00a2022402b875f051a28d425280da80af0b44069828b00ce0dd402b81d701120efc08883b90706058c09143f5880a0fd2168c08905162aa41df8066851b) (ReplayFast.packedGroup 6 0x35641ed4055882a103c0268003008e1f3c04b872901121e2c0188313000213bc2c481970b0a0d742bd8054809b013420a840f06ea214202ac8bf0bfa38d2026c03106260004209840f009a0ddc19e835d08be21741b5834309c615ec28484b30a2e1704193404d80620c4c2c68415081e214443288470e460cf41ae849d1a5901260198003128205bc4fa40478002011c0248a951b59012600080470af61274277858d0b1210442c2840f11ae23642b186d50d3e36fc430404782da0004208840f00920d1c202840911ae23646888003006200a44f689d1094a011a024c04906ea00c4189858d082206440cf8585081e0d7419e82ee809300cc024834700020154026893880ab103c20a88b5006200041ce89e9009b0b7468840498822103c20a88bb02c611d401980310626000427785890322101c45f840506ba07540c6849d0f1607645c9889b03fa220201bc9d1006e27b2018c031068a00c45fb800108c636640018411081e27fc024834f0b66015449988f113a625544b6816f042208c456086030c12194430085db0d1201140268d03080226e44e789790abe11b41e48d1280ab000420a8411081e355c01b866712462574342816f0802157c029cd1112b101260008049087a36b2024c001063e27b2018c0030002116c2d9896b00a6268c6e186630b9201144d0846d08f6253429a852d009226cc01883271cc9014e000805307c226ca029c00108b611fc000845b0b6625ac241846d1342011432c860b000214e44c7894d0462083c706404d87260dea024c0371345011e6e18c191a35010e2368d27000100fe26e80e90701000e0018905006709cc00040318af60002001c0fb0002000c48d891708b6344429b855f0af6247c004890d191e0d141e0808906ee042c2da85cc80131044207839d005a113c35540038002245c2be8d1080030004001803100120d3c48d4009800200c40198905007e247c0018009073e33941a289108067342c001403186a6000e000803f0012000c0188033008624344d989af073e24b44a680470c0601540ab40478cee0d2c6e389a2808700cc0188003007e00241cd839500a6389c4fa89df12ba010c30186770656371c4e280ed13a5010e02a826f133100ce01880030012011c22980230086013401983150092193c30580548067000c02380310046033c01f803313e90126004803f00f609bc4ce40438006011c0188023019e00fc004804900fa0cac300806b06f20d2c06c83dd0086278c3278a010c1625d44b082110d7901f60238031004600242298647062901ae01f8009138a01ec4e4404d807e00244ae807b12c1012601f8009127a01ec4a04047801200fc4d98003135e33944d1800106962432018c003000200fc0048031121a26cc4d7804719ca0d2c4d14047806223b400189af000224340778009073e0e444d5892d008e269a018c0ef0006002408a803107360e540298e2711f6277c023c06b00fa0124023817480630454001803f006227d44ae802f006700cc0a34031822a00fc0048171005a01ec47f89ed007e0024016807b01aa25d4018804d139201143288778809b10ec0018411081e0ad40f0804d02ca23120b8c0ef022a05c401f800912c2256449188e31bca01ac6998683009a2524328804512a105c601f8009005e01ec4a088ff058a27b208ac0090006000448d839b019e00bc48340ef81de0374000838281df000c00080ef0002002408a81710736037448d417180460024067803300f6051e1a589d280f7114c03d4115800200fc06e891e81df037448640d98012114c18a864b0d0a00cc6f289df13a6271407689e8819f00242298001007e247c48d807b88323792021c03f001227b449c89d1005a0e84019cd9d1b8d000e000803f00120d5c1a3891f121a24446e386690cee182c32383dd120a0df40008009072a245448b8907000200241378189121601f402a88e080030024000844d0066000c0148c11062a0b2432586851bca010c4e7834713bd010e01980030012000422682c90822104c207804300f60d1c49989d1118a230420281fe80f700a422683150c961a146f2864f0c160b244e981f100f5010e00480010066000c014844d062a192c3428de50c9e182c1648d63008601ec4e940438012000401980030086391c20784051c6a1f541ba82f310ad010e014844d062a193c3058d630c961a146f2804300f70d1c4ae40438052113418a864b0d0a37941648411081e274c46284031199000e01980010012010c03d8345069e000c07d80ce8007010c03d834f068a274c06c800313a1033e4aa89d3126637940678d6281b301ec02180330002002406c89cf06f219d43398de5069e274a06cc34500f7010c4d180331c8e0cf471a40438066002400084151aae199c3428de5008626bc208840f118a100c46588cd094a215a021c4151aae199c3428de5069e257401bc41500dd00ce0008009082a010c01980371c4e01ec4d74037806600dc000406f9aae36343344037806e0d3c4d540378b1a10540c8819f0b0a00a4037834713a2355c1d180370cd23074305870512b101be118895880670024000844d082a051c0b8818f00660d1c4d186cd04622532019c171031e0024000844d082a00a460883a101de00cc08a834700de036208ac9bd126a0cac63888f2806710541a383a70065)) (q (ReplayFast.packedGroup 6 0x190c6258171109104ee080876901120594392410190ca04043fb897d05ae2122080c28502ea21ac080884902ee20dc147813b10b105de0bb886902ea04040c0c78905bd05de0ba886b050a04044248e1910b104064328859050a05d443583f903820a4408086910bee31a40b44175850a05d443288591c3a0a54145828f107e381c41b417585b221220b8c6fd0df6129c0b4c2cd107d05960628b8c82c701b406c839d060d05861fc84a7012e31f20abc03f090501b62ea806d045a08c454e408586ce0d72022c593008900660068018808f06b40ab400f8016003a017c085008d0086017802082bf068c0d8415782c2057a095c12b0555055627a81d282930bec29141478516019a0a2c1c707f212941f985870edd050e20b83c0821726c4291813701b101c65fb815280db2b141158b90807f00fc06f8071028601b428385b3055e042a036c0df00e20abc0a1843d185201b421d88df097e11e461a8147028a0bd40d78255059a2dfc127414781be01c41578143097e237c23c80e300da381412a414381c6037c03881490a6e150c0a18377028e13241948371132a06020a3c0df028e0b3412a414781be01c42a18537029201b40bc830d04e904be2de8bb704b9049e4ff81a917ee270c541802515a1048e00b81e30a45045641a8ddf1061016e23683ae802f005c02d8a4b01be0954059833a802f016c52580170217037c21d8c3d0906384c21e806d1852093c3ef851507b604ba02dc05b00cd03ee61e806681df0aa41bb402d805e11ca00fc02d0056007a076c5370a86342c22e827503da03b416682bf04c60c8c035848681db150c29b8d0b04ea14f41a2834f08ba16cc27d80ed08fe30cc17e40ed84ea07b435f83df087e06b428c899481d3039c2f540d987d60e9456b822b15c9035669586bc814f029c1e240538a820822026c96906ed008e1dd8c568023008c008834f15d900460088af906aa008a008c02300220d5c5394011809a284c1898010809b01342418c3d1a3a0eec57a404d890630f41db8af501c6037c036843b0626008c02680530cee0bac0ef404d80460ddc1af83471aae2bc2008c011159d008e0268a7301aa2bb40118acf15ea120c29b81b71a8d03560268a73159e2bdc1a88af901aa08e41a28af081ab11742d98bf71125008e567823100462be205acdf31ba101361ac804d063e2bd2026c35315da2b3c0178af715f201040db8561009a192c343842b0a4a120a01fc0df0fbd008e11580b515bd0046576832b15de11b40088e4f15f1004606a8aed15ea0cac57780111a8e08b40118ade802311b41b083a7007e0042011caed06562bd4577846d075e008c37583e5064612046318937037d008e576832b15de2bd42958adb0422035401182ff01c2094411e80d90afe00441b040d995da115c327860b03e5035602d831f00cd033e119810e802333ec1d38011073214f41de40b5892a069c12a82d91cc902ce05980a9186902ce0258d44815307740938db2813f0b041bb408d9c3e2cf2035c06b1ca2037402884b5011202341458483154a08f4151805d095601f471e86cb051216ac4f08065137e211a046c06b070901f64328c8d109101ae03e805101ba37c403580a917e2079423484b501be02241198e4f140602344ad85230bba02cc4018a3f0f4502362cf80890ed628d4046875f00ae0a0c12f88b2811b05543658a050d1a378a03ec051151101ae0288bf101121b7472881c51be21ff406e80d301c211a42cd85950b3e037c1ba81e501c601ac6858177067e01f4134828280fb05dc0c480890246074c12985dd0ebd01ae2cf808900d601f44ca81be80fb06941a3834f011a0efa035c06b050d01ee1d583be80d706941d783f480ab181c21785d08043008472140538a6e1ff424085bf03d101362298ddc809307d412740478476088a022c28108ee082c008830c8087301c2d8403f86da0c82004c9830012093201bc23d1c2900060008484806700042e9403180020682004c3d70565000e4d280b503262c62000c043006625440198003008a00cc00183531342270401b89c9000214dc01889bd09c639342af800904e624c2018c03300060d4c4d08001058e191c3008031007e24c41368984808b0d5c4e24033808e01344d58003069600dc02380330caa19944f68dc713a100ce023832b008a00ca023c06b000234442af8037000610442078357008e01544fa8dcf009225d44a08045073a06e432b404780060d5c035832b000234442af8053008e01ec02286550cca371c47889d300920024499407b91ce25c40248009124d01ae029804d134600dc4d9800108b6371c33185c9008a0c7202ac04d00aa00dc4d94055865600dc47f40538696000a026c353000501260008537030d011e6e78000806f0d640014033800623dc06a896e80630e5c1bd400380061044207841511760dd439a8191033e16342c282d0800700c42018355068e00cc00180011a2200da019c053000100c6023803106260004026803319320cf41ba835d0876117c1b58169197a0d0c0d78cb109c62bcc1b9804900aa0ec462487c50b820b7a02ac589032e104c20788910e66234c04f862110ed012622f8571095e0ce42244033809a011c0018415081e1f3c45e80970e5202243c5805506920d0402484a5045e22fc71a8033000204042ba89291272) (q (ReplayFast.packedGroup 6 0x2ac052801d069e0d4c1a8837501be0224009810b01b201b408080510ac20e7c06282dd01921e043a287970d861e2a064cc8d023503163cc8c8d0f0d004e1a78353002623a421e89368163026405b401386a6031412480ab014a00741a783510d8236ec05885910aa62d4c009832502c2074a058c34f06a2003404480b0818b02ac006834f06a60d44028815f11d223d404486c10163162c1e040ab9be20032052c0a500a21daa052c07d01120144052828b09060a8c365803b022a047409e8cef108d0296028801d06a60d1406f8089018a029401d8a21140e19ac52340a5811201441a7835305361d7c02b8285014a014404481c5050a043c21d80d300fa0c4c06f806b08ba124c21e8219048e0af42a382c304ae0cbc32d865f0c5e190c1f48c931071029610a82130926060c565816f14fd00ee03286ca801b0d3c1a2838500a201ac3ab84830076038c1748533001a04b42a989ba801b0e1468c82ed071a0034685806b069e0e6409281d2813312944a5401d803a01d61ba8051008f022405b8151191a1d5440a81cb171d007600e828b06a2037c27b401d803a014405b8375011201d4023815116e638bc25c864104f6205203ac75519161d3a023c1cb02a1007600e8df106a2037c534801d0076124c1a7835100ea2d741088b748077117423f84830a66124c176806b00a20d3c1a9834501be00ec023800b07b6260a03ac06b090601441a880890132028403287410f0201d41f682a70efd02860448b6a813302240e28583011201946ef8796803b0d4406f8493146a0d4406f8353154e0d145dc804d069e0314527801d1a1601e45e38bcb002205bc04c85db0c121af45a0407380e60e2a04bc14104a501de00583da80c301840aa400780ee001c6e8409584ea0b3468740938f2a0002047cad5107901d63c38761028a1d02026c04d1a320c7c07d405f863e3464033404d82ae0c7c68c8074803f007c5684043985e30fa000c2f10002046c052804310ae018416b84d3011e03242f186b9009a0b64466404d894a133a021c001011e0bc408d82d7014a01340ad85b10d2a17840668199011e02942d886950bc20004178811b05ae0ab4021805f059e024c2db80c9196e025c3ce82930f7e169c18d80ef0221024e0ad812f0b621a4c34a85f10cba178434f80cd0192066405580ad02720a1437b86f9012603f42e284cf0c8e19c4197405f82b602bc2d886950bc20282021c0a5011e010c1e582ce8087029404785b705e2000408d82d702b617041198043050a1fbc429812f0df21bdc08f85b10f261b24349868f0d2a0a4c42785f10c5e178441984c902720334166847901fe03f40ca80ab015a20ec2a385cf0b960adc15c86250c32096c217821e8087029404785b705e2000408d82d702b6170402186e50dd21e743e8805f023e16c43c986c90d261a3c34a82930f9a17c431785e10f7e132409c80cd01920b3423c8195015602b404a87c10a8e34f407282b6808702940478c61014a0b5c17880010236023c16c829d00862042052c72105ae1c5c39682d90e62051404740a1809a033201fc4b905a9000616b808f007e07742e08717049e0b643ea85b702f21efc17282850fb6129436783e704c202843e0877d0a961f442888001096a12e43e680c3067a0aac279816716a60d0a050cc9719320cc405287cc807f093c16c816d0142216c398808f119a318413081c702f2221415880b1007e019a058c8cd011e0eec07788c306360482050c179011e093c11980cb014202c42a5815919c605143b782370c6a1a3c34886f70df220cc24f84a31ba218bc2fb869d02e6186467a84b704b210c2065c08f0fde051440c40a1811e0284058c72d10ae070c25280970bc902860478145059a20ea047c0a1011e233a050c1d302d1023e04787d700fa074c39780cb1195023e0e9872f05ae228c0e78171119e16bc05087911196023c1f384210d36190c64f40a185ae05d4451408f811e0b5c451408f919616ec08981d30e5e05c40bb80a1118e22dc0ea80b1011e19e2050c171119616ec08981d30e5e10ec0bb88c703aa023c05080f50da6030c1674177919e074c39781d119e60be434d4175881a02da0b8c1d3062105560e88d89079a1d0a097cdb90ec9014e27d84f4801335dc1aa8e5101c2034c138826f06a20554001800900a604aa004ce5100a2069c04485770ada0022001c00303a5002621d812f0011056e0bf815b128505860f58231044d0136026806500c61c32026c71d00c21d4a023c46d008e0634474804c816f02dc0b082d70f41058640d882307ee05c438f81c30dea1bcc20f86910bee05d416682d91012058441441759036208c1fb8e4882e305c4028880e82e33234411416985b209520b2c3a71bce33ea09dc49906b504060c582310fc501f609d87690202217c432807d02ca21ac42c829709e22124166883f09ce05d203ec17102ee0a1403e813b0ed221940e685ad19c60fe434786910c5e17dc34e816902b2152c67b84e703ce31f466284d50da2136c27c86a7187505de16b807c8277022412a813b02eb0b5c142413b827605c6435816585b201f209dc86519c61a6c3218c4b109202240b887248203219442c8101050a04ec636884882770b6409d410182760b6c080832d0ed104ee435813b050a16b4080876901121c940e884250d36) (ReplayFast.packedGroup 6 0x1c6026827480a3012c01c852b0012003c06c8069007e0bc4028806d054218b4315860701d201be1708e41171608ac55e406d807214ac004800f007e0bec035c135187a042a028c00f0072049a025c0390a560024025804d0069012e01c852b0012003c27780a3069e0f8a007c03f04d209bc295800900720b6416b806b021e08fc025820100a2020c00780b9077d01ae0108205011d012e033804b0166348201cc04d007e043c1858029059a090411f8d7906020bfc13a804504ba03c4186827f07e205ec03f806d007205ac1ec84f500d501b60be809c8043126c1a4834b068a0d1c0268021007e01ae000848280d3052401f405f847e043a014c26f05ae0344014806680bb030c087405780be0234034805500ba0b64636805680bf015402e806900e202240a2806a80ab0b5c01f400788461a442fb81d1000e03fc634403b83ba0ac40a6402b8ac200ac06a842f07dd009e0638630804b30f400640178ac2005a006c00d148a00941a88a4e804b288402f8a510076281c013849d004a0034522834f068a1d6c6948a46807700341a98a44804b00345228353129d005e1cf8054802305bc0128d9e801b00340048a4e801b0c4c006806d140e0044526844f093a28844a780a90eb60e6c28682670c9229043528c130576313c523400d801a06140688066802300441a38a47140e2884037835f011d004600b800d8626127400689d50a561274006894f13aa288437f88970102019c0088a45089e0c0c517805f0646294404d83dd020e191c01d84811abe2902006ca210022291405e8a07015a024413e8ded001902f65108a4500220d5c68b8a4c802f04fc00b409b948a29442e183a107360044526809b002d02b652283a10153017c528406d940e28e40368a208123281c2958a3900db033c3464033815203ea010c03500da0e6c183400787f2108c348869d0bee1a3c317869b0b5a0b8c2b38cf702b231f42a586350122159426d8119004200cc05680068147028c18340af85b200fa022c59f0089005609b801480ab11440f880551911028e06c83a1006900260f180088127071c0e1807480630994087402d8712131a004c0090145008617380af0061007e0168021003d000e00180928003000c00040b5800602d204fc003013d02ee00180ee8093000c0244039800600e205cc43b12e502c621d80bc8157000c61440a58006189a050c43b08710276001860e8133000c6bb408f80060dda046c0030e1902260018710803710ec00d407b80061c6a03ac0030e4501c6001870880d7000c389406980061c3a02ec0030e0d015e001870a808708b402187f880a30984205806c808f36f424b81b2801b01340238a51001a28aa023cb2b011d00fe00182548077188c0728dd909b607ec6b3403583160404564402981ae01a2005c45d0a26302c191800b0451007610e8d0b00e20074044837717ee0d141dd86a106fe280c1b9401d81120ddc06080c3036a091401a814c8033000c48e8d56802708c404e400d841e28da001c00304e20062001c01300ba003400c826f09060264299836500050066044801301be019c04c83c08027004c00e88dd00321f8404487970382014445685af180218f42f880b7053201941fd88d3090608940c088868027007400c805101120dd40148013097200ec2a689e118fe1d1201dc7f5094a209a009c01310a100a604481c5005216e427e8c0080530dd444d84b9115e211c3e380df05be01ac24182190a8e156c45482d4803b01440148019008e00ec0a283f90ee202241da80470052006401d814507f21dc405b80a1003a338c34985f101ee21ec1ba803f111a16b406f8057114e076c0a3879280af097c165855b010604cc3c48209041900ee64687c9094a00ea014c019011201444a3802900ae1d244be87ca80af00640288089038a1c0421286950d361a7c3218c95167a12e41ba889c808f011c3fd805700a2213202bc08912fa1db2023c019050a01f467183f90d36190c625805106ea06f4420403f83ce338c34885f707f237fc1178634807702240e28375007600fc0a285a9113900fe2d48840807716a43e14029991a22c200ec0890e8e1e5c4028782803300a402882dd00320072014c0750033037c00c806701120f04014805703ae003418f843d00d614f405c8323025604ec0df804706c2074a014c05700320374028803f01be05b40068089024600ec0918a4f148a281c51c810f0052122c11986e6807f037c0338089078201ec103401983a60024137827109060a8c592837501ba0b5c16982dd00ae075c0068089003200fc08a82890d9600ec64e813d108d00fe0068089014a023401f8798811b022418c877b0f0612e404640a5814a0c643808d890d261a442f8869d0156222c25280f710f502ae07b887e814b003401f88af117e283446e403f814a036c44d803f115902962d7898b048608d410d80d907420c1a00cc3e7034a006427a835d021e02ec187409985b2017419185550a62026406e805d001a260c0d38c4f06ca0d7204cc05d01320b643b583230aa2067406e854f001a037c45585dc8133150c03dc5bd00ba141400680df01a6038409581d3064615bc04b404786ea09bc044807b001a037c02681d303120b7404b80b700a2011c04c876a801b342c006401d81621daa009c8bd094a22fa006c00d063e)))) (q (q (ReplayFast.packedGroup 5 0x193412b800506ba3584008857f02c6064c00589871bda1482008c157003e03ac0f986090bb6180c30a83070016006401380150056004400b80b5170500464c48011170d00ae0ab888f00562ab2013c307160a2abc3ee80368033055c5048a5b142a297400b8a58802b055c00f8014800b055c00f80eb03e6182432686030cee00f4002857f068e004c50b83610982009c00c84cd00b20e845f54027902e01641d08bf2800b055c00f80eb03e6180c33b803d068e004c001808f06be03ac0ab80270072010400280348027023c07c84ed1c8a02c40b2807301760bfc1264005826e0014260801317a21ab45e64041954600645d4402782ae2f945d88b05155e296c5e7813700f20cd435683c31c8a2f5a00ac04114ea009c5704005802a00140738337179900e6504801914a500de0f78be0806b29d400c8afc800f0154001803f015e00d405b87f5050a01ec37786f10ff61f942db806101fa001c705403580061d2a017c09917ee00bc033402788aa30fc30286a50c12176c301861500861bb41108d030d6e009a017c483063e124c1a7835101da162c2aa808f0eae012200ec06300ca015a005c0090069000e01f80390016000c01484830b8200240ab83690a620f6c0dd8087011611ac4ee835c8017342c001c00305fe0bec24185c10072007413a82bb005e00dc098800b029d007601c801d00060bec24185c100ce14bc03b8cc0803b0bfc2418003003a30f201ac085011d000e026848305f6003c001851b15520efc0a7400385f609d416682ff000606d4022400389060bec04a80030a6209d417f85c1001e029c01a404581c6045a01cc00f006b023c019c6c5021d0086362808e80372394098400f807e14ac00480390042003c08784ab047e0c0461e81030156092c0a5835d02d60f541d6808e801f003c1b4803e801f00fc17d800f003614940a1401b807e0bfc18082fb0036043c120823f006604ac03340338036008401c8009007e0c0417f810f048208fc09580f305f6003c61e810300661b1c1ae83870699006e02f804b007214ac004800f01b201a401f82f1003600d403682a10c5a18ac61c8607008a02ac5fc4045820a039c0374035807214ac004800f01b200fc17d804505c2039c055804d0926042c01a815d060d006e02580390a5600240078051008a0b84093801a808b14ac004803900d208540ab89b0803700e42958009001e036401f82fb01ce006c32785ed00d6041200dc10f048200e42958009001e036401f82cd05fe0c0417d807f0402080c0268275006a03c402283f107ba006c12e816b060e0c5c050407f821e0904007803f059a0bfc18082fb0262) (ReplayFast.packedGroup 4 0x3e002802d04e9002e0028a2b0ac2289a002c009013200fc002800b005201c2005c03f0602055c04c8067021e001416b804d04ea120c298800b077e0f1c70d808309c20f6c010400b821e055c04c8067005e0044001804d01d6354c61f86030c2a002c24180e3087a351c00282750e6e11ac08683bb004624dc132800e802300fc087823305ae0b3416c80030ff60a143f489a90fea08dc3468634801f027c04b4005805e09a413580051af200340028d79000a055c00780110006120c01f810f0a7a14c417f82cd008e00842d9846f048208fc10c801b07e20a9416c80a5004a30ac6a3866f025100460ab801308de120c01f8011000d004e0078005007e0b34083835700a5003e0ab8013001e14ac2d9846f0906038c01f810f009e0b3417f82d90482045c10c82a507e230ac00380a5004a0f6409480008027004c0ab829f164609e2009c1570906001c071803f0b9a05e416682ff022d004633e803a800b02640ab800502a603ea006c15700cd00160048005000603ac43e86030c121854326800b0afe120c006801d042a0eec1b7400d82ae120c2bf8a1701f20e2429e800d06ba0d8c047400d82ae00f4009400b801608545918aa3176214ac05a8b788017055c0068a0914b6083c05a8a310a5628ea002c00902ae007c07581f30c12)) (q (ReplayFast.packedGroup 2 0x1aec25a86930646184c2ae801503ee023c00c803300b60f92004c03f01260bfc026807d001201d443385ab02122144008805d0646157400981f90016016c1ea81be803b102c0188018803700fc03e82d7050a024c51f40198176043a002c0050a01005e05f810e802b001410b4013800a28a2008c4c9021d) (q (ReplayFast.packedGroup 1 0x13405780e3005e0b5c1dd843d0002003c00b846b18b224dc00e8004800f120c01f8c3d000e038c03e82d7015e10f405282ff059a0a1400485b70036) (ReplayFast.packedGroup 0 0x1f82fb000600340038483007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18443 : (runProg 6 (evenMask 217) (s18443,get4 s18443 0) p18443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h36 h44 h82 h84 h86 h88 h90 h94 h100 h102 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u104 (R u88 Z2904 88) 104) 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18443 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5243 u84 84) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z960,(R Z6714 u82 82),Z960,Z960⟩,(R Z2372 u38 38),Z3467⟩,⟨⟨(R u65 Z226 65),(R Z5628 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1382,(R Z6905 u82 82),Z1382,Z1382⟩,(R u116 (R (R Z2697 u84 84) u100 100) 116),Z3733⟩,⟨⟨Z472,Z6027,Z472,Z472⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z7132 u44 44),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,(R u90 Z2995 90),(R Z4654 u106 106)⟩,⟨⟨Z710,Z6347,Z710,Z710⟩,⟨Z2109,(R Z7448 u44 44),Z2109,Z2109⟩,(R u63 Z3233 63),(R Z5008 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5303 u84 84) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1048,(R Z6752 u82 82),Z1048,Z1048⟩,(R Z2477 u44 44),Z3538⟩,⟨⟨(R u102 Z282 102),(R (R Z5734 u106 106) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1420 u26 26),Z6970,(R Z1420 u26 26),(R Z1420 u26 26)⟩,Z2757,Z3774⟩,⟨⟨(R u15 Z531 15),Z6099,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1812 u100 100),(R Z7173 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u127 Z3062 127),(R (R Z4792 u86 86) u106 106)⟩,⟨⟨(R u15 Z741 15),Z6535,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2156,Z7622,Z2156,Z2156⟩,(R u127 Z3258 127),(R (R Z5070 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5365 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1162 88),Z6806,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u113 Z2532 113),Z3618⟩,⟨⟨(R u79 Z344 79),(R (R Z5839 u106 106) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1481 94),(R Z7029 u44 44),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u127 Z2846 127),Z3854⟩,⟨⟨Z595,Z6163,Z595,Z595⟩,⟨(R u102 Z1906 102),(R Z7236 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3116,Z4910⟩,⟨⟨(R u15 Z759 15),(R Z6583 u44 44),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R Z7678 u44 44),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,(R u127 Z3297 127),(R Z5131 u106 106)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5408 u86 86) u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u90 Z1264 90),(R Z6869 u44 44),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2573 113),Z3661⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5955,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7072,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2943 113),(R Z4096 u106 106)⟩,⟨⟨(R u79 Z646 79),(R Z6227 u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1989,(R Z7292 u82 82),Z1989,Z1989⟩,Z3194,(R Z4941 u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6660,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2344,Z7764,Z2344,Z2344⟩,Z3395,(R (R Z5187 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5255 u84 84) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z6721,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u102 Z2394 102),Z3495⟩,⟨⟨(R u65 Z238 65),(R Z5649 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1393,(R (R Z6912 u44 44) u82 82),Z1393,Z1393⟩,(R u49 Z2706 49),Z3747⟩,⟨⟨(R Z485 u26 26),Z6043,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7141,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z3012 u106 106),(R Z4735 u86 86)⟩,⟨⟨(R u94 Z716 94),(R Z6432 u44 44),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z2133 u106 106),Z7459,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3239 63),(R Z5029 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5311 u84 84) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u86 86),(R Z6762 u82 82),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u49 Z2510 49),Z3572⟩,⟨⟨(R Z294 u86 86),(R Z5743 u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1430,Z6995,Z1430,Z1430⟩,(R Z2777 u38 38),Z3816⟩,⟨⟨(R u79 Z545 79),Z6111,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1817,(R Z7186 u82 82),Z1817,Z1817⟩,(R Z3094 u44 44),(R Z4879 u112 112)⟩,⟨⟨(R u79 Z745 79),Z6548,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2218,Z7644,Z2218,Z2218⟩,(R u63 Z3265 63),(R Z5076 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5370 u86 86) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1216 88),Z6823,(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u113 Z2540 113),Z3635⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5846 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1493,Z7036,Z1493,Z1493⟩,(R u127 Z2852 127),Z3863⟩,⟨⟨Z606,(R Z6171 u82 82),Z606,Z606⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z7253 u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u63 Z3127 63),Z4920⟩,⟨⟨(R u15 Z763 15),Z6595,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2304,Z7684,Z2304,Z2304⟩,Z3320,(R Z5145 u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5415 u86 86) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z6876 u44 44),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R u116 (R u113 Z2621 113) 116),Z3670⟩,⟨⟨(R u1 Z426 1),Z5968,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7101,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2955 113),(R Z4163 u106 106)⟩,⟨⟨(R u79 Z660 79),Z6248,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z2006 104),(R Z7338 u44 44),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3208,(R (R Z4949 u86 86) u120 120)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6675 u44 44),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2349,Z7793,Z2349,Z2349⟩,Z3417,(R (R Z5196 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5266 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z6731 u82 82),Z973,Z973⟩,(R u63 (R u15 Z2417 15) 63),Z3508⟩,⟨⟨Z249,(R Z5694 u112 112),Z249,Z249⟩,⟨Z1401,Z6920,Z1401,Z1401⟩,(R u113 Z2731 113),Z3759⟩,⟨⟨Z496,Z6071,Z496,Z496⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7158 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z3037 63),(R Z4748 u120 120)⟩,⟨⟨(R u15 Z730 15),Z6456,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2142,Z7484,Z2142,Z2142⟩,(R u127 Z3248 127),(R (R Z5039 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5341 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z6769,Z1095,Z1095⟩,(R u49 Z2524 49),Z3591⟩,⟨⟨(R u15 Z309 15),(R Z5751 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1439,Z7000,Z1439,Z1439⟩,(R u102 Z2796 102),Z3827⟩,⟨⟨(R u79 Z556 79),Z6135,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1871,(R Z7193 u82 82),Z1871,Z1871⟩,(R u116 Z3105 116),(R Z4888 u106 106)⟩,⟨⟨(R u79 Z749 79),Z6556,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2229,Z7650,Z2229,Z2229⟩,(R u63 Z3269 63),(R Z5082 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5393 u86 86) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z6828,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,(R u49 Z2548 49),Z3642⟩,⟨⟨(R u88 Z382 88),(R Z5853 u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1530 94),(R Z7043 u82 82),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R (R Z2883 u24 24) u40 40),Z3874⟩,⟨⟨Z614,(R Z6199 u82 82),Z614,Z614⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z7263 u82 82),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u127 Z3152 127),(R Z4929 u84 84)⟩,⟨⟨(R u15 Z767 15),(R Z6611 u44 44),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2327,Z7747,Z2327,Z2327⟩,Z3324,(R Z5172 u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z5457 u106 106),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6886,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,(R u113 Z2632 113),Z3686⟩,⟨⟨(R u65 Z446 65),Z5999,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1606,Z7110,Z1606,Z1606⟩,Z2977,(R (R Z4191 u84 84) u86 86)⟩,⟨⟨(R Z694 u30 30),Z6279,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 Z2013 104),(R Z7390 u44 44),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3214,Z4980⟩,⟨⟨Z887,(R Z6687 u44 44),Z887,Z887⟩,⟨Z2355,Z7839,Z2355,Z2355⟩,Z3434,(R (R Z5202 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z6743 u44 44),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,(R u127 (R u79 Z2446 79) 127),Z3521⟩,⟨⟨(R Z269 u38 38),(R Z5725 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1411,Z6940,Z1411,Z1411⟩,(R u113 Z2744 113),Z3763⟩,⟨⟨(R u15 Z513 15),(R Z6084 u44 44),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7163 u44 44),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u127 Z3051 127),(R Z4764 u112 112)⟩,⟨⟨(R u15 Z735 15),Z6479,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2146,(R Z7592 u44 44),Z2146,Z2146⟩,(R u127 Z3253 127),(R Z5053 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5352 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1156 88),Z6781,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u113 Z2528 113),Z3614⟩,⟨⟨(R u79 Z334 79),(R Z5824 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1471 u30 30),(R Z7022 u44 44),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u63 Z2814 63),Z3831⟩,⟨⟨(R Z587 u44 44),(R Z6151 u44 44),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1896 u38 38),(R Z7201 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u116 Z3112 116),(R (R Z4898 u112 112) u120 120)⟩,⟨⟨(R u79 Z753 79),Z6571,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2241,Z7665,Z2241,Z2241⟩,(R u63 Z3273 63),(R Z5086 u86 86)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5400 u86 86) u106 106) u120 120),Z139,Z139⟩,⟨Z1248,Z6844,Z1248,Z1248⟩,(R u116 (R u113 Z2568 113) 116),Z3651⟩,⟨⟨(R u104 Z392 104),(R Z5865 u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z7052 u82 82),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R u49 Z2920 49),Z3880⟩,⟨⟨(R u15 Z621 15),(R (R Z6215 u44 44) u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z7285 u44 44) u82 82),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u127 Z3164 127),(R Z4935 u84 84)⟩,⟨⟨(R u79 Z787 79),Z6627,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2340,Z7758,Z2340,Z2340⟩,Z3375,(R Z5176 u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5594 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,Z6897,Z1343,Z1343⟩,(R u113 Z2636 113),Z3716⟩,⟨⟨(R u65 Z452 65),(R Z6012 u44 44),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1630 u24 24) u30 30),Z7116,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R Z2989 u26 26),(R (R Z4287 u86 86) u106 106)⟩,⟨⟨Z704,Z6319,Z704,Z704⟩,⟨Z2104,Z7424,Z2104,Z2104⟩,(R u94 Z3219 94),(R Z4995 u106 106)⟩,⟨⟨Z922,Z6699,Z922,Z922⟩,Z2364,Z3454,(R (R Z5206 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5244 u84 84) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z961,Z6715,Z961,Z961⟩,(R u102 Z2382 102),Z3488⟩,⟨⟨(R u65 Z227 65),(R (R Z5634 u106 106) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1389,(R Z6907 u82 82),Z1389,Z1389⟩,(R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120),Z3742⟩,⟨⟨(R Z482 u26 26),Z6028,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7133,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3002,(R (R Z4658 u106 106) u112 112)⟩,⟨⟨(R u94 Z711 94),Z6412,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z2121,Z7449,Z2121,Z2121⟩,(R u63 Z3234 63),(R Z5009 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5307 u84 84) u112 112) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u86 86),(R Z6754 u82 82),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R Z2478 u40 40),Z3553⟩,⟨⟨Z284,(R (R Z5735 u106 106) u120 120),Z284,Z284⟩,⟨(R u90 Z1424 90),Z6972,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2764,Z3810⟩,⟨⟨(R u79 Z539 79),(R Z6103 u82 82),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1813 u100 100),(R Z7178 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z3063 127),(R (R Z4795 u86 86) u112 112)⟩,⟨⟨(R u79 Z742 79),Z6539,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2212 u44 44),(R Z7626 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3260 127),(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5366 u86 86) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1168,Z6817,Z1168,Z1168⟩,(R u113 Z2533 113),Z3619⟩,⟨⟨(R u79 Z346 79),(R Z5842 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1482 94),(R Z7030 u44 44),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u127 Z2847 127),Z3858⟩,⟨⟨Z600,Z6164,Z600,Z600⟩,⟨Z1923,(R Z7237 u82 82),Z1923,Z1923⟩,(R u116 Z3117 116),(R Z4914 u106 106)⟩,⟨⟨(R u15 Z760 15),(R Z6584 u44 44),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2295,(R Z7680 u44 44),Z2295,Z2295⟩,(R (R Z3316 u112 112) u120 120),Z5140⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5411 u86 86),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u90 Z1268 90),Z6870,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2575 113),Z3663⟩,⟨⟨Z406,(R Z5963 u82 82),Z406,Z406⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7077 u44 44),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2946 113),(R Z4106 u112 112)⟩,⟨⟨(R u79 Z648 79),(R Z6228 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2001 u40 40),Z7295,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3199 u30 30),(R Z4944 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6667,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2345,Z7765,Z2345,Z2345⟩,Z3397,(R Z5189 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5260 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R Z6726 u44 44),(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R Z2397 u106 106) u112 112),Z3496⟩,⟨⟨(R u65 Z239 65),Z5658,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1394,(R Z6913 u82 82),Z1394,Z1394⟩,(R u49 Z2707 49),Z3749⟩,⟨⟨Z486,Z6055,Z486,Z486⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7144,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z3024 63),Z4740⟩,⟨⟨(R u94 Z717 94),Z6436,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z2134 u106 106),Z7477,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3241 63),(R Z5032 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5314 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R Z6763 u82 82),Z1082,Z1082⟩,(R u49 Z2511 49),Z3585⟩,⟨⟨(R u15 Z302 15),(R Z5744 u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1432 90),(R Z6996 u44 44),(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R Z2778 u38 38),Z3817⟩,⟨⟨(R u79 Z550 79),Z6124,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u36 Z1822 36),(R Z7187 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z3096 u44 44) u52 52),(R Z4884 u106 106)⟩,⟨⟨(R u79 Z746 79),(R Z6551 u44 44),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2219,Z7646,Z2219,Z2219⟩,(R u63 Z3266 63),(R Z5077 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5371 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z6824 u44 44),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,Z2541,Z3637⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z5847 u106 106) u112 112) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1499,(R Z7037 u82 82),Z1499,Z1499⟩,(R Z2855 u120 120),Z3866⟩,⟨⟨Z609,(R Z6172 u82 82),Z609,Z609⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7255 u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u63 Z3128 63),(R (R Z4921 u84 84) u86 86)⟩,⟨⟨(R u15 Z764 15),Z6599,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2312,Z7687,Z2312,Z2312⟩,Z3321,Z5147⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5416 u86 86) u120 120),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z6877 u44 44),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,(R u116 (R u113 Z2622 113) 116),Z3680⟩,⟨⟨(R u65 Z434 65),Z5984,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7106,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2956 113),Z4170⟩,⟨⟨Z669,Z6255,Z669,Z669⟩,⟨(R u104 Z2007 104),Z7341,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3209,(R Z4950 u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6676 u44 44),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2351,Z7807,Z2351,Z2351⟩,Z3418,(R (R Z5197 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5267 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z978,Z6736,Z978,Z978⟩,(R u63 (R u15 Z2420 15) 63),Z3510⟩,⟨⟨Z258,(R Z5698 u112 112),Z258,Z258⟩,⟨Z1402,Z6934,Z1402,Z1402⟩,(R u113 Z2732 113),Z3760⟩,⟨⟨(R u90 Z497 90),Z6072,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1712,Z7159,Z1712,Z1712⟩,(R u127 Z3045 127),Z4750⟩,⟨⟨(R u15 Z731 15),Z6460,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2143,Z7488,Z2143,Z2143⟩,(R u127 Z3249 127),(R Z5040 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5345 u86 86) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R Z6774 u44 44),Z1129,Z1129⟩,(R u113 Z2525 113),Z3595⟩,⟨⟨(R u15 Z320 15),(R Z5818 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1445 u84 84),(R Z7004 u44 44),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R (R Z2801 u86 86) u120 120),Z3828⟩,⟨⟨(R u79 Z557 79),Z6139,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1892 u38 38),(R Z7196 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u116 Z3106 116),(R Z4890 u112 112)⟩,⟨⟨(R u79 Z750 79),Z6563,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2230,Z7651,Z2230,Z2230⟩,(R u63 Z3270 63),(R Z5083 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5397 u86 86) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),Z6840,(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,(R u49 Z2549 49),Z3644⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5857 u112 112) u120 120),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z7047 u82 82),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,(R (R (R Z2884 u24 24) u40 40) u52 52),Z3875⟩,⟨⟨Z615,(R Z6200 u82 82),Z615,Z615⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z7279 u82 82),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u127 Z3153 127),(R (R Z4930 u84 84) u106 106)⟩,⟨⟨(R u15 Z768 15),Z6615,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2328,(R Z7754 u44 44),Z2328,Z2328⟩,Z3325,(R Z5173 u106 106)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z5490 u106 106) u112 112),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z6889,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,(R u113 Z2633 113),Z3697⟩,⟨⟨(R u65 Z447 65),Z6007,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1627 u24 24) u30 30),Z7112,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,Z2986,(R (R Z4241 u84 84) u120 120)⟩,⟨⟨(R Z695 u30 30),Z6280,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2029,(R Z7391 u44 44),Z2029,Z2029⟩,Z3215,(R Z4988 u120 120)⟩,⟨⟨(R Z888 u26 26),(R Z6688 u44 44),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2358,Z7842,Z2358,Z2358⟩,Z3436,(R (R Z5203 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5295 u84 84) u106 106) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z6744,Z1023,Z1023⟩,(R u127 (R u79 Z2447 79) 127),Z3524⟩,⟨⟨(R Z270 u38 38),(R Z5728 u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1412,(R Z6941 u44 44),Z1412,Z1412⟩,(R u113 Z2745 113),Z3764⟩,⟨⟨(R u15 Z517 15),Z6087,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1765,(R Z7166 u44 44),Z1765,Z1765⟩,(R u127 Z3056 127),(R (R Z4768 u84 84) u86 86)⟩,⟨⟨(R u15 Z737 15),Z6480,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2153,Z7596,Z2153,Z2153⟩,(R u127 Z3254 127),(R (R Z5057 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5356 u86 86) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),Z6783,(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u113 Z2529 113),Z3615⟩,⟨⟨(R u79 Z340 79),(R Z5828 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1478 94),Z7023,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u63 Z2815 63),Z3832⟩,⟨⟨(R Z588 u44 44),(R Z6152 u44 44),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1897,(R Z7226 u82 82),Z1897,Z1897⟩,Z3113,(R Z4899 u112 112)⟩,⟨⟨(R u79 Z754 79),Z6572,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2278,(R Z7673 u44 44),Z2278,Z2278⟩,(R u63 Z3274 63),(R Z5087 u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5402 u86 86) u106 106),Z141,Z141⟩,⟨(R Z1259 u26 26),Z6846,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u116 (R u113 Z2569 113) 116),Z3652⟩,⟨⟨(R u88 Z393 88),(R (R Z5869 u112 112) u120 120),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u94 Z1542 94),Z7056,(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u49 Z2921 49),Z3881⟩,⟨⟨(R u15 Z622 15),(R (R Z6216 u44 44) u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1969 102),(R (R Z7286 u44 44) u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u127 Z3166 127),(R Z4936 u84 84)⟩,⟨⟨(R u79 Z789 79),Z6628,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2341,(R Z7759 u44 44),Z2341,Z2341⟩,Z3378,(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5605 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1366,Z6899,Z1366,Z1366⟩,(R (R u116 (R Z2694 u100 100) 116) u120 120),Z3719⟩,⟨⟨Z459,Z6015,Z459,Z459⟩,⟨(R u94 (R u88 Z1643 88) 94),Z7117,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,(R Z2990 u26 26),(R (R Z4301 u86 86) u120 120)⟩,⟨⟨(R u94 Z705 94),Z6320,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2105,Z7426,Z2105,Z2105⟩,(R u94 Z3221 94),Z5004⟩,⟨⟨Z926,Z6700,Z926,Z926⟩,Z2367,Z3456,(R (R Z5207 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5245 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),Z6716,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u102 Z2383 102),Z3491⟩,⟨⟨(R u65 Z232 65),(R Z5637 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1390,(R Z6908 u82 82),Z1390,Z1390⟩,(R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120),Z3745⟩,⟨⟨(R Z483 u26 26),Z6031,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7135,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u90 Z3004 90),(R Z4694 u112 112)⟩,⟨⟨(R u94 Z714 94),Z6415,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z2130 u106 106),Z7451,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3235 63),Z5010⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5308 u84 84) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1071 u86 86),(R (R Z6759 u44 44) u82 82),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R (R Z2479 u40 40) u44 44),Z3559⟩,⟨⟨(R u102 Z288 102),(R Z5737 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1426,(R Z6977 u44 44),Z1426,Z1426⟩,Z2768,Z3813⟩,⟨⟨(R u79 Z543 79),(R Z6104 u82 82),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1814 u100 100),(R (R Z7183 u44 44) u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3071,(R (R Z4796 u86 86) u120 120)⟩,⟨⟨(R u79 Z743 79),Z6540,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2214 u44 44),Z7629,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3261 127),(R Z5073 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5368 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,Z6819,Z1171,Z1171⟩,(R u113 Z2534 113),Z3620⟩,⟨⟨Z353,(R (R Z5843 u106 106) u112 112),Z353,Z353⟩,⟨(R u94 Z1483 94),Z7032,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u127 Z2849 127),Z3860⟩,⟨⟨Z602,Z6166,Z602,Z602⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7251 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3120,(R Z4917 u112 112)⟩,⟨⟨(R u15 Z761 15),Z6587,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2300,(R Z7681 u44 44),Z2300,Z2300⟩,Z3317,(R Z5141 u106 106)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z5412 u86 86) u112 112) u120 120),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1287,Z6873,Z1287,Z1287⟩,Z2594,Z3665⟩,⟨⟨(R u1 Z414 1),(R Z5964 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7080,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2952 113),(R Z4161 u106 106)⟩,⟨⟨(R u79 Z657 79),(R Z6231 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2002 u40 40),Z7331,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z3200 u30 30),(R (R Z4945 u86 86) u106 106)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6671,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2347,Z7768,Z2347,Z2347⟩,Z3399,(R (R Z5193 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5264 u84 84) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z6729,Z969,Z969⟩,Z2401,Z3498⟩,⟨⟨Z244,(R Z5660 u120 120),Z244,Z244⟩,⟨Z1399,(R Z6916 u82 82),Z1399,Z1399⟩,(R u49 Z2719 49),Z3756⟩,⟨⟨(R u90 Z488 90),Z6063,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7146,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3031 63),(R Z4744 u106 106)⟩,⟨⟨Z719,Z6446,Z719,Z719⟩,⟨Z2135,(R Z7481 u44 44),Z2135,Z2135⟩,(R u63 Z3244 63),(R Z5037 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5320 u86 86) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1083,Z6764,Z1083,Z1083⟩,(R u49 Z2514 49),Z3586⟩,⟨⟨(R u15 Z305 15),(R (R Z5747 u112 112) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1433 90),Z6997,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R Z2779 u38 38),Z3823⟩,⟨⟨(R u79 Z551 79),Z6131,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R Z7190 u82 82),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52)⟩,(R u116 Z3099 116),(R (R Z4885 u106 106) u112 112)⟩,⟨⟨(R u79 Z747 79),(R Z6552 u44 44),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2223,(R Z7647 u44 44),Z2223,Z2223⟩,(R u63 Z3267 63),(R Z5080 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5372 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),Z6825,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,(R u49 Z2546 49),Z3639⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5849 u106 106) u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z7038 u82 82),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R (R Z2881 u24 24) u52 52),Z3868⟩,⟨⟨Z612,(R Z6195 u82 82),Z612,Z612⟩,⟨(R u102 Z1960 102),(R Z7256 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u63 Z3140 63),(R Z4924 u84 84)⟩,⟨⟨(R u15 Z765 15),Z6600,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2319,Z7742,Z2319,Z2319⟩,Z3322,(R Z5165 u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5439 u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u90 Z1324 90),Z6880,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u116 (R u113 Z2623 113) 116),Z3683⟩,⟨⟨(R u65 Z437 65),Z5991,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7108,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2958 113),(R Z4174 u112 112)⟩,⟨⟨Z671,Z6263,Z671,Z671⟩,⟨(R u104 Z2009 104),Z7342,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u94 Z3212 94),(R Z4951 u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6683 u44 44),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2352,(R Z7833 u44 44),Z2352,Z2352⟩,Z3420,(R (R Z5200 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5288 u84 84) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z984,Z6738,Z984,Z984⟩,(R u63 (R u15 Z2421 15) 63),Z3517⟩,⟨⟨Z259,(R (R Z5702 u112 112) u120 120),Z259,Z259⟩,⟨Z1403,Z6936,Z1403,Z1403⟩,(R u113 Z2733 113),Z3761⟩,⟨⟨(R u90 Z499 90),Z6079,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1737 u38 38),Z7161,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u127 Z3049 127),(R Z4752 u86 86)⟩,⟨⟨(R u15 Z732 15),(R Z6474 u44 44),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2144,(R Z7573 u44 44),Z2144,Z2144⟩,(R u127 Z3250 127),(R Z5041 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5348 u86 86) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1153 u24 24),Z6777,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2526 113),Z3596⟩,⟨⟨(R u79 Z328 79),(R (R Z5819 u106 106) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1447,Z7007,Z1447,Z1447⟩,Z2806,Z3829⟩,⟨⟨Z565,Z6147,Z565,Z565⟩,⟨(R Z1893 u38 38),(R (R Z7197 u44 44) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u116 Z3108 116),(R Z4894 u112 112)⟩,⟨⟨(R u79 Z751 79),Z6567,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2236,(R Z7655 u44 44),Z2236,Z2236⟩,(R u63 Z3271 63),(R (R Z5084 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5398 u86 86) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),Z6842,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,(R u49 Z2550 49),Z3645⟩,⟨⟨Z390,(R Z5859 u112 112),Z390,Z390⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z7049 u82 82),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R (R (R Z2885 u24 24) u40 40) u52 52),Z3877⟩,⟨⟨Z616,(R Z6203 u82 82),Z616,Z616⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z7281 u82 82),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u127 Z3154 127),(R (R Z4933 u84 84) u112 112)⟩,⟨⟨(R u79 Z785 79),Z6616,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2331,Z7755,Z2331,Z2331⟩,Z3326,(R (R Z5174 u106 106) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5493 u106 106),Z194,Z194⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6891,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,(R u113 Z2634 113),Z3701⟩,⟨⟨(R u65 Z449 65),Z6008,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z7113 u44 44),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R Z2987 u26 26),(R (R Z4243 u84 84) u120 120)⟩,⟨⟨Z702,Z6287,Z702,Z702⟩,⟨(R u104 (R u102 Z2060 102) 104),Z7393,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u94 Z3216 94),Z4989⟩,⟨⟨(R Z889 u26 26),Z6695,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2360,(R Z7845 u44 44),Z2360,Z2360⟩,Z3437,(R (R (R Z5204 u84 84) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5297 u84 84) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,Z6747,Z1025,Z1025⟩,(R (R Z2475 u40 40) u44 44),Z3525⟩,⟨⟨(R Z272 u38 38),Z5731,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1413,Z6942,Z1413,Z1413⟩,Z2753,Z3765⟩,⟨⟨(R u15 Z518 15),Z6088,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u36 Z1770 36),Z7169,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u127 Z3057 127),(R (R Z4777 u84 84) u106 106)⟩,⟨⟨(R u15 Z738 15),Z6487,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2154,Z7604,Z2154,Z2154⟩,(R u127 Z3255 127),(R (R Z5066 u84 84) u106 106)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5359 u86 86) u112 112),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1159 88),(R Z6788 u44 44),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u113 Z2530 113),Z3616⟩,⟨⟨(R u79 Z341 79),(R (R Z5832 u112 112) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1479 94),Z7025,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u63 Z2824 63),Z3847⟩,⟨⟨(R Z590 u44 44),Z6155,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u102 Z1899 102),(R Z7228 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u116 Z3114 116),(R Z4900 u112 112)⟩,⟨⟨(R u79 Z755 79),Z6579,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z7674,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,(R u127 Z3291 127),(R Z5095 u106 106)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z5404 u86 86) u112 112),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R Z1260 u26 26),Z6847,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u116 (R u113 Z2570 113) 116),Z3654⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5870 u112 112) u120 120),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z7067,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,(R u49 Z2932 49),Z4078⟩,⟨⟨(R u15 Z634 15),(R Z6219 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1975 102),(R Z7288 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3175,(R Z4937 u86 86)⟩,⟨⟨(R u79 Z790 79),(R Z6656 u44 44),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2342,(R Z7761 u44 44),Z2342,Z2342⟩,Z3380,(R Z5183 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5606,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1376,Z6900,Z1376,Z1376⟩,(R (R u116 (R Z2695 u84 84) 116) u120 120),Z3721⟩,⟨⟨Z460,Z6016,Z460,Z460⟩,⟨(R u94 Z1645 94),Z7129,(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R Z2991 u26 26),(R (R Z4303 u86 86) u120 120)⟩,⟨⟨(R u94 Z707 94),(R Z6332 u44 44),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2107,(R Z7429 u44 44),Z2107,Z2107⟩,(R u94 Z3222 94),(R Z5005 u106 106)⟩,⟨⟨Z938,Z6711,Z938,Z938⟩,(R Z2369 u38 38),Z3458,(R Z5236 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5246 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),Z6719,(R Z965 u84 84),(R Z965 u84 84)⟩,Z2384,Z3493⟩,⟨⟨(R u65 Z237 65),(R (R Z5647 u112 112) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1392,(R Z6911 u82 82),Z1392,Z1392⟩,Z2700,Z3746⟩,⟨⟨(R Z484 u26 26),(R Z6035 u82 82),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7136,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u90 Z3006 90),Z4733⟩,⟨⟨Z715,Z6428,Z715,Z715⟩,⟨(R Z2131 u106 106),Z7452,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3238 63),Z5011⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5309 u84 84) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u86 86),(R Z6760 u82 82),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u49 Z2509 49),Z3560⟩,⟨⟨(R u102 Z291 102),(R Z5740 u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1427,Z6980,Z1427,Z1427⟩,(R Z2776 u38 38),Z3814⟩,⟨⟨(R u79 Z544 79),Z6107,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1815 u100 100),(R Z7184 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z3092 u44 44) u52 52),(R Z4806 u106 106)⟩,⟨⟨(R u79 Z744 79),Z6547,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2217,Z7632,Z2217,Z2217⟩,(R u127 Z3263 127),(R Z5075 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5369 u86 86) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1181,Z6821,Z1181,Z1181⟩,(R u113 Z2538 113),Z3632⟩,⟨⟨Z364,(R (R Z5844 u106 106) u120 120),Z364,Z364⟩,⟨Z1491,Z7033,Z1491,Z1491⟩,(R u127 Z2850 127),Z3861⟩,⟨⟨Z604,Z6168,Z604,Z604⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z7252 u44 44) u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z3124,(R Z4918 u120 120)⟩,⟨⟨(R u15 Z762 15),Z6588,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2303,Z7683,Z2303,Z2303⟩,Z3318,(R Z5144 u112 112)⟩⟩,⟨⟨⟨Z172,(R (R Z5414 u86 86) u112 112),Z172,Z172⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z6874 u44 44),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R u49 Z2610 49),Z3666⟩,⟨⟨(R u1 Z415 1),Z5967,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7081,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2953 113),(R Z4162 u106 106)⟩,⟨⟨(R u79 Z659 79),(R Z6232 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z2004 104),Z7333,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R Z3201 u30 30),(R (R Z4948 u86 86) u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6672,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2348,(R Z7789 u44 44),Z2348,Z2348⟩,Z3412,(R (R Z5195 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5265 u84 84) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,Z6730,Z972,Z972⟩,(R u63 (R u15 Z2411 15) 63),Z3500⟩,⟨⟨Z247,(R (R Z5689 u106 106) u112 112),Z247,Z247⟩,⟨Z1400,Z6917,Z1400,Z1400⟩,(R u113 Z2727 113),Z3758⟩,⟨⟨(R u90 Z491 90),Z6067,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7151,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3036 63),(R Z4747 u112 112)⟩,⟨⟨(R u15 Z728 15),Z6455,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2141,(R Z7482 u44 44),Z2141,Z2141⟩,(R u63 Z3247 63),(R (R Z5038 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5323 u86 86) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1086,Z6767,Z1086,Z1086⟩,(R u49 Z2518 49),Z3589⟩,⟨⟨(R u15 Z308 15),(R Z5749 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1436 90),Z6999,(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u102 Z2787 102),Z3826⟩,⟨⟨(R u79 Z555 79),Z6132,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R Z7192 u82 82),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52)⟩,Z3100,(R (R Z4886 u106 106) u120 120)⟩,⟨⟨(R u79 Z748 79),Z6555,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2224,Z7648,Z2224,Z2224⟩,(R u63 Z3268 63),(R (R Z5081 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5390 u86 86) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z6827,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,(R u49 Z2547 49),Z3641⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5851 u106 106) u120 120),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1529 94),(R Z7041 u82 82),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R (R (R Z2882 u24 24) u40 40) u52 52),Z3873⟩,⟨⟨Z613,(R Z6196 u82 82),Z613,Z613⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z7260 u44 44) u82 82),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u127 Z3151 127),(R Z4926 u84 84)⟩,⟨⟨(R u15 Z766 15),Z6607,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2326,Z7746,Z2326,Z2326⟩,Z3323,(R Z5168 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z5447 u106 106),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z6884 u82 82),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R u116 (R u113 Z2624 113) 116),Z3684⟩,⟨⟨(R u65 Z441 65),Z5992,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7109,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2965,(R (R Z4189 u84 84) u86 86)⟩,⟨⟨Z689,(R Z6275 u44 44),Z689,Z689⟩,⟨(R u104 Z2010 104),(R Z7357 u44 44),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u94 Z3213 94),(R Z4959 u106 106)⟩,⟨⟨(R Z885 u26 26),(R Z6684 u44 44),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2354,(R Z7836 u44 44),Z2354,Z2354⟩,Z3433,(R (R (R Z5201 u84 84) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5293 u84 84) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z993 u24 24) u52 52),Z6742,(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,(R u127 (R u79 Z2443 79) 127),Z3519⟩,⟨⟨Z261,(R Z5704 u112 112),Z261,Z261⟩,⟨Z1404,Z6937,Z1404,Z1404⟩,(R u113 Z2739 113),Z3762⟩,⟨⟨(R Z507 u106 106),(R Z6083 u44 44),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u102 Z1757 102),Z7162,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u127 Z3050 127),(R Z4761 u106 106)⟩,⟨⟨(R u15 Z734 15),(R Z6476 u44 44),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2145,Z7577,Z2145,Z2145⟩,(R u127 Z3251 127),(R (R Z5051 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5349 u86 86) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),Z6778,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2527 113),Z3613⟩,⟨⟨(R u79 Z331 79),(R (R Z5820 u106 106) u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1470 u30 30),Z7008,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u63 Z2811 63),Z3830⟩,⟨⟨Z579,Z6148,Z579,Z579⟩,⟨(R Z1894 u38 38),(R Z7198 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u116 Z3111 116),Z4897⟩,⟨⟨(R u79 Z752 79),Z6568,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2240,(R Z7662 u44 44),Z2240,Z2240⟩,(R u63 Z3272 63),(R (R Z5085 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5399 u86 86) u106 106) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R Z6843 u44 44),Z1235,Z1235⟩,(R u49 Z2551 49),Z3647⟩,⟨⟨(R u88 Z391 88),(R (R Z5863 u112 112) u120 120),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z7051 u82 82),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,Z2912,Z3879⟩,⟨⟨Z617,(R Z6211 u82 82),Z617,Z617⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z7282 u82 82),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u127 Z3162 127),(R (R Z4934 u84 84) u120 120)⟩,⟨⟨(R u79 Z786 79),Z6623,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2338,Z7757,Z2338,Z2338⟩,Z3372,(R (R Z5175 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5495 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,Z6895,Z1341,Z1341⟩,(R u113 Z2635 113),Z3703⟩,⟨⟨(R u65 Z450 65),(R Z6011 u44 44),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1629 u30 30),Z7114,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R Z2988 u26 26),(R (R Z4285 u86 86) u106 106)⟩,⟨⟨(R u94 Z703 94),Z6291,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R (R u104 (R Z2081 u100 100) 104) u112 112) u120 120),Z7422,(R (R (R u104 (R Z2081 u100 100) 104) u112 112) u120 120),(R (R (R u104 (R Z2081 u100 100) 104) u112 112) u120 120)⟩,(R u94 Z3218 94),Z4990⟩,⟨⟨Z917,Z6696,Z917,Z917⟩,Z2361,Z3452,(R (R (R Z5205 u84 84) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5299 u84 84) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R Z6749 u82 82),Z1046,Z1046⟩,(R (R Z2476 u40 40) u44 44),Z3536⟩,⟨⟨Z275,(R Z5733 u106 106),Z275,Z275⟩,⟨Z1414,Z6945,Z1414,Z1414⟩,Z2755,Z3769⟩,⟨⟨(R u15 Z519 15),Z6095,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1791,Z7172,Z1791,Z1791⟩,(R u127 Z3061 127),(R (R Z4781 u84 84) u120 120)⟩,⟨⟨(R u15 Z739 15),Z6491,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2155,Z7611,Z2155,Z2155⟩,(R u127 Z3257 127),(R (R Z5069 u84 84) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5360 u86 86) u120 120),Z88,Z88⟩,⟨(R u88 Z1161 88),Z6791,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u113 Z2531 113),Z3617⟩,⟨⟨(R u79 Z343 79),(R Z5834 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1480 94),Z7026,(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u63 Z2826 63),Z3848⟩,⟨⟨Z593,Z6156,Z593,Z593⟩,⟨(R u102 Z1905 102),(R (R Z7233 u44 44) u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u116 Z3115 116),(R Z4905 u86 86)⟩,⟨⟨(R u79 Z757 79),Z6580,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),Z7677,(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,(R u127 Z3294 127),(R Z5120 u106 106)⟩⟩,⟨⟨⟨Z158,(R (R Z5405 u86 86) u120 120),Z158,Z158⟩,⟨(R u90 Z1262 90),(R Z6858 u44 44),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2572 113),Z3660⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5938,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z7070,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R u113 Z2940 113),(R Z4094 u106 106)⟩,⟨⟨(R u79 Z645 79),(R Z6220 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1977,(R Z7289 u82 82),Z1977,Z1977⟩,Z3177,(R Z4939 u86 86)⟩,⟨⟨(R u79 Z792 79),Z6659,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2343,(R Z7762 u44 44),Z2343,Z2343⟩,Z3394,Z5186⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5607,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1381,(R Z6901 u82 82),Z1381,Z1381⟩,(R (R u116 (R (R Z2696 u84 84) u100 100) 116) u120 120),Z3722⟩,⟨⟨Z470,Z6023,Z470,Z470⟩,⟨(R u94 (R u88 Z1646 88) 94),Z7131,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,Z2992,(R Z4538 u112 112)⟩,⟨⟨Z708,Z6336,Z708,Z708⟩,⟨Z2108,Z7432,Z2108,Z2108⟩,Z3224,Z5007⟩,⟨⟨Z940,Z6713,Z940,Z940⟩,(R Z2370 u38 38),Z3460,(R Z5239 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18443 ok18443)
