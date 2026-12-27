import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s34858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260771) (lf 1098999263142838308) (lf 57349)) (node (lf 90068884532266470469812234) (lf 9150287701274697891856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 999912930287337614) (lf 7379562422871689527354) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 1099000919121363032) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 1135014318145765392) (lf 9003001993354556440618) (lf 13624254603)) (node (lf 4094107685) (lf 9298140877041540218896) (lf 4094107685) (lf 4094107685)) (node (lf 118211661586583) (lf 9150666042126304673878) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 972854491232010252) (lf 8255135803) (lf 8255135803))) (node (node (lf 10000416900) (lf 136350381572140) (lf 990907372917112888) (lf 10000416900)) (node (lf 4362575917) (lf 1135043453861691416) (lf 4362575917) (lf 4362575917)) (node (lf 68725718556701) (lf 122608163455012) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067569) (lf 7453286327881157722132) (lf 8658067569) (lf 8658067569))) (node (node (lf 6936696433977169445004) (lf 981894683016511560) (lf 9002920943954426413126) (lf 6936696433977169445004)) (node (lf 113812943986823) (lf 1135012667535654956) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196222757368004680) (lf 1062954527366152242) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162419) (lf 93462246801444) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597575) (lf 3375481) (lf 108856349229094) (lf 1597575)) (node (lf 59927477723173) (lf 7379481334988652527632) (lf 59927477723173) (lf 59927477723173)) (node (lf 63228026216531) (lf 7896134310629814681664) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582389332) (lf 7453151215494289850380) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537246853) (lf 117658683621400) (lf 8117414167024857743410) (lf 10537246853)) (node (lf 65424633258023) (lf 5637505048) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882073) (lf 860290892316508172) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672658419772) (lf 882782499758440460) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330573015638421454868) (lf 1080959579020197934) (lf 8117450201319434911804) (lf 10330573015638421454868)) (node (lf 1135012671898730652) (lf 837755298235498524) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 134153237332004) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 1098959680723943444) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 119852807913507) (lf 9003002015344788996178) (lf 1564833)) (node (lf 57730333745223) (lf 136347495596076) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 129757338239032) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 1062947375842476068) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1613957) (lf 3506559) (lf 129749620686886) (lf 1613957)) (node (lf 1974447) (lf 8043618164838932889616) (lf 1974447) (lf 1974447)) (node (lf 48933972369429) (lf 9150512912042392404040) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 990868890009763852) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 878304192388087836) (lf 9002983983354093436978) (lf 1187857)) (node (lf 8120705081) (lf 1080963973643681816) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 122605478920212) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 81366410887188) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111123) (lf 864793393975787578) (lf 8707809062073997606972) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 8855364982673246896156) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925315) (lf 12818645030) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 8707745989688981749780) (lf 3326229) (lf 3326229))) (node (node (lf 270365) (lf 1135026963804553306) (lf 270365) (lf 270365)) (node (lf 12175328519691862294538) (lf 864786791604420654) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135039063399416036) (lf 1098986074036666436) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342663) (lf 972880879511109668) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187973) (lf 864780748316999696) (lf 7305757423382114566186) (lf 1187973)) (node (lf 133603213598867) (lf 927820693713305616) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135043605) (lf 8855401038958056620110) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643491687329514818043960) (lf 8117333081340843999244) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013723795) (lf 100066497314860) (lf 972885277557686328) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 113255335444504) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 120410684874907) (lf 1004421474092253204) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 846758097832951828) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736230924) (lf 1135014320964337722) (lf 9002902928456405270596) (lf 85837127663781805736230924)) (node (lf 11953868501719538221060) (lf 900819985864507436) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676933) (lf 105014769811498) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 9002983966861419020308) (lf 3195173) (lf 3195173))) (node (node (lf 1400995) (lf 79170474541072) (lf 1400995) (lf 1400995)) (node (lf 15906611341) (lf 7379562420672666271798) (lf 15906611341) (lf 15906611341)) (node (lf 62129856946281) (lf 1098989367538040895) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359067) (lf 108858631045156) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 90119) (lf 3211625) (lf 93462246801446) (lf 90119)) (node (lf 837765199679471754) (lf 837748699420786704) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 647241) (lf 9298023806540972556346) (lf 647241) (lf 647241)) (node (lf 16846315699) (lf 129755190755432) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 13086588952) (lf 846774590507515954) (lf 13624500363)) (node (lf 7852204069) (lf 85764859985944) (lf 7852204069) (lf 7852204069)) (node (lf 9076798002144061571222) (lf 14966128703) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980598971) (lf 1098955282677432332) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 819750800632234030) (lf 118754235842616) (lf 3691192343)) (node (lf 68723839311917) (lf 927827290380140572) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053766813) (lf 111063492804644) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056889) (lf 801722104512135188) (lf 1056889) (lf 1056889))) (node (node (lf 8117414155484147122316) (lf 113255335444515) (lf 1062958370959196230) (lf 8117414155484147122316)) (node (lf 127007486173319) (lf 981894675969933356) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742795) (lf 105015977410616) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 945849385739436068) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3539321) (lf 129749620293670) (lf 1335443)) (node (lf 11068532865973856059404) (lf 9150368766067990708240) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438020456222074355730) (lf 963875879145603136) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 666609717644263436) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 131954482479128) (lf 882803390479368242) (lf 5301739535)) (node (lf 135801968418967) (lf 136347495268376) (lf 135801968418967) (lf 135801968418967)) (node (lf 48933972287513) (lf 1004413776973873164) (lf 48933972287513) (lf 48933972287513)) (node (lf 114852675792886373586534460) (lf 8707754992490189996044) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330573028833030774804) (lf 1135014320159031342) (lf 7748524327043827548220) (lf 10330573028833030774804)) (node (lf 532543) (lf 864776895999770652) (lf 532543) (lf 532543)) (node (lf 942115) (lf 105015306240038) (lf 942115) (lf 942115)) (node (lf 3293443) (lf 7748479269057321205780) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 131954482479188) (lf 9003074076237361938520) (lf 1564827)) (node (lf 7047159881) (lf 1117010363385823276) (lf 7047159881) (lf 7047159881)) (node (lf 13429788193594314408036) (lf 1004423675799896124) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 108856349229092) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 89619861536784) (lf 8707664936990316838954) (lf 1105927)) (node (lf 1974417) (lf 864770298930003984) (lf 1974417) (lf 1974417)) (node (lf 64327135158341) (lf 1117002666804412488) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 765688905285812236) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187983) (lf 927848736091652124) (lf 9003074055346641010738) (lf 1187983)) (node (lf 33539064487979) (lf 900825483422728216) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626072694859) (lf 1004400583371014164) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345131196) (lf 846758097832935444) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043618171440365453450) (lf 927848738104918074) (lf 8707836083671761879100) (lf 8043618171440365453450)) (node (lf 1153027620231151776) (lf 1116978477548601372) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8929278100447367282850) (lf 134155384815654) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 891794097059708948) (lf 3490073) (lf 3490073))) (node (node (lf 4362346513) (lf 1135039058432458864) (lf 4362346513) (lf 4362346513)) (node (lf 15772377291) (lf 963865983540953134) (lf 15772377291) (lf 15772377291)) (node (lf 7449731119) (lf 1004421477447696454) (lf 7449731119) (lf 7449731119)) (node (lf 3293515) (lf 1098981670956531748) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 927831143100301328) (lf 846770195413827626) (lf 1138699)) (node (lf 1089973376418857106) (lf 9298086833846011674640) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1761367) (lf 9298140911126400680014) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 801717703244398604) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161436819) (lf 109962102112300) (lf 1098986069003108408) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 1117005965339246616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 1062972117538930708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 6567806583544469602324) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186381) (lf 105564055699520) (lf 9002920942854914785348) (lf 103914386186381)) (node (lf 15369576645) (lf 864793387331960876) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 1099000916034355242) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 1098959680724336660) (lf 3162407) (lf 3162407))) (node (node (lf 56628540203047) (lf 1116971880478343184) (lf 56628540203047) (lf 56628540203047)) (node (lf 129757137682572) (lf 9150449851752004452406) (lf 129757137682572) (lf 129757137682572)) (node (lf 8657969261) (lf 1004423677276291154) (lf 8657969261) (lf 8657969261)) (node (lf 3244381) (lf 1062960569982205988) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1062942977795899430) (lf 1106053)) (node (lf 8633913991695749628042) (lf 79170474704912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948817) (lf 981886979388637242) (lf 7583948817) (lf 7583948817)) (node (lf 66528306159701) (lf 1099008066416705644) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9887580933094851559428) (lf 107214597963800) (lf 97863514652722) (lf 9887580933094851559428)) (node (lf 7852236821) (lf 85767544340504) (lf 7852236821) (lf 7852236821)) (node (lf 5973401685) (lf 122604942032908) (lf 5973401685) (lf 5973401685)) (node (lf 16846250171) (lf 7748479264659274694668) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 927837191689322542) (lf 1062970465587003448) (lf 12282159251)) (node (lf 8389107741) (lf 8855220867485170778140) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 118760074313764) (lf 1827031) (lf 1827031)) (node (lf 1056833) (lf 882786895388934164) (lf 1056833) (lf 1056833))) (node (node (lf 270351) (lf 981897981551394894) (lf 972888577166475338) (lf 270351)) (node (lf 8486466154191170060422) (lf 113255335444524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 122608834625592) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 1062942977795899428) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1062952873400696870) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 819734302656217104) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970954113218) (lf 1135012667535818816) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138555110105316) (lf 765688905285795852) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 11745239183) (lf 138551552344088) (lf 9002902918560800620594) (lf 11745239183)) (node (lf 135252682399894) (lf 1080959575597105176) (lf 135252682399894) (lf 135252682399894)) (node (lf 8120901657) (lf 1004423672578670604) (lf 8120901657) (lf 8120901657)) (node (lf 139105067180221) (lf 972854492306014220) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3959644179) (lf 900819991971561526) (lf 9002902924058358759484) (lf 3959644179)) (node (lf 1581247) (lf 7600959364060951412764) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 122608163455014) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 8707709960891962720276) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 981902379597906006) (lf 1826967) (lf 1826967)) (node (lf 14564270277) (lf 1117024657037197356) (lf 14564270277) (lf 14564270277)) (node (lf 13429788193594314358828) (lf 1062972120223285308) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260741) (lf 120952453529636) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171591) (lf 89619861700624) (lf 891806189405798442) (lf 1171591)) (node (lf 3959873587) (lf 9150449830861283524624) (lf 3959873587) (lf 3959873587)) (node (lf 64327672078421) (lf 8855419050058031251528) (lf 64327672078421) (lf 64327672078421)) (node (lf 2039929) (lf 1062926485121449996) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 981874339434151964) (lf 945859281344233528) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 1080969471201902616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388745191374874) (lf 1004406080929234964) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445872510601273245884) (lf 945837291111481364) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51129237020685) (lf 963877535123947578) (lf 9003002003250161090620) (lf 51129237020685)) (node (lf 614467) (lf 9150666010240467468316) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 122606955462698) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 9002920916466635718676) (lf 3522845) (lf 3522845))) (node (node (lf 12953329821) (lf 702640708586242064) (lf 12953329821) (lf 12953329821)) (node (lf 15906463941) (lf 1135002771931168814) (lf 15906463941) (lf 15906463941)) (node (lf 16175194287) (lf 1098987168514752575) (lf 16175194287) (lf 16175194287)) (node (lf 3277139) (lf 972885277557686308) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2885804043) (lf 963877532305375248) (lf 8707746001783609655338) (lf 2885804043)) (node (lf 3825623061) (lf 1116971880478834704) (lf 3825623061) (lf 3825623061)) (node (lf 12617969311018801217558) (lf 1080981565829988436) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 136905708437720) (lf 801717706465624076) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 46731190542357) (lf 10939433004) (lf 1062958370958917688) (lf 46731190542357)) (node (lf 35738222026781) (lf 131948912214040) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369947) (lf 14965588004) (lf 8389369947) (lf 8389369947)) (node (lf 2023647) (lf 8117333085738890510356) (lf 2023647) (lf 2023647))) (node (node (lf 121506840682645) (lf 1116998271643877440) (lf 9002956971651933814852) (lf 121506840682645)) (node (lf 56630687948871) (lf 1080966172666970156) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 1004406082942500914) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 103358119854116) (lf 3244331) (lf 3244331))) (node (node (lf 10847144912192639614982) (lf 6715317483540607893520) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214727) (lf 9150485880549023481910) (lf 5302214727) (lf 5302214727)) (node (lf 1990771) (lf 1099000918718709842) (lf 1990771) (lf 1990771)) (node (lf 3440993) (lf 1062964968028782628) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1062947375842476070) (lf 1597573)) (node (lf 33538124898317) (lf 1116971880478507024) (lf 33538124898317) (lf 33538124898317)) (node (lf 925713) (lf 8855337980866691924032) (lf 925713) (lf 925713)) (node (lf 66528306045013) (lf 666609714423037964) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9887652997286160605188) (lf 109962102112280) (lf 7305757427780161077298) (lf 9887652997286160605188)) (node (lf 11363716799950563344404) (lf 100059182366744) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 5973401673) (lf 860285394758287372) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084845) (lf 8707709956493916209164) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429905047) (lf 963865988708352046) (lf 1099008059235991608) (lf 14429905047)) (node (lf 139100906021021) (lf 8855256896282189807644) (lf 139100906021021) (lf 139100906021021)) (node (lf 1585337443753328672) (lf 12818645028) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 17249018097) (lf 972858889278521364) (lf 17249018097) (lf 17249018097))) (node (node (lf 10551816850932691550222) (lf 1117005970372755534) (lf 1062960569982451786) (lf 10551816850932691550222)) (node (lf 48933166964805) (lf 1135020364117164076) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 122610042732600) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 882803388063301668) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 1062957271447273510) (lf 4630683653)) (node (lf 131403384971407) (lf 9150404794865009737744) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 927851480038883400) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 882782497342259212) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 878297595318222876) (lf 9002956961756329164850) (lf 11745222791)) (node (lf 35737953558553) (lf 900819985864507416) (lf 35737953558553) (lf 35737953558553)) (node (lf 16644776150) (lf 1099000914021089292) (lf 16644776150) (lf 16644776150)) (node (lf 141304224719037) (lf 9003001976861882023948) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 1080963977066709046) (lf 909830485801779260) (lf 10537361547)) (node (lf 1581121) (lf 9150485866255372320796) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 122609103093798) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 7748515297854340235284) (lf 3408145) (lf 3408145))) (node (node (lf 1318945) (lf 1080983768276009050) (lf 1318945) (lf 1318945)) (node (lf 50033081278475) (lf 8855256906177794457646) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 1004421477313478724) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211591) (lf 882808885621522468) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 819744752043212816) (lf 93465468141610) (lf 13355901063)) (node (lf 92487031319406406267060242) (lf 8043681215233716191248) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327403610133) (lf 981897974504915022) (lf 64327403610133) (lf 64327403610133)) (node (lf 66527500640313) (lf 7231889365801174908940) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659219) (lf 1116999920441557020) (lf 1062952873400696888) (lf 10134659219)) (node (lf 138001394393267) (lf 109956800512024) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439131) (lf 1004413777510744084) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007735) (lf 1062930883167944724) (lf 1007735) (lf 1007735))) (node (node (lf 85837127537679366701088780) (lf 1080971125435793466) (lf 7969885260326791331908) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 981880382318559276) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1004413778987139114) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 9002956945263654748180) (lf 3473695) (lf 3473695))) (node (node (lf 303139) (lf 837748699420622864) (lf 303139) (lf 303139)) (node (lf 15906463885) (lf 9150666020136072118318) (lf 15906463885) (lf 15906463885)) (node (lf 16040911023) (lf 1004421477716131914) (lf 16040911023) (lf 16040911023)) (node (lf 3408215) (lf 1098986069003108388) (lf 3408215) (lf 3408215)))) (node (node (node (lf 5033517067) (lf 1080971122617221136) (lf 8117540263416377835562) (lf 5033517067)) (node (lf 7852236851) (lf 9150548910053085855760) (lf 7852236851) (lf 7852236851)) (node (lf 119311441748119) (lf 1117012562409111636) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615731) (lf 882782497342423052) (lf 8389615731) (lf 8389615731))) (node (node (lf 83418980732527781374738436) (lf 119857706909740) (lf 111057654333496) (lf 83418980732527781374738436)) (node (lf 8389107771) (lf 1135024762163740696) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605853) (lf 122607492284452) (lf 68725718605853) (lf 68725718605853)) (node (lf 1827007) (lf 801722101290909716) (lf 1827007) (lf 1827007))) (node (node (lf 103914386137229) (lf 109964249694280) (lf 9002983993249698086980) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 105558753935404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 990896933328093234) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408175) (lf 6979633188) (lf 3408175) (lf 3408175))) (node (node (lf 58827026571307) (lf 702640712344371216) (lf 58827026571307) (lf 58827026571307)) (node (lf 113813078204559) (lf 1080963973643927606) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 1062968272133914712) (lf 7718199347) (lf 7718199347)) (node (lf 3539297) (lf 1062968266563715108) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 129749620686884) (lf 90117)) (node (lf 102816082649227) (lf 9297861653864642740240) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 864793388674187322) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 122610311299164) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 89620666875928) (lf 1062942977796407338) (lf 11476787339)) (node (lf 4094107669) (lf 9150666003643397701648) (lf 4094107669) (lf 4094107669)) (node (lf 135804116066455) (lf 9298276023513268551766) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 990868890009927692) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 136352529055788) (lf 1062964968028782648) (lf 85771907383428)) (node (lf 4362575901) (lf 837755296490553372) (lf 4362575901) (lf 4362575901)) (node (lf 12839492372788973043740) (lf 107764957872164) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056893) (lf 7748434233061047418900) (lf 1056893) (lf 1056893))) (node (node (lf 8117288054694580748428) (lf 1080973872671359048) (lf 9002956972751445442630) (lf 8117288054694580748428)) (node (lf 127008023060679) (lf 927851479636181036) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044872) (lf 1062972119552196658) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375413) (lf 846770192460890148) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3424633) (lf 118753161838630) (lf 1204363)) (node (lf 59926403915789) (lf 783705505637187600) (lf 59926403915789) (lf 59926403915789)) (node (lf 102157552558725185994768402) (lf 8855365002464456196160) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028083) (lf 7748299120674179547148) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702640716170477700) (lf 117660831105048) (lf 846774593460338738) (lf 702640716170477700)) (node (lf 93696104730989123407855654) (lf 117653515894808) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 1004406080392364044) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658288700) (lf 8707745985290935238668) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210772) (lf 1080971124630487086) (lf 882808888037507132) (lf 84628054252200188107210772)) (node (lf 1135012671898730652) (lf 8855274910680699322396) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942187) (lf 134155384815652) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 7231970434992514236436) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 119857706909780) (lf 990910672257384536) (lf 1826977)) (node (lf 5973286981) (lf 138546787287084) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023324234301610) (lf 134153237332024) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 1098976173398310948) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 801734195918815274) (lf 10000375941)) (node (lf 16174669969) (lf 9297996761853464100880) (lf 16174669969) (lf 16174669969)) (node (lf 51132995625029) (lf 963880277192114248) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 76972793561100) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973581) (lf 864780749122306076) (lf 9003001997752602951730) (lf 1140973581)) (node (lf 8120639513) (lf 1116992771199516696) (lf 8120639513) (lf 8120639513)) (node (lf 51133398278219) (lf 860280997248581652) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 765693303332306964) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 900822190994817082) (lf 9002956967253887303740) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 963856087936303132) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925283) (lf 129755190755366) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 9002893894868871446548) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 1135026965952036954) (lf 2214797329) (lf 2214797329)) (node (lf 14698537163) (lf 900815588623450158) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 1099000917779185732) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 990895278289027108) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1646725) (lf 878307490117713936) (lf 7453331375972059414570) (lf 1646725)) (node (lf 837769598262853778) (lf 8043708236831480463376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632900) (lf 9150548944137946316878) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955258445145505848) (lf 765688909446594572) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161207443) (lf 107214597963820) (lf 990899676335603768) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 963883575726948376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 1004423673115541524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 882786895388786708) (lf 2105567) (lf 2105567))) (node (node (lf 86322065875085) (lf 900825489529700416) (lf 7748542345840383574084) (lf 86322065875085)) (node (lf 11953940559313576148996) (lf 100061195714604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 122606955855914) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 990873288862040084) (lf 3227941) (lf 3227941))) (node (node (lf 1466531) (lf 963849490866044944) (lf 1466531) (lf 1466531)) (node (lf 129757137682628) (lf 7600923349557583544374) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584211053) (lf 1099000918181838922) (lf 7584211053) (lf 7584211053)) (node (lf 3391835) (lf 1062958370958917668) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3228009) (lf 846770192460890150) (lf 155655)) (node (lf 1053944579064422562) (lf 864770297587662864) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7583948873) (lf 900822185693216826) (lf 7583948873) (lf 7583948873)) (node (lf 16309182643) (lf 129757338239080) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 95668450738200) (lf 882803388063350834) (lf 7453250302387237781643)) (node (lf 7852204053) (lf 819740897712504856) (lf 7852204053) (lf 7852204053)) (node (lf 9076798002144061472918) (lf 860268902083624972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315739) (lf 7231970430594467725324) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 878301994572759086) (lf 1062968266563715128) (lf 5838675991)) (node (lf 68723839311901) (lf 85767544471580) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353181) (lf 122609103093796) (lf 16980353181) (lf 16980353181)) (node (lf 8658034753) (lf 8707664924895688933396) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615890572) (lf 113260637093966) (lf 7969939306820854759498) (lf 8117414157133615890572)) (node (lf 8486466157489772093634) (lf 1080973869248479276) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 122608163455032) (lf 7315742763) (lf 7315742763)) (node (lf 3408183) (lf 972870983906312228) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3187075) (lf 882808885621522470) (lf 1597587)) (node (lf 1433647) (lf 9297942718657935556624) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 981890277923520576) (lf 120410953375891) (lf 120410953375891)) (node (lf 138555110105330) (lf 8707529812508821061644) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5301723147) (lf 136350381572120) (lf 8707746006181656166450) (lf 5301723147)) (node (lf 104465887019158) (lf 138546786959384) (lf 104465887019158) (lf 104465887019158)) (node (lf 66526426865689) (lf 1004418175020449804) (lf 66526426865689) (lf 66526426865689)) (node (lf 139105067245805) (lf 7748542315054057996300) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269787) (lf 837769597188259894) (lf 7969885255928744820796) (lf 1269787)) (node (lf 516155) (lf 8855301932278463594524) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 122607492284454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 7969840197942238478356) (lf 3318163) (lf 3318163))) (node (node (lf 1826971) (lf 136352529055828) (lf 1099008059235991656) (lf 1826971)) (node (lf 119310502125765) (lf 1080983764853276716) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429734148749317144620) (lf 105015977771068) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178821) (lf 111055640920100) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764852231) (lf 107212047581200) (lf 9002812842170206535722) (lf 4764852231)) (node (lf 16174817425) (lf 7896071233846752313360) (lf 16174817425) (lf 16174817425)) (node (lf 46734814781461) (lf 1135017065582329928) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 76969572352012) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187981) (lf 89620667334684) (lf 882808885621522488) (lf 1187981)) (node (lf 67624059232299) (lf 927847081589604376) (lf 67624059232299) (lf 67624059232299)) (node (lf 50033349713947) (lf 105013293023252) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345000124) (lf 882786895388770324) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 102265520816186) (lf 9002983988851651575868) (lf 1286173)) (node (lf 1597507) (lf 1134992876326518812) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 860285396771553322) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 9002902902068126203924) (lf 3375389) (lf 3375389))) (node (node (lf 270353) (lf 1135039060579942512) (lf 270353) (lf 270353)) (node (lf 14698504331) (lf 981880382318870574) (lf 14698504331) (lf 14698504331)) (node (lf 16175194347) (lf 1004423676470984774) (lf 16175194347) (lf 16175194347)) (node (lf 3244369) (lf 891820483057057828) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1812045835) (lf 927848735286345744) (lf 8707709972986590625834) (lf 1812045835)) (node (lf 8929061901273685835922) (lf 963849490866536464) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 9150666037728258162766) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284696) (lf 6936777489418304241676) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7748434236364146507923) (lf 109964249595948) (lf 972886377069330488) (lf 7748434236364146507923)) (node (lf 1548349) (lf 1135020364117164056) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 1098983322371915796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 765693304271880212) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730843) (lf 981890282822516800) (lf 7969939303522319876164) (lf 121508719730843)) (node (lf 13490495621) (lf 900822184887795756) (lf 13490495621) (lf 13490495621)) (node (lf 7047274567) (lf 105015306289202) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 9003074038853966594068) (lf 3309863) (lf 3309863))) (node (node (lf 56628003266567) (lf 1134986279256260624) (lf 56628003266567) (lf 56628003266567)) (node (lf 1062970471896088716) (lf 9298023804341949300790) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194349) (lf 122609640210514) (lf 16175194349) (lf 16175194349)) (node (lf 3318163) (lf 972892974139195428) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 97860293378086) (lf 1138821)) (node (lf 33538124898341) (lf 963849490866208784) (lf 33538124898341) (lf 33538124898341)) (node (lf 925769) (lf 1080966172667183162) (lf 925769) (lf 925769)) (node (lf 8389566579) (lf 666609713080860684) (lf 8389566579) (lf 8389566579))) (node (node (lf 9887652990688889487364) (lf 102265520603160) (lf 1062947375842525234) (lf 9887652990688889487364)) (node (lf 7852040213) (lf 963856087935844376) (lf 7852040213) (lf 7852040213)) (node (lf 48934106603593) (lf 105012756004876) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846119099) (lf 7969840193544191967244) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 927848737299611694) (lf 1098999263142838328) (lf 14429642899)) (node (lf 68723570745373) (lf 7084369465202851627036) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827023) (lf 122610042732580) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 891794094777892884) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 1080977167783411747) (lf 9002983996548232970314) (lf 221207)) (node (lf 8486466157489704943750) (lf 981897974504865836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 122609103093816) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 1098971775351734308) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 1098981670956531750) (lf 2483134469)) (node (lf 11745452175) (lf 7896026197850478526480) (lf 11745452175) (lf 11745452175)) (node (lf 981902380672499858) (lf 9150666030031676768320) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 801717702841630732) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 89620667007004) (lf 7969903264829696196658) (lf 13892722831)) (node (lf 4362543159) (lf 1116988373152940056) (lf 4362543159) (lf 4362543159)) (node (lf 66526426767385) (lf 122604942589964) (lf 66526426767385) (lf 66526426767385)) (node (lf 139105067049149) (lf 8707836057283482812428) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107127819) (lf 927848737836482614) (lf 7748542341442337062972) (lf 6107127819)) (node (lf 1564859) (lf 900805693018800156) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 122608700391462) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 9002857866071852417044) (lf 3244301) (lf 3244301))) (node (node (lf 1564815) (lf 1080981569252753494) (lf 1564815) (lf 1564815)) (node (lf 118760746303684) (lf 1135039055815114796) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104396091627) (lf 1099000917242314812) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293509) (lf 6979780644) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1237127) (lf 107212047745040) (lf 909820588183715882) (lf 1237127)) (node (lf 7717969971) (lf 9298023783451228373008) (lf 7717969971) (lf 7717969971)) (node (lf 51133264076821) (lf 9150666034429723279432) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306077785) (lf 6567806579146423091212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3422724115) (lf 981891931620196380) (lf 972880879511109688) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 1116998268757737496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388745191309338) (lf 882810540257738772) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056891) (lf 972858889278357524) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 981886984287633466) (lf 1062952873401057340) (lf 51131384569877)) (node (lf 680003) (lf 9298239962830412316700) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 860290894329774122) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 7969939277134040809492) (lf 3359007) (lf 3359007))) (node (node (lf 12953329809) (lf 79167790186512) (lf 12953329809) (lf 12953329809)) (node (lf 13624713357) (lf 8855401021365870575662) (lf 13624713357) (lf 13624713357)) (node (lf 16040943823) (lf 1099000917913403462) (lf 16040943823) (lf 16040943823)) (node (lf 3391829) (lf 990899676335603748) (lf 3391829) (lf 3391829)))) (node (node (node (lf 5033287691) (lf 981874338628845584) (lf 891806191687614506) (lf 5033287691)) (node (lf 7852204083) (lf 1134986279256752144) (lf 7852204083) (lf 7852204083)) (node (lf 12618104419557713788950) (lf 1117010363385823316) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 140754200477912) (lf 8707664920497642422284) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 46730922074117) (lf 13086916652) (lf 1098987168514752568) (lf 46730922074117)) (node (lf 68723839311931) (lf 136347495596056) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869853) (lf 105014769303588) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 765693307493105684) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638221) (lf 1135012670153392192) (lf 8117540277710028996676) (lf 103914654638221)) (node (lf 47834057990151) (lf 1135009369000722476) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 882810542271004722) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 107756703236132) (lf 3309867) (lf 3309867))) (node (node (lf 1400875) (lf 6862891436130552741904) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 9298059833138968330294) (lf 7449731147) (lf 7449731147)) (node (lf 7852679251) (lf 990910678095855704) (lf 7852679251) (lf 7852679251)) (node (lf 3473761) (lf 1098993765584617508) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1098976173398310950) (lf 1138823)) (node (lf 59927477723179) (lf 1134986279256424464) (lf 59927477723179) (lf 59927477723179)) (node (lf 1513271052682723344) (lf 9150485886046581620800) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 8121131093) (lf 6936642381429482881036) (lf 8121131093) (lf 8121131093))) (node (node (lf 9731940491) (lf 109964249595928) (lf 7453331380370105925682) (lf 9731940491)) (node (lf 1499191) (lf 105557411594264) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 1004400582834143244) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366109) (lf 9002857861673805905932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 963870385950048390) (lf 963877534318641198) (lf 7305793462074738245692) (lf 963870385950048390)) (node (lf 139101174472861) (lf 9150404801462079504412) (lf 139101174472861) (lf 139101174472861)) (node (lf 843877) (lf 14966128676) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 990873288056438804) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319067) (lf 1135020366734786638) (lf 8117540285406610391122) (lf 1319067)) (node (lf 57729259987013) (lf 117653516222508) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 12818645048) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 972875381952888868) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 990900775847247910) (lf 4630814725)) (node (lf 1071961176664260750) (lf 9297978747454954586128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076883) (lf 7896134315027861192776) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986667575) (lf 891789696731217932) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 819744752848519196) (lf 8117540267814424346674) (lf 13892706439)) (node (lf 66524816023607) (lf 927841584031383576) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354006221000) (lf 105013292859412) (lf 136354006221000) (lf 136354006221000)) (node (lf 141304224653501) (lf 1062926485121990668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550643867) (lf 1080971125167358006) (lf 8707773033276978577468) (lf 12550643867)) (node (lf 11806208975238779568160) (lf 9298059818845317169180) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 122609640030246) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 7969876226739257507860) (lf 3457297) (lf 3457297))) (node (node (lf 2214830105) (lf 1080983770423492698) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519692063694914) (lf 9297978763947629002798) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177957) (lf 1004423676336767044) (lf 16175177957) (lf 16175177957)) (node (lf 3227975) (lf 891816085010481188) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187975) (lf 878301992559493136) (lf 1062942977796014122) (lf 1187975)) (node (lf 102816619585683) (lf 8855337954478412857360) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045637) (lf 1080977167783460942) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950943320) (lf 7305676342096147333132) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10403094675) (lf 1134996726765027356) (lf 1098981670956531768) (lf 10403094675)) (node (lf 103916399583387) (lf 963880277192015896) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139083) (lf 945860935041040404) (lf 138003542139083) (lf 138003542139083)) (node (lf 14093889000144529899582) (lf 1098959680723779604) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 85837127663781805736280084) (lf 1116994973108994106) (lf 8117459212916736180292) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 1080959575597105196) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1004418177033715754) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 8117540251321749930004) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 864770297587499024) (lf 319523) (lf 319523)) (node (lf 15906611397) (lf 9298239972726016966702) (lf 15906611397) (lf 15906611397)) (node (lf 16040714415) (lf 1004423676739420234) (lf 16040714415) (lf 16040714415)) (node (lf 3424599) (lf 945864778902454308) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597722763) (lf 1116982327450206224) (lf 8707836073776157229098) (lf 9597722763)) (node (lf 3422855189) (lf 9298122862643030704144) (lf 3422855189) (lf 3422855189)) (node (lf 135804250415303) (lf 1135026961187029076) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 891789696731381772) (lf 8389615707) (lf 8389615707))) (node (node (lf 85771907383428) (lf 119859854393388) (lf 1062960569982206008) (lf 85771907383428)) (node (lf 33539064438813) (lf 1080983764853276696) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389369941) (lf 12818251812) (lf 8389369941) (lf 8389369941)) (node (lf 9445859000902036996286) (lf 6936777493816350752788) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 963880282359513160) (lf 9003002007648207601732) (lf 121506572181645)) (node (lf 98531217821732469624815622) (lf 981890277923356716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820872) (lf 1004423675128807474) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440943) (lf 129749620146212) (lf 3440943) (lf 3440943))) (node (node (lf 58827831877675) (lf 7895909104260166680592) (lf 58827831877675) (lf 58827831877675)) (node (lf 131405532717199) (lf 8855401025763917086774) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 1062972122102333528) (lf 16577896691) (lf 16577896691)) (node (lf 3162467) (lf 1098997064119549988) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 286725) (lf 3342691) (lf 134148204068900) (lf 286725)) (node (lf 129205167055019) (lf 783705503087034384) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 8043645209526441345082) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 1062972122370768988) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 107212852920344) (lf 1098971775352242218) (lf 11476885643)) (node (lf 7852236857) (lf 9298239956233342550032) (lf 7852236857) (lf 7852236857)) (node (lf 9076798002144061571270) (lf 9298239996915272777818) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599019) (lf 76972793724940) (lf 16980599019) (lf 16980599019))) (node (node (lf 10470203524) (lf 138549404860460) (lf 1098993765584617528) (lf 10470203524)) (node (lf 8389140541) (lf 864776894657429532) (lf 8389140541) (lf 8389140541)) (node (lf 16980353243) (lf 122608700391460) (lf 16980353243) (lf 16980353243)) (node (lf 8658067521) (lf 7969795161945964691476) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615939732) (lf 1080973874818842696) (lf 972886378143219782) (lf 8117414157133615939732)) (node (lf 118210990497927) (lf 109956800512044) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605860028488) (lf 1098983324385181746) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3391797) (lf 882798990016725028) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3449251) (lf 120952453529638) (lf 1335435)) (node (lf 59927477723149) (lf 8043564121643404345360) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438002440724053245970) (lf 9150512907644345892928) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028069) (lf 7969660049559096819724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 119859854393368) (lf 8707709977384637136946) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 119852807585816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 1004410478438940684) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 7969885229540465754124) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330573028832560988180) (lf 1116988376039227438) (lf 8707746011679214305340) (lf 10330573028832560988180)) (node (lf 138551150198940) (lf 9297996768450533867548) (lf 138551150198940) (lf 138551150198940)) (node (lf 876579) (lf 105014769303590) (lf 876579) (lf 876579)) (node (lf 3252619) (lf 7305757411287486660628) (lf 3252619) (lf 3252619))) (node (node (lf 1269911) (lf 119859854393428) (lf 9003002018643323879512) (lf 1269911)) (node (lf 7047028805) (lf 981902372551442476) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 1004410481660166204) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 103358120001572) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 13086588963) (lf 6936777505910978658346) (lf 13221601413)) (node (lf 1581201) (lf 7379562399781945344016) (lf 1581201) (lf 1581201)) (node (lf 64327672045651) (lf 981894675970031688) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 1062926485121433612) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784716) (lf 900827138327379996) (lf 1062947375842918450) (lf 1224996691971784716)) (node (lf 66524816023577) (lf 1135007169977434136) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626206978131) (lf 1004396185324437524) (lf 67626206978131) (lf 67626206978131)) (node (lf 139104127525053) (lf 801722100888141844) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698111115) (lf 900827140340645946) (lf 8117540273311982485564) (lf 14698111115)) (node (lf 12953559201) (lf 981870486714220572) (lf 12953559201) (lf 12953559201)) (node (lf 1990851) (lf 129757338239014) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 7748524305053594992660) (lf 3408153) (lf 3408153))) (node (node (lf 4362346521) (lf 1117024659922944112) (lf 4362346521) (lf 4362346521)) (node (lf 15772278987) (lf 8855337970971087274030) (lf 15772278987) (lf 15772278987)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023)) (node (lf 3195211) (lf 103361072824356) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1646737) (lf 900809545336029200) (lf 7969840210036866383914) (lf 1646737)) (node (lf 1089973376620322978) (lf 8855364976076177129488) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632852) (lf 9298122896727891165262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955257345633878072) (lf 8707628891700623392780) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013756563) (lf 102265520603180) (lf 107759119401016) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 981897974504865816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8191345281055680184474) (lf 105013293416468) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 81370840088596) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186389) (lf 927847087293972544) (lf 7969903274725300846660) (lf 103914386186389)) (node (lf 97926681115941660810297348) (lf 1080963973643681836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134156258156740) (lf 1062972119015325738) (lf 134156258156740) (lf 134156258156740)) (node (lf 3309861) (lf 9003001981259928535060) (lf 3309861) (lf 3309861))) (node (node (lf 3020201989) (lf 981863889643962384) (lf 3020201989) (lf 3020201989)) (node (lf 120959836651660) (lf 864791189650931766) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584211049) (lf 972892981051457618) (lf 7584211049) (lf 7584211049)) (node (lf 3490139) (lf 972888576092618788) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 882798990016725030) (lf 155659)) (node (lf 1053937981793255562) (lf 900799095143497744) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 925775) (lf 8855337977568157040698) (lf 925775) (lf 925775)) (node (lf 9224480056519836713138) (lf 134153237332072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 107214061027352) (lf 972875381952938034) (lf 1155085)) (node (lf 4093943829) (lf 864776894657298456) (lf 4093943829) (lf 4093943829)) (node (lf 9076798001593970114710) (lf 1004384090159480844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 7305757406889440149516) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175955) (lf 837765199141748782) (lf 1098997064119550008) (lf 3691175955)) (node (lf 4094009373) (lf 1080949679992438812) (lf 4094009373) (lf 4094009373)) (node (lf 138553297944732) (lf 115461539381284) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056881) (lf 9002812830075578630164) (lf 1056881) (lf 1056881))) (node (node (lf 270363) (lf 113262784577614) (lf 8117513259410799607882) (lf 270363)) (node (lf 7896134315035445444742) (lf 1117002666804314156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960491) (lf 107764957872184) (lf 7449960491) (lf 7449960491)) (node (lf 3424567) (lf 990885382684229668) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 972880879511109670) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 7084369458605781860368) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605092909203) (lf 1080969471202066496) (lf 133605092909203) (lf 133605092909203)) (node (lf 136355885498596) (lf 9002677717688710758412) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301723143) (lf 136352529055768) (lf 9002893911361545863218) (lf 5301723143)) (node (lf 135252682399922) (lf 95663149137944) (lf 135252682399922) (lf 135252682399922)) (node (lf 8120901705) (lf 972882532268441612) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245789) (lf 909804097522712588) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 878304194132918326) (lf 891816087292264508) (lf 3959660571)) (node (lf 516151) (lf 9150449837458353291292) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 14965735462) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 8117414150532183326740) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 138549404860500) (lf 1237135) (lf 1237135)) (node (lf 13490512069) (lf 1117012562409111596) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314407980) (lf 122608163815484) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195205) (lf 115454224302116) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764917767) (lf 734172510832263184) (lf 846770192461004842) (lf 4764917767)) (node (lf 131954281660560) (lf 8043645186436697161744) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158293) (lf 8855401035659521736776) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 846753699786440716) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 107212853379100) (lf 891816085010481208) (lf 10805715085)) (node (lf 67623924949035) (lf 105558753935384) (lf 67623924949035) (lf 67623924949035)) (node (lf 12765696388745191374922) (lf 122605479067668) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445872513899808129212) (lf 891794094777729044) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129505521677) (lf 107214866645050) (lf 990895279094595644) (lf 51129505521677)) (node (lf 565315) (lf 8855419025868775440412) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1004400584847409194) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 7748542319452104507412) (lf 3391773) (lf 3391773))) (node (node (lf 532513) (lf 1135043456478969976) (lf 532513) (lf 532513)) (node (lf 8634058124478159274122) (lf 1080959575597416494) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 122608834904134) (lf 16175194343) (lf 16175194343)) (node (lf 3162451) (lf 909834881834975268) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2885787659) (lf 89619862028304) (lf 7305793452179133595690) (lf 2885787659)) (node (lf 4094107699) (lf 981863889644453904) (lf 4094107699) (lf 4094107699)) (node (lf 48934106488855) (lf 9298239990318203011150) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754200477940) (lf 7231925394598193938444) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1220629) (lf 113260637044780) (lf 990900775847247928) (lf 1220629)) (node (lf 4362575931) (lf 117653516222488) (lf 4362575931) (lf 4362575931)) (node (lf 1810525) (lf 1099000914557960212) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 6936741465019331723284) (lf 2056383) (lf 2056383))) (node (node (lf 88521223348365) (lf 1080969474624847936) (lf 8117513256112264724548) (lf 88521223348365)) (node (lf 1026930679425286276) (lf 102260219002924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 122607492333618) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 93461307244580) (lf 3326247) (lf 3326247))) (node (node (lf 10847144912193109418018) (lf 702640709660016656) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129757137633420) (lf 7600959378354602573878) (lf 129757137633420) (lf 129757137633420)) (node (lf 17248952557) (lf 1062972121699680338) (lf 17248952557) (lf 17248952557)) (node (lf 3375457) (lf 990907372917112868) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 846774590507466790) (lf 1204357)) (node (lf 24741897609229) (lf 981863889644126224) (lf 24741897609229) (lf 24741897609229)) (node (lf 598033) (lf 7600959383852160712768) (lf 598033) (lf 598033)) (node (lf 68727597867093) (lf 6272559594774731063308) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887652997286160605194) (lf 107214866432024) (lf 1098976173398360114) (lf 9887652997286160605194)) (node (lf 11363716799950966112292) (lf 1080949679992307736) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 66526426882133) (lf 122604942049292) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298289549712696230074) (lf 8117414146134136815628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 95668451049518) (lf 129749620686904) (lf 12282159239)) (node (lf 106115557187741) (lf 7379517370382741323804) (lf 106115557187741) (lf 106115557187741)) (node (lf 761945) (lf 120959097602084) (lf 761945) (lf 761945)) (node (lf 17249050865) (lf 909808493555810324) (lf 17249050865) (lf 17249050865))) (node (node (lf 221199) (lf 1080977171206242382) (lf 990902975675990090) (lf 221199)) (node (lf 1646665) (lf 1080977167783411756) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 122609640030264) (lf 15906726091) (lf 15906726091)) (node (lf 3440955) (lf 97860293378084) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 891820483057057830) (lf 4630618117)) (node (lf 16040452267) (lf 8043600150440423374864) (lf 16040452267) (lf 16040452267)) (node (lf 1089988771729391762) (lf 9298239982621621616704) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147495) (lf 76969572335628) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222795) (lf 107212853051420) (lf 9002920932959310135346) (lf 11745222795)) (node (lf 3825655833) (lf 837769590141796376) (lf 3825655833) (lf 3825655833)) (node (lf 136903762043081) (lf 1062954524816015372) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224719085) (lf 9002983962463372509196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107389979) (lf 107214598209590) (lf 7969903270327254335548) (lf 6107389979)) (node (lf 1564855) (lf 8043681221830785957916) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 122608834625574) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 7305793440084505690132) (lf 3293453) (lf 3293453))) (node (node (lf 1826959) (lf 1080981571400237142) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 1135043453861691436) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 1004413780731969604) (lf 16175177963) (lf 16175177963)) (node (lf 3342661) (lf 129749620293668) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 783715955024183312) (lf 972870983906426922) (lf 1630343)) (node (lf 3959840787) (lf 7600959357463881646096) (lf 3959840787) (lf 3959840787)) (node (lf 64327403610181) (lf 9298239987019668127816) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306077753) (lf 765688906225369100) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 1080953531236483100) (lf 990895278289027128) (lf 5570207763)) (node (lf 103916399648939) (lf 1135012667535654936) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439179) (lf 1004410478975811604) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 990873288056274964) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569869) (lf 981891933633462330) (lf 1098981670956892220) (lf 51131384569869)) (node (lf 1614019) (lf 900815587817930796) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1004406082405629994) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 8117513229723985657876) (lf 3408159) (lf 3408159))) (node (node (lf 105563922071696) (lf 783705503086870544) (lf 105563922071696) (lf 105563922071696)) (node (lf 15906611403) (lf 9150548926545760272430) (lf 15906611403) (lf 15906611403)) (node (lf 16040943791) (lf 1004418179181199434) (lf 16040943791) (lf 16040943791)) (node (lf 3424597) (lf 107759119400996) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2885902347) (lf 981891930814890000) (lf 8707755008982864412714) (lf 2885902347)) (node (lf 4094058533) (lf 8043744265628499492880) (lf 4094058533) (lf 4094058533)) (node (lf 12618104419557713690646) (lf 1135024762163740756) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 140754200461528) (lf 9002812825677532119052) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5704458261) (lf 117658683621420) (lf 972888576092618808) (lf 5704458261)) (node (lf 4094124077) (lf 1080981565829988376) (lf 4094124077) (lf 4094124077)) (node (lf 68725718605909) (lf 122606955348004) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 8707628896098669903892) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682637) (lf 927851485340483656) (lf 972885278631592004) (lf 121506840682637)) (node (lf 56630687883271) (lf 900825483422728236) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 1004410480989077554) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 108856349081636) (lf 3391789) (lf 3391789))) (node (node (lf 32438747504683) (lf 7379400270195359711248) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 8855364996966898057270) (lf 7449731143) (lf 7449731143)) (node (lf 7852679219) (lf 1004423677678944344) (lf 7852679219) (lf 7852679219)) (node (lf 3490145) (lf 990910671452045348) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 103358120001574) (lf 1204359)) (node (lf 59926403964941) (lf 6862972500923845558288) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 9298059838636526469184) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 7231790286609372577804) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537246859) (lf 113262784528408) (lf 7748479285549995622450) (lf 10537246859)) (node (lf 31339772796967) (lf 109955994976280) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401625) (lf 105012756152332) (lf 5973401625) (lf 5973401625)) (node (lf 68727329235005) (lf 7305793435686459179020) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31337759301653) (lf 981880387217866798) (lf 7748515319844572790844) (lf 31337759301653)) (node (lf 105565801365660) (lf 7084387479601361141788) (lf 105565801365660) (lf 105565801365660)) (node (lf 876645) (lf 129755190755364) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 81370840236052) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 1135020368882270286) (lf 8707836095766389784658) (lf 1319063)) (node (lf 5973286983) (lf 119852807913516) (lf 5973286983) (lf 5973286983)) (node (lf 16846250187) (lf 14966128696) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 990889780730806308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3408255) (lf 1062958370958917670) (lf 1155205)) (node (lf 1581231) (lf 7379535378184181071888) (lf 1581231) (lf 1581231)) (node (lf 48933972369477) (lf 8043708267617806041160) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130803) (lf 945832893064970252) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 878301993364799516) (lf 972875383026942002) (lf 13892968591)) (node (lf 66524279136281) (lf 100061195714584) (lf 66524279136281) (lf 66524279136281)) (node (lf 136354006221000) (lf 122605478903828) (lf 136354006221000) (lf 136354006221000)) (node (lf 141304224522429) (lf 1098955282677825548) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698127515) (lf 1135007172595253302) (lf 7969939299124273365052) (lf 14698127515)) (node (lf 11806492703664705601592) (lf 927827290783072284) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892515) (lf 122610042732582) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 8117450179329202356244) (lf 3490065) (lf 3490065))) (node (node (lf 2214830097) (lf 1117012565295038554) (lf 2214830097) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 837765193840148526) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 107764958167108) (lf 16980517101) (lf 16980517101)) (node (lf 3260743) (lf 909830483788398628) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13490069639) (lf 837759150552727568) (lf 1098971775351849002) (lf 13490069639)) (node (lf 133603213631667) (lf 9150485859658302554128) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995510293) (lf 1117005965339295822) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 7748398199865981878284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013707411) (lf 1135014318951071772) (lf 891820483057057848) (lf 12013707411)) (node (lf 138001394393259) (lf 1080973869248479256) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733373595) (lf 1004418175557320724) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 801722100888158228) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 1116999922454822970) (lf 891820485338775620) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 1135002771930857516) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 972882534281707562) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 972858890352525332) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 900799095143333904) (lf 352291) (lf 352291)) (node (lf 14832672909) (lf 837769591886659638) (lf 14832672909) (lf 14832672909)) (node (lf 8855513644349823500462) (lf 122609103339594) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490135) (lf 972886377069330468) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10403029131) (lf 1116999919636250640) (lf 990885383489945642) (lf 10403029131)) (node (lf 7852154917) (lf 8855419019271705673744) (lf 7852154917) (lf 7852154917)) (node (lf 119311441649815) (lf 1117024657037197396) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 909804095509299212) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 131952334995500) (lf 1098989367538040888) (lf 85771907383428)) (node (lf 68723570860077) (lf 1117024657037197336) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241820701) (lf 14965735460) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 7231925398996240449556) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730837) (lf 963880284506996808) (lf 1062957271447568452) (lf 121508719730837)) (node (lf 118211393167559) (lf 1080969471201902636) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044900) (lf 105015306682418) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 134148203528228) (lf 3457327) (lf 3457327))) (node (node (lf 58827831894059) (lf 8043483056850111528976) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532684431) (lf 9150666024534118629430) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 1098997064119550015) (lf 16846332147) (lf 16846332147)) (node (lf 3195235) (lf 120953259130916) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 548869) (lf 3178857) (lf 1099008059235991588) (lf 548869)) (node (lf 129204361715851) (lf 819734300642869264) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 8855301948771138011194) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 1099000919389798492) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 10939105304) (lf 9003074050948594499626) (lf 13624369291)) (node (lf 3825508373) (lf 9298275985030361579536) (lf 3825508373) (lf 3825508373)) (node (lf 8191327264458147414166) (lf 9298276037806919712880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599003) (lf 1062926485121597452) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 138551552344108) (lf 990910671452045368) (lf 1237015)) (node (lf 35738221912093) (lf 900805692213264412) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853149) (lf 122608834625572) (lf 14832853149) (lf 14832853149)) (node (lf 8658034801) (lf 8117369114535909539860) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414157133615939724) (lf 1117002669690388552) (lf 9003002008747719229510) (lf 8117414157133615939724)) (node (lf 127008023109831) (lf 963880277192015916) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 1099000916571226162) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 891806189405683748) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3506553) (lf 6979780646) (lf 1597579)) (node (lf 11068532865973856059428) (lf 8855220860888101011472) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 102158438020455122562727954) (lf 9298086860234290741312) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 8117234002149041668108) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 131952334995480) (lf 9002857882564526833714) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 131948911886360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 1004411577950584844) (lf 5973385241) (lf 5973385241)) (node (lf 114852565098911132447113276) (lf 891789699013197836) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10330573028833030774806) (lf 1135002774548742190) (lf 9002893916859104002108) (lf 10330573028833030774806)) (node (lf 138551351550108) (lf 7379562406379015110684) (lf 138551351550108) (lf 138551351550108)) (node (lf 942147) (lf 122606955348006) (lf 942147) (lf 942147)) (node (lf 3285391) (lf 7453331363877431509012) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 131952334995540) (lf 1062968266563846232) (lf 1269903)) (node (lf 57730333745221) (lf 1080981565829988396) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 972882535489667132) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522881) (lf 107756703383588) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 10939293740) (lf 801734199140040746) (lf 13221666949)) (node (lf 1974465) (lf 7600923328666862616592) (lf 1974465) (lf 1974465)) (node (lf 51132995624981) (lf 1080973869248577608) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 1098955282677268492) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956877) (lf 927831143905607708) (lf 1098976173398753330) (lf 9731956877)) (node (lf 1531963) (lf 1080966172666970136) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 860285395295158292) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131228) (lf 81367618846740) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 927843788759089210) (lf 972880880585080892) (lf 14698373275)) (node (lf 17248559293) (lf 1080949679992766492) (lf 17248559293) (lf 17248559293)) (node (lf 1990819) (lf 134153237332006) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 7969885233938512265236) (lf 3424537) (lf 3424537))) (node (node (lf 270361) (lf 1117024662070427760) (lf 270361) (lf 270361)) (node (lf 13893197963) (lf 927837186387722286) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 1004418178912763974) (lf 7584210991) (lf 7584210991)) (node (lf 3244363) (lf 1062952873400696868) (lf 3244363) (lf 3244363)))) (node (node (node (lf 109960827551876) (lf 900827137522073616) (lf 8117414162626811232298) (lf 109960827551876)) (node (lf 1089971177395601554) (lf 9150512881256066826256) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400518164) (lf 8855419053356566134862) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775554777) (lf 9002776796880513089548) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161240211) (lf 105564055535660) (lf 1062957271447273528) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 1080977167783411736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 122605479460884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 1098959680723795988) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 927848738507571264) (lf 8117477227315245695044) (lf 121506572230805)) (node (lf 11953940565910645915652) (lf 1116992771199516716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 1098983323848310826) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 1062930883168501780) (lf 3326245) (lf 3326245))) (node (node (lf 10773348923200854310916) (lf 1080943082922508304) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129755929673868) (lf 8855301946572114755638) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584194665) (lf 1004421478253002834) (lf 7584194665) (lf 7584194665)) (node (lf 3539291) (lf 111057654333476) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 93465468026918) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 927820693310373904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 647185) (lf 927843783457488954) (lf 647185) (lf 647185)) (node (lf 2007157) (lf 134155384815720) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 100066497314840) (lf 990889780730855474) (lf 24740957921293)) (node (lf 7852236837) (lf 900805692213133336) (lf 7852236837) (lf 7852236837)) (node (lf 1777753) (lf 105012755988492) (lf 1777753) (lf 1777753)) (node (lf 16846250203) (lf 7453331359479384997900) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 864786796906020910) (lf 120953259130936) (lf 5838921751)) (node (lf 8389107757) (lf 1134992876326191132) (lf 8389107757) (lf 8389107757)) (node (lf 1827035) (lf 122609640030244) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 846758097833099284) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 963883583041880142) (lf 9002956974950468698186) (lf 270359)) (node (lf 8486430125394151096454) (lf 1135017065582231596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 122608700391480) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 93465468026916) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3391869) (lf 990895278289027110) (lf 1089541)) (node (lf 61026049810471) (lf 7600878292670588829712) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361344659) (lf 1116998268757901376) (lf 133605361344659) (lf 133605361344659)) (node (lf 138554908754148) (lf 76968364376076) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301985295) (lf 138549404860440) (lf 8707755013380910923826) (lf 5301985295)) (node (lf 1107989974220161174) (lf 963865983540641816) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973286937) (lf 1004421473555382284) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245757) (lf 8117540246923703418892) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107144219) (lf 864791194952532022) (lf 8707755018878469062716) (lf 6107144219)) (node (lf 516143) (lf 9298023790048298139676) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 105015977410598) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 846758100785922068) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 138551552344148) (lf 1564823) (lf 1564823)) (node (lf 14564270279) (lf 1135026961187029036) (lf 14564270279) (lf 14564270279)) (node (lf 13429788191944845590572) (lf 1062954528037240892) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227973) (lf 118753161838628) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4765048839) (lf 878287698908119056) (lf 882798990016839722) (lf 4765048839)) (node (lf 1466419) (lf 8855301925681393827856) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 9150548940839411433544) (lf 51133264076869) (lf 51133264076869)) (node (lf 9150697582724241866934) (lf 891789696731234316) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319057) (lf 963877533110681628) (lf 909830483788398648) (lf 1319057)) (node (lf 94905178124558541550665770) (lf 963875879145439256) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765561280206010400794) (lf 860290892853379092) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9335178535360133824700) (lf 909808493555646484) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537050976269) (lf 963872585778118714) (lf 8707854098070271393852) (lf 33537050976269)) (node (lf 581699) (lf 9298140883638609985564) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 105014769418282) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 909808495569223700) (lf 3490077) (lf 3490077))) (node (node (lf 10805813393) (lf 1135043458626453624) (lf 10805813393) (lf 10805813393)) (node (lf 14832722117) (lf 1116988373153251374) (lf 14832722117) (lf 14832722117)) (node (lf 16175194319) (lf 1062972120894373958) (lf 16175194319) (lf 16175194319)) (node (lf 3227987) (lf 945863679390810148) (lf 3227987) (lf 3227987)))) (node (node (node (lf 5033271307) (lf 107212048072720) (lf 882798992432857130) (lf 5033271307)) (node (lf 3825623077) (lf 1080943082922999824) (lf 3825623077) (lf 3825623077)) (node (lf 65426781003847) (lf 981902372551442516) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284696) (lf 7969795157547918180364) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1946361877) (lf 113262784528428) (lf 108858631045176) (lf 1946361877)) (node (lf 35738222026797) (lf 119852807913496) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241869909) (lf 12818104356) (lf 6241869909) (lf 6241869909)) (node (lf 2023663) (lf 7969759133148945661972) (lf 2023663) (lf 2023663))) (node (node (lf 103914654638229) (lf 1080971125838446656) (lf 8707809066472044118084) (lf 103914654638229)) (node (lf 1630279) (lf 981886979388424236) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 860290894866645042) (lf 7449927751) (lf 7449927751)) (node (lf 3162411) (lf 3758407716) (lf 3162411) (lf 3162411))) (node (node (lf 10847144907794593103878) (lf 6420169578360718196752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 8855337975369133785142) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 1098993770618060882) (lf 140753663541484) (lf 140753663541484)) (node (lf 3408225) (lf 115455700910116) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 882803388063301670) (lf 1335429)) (node (lf 59926403964965) (lf 1080943082922672144) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583899665) (lf 900825484228100160) (lf 7583899665) (lf 7583899665)) (node (lf 8389599349) (lf 6567707499954620760076) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887652997285959254020) (lf 105564055535640) (lf 7231970451485188653106) (lf 9887652997285959254020)) (node (lf 11363716799950966112276) (lf 1116978477548142616) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 48934106603545) (lf 1004396184787566604) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 846753702739410956) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 107214061338670) (lf 134148204068920) (lf 14429642887)) (node (lf 139101174472891) (lf 819740899725983772) (lf 139101174472891) (lf 139101174472891)) (node (lf 1056861) (lf 122610311200804) (lf 1056861) (lf 1056861)) (node (lf 17249050817) (lf 945837291111645204) (lf 17249050817) (lf 17249050817))) (node (node (lf 516111) (lf 1080977173353726030) (lf 9003002010946742485066) (lf 516111)) (node (lf 4899528773) (lf 1117005965339246636) (lf 4899528773) (lf 4899528773)) (node (lf 15906726059) (lf 118760074313784) (lf 15906726059) (lf 15906726059)) (node (lf 3473723) (lf 846774590507466788) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 107759119400998) (lf 2483200005)) (node (lf 16040452239) (lf 8855256889685120040976) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970752647314) (lf 9298276011418640646208) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 846753699786424332) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 783715955829489692) (lf 7969939293626715226162) (lf 13892706443)) (node (lf 8120639543) (lf 864791188308672536) (lf 8120639543) (lf 8120639543)) (node (lf 14564376776) (lf 1062972117002059788) (lf 14564376776) (lf 14564376776)) (node (lf 141304224719069) (lf 8707854071681992327180) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 981891933365026870) (lf 8117477222917199183932) (lf 10537361555)) (node (lf 1564847) (lf 8855337961075482624028) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 111063492804646) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 7453367392674450538516) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627507527822) (lf 1135024766928781398) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 819750795330633774) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 1004418178778546244) (lf 16980484331) (lf 16980484331)) (node (lf 3162439) (lf 134148203675684) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 990885382684344362) (lf 13355835527)) (node (lf 7718002739) (lf 900799095949033488) (lf 7718002739) (lf 7718002739)) (node (lf 48933972254741) (lf 963883575726997582) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305946681) (lf 6936741460621285212172) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570453523) (lf 1080971123422527516) (lf 103361072824376) (lf 5570453523)) (node (lf 103916399648923) (lf 927851479636181016) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139091) (lf 1004411578487455764) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056831) (lf 81370840072212) (lf 1056831) (lf 1056831))) (node (node (lf 85835946946058649289785356) (lf 1080966176089964602) (lf 7748524331441874059332) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 963865983540641836) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1004410480452206634) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 8707809040083765051412) (lf 3440927) (lf 3440927))) (node (node (lf 1335331) (lf 819734300642705424) (lf 1335331) (lf 1335331)) (node (lf 14832722061) (lf 9298122879135705120814) (lf 14832722061) (lf 14832722061)) (node (lf 16040911055) (lf 972888583004946506) (lf 16040911055) (lf 16040911055)) (node (lf 3359063) (lf 1062957271447273508) (lf 3359063) (lf 3359063)))) (node (node (node (lf 5033385995) (lf 1080953530431176720) (lf 909820590197129258) (lf 5033385995)) (node (lf 4094058517) (lf 8855401004873196158992) (lf 4094058517) (lf 4094058517)) (node (lf 119311441748167) (lf 1080983764853276756) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 846753699786588172) (lf 2056315) (lf 2056315))) (node (node (lf 5704491029) (lf 117660831105068) (lf 990902974870536248) (lf 5704491029)) (node (lf 4094124061) (lf 1117010363385823256) (lf 4094124061) (lf 4094124061)) (node (lf 51133398294557) (lf 105015306240036) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 9002776801278559600660) (lf 1958079) (lf 1958079))) (node (node (lf 121508719763613) (lf 927851487487967304) (lf 8707836088069808390212) (lf 121508719763613)) (node (lf 98531217821735768226848834) (lf 927847081589604396) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 135255904018630) (lf 972882534818578482) (lf 135255904018630) (lf 135255904018630)) (node (lf 3359023) (lf 118753161691172) (lf 3359023) (lf 3359023))) (node (node (lf 25841543503883) (lf 7600761199080276983824) (lf 25841543503883) (lf 25841543503883)) (node (lf 131405532717255) (lf 9150512902146787754038) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332435) (lf 122610042863704) (lf 8255332435) (lf 8255332435)) (node (lf 3514795) (lf 118754235842596) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 107756703383590) (lf 1335431)) (node (lf 33538124849165) (lf 7084333429808762830864) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033618231379) (lf 927847081992372288) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566549) (lf 7305577262904345001996) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537279629) (lf 13086916632) (lf 7969840214434912895026) (lf 10537279629)) (node (lf 30239992635415) (lf 113254932512792) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106505241) (lf 122604942196748) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852675792889672658419804) (lf 7969876222341210996748) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48932092846101) (lf 981891932828155950) (lf 7969876248729490063420) (lf 48932092846101)) (node (lf 138551351550138) (lf 7379535384781250838556) (lf 138551351550138) (lf 138551351550138)) (node (lf 876647) (lf 129757338239012) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 1062930883168108564) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 117660831105108) (lf 9002984000946279481426) (lf 1319055)) (node (lf 7047028807) (lf 131948912214060) (lf 7047028807) (lf 7047028807)) (node (lf 16846250155) (lf 129755190755384) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 97863514603556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1220741) (lf 3441023) (lf 990910671452045350) (lf 1220741)) (node (lf 1433745) (lf 837748701165731856) (lf 1433745) (lf 1433745)) (node (lf 64327403610195) (lf 8855365006862502707272) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130791) (lf 972854491231846412) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 837759151358033948) (lf 8707836078174203740210) (lf 7600842263877932630150)) (node (lf 4362543129) (lf 963870381587218456) (lf 4362543129) (lf 4362543129)) (node (lf 16644776136) (lf 105013292875796) (lf 16644776136) (lf 16644776136)) (node (lf 139104664527069) (lf 9003074034455920082956) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 1135014320695902262) (lf 945859282820808764) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 8043708243428550230044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 122610311200806) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 882786897804951572) (lf 3293461) (lf 3293461))) (node (node (lf 4362346525) (lf 1117012567442522202) (lf 4362346525) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 8855274920576303972398) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484325) (lf 122608700686404) (lf 16980484325) (lf 16980484325)) (node (lf 3293511) (lf 945859281344233508) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646727) (lf 878304191582781456) (lf 7231970447087142141994) (lf 1646727)) (node (lf 133602945163411) (lf 9298059812248247402512) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045589) (lf 1135020364117213262) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950812216) (lf 7969759128750899150860) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161191059) (lf 95668450738220) (lf 945863679390810168) (lf 14161191059)) (node (lf 138001260109995) (lf 1117002666804314136) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855819) (lf 972882532805312532) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 81367618863124) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663780156267462668) (lf 1135009371618508858) (lf 8707755023276515573828) (lf 85837127663780156267462668)) (node (lf 11953940565910847266882) (lf 864791188308672556) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443613413) (lf 1004423674591936554) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 8707836061681529323540) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 927820693310210064) (lf 417827) (lf 417827)) (node (lf 15906414733) (lf 7896044233139708969014) (lf 15906414733) (lf 15906414733)) (node (lf 1974385) (lf 1062972121162809418) (lf 1974385) (lf 1974385)) (node (lf 3539287) (lf 990900775847247908) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11476770955) (lf 1134996725959720976) (lf 8707854088174666743850) (lf 11476770955)) (node (lf 7852154901) (lf 9150566924451595370512) (lf 7852154901) (lf 7852154901)) (node (lf 135804116164807) (lf 1135039055815114836) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255266907) (lf 945832893065134092) (lf 8255266907) (lf 8255266907))) (node (node (lf 10470203538) (lf 131954482479148) (lf 972892974139195448) (lf 10470203538)) (node (lf 68723570860061) (lf 1135039055815114776) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369885) (lf 105015977410596) (lf 8389369885) (lf 8389369885)) (node (lf 8658067577) (lf 7305712375291212873748) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730829) (lf 981894680869027912) (lf 7748542346939895201862) (lf 121508719730829)) (node (lf 127007486189767) (lf 1116998268757737516) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282160193960349040712) (lf 122607492726834) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506479) (lf 801734195516096548) (lf 3506479) (lf 3506479))) (node (node (lf 90068884478223274941366282) (lf 8855139796094808195088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998051014) (lf 9298239977124063477814) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 1098997069152944216) (lf 16443662547) (lf 16443662547)) (node (lf 3228003) (lf 1062970465587003428) (lf 3228003) (lf 3228003)))))))
set_option maxRecDepth 524288 in
private def p34858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6240cd818a8e5715c4027837a8e4b037439041e783ce4422390c0430ceb05e407d46718cea1b7c338454b8e2a1b1a294d1b70a3a149e3db876288ff1a6c2d741e7a442443429a85330a6214b46cb81e70036008c034920b0a42148c29485f30bea43fc846872521c215847d7910b241a149c87a8089010241547408033243e1d7c39087690ede0804163902304d60a6c0f8804f21d60eb41c8848108fe0ac2293c1e70e4a43842b0910b1f5e4834910910d241617cc87f85270a4601a4011854b0a6614c421b84c10bce0f048ec85aa8e4b4884886920b0be643fc293852303ce01a4011854b0a6614c4392910708b6483c1af87ab0e421f0c3958e81010248bc87a472b86ba1cac90d4725a442443490585270a46079c011854b240e43d40448081242e41547409219074a1cac1af8725221548c68f587aaa40f079c910910d241617cc87f85270a4601a4011854b0a6614c490792070f561c843e1922f8782130421b521ba442159290bc5330a62112490b520ba416442c2b090e1069a3ebc0ec81e7244244342a5920f240e1eac39087fb0e563a04040807f21ea41542c792388e57152c910910d03ce1584870920f240e1ecc39587651f5e48c401185350a6248bc82a91b7043e09f4869921b211948be3d9872b0eca3ebc2b0920921c1482e7d785a503ce48842a581d9241a159491783510b12482c1d690eb0bce15ac2d5923b8a56204441587faa4171624905522fa1ea408c0f380811d0200cc04490550b1616949108565241a076400d854b0a6614b42b691b70ebe1c843fd852b069e43ac1d683c7071d079e910910d03ce48bc7d752398a5615b48115237844648d62f392338b1216aa917c5350a660a4c13e8f19211a00fc06e802ca44f162c10e85aa83cf079c7d780331d0248bc91390d2a46315847d7803b21c148be910910d051e3eba915c0a302c605b40db51f586c616bc40ac7af0f6f207c40a41e78f6e408c0f390e123ea3eba913c05300a200446cb8d99244d47ce0b991f2a44f032c051817302d206da8fac05300a200740089221221a14d42988d971b320a4c147827d1e32434c846826905aa0b5c82a81b7241205bc8fa8e8083cf076c910910d0a9614d429785611f5e442c0f38217044209f491590548f6f3ebc00e804900aa43ac3db90e10ac2442c3af87210ff61dbc3b4902303b615ac1a79221221a152c29a853103e20a6c91390550b16085c29585f5211a09ac163820100da01e4916ce8107a643d23dbc7650e561ecc3af87210f6e15ac1a79221221a152c299853107360dec1b28469089210d487f522780aa43ac2b590230ebe1c843b4804903b607bc11585350a5e0832910d2211f5e158c870803b0a96489c8db5213a4261dba913d2271f5e157c88585350a5e365c6cc8223042e0884740905521a60834107823305aa423413d8f19008605e48fa522b841e434c16a908ca453085c8db52279f5e158c870803b069a152c913920f06c5489e7d7855f221648342b190e10076152c912c7b30e56488e3b291b6a4431d9439587b31f5e158c870803b069a152c1b18563241e438290fc54b236d48763268119055d486e16a8268a43308547d75217a1fe135421b52158f86484e41587aa8e4b1ebc39288152423179c2d5520f874a4422905c56122163ebc90691090a9614b403483510bce482c2d591d9077d483610b822320aa01fc740520b804e006c1f783f1071e43aa904c03503ba08542ae81e6a40f0d349038f190046004c1af836308b600d48838e8102f603f2903c55b007211841b352058c9a046424452038382066428c875310761fb2900c4d303321f8c4188754a3ff1f0c4158730a3fb1d243fb88268b631e2441d8820820b1a1c27340ff820a005407f45ad80fe028a28ec5b10a3a16b28fdd1f101f547e62c485aea3ef147c2bf51f581f6008c8f891f3819a028a8f8c0db01b206da002c56d000a16048f3d1e70ed1100e2ed8402a3c3144c2ed84068da3086c7c646cf8d9e1b7436851c383c6470a003c007000647823b6c51308051cbe397876ca3df1dac3dfc7eb0f7d47b641587c2a3d71c843db4005800a00042b681eea3d31edc8f3c82b100d4796415876e8fa31ee43e247278e4e1f428f1c007000220262b583788e471c8c40447b98e461ee28f0c589077d477e1aa836ca3bb1f243b951db8b5e47663e1882b1021475e06e81028f931cac3e451d590561da23b8c81f0ee1474e2b68580a3a3037c081473b90361cea8e7c113022e00b28e6c115022200b28e5c687027a139a8e4c50f0786100a0cbc197032a19f416986a517d31e4441d882c95a70ca41a0463180b60184016462b8c6214c43154ac395862b4c16182b7156d2b4e5618be9056a2b4a561c2c105660afc56151c7894e12942488af696df471c18082ed16de13bc5b651c7a38e472417a84ef16f547262778c04a38f2de417a8c02a38b471421d844f21bd4716870844321fd470e06e860104cd47060ce81a5030d46fe37186e106ae0d6420351bd833e069c0c351bb88b6110c88251b783b2079a8d9d1b5236e46ca8dcce6b1c6e09f474d51b7a36e3f2413790a6a36b46d4142826d05023e8a8dbc27305123e5a8d9d1b3236b46d413c828f1f2946d67db8275212946ce7d2908904fa436a8d8d0d70bce43628d7c043020546b621e844f1ea9) (ReplayFast.packedGroup 6 0x572962c68709d14b0e3a68744a5831d243d252bf825e19ec949529b8e4e1ec2944c67b09a1493e40e8838a48b1464352923f903a1fba915c09f030547d61f683e7078614328f9c8010fd9210e04180890ed921060288053036d20fe0cc8804907b173c2f7483b86fa122a418c70309fe1462417c0e90c1609a2113c775044d20ae008801d02052096021922a84bf0cd412f481f869a47d240dc6372535202695392888fef1c24922447f8aaa11fa3e1c6850f851fae194923e8fcb0d3492747a9869e20221dfc03d23e50d0e194834284630cbc11841ff83ba07fa1bbc34f06ed0dee1a7837a854f0cb415341f183b607c20f6c1db03d907be0ed81ee859f0d441df42a3865a0a8a12cc32b059d077e0ef8258867f0ca419f433d86520cf219dc32906750d8e1a6836286bf0d341af4367869a0d9a212c35308490de61a7837888530d4c214442386a6108a3abc7a90ead1e9e3d487a68f371ea43cd478f8f521e3a0ccc7f703311d3e3fb874e8f3b1fdc3f2473d8fee1cf23a4c7f70e91003e3ce800e8ecf1e743b347378f3a1cda394c7eb0e511cd63f587348efb206c3be47d5904a1f523c3c8250f0d1f6e41287da903b20c441747e390621f8a3e9c8310fa51e4e41887928f0b20c43c2477590621dd2400c83b10011cb641d872c8fc320ec3f047d790761f5a3c8c83b0f211e2641d87889033206440e47e9903e1fa23e5c81f0f951f1e40f87c68e67207c39947fb90561fea38fc82b0e3d1f3641587cc8db7210c36d4839907a1b6a402c8410db5200e41f86da900320e436d452b900214aa3ffc7ff0a551ff63fe852a8ff71fec295475d900a14aa3adc8030a5506663ad81988eb31d640cc47578eba06623a9c75703311cb63a98198801f1cb400747298e52003a38fc71f001d0b4619582d085a70cac16943bd86a20ef21e0c35107810eee1a883ba884f0d4c21351ad88ae46b2958c1e125614aae0e692aaa5230ccc948436d86aa0db2082c50f0209499e1989266a4f7078493d526b866649aa931c09f24c549de1ad9276a57b1c4490352518b1e4942910c60b2441476619591d88e570d3c39551cb8a12472a11dc3370475101e289840684130784104420d83c20832105c1e10415138e28784e2879b0d641e644018a2610021ffc51307fd10162898404855b0cd415642b1866a0ac2218c35b08610ba619982e885c70ccc17142e186660b82107c1e1041d098e0f1826284cf078c133443986b610e2219c35b08650e461ab8390891b1444246448b8a22122a244c51109110aae19a82aa855f0cd4157426b83c609aa132c1e304c909a60f1826884230784108439386ae0e4a1c7c357071d0e2e1ab838a871b0d5c1c6443786b610da242c5110909121e288848686930cc41a452bb8b9e4722275c50f09d5139e28784e689cb143c27244e98a1e13a2937c35b24dd49760f0925ca40b1444902476983c61da290ec33524394ae60be80fea56f048c95ac7f10e8f20943a347558eaa0662959c5390c511f763fb87dc8f1b20943c652b18466020c10652af8b6616e42a440b9817202d401652ada4324a2a1b2c34d06c94aae3888518a53f1c4425384fd01e24a2c90c929ea5534a3c2f752a7a54e10fc22c84551e714a8617892a0a54f4a9c22684491e754a9e7a9846122d54a9634385090d9510d61ad8434a5470c1c950c4fd24fd4a7e0df82f1025a056a94ec44d22d94a6e3849295083e1f843f1883b10621fb43ec92452533063c23952978e12129427e928b03821fe40ad87518f521d4293fc1cd24fd4a5609a86812527107c26852918d120b8a934d2691f9e3b2c2238fd286db01041b6528f8b9a172c2a4528d8fe2208e4128822a517070427e8518a5133d0c8bc844122e14a1e7b2917b08964682942c6df0dce1b1a21ac60b08694a0e28886490706122a940cced1be2112c6e151439e66450c2259126886b03a421a527f8e2214649058ad2a4fb04bc20f84cea4f70d642d08548a4f3010c2d642e586660b9293bc0df086d49d6220844b1a260ec46825273a4e6110c21d8fd0a4e73fac2278fcea4e3144425c526f8a1e1444218526d86b6037c21a526b8d120b92934d2691da2110c76a526988ba112c7f647c38e2a1f0a933c717069149961ad8434a2c345841f89168a4c7073c18c850b24bd0b9e19982e6a4c30ccc34482e6a4bf04ec0c3525d8b420224107525b8dfe185c35152598aa216022eac5d90baa15221b0c34d06c108060ee806d0401484e10e9212a4af1b9c36e8672a4ab1c043515253806a493a928c1dd00f20802927c55706cd484e2ab858b069a077403680350402484c1b347b38fd61eca39fc7eb0e7d49362af86c10c51492e361862a8e831e743a052498a6e14e434a524781ee056a922c4a50a31490e38b86cca483171c19780a704610d063818329039a0c241a0523f8e0a0cfa91ec34d0aae0d8a91cd2170e261bea917c3570a2614441c9478190561e02910c0e908710a9619682a4a40f0ca4903425f805a473412f82aea43f14448e7802d026e06da90dc79f0eef20ec3bb52198fde1d36418874ca42f1a143418548a41b1a1c28486cc8807144c05e8402a4171e943fac7f70fe9481e0e68342a3b31a0409a82d08d230ccc34887c38b961bea3b7c50f06661a4c37d47698c1603a4133418b8bf6152431f862c8313)) (q (ReplayFast.packedGroup 6 0x515e26183c0a8ab0e941b154538a4e16aaa28c56b0bce0e7c2bf47df8eae1f7c9ef544f8cb21602a26c3f1059d1f461f880070fa2478aa03c6f70dca501aa25c56b0afd51262c594478a9a15ac1cf85e70afe4c0c2d554458fa20b3aa21c5ff24c9207e34d881ea8830ae4503543f97c20af460d543d857a0b145af4dbd9b7a154c2a88d029b7b36f42ae8d188afb1c8c2be543ba3fa048aa1cc53f0c5150de008801d020150d6360862e9b830ccc19a8dc119de35caa19c06d012550c6391857ea85f1d9c8db542d8b4202241085365a6ca1602a15d31b0afd50a62c782ce8f7b1c9c3de4a7994f212744f45427815e0662a12c9d70576276aa11c1790d9550861d6836ca83f1d7c3b2876323da1cd43db82cf012610442d5541d8ca212faa0dc477283301541c8541780f2163c1e054158d860c8a9fac2ff16d1351e199833501d2182c135477f8e9e1dfa69bcd370125350e61982bd17cd35061998337281d34be5bf82b916cd34a61998337262534960bc831c99df18041324c93992633ba65fc06d012d324e9fa8d2904f609d465f8d2f1a8635042a980ff02f2324c01991b71a4a34de39987629a4b0ccc19b814b02f2324c04b806900da01bc6928d370b4208426a1d3f51a5209f46a382751a5e09ec65f833306620c7418f81790d82350aa09c5ff0d7e18baa08c33306620c7aa07c07f041150362b1836ca81719b49fd8672a8130e6c2b59258a80f17bca02c33706620932a01c47724d950062fc80d708494ffe01f93fd81be04029fdc56327f30ec41b653f78dca1bcc33653f586660cd413293810c0232fc1498d469a87350c1118c92a4ef17fc93b53df89424f7a9f9c32b0cfa20029f8d3f10832103452a53f194b6103c61f53ef807648941af442d885a1232302c6090c094fb633e86a4a7d7067c3b653e9813e073c0c353e7874e49629f2c1470d26139a9bdc70326f54f8e096867d05a14c5e18981f5262d4f8627f815ca7bf042c31b847290731e4c41c475d8ece1d72641c55d06c931ae258849d190531066358413081a31029eec41308122d029edc40d166d4f660e0812f09e64b2e9658518854f0af40848639054d4f469e891150cae46aa9e8c6530cb244629e3d3c715e6128c56f4c4fa7a2313a9ebc15302aa38929e8c4af27a14f5608c848ca7a7071c0934c4fa7a6313c2588adaa7a7126c24e8adea7a312b424c8af6a79f18dc32f53cd81ce038c0db53cb9602126c57c53c9895e129c62453c7895a129456c52558cf613d492a53c5866604ec0db53c382760b9a9e0c13d079213a29dfcc5d081e29c29dec40f184911c60d3836f07f211c420e84e4a77713ec9dcc4a724fd31ae629840918d54ede38685a70cf613c43525353841a174c9a94a6794ce2a0c2078c6a94cf10642068a66a76b176c05e8404a7434e845d852f185de07d497853b3880602f42ed925d04754ec60b791f0a75f4e048d953ad85a64eae9d48ad2a59b07340fa82ef0d0204d496682d327531e4c3d053a780fe4e7a9d2c24d2747074418d9266a743106450c535fa6be0d8a9cfc5970419486e90d8230a65f0c64997539d839a4b329cdc27d20b94c1e2829306a7334e64533840914b94e6620a840f18814e5e09d926aa72b1804316536b8d024daa9c9c03d01454e269c4814104c54e462af8628a7131da49c48264a71f167c107538d81de06ec0ad538b8cf61a929c4c60909cd4e1e01f8066a70b0444155538384a247629bec4fb038e4df29c0c0dd04c54dfe08c848aa6fb129c9bdc519247e1a8a0cbc1f5032d4de61ad835909c94dae0fa924126d60b4a9bbc27323b14dd61e5814509d14dc61e19370a6e7187c07b8f64a5874b0c0ab53718dba1b849b7c4e9034e1db29b6c83702b94dae3c98778a6d3010c0515367834e13a29b2c7230ff94d8e04993618e6e1ed29afc58126bb1c8c3d652fda5fa0d0a990c33326414d6e01f884100594d6691f8518a6af0c1c99c53558e8e1e8c1a153538b421db29a8c57507214b8634392e0a69f1c54980534d87021002996c1c1094e03c4996928aa69716f42f753498b2e08fc106534781ba4d1601f8100a68714bc29f862ca6830df41d9533f8d9a4cf637485eea6771f8c3f7533995a6057499bc74f0f4904de09b81390c614c560969314a66b04dc09c802ca62b0bfc98a53338212049a998c5ff24d94cbe09d9260a65b4ad4094532b87d64ca62b1862ca64f1b7c37386cca64b1cdc40b53238c8a1bea990c68d05ca181630286faa63f1724118525f83a2497a98ec58126371c8c3b052eb86164baa98cc6ef04754c5e09693158cfa0b4a989c59704154c462b191dea61f1c14986cad30d4a4c2e40e87a0a61307d416953078d0e4c1609e92e0a6071c8c40953018b7a20f297fc33f25fb4b0409352fba39a0ac297cc69309d54bde31d810f08e94bd61da83e884c31a3409f826105d14bce3a68754906f1d4441b52f1826a1a0416952ef9cbe088c83d52ed84b60aaa2e8c5d10bdd1cf639e8ad2a5d71c1456952e9827a13a2973c12f09f24b9633d84d2a5c71e7441a52e1878613a296fc5270b5d4b761e18402832f19f43528197105a1ddc11852db87864b660a3869309d14b5e1be8400a5ab1bbc24552d3837e4b463878ad2a59f170c118473d8e7a1e92966c71115a54b2e90c815ca59302cc95d52c7825a) (q (ReplayFast.packedGroup 6 0xf5c2f48e03098a2012007c133154a071c55594991bd60d4c64484c9098601bc0078e0319661d5c1f086db1c161c3438185a880972aaca4c8deb0a26144462b846f08422a940858989038e0d4c644804b06ea1fec263875703321fe43f384cb0986162470185191c161c0c35f8c5e899719fc6448ddd09a652e428b8d630b1a2012263c4c70996380a039c0731bb95346027857106f15336a5f83af29990dc6287851306e60dc438f87fb00d20ee42c383cd1bb9533e6fb8aa50dc61444378849d096219cc63954cd954a144425b8c43093a37daa5fc511072a52fc25b8df698c712c463154c98a225322917c5110a1e10cc937801d0a7248baa65c7c71af153261d884b6a9371b8c378949a8a4b00ec68d44cb899604d46ee94b907aa0f5c6b18e0b242632ca039d4b91ac5003e039804b059e149400754c7a56e1462a62c5890f9e1c9c3e387b10782000c3f254c380aa48baa60c69b18f552ee2888513297552fea4383991b9952f62068c76a97701541d6838c88ff087423f4b4b8a1e2d2c2798c7aa973143c28994b5811216841e654b18c0209a2a47c6c30a19383e34b850c95c3006c0514aa5a96237dc28884b7154a3774a5c83af1b992a96a478e0f1bd62b8455286f50dc6143c1ea85ef2966107ca5a54b9a91e383c6f583f115c3143c2898ae5083e2b82707d26f0a22527467385ff1c1e10d413f8d7ea963123c37186f10ce652c2a43c5110a26521aa5bc2b703d952d62068afaa967144c056cae1081a2bc2055c0ab015a1c7aa58d48f0a2212e46fb91c709362bcaa57c2d5063d2a462878a90a95b14442879494a9531444287851307160e3429b94a780360f32a51c2d506392bbe06e8100954b2a94555ce0f29463672548caef09e62a42552cd9d1c06143ca5394a91a360a04143826f1b5a339c6bf81790c020374659826905aa358c10a8aa509e22aaaa55c6010c5d52a668d94a91b39529e6ce94a71a3652a614380ff19cd529e6ce94a71b5a0a0468d54a79b3a380c28786c11c1652940bc8cb31a36088c55284ef15415296a528ce6a63f02bc98f54a5850e346aa51c2891a35523e288851315c6523c207824913c552861d79484a91f14442898ae3081a2bd290dc0af0b92486aa45c4610896383ca4c8deaa9131a0441c9382994f32cca478caf2942523c65794a32912329c6595489887a52746554ca7994e1544a44880d0f66522c1b254a39966523c6468039194e1544657845706ca1eb43919489195e528632c8c9ea91f523c659549f901a1ecc1b1549d8a22143ca4b549b8cda49c2a4cc5ff24dd525e06f8432a92b0d6c91054938d8a52460be850ca91f329ca45855106c61eb43919489291b1944938548b80763242653c5110a260e541cd9485194d52262a885110a2650246538c950ada1604a43c395290b01541c646a98e061aa2a41cb4b290313c45a253dd8d26051c173530d8e0a19ec9864cdb8b12155c66d53db89f618543fb928d0cbd2cc69ee93db166151fe38c8672a8fb0d7ca3dd35d0afd51e61d38551289d29e62588a78a8ef013c0f7545780de515aa0fc06f0b12507aa34c59728d151d6134853f041d488e39a9222a8e70b5492e45298d3614a2a38c7190cd651be37785ee80171094005837aa8db088ca30546ba4764842a34c2d5041d519e34384e2a8cb154c8db54618a9a5144a0ad31b236d4f560378092a67312fc8ed87190df54a6e09e84eaa3b712fc32084b69b030b541344d7980de162416742018b1608741004d4b8d121b22667c08701120b9a665c64d27a9331e02a8392998701bc2c491db059d326664c826f1939322e94d836697bb0ccc198817d28292ede37c81fb176e35cc13d8cd2976f333c37c81fb176e326413d8c8a976f0ccc1988bb71986331c22e84611af22f746c24cc384f609bc6654cbb837e4ce25eec17f28292ede6a08bb71a9609ec6614bb797ba2edc66382931b092f765db827d04f633aa5dbcbdd198e324c5db829d19952f76a30827b19752ede1998335066e2f745db81f516c532ee1998331197636026b7c0d71add518e2ae803b236d518610b8def8aba00ec91283669adf17e42134ccf8df207ec6f78d6f04f6333aa2ec6bf2827157c3174def8df207ec13a828d198d36f62c585ae9a8f157ca0948298f4e20a237cc1fb0df233ea692c6510b01348641487a70685345638583429a1b0c2c5b94d098a5e50e265dc6c1063d1be667b8c8f0df232ec199833104da349467f46f984e233da0fdc1fb0df2323a608c44906cd1be66a38333066a0cdc198826327020994011853f0c0208446798d21063e34346818cbb08961bb419986f90dca0cdc198831d02fe472c68a86c707b234242618c11179607d45ce4d219a4232ec1488cfe9acf1eac8ea81ee83f736f45de81fb19ca0a4c6b34da38b1616aa6b3c333066a0a1c13286011b45336e1b388150b552ef619a8333270107ee1998335270251846a38333066a07ec66d8c8b177a11246778cea977b00ec649856d074a0d943d6872328ba15fa0fdd46100760d34649856d1a8e076c1998335066e0a4c1318265004617c429f86010422359c6f7844b28c646dc1d283650f561fec0fc81fb1779518e3b287b306cd51861278333066a4e046e0829319a5517e02a8066a8bb177ca2dc3370662032c1265459844646da23fc58b08fd) (ReplayFast.packedGroup 6 0x1f466d082891c2119fe1118d0b04461084046800f0cfe0f9c3d8d4bb1a0d19fe2a683f11af21f1439194508c4352ec683856f873e1f42210c371009a0f6c2b7842100662aaa210c50f29262d14608949d1a1e003c1ed867f1a02086467a8c3d0842348c3d884490be6206461f830f0c4130fe328865324e2344a61ec5970dd606ac35f855f0c2217041728241041530465a2800f07b619fc2878215043e304435f855f0a1a05f4a2a8d550f5a0e942cb87230b8234c42ef8c2b8ada15fa608c21f0a1e3044a498db2982330441448d8a9823143ca494b4587b6143c682821f2926369233fc553168915be026837107b6003c2b78aab0cfe2d162a88d04955700d4682467f809a0dc42b78aab0f6a003c39b8b4507b6527433f4b498b2e083a5a2c50f0d7e14340a5809700de342a555c56f07b6003ca2a8d048adf15bc1ed949d001e143c2a9803315561afc286817d168a1ed4a2a8d7504ea36925a2c0331687154ca174aab8066003c2a983db15562d0c6e14aab8066003c2a983db15562d0e9128420955715bc1ed827d1ae9108600786e30a221bc421083630cd60e5425b49938ada33c22b7c611295a0f6c007856f0cff144c6828d231a1e342c2a88035089201bc1b38b910f6a1cdc20780928adf18441ed856e8c231804a2e456f801e154c01991b70eca1ecca5686e30de219b433f84218c220d8c2b784208cff370c1448d8e8c230e9c1b144c7839a1c441a1920b255510866dc8e011822379a1b8c04d001e33641b8842119aa154401a839b06c61eac8f583f129a23302210c351001e2a9437a86e30a22143c28983f1073e0f6c67485ef0a9a16242f38d79187e264c6338c610f8a47b43e483690e4620443ad8c5b0af616a42f884210c22194434b926f0c4e3d621b8ccd706e2013466c8cd700de003c33f84c719d119fe01a8551290e0d8c3d687230f6a1cdc552850f0afe19fc286814b0832024233fd4870aa200d41b187ad0e462a942c086510d7e33b4329927119c1145e2f385a8898f0d741dec08d0b4a0f9a1b8d4bb19a90136046800f034606ac1b8804d19c633640c184c70a2e0ef44018cd6877b33b46718cd508b6153c01a83670f5647b4037867f07e20ef233fc5110a1e130c66e835b244219fc6644aa58ada330233fc2731999145e6768ce319aa116c00786e30de2143c670866b0ca6145c63c44c799da003c37186f1098e3384335865308a2163633f851789e62d22263c4c519ba130c1d884c72976335a263c50f0a260e7c1f88c3c898b49bc29893f8809b0dc40268517098a131ca64858c8bef13bc531458da93a1b8c378866b0a2a143c7008de7088a1632263c04d06e2145c262949d291a144428784c71c0237c421d85f6898f003c3298de7088a131a262c4c5011a4fe42b083e8934315b469c49898ca25022005c5230a3e002a401c5110a2652823f3c56d1a6519fe2878c788bef130c24d8c6e8b1b130c63c404d86e201322b7c511072a12f2026ce07011a0fa4a4e8de91bb615bc6dd8561009a4fe46fa404d887e01322b7c08d06ba0f921bac56d1a7d0dc61b883750a2d14962cb85c08a2f02341f24375a93202341f493fb098a0dd46fa8de9009a37d425384910996144428983f115c501362888513297601346e544cba976372a1bad49906ea14546f343758ac6011c8ef850f0a26130c263843b06ea52ec6e483f109f6106463485bd18cd0dd6046806509fa0dd2263c4c30a1e144c62c851507e252ec6e444c59bb214546ed446f881e29b21bac1a30356143c4fe818709f61b045404371a93202340d181ab0a1e338c66c818319ba130c1ba837116890dd666c8ce329323374261808d0a1e0554668837509fe31ec36083e886eb526466e8371888610ec66a93fb19c104ce01991b68157130c6b740778c0203741344075997e4d843f240718cb6208c401404b881a3132007c04b1bee2aaca4c8deb154a1b8c378800f1c0610ec3398072801f2a940258df71556003c6df94991bd60f3c6ee807129763732038c46b07e201c2039c4b10a22127463940718a22144c2538c56809b11ac1f88c568097003c6df93fb1555003e55594991bd6143c007948b0886339c701804b1b5a1b0ca48404b9a360a046ce400f80961494007404b8aba346a007d4bf155652646f583650f6a1d9c6ce800f01a2035406b8ce71afe18041348101008632cc68d92090502358c16a8dac801f533ca5f83650f5653346e68aab0a22123c3e694991bd60d4c2878513001e31644d08c6f084e02ac1b985f70e3e012c026807500ee01ca026caab293237ac287851118de11bc552810b0a2631640e38c890eae0fd428b86da80972a94287851118de042c2898c59038e3224701804b0eae1fe4955840f081a30ac536824b18ed012e035807719660f5c6ee400fa99e52fc1b287ab299a373455594991bd6003c2638d9d07e22a940e387cd23d62aaca4c8deb06a632246ee94b91ac60774055804b084a14842f885f906f635fc03885f7009a4802038c51109e213cc63a8b43265e09a406e94a480970d4c2108370801f533ca5f83650f5653346e68aa5038e2aac288848f0f5e1edc8f691eb0f6a52646f5835319121bd4371850f0a26315c4c4810b08de012c38f837900d204cc28f856f001e3774a5c83cd1ac6165403680711c1617bc659819918b6)))) (q (q (ReplayFast.packedGroup 6 0x14b46538c95051a34c465994b91a7248dc6a286c10b82177c2bd86591a5932ce9048d26994f02448f6855118ea34e46538d270b1e01e41e084c31a7e0f846a282172469329e01e81b1035601fc016820f01d60b541468d30993f1ff41ca94bb1a66200c69e8073191214dc076949d009a16bc69d8c9519e2351421e8c750076179c69c8cdb042e08846938d31193701fc64bc0cb191b05e49b440738dc61bc46a48d35100652ec69e866b1a66194c22a80729913530c69a4c7982f203fa637d1c31a5531a637a86e30bdd319e3d78af78f6e16a23f3c17b01fd0dd62b68c671a7a2bdc0268c9518d234ec637843b087a0dd41ee87e698df15b46968c671a7a196437886e30ce601ce0398af298d32bdca4e809095ef319c2b68d3d1a5a047c37886e30ce619642888af709222bca633c56d0ad6200c69a4c51a93a34ea552c043020116be048804d001e52742d78d0f19220f641ef83e11a16341468b855108860d7c3d587cd01562a9467c4c3d80fe0832552c091238606c437882b0903f157ca1a41ed845607b23fec5110a2652123adc0430dd606ac06e8077005a01fc33a82e68b5f16bc048804d04a6010c07f810102f203742fac5f504de0a046b845f59b1609d46b645af8122013402383df193e040413780dd1935145e62c84fb18d1094e6538ca4812301340078c8d197a094c67485af0a2e02440078aa5197a0134646825319d216bc2a983df19aa00ec1b187ad0e463492048c3d919b20f7c66a85530b5e00ec1b187ab0f9a0f8467185f50bfe180466e8091199117d62af862c8b5f30f42d7451799da0134646825319d2003c65e85170b5f0f7c66a45178bea0f6466c83510aa60764552803b06c61eac3fd85870b1e331403f820f04fa0a3c6378cc884a7003c65e8553009a3234633825319da145c66c94b907a633141eb8cd5042e338c1d2803b103d145e1298ced0bea319c0078cbd0aa60764552804d191a0d443ff87b70b5e30f466a83dd19c61a6c28b45af997a0764129800f0aa601346468c67154a33b42fa83510ffe1edc3fe87230bce15ec2d4875b0d3633541ee8ce284a70134646800f04a630f4628856319a9094e633800f197a154c0ec8aa5009a32342d7852f0ac633541a6803b06c61eac3da91d50ff61d9c63c8cc528ca08846688cc100fe083c106822b05aa332412981ec98f3154c9144c758a1e144c04083cc98cf16242c58cd929723312628c395187a33542f8c04523bd16be2d785a5197a0134646800f0dea1b8c28785130be233541ee8ce307a6336426185ef0bce319c62883f10a2a335c1d58ce098df0b5466845f183b2154c552835300760d8c3d587fb0be21eb439192590ca218b23adc7ff0eb61edc3d985a90c2a0d7a2fac5110a1e17cc2fa8cdd292a332261fcc3f06bd3136403857a9823325ca5c8ca8973305e41934b53857e048c555d2c1067d264e6ef84c31bd911fe6088b52812709242e040918986110c6b7404d809a024c23f83d1197a2aac28785130b2a0f3403483d1001e34145a287b50f5a1cdc39189930122052c28785130b2a0f344d0c023002603f24c9c3a50aa210644c9857e8c43103c5cc447f88fe024c65e45afa932337223fc9a10126013400786211a2e11fc28a8d1288ff003ca5c8cf50c42345c23f94c91a0911fe2c5821d00da15341a6803508fe348ca4e8d0f0886494c90987ab0f6a1ebc16387cd0e6e1edc03b80970b5e33e427c8d6e8c4352e467a83cf0c4234123a8c7510db5188601a854d28aa162c10e806d006a188261fd35d24b12d0e1d3949f27cd11fe1a6845b08fe205492949a19a3e024e026800f012626845a18c3f0ada351261fc55329721f4461f8033236e1d943b087350e4650cc20c857e987f0e54a54839f1b9d30f6a43839b19ad2d0e026809316862682608c4f319092d0e007858b29721f442a992110066154c61e49a1809a52e404987d1001e1bd437586e3035633146b28b4313420b9c6aa85ef0bce2c3417b8b70934352e401987d11aca003c6088d5f1342154c2f384ff0a3a30f640b876728b1304600785532972527440c8d5b1ad20f3c6ab8449074a4fba4d0c0330aa6143c28989a0968700cc2a9850f0a26052c4d0d1b70eca1d8c39a87b7012e01a41e6858724211f4611182151ac9024e02694b90126085410f8d551aa20a241378d691a9a1ec62af86c12955024e019800f0aa61ec43da945501251ec60198b43001d024e287804d0a2616541e6806907a200cc007855324461f9c01985530126106420a942b236d19fe1f894d08c43143c61e442187e20dc640891ed1af101360268371084219fc3e889a10b1201bc310800f0a9a02346088c3f189a1a5c66183e707e21ec2626c04d06e2108433f87d1001e153431089a100de143c286814b012e1cdc40b92349823143c3b287630e6a304261fc00f0fa218842a694589343188400787d10a9a342c61f9459001e2684a4e8dd50a9a1bd437185110eca1d843d98723007e31346da94bb0ac64fec6e291df1bb217bc1ca846b0bce2bd42bd84ab18e131362a69454987f378c1448d92987b1ed43d7873718231edc04b85af0296383a310c0331a1600cc01a87d1001e188468247d183621bc46d08d1f05621f448e1826f1b052d162a894548cff108402683710cfe4ae46d8821f1a3d20660be850f291d) (ReplayFast.packedGroup 6 0x523620f847297fb0b1415c8bfca917044c21b4d1b9e763d1c1cd8f5c8273008c09c8d1aa90f06941575479821234d2963c1c105f64b1a271c4e909c6050493252c381de4b0aa3bd2c1114551b631b8474a58706ec9618122a8d71274638545da3e2046a331c639057a198aa2cc4a709622e82555c1c501de0c0c5558124a8ab03940db54518606382aa1ac147027e10daa17c4b10e1247f609391fd0cbd50ae08c82b0a84f007403353f186321b32912c03b24494f9e2b89476a7c712c45d450bd9eba09ec85e523781ca48da3f5c1bf06161faa9f0c7e30f414f6e9e68436a44b48946ad53c98066488ca1940038066488c001536d825e4db49c5415f82be06340b04751806e46da094c7511b890496094818f02494f1e09680f7252d4f06275850c99032bf424e8c80a6ff04fc318537d82fe0c9a9b9c70b25fd4d869b082c3056e275a9b0ca39056a27a29abd35705860adc560535797fa0ad457e4c3395a20b0c61952ff838a4bfa6f5c07d1bd54c160bf83e2a5d7336c18a85aca5c3010403352d3862a4e4a95fc5050d8d4a0693a8afd094e31f293ec40f184549d625884a515e149be31c8d38a4a7016423e8390a46f0b5c1345235895e12c46294d959b2a4f1a914c7470f1a208c69a812304fe197a910c6ff0c2e197a909c639021220fa570c01115c1330e30b8cc2a423126c5514ba9955212745d44deb82d2028a3dfc0431bd51dae3b587bf0e5537760098ddca4170aec54c5201a3d60dea8e5c2db041d3df62568a9c9c23048c0c981569c1f03741334e0ba556482c6b24e038caa46a26fbc68123e537b65d18617174137ae0bc80fb0133008c051409581ea2c2a001c099000602526efc40f17292dce6ef830505da2dca6efcb6905f22e026eec01b00cd2ed630f861b1769376607082669b9f01541c74dcda8f60d8a5a1c5511685097e2a2825e993307ec64c45038886140a6e4c03328d934e637f8d389b8b07049f04dbf8e064df26dcc50126e5206e24d881a914307044504ca789e6329a6dac0cb272536ce01994589913157c6444db18ada51e26d6c54d28a136962a692349b3b0cbca134d9589624f226c9c4f7257d361e27b927c9ab715746ad41ff843a07fa08ac1150561360e18392d2885b19142164d7f85fe4f8a6bcc507278135d60df92ea9ae314149704d698a0e4c126b2c7110679358e28791ca9ab700ec1b14d57873e0e947e54d5591da10244744d4d83c607846a4c31f064e351609d82e89a7f3df476084611ee507fe036858b03fd34f61e380b7080134ee326937e9a7312949ed4d358c720a92699ca6527e134c609e84e69a5b01641c64d2b834a06740c145998b320f32532c415082610245324d278ae60e3a692c057036d346e080818283df15b40f74d078c0a09a2637c513016606da451c1c50245228627985188fd3228445185488f9f126c6374503898602ac28187e90f9d33c667880f701de2b32678ca8d01ea2ca2674c41f09ee3d5214bc251052d339e2e9854899c30704388935699b701fc1074cd98dc21ba43634cd78e2619aa664c1d10691329e0978c94993f07040ad4c9583820572637c709279d3176149827f19f131462798a6c98731804314498982f249e24bdc2d500ed1d6e2af85f98b2e32221b8c55f249a1b0429f85c080e7316c2078a6e8017002c0268091192a33c402180731a9209f41478d2b193e34c2039c1b10de234b4158826f18dd002e1b880730bf234cc1cd8cd70aa20d943d68723001634f44c492708bf3002c69e93fb0bf234ec1b8800b1a7a01cc2898d490a9e17cc1cf875b1a720fc41d88c388eb701cc1a7837529720f4c6938c9507a207746a2821d0b1651aa2fcc00b1a7a5264a4d400b80e60e8462e800b1a6633242888513009a024464a949d07a634ec69c846b07e230ea005cc5d00e60e841ba855119ae329c0268091192a33c40ec8c51069e1444235843d12f625f41b287ab23d61f34005837b0ff601242f985f91a921d6c6954ca798ba01cc1d0851106e2329c69d846b1885329e288850f194d335e01d8cf0994f0d6c91094991a5609fc6a44c5d98ba01cc1b7848f0765317662e8c950a2a0f7469f4c5d99ae31741ed8d4498bb01341b88cd91a7201cc28885a518ba526469d8c6908d6179c6384c5d80e6123c37186f10a2619ac65383f118b93366039848f06de335c1e783b299af145469f4cc980820dc403983a1091e1b8c37893110cd63124653cd490ca634f21b8c371194e33241438d8f2932112c6ca4cc986e234cc653837101da1444287846125020d6c910827b1b0d329e1b88ca71a0a11846914ca7994e3316a4c8d0e994f0dc42258d0486e30dc4298856324de329c691844d1a1d329e03983710a6249bc2b18cc50ac20f741e78cd7089a35221b8c07327f20db465383db07ba0f3c664837108b2110466b94991a910dc62a98dd9195e0dc46fd4cd78aa632ac6ea8ded06e30fc41b89236999349d46898d0f08b252646914cc5998a381c2268de8998b117c2238df0994f329ca4c8cc11c0e11646fa4cc188be114c7004ca7994e32ce22984471bcd329e6f484411be9327e0bc91d680e701cc69a4c898d821702039ccf100e6526464f80911a760dd4a5d8d33100634f422b87fd072a154401c83650f5a1c8c3d787b70f6a1d9c3d5805500e6322429e853b0a6e)) (q (ReplayFast.packedGroup 6 0x4842ae1c2231f0156063848518aa5f56742f3958098e7471c63984b12a5d55ae718956a95432a8424e8b9aab8312442538aa29cb33964111821d1f09396672c82171c71395e4da89bb083e26a2718ce311cad5606ac0821d04463e3aac0d581042e398a841d00321063aea718c225043608847184e57ab3638dc10b8e56ab37088cacd55bf881a260aadec0551a4d56ee1be8d3aab7320249538457087a3d62adbcfc51d2e085483455b5a4ba0f92ad9c397074a44b2ad8c56106d956be09392c1067556b62b983f71b9d052604384e10291563eac78213043e3962accd3e71dcd4bbe9779598ab4b5694ace546ba8d62bc42488af4a8d7129ca3555ab999612e2ad4c21720b1569e2c4858b20a556967c0821d1c69568e5c5840d170556865c28aa1093e2e6aacfc21f1cc956767da8e87042a416aacdc21d044a3e0a977d2ef1f16087471f5599a0f63acc10a8ff8ab2f547c56e542980f250a2acac44108a64682ac9c45908a210fc7aa559196462df2ac7cf85043238e2ac6ce931f820854832455b8ab64012ac5cf111e42112478b55898aae154480155878aa615642ae917ca98b5314230844b22095316874844d21bd40268148217201135bea628d6eab0b123425c5215a42a0b3aac1c41311f955de178957695770aec55d55818bce390a841c21521054bbe10b92eeaaff084c8a4554f83c6553aaa5c60b2a9555f603284beaaf7457ca689038aaf315749e44d2f87e23f9a600d04f042e3e9a58fcb1f164e2dd417d8c0096d734bc54d4b1f963e0c1c1788b6a963f2c1c1778b1eaaef04b465d5575857a2f8a905cd2f24162aa2ab9d12b228e45247498dc91f8155c688a82231f6555be1d2839f21b92c6e15e951095172a2c58d556d9d2e088c7e2556b9d3241ac10a8fc6aac315649e44b23aac22c341778b2295170b1454553db8dee1bd49ed55699eaa112479e4c9f825e13cc64f52258aa64f22611c55d24492fb65f7840d17d930566118413081a3052611cc190812308aab3d1c7185e12c456655659b2a079a639cc73093a2bcaab1c3c30801558618382f116e14f2610a93c8aa1b4a44a86926aaa8708547fa54ed9b2a550aa2ac6e9027e51541744b1b96360ae454b4c39891e53b23cdc55f18711e3e78c8faf04f6423236dc32b0c720adc12886db0f1e1e6caafcd350327064c168555d8c2a129427d937aaab7103c60a552b809e07c298ad52b26294a0e9418548aab30df424647418e82203aa76d4ed189d05860778160aaaf0e942a89224980b19ec60255559e1e422413d8fa4a8a313f4a28555386fa332aaa8c81d0d3d553ea2a802caa9b0b0c564554b81d210da34cc69914a20b0c4ed4699857e0b044f4465b90021a6432d5425807a019a51cca39284a0b1415e8a2c947329444f482b9147138460dd80ef1c212f5624e8bd495172a3415d8a8aaa933b4c0198e24aa8f43ac884839b21c1547e209951eaa8b4ad4092535989fe4d62a2ac6f70dea0384a2a537f82864dfaaa1c4bf03cd261e4c384af115550be0e3942e99033204258849b15e955063008266aa7f02cc2004d4395820aec5684bfd97fa350aa9ec1cd0382071c54650bda17a3fdaa9dcac303cd545627984fd188953b6a1e94eca66f1c2c3878c5282c30c0ca8a933702c154e603e807b036d54de02280a2aa6b166c1065533885e139aa98c085036d54be24d8aecaa470af4a91552d8cfa0bf46df552b97d24fb2a94c107055d37de6fb88a0a4b7185c384925aa40713cc0979202a94b0d6c9f289c29b8b13fca528dc4aa4f166c10554fd821618dc25582c329f95496029811aaa471bfca914b1781de03d458b5523837612ac07886152a21493e33d924eaa4318ac8d4551f881a2b5aa8ec3b107c54a5e0789296a453042431c9228905320a46b24cc7998e0eca5afc2b516bd546e47588e90a9154263819508aa3310545075517803e0e3aa8ac1bf06060cfaa70c4fb29c151461609450aa2714e429f85dcaa23042431c943a96070c0c1768b02aa1f18a48d9550d82860832a7cc6e90dde0974a8382ae82b714040ad5459a9f25164554550b825a0bdc9235509838e129c07a84fb298d4ad695a8518aa0f0694174550586fa1212a81c1c71a7154062c885c0a9ff078c1564661a51a198292dd25b0a31339e2eb8ce69eaf3d5c21e8f409efb0c445824ba19efa2e3455484a917413df67be84b309562e12a7ec0f50c3650eaa7dcb7505722d82a1ec35b06ae1212697d43d1a5d53e625294591541222644388890a9153de48089030a9153d613f8f9aa9e7129c0e380f1256e4a2aa78c681026a1342a77c095154203dc54454eda39e122a332c5ff0c59198633286d50cc153ae05f81b6a9d314142744a0f941e1024506525b8fe21fbc411881d0cbe1b6492d54e786321b22a45c48b29161212a72c083041920de93284ea82b71a8c41b815aa9c7042c97f47558f261d529acd35927d953861828e0aa9bf0b041618a9aa9bb142c36654db81e2057aa6cc50925d150eea1d865ea9af0b5410554d58fe21f5423254d38046007405f54cfa6b21aa2a66c10f08e5532607780f5168d02560778094a97f1b84377866ca9130cb4a4454a98832103450754a5a43214623a4c6170dfe1d143a4881d104e1a8436c865ea9430154200549b872e3f52a49c31704d1524638184fb0a31) (q (ReplayFast.packedGroup 6 0x338a681c13d27c6142490683d9030d338e20c8af099a7082404195309963190c3394c99a98a562a647d54b19952dae20f93de968b04940e293549007448c1cf911a8ffb32646474795a8ba06da3c1ce45042639923a0c3e52b8e0fb239fc2251c690a8e1518b6a8e5315742a990e48ab715442ad4725a2560fc489a46db8b4e034a32ec1e10475178632182ae8ad34cd40c044cb9cb241c47eb82151d4512ce10091e50ebe36ca213cd03084e334c13d82931b81109e6818333066a4e046b9826f1b190d4e2ac94531b650a8e19c920a852b032ca1240d5a3e24d12069c0d31ebe45dc225919c81a73d5c22b844122dd002e0058d1680df0774036871e801701bc6dd84cb001e002c0378dbb07a6376c06a83df1c0a15bca30406f8aba00ec06a800f236e1d943d98363072a0e6c3fe8dca801732c414a8dbb2976372c0058ddb07a238146d987610e4636b4007400b8016154c007400b996201bc14a8dbb006603540ec91b70eca52ec6e5834f009a034c394804f00150a56658803301aa15748db87650f660d9c14a8e07293237a4225804c852b1184224829519c5035606a84271b96003ca6185670a72200c6fa8353054636ec2ae803b168a2d0c3d686510e4615fc2f38e050b5e49341468da8884f0d4c1518dbb0076003c005804f0966357c10b82151c0a32c41ec84268967002c027800f06a60a8c6dd803b2972109e6ed83f1168a48c43d44353854636ec1d2800e85470a8c06a800f07524fec6fa42a381aa0a8c70282210446085c6d48cb11abe01fc1e98ddb293237a4288851329764fec6da8dcb1bea05e41f8846b19c6110462b42a381aa52646f4835303b20f7c6588033042a087c6af8da92972165c6448ddb0bbe003c005804d00de154c1ba857f01a6201c151871e81ab381c06a8d5f042608546d48cb1052609f467187251af50b4690a8d5a81ab381c14980d48547013c2654295a93a37a206ac0d519c6013464d8cb081ab381c1478da881a703540698d7b295a37a212cc703299d04c62f98426821b00ec01c8ec481f30adc12886390cfa1bfc30b955f0f0620844168297052a488432e86a30d42114c2a6810d0f2a35fc16882590262085c36d85e10ad200dc8db87650ec21cfc39180f9096615fa086c6170cfa1bfc12882b72abe20b435086a30c72208432e854d0f060a5c9108295006e1e3415194791a6a15b408686db0bc2114c27f84ad01f21d042bf555f8f121e44aaf526b862e49aa3f1c64109091b5636a86d3083e11cc26887d98fc61f622ecc3370bb21bea965c1c1259505160a29620ac0700f4b01562b86fa587ab13c1470cc610d4b135629828e589e34982e482c30afc0b0483b8c8212d441d56259996552c90e562386920932b07c3590abe583aaeac6e10dbe5752b10c1410059587e2438485035a1bbc202561d86fe175c202536787fe100437781ad09194be61ff84010dd24d9a331c14725f116c633185b128f11a3e345868f0a91586e2e7876cac3302cc2025617808e477ab0ac6ef07ee1232b09c017005203f2b08c0552849583e2ca85488f971f2c3dd560d8bd61beaa0dc3af2835582e2e796098e3217ba626d1eb1899581e1d79386a5bf162c96f560588ee14c42969265003a0ebc1c85603810200b2b00c07b01021db2affc0df00594a0e1aa8369250557f63e5880a878316241e048438b9e210c9cf55fbaa4e50b43b655f98c46189467355f7866a190c37d4ea58c8219b274fce9f1d4a0e6c75855f58c92122a9c7c2dd271d57ce3028264abe357c44d7861b139d57c630f8617135557be30386030df557b632286fb0c0e1232af5c4451f9d57a62248fec97d32fa416955e78bfa17ec37d415d837a0c4c047815cabcb1a2417455e38cf613d434f4d9986122b4a6cbcd991b2e06daae9c10b058a574aaf0c63f0c7a1522aefc7132bbb476c33655db8b2e336aaecc719255e18f4311866ca1ff43fc886844921c1575e32095d586fa20ec0d68404aba74f4cae8d2c1257951b608584a128d94ece9d9824c9a431c241608d210f9d573e38986c6ab9b0df49da55cb858a4af2ae4c64109152aae15f8aaaab8f16541e655178aea1beaa88c3e907ca50e62b091dea6334c6415741c983922b4a39ec1c90e7a03129d6c55f287217029b6c35906aa150429985c107c54b462ff843094ff14f4a8b4a7d94ea2dd41828b8e94eb0c041878c1c94c723a4475802c949b14b429b85c09483086c7e2405787160e4402b876c946b06f4189808f26d91e4e2c985c083271e8c3cf878d0f22064c15246858d0e1e4c53f95c7149a28943448a410d0a1b74373866d142a082c35686af03ea332453689fd09fa0bdc83347938d0e571c52682470d0e1e4c53e89e50e0e28942e3868914820cac33b8a3514ea18dc250880110424b4432f4a358d0e1a2437389e50962071c3838a6d0c3603d4a888a3502324874417848d081a104c531837d14b14b4630d8a6c8f271a1c16189e483230bbc0fa870f0b8e1e4c1188191032a4eb23c9c7790eee1e4c3cf82d3031a4b42ae3c3390dd21b742f7824c8017002c00755c58e1a1c0c61a558989fa13bc5a6556faade43941cb90ee903713bc40d54d98aba5622a15c643285551e615e94789b6715646d953e38d0e53629cbc64d285510b6089842c9af31a3c6bc521186324e5a5d4cba927c6) (ReplayFast.packedGroup 6 0x423413e910c869707741a583b707720d6c89e8355223e00ac00c81031e56112c47943b986b644f41aa911f0a8a14cc0a5862f0a16451422195fe876f00ac00c914b0526040479543738e06480a1b0c35906b642ec85b84c321650d2e0ee8281051a59bc78c41dd804e15041ac835b1fca3fac0ee8f8b06963f04106820f2c7e198c182830311f6241c45a84c30a163fd21a5c3551fa200ac00c834b006a00e471f86751da50d2e1b981dd1f160d5c7ee835b1fd60d647f283551fa2009c2a0834b108a0834107963b0cc60b5447788fb1f360ee41db836086e700ac1aa801906b649cc999810302fa3fd20eec3571fba0d6c7f583591fca0d547e8854500560d2c0ee80790b1e1f243b99251058e09a47cd82c91f8251341b092731fea3994999436181ae0d843d591ed0f9a1c7c1678373280151361aa8fd1004e00d401c8e3f192e3b4a3e4c3591fca163c03c83571fba1f24a26567386aa0d5c1d94e6580560064732567182f2028ab37c02b003204028c5c35506b20d6c8b28449231559b62619416aa5715c4a95566b86aa0d6c95391792cd33d84225919eaccf19b437386c8accb24fc66589b6ab73009c1aa801906b2103cb2c899d0b7a0f8cadc83e6acc70cb4197890aacc3091c431565f848a218ab2ed65b004e0d54285809f0e81596e2829646ac970d5c1ac953eab73142c051496f8b7a596a4b3c48f2b71218eb25896f2cb2259c207824910c5065e17e8196ac9759741ab8359081a592ab2ec41910c5596e1aa835907c5364e27f81c10e0612446c9933b0a3159661ab83592c65592ea9f8966ac8b5914b2588dcacaf12dc8ed848cacab0c34923563f847e58fa4c0c35506b2027c28583ea914b0d541ac83e6912b22943318894928b0d641ad89450cc626029f6c5a727d9594e42d8ccb10e10a9e3c682a6aca321bc427c4fd09de213c9bc8874ac9f1c2438689c6ac7f08f4b1f564d917a332c467564b89e6270ab24d0011f3a09cc7d8564786b20d6ca33564589fe13c4469564389fe13ec4665641896a50f6320943cac7f0904b1f415b81ee187c0ad563f90c658ec4b3841112dd58f62839378ac77176c1ab8359017a101ab1cd19b22e611248d256378da2453c83382171f851b46b1b86d11ffd58de109822120fd58d6010801900cd4de609e9378abff57fc466563186ae0d642e185c5080e2632affd5ff06ae0d6404f886f2c62103c4c696338b9e0ffab18c09f2c37586c43751e186ae0d6405380a923c158b6258849d2c5a26ac320899eac5f0d5c1ad8109021657eab16c48f093a50f44cf56218b4a0f8ab0dc419135157fe1aa835907c957ee49a8ccb133d47864c691e1122d56f6120820c9e533c9c79684c31e51562ea58882f01ca0412ac3c2f32ab9557e37d84df1ab954c61ea876ca9d70ac4a6ec5750c9a5062a67c2f327d9530e04383cca97715d43209418a8c3173cade45918b22164c37d53d38962042415e93d2a8bb54e4a7553ef8aba4fba9efc61f094e4f7aa29c5ff0c5d513e7b08ed304fa3c12a08c2890502452a9efc4fb04b14e06a6480f715294d8e3898672a6ab13542864ddf9bbe285a8cec50502092f9e5f382b523394cce7e88feb08963b4a991c49129c14b7e0898dfea49b17fc21b52438dde1b843395221ab0e53647eb854d1fa9485631186250a91482e7fb86551ff5380e70191a699631c6c65851e589622a9a8cec2b315a1352e38b8d4aa2df437c21f90e897cf2b0415f8be6a14f3d0c2288f3ca0e30834104859f05c93d5e1af856d28f539960be81029c0f00d41b14e05806a4d8a6ffc641091137e601c83629beb15442b68dcc9be73ecc3298fb69bd317fcb074acd9a2e2b326f2c40f15cd376e059961a9baf142c1f64da78ada513a6bbc22b27cd35be04485a104193576af784369a2317fc26a843699bf09f414782931df532b6656827b051a429a656cf3304ea3c325eec71706365372190c209016e57ea12bc52f0a7e18ba12ac2b92665076e0ed8cad1a22095c6fc8d291aba085412a42579a22076c656822304a9076e0ed8255835e06cc37281a103520cd437983311b2e19cc15141db9a82357468881db084e085c1ef8df883b7076c6fc825504ae1b04a0842559a2209546bb82751b4d095e6ff8d1104aa09f46bb425583fe0d740fd81db1bf206bc0d986e5034206a419a86f3066234a46ae8d970cde085415141ff86660cd467741db86660cd46ed8dff03b633bc6bb41db9a22076c046835d176e2f746ae82170076155c199833104ea369c0bc83210d2e07ae96f91b683b72f746ae858b0aae0d346498cad006a087403681eb029632fc0ed873083d72f746ae8cad1a2209d46d3806d043a00d42c58557069a324c66f81dba3ca08040ff81db04ae09543fd81eb0e3d337e1998331102236f434b832097bb2f746d382751a212f7619b8333285a2f7466f81af036606840d482711b2d2f766eb8ddb1bfe1bb40d48bdd09d237cc93b8de50986110c6b74ddb9a220ccc19a829304fa337c9c08d769b9709448444dc18a224c8a6ddc60504d536a68f8810085af0b5c1354d8d97fa2bf23e9c03f2bfd1d5e19681090ead119e28c84670fa61fba6bfc705025e13e465d4d7b8d12490a62eccbd18ba348a6b9c52d0a7218ba671cce313c103e617c80f89abf1c6c6644d179a2e09144f04d17848e))))) (q (q (q (ReplayFast.packedGroup 6 0x19f43f589b1026a23dc17e955d0d460734416963f0f224c2448547eb85960ef440d87eb05fa23ea3f5c81b0c6e185437f867d2aba1a8c0e581cd105a21d4b1f93f32c96247c2e489908597090c05483bd06ae0d6c4d788dd0596332c4db881b2c7a270a165c7eb0152090c46e82cb077a246c4d7832b06ae0d643848885138613bc42b87ed1002170c44683ff133922362e489292c7e0bbc48348858152090cb1e88dc8fd702a412188dd2c7a02a44e1893f0486237416583bd123626bc195870909de215c3f687f910021fac3d3963f10d70aec6b247eb8fd624a242bc7f7038e22c2165c35906b619dc340929b1385090e12180a910d658fc4948863077a07042498709135e13f428c87ed0ff21e9c42b867706b20d6c34089c309d6069c0cd8777110a0bac1658349237e4c7c4ce4885848602a41de89af025a4a5c458486b8152090c4d7929f1161215e0e0870912360cac40087eb125258fc1788ad28fd717242e3899d2cb2272a121c14b2c86215c44f885703ba0bfc1de86ff0cfa04b419588f310d6245cb1f87eb21661e7c4378801016258c412189a890d758bc0dd812d262e1e643a78d9d02ba2634b25886e90af0bfc1de814b0a8a14cc0548627058e00ac1aa801906b6185407e9143064614cc013854106aa00641ac82470b82091405183e68eaf4d9c4ce40a9acb602a20eec3bd06ae0d6c4ae40a9877a235c05488fb0e12124c1aa83590b7a59644c8840f10ea0f9c4c083e3011a234c276812d05f64b2a054c8d70b7a0ef4249835506b202a40ee88cd2cfa13cc3f7874d07ce023496388f283bb16f41aa835903b902a62de835506b202a40eec50b07c502a627783bd10361c24b2c86810656124c1ab835b01523f9446488cf199622f44b7963f1172172440087ed0fee071c44240a9892602a4950963e8153124c1de881b2cb216f416380270a8208440ee88ad03820ef438481350d020cac054824b10ad02a624983bd2cfa1fe40e0813510d6244c48580a90eae2232435c3bd0e120cac249835706b6029c901810710d659342e48df70c665612435c4932cfa1fe40e08709026a0cac31c87571bee172444e485790d6215cb1680af0b92484c42548d7877a0d5c1ac835b2c9e23644d489bb103613bc4da8ccb1276235c47f963f124617249b3899691ff124c15d8e0b05de23fa46bc35706b6206c4da8ccb127618e434084ef0656124c1ac8df71002235c3f687f703964d9cb2e887891b3236420689912c96106443a4903883e533246cc3bd0926106446c964b120617142e3898d1226206c277963f2c9a25be15d84c69207593c20c88d9081a240a4aec6370c7257ea481d64b06560ef4249898d1036593431c8df72cba232246cc3bd06ae0d641ad886f103621c4206936710d522b6950886290fb17142e48922877b0ef44e3841910fa1034b258998877b124c1aa835906b622b4331965b12ba273c38189030a0e23640e082ff025a4d641de8dc4920722b4b2d89cf0e060d6c1ac866312ba124c1aa937911b2070417f962126b122b6b2c89991356124c013835506b226fc27788ad1206273c381867b0e820f8c2d2896f106a1fd4945840f11b2027c43e496f8e0626ac30f869e920725bc456c9bf1206142c45688d8aca70fc4b4248ad935613bcb2c8999092622b49558863081e092c43e48ad825e07044d584ef0fde1d3445685bd06aa0d640ac808d07cd240e4df965913321434b4389cf135613bc249835506b2027c1f385a512064e2eb29870306124aac91f938aad0f103c43e568586aa0d5c7a584491e6922b607888ac9e8b0d5c1ac835b1e9a0fc47a24eab88c23aac0bd8f4c993f03bc64f5683a746218ab40c867081e10644bb9659130959fe2048413132d59f638488a0acf7212cb25889c92370d5c1ad8637123559e67618ee904fa3bdab3bc3150ee559d618282c11ac920a641493ce9147042c45156738a8a14cc2a0853b06ae0d6c31b86390fd2332c448566f8c2e42eab29c24b10c51fae16287ea912b0d641ad8894ac9b0d5c1ad89331996263ab16c35706b6594aaa8c35706b6042c0849664923718e4b32490b86ae0d6c4858ccb12353f961ab835b0c6e18e4b2641dd892607740138fe4a92755443f7544da926499aa1ec44122d9478621d8f38a2eb0d5c1ac840d2a7e25da8b7c30b1afd25f68b78455087a44124bcc3a922b912a605291e0892712a44be89791136124c44f4979892e127c4bc497d891e59ca254d175133e123c2a285330a8214ec3f484a92ce625f2939c44108ae44728c2c9b5049621c28bad175091e50f445684a72c5945d625884a5113d45662e38996a27b190c33750bb9f6e417410a8e88a16f19ec38286a2a167023c65d4fe59b6a4bba732c2231f8102ae01d855d0155322e1118e808157322c05548ef8d822e62422c64305591f26b1f89168ee704ec1704675a2560e6c8a343b9872e19d20eec3b903ba0e5c1ab8675874a46121dcc1dd06aa0d5c1b0d159073e45d21a5cfd1072e3f720eec34b05d607742a2802b06b20ee433a831906364f8c285826911f6218c1b0826f1c1613bc47946758a8a14cc317802b0032040433a43b983ba151401585330032040c1dc862f2cd6233444f835501de308c79d43b9803200ac08183b90ceb59ac47943b98696009c1aa83590d821b0c6da83ea876f) (ReplayFast.packedGroup 6 0x124c4d284f3098d1a7e1de8709265a0a9a30cc0a50b93218c18b87172c7e1a2401385410692066c10682e687e7074c1a442a7854e01941f944c9881e22721fac4ef09fa234a1f9c84b014a1a5c20c95b911510a9e153963507e623141fa8475849226121fac8eb09260ef403889452cfa1fe43d38d832cbd0fceb1a964b07e602942de967e87e70d541ac80cb07cd0a9eb1a80a52c965972125c35906b621d4331885e84870ca419787c8814b01c41de849306aa0d641ad80a5129a26bc33186ff134a22344c68243119a14341f2808d08ea4f62121c35b06b2198c4d284f109260d54207840d10de26a404f83e70b4a4e2c47940a587ea0fcc22580a50486092c15385450a66189c038802b00320d5c1ac835b0a1a198c3f4894907e203f47a543f3814a090c12582a70a8a14cc313807106ae0d641ad918307e2143433189492cb254fc34f40a584960ef430a88dd06b60d6403889610cc6270c09783f508c211240158019014a03f47a240a591ba0d5c1ac8619133a26dcb1d953f080224a444080a5065e06f445895510fbd090e12583f50a8a14cc313802b06aa00641ad83f30992110c12144c9805600641ad91a108ba03f47ac43f3805600641ad845b0892118407e8f548497092c1f995f126f20a9c2a285330c4e0ef41ab835b09f6461c8d083f10fd6221420f899087e70d541ac83e5013e1d5a125c3f5077a13b4125861508921184458891b09260d5c1ad81c72aa21fdc3f887470fb6048c23982bd2cc9092e15385450a66189c1de849306ae0d641ad824b233e460c1f884b908d24d9c442424b8a0e0fd415385450a66189c1de844b049621f420f886a849713b41aa835706b20fc46e88f4b02f605f41f391310b4a0fcc4e1840f081a21d44dd824b10c60c2447d43f387e6132420f85c912361c248f988568b93124c1ab835b0dfe578c41a882d0fea200431c840f081a4aacb16886304964614665893a87eb17244028507100a0a9c1de835506ae0d6c448861513860fd48ab83f1133a592cb2c88810832272a1fac61509da11341fa48918a8a14cc313835506b645c41ac835722c221f420f83bd10d721acb2c888490d70ef44358885933a59340ee889c90d70d5c1ac835b2c964d9c435887090fb0d5c1ac835b1322592cb2c936710ea21ae20c8e56900b172415385450a66189c1aa835706b20d6c9bc95f122f645848b884c313221faeb2c936c8eaf2204adc936c8b930a9c2a285330c4e0ef41aa835706b20d6c2e487eb100a21ac30a88dd294a13dc8b6915b083e0fc43ab89b690d70d541ad917b22e2130c4698501294920162a285330c4e01c41de835512c2255430a84f522f51fae2a285330c4e01c41de835506ae0d641ad866325f225844a4861522c117262a285330c4e0ef4015835500320d6c2e491710c2a237407e88b101e23ce22e4c5450a66189c038835506ae0d641ad85c922c2143433189490fd3592cb2c869f90be10644ac461986ae0d641ad846926ce59344ce88c92a4622722e4c2a70a8a14cc3138071077a00ac00c835706b20d6c30a844d12c2198c4e1841f136e4d9c4ce80fd2ca50a9e2a285330c4e01c41de835506b20d6c153916322d21854222844d12c2198c4e183f5883e26dc1ab835b199624fc24988b110ae071caa882bd256d0a9e2a285330c4e0d641ad87e9054e463c22185c90a0e1514299862706b20a9c3f4835b231e110c2e4844b1ea205ec1ab91811bc2124c8c9835507ce16941de835706b20d6c25c8ccb26ce18641de86ff07ea224449b81c72bc648fc3fb43f5877a1bfc038863903ba227444a83f5249e578a0eec63903b9186624988b1127e1c240e38b1a854f1fa42a285330c4e0ef4249835706b20d6c30a861908b6462c22485c922fe1a7c1cb8e07116212e43d584691996215c8f5893f0fe21cac15347e9805600641ac835b0fd2112423080fd1e991fa62a285330c4e00ac00c835906b6463c22580fd1ea11a7e1ac835b08923aaa2e4c35506b20d6c8b3918d0892465a29dc35706b62544665892c88eb0c4c47942cb8dba3322121c0fd250d02a62d285ee80e301c412183bd0596233430a96430dfe19f405488b505fa557435182c9831a2fa2054c243077a0b2c46687e92c7e22e40fa88b480e301c412195ff26f20ef416585450a6602a431382c70056009c2a0835506b20d6c30a84fb0fd24a1c442963f04d608448619081059245440bc83e483bb0af4a81407189da0ef416586ff0cfa0cac2498507110a01c40ee89350a762234b1f8863131a245c2e488050fea14640e38d1680e313b42838475110a0ef4165861500e218e4b39952d11c501c627687eb0fd2218c30a86ff0cfa0cac249835506ae0d641ad880100e220b4351869f05d60bf42d285e726ce33241f3871d013e377a3f5c7e92c7e0d5c1ac835b0fd64d9c43e915912251faeb3087e98cfa0734ac3453b85e60aec705447585960ef444284750c2a151429985410a761fac47b952d0fd111d61de82cb0dfe19f4195849303ba26944cf8935111a04d44c684750f4a20142e489172c7e0bcc4354885877a0b2c37f867d0656124c1ab835b199622140ee89a5133e04d4446898d08ea20142e489172c7e0bcc93f44758fea1f743ce851925ca063c1f88474911b592cb2c961a910b0b2c1de861506ae0d6c665829b0dfe)) (q (ReplayFast.packedGroup 6 0x2d4c48c81090b891f7e14b890f038a222a3e4c24901451e2e46f82970602243a3c2c297121e0afc44546a78a8e14d4317461989f242da2e2d21d12110a5e46f87e90b8a242444587df124a0af43e486a70c32243412880f928f2249c3c5831b0f0a22dc07782968fd31714484888b0fbe249415e87c90c3224340f18dca8fbf171448487c903c6009400b871b048a21543ef8cc9116e028c0478e4d1cee0a7473547df8b8a242444582b5048a091c2e289090c3224340f182510fbe3e522e2c88b03c6487448c810b0f921864486802903c2005c42282ad0556249431986ef035a12842e28927274622dc07d88df025a03bc1618ec72586085477545c5924a1f243538619121a19f437f8247124217143f488de8b8b222c30c890d065620cc41687db100251b42e2836f080a24423f4c7010b4e1a823efc92111be1a9c0f18535004a150c0f080170fbe0a1c3f587e90b8232249d1904b0146085473a47eb91be078c01281e1042e169c1118ee9124e394c9d193688fd3078c01281e11e16412410a8c8d1ce51f7e0f1854303c242548218c89042e424a3e4c619121a0bdc17c88b72746249a353c6a7124e185c4928619121a078c29a8543108a242412888df048e24842e085a721260a247d046a78d4e4e8c45b46a791161a9c492814b0052005c16180ef01f61d5e0f18ef904fa3b1a353c619121a052c0148017111603ec0f1884512120ad412880ef1df11a7e38093ec8c33078c0f09677116e151c29a861925220b84493819b034e06ac188869f0d4e18bc0f18cad1f911a9e198801723f51a7e45b831103c600a400b888b01f603bc66f8ec88c33078c0f09677116e040c48e812f0052005c1758317124e237c27c867b111603ec9c680ef0e9e20d4493854703c614d40f089150c5e187cb3c8edb042e1a9a081c14702051726258925a8a8b0b94170859f18790b2e09d82cb05cd150600c8719255114ce24e88a28953199c33486fa8927147c63344758aa2013ca4f857f081a1ea4918836286e71174225910086b715b42a9858086b318fc2bb4357a54e20244b3966886ab115421f916c821f1144227843b22e1040e0f181e10d260ba2038c1bf037a2182015c4ff0d49009eaea883c80433ebc885821720a9006600c810f00e200ac20c837310de1504010401980e21034087835706b254fc4bb83730042263427684ef00322642010c07106ae0d6420684192cf6040c010802710dd040e4c7964b10e10086038870d0042124c0e3810b01ea531a015d1752d0100661ac964726f20d5c97c80710a8a00ac2998019020618bc206898d119236e44ce410f80420d541ab956e80e301c4010835506ae55bc4c2965912ee043c2078866821f01c4010835706aa55bc23a407186e601c40108545005600641338101095224ec4da89a91152043c07a835b2a12272c2e48ef904a22562254c24710c60194254454189da213a29dc7190cd50d6e0108493135203d4a3b92bc80e301c41ad8249095312a40108493098e13b4b2844a9acb2008424995b9081e131c27d898c86b701c41ab835b1996008424988a9136a0714125c10b2ba2049a038c07110c61c6c3218545005619b412585450a661724317440b8c76240a013d53f1319008625483950042006403384a9004e592c44e8249081622a2264c4fd2a1512a62548065004e226a254c0271096106445496590991074e38c866c804f009c06581d3049201c4299854106aa0d6445285c107ca1c4c35f82439d4a12dc33841d380ca009e01380710a8a00ac12188630572092c0e9965927650dceb2080708487009c03885450056090c125c2691089090e12382b510b6106449d41d39266103c42d41bba75647620dcc6e90d95029638d87190499009e15f835b06b2198c1638071092658fc431871b0b920a9c0528027069259140dc81d3119a090c0dd83731102092c1fa82470fde214c43c881d06264eda1b9c0a7048e1064491424380e21c6c2a285330c8618bc33641bbac7e218c2e480710e360a9c0528027119a598c49a810900e21c6c1a481d306b60d6433182c7092606ec12189c32406091c38689ca8487124c1b98247083226ea0ddc49311020dcc12541578c860ac2013c86300e21c6c15380a5119a0d6c1ac86632c7e218c2e480710e360a9c0528019004e00ac07d82eb037603bc12280a3095204bc12195511252241c440832f014e023c396874b02ad12a60138541041a14cc43a88fb011e384c70a8247042e17047154243837604bc27c938d0e9658bc121886f09521cb21fac7030a310ef605392f302b90a9e18a8cc8814b172403888630e361514299862f014a048e321866c814b0ad42a2802b04ce1724299862f003203f449f88bd0c3e03c4786826f1db501c61de82a700e202941628618814b0d6c1ac80710cc614ec15381c7077a1c2424980a5119a3f941fa87f70fe2208c30d865e814b14ec05281230a1657fa091c071014a48442498545005614cc00c835706b618b408082672b5659aa038c53b054e071c1de80a500e2124c4a688c10eae596c4aa84ef0fee1fc43a3869f01ea048a34fc2a7014a0ef416296828a770ef438482a7014a01c4249869f129a4a2cb2d87f112aa1f6c3ab94f3057a2dac29d4757854e01c4084810b0a751a7e1ad83590cc60ef41538619058a1a7c1de82a7058a) (q (ReplayFast.packedGroup 6 0x4a40fa81e10ee60be4115956b013e093418580930cfa13b42a3939d0f3e1ddc3c8931f25e20b4c0ca812b0462170c27d851520ca262c4d1815da5760f0c1ff819f09ca500c0c2412980560c2c04984fb1295024e015877306160bcc17c8297045607840498129128205742d285a71c62255c04f885d24fe103c20a848f128e250c013883d129e029424d895a82bb0a5c179819103ee07e417c802b025225040498773061605747e1914f042a3a548a683df07b2027c890913710ba0e9420782d083230be401581291282024c3b9830b03c2419c0aec50712a60734986412981261dcc18582f3052e14d42a181e103ea21bc7c19067025241ac2e083db0bbe417c2ae90690ada0e94a3d8d5a825307843b9829705e607d47c181e3208a38c40bd827b1dd9024e015877306160bcc17c8297004a078400b8093118622fc0fa867d0322235409487c91c6104a633e8705299e0b249874093812600ac3b9830b05e60be414b81bf128207d409693170f321e5c3c8874f0efa20b40ae869f10c225b49648128837f00ac3b9830b05e60a5c0f08d750f4a1e7c3d0874f0eee1e443ba9317037e0a8410e8e31042e057c7e183dd12963ee422b927e85430bcc14b830b1aea1e7c3d08791262e2074015877303c6009400b86a90c1e0a7c051886723710a7e3b982f30a6a150c0f082490b82032cab541bf812600ac3b982f3052e14d42a181e120ce4c7c4a381bf20d608a42e092c910cd06fe015830b05e600940f080170b4e38c44ab80a307ae376a049c2f905e60c2c3b9802b01260a5c46188d1117e19ec0fa92f1026a06443cc87970f2223543ce877d0f3e134c98f81c9076a376c463409380561dcc18582f305f20a5c0f0809312d6254c38281f5262a55dc1118f82812700ac3b9830b05e60be414b867b025e024c4a081f5262e1e643cb87910e9e1e743be882d02ba134c34f8861076a25b46ed8129a63e2592049c12f0ee60c2c17981e10e0a06fc65d959b261900ae0f181e105c204ec081830b005613fc14f402b83c60784170813b01260234015812906161c1409582e30cee040c3b98cbb0542092440242a1a61e07144414093812600ae179812906161c140f181e105c20b8c33b813b02061dcc01280170146072471887a1103a1a94015829f89e22342094c1e303c20b84095813b10ea040c3b9830b05e60be414b832f004a005c4b5892f118613e40948861014601c404783bd1c9a0a7c735412985f2078c0f082e10276230c185810312d613e443a892f05c619dc3b982f3012604a4438877306160bcc17c81e1054241ac2d3824912d90a8617c82970ee60c2c179832f03c608bc124896d0e02169c35290a5111620b2094c1e303c20b8409d808d05f2230c185810312d613e443a892f02560b8c33b8773052e0cbc1f090a120ce40bc150822f0e0604a2049c77305e614d42a181e1012655aa3b9c30b05e60be40f181e106120c4c3f5877311850c2e17982f903c607844b9830b05de0c1c4af877311b50c2e179829705f225cc0f181e1110a07d44af82e110ea04ec095893d11b606fc159830b0f4a0cea442c2f912e6078c0f0900b208a413414e893d10f2273416288ae8c3324ac43c895a86170a5c19781e303c20acc844901d209a0a7c116819883931c140e48d7510990bce17c88e7120a0bcc18588b31aea1e8440e81e32366221430788450c32238447c888d02062392185c30b11ca0be448282f311ce078c442888d108a2382446c2b31b950c2e0f181e10ee50bce47381e303c20bcc18582e1027622ca445c2a1100122162a381e30a6a543a179c2f311cd2206319952890fb18dc400487983c6211243ac1e303c20b8c17086e7290d21c68058f71042e40c2437c29703c207d417e900a85f3091417c477b920203e447242f9852e078c29a854303c221ac3bd82f9048e24e443796771256170447085a705fa07d4835486f8ef60be44358247117614d4012854303c2005c2e080a311c20c4cab542f9848e151c0f180290a6a00942a181e1002e46cc314871b19920d2407d819b05c2170405182f92ad6555415a88868ef721fc435893d048e1dec4e4486b83c60ab415586df033a0d223bdc8af038621ac4e68297014e21bc4af877b120921be38382970b8e0cbc0f181e105c60b8433b812b24251dee457886b139a0a5c0fa92410ef61e34128947890d7078c01481e1002e1c6c6648349108a22bc46d80fb033624f407782e1056a0be47874867917e023c42e486386020bb4472484f909e239418688be909f0bd417b88b285f3213c17c830f11c9213e48282f512bd197676c82711f410a5e14b823f109e1974207824110ed217e277896890b700a400b81008cbb19741208994907f0b3414f82a1107d1e2ea67930d0f15215e252949090ab579418e48538e2a4d2a427c2970cba212e20c840d10d120ce0f181e11a89202640488d109de232a404c4f309fa268a179c2f311c9201640288d5139235fc4dc48058e1e201446d89c1025e32ea402c5a7116635fc47c45c5ac26151c014926511aa269c45389b30b8a26e23f5c8e712e60bf44a047e991fa25b417789568fbf005c29a91de8fb306b411d478b90e6040c42e465d817a176c32e47858fb24a522e2c0f119d10a5e44587850f160a5c48787df06761e8c3a381e30e22245425380f50a66) (ReplayFast.packedGroup 6 0x103c4ca41c98efe01c414b80a700560bac3c58319039223b44a3939d03ea1e7c3bb92cf10a51e2e19c82f90cee00ac175840f1336262c388939d26161a8a3bfc071004a005c051877f081e231a3bfc1e103c60ce40158327063a579409580250a86040c1e685bd07d213b401582eb081e1c4485988ec8393103c038c0711096091c43b407180e221843bf887f10d2212c43b81c909f3071442441c990a2218438288c310ba040c41988730dba1ba4054c4f110c21c1401582eb15a61e8440e80a90f1501c6430877f10fe21a401582eb052e213403888510646040c0e488730f3e13e48b788b526191dfe436886900560a5c40483170636214442e884d03ea13243bf931e901321a40df88c510ba202442448c5839a1c4442888c380560bac14b81f524362b4a404c02b05d6040c18c88092771056e33d815b11e12306472810311f122fe2a385350a8614f431b863b29ee21e4470477b920a1dec47048bd83ea486a45cc3991d4d22de1238326916b1ddc10e931e885f1a2c2178d309147141c09e88a29163570455048af80b23492456c4f9146922a60a3869327ca10d4172486b90d6060a453c8890305229636e933c9147073c915489fa08a3e5c10b90a4913b02ec016489b8396557244ac4851a761914133476ba7ca0f5c3314585808e4ff22c1c76b2a55146e2c2851b0b0522462b99516911b47bc9f34785892a18dc277841f25321fda205c7850815006600c92148fa700643e9488b8032580a347c0190d1d051600c81448ad300642b4488980324cd2442c0192bb1220e00c95e09103006497d487d803257e243ac0192a9d21c600c937e826f006409b486f8032339a2eac0190ba921ae00c935a90bf0064957484f80324a3a41fc019247120b600c921e831700640c548058032485a3f5c01923991fa600c91ce8c630064318402d803200b22a4c0190a911f2634d851c8f330e947034797ab7e25d2351c61f09f61a8a3b9c21704463922368ce2f043a3db2354c4f319c11a8680882151ca11a7e0e295ae8b870784ad2412982520f9a2adc641096a51fa269c29712c64b344bf42cd859a252a264c1c109910d5622883548157110c05543bd816654c2185c4b52bad0be66a6802a83f3151c0fc42d781ca0b5a179c68729d10b8e2ae855a85a71c44ae240b9803208ac14b80b885930adc91442a186722a2a0b0c1c502c1097e1ca9518845b0b149b941f98c8e097a0aec4592b2904a61f685070799024e2ab85a8805700ac116815d012604a40fc82a105920b4c17188e711c24e743cf879127d204f49c188f885c70a5c0ae81f503c2024c0f1904520160b240fc8065209a0a7449c841312610b4e094850b00550b3614b89a312d24b3447842c983f204a404f81290056078c28591c105550a8612281f8853f04d49b5415d852e08ac0ae829f049a00ac9d18128853f00ac116c715054204a4285933e812704a4116809f045a0a7c164824501250b26015822d03c607849488943082609244ab4093853e0b2401581e303c24a4414b81f505de024c4b185bd08261fa2164c29f0056151c29a85430a7a3554a8d934f2b050a7e032822c812707847188092845f02cc3b6422d845e0bb4116802b03f21c54094829f12d616f4906429f845a07e44738129005607842de850b10be1b42117c1f9048e078c0f0802b2522250418088e4845b091c0fcc02b02524e8c0c8419992e221e449741298252078c0f0802b2522213a094c29f116607040f181e100564a44472812d02520a5c19781f91ee23e5c117822d033223f4386883f11c221ac164419983c60784015929111ca3e5c16682971ee208b411782d311c20b8c14b832f03c61c449ce87a50f3e0664440880085a70a5c116822f065e0bca0fcc29f03f2151c29a85430a7a092447e841300ca546a164c1e3243a23d414b832f0a8e14d42a1853d11ce4e743d28199021622220fcc29f116607040f181e100564a44472812d02520a5c0fe8025002e028c0fc85df05920b4c73585bd06a64292169c297045e2144053832f059a0b4c47082f3907e1c44171c24711cd0b4e14b832f03c6487447a824711ce1c449ce88790f3e21f448042c98bbe005c01280a3005639342de835320610a7e09481e303c200ac9488297004a005c0fa829f02ba028c42e956b054210644ab42a18b7a00aa0aec24903c60784015929102b90a7e0f181e100564a4414b81f5117e009400b83070426086410d8941048a028c42e8e45083216f44ab41f990a2106447e4191852e08ac126415d92ae104c03289428253078c0f0802b2522213c0f08f8303c64114137904c81270784acf8f9080570a5c0f1802503c2005c17c82f306161dcc015809302520a7c0518e3102ba064438281c903ea19f43d0904505423e0a0c8c4ff117d057627f88c2825314d42a181910b82092414b82f3025207d40f087730a6a150c0c885c1012613b418582f90a8e17ac0fc82c909e214544b59065027a0572164c1e10ee60a5c179812903ea3e0c0c885a503c64114185867d0e0a4e743d082a1903a09f435041f985f20bcc14b812903ea1dcc1858093037e4e743cf8777263e13ec4c541bf90c2103c4b2419185f20a5c11581e105e61dccab5809f025207d4126809309da0c2c2a3819110c213c428a840f12d641944b2813d0b9e05720c8c29705e6)))) (q (q (ReplayFast.packedGroup 6 0xc6c5bc851117361c4418c8b6d0d0207340c98b6303621bc4157824f03750cee19d84ed03564fa428bc5130a2e13bc278853b98be103c53945178a1e144c19f840f0a2d0cfe53684fb15010cee27681a3035606140c393e90dd61b8c28986cd0b7a0f7c532833a84a3143c28994bd18b1064e31d82b304a2064c19f44f989f214eca5c87d11a3e087467a453b9326088c26944f9996e3244655821709863042269cd0b0986343a259c755261110e6288850f293a52b49688c5c84a7068c0d5818304a603b4026433b8dd61b8c076804d0b5e508c12942278526342a0fec4a5251507a62f6960c83af3afc10a9086839316d42dd8548837f16dc2df88828333066455684b1179d066625284a71565056e0ad8ae909362b8a0adc49d18c5040e0b985ac81532254089848680531da433140178052007c012801714c6134c4a1407182b601c412380a90206225c16088aa820702a443c884c81530b0c15a82bf033101c60ad80710e3a075a038c15b048e056c038883d0152056c01585bd05f20c7c3738677020616940e4802b05d6072c0df896b12e61c0c27886a5106a1fd428c848f0cd625c444d8968837f16940e5802b05d60cec3d0881d0e2206fc4e086a3134506fe0e5802b05d60cec3d0881d0f4a1fd4388815b039206fc352927f091e14ec4e687f7135906fe27784f1135902a60df815b048e075c05485bd02b6075c430802b10fe0c7c0818873039a07a20ebc6dd0e2a0be2054c86109f22184428807102b6173c0e4802b05d60cec3cf879103ae21fc18f8103015221ca0f4c07102b6173c05441d7852e08ac015831910ba4bc443986850a121b1a0dfc02b02b6091c1938715260201c20c8ce351d1209f4734415b844e06fc0e4802b03c606441a3815b054e0c6c0eb90951f6e12cc13d88090f15075e0df81e303ae20243ab827f05263e520ebc5350a8617040e481bf0872089c14b81e303ae170c47088e5108e241412881fd0c2618747ca8e692026424c0f4875d1b65056e0158227037e072401280170146056c18b84b30ef2239443386331c6912ce0f181e1212a42ec470825111c9056e0128017014607240df8439005614d42a185c1064a0b1c0ad8fb7223212cc744415b80560c9416385350a8617040128017014606fc0ad85c38c66170a3bcc439052e078c0fa88e104a2584c84a8f950e630a4c77c46a78d0e4afa30cc731197d089e14d81bf0d4e072414b854703c614d42a1853d03c221e4a7b8439055a0aac0fa86e7034a0ba430c41bf8d4e06fc038802b05d60a5c2a381e30a6a00942a1853d03c2005c3bc829b108a0ab415589c50dce0694174861929ee0a7c11389bd1ad2028a3bcc6a7005614d40128543002e1de415a82bf125e23844248619062a0c5c05185c10ef521263bc82b511c224e40e4802b052e078c0f081f5044e20cc3df827305163ba23bcc1c910920a5c0f181e1110e223c12881f510660a247bf4227837e072401582eb052e07d43bd9241106616943bc8289044d213644b82b3111d2126424815b852e06fc01582eb0456093447e88e511820c5418b88b3120a06f4097870102b5212614b822b005609341a38849054e224a424c297045609340158535004a150c00b80a30ef621242e0477b83c607843bd828904e638cc425cf7f043a3e823bdc1c910661dec10a8839843a401a3bdc1c903c620e473a46a7837e00ac14b81e303c21a9c16082b70586225c1a38887109a185c144827305163dfc76281f51012212c3bd8e33011e22ea426c6a70586221c0e48297106607d442582b70586223a425c1e303c20ab415586e72a0e224a424c317112520e60e4827104de3b6c4048e469067078c0f0904b04de3e4a404c02b004a005cb3846a78d4e186c40488f08d4f072440481bf052e08ac0f190951f6e09ec790824d0052005c07d86510056078c18d86a7120a4874155888711ea22fc37f810703861284a1d4809839200ac0f1802503c2005c40490951f6e42ec13d80a302f23c82404c297039200ac115824d087207d41a38535004a150c00b86170c661dec0518e350b86219c18b85c08ef700ac153831b12bd18ce0e484390056078c0128017042a09f41498e692ce21d5a21cc1e303c2410c9cd8f80837f00ac1758297065e078c0f088770b8e06fc43d8707087221cc3bd8859055a0aac31986e7034a0ba442e8681026a214441c93088ef710e44398877037e21ec38382970b8e072401582eb045600940f08017056e18e4a44885d049a214418a8317014659bc43f4439837e21ec081885d00e2078c4248439058621643bd82ad0dce35a20dfc87910b206fc081885d0873094414b81e303c2212415a904303ea21420dfc80910f221640e48547005214d400b8849056a06fc25a843910da04049fc8c9890130724338477b909a07240148017109203ec07787571e411dde25094e28d4f00ac18d83150ef517167ad91ad1e7907260158777052e08ac0e4854319121a9c361824d10f201c40158547005214d401280170636028c0df83ed07d20f0c4048437075a4fe4b0f84190b8920260f0887710a2216442482b52a5d1dde0e480710056151c38c881f107907262a385350c5906fe0df8983082a21da0dfc41908262192038c0710392212c3bb8247037d1e2e0f18edb0eff3c341378f20839301c442581c90eef) (ReplayFast.packedGroup 6 0x165c1f340b9817208ea2fac54f23a50176029805d00a217d241fc0cf036d20a60b181b6904b122408981008d0b00fc3424819903220947ac845b1e71209622184451e852066ab48f6490131a2418b86ca8fa3074409d831503011f0e2af941304ae17ec2fe81e90b811ef632084b50ce5002e00588ae8f3f002c4484795801621aa0f4c00b03d112a600584a88f17002caf9477b801651722c8c00b0b211de6005955e8ebb002c6ae475780161e523aac00b1b511bee0058cd28deb002c6dd45d98016176206ac00b01a91bc600595ec8dd7002c68346e3801654e2352c00b2bdd1a8e00595e68d23002cafb4685801647ea33bc00b2671181600586048cd7002c9d8463380164f1230ec00b2799184e00593208c07002c42045f5801620922e1c00b0f8516be005883e8b1b002c348453b801647c2290c00b0df506de00581b68a2f12445674513910619ba288c40326a5143e01980311d8d134e30182ae898b48c433f446f8a461484167800906f110ce3008d80867705fc6da41b5806634da0d8d1e90cfd06ae33f83f129961eea0d1c7610e46512a0c9c491094e2b6a048cc43093a2b6203ac5390c5901361118c22801f008c107400b80161bc4371866d00ea14440da81b1034606ac63984b91b2d002e03a804d1ada064c00581b10a221bc42898601001e0ac48e1826504ce007419d8cfd0d860b546a894ab0a5a158c2af83931b1e36846c882170736308a026c43304ee09d40c9800b012201343f38c90886710cc03a827b19f910e64f1849b13d110ce219809103264ae4005443399a2064c005804d0fce328a1bac9d70566276a1b3c03f23ad01d637881b105620d9c19d819300160dd436194990a1e1434048814b02fe0a1c1388c911a1e33e401886010c5e504c13285631a3e0b546828cf50896087403a437586ea348c1458cbc86eb0a1c1448cec86cf1bc40d882b10dc610cc33692710de206c415884330dc60dd433783668867064c00591c3103217d467c826d1a010dd670082891a250cee19d8375199a0a046684375850e0a346c5433b99fa32f41418d0084a711ac11387bd2801094601f80fa844f11ac39541318782003409841bb940613c44fe419383761bc40d882b10326094407f82b5162e02420ddc253001e0dd40dd82270a22363c2a884b9096e19441ca8c3e84a70cec1b381b1036a068c0d58d9704a20cec161825286cf1444639433b8dc61bc43394253844e064c2c64251844e064c54841bb8dea094c0dd856306da214c1288227036a06c43718511034606ac37885130ce631cc6cb94b300ca0b0c5334251a7f606ea113c1bb0676094421d82270326143c0078c6927f637ec2f39588867709442218447032603fc66a4251837652640c982511b6e117419d4251837652640c98251067703fc66e4251837652649fd8cb2844f094c2de819306ce143c20695888377094c27686eb0dc6144428785130d8e089cae383d1004610cc0dd82511be2110c6e14251888a16ba0ddc6e30dd613b412986c70b7a09440c986e30dd613b412986c70b7a13cc0dd425383260cec1298b4a867713bc28784fd09f62d3a113c193044e0cec1b383f1087213bc27e850f08122cd21b3c36709ee11ba19dcde3088a0cea237c50f0a2613f459f44398872111421d84431ba638041d58dc286773754a4e833a887310e4228845b067652746f38dc7075636da21ccdf1245e374a1b3c50f0a2613bc59f433b88be0242113c19304a6089c5a542538326143c27f9480844f16f411384f304a1089e2de81930377144c5a3840d1679064e12981930376378c1138612837713b40d581a30376060c0c986e30dd60f6436384c48327094c30984ed0356068c0dd81832932064c223845d1baa0f4c6db419389da06ac0d181bb03060cec04f81930d82145a0c9c4ed0356068c0dd8183067652641298613013e02840c985130b8618741b3863308de264c63a843904ad11be28982170872095c6188c7525d6356221cc31b0c750d9e27681ab034606ec0c182530c26342c68f8c7507a614bc29f8d050c5a00e42ab865106ce1eb4007872306ea0e942c042538a7610e429d8253076a13b40d581a30376060c04f850f0a26134c23742538c26111c662861304a6330229dc6130a7613b40d581a30376060c04f850f09de19ac07a89e48cd713bc309850f0a26103c07a8ae48a7713b40d581a30376060c04f861d0b86184c27681ab034606ec0c1809f0676144c319866b063614ea335c5130c77307c2078a488c670bac143827b1aca1e7c3c891d90c66103c5398319147d18ce62f8319181d170e34b84ed0356068c2e1461d8a1e144c237c46f18b1184e0dd80908b8706ec0c184c5813e145a129c1bb0122117c223845d1be213146e141bb8676064ca4e817901da13b437586e30a1e01342e182530376184c2b185610d8e32e4a608cb68c274fe428a8cae84a713b412945c3a93a03b40268cab087611142218caf19724fec65244f98026008c08041bb89f206ec26184ed009a094c1e88ca88b5f116c6db41bb809a32aa0c9c1930676143c27d84ef0b5e06ec5d7831b16f516be288850f174906ee0c984910e2213bc19d82eb0a1e06ec2d78bad0c360b0441445af8a1e144c5c986f5081a2eac2de96088377064c27784fb0a1e2eba0c9c50f173a13c45d1833b05d6)) (q (ReplayFast.packedGroup 6 0x76a58bc39b221d24be497852095ef2b6c7be8b8095cb1c5436640eb8bfe03aa289c8830a261aac29042f185e23432571c6e90d992b6e1828303161d2b3e385833c90ab2154193493b8f3e24ea550d03f23463fd44d69172952300ac0c38189007e2222545ce4104323e32531c21f04263982530d0d31f5e087c7404a41834a022c3f549cb9a52272a51acd891a9e084c67d4a0f9cee3e9410a904c9407419c74a82151f8520de3498836939f56344e78e5f042638fa4e7c219043e3e2a4e6c3af06b1272e67f8ca1042a354a4e4c703248925e6753821520e52326084869e9087180c46446f190864e7c00d839287731a8c313425989fe09621b0c6f107720d82378c3a3073a25e20efc6f12bea152206bc0d703bd271e01c8e12938b41bc10a8ea093870e8c90749c18c9215da4dfc5491253192449449bda0f2550c75749bb866606da4dcc02b00321b224d4c9a9044226a410b9068936f2144a8a8b3a936b1b9437b85ee936713bc5a749b1a09a3e9410b90d88d431a847bd49af8dbe51ba4d6c03b1be926ae10b82231cc526a65208f8e8f0755ac3c18219043e3e424d2c223044a3eea435ce3f10d63a4a26ec3cd09ba0fb2043c087028a0f324d1d57f20f51f2e33f83f10f95267e81490f121f626762c7807907e2511433f499ba0b6084c86c4999a72e12ea4c2c39709950bf62cf820a85f70bec4c28b1d05fa2cba434d14910d23fe24cbc21f1d0d265611082231ced264e11190e69323088c7fb498f9c8608747c7438d80160e340db498dab3a263410e95c2931b38d410b8e549317442c6458fae930b0bbc1848b2485f70c1c18982fb1811260e38a86c892ef479ca9542bb92ee2b7c55c82bb15912606180830d061e2cba4bfc25b063d25dea1f82b9058a2fc24bac6e3191925ce023943892e302148e5496f85aa099429f8cda92db0214107496b8d4618b24b4c3571a2d259e4858f648bf3165c29285f911061aec33749658102168a23fc47f09fe13c45a649618dde1b84337468d866614842c6c58d0d19257e37981af09152566373895891f323e437d495d8d82157c4adc5910b81251e2cf894692b3168c3234957a46a2bf42568adc92ab355ca4d8fe092a755bc4848d9b074a109a4a8c5ad00fe0c54104494f8ada15ac810494d8e361ef24a5c5bf0b6e191a4a4c13f036e0384174485f8d464e422a1c5430a6a1702322c79f0722191442f494785ba082a4a2c6a524c9250e1e3876c8b93071c2e44941a9924e04578493f9d62195475a493d8e36048a49dc00b07211af60e781828d671acc35e44e389c610c249cc6470a4109fe7db8f9504fe3b1a480cfb512023c7a49bcfa907e23eaa054c769015124d622e88189267206423092868b27164c346c68d0a9124be6e086490a91219ea27886729ea3fea45cc8b91d3a0e8475048b9874e22e2496c92d1f960e847ea492d874e0e647f0492babba12fa28bc517159a12746144929870615da28bc4a70a2d249e0e393de9137072c44d86d91a710cfe19f84ef09e229ca492c1c713b5248e00c94be84c309841748693086124862068a60923f4f4470144d589aa52d248ec61d24c91af635e852092373a043298e84923305fc2d64917a76a52d248ad35507cd244e489845d08be43a2489d0e308c2444a488c45b1e35243e230845f22e524362588a709217115c22c845322f524263cf838e8c8f192c3238548887329e421c4907828a13a2481c16f0c05240613d909291db23b474248ff8b2e152247ecfa71f62117476348fb8cd605bc0b288c885b70b6c0428b4891f30b6c0db48f78d621aec290448380b2120a47ac083017d23ce59582fb180d23c686583a721a5237646e88f122aa195c8a348f18caa19648a548ed874a39e2475c8eb22460e8488d48eb87320e9c8964803ab66200a472c47d036d238e82783a520b1238657b880a91bf220c33648dda1b6435c32990d291b715dc40248d980fe151410448d780fa028a46ac8c30b810586388816091a7102452348d1834e067c0c248cf8dce1b7433648cd9fbe3f2c2218fda919700e445d47fba3d647b423787fa8ed701fc2d0925d0ed60f323e5c7cb0835232608d81b6918f436c1498f0e918b15ac45d48c3910616ba460c6b50d4522fe7de83f11f750e3623e838c917715446e648b58aa251ec70348b39d1e0fc474648af85163f22455d47f0ce2157c44140cd81ba00b2063c0cd018e06da44bc051294122562b194529127224c07a80f713a1224e4f080ef13f1224640286c684bf097c507488f8fd21232273c14509cd21de209887690ff0a1c1458ffa90f72ff46a18d8c90f3309415c8bf690ef10245fa425f84be103c5c14527a83e36ca211c3cf1e29003623584c300190f066d985270f9100368f687cd0782003421148618066488c43048738fd2121a436c59729ad218601993d48fff088c2c483528e4f21843938ea9042a41d2393c2170446396a2cec59d079917ceaad8a448a571a3c27443518b120d442aa85f3247648ca098c5550b120d4426185f30ffe14ac3e38727026121ae1108869843e3aca433d44f052609ec860486584f60a1c84648619c763f8c10e8f8690bb3e34720821d1ffd216610b8fa890a313fc2788b348287050c09f802c909b19bc31e826690931c8c28d448389064d42423c61f094a13ec8d24841a4f6) (q (ReplayFast.packedGroup 6 0x37463008844921312dc484848c9b9b007405f8934967f2cfc56482b517c135ae67d82751ad5372e12480710b9617344914dc786fe0e1c25b4dc586124eea624cc4913a5370e6b783e49b832bac20789ea9b771c0ca4983f48d2b0b7c34a4c49a882282a589d4fb15392c264f6840f1611261e0e583f49227312416089868fcb2a6415b8aa88127024c3f2488d911a5342488c9131e22244479042a1811e0a845898a8d057a2cb2624d54d18352b666248ad9058a305a56bc2c515ae27726dcca39082a0aea40ac81506c529060d68a409b6f282c50c82c513a536a61c18593125d36861208d6e999f4e5c25c44dd87ce333c26e82e6986f2b541618c3689270d8c24988ba9b3b072c0e089d09b2f365c4f44093902a024a4d8cc0121cd26567d48f811ede26747d5421b932a086c4d84c678aae319c91e4d97881e2ba255fc2b3157d25f64be90fe9b231a942184193a1163e9c13e90e88123064c04845298ab214a26c7d0e118463eba6c6c0bf0a75362e87c865321f91a562cf86949b0755c47424d059dda386c10e8f30851f341414744838906101a6c0c58b06a535fe1a389470a4135b647b92669acb3e2471e821d1fe1081e103823a9a9b353450c4cfd99fa3c4422c90e89abb179c28d4d2d8c8e0ac21c5d397071634b42ba82b09ab3176c6ac4d0d855a120c15549a39a1a268c110821720c934366868ff89ab302f411d4ad7881e2b5a327c5210f3e193a6abc647055935569cb8c729073391c41c8f928437086c1108f809aa715442ab911499fb115422b8f208bf307842fc499b82fa26824cbd1af1342036c06c80c726d126564cd8fb48e7f1cfc67e89971f691cfe67e89950e7d354604083e29a9b103c5cb491b92363a226a2c37d18e5350e9d180fe9a4b44647da829304fa3c7c70790929a470724b044d21925a490c38d86a30c5d347e5f894129a2701fc687c2352a6934367c5821b1f81342e180927e9a0f1904a3f40b181625392072c0e505cd3416a088fc1050a3fea463c8c71f490a3e7d790d3051e4432680c93504d133f673b8fa504464362673c86f07fd26ce27e84fb136517168d685c508a647822e2d1ad287a17124b3c9671215264610f8eba8b3b3ac44c891a689c355b48a944d989b213841f244db87da0f9c26d859c87470ea41d18cd39d423f54111917c938b3a7410a906c872f0e7c1cb89c497e314fc5f8486b99a60e42434c86919ce21aa48ac1291229160e235858299f345242f3914699b33fe47af827b217d10fe21f84591da12a1625c83b294d32a14206841914d1236eae78cd911b533d67f58ed3089a3fea676c4b52b91339e1128e648f0738c43c142dd85ba0c7a670d1eb29a1337e2f38fd499bb46ac1118ebc99ab3b2422b8fb899a749243cf4cd18d6a1aac49c44cf825e133a0adc40f02b533362078b76973b276c2078aca82ef06945ce416b82ee05ac0db4b9588122e52275c14509d5277e4ef84191bc933160f18888998305cc0b481b692b31bbc4ac4c8f8a5a4aca636cc8f09712cf613495130dd52a16542840f18d92c8e3f48489075e123249ac0e1167912062408479076523ce59188f32b2124ce0e485cd0aed24b637986e50ce52066499881908be24d21a5c92d0695318e6319546997f3c747d9827b212132f62af85910d56170265dc553263a46da4ddd5410c02039407089bb04c922d62b588b499731c4c3364cb78dde1b84a054cb395b203bc5994caf959610345684cad80321432607cc0f1ab532ae5a3841913f132a62ce85990d212b9eacb951f08122b9a652c3971e91328e09281c7256932461ad85532829322e0e380f52a89320e7028e0698eb5214a0c85d7045d277e4f3840d13bd30a66148a1098d31afc9d641dfa5aa077a631cc6321ca0e648774c6387420e9c86e4c2f807630ba62fc71311bd31764af892e92730cd449c4c439d5e053c7ad4c39a4ca0d5a420c5370a5e14fc4204c31878a331a4e3c035138d30be01980371c3930a620c8b9e983f18e4084942e98231014306c6ef0dd218344374915922a0fb2607d23129a1301ea1683e697fb106450344d587ce13541f64bf78886467a289c7130a252fc629885c09683583c1f249ff9682103c4ff4be990de10125d7c42b09711dde3858776975b191c4404ba5a3ca2ec25d1d549006238fa5c8ca11081e2e425cec19d03012c0e1d288b480bb006c02e4777858a1dda2b4c02b0ad12bde1808b029303260457b4adb86022b6a487c459121d134e30584d2906307044184b9b82224bb2404c717101107f638481fc972700ec64141c9839209240384b8380c6017c0328071005912b62568c3885970c54165435384460d4a5bdc4a12ba52de60e68d2096db213c2bb4633851a0a3c7904175a81e35bc319817507c5259e227896692172db448590a696db45cc8bc845f1e752dae7e68f731f9626747c2496788aa259a26ec4dd07cd03ae30080ea96c704b49c64b538946064a5a7c2af29fe1faa49ac447126a45c25a6c2ab0562078c3234881a9fe22025a5c2c3185d2b7e16082bf15e5261e15f8ade895b261c25884ad11312cfe15982bf157119be00c866e967b03940db4b3ba7aa4c94919421190e2084259ac7e909112cbe03086310fd218742464211810a0842499d28712664a7440c4b2b8c824d8a592d4df15520afc5bf4b1b897e) (ReplayFast.packedGroup 6 0x43a584cb0908ae3662584cfcf08823b2a40ac5e7074a2052583c76927ca4e22544c12f252527b654489ec960b19b42f78adb8c7a18fc0e449ed961a10644f6824900ca2c1a544ca8904922c242e78853161e091c5828b0b15b64eea817c4c71831264e4c98fa6a04b14ec7bf87569327264c73c4e69a71e39a2715c3e71c2b35bc4c64e139c2a38ac10b8e12938f30bc4e3469f857e1a7a4c2c9850e4d408647f808a8cdf1c4c0df85b70cdd2fb62138c9d19f655e46a742b984922b9c60a82b910ef21dc5f6488f8c82223a688d1c521c6440421e910695c71b8457144b38656029c25946618c3a344223ec6150cc2524202cc47d00b1404e2858188a0232e2c20c8a0c865b014405f4329865a0ca45f0500b88fa12f27fac50b0d9d003e007907098771c247fa404b809630ea7ffc59f0419310e7ff93d718853ffe7958e9302a245127fac70d17613fce24794590a5622c2583cb0708262c32697ca4d0a4a164a66bcd2f1fc1318635d86b10b6e24ba62cc40918c1046e1248c4109622b9a02cc05902352da67f08f791f1e26747f34b1d98b226da295c64119ad0bce1798a4d0a552bde57b8b1d16d13fc623c891c8d2b181434a852097034fd45c04feb8ada07c27f2cb6f141d3f7e7fb85e71ff13f6e33893630c5d3f263cf83908a9f15642a74087810e0f9a7d0c54d0bce23846d64f938ac6585a2c9c02b0b253e4687183731e3501d629680749f1b379c2464f8b9f162c1c1818b749f170c041868b269f13394c2924cbd8e4e4bbc1cc84ca96d32da417b8b04935708fc6b745558dce1b7465e454f8a9e400c2aa90048a9f154c2a7854d200d263e1128e42924b420c4c789ab210507360e689249f0f35bc3c14e67842e399a7c1c5cd125118863108a1a815334ec0544c6586fa339a523ca47083249f253dca7b081e3192492c1cb1249378e2c88de29eff059407d4f7d80f602fa7b6d58f1f713d5632585d895772aec5654f4d888e437a7a2ca690c2a01ca62ed0e904fa422a303cde70c0e3172045c08b2b91396e86a8fb104ea423a5f5c2b517d52d0e32c8b429b3310f476845778dbe15da6c6c10127fa396a6b5c88303a505c60b880729a9733dc75591b306661812642c9a11b1a03f2545c4ef09f6321243cca8b10f1172616185c899ef4ebc1484967891e259a604ccf71ad5171624785c481cf10d40734b7398122dca05dc0bb269926e618a925e840f1c146cc40b5816a081a4d3c3171a9508e62cd8238819b078c06648ff83c223fa37fc0710492269a32dc6ff0cb505d69d3817492a70e544a946458dbe191223ac57108e926ce38d88de8263111409848c98e2626e241bc147106d098615c88c881cf039c13049219366520a007cd0f001d01ce039841912413a9e5018ea714c13cf698988090a493ce61c089429d7f417c10a8e8a9487290c298926c9d6b0a4457791b29d674d8420c93569d6303fc1484eab8522383c8d94a41948234b26efd0f721da415c4ce902495170b14aba438187023792501d4a91bbd27fe1f283ab07fd22be4578a8b1405022e0d281ad011505c60aa850114d105564ff841902e1054e72f815502a638620b8c17113fd3a9e51c841910f53a5644481869ce708ec1264b1d861a2bdc17a8b1c8fb31f641584e699a1e1482604c30105ea0c3c6044e6585224d1c8d940e584ce03941324e5f9e1e43540a88e769cb70364246460981ba182272bd1bb21d11826707860904c5394e2cb950d2625003e00785209b3b02f41264a63838e367211cc23929c9231e11b824c915f298c50145f58caa17d2319cfb7184643a2148c291050b394c14288af1d910a1614282831db50a4646386331f6e0a447634de78dbe379a2c9c59305cd394e143828105123cca6c5cd8b21e9394649a8262887f10fc7f984411db51bde0d986f70ed939367968fc3052645421bfc37f0bae0ffa724c76d0802175c1c84e3f8c1603a471f4897912e019a71fc89d10de1db25fbd237030511367ad91a5089a466a521d497027a2fda205ca4314f628ec2058a808ceb23ac33a911e9c6305bc0b28602994b0e946524dfb802a509a61fc551187d181e30384849bcb22742024c59882611fa527c639021247f24a1c02d113a250a523ca47149d15ce2b9941897ab03540c04ab398b20622557cbd5155e2aca5eac4b117a900a60148264955f126c2588aae8cbf1c2432f4c598202036c0c34c0382ce20aa594cc0305ee2ca25fbd26d292e14e42954a6d98b229b42088c76855f13e408087eb01ba0aba523c40d0832291a4fbc04f00dd227605b889c83731b840dc45778dc215da0b8c40d13ed059e0b88167036d022e04587e88c1318249e1435597ee37ec6f2410f821e0d526f2d5eb1fb12fde80095e91fa5043e0878bf708b637925fbc10f17ee45e2702c6df1c09382e9028c7286ab58e41aa917b087a4682642c4191909139609e84e49c0b1b9c377892e9c0729c420c8c7c9c03552c9ee882e8293039c0a44dfb88b6110c7f94df79f7a50a47c14df1a3de54aa6f3c6e70dde1bcc4974de5888a45aa6f1c79f0a912d9e20c8491094e278a40ac8150b551f963f282b505862d9a67bc26d050233da007c59f05be003c37a49458cae196475e4663866625143314de189fa131a6edd1af0133005404c4dd5a9ca23e26e9c0dd0dd52bce57982c11599)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b6c1ec8e2d042a087c77b8f3324ba0b543bf4f3d9db63da43fd8f43074a356c3d687230f5647548f58c231b5a3dac72b8f5107b238b410a8ef71ade08acacc4e578cfe3b9a3fdcdb11ed23b6c2a981d90e663d2c1a7856b073e395c71683df07a63dac7a885891b5a0fc43fd88069caf3da47a580411db63724a1c8f6a9b630e546d88f4307620eb47b08f4b1e7a201c8f591d51e423b9c39582272a5611a472b8f589e7b3da46d88f43075a3d2c2b58edb072a0ec47b085530b0219647904db19db63c841ca8ee71b6238b47c68f611e7a3d446118215052209bc77b947303d93e367b4856d1db63c8401d8b429b633da4773856d1db636c47b58f2100760f647a88f3d16863d8279ecee71db63da47908395075e3d2c397c04f0e5e19fa6d8c3951db63da46ad87ad0e463c847738db11e7a3d841d78f4a9e7b3c8401d855d06c61eac8ea8c232a56013410b829104de0a6c7168ef712de07b272bc435053a07b26c4c26f03d935062e786769a633e9c1d28fb2939319ec27889c89813069c0cf818296db4fac45347e98fd23e324dac5bb16da07224cfc6e91a621662496c99f20b523be5238a690612280a224c4491cae444a224c8ef2202112487148efa376111486f4503a1aa434486590890a06433a245c17b0d9d07ee9938ae30b5d06a60d4945a83b706bc37981db18e636541d6848a835302344da81a907be07ea0d4c24911de3cf40d448ef866a470c477892d03530cd419881a9158630246c448ef99262a4403294050bbe0e5419a91c3066202349fd84270df2501c01d88ef181237d46d54a918086032c20dcdfb020106a66a081a9066205e442a41d383a6106c1d8809f039e4fe429a852d209601546e79253026e2a4463783cf0ded412e1d8803f23b6363425b441b83a60ec49fc852d281a476c25f84b702ca073c01f93451b1a044c6e793f718dd074e01f83b11bf603f46ee841b27f214d4298940d23b612fc25b88cf111e074c21b8d691a65406e05484349be74ea49c14b0996124cca4ddc13b1375020e0418df28c130fe41d942e1827618241704feda386213211cc3ff047210024ddc9bb05d13e8e98283e69eff31fc20c8a729e7b1bcc0e994049e1b06940d488f88c2700ac0a186129ceb00cc10a94329c1f490c2894e058bce3eca69bc033044634dc6d94dbda1de19fc87c4d9d806632426c2d3d106b532be82c8e851f66558488a4c8f8a6e14b46688c8e8b8f050c93044c9894e4ab426441978b8e169c0cb4ab9849232ba05ac5490baa02d24e6cfed08823b52481c6c3197120ce37489cd24ad1efe38d913c8f2b381424242018046004c10180b883db080486381ed074a0e7c85690b10e67010420d41ed9f4607b401d8033215a39d44818fa303da00cc73a803b215a00bc100901b218e15b42a985e70afe201c8f5841b216219fc1e990b4883701541d6806683db07b473a82010f7d07b67d190c7203615b4100855303da15fc5818807215a47ac0209095050e3c34399858500ce42e41d683b12162089c86041eda18e179c8649095083642d40f683d1215907b680d90c70ada3e8c2a98e0718461eac3d6821523aa1c8c82592591ade0adc0f6441ba18e42547d1901b0ada154c3ca90ad1c0e1eac3d691eb0e4619fc92c8da7083642c23cad0c70bce432484a8fa30bbe0804038856107b61e54a3282152096165c2928d5718be2b0c11e8f3c8f2b406c3af91eb0cfe508485846858ac24fe2100d0c7040242c41cf901b009e03047d185531b0a032406580cf1cea42548d982870e5e3c3433f803f0d0a14ec7bf90b502fa4f24825883301121e52100cab9040242b255ccfa3218e406c2b683a50aa6032c73a8e070f5a1c8c92c90950cb2106e16182b721820ebc6868ab88403106c1ca80c1019608fc1228e75212a08046868ac284033e8c8638553297e08046b793c92095106e060901b218e15b47d1855300aa50841d6852d0ac20e3c86483ef0bce15fcafe841a94db08ac6b747bf9f4642548d982870f7e3c32481c3df2191068e2a981a30ea120fe3218cb88ee3274c15a8a068e67425400e80111b0a46cc7d182871e1a20ac7bf89028afb032441f44c38c82233c7528cb90e363522014c28704de0a0429a85310a5e00a42be8771243a46cc6c28f0d1c1e4ac401f8223218e43242b08dbd020200fc011853b01be2c8c1a28641158500a62988217042a383c3998f6b1e6633ac716856101964e5c1f083d9005237643b4826504ce20647b28f511eb2026426185bb19820c546ce8a6c9c1f46cc7868c791ce936f63b8921d215a3c3401f8067048a0e9459f47718a621ccc79982d5272e0992399c0dd0a624e5c133457da0963bdc9cb8e0e85ff36cc1a987610a3e15f2100c05500820db4296838f045e019a04bc06d0ee21ccc3db8201012e0bfc6de47c18a9a15fc98192268e5f15b43e091eb0e5e201c0f882b706b524be4978fc896971484254934303152b7e5798adf169541467638fa708963eb2822c7150bdd410e63984b903cd2166828885921e140e634493f097ef2fdc0c448918a6e14bc9a18890a01b403410b9038a07f17541264fcf9fe206da2cdc20f041214dc2cd83370b5d1b1e46786c69be74e3c11c8520960b1c645824483835a120a6ccce831d720a247204b0f842a4162586cdf30cb2195c8024b0ba4ca) (ReplayFast.packedGroup 6 0x1e662a887988aaf025c2138333066e155c2c3858b041633cc40ac3a50099155e2138035012e154440a4097884e0ccc19b8dab1c12155c68c803b044246dc3b187fd011a025c6038d608ffb1ff40d48bb69397087c4e58dae93bb105c91349c78abe22ac42784a8932f11dca21489d9ab60d8c2a88fb28ba31c642e8481b913a100222fc58f24a24774a2b444789365602214c9f913e627f4500881b13f50576214815d08be111c8cf490f9216243c4b3845d2349245e2a88f5691c749746b79629122d120ea9388e285fb35bc37d82fd2a4e120c29049758ad625b465d8807000248024b6c56b07421602402d60527f1171e2a488050b221b32284c6e907ae54cc2cc438b8a12552a0d9c6c1071502d601585c6804b009405a40838366020a4b5c1a71e1913de27b8a8892930ccc4a44381803e0e0202ec1a900b9026e27d809a89071bbc241495f862e35ea4a9c35d138d021612480848087010c051882982da06a44144909a3b62422476c3331b51124e2a684928c8b1bcc32242af90b60aba472c56312d5238e1988d7e83bf257c0ef4475874a11d21c0c011070123060158e9490ef078c71f4797835225d2380c1a9132d1bf655c8b9c8ddb157c66844cd8cf613c426644d98b9e1c6435188de871b37c4a6840b19c6a308c73c40198032573a04dc1c7094e0fd2042c0850a4a02c403086c500ca4d2404d80892a2102c61c680611d690216042838d0ce2165c12280650162016c9a4808909b21bb415d94ec8ddb19c46ca819703cd136603293971c92012a042c23f0109054eaed95b4810b054c5268597041a02146b78d2900ca15f492982390095054e03284bf0b2e0834042838d004634a4389883f1d4a54942be414f82a6397c741814f1e35127e6f38883097912262cb8d291ba90e36032855f0b2e032c29286bf047e08346b780132a210e2e69488c10c0208d472942b98f06272c37c821919e5049e0938f6d074a045a0cbc41310f5049e093958f0426087c1d28e62824f56dc1d28ebe82371c040cb41179c863e3c10c95b6810f3e1c1f3404b80ca012c2448087022e069408380c9019e032c1c5811b04d6092457380c100c2091411f8c150572071424f838d2ade1e5c95e87a30e8e049c247867116561f8c2af8a4d17e237a4810438d871e0e345958a4c893f38ac1f395a31ade34c447688e3244a32ba244c0cb071609ac124806501820cc437286ed0572016c3fe8d9b17da254c67d8e571a52367a043c0c9019e032c1c5811b04d6012c12480650afa016c0308245047e0ae4244861d09b2021cab784370f2e568c29c853f0a62544c46a8e2a810f29fc1c784770a6e2cac526808689130194025811b0c821224246848f14fe04dc24f438ba72e012a08dc04b00ca046c1c5957d1a75130e5878fb2823701941248c4115ce091460a8709057207141a187a30e8e046c093810910ed09ae025806506da14b46e7826b097e53b469d89dc84d7012c9cb8065281a012c32086fd06da14b46e7848d27ee14c429780cf019215f430e943504d625b42618eaa8dfb01941b6940d0096092457381070232091460a82b9038a2394a76940b0ce21bf424792fc93bb091415c48e58c82476cab2449f849230545738b310e222aaa025c04b00ca09141248ae7057e3052125c4131729012e0328249048a305457381c50096127c125404b91ca012a24fcae70122127c472c41318b121ae02083b100cd219e4ee841915b91fee384871118351bde20c8c188aeb3c8c1c4c3a51e5d06060c085d707fe15d429c852d1b8e3f6a0c0c5d707fe0e24117837f0302509437b47b9842e41723bfc2171de51bde296836d07cd06062eb83ff08061bdc117876d033e15d429b852d030217046b6824c830314b41bf836d0bae0ffc37b837f045e0e242ba85bd03d217b4a1285d707fe1bdc1bf822f07120e1c3b681a7033e06b4123852d0a6e14e429e85751a5a0f943bf8c4f0c4e1ee4283886b030205f416c886683034e1c0c047b98a1a1dbc1918cf68eff175c1ff838706fe12ea291c55f0b8113d603984fb14d110a60ae844c884b3ecc1cf8fa8805300a47a187b91b621dfa108d42923fe39d2014cf8d1b621fec06084291ed602342128f511ed23b6c2a98ceb27923bdc06480cf03c2165c014839f07523d2c7b08c75047e08444724429884a3d4476d80331ed2154c111941f28c910961e88f6b084a0f3c7b244259ed2179c76d82230aa601046d98dc906a61d7c3b187611e96147c291858b0f9a1edc3918055075a15fc77b851d075207840448f61005a03441b6852d2832506c2348f59085213d421247b984921ee43fd8f428f73177c7908edb1e663da21bbc56b0f721c8c1bb849b0af51dfe7908edb1ed2356c3da87370efe03040658e2d1cea3bdc72b8f6b005226ac7a84e578bce088c5c5477f9e42395c3bf904a9caf3c8472b80290efe3d4272bcedb1e42356c3d591eb07b23d4472b96111e953c861d28f689dcf154c2f391f706a500a676d8e2d1b623da41da8ee71e7a3c843978f4b20be1fec7a183e5135a308c2ef821505223bdc3628597149a17040148390a0bf3c846d8824518ea4e5c59f4f3d80aa016c79e8f4aa0973d447b585891dce3da42f38edb135a0d4c7a18f8d9c5a032c3fd477f9db63da43fd8f43074a308c3bf8f6b0bce3cce4d68ee68eff)) (q (ReplayFast.packedGroup 6 0x6645c08a230832103c5e6960b178d06665de8b95177a2edc0cc8aad17822f3c5c08a23081e2f1c2e7885316f6131c5e88bc909e20df45e583c32c652f065de8bcf155a0b145ca4bbd979a2e0420c8a22976f2f0c5c0841514452e7602a8de4972b091c5e04b89805a10ac2734b81847e2e02249c5e709252af615f82b31579230e49188c2970301945e1824908262f325b1c479036d2d2e17b8b62939b333450548e391c61e0a222c9cd0876114c768415d888a0574ac9802885430a8451c421d9c2608741118ec296873d7c71282231da51cc61d88ddc84ff09fc398802904f607b2398c27d0e61117e7758f1b1e2e386422f8f14889b3bac10a8e18888b05742268029088a3d4a26cc30d01de07ba0c0c181283258ca04bc09709b1171e04b85c6938f025c4e342fd812e0bf259ec0971a812cce04b8e0e83f7025c0fd4b31812e38c2597c09716952c6e04b9024925f025c497457d812e15f23cac0970f292c3e04b8e6895cf025c630400f812e003a55dc0971f91198604b86609573025c7f84695812e1a52555c0971ca12aa604b8de29513025c6424a7f812e2f5251ac0971805059e04b816693fb025c6e949fb812e3642484c0971211239604b88e48c9f025c32749f3812e340249ac097126905ae04b816a92b7025c4ad4555812e155248ec0971239277604b8cc092bb025c4ae48f7812e23da4e5c097165d144e04b851291f3025c47c43b9812e0ee2421c097108524ee04b893a8d67025c359485f812e217a47dc09711f5230e04b88c291ab025c46a40c7812e031a3e1c0970f85002e04b800a8f3f025c3cf41e9812e07a2254c09709511e2e04b878a8ef7025c3bd4591812e16423bcc0970ef11d7604b875c8eaf025c3ab4755812e1d5237dc0970df51bd604b86f481ab025c06a46eb812e1baa371c0970dc51a9604b86a48d47025c35149ab812e31ba33bc0970ced181604b86048cd7025c335461d812e1872301c0970c05170e04b85c28b5f025c2d7482d812e20b229dc0970a75148604b8520836f025c0db49218f06280a354c12f0d51234e52b8b85011e2cca26bc0971f9d0fae26b83ea8be7248446985f2924310542f9487987560f8a40ac50d07ae13aa3fec92109e613f427f8c7a870711741c147c9955215e455346f987361c9a379c26f050e3c2477e839b1dfd1b9613782871e1118665c682c31539163614480288aeb025c59e80231b9907ae2ac81ea8aaf2e2c0478b3685f72e145c38ce917110a7e52b8c471816311414f8bc285e30bec1784255838a0952178c9ed05e22e02244c097286e02fc3aa427984ee09e4014445b8dce163222ac2351f1101be0378618884f115422b802885ff4ed46b7823883df3cbc76483891e4607bc79885e705fe0f3c1ee8f270ffe386a17fcf2d07123c8c17f83b10a2a3caa17fc1ef1e620e247918f2d084e386c1e98f270b12116c014869b05fe3e843998f2488b70e24a068f22884f07bc79885e71d9215641c48f230066088c8db83530ec61d8428f87b70e461f242bf802907524fec795438987123b2477081ef1e623cbc1c7c5e713590e1610b8da28707116c01442ff80ca07bc79882ff0196386c1118ec885ff0e0c12481ef1e62032c7978e1b0a9a179c5c583a91e564fec7648029084e0bfa1c1cf2f019609242ba81ef1e62179c5c58d0513560f9a142d0110826285a0f7c0971e5e3b242a981ef1c3600cc1428395071e3c8c1c2836318463c3c3d58215052209bc8ea8eed0abe155477d85250c021ad41c188fe871f0a141ca8ec91e5e0eb41e88f251e4e3c3c3978ee0850b56c414283859e463b240f78e1b00663cbc2ef85751bea3b82142cf0f012e3c8c76481ef1c3600cc7978553005615d41b18c230f56085414291d51dda157c2aa85970a4a06cc2a486b50707159c770879f06663c9415b952a83df0f841ec8f271e5e3b242a983df1e4615d401d83630f5647548f6838303de3bb4a0b94291e520fbc1f88f2500aa0e3ca42856708ee3c3c5a18f2a83df032c79793a71dc208aca12804903dd0e0e1ef85751e5e3b242a98f2300760d8c3d687230f5647b48ea83d9007a3c3c142826f0abe3bec3008383274e23fc770822b0ace52dc1ad43839e4e00ac77694172852130479483f1105e525479283850706050c2c944278caa3c3a19bc411285109b6140826d05063b12198d11f229201347e041db961a482c7d74097812e1b94379940b03b60cc219ac65500510cc66ca8b1a83ff21e455d8ae883b7025c1d886e50de6502c0ed41af8c72197a0d4c055270d06862ae8035236e01343b187b713ba4f2204bc0971a3206846728bbd1afa09bc6cd41a1812e34641498e0d03fe09ec6be4097866206a41988cfb084e025c40a8d9e812f0cc467d8097084e06bc0d083370912353c10a9556866715449af4331866a0cc456193f7012e0ccc18f86c1280e0cd41988249057301945f38413167d025e04b8d290572109c6cd8cfb146a00eca3287650f661e640d4cbb70352327215cc2b91b560a0468c42b98572030421387fd192615b4a0285df16050ae604b85a50ffa0ae42138557066a0cc46244557866a0cc403283a516250ae604689cb0571025e04b8557011a1be44e58d1c8df308941118cfe8aaf1be45db81a91942088465a40978ffa109c01a80970aae3474a3287650f66) (q (ReplayFast.packedGroup 6 0x8c31680d307d1101e54b82c115190fe62b1860103c60fe442785632c1218b21fcc601080e096c18b82d50ac6009435c86af03c6145c5ea862d165e062c32085a3078a0fe228bc601062e158c0f1903e880f18042b180250d861ae40f183e9080e213c2f744078c020c5c2b181e3207e1b0c30082670ac61ae435781e30d22224449c40258d721abc05f8601080e0c5c04c82670a6e09347aa85170ac60094a9b4517817e026457086c303c6145a29bc601017e026457086c303c626bc5ea884f0ac6145e44583e2880f180405f809904d1034e35c86af0d2221f465440bf8c02078c00580d306361ae436183192b1609a41328023003a0444203851713ba02fc5ea89af276614da28bc0d30632101c300826900461b0cac586b90016078c28b853791220f3228bc0d306360c6403b86010d862fdc0cf958b04d2008c203850324ba08ec12686b91079140e30081e307da16642b1886e817f08dc05f88c6880f1804069831904ca09a408882b101a60c64300826900460994088840713ba115436181e312b2158c1f1445584660822203c0d30c021b0c005932a81a71804069826904ca0444285932705610a5e2478e0a817f173c05f40d3a65e0a5c2b1852f001618040f193a3268e101c10180d304ce1da456180151bf6410c29b8b2281a714b45cd93971706499425c8adb29da2c944898adf0cea0d2c11080d2880f4cbc61e9012852f002c9ca41e98d7e1ad435586c10abe0a5c29081e9080e062422a860100ee17544dc92630499115600582970d821afc20381892382140c2e3851708a9171e360802b0abe1aac35a86bf0bfe12fc9368aa92bea171a28bc6c10d7e4fa4015813688ab1aac35a82970d8207a422a85168a071b0435586b5052e14840f4855f00ca145c2ea85ff0c0211566b186ab0d6a0a5c29086c10abe07a422a92110d7e101c8de91c10016176c98c823d1586396c7f28a02880f1aac35a82970a4207a42af86c10d7e002c34b814b07b2027c1ef809d01424f8c687932f080e19249d18b4f1586140c5b78e5a8c9318042ea851799920932203c6ab0d6a0a5c29081e90abe0f649f1809f0d821afc2ff92770baa234412681d127b50a5e28b86bf0d821d5c8de85bd0bf61bbc015855f0d56002c2db8bc31bce12e414b83d1080a192214bc00b0d821afc3ab855f005616dc6f384b90bf61aac5e1894b0a2e46f414b85bd0dde101c9d18ea68a2f1afc36087570312145c2fd86ef00561aac0e781870b6e2f0cb0c806529863e4c1f24757813e0f7c1ec85bd0bf61bbc360802b0abe1aac00585b71786379c1ff84b90c930ecc69945178bf61b0401586bf27c6358cb07864926620f640c4429780161b04015855f0b6e379c639400b8c4a002c35586c100560a5c2d9888303d10a5e00586c100561aac3898297037f06fc290429780161b0401586bf0c4618942ea887d274a073c04f901327d22acc09c813d008e1d020b4c24900e2213a005c6250c46002c377890f1fb5002e0fd86af052e05bc0b294370e262f5434883190c4a002c320885b0eae220c0d685a304661bea005c1fb06360c6435786c3121e05a45ea82970e2619044d7869124ba002c1f68f9300ca0fe650192ef0a2e2632005c16502de19042c883f9001623ea2c8d61914450a5e0b4890f03f61abc3898bd5135e0c643488cef0c820c6c14b88b128d6164428bc517057e2af42488abe8b23360c2f38900852f0c64677831b217a33642f38be70f1d05a648781fb0d861abc18c831b0c461894389869702f205cc0b48ae30456175414b8bd50d22220c320859119de161c11f803d0c06019c5e8925d07c61ccc9d98bed217a33642f38fa117ce43aa5f6c07316ce51aa571c59101964e92487c1fb0d5e188c31284a91b9617549d280cb121d175611582970ba9243e0fd86c327f60fb209cc0130271166e11a952683f71c4c0fd850b207107ee0fd90130a6e07ec9d1802b0c4a13e42cd850b15c646f41f68f9300ca582473945378a164c9a0fdc02b0c4a1c4c29b817b0d9a07ec0b18833121d14de29b80cb0a162b8c468823b0b224e9229bc02b0c4a336c29b850b03f52f5635c86af0a412f4603885370a5e4d0c2d18b2f0f7a0f4c61846c78e261b1a142c285082a40425e7c68929cd2f36029938693fb1a244fe448b82f2122a5e5d1131f6209f48474967a222179c887490fa86e00fc9a2806701b215f2485c9671216243c1c18f5a9793123c3388d9495b72e0ca0c45ef87a217ba50dc56b1ee90b2638489d30962071c08482bd17920b243f8958115b6286c5e589ed29e628425e5c717063607446818a1509de284256dc63915b50b2638484b1038e0b225e4c4b114162f243a382549793282c3d195ca95b734e450845918b221c6412480710c46189442785ee938f1aac4e34591849201c42c889b58b6a22aa2c8cbc9049201c438c8adb0cce16444e381c9136a20ccb084bc995b6199c2fec5fd03d12f1e41684b695b7233c56d81e89787157c35a85b70f3e15223bcc6410cd21de42464bc1aa0212a49d64bbd8d82347a5dbc3a70aa20d92414c05300a220a201ac03524792bb633e8c04893312bc24c8aec972b22942a54aad82760c540c24a23a76a09320cccf3507423cfa04bcb811446066414b8419081e2ab45e68bc70b6a16ec2de85cf012e35ac6b98d22955b) (ReplayFast.packedGroup 6 0xbcc88390f5075a43ac11c807307e217da3e5c89d21ea177c0da821121c201040f390230f9650e244ec1b504220f4487041b5842243840da83d321ea442488585e703ce408c2f887cba8420e543e590ea836b3ebc884910b0bce15340368e811316285c1a981b52792161c03495bd20a9084688482110b73442c7d7838f204508467d7803b241e22743d591ed04223a041ec90f50b724154a14840d241e4424461c9ad204516e61088e810893576c036810503ce483c8849023135a177c29283190b710846907803b113a1ed43b38737221215441ae81e7011a39d482a8597204626b409985df14c2149464486c5076e0b540a9406da21203040658faf1d0211242a9808520aa0854036821121c2483c64142118892021482a80cb1d023ebc06083d121ea08441f7826a88933ebc0658e8100660304884910b0a9a179c4c58b3b21ea08fc9e484488b571c8c3db91f70b5511266b7905486e73e441b98f4c836f1124287835482cb05940b781b6840b08141264891a992201607f81ee8f8f2a9c20c89d2843b08747098ed9042a3bd20dac1b51b651a6e34d858b1f411dce29082d90dd51a9645f8df68d1b073c45345a98a5a5062294cdb326363b9a28fc5550d6a1a8c5e1450f85123622255ca4d17e22d0222ac9291bce1a32226c9fb0d4a26fa211c0730956299a1cdc0990b5a02e216fc7730d41083e16f820e83c30e6c6fa413183c238642268f1107be3c7478f854d0bce078470c844d1e22108c2b1802907a60f7478a8f1b0b121a6c2d488130e463b1c78e8f1f0a9a179c2268f1102623b7a211c44d1e223c740f08e1907a60f7421185f0826304c461541e19d8e113478881e11e3e3c742a685e71b660d4c76f87610a3e04c4a18444d9e3a078478f8ec7071e3b7a211cf1b1e3e3c541f18423075a3c4a211c5e70b120e542a683f106a21eec3d4800907620b3c78c83bb86ee1f121a8c5890f8e1edc1dd84f10b5104c678e856d1e3e179c1cf83a91e263c6440293fb1e2e00a40ec81311c32143c111852906a2108c78d413187ba0f4c78d81311e290e3e1d2838e84eb1ad429041e19e3a078477584551e223b1c1d28c23042a084c70c8f0f019616342268ede83c311547888ec703c202142cb88911e1e3c741d28c23052209d410f855f1df2386401e807f175a3b7caa0844d1bf5224676f8ec708aa3c44448808500763c742268df50bbe1d6c13f8ddd28d122461d28f1c88ab56c41d88f1907b61152226cf1d1d8e00ec2b683951ab622ec61183330f56177c8f591d511223c641d78f130cfe4f9c78a822b07b235bc22648918ca2194c0148c6908ab145478d411185aa09fa081c1d11559031e16a8cdb00fe25bc29f845504d248dc4f980150222031c081488581fe00a243ec61f005111f6252847c90b703d407b8a8e909f2e5c54f82c516ed1e3e1618c2483ff103c0ff477b85662a6235cc10b29190ae600586710143002caef401f803e02842db800b0b7e078c0388c5e83c702842df85b7003e002c62f80a10b7a007c9d181e3108a0ae2050c50b003e002c363401f8d72142c00f80a1013a027c03887eb0c961dec9939285004a0aaa3bdc0a1013a2202325c0711296220200fc6b90ef61bbc326864b0f1e252c00f807100ca0e443f1d61900951e3e3bd850b250a1bbc36f88e507d91dee35c850b0ef60ac40ce81388ef71ae428582b1110200fc69547578d5a1adc29046b9a7462b0a2dcc1e91cc916ce44285b30b7214e44e38c5e884310846d24675886a4e5c3b446498b7e16dc4614607a1023ae410a90008bdf01440298a348bbb145c76a828b2001171e3f185ff29151716a0686708b4737745e6938700a2010a230ced308c23fea2cdc24900e2250a164ca190592281a22dc24900e20c7c22d8d48837706ec27f84f3150116366ee803d284a37ac1df86028a2f0a1c2c6450391121dea22fc6070a910fe62cd86eb0046115449a42fb8e7e086c082c07f27250096281802481a7041431640258c020fe4012862501a604163218fda81a70094312800b0d861abc36083f90c0248dc35c91c31bb233bc1338769160e37fc16a8015003a2aec8ef80d31bf604144f694ef1a360bea082c0c725dd034e01286250d861abc360860104ce00548ef8cef0d7200741fc87691bb237fc55d82d5238648dc2e295a101a602440638cbc81a718046fd8266804b0fe4300802519de0c5c6ca953b0c5900961fc8601246e1b0c360845f01a62f5415493950ac610d4082857d017e0094a758367189e10d429781e70a2e168c4f68b8501ee0bea2d1d2ef05aa528c958834513e5145e1a582871a35034e360851701a516664bb8dac8a2f091428b83f90c02078c025886f0ac653b41b089128a2f15cc22fc3f90d861ae436086af0c02078c32692051a762f54074882f0f3e224421b92d907ee117c124823f0bb9117e36186010d8218b42b1845e87f3140c25f850307f250ac25b450380ca1b04069445f804a0fb21fcc6c101a6117c30083f90d821b0c316856307d9117e677860104ce0fe436082d50a2e26340118319058e1b0c583876923861abc25494ef0a06117a28bccef062e1ae43008267003a1da46ec86af03c62b0c31284a910de019448443f98c02376491b86c1018e0092069c0d3004a1b0c1f640d3804a1b0c30081e30ac60fe413482652b16)))) (q (q (ReplayFast.packedGroup 6 0x179c2ff857b0a82201c8f5837b08d251aa1acc3590b8b123c4a985c508350d6601b8033091e254c20d80010ca20e5403283ad00e2387c92186711c5215ac2b185530b02201c8f5837b23c611a423583f11c4638842ff92d107920d642a44725800211bc2cf860d084211ac2a685e70ad631341bd470baa9200dc5d1470793020c9c02e46a5875a5062332c5630c0205a2306ce4500623b622cfced1006238f2237ced70062390a210ce3b00623b3220dcc2f1c7200c4765406d80da2f2a1ddc6670cd2256a1a8c6431101004600d8011077e032c6f5860285f70bec1ca8245048e0a1217dc41505f60afc2098350822b02cc08a8061272e22041e38e4885f712bc20982fb06a32df41248a0a85f753845088249173d09aea778884841f167c1074213897e0082102c70b0e0e2df20d1cbb51bd9045eadb81170426087c731416d935e51fa075c3ff1036037430640d5809634ca02ec0eb00ba0f4406a83db075a0ec41ca804102da0e540d185152299068e0d185151f85068e0d181fb8a2a43520d1c3d10cb2068c1ad880704de47ac57790990cfe426a0d1c26f0eb240520b6c0212256451c89a8fc10e5e40b202ec20501d603541d68395008209ac17d835100ba38dc73b81d90cb2068c0b68aef11c505b67468dad100e47b48f5856b069e153474788b30b1211bc9b240d39092204a02ec0eb01aa01741e983dd06a209ac0208205075a01941ca80d302c658dc0fd821702d907ee2a68fbb117e1a942f383ba82db153483090630bce0fc40fd4163805649e403f816302da033401688d9046614ea1a8c2fb04d6081406a83ad072a3f1c86c912f1d32154c32c896d07a6201c89d91eb0cfe40c217dc0eb00820bec7e390d904de2bbc85242fb811a09ac10280d5075a0e542a685e701a61e0c39f8223134a19642b5857b100e47547b881ab27ce29b47de426ba2a609acab680d284d7035486b8fc5008203ac032805f1bb60274066826f2145094e21d8252840b03541d683b1228e45242a68cf9225655cc1ee83d3228a44d439281fb9b5a0d4440540eb81d60a442b1826a82ef158c33240eb81aa0eb41d8802b248605dc07583df07a20ffc4da82fa81d703541d681ef076205dc02086710ac6490c032960901d60f4c1ff820503f6277c27a90d5023e4512075d2432c1219c401583e905f610146f283c5034e06b444180eb1fb50bee0c481ef040b0194430417781aa0ec4338924303de0eb403283db07ba0f3cb0483ff05f6141c0bb8ced25a2081403984412ae50bee1ed81ef01a603541d683b124860f3c1ff83db2c12019417d841b0841144e28985c088430f7443440d381aa0eb41d8806500821084069486180e6216e0aa80f113bd10863e5807508420a423e5d24306b1034e069842195de108401593fd09f221cc458442180423f04137909e8837047c4ef420588423a42072c3c519cd034e14881ef06d200ac135924324ae5824069841b0efa18041328549040a039220dcd5f29dd034e6e880d284d718b4300877c81ab0354a06829081ab03fc20d81cf04d606b406a426b883600ac09b81cf135609aa20dc041083512ee0ab84ba8f77023497a4421a28244fc8948fbf2266088c21041a39d323a5c73b8553072a1eec1d883ad1d263a3432c85e7034625d40f7846908d60a2474893311d351eee1ca8c231d151df60f79555050e09c47cb44e189c21df44c890028efb08844c7475b8c0200943174759808e2bba2fcc2231bdd08c63ac877d046110a669e93b505fe1b040f486b50d7e16fc2db80711446499c0cd819d033e35c4930840508022fa42eb892307a20f646f480ff0bf2585425c8c4f06c2310c21486c588322cda2fcd62303d203fc0cd819d01d62e0a13ac6ab04e917de1d38da726ba2eda2f8c023040209a22dcc8f308262c7a224c41918a50dc642d8cb285fb1b1435f8e6485e72f2401042db81fe33c409842398042270c1d490e483cf53bc07f8130836b1c5c18b82fc82a718ac43e406d8a1e5922010d109004243842dc9109204615b4036802121c2483c0da81e71f5e363c01d8d5b135a0ccc3da84110ca21d9c11c8e8114c248241b89055076e149416a86c502a508e601090e1241e356c3d591ed07b2112487a942920a901b62ef802121c2442490788c31f5d00867d782110bbe44240f3855300420f4c1ef90f507ba442c88385f128420e5416d90ea804344240f38e810042442c1b683ad1b9243aa010c04103ce477c10880332212154c01083ad21d615ac1a783950bbe2e0c120857f01a24e7c811880713ee4152010c2110bbe01b48848ddd0e660e54875856b1f5e154c2bf880723d608e401090230cfe0f4487a42399f5e408c036873321d637741ca82110bbe44242a98c2b100e203c8f587670cfe04cc9164021931601fc010421183ce01048ef806d22120e541d690eb0422280c7d785530472442c4c585e707a60f7487a910705b70fc41a890230f7619fa11cc1e700da08445018faf00e60f7c7408a61042a41542fc875b14ce186c8864211875a0bfc82a82111f5e008410a83df1d0108461d682ff20aa43ac1ca821122160f4487a899d20450846a249108836b442410890e1036a3ebc2a983d121ea0f7c74088610422438402081e723be1f2c0f381b51f5e01b410890e107be3a0410a905500e2298416d83d107b6) (ReplayFast.packedGroup 6 0x1bb4166839514ca0a1417f8985024e0d1c1b0839523b6257433684be8e5f4ed406a46ed872a0b342d1872f194a1bb2397c2cd072a1cbc2c688028e5f0a344aa471190564e1a376cf35073e3cfa166c3950492035412496190bae174c16686ed297e157c64486498b8200ac32442cdac32174c2eb86e90dde54fc06780c9019655bc1b0839500c2016c12282ff130a558c1e3811507da0a8c38894bf0dd2143425b882d1376241416688e7110e218c9dd471192062322376c395097e0d8236ac4150826279a31ac8390446399a128cdfb270e2cc412845fd8e363a92275d3571902008224bc101187111f65ef849d1569118e1cf872e80370144029801b0087032c0214431a00e446428b9119007e2bbc287442d861a07ba195cc7305772b7c010425598e60082125c24912ad065e0cb82ba83bb31444fc40f38abe1bb42e04095973e02543848aa7038e03cca7e8ba6812b03cc5d38aa7093a042c5d881dd0e36092c4f6825517660cac5b88317012a13b42828b9f175604bc36a928b0fe21fb43ed87e1092d025634489ed154e03cc5d386cb0c462e7c04a80ff115210c46748baa86572ec412589ed025a0cac0ee80f3174e2a9c0e3810b05ee091411e8a1716b62e7c05384fd25e6491a15ec1c70a3248645a542559762092c4f680f3174e2a9c24e88310fe21d1c0e3810b01de0482125c1dd0e36092c1538b708497077455382bd1766095433e824b056a2d9449e8b9f0c1e36fa15ed3a303b909560ee82eb1abd092e0798ba7154e042ca848b9e83bb2df455381dd057e13aa0eec25505d6092c4b58bab03ba1c4c00592a484ab2df40798ba7154e127493f824b0e22042c12a81dd83ba2eca12ac01f25fd092e4f6824b09fa2e7a125cb7d01e62e9c553849d085a49fa079c0f3154d077627d8b9e81e7092c5d880f3057a17f2079cb9f04aa280c1258ba518761e5c0798bb3260e2eac2778c8a81e7229c12a8a0306fa0e541258ba518762ec40e381dd1a7213ec42b861508fa2d9431a8ca30fe2332c07987d5083a22ec23148a792b2095612a824516f909561258bb12b961e8c3a3939727a62d92125c8a712a609145be8641057e2e2c25792bd04961e8c08a874704aa2d924b5c4ef173d25665c58415142d254e14288a7896a1ef4aea80651405227615e8a4e8f2f079c15a85fda72e2d92275c4c7173e129c553442d913a2df20cfc48d03f201c469e83c307aa017c031819f0fa60334036833f036e10647bf84f118ed067e0fc848d00c6017c1ea83c307b24ed417f807109d610140cf88a7049a1ff42fe842d103117f668b8d99195630a4077808f1daa3bc49128f6289d7123469e8b8300c6017c1ea83d9276a0bfc0388e6507f613ac2fdc345049913ae4539455064912360fc840107fe02dc73294bf0766018c5c1848d25720ffca5f83b30dd202ec03885fb175e13aa2fdc3b307fe52fc3778401035a09fcaa59559097112361ff86ef080206b40cf92f907ca1e5c25c848d085b552c13fc27f0bf60a242fe41f980e215841e8840107fe339c05b86ef0dc20dac03880bb005a10b40fc866d18e612e4759802092472bd457c85a71545247e11e8096921f220c339490993ce27ac4e989d90236275236cc215043a117426544f79aea4f84973449789ee1b6424b48fb8d5a1432479c62b03d9140e0388502800b15b4002833291b752fc582449b8ad615b481d444789364f3c946844690bb290c272484b8a1e064441c82731095085642e8215042e088c73048d99156347a463c727118a132a198c3311d25230e9e8891f004122fe1d28df49173516401048b385d64f0c5b9489d86060c044f643b78a1e0eda018c03126851ae615e8c1e892f125c35c459b8b9e166a1c2c5590709221631f86728bef004c2fb441b92a6106a05fc1e9017d1c960cd896a870306b4392401d803a0e02439d28511b50dde1cf837690c320ac54445518aa251f2322c6e70c89212629e8c8e9053143c62e481b8b7e2b9a392c19d1571044608882908dd70d1c18d82a70dd609a42f585312a0117f6139828b1d8917ee01481ed04e209fa224c44914b911fe2fd85fc837706ec4db841708fd1c2e7028fb48de71db437492e886b31a8cb0741918322143c1ac8e468d1b1bcc1a5400f961e003a306d0ef0ca643ca2fbc02300fe02e20ffc1ff1471171615f82c11601167e9f785418042115c098453582620a3486c4389850e0a041c444e385160a2476c4163807a04144c4882902c511be2a885f688d722e474f444588222baa210cc33057e0b0457e437b952e0afc59642159d6e085483f435984e638ca0dfccfd0041022e38981be806303fc00582568033254c20d808b0e164fec00c83cf297e00c4117873307fd00c61ac89530836022c38593fb297e58241d880d480330d644a9841b01161c2c1d893fb005e4fe4296852f0a6a52fc467801900620fa4b04837b078603521bdd3f90a6a0ec43fe80d506f600745ce437b92861a346fd4031806200dc0198e26806339040188ed486b3254c20d808b0d0a1c2a045c48f12a6106c2e28671005e0dec1ed80650ac6490c92b8359075a108403883d107fe022c237859f088a11ac535840f18ad11be2ff84e28117156c595852501150dee4a9841b091e1714338856306b211bc1d684210ad6019403883950002194430687250a9a)) (q (ReplayFast.packedGroup 6 0x19c463989bc8b670f7c1ed85612a020f44a1c85b313fe21dc0ae45b39e8a299c1d886708703011c8eb426d8972095209cc4f90e5903ae12486d1048e36e2036c06d04fe04e41368bbd0ef901b609c806d1a3e07a407f406d8d0a25cc1d683db0b0a04e44b983d100ca01c4338806d008e15840758a6709ea076c2db8381076d09de3be826d84da04c414682771f2904e612480710bd617b409c86a30e8a16cca094139827209243994139a36609fc1ed858504920f441ef85bd008e01c42b080eb116e05bc12081388e8b17b42f588e48e6316cc3e18d6a8e1f2104094462f93ea291452f84f714b108de31782370d451ace7f08f8f133a3de2230d619196e0d8221fc43f19e905ae359816b0a19109e21384611fa1185630a92548bc3129c2f046d1989e12f401046a1894e40ba1f5c4df07d5189e63593ca8b8f19042e342058e1e08145bf42df8d420b7c36842e1862a0b8223fc5610c4e11fc9d640c3848a030a0b1c0cb02c51cb63f484b88dff1b04238862a8de7582433294708daf406c0ae468f9586095232ec731272511661608ae8884f109c76584591fb1190e39f865909c1178627d861f29aa026a2e4cb1721d914ce2aa855f178114ae9d38dc28a4f19747da44e5850e09bc78544b38d821f0a220c0210262110422c9104890703d443e447184ae2362203c407052250dc27c8047019a46ca203c245048e19c420391b3051e19d414b4407880e1da48d944079d6625f2139cf9b04e63fea1bdc40705860dea204c62d268617fc3ca43818f2a31ca1b9ca670962277a1b7c9a318f24bba1a0c9a3187a21a219cc53f078a31920f1c6b70c550776533815513be03bc45441cf86e604c2095c2ff0ed5024e0498c00824700cc29340df9616043c06f890a82372e6c5c140c38186027c08d8a6313f2048c5398893039e29ac095811900e6104c41d8a56839f0ce4566810b093a20c43f887470241060e17e88088247048c18b811b13f203fc44981ef061a2842091c91f023608ac51f89f90e3603fc44982f703de28440fa812b0c86120c09186230d8600945ea8ef10bc2490c0ee81a507024672095c339159a28c415a88c88237030c04f871b142208f415393a3012e28fc539811b09da0cfc03984131ad20f0c52b9257119e155443c92f88187106404fc09f023a04f204fc1e30306047404f8a6f039e2bc420a8c47129a04ac638810b01fe030a0e7caf1023a53220c1cc7d023a2bc407f8941115104ae940894d28d5047604f8a6f025631fc0c18c2d00e610546238af103c60474638852b098e13b4204411d813e29bc20a8c47023a01cc0c18c2d025631fc085849d039e078c29980ed098e13b427888d112ee31da0f1c96b1859073e04f8a6f0e861d1c3eb87f103c61de463b4183823a04ac6af862b1cc904ae9d1809f14de1054623801f15e201cc616824d257a14ac3d187db2b9a4ed4638836f16f64bdc63e8bf9001620fa08ec09f00e6047463f831b06324eca08ecaf1023a0bac04f8c2d0a5629bc20a8c4700e602541a0896f0f4613b427887db18ee22541e192f918e21bcc0858470823b0bac04f8a6f082a311c0398315012a2bc40e7891f182619f40e8809f14de072c37f84b3025604d463b8507112a0f0c42e811d03051026278889518ed0dfe18b926681872bc404f8a6f039604843a187450e8e1d3403987f10fae027c53781cb03c631dc3bc8c7f06fe2d1c45084f3025e1b5c0ac80c30e590dfe00f813083c71fc404f8a6f03964b741e18097065e029c3a9812b1ae231fc4188987168e13b4379889525f211c463841cf95e2041c084810b17f231c490e95bb06fa20ec63681c38a0e225208ec11d09da05fc2e48d5f18f90476115940f18261a5c04f8a6f0dfe047463b8d791ad20f0c1bf84e50d1e20bc1b483e30a4609fa08ec67d03ea070c27881351de2415c08e84b2827b03fc4a08130813f09146168b81012a25d4204809f03c6498c98392bd182622f462d409f8812073c04f8975027a141c0c388a3063d25de1e186f29147141c45186ff0d264f949ba94370fa5102604a8af1185a07145a3840918fe081c3d287f512f220c2204cc2d012a2d1c183897515e2262462d840912ed262628292db063a22424bccaf1095e25de0328c4692eb02546168af118ee25d45a38307273a1e943a78c9e92eb31dc04a8c2d15e2019462389751826498c63f84af09e2342a4bad2cd170125be295927e912b0df41e192f88a57123c940946b095e311c338852b112a019403948958c8220eca828895090114ae005852a92d70afc57849598ffa26f209cc1390911255e570942492ab062c13a41f9885207e24a9c37d0919243e0a182e6920b15b4199490380aa2aea05dc0bb16d9054e34b815291cf1c4cb3348c981fe224c0984161857e058428a8e1091530b0c098471d8e3a20f2453c88b2a39225e0208896910f0b0c010426b834609aa431c71b121d1ee63dc9118820b032c0824797a72e12da3bcc4f1130d1bb630f952c858b29c44f082c5149119de6af84be8bdf17bc9c343978a5e14fc2ca8ce686c30e541b082cd072e4ed46fd81270b9e10140d696330cee12dc25f8779119d0e5e40182410dda0b341ca83971ade37749cf83e6872f0e5416689550dda097c1cb8796824f049c166824c90070e5406a479792f20e944e24127848e) (q (ReplayFast.packedGroup 6 0x9240e68b2508bd068e592800f01d60ec41ca85cf208a068c3158632890f03ac013447f9b6e103c427445f939a35345c886211a2a1e943fa885683c3106c0f0445b801e03ac1208b83013a38aa008c3b1049201c4075951d07da020401e801117120f3222ac0eb136111366a98df88873292c2078c2088674ef4528442d9f3e39c411190c487e738a41118f66865f0cbc9fd898487d70b541fc43b9804a18aa12fc0eb2c1105b6075898c801f003c6ca800f0492091c0b683b90042097c48943b9801e12fa0b6c24902da168c00780eb097e0944434425f882a36da0b6c24902da16340078241048e37ec6ee80eb04be0ee45d0898d1a1e56f41048111208a34221dcc249001e03ac6fd824702da1634109825f95862c949cb84bd189e4bbc5a1887f050e09c42198f9a82db003c1248241048e37ec6ee80eb04ee0a44aa09397097a313c3688b2510d20d0401e80a3003e3422007c2491bf63774075800f007a168c2c689af11b62204aa08276801f03ac048800f28c25822048c0eb02d900be5a984990121003e25b82490e3209046fd8ddd00e21904752939703be0ee44479657005e069400781e107be2cf412f43df81d622920f0c0eb03c224921dcc0eb249a0fac07584a9167a172c6e589148703132c1d2892483c303ac2ef84cb0e4e078416f433981d620f2197c92525de0e8439342f389960e9c49242f18996249497782df043a115c23742dd81d609246a88c8c846301c448392e915c108662b1939483bf1c64a054193865e08c2023c0472b62011c36081e90d6a03ac1b08193085234ca0c9c3f301fe0dc47c581ee808f1b0401586ab03d21afc07580650852011c031805f0326280c4ef815500e603c42164193a3a2268438084e70e81011e032804701d7064c075410f89f21222075c0eb05e2092416e82f3004201c42da88ab2732091c56b85f281d70bcc17885bd0b760b7412480710b6a22ac2f685eb01d61694b19840505fe0f0c1e883d907aa06b40ef885f13f6043c6258b85188a295c0e584f1139241e410c8eae85e70b7412480710b6a22ac6ca42f181d60d842dd836c85bb17ac16e80eb097e1c6446d86a312650b762da85bb049201c424f42c58ad615b481a40eb858a03ac1d785ed12550b162de87c2851f2cfc20a8375056a0afc5164255875e148423d890283f3007c12a40eb832603ac12480710bd617b40fc85a90b7a16d445583b9189e0a3a0fcc0eb272e07e4298855f1d5507e602a8249270e17ac2f685bd01d6341c1dc829083770464269920481d7064c075418192fe4e12075c05528c20604ad880ea83030924038864511ed03ae0758d070bda51841238055049201c42dd85b5125e0ee40dd40eb8bda015455d948528321ac492b81810786492416c8d0d01d506ee2de832711b606ec37486dd032609240fc82dd05e205f425f875d06ae0b12178c8db04921ba436e84bf0eba043c162cad9082a0b1216ec5bd0d260c7a0fcc8db039312fc17941bb832609246fd41938b6a16ec12480710e6217b42f585bd10be06ec1238063032618140e4892903f20b743238d2d110206940ce81ad05e2268414842f1813a29fa16ec5bb0b7a16d40dd85eb0bda091c12480710e62217c0c98605039224a46a581f9863e0b643cf8a84832706ec031805f0b6a16ec12480710e6217b42f585bd10be091c6ab819307660b742a481f9063e115425c41f98c2607e216ec5eb032627040dd83b30b6a16ec12480710e6212e20c9c5b50b7609240388731048e355c56181bb0bda17ac2de885f04820e542ef83af00420bc429c856712521e7c8e38aaf0872189c5d495671d5646d40c980a70e0a1cf416e855109850bc6031805f0b6a16ec12480710e6217b42f585bd10be091c120854903f2184c47686f108b507e618f8d4a837716d4124807103760ec445541bb8b7a11fc1d881bb07be0f6c2de83d10b6a092403881f925b20174148824705e24ba48e0885d0d164a0a0ddc3d1049206ea0fcc36b07be16f41e885b50b7609242f585ed048e0eb4b1983b1075a01c4226879518e600840ff864714821a546ab41bb8762069c2b080410b6a01c445583df075a58cc2f585ed048e09040dd81ff004231cc7c1845e837729044a38938834f011cad841718daa219a023c561008e05c4a1081f882e305c437086ef0762502c53389df0846221a0b8c0470b6e01c42b0895502e2011c2db80710ac2317c73283b106d6206c6398021003e475c0364171808e0f440b8876d00e601b42db83db00e215841d683b10a2607740f486d682e301b402385b707b60f7c1e880710ac2069c0d68c09258a552c1d683b107fe121c289807302aa31cc0ae875b188502ee26186532175011e05d8d3300da0f6c0b883df07a21584a8087930a4a0a149b7804703761d6c457417187b61584a8080bb07be0f444b98c090eda34ca05dc0bb149a15842e0950107a201c40b883390d4a0ffa0b8c3df07b6158429287932a0201c40398a69140605540238501275a12a437f88ae81771584a80836b07be0f6c1e880711a3e011c5018f3901760374036404787a215841ed817107be1494a8083810eda30240238aef00d90e060398a6909ea187c303417187b615843c9950107a20e043fe936f02e10e062b083d10a4a0f6c1ef806d070254043038041287216cc039895313fe) (ReplayFast.packedGroup 6 0x8fc1178d6f078e02cc8e480cf0196091402d8061016218c430e802f0ce6502c29083ed178e23ea017c669166a00bc12492ef004202542098b128163012c0328079002e1f8ca5d80b32392032c122802b17aa02c436e82f8816314f401594bb0ce6502c929816b07d9005e11f80cf009602cc0658079048a016c030806504921bbc37086e9248652fc2e985d7281602c41f383ed2b5a0f0c1e38d6f0cc2118443a9657096e06944e582e9002d02c64ae855f0c91021685485e7215501e60258107021201e42858107048a033c065806501921b449cb810900f2021411f805b00c2230418c8321131a07a40e4408580ca2a744748b7517422d8413081370a160bac0c3407980f2041c06480650da24e5c11f82450162042c03280cb04922b2454783071c5602142db8a0f19120722085c0650ff654f40858b2716722c541a192c127a5042e03287fb265a045c1a1830702161e8c3d287470e9e058208bc065182d042e6ca84c702a22d12058c065048a1fec06580c900f22a745ba8ba113da2d14263815101610426064807900ca12fc11c40c9848a01e40328913059a012c0648120820f012c059807900ca092408383610fc60bfca9f86ef019e032c12289130da24e5c0ad898d0a860f1c4e5410780ca09240658245022e0484083815b0216314c56e8c1917de31541258109061208b2085c0cb021617940328d95048a019419487fb0042402c2be8a75032e05140b982611835051602d806100ca2f844988bf3098e04dc0a28850832f016c0308065049222645648137028a2c7426341738c72016c030806527a609843a18963183a2004438814515d9056e3fd8a9d16ea2e345d08b8f16c2071c263889d0d3a0982083c065020e04861248196822f012c03280c9a9ba045203cc245019201e41248413084101e6064806500f1032606582450192041e12481070216104c04a410b9d0a130c0428d82820f01941d482128193032406581068193019448982490192033c065823f021614ec4b18b750c62045c6ca8210822f1a1439f899b0241042e06480cf0a7608fc076806504924cdc0858021168a1a1444c8a9d0e7e04844cd8630821701946ca410780b60194489810b0262092408b815b171623a45ba8b8d040a04dc1b6856300ca2a740e28ad30f461e343bb8b870afa4e5c0838b6125fe34d413d8b0c82b7056c11f8065122626341b6852f0ac60444105415b808201b41ed8cc50d79045e0328913022d048670a83e8822f0dc4098410b80b6033c175804100ca15a47c540a38d8a27d203cc245122501a60658956806701748918fc50342017489180691d2e3f1401980a300f201348a940a380ba056a03cc069022e068a034cfc500ba448c019803d0352042c8a983d9227201e405183e10b5a01a48a6906902e6163c1ca82d107de0fc489683af228e113c03940798216454c1ec9139024241a42c7807900ba448c86b8fc500761574019802b07c202748a68173072a0d8c16887ab07e247b4896966d00aa44fc3e983888243042c8a9805d22463f1409081a08217069c7e289a902c6042c0f741a9834e00f401980eb22a626a400885ac834f00f402e803303460e54a2f836083473f1402e8c23224506861c490d6818303ac0d3403380ba448c06080cb1d2e00cc04290692af23f12019c0cb1d2e033c06481a12246454c1f68fc50bf200cc0f7829308964554330913e83433f14891855d0182032c74b83e727920214834417387b203ac699913900ba448c1f78403274e41a42c7807902e65844ad9417385a23f1208bc121022d00ce7e2915309c23a5c019906903420174891403382c63a5c7e291531b6615642708033283e44e46b7805d22460fb40268395047e17ba090cfc502c604820adc39503520d82090c03f01d602140d3859721ae00ac13782892146455430891c30abe12ac5d6801f1341044e1a88d0882170a1c86b40b780e200f42d6890e8023004400780eb0492024405b801f135e091c59286991586017c0319397055a0ac444080e1013a166c0ad862b055e21fc5a140b7801e0044048802118e6121ca2c80eb049202dc4d781130e6605dc24240b7801e0044048802118e6121ca2c80eb049226bc08980630e663634054827e8023091c0d1800f01d626bc1d783b1072a177c00883ef0b9e582c9da840505fe02dc0318881158638ac10d885908aa05e40988039089a23143d58ce1204d0046124810b0022048415f82c11b2d048608584b9001e068c1d8811381d60924120845b1c56534c08989dd02ea086a008c10b001e03ac4d788a504920484008820682430924007810b08661bf40d180eb135e0ec403182410242103c34c8e2b0c2e027435c8881145904863c78e2b0c2e027435c888117c5042e12481cd001e123c07587190f7a58246e581730dfa10e431d810b040e0c0407a812086031d1c3f8809a840f309c2078a5282e7003c07596091b961c643de81a3091e09240b98a7b1b82042c180869e82e7003c031805f0346081c3d287f50e0a09240388889001e03acb0485d10762123c28c949109da54741f688a71ade02747be850906a2267c26b8abd02e6086a0d1c48f01d609240d1960b2c122e446e58621048e07344e683050e0a2b4c3d287f52921068e123800f01d626bc45281a308be00462e1850b15ca004425c445f8346))))) (q (q (q (ReplayFast.packedGroup 6 0x67a281c0170a05174e00b88ee8ba3005c490408b80e2022a072c07101c9173600b94d28b97005c3e34423802e108a1cdc0170735147e038851e8853005c214458d802e16322dec0171ef902fe00b80be8b77005c32545b9802e2f32150c017054116d60388b888b6701c45e145af802e380a2d6c07118210a7e00b829e850b005c1424575802e15d22d4c0711029127e038849e828701c40a144f5802e13d22d1c01710d5166e00b93868b1f01c45994583802e1cca2bec07118bd15a600b8ce28abb005c9d24557802e1dc22a4c0711035151e038866e865b005c196454380e221ca0e6c017039914f600b8a468817005c205453b80e2355a19fc017067d14de00b8dfa8a4f01c46f2451380e2250a284c01713bd140600b8b6689cf01c46f344e5802e23d204cc0170131135e00b8a6289a7005c57044cd802e29a2264c0711959130e038893882ab005c0aa4073802e01ca25ec071175912ee00b8bfc896f01c44a54499802e2462244c01712a1121e03889b2890b01c446f446180e2235222fc01711ad116e00b8892814b005c0524457802e280a22ac0710fa5113e038888a889b01c4b07443980e22222219c07111050f6e00b93b287a3005c53c43bd802e1a621ccc07110dd0e4e00b8dea86e3005c9b0436d802e37721b2c01727410d6600b93688687005c533433780e216ba0c5c07103150ca600b85ac864701c43f5424d802e09320eac01703a90c8600b89e08623005c4f34305802e2872033c01700cd00b6038802c8603005c50842f9802e274a17bc01714310b6e00b8a0885a3005c51e42cd802e2762157c0710a910ab600b8a248537005c4f74261802e2812125c0171455092600b8a1e848b005c517423f802e27aa11cc01714ad08be00b8a44845b005c52f4227802e283210fc01714b1084e00b8a548423005c5104207802e28ca102c01714ed07ee00b8a1483af005c51441c9802e284a0e3c01713c5071600b89d6837f005c4f441bb802e28ea0d9c017150d06a600b8a2c834f005c4e841a3802e27c20d0c0171401066600b89f4832f005c5414189802e28da0c3c017144d05ce00b89da82d7005c4f24071802e01c20b0c3b50999056e15f878e829f1ff46ef41458f723eda09bc4c705b504b687c85e721f504869cb891d086a14fc29885471aad045e48084e50a4d02ae00b803f10c101de68d819907320e9c7a44049a72e12ea015c48f27fe017400b803300560e5447583a711e22f3413794eb022d00ae01f805d024203ac2af804921a2432c80e843d17261eac3d6855523d61f34391822706b64334328805518d24eb486a86b50f3e00ac844860100ee23fc05a402b805650040558469219e0e4c1fb8358809300fc02e826f009200ec9a3909d202a10f423740498abe03ac2a9802b223a40ac84b8da72386180403b8807053647542c18feb223601240a18d2f0aaa2f0a090c05d224a4504818803b087a11bc86c4117a386425a08ac03300ba07bc08a81211f4a335408b412183de0174090812d050e432a096c1ef00660e9c143845703de00dc019855306ca1eb4391855f0bfe017480e835b04ee19446a38e010ed223fc29582351091048614390d8822b045401981ef00ba49cc14381179f7200e42378f70822b017401981ef24e63e9486c88f1219603ac5c987ab0f6a47b439b809f022a045c1f081fa822f433c2af80eb1cee0f9435f8525209a0cdc73a411581d6005c1ec83d50312053c655410b8aaa06cc5e141098b4e0282067c29d009e3faa049c8390c6a075a03ec00f00fa004428280cf291e236c008807d04921414067948f07ba03ac2b2904502d2344c2e687150672376c1ca83d70d2e177c0498cc70376091c0ff8131004206fc7f993bf08aa4f4401c95a718cd024ea4784b90492344c6ed839507ba0f5c07585df048e075419d83af0dc64e5c23c81ff026224b464c89952b4e2e4401b8092819f004412480eb114a260c6ed809915c202dca58827680fb03ac38a8249114a41145ca82470d9a344c29b801110aa01f49c9409d813a075437140b381d626ba050c00f01662b74050813d02121c6c04f93a3054e045c62a40a18166027c56e84a70042042460c86a11bc213ec59b80a118a902ce04f8add094e045459b80b302163062059c115166e2b740598c55019e3034096809f09fa13245a582f70da61d2c11e879117164c245e240cf966e2b7418b80cf112102ce56e809f022a026c3f7874d166e2b7404f8311016609142ab8a5a822b2b74084809f003e315408a871b054e045e5c586ed1819045656e82bf1831042e95180948213314c56e82c315ba48d410941079ade2152067c30d0129032e9088319017e1b3a064c41d099d02ce28094da8163088410f8ea280f33f346b78f8480cb577c25f40618bce146c2a688e080b70d1c4954059957a2b3415a8be48097179c45f402fa81a0f9a00bc0cb00f2019402580b3019e005c3f191c9045e52ec1e38115005e19c402d80610c620164015816b0fbe0fb2030c53b126a09fa02dc07900ca005c3f194bb005e32e4467823f009608bc6b783c701664724067824500b6018412483bd149a150ca0c8631105a14ec4a483230ffa16e4726402f8096005c11783c500f201943f194bb0196092401783d119120ef413a802b095500be025806500f2005c3f194bb022a) (ReplayFast.packedGroup 6 0x18c9fe813880e303ac1d780d480db1ad435d8e6480cb01b403286b51cc9019603680651cca180435585b280cb01b417e8015008e0192036c2fd0b7e16dc3d886bb01d6030400a848506861424161806d122201ca036c2eb091e03b4036812500e21d1c29e87090f460cf2038c37f047a15d2036c34502de0752032c291037227f43654047808e07ea00ac0651cca01c4032801504fe01b406f801500ca012413f8c79017201b405d83b2817302e401040bb80da0e5433880eb017635141a140bb8322076c28788290176308a06fc597041a266c29540b9876e09ca038c04900ca19c400a80eb00e20d0c0ed8373076d01c603280150ce2573420183c7047a2e0c9c2868e80cb12cc3e1801504ee350c2af80150b4a1f0c0f486c10b6e163c0328af70a762b0c0108fa500560452032c7c3009203ac12686ab0d82005494882e5040604fc5c14015802a019413385310a7e14e4aa080eb00e225842304071802a0194133954104c61da40758bf105fa2024561824d1cca0b5418c80ff1ab203ac220807280cb14dc07580650ce21554921808b08e1019603280dd002a1da407580711586008422082df08324a02038c0151cca1da41a2893501d608f42e6962b09d631cc010841906e10056075804900e208f405c80df272e03cc00a802304b603a406e8351110218ac36f8e65068a31cc2ba8021033e03ac1d68357014a25a2079c04901d601c405c939701e6157c2b087bf1cca018c37580fb092e49944b480a5208503ce0758071017209a406f8525059603fc05c807101d6037c13480f302ae1e6c732923705621b7c29282cb0b821654a808793272e31cc33a86630042127c3fe85dc81e703ac2928a4d034a0aa42c9834712b5037e2df85b7169a0674070944c817301c4075853917e21804305854705fa4e8c9028c7301fe00840ae8af3014b0b0c2d74071809201c4075824d0abe18042ea80630be203cc2dd811280e303ac9cb824d0ce2399403881f917e20e5c0c080a50ac20daca8080b8814b02940be8c7318720aea052c0df065501c618e832704ba1a242df85b7096e1aec2ec82ae80cb157c9ca404981d60124032807117e214dc1b6858d014a0c9c192823d273e04743388127246e099c16c9397189e4994135849f27ca2562052c06501d601c45f8881f00ca14dc0758071024e0e5c37580a50499049e032825104fd047607580d500e229345f880650abe322422680e5080609341a3895d29764eb2038c0650d821ac435d85b70b7e03ac29b80710bae09341bf8251023a130c37a827e823b01c408e806501d6093412885d705fa0dfc2c680490d820bac06083e512160f0c1fb8127053d01c6032853706da01c407580a59ab20352038c6b10d7616dc2df92b112e24e7c11a8b49047a1524261831903aa210a032c0eb00ca0294126811d1ab24ed402a80710b360a4208ec0eb01a9029603285b700920db411e820d274636d42df80eb0c2636544e7828480cb03ac5f89413052203ac02485b9007e2a442f280c106da166c028805502ce12ac1f286710b2a170420286ef0dc212b41588cc92a75012603281fb00ca03ac52684bf00920294495404980920f542994049897e019434280eb077652fc46785cf0b1a0944526805b064e093469585230092506412a828f0239173e1dd82910776173c2cd43bb897e0194075855f0775173e25f94bf01d6014402a8405880a0352299c5230806373a291c0eb0e5d127e1ea93c080cb01942df85b7093e0db417e868501d607a413a8db507ca56b421480d4899f246c4a2893e872f21b411e94ae83f703ac299419f833e0e5c291401789fa0ed41e181fb1b0e133c0e4841d096a0df466580168b471064279821e853f0a7c5c244778dee08ba1bac0eb0c461aac2d9842883530dd415f82b50351047633884b50e3652fc098811d298a11dc2c880d4823b047420984190471112e1d793b4866b0cd409842df8c660c82013ced31c4a3d7c7a38dc91eb9007600e80eb0e3a173c822960b0022009c010820b164a0b2600880eb064e21a2105d6011b69009e075960b003a009c639401d81d6582c00e820b09720df41eb96328417082c00e83ab079e58ca105c01101d6173c82291f4803b03ac2e7801d00c60ebc2d180110a4e02641f6416582ca33220c5c5630315006618a831b0b4a00443158257018608f438d820b05be0b240be85070032087422585a5124a19441ca89051cb20da40c5c18b2815112e2d2940d0a6e132c926844b1aca088c10b8e5c85930c5418d862b047a095c10585a50022030c1648251281a1b62164c5a506360fb41b4862b27f63482085ccf1165207ba038c0710215005e00b82c8813b005c04e40cb802e032a051c0170145030600b80c0816f005c05b447f802e11fa317c0170c5d05c600b8170851f005c1474231802e08c231dc01710b504e60388138821f005c0874635802e19721bac01706e918ce00b890c86e7005c1b9440980e21022224c0170891077600b81dc8c63005c969447180e211c2313c0171d650e5e03883968c43005cb0345ef802e17ba309c07110c5184600b89528c0f01c44534605802e4b822fdc017112d17ce00b88c8895701c42554251802e09420ffc01703fd123600b848c8bdb005c48440f380e203ca2f5c01711a5179600b87108baf005c2fd419f802e)) (q (ReplayFast.packedGroup 6 0x48c024806b005d048e0108b0d099e362c111812280d7034c3288021075a0da40fc806a81a701041ee80d307be004403e83290462003c1ca83ad029d034e1ee8021009249d428a896680d700840a4860d161a133c6c583f10446330c0f440098036002401080410092034c035812d21f20ea46ae85290142202c73e87b703a60044194838520a5074e1d68049025a008494086710016490c1ee83ff09ea43da035c01b07a601ac0698021079e02bc050805f029a3574294880b1d06064e3db83851caa02242d081932b7a027a0c9c453087604c422a8e7e829b01246c18e8506a6161c2c581d320b102be01083a9015d01ae06980210092179c6c183cf00d602be1ce858321dd01ae010804912ce179c8138e851b661d7c8f587650e6a47542f185590b0643bc39593e729a211b405784111cea34dc001806b029a064a069c00900423eac7d983a91aba018640391d500921c2c7d983a901420eb47d480610b163e042c380d283a70224ade809481a70224106822b27ce3dba030cfb30092511c1e9898d1ede35dc6b74009804201242c480610e163ecc2a683a903a60ea41da89371f5215ac1bb857b0f8a201c16791eb00121ea2030c0210092034c11180611b06179c1d48d5d100e392c8f5867f1cf6074e1d680a080c3034c110805d042e0084020839303a6158c1ee93112842018482c910f18f20ca417f81310022114c0394061872a16241da80210bce018434b862b2486495c12f84e90b8e51aa0e9c22100ba085c63c813105264174063827e81a7008406981231d0a0f7428a910e8247156409140d38bce0ea40698da480df01bc0fd83b104a63ecc14981310b36074c415425383f6179c1d880a1073e0f4c1e78583084a39ec8768223078107ee9fd91170bce07ec1cf858321e507ee1d880a083d316240f4911680df0ec400785fb01a9006e00d804927f64fe429883b10f2e349200dc0491f6a006c2c18049205243c4020931103f5006e02f8049075a43c488a80210752006c87d8fb5008240a40fd856304aa01bc1f794d123d6201c1ad81170ca24e52037cfb5026200dc2b1902921e2445401083a9079e0f4c8888e8702a201bc881825321261d6c29a406f87a63a1c8789029009e0d3c01085ff04b652d421b905b131a0344037425b8bfe158c1e783cb0792137c15785b50f9631ca12ac049205201041e78aef2222424c129910324ee0f2c22a41fb8092445401083a90aa619c4461896d100e47ac395846918e5006e0248fb5003607ec00d8583009240a488a802107523ed4878867f23d6201c1ad86511186158c7c99395022d07ee0249115205200841d483ad21e219fc8f5880706b61944461856303f31024639401b80920ed49fd8431003601247da81eb852604c200dc3b1008217bc2cd801b2a2107a62f383528237176c05e823b08060f6c044811a83b7002c38992be8117002c36388cf297e022a0dcc00b0ce105a600586c682ab10640d4410b80160124473405982aa3b3a013cf5f1da607ac777400b8c4a009c3338169066e12a44198027001605a4333827527f6042c02c41698016042c31286230732009c0b4806527f606de1f6809909a6181a0b4c00b02161894311839900ca009c9fd805986da36d41f64027a486005431186251fb610cc92b800b004e00f46da832912c9009e42980150c4618947ed843300b2002c0b4942101fe02e4284863b094e009a0b4c10b002a0fb2085c6230c4a06dc08586c300b2002c07f81ef270203fc0f7841908b505562c48060821706e43118625021605a41cc800b02a906e63118625021605a41cc830d08ad042e356805900161c4c29084a90c8203fc0858021026203dc0dc410b8d5a1c4c00580ff0a421904254805903b6042a0f1c45b08324e020edc28305020c3476981b98922129c549410b801603fc38986ad0a4219042548283050222c4769405982161c4c0dc80c30d22002c02c85f30832214c04f41b98c4a188c1cc816900e506de0b488528217042c061c2470185042e34486af001603fc08581b703de116c20c83df013d042e07f810a836f0bb41818b20834b1c24223419f81ea17820c1c0491bad059e33481e2829316942a740b98a5e02e209fc049179d049e024848a824b03ac572411d80923fd2089c0eb0a9503ee0248bdc8197012406540f380aa1882072c04906361c5c90640df809247d205dc0dd1fd902e629f80e480e31dfc76b406d93020c9c019404980e2012403680eb049a019405d85db0a3e1524732406d80e201242db85bf00ca02ec1c382af017200540368623097d01b6038806d009102ee038804901d601949da824d085201b638b8ea500e201b405cc0490b6e16fc27382fd00ca0054075837d2b9a011c1268611112a060c73293a32c4a23dc1a280bb155616b40a48b6280930194075804906fa067a038c0b900e1030622b84cd0a7a14246e28072817703ac1fd83fd091902e603280b90972005205cc5bf0b6e0dd42be40718092005403280eb075e067a036c4bf0029019607580d500ca03ac5f894130182005403684b5099a01cc284848324da13e45c180dd23664ae40db406d81d601cc075806517e2504c73282eb002a123c2d284cd0a120d0c07a82c30e920492032c06d03d21b0403280ff04ed01b603285bf04fe005403885b700da005407580d5090a) (q (ReplayFast.packedGroup 6 0x816007850880e7003c03941fb801e21ea0fcc00f17cd07b6007845683d3003c1ed41e7801e0b4a0f0c00f2501077e007946a83ab003c64041d3801e4d5a0dbc00f1005035600780d48357003c1b24197801e0d0a0c9c00f049906260078310830f003c563416f801e2ac20b6c00f17e9056e0078afc82a3003c5e9414f801e2fea0a6c00f040905260078af4828f003c5604139801e2a52096c00f17b104a60078196824b003c0c44123801e061a090c00f177d047e0078b108227003c58c410f801e2bea083c00f177104060078ad081fb003c5a840f1801e2bfa075c00f1869034e0078bfe8183003c5ed40b3801e321a056c3230555027604480cc81230bfca5a407d8a2e138c80340799f26090a036c61b04f207b200ec2331a91004608f815e801f091c03e80110e0e090403e800f00da01e4059947f003a03ac048945918e602b47154091a8fe0b2423f802080f3003c00881d500be018c00e807d07be03ac1208db50132117c2de80810dc60f8c2d4848100f101b6007801d00fa0f7c075824100da0044031805f076236d404c81d508be16f40db809d0b5211e403cc121108501b6007801d072a03ac120806d0bbe00441d883af03aa0244060856b1606000c0698fd71ee61f040d5807881a7177c036856b160603ac143852901563d02060c06d01d603047e5852922bd030603680eb0bbe2c0c2b68f75009a40f2048c00f075e0ec403680eb012238ec7278ea9071e3a72048c0eb001e0ec4910839500da177ca2583e7001e00440ea83af076200741ca82411ade203c3b3880d0f6603ac9108011048201b4055841b03c20d8ca328e3880fb214c6e580b310a60f7c38a83390b8601f4075824101220fa41f68113024a19940088107063a051ca61409181221c5419c807d01d6141406094b500120f9a060c50b00fa05b40f340918e2a0ce4057406d8122003c00e82471f66004403680af877a103c0ad8459159501b646d800b00d902b600e855b272e07fa048c0d3015e02b406080eb01e2003c1d891a701225162057c0d3015e0ed407583e7001e004407580c101a63aec88a801d00be0ec412091a701221394123945905420a5c0ea812081e3034c07580af076a0f9a069c2470022034c03e832681a7004403e8033048e2602060c5df015e034c01987ff0ab20304143826f01e248cc40b876728c603f47148e710eb23a8207ec28904de0a1c075807d01fa00a47848f3f0c024fec2b186f30c5103f60bc807d116d03c62ef80af01820a24137828701a600cc3ff80eb042e036c82380ad1de6421412380251731036e06d83f31d7a25ec73840db9936031c78440c181a600cc3ff8e850182085c82c80c7193632fa060c5592466030440b40d38ab208849198817050203063b39463000502be060803301b602bc06980c10066177c6d082811d0a360482c40af815e0304019824700fa03c46d0808107be22cc1ac40f18182036c01940af818200cc06980af01b70a0487c40d3818200cc07582812229030607580c12332368406d83d3016602b412380eb01a6445206dc0eb0182445406d82871ecd036e06080eb22fa46646d080fd015a308c1f683950bdd03062ef80c11b4202bc06d80fd015a03c41c2858b102e0d4c3b394631d4103f61eb82dc81e302bc6d0906f18460e5400885e481b702bc1238da10bbe0f4c05983df015a036c2c58e631b661d8c3db87590a3a1a5c6a440db848e177c1a98e8501a7077c59240af9b42177c05783cf07a6034c2c583531d0a0a1c71440d3815a41f47798e6302a200444f640af9b42177c057821701a502be2ac80d3070a205c3b39463015d034e82c82871de5030687c80c1050e3d3a060c0c1232a177c0be824701a63ab41a985870b1641dc4d095bc818303047a7824709da03ac1f480d380fa2e62060c28721f102be3a88f3e815b03ac492406f9f6644540268e8480d715040014043931a106c178402d81aa017c03583b1007e142402484f9005a01bc06c852f01fe04a422b804318f24ac4196821b047a0afc29e406f80d603541d8805f007e115401680d901e600fc02480ff006204a409c8043001619a411b832c80d700fc06a804900d614b42978563198e4ffc07f84f90202209409492df0dbe1b9c0bd8c790d9a18aa035c03f009201ac0059257295602b4057806f134203f406d82e50e0208242e8406f807e02b4057806b001601cc6af806e815f03fc0b7810e815b08f4035800b018101be266853d0a12371422b406b8a12108c01082c306850186098835d0a8224440e7845d132e1722001c0090006006c0308055052a01244c94061803643941b080608007002400d800f0012006c7d3872900d60d8402a859b052a04c473c8095082e0be400180f1060101ae00490e50036018605085e70092439a00dc04921ca439c1ca8fa70e5214a473c803d003626c411081630652432c0988fa328e609ec845401b8bce0e5400d81310ea21d8c2d5876080370e542948e790bce058c827838510261c8c615901e8013006c037800900d60f4c057806100824c44069406180d600841ca83ad00be0f3c0568fb31f5201846d640ad815a3a1473d8e830bce36b40c9880a815b36cc294875f21de05348f585df204e534439583ef0942125405640d38042010458684cf0a52445c149827d02622bbc848406b81a6) (ReplayFast.packedGroup 6 0xebc1ca844f00fe013c00d8c23050200cc63c8091850e3cfa027c0d1010202440278c9702c600cc140821a809f027402790ef050e3d2204ed027050e3b9203fc0d1011a025403f8091810245f410b822120de00cc6b782ff0ed60efc119861c80ff02546ad87af0f6e0244027918921de0e141108287051209bc03f907281234104813838504420a1c144826f201e01fe06d8032809f356c3d591d500760d340ec8c0f009e4f9ca9583ef0e3e08ac0fb8d6f20b20ad4102404780be0ebc1d88395008e025402480911faa3f847d98f790ae2013c04e807f170636d40ba83d71ffa0aac04f409d9faa488472183e7124a381c1548d6e81230124023809500be018c1d783b1072a024405583e707da027c04e841b118e35bc17f808924ba1354687823d09b62e0c5cd9051095207ea04ed2b90f06027447140ab81220124023805f00c60ebc1d88395015654743f381b081574884040844f1b6a02ac0018fd71f96098c1628f730b32201c027829d23d647547cc837927ce03841f7822b0326074428140ab8102113c1eb80ab0ad6512c4628551100e000401c91eb23aa0de41f7800f24d223f476080e9019e0432055cfe31eea012c48b8039119a115476640918092011c03183af0762123c1ca8565015604dc0be81b107ae02440ff82650706154448b8a1a83ff3f5c7e58fd91fa61a6c7c241b1a44207fc7e582631ee606c47e641ff83fe37e43d680390e4637d414741ff9db23b047668ecf0ade012a0bec395091e0ec41d78063008e01242b2805f015604dc910817d2a3a141c04f8db5020a34fc69e8b6b050637d41358ed882fb02041eb844f07860f246da81ff055e159c2bb857f090a20340cb87b3066a37e400186551fb104de04a841b07ce0fb427688c71ade0bfc04485a1047a1c3c25e81f9026d02ae04a809f015603fc0be87e727fa0d520bec3e707da1e0c2838090815748841368c7918560fb4403880d02fa47ac8ea87b3053e53449f383ef045609cc055429f9fc63f2c01a8e3a84db3dcc7bc8d3f18f20a82023c047075e0ec41ca85e7053e0124910951d07ce09b47f18fe90fce3b647bd84c51bf10a7e14f80490e150aa61158d66853f011c2f383af07620e5414f80491fc63dec15d8e45010236d400f82a9100e50242fa86510c5610c215dc3af008e179c0248fe31ef60ec414f82bb0f310a7e024826c808f0ebc1d88fd5008e0a7c7218fe105923de2023d4d9008e0b8a164c3951c0e0aee15487aa853f3ecc1d78fe107623f5402f83951ef201fc5c18db502ea0f641eb92211ffa0aac1af829f0f5505d67bc8fe119ae3f9c1c6888d0d660a7411582ff1f3e16f4070817480ff020403f8b6885630fbc0f642ab88ba110c76b84551fdd0aa61ca829e826746dc099828108364ae474542a19eea22d4717429fa3d61034a684295aaf6179c8ae94d1206d0a3e7ba8f7b1b5a3de2136ccdf1fad09ae766856f1d9d099624d88cb1da9098e162857e848f025400d822d852e155a113c0730c55006e1ca801b18461c2a039d3a300e6005c1234073848608b4024850b00e60f4c2b28226848f090c11681ed048608b40078073017e002c1e980490d2e0e5405781311362045c65f8039092501ce121822d0092091c1318073001e087407a820484c7090c11681ec848f090c116804903060da40f68215012601cc228861b25de065c1d585428487142c065925c845b35640c9422781020f640c98db5170605a4065925d03fe17543168127250a1f64132827e83ff14fc21783cc801b25b4006880680b7015414a4045808a0ec41e980d50806064a022c3b1008a4c4402d8635076219da045c1ff0116091c135927f046d042611f85a7031102d60848086814b08ac0c94087845a01d620c80a0804f10641304007800e002c9a0802701fe007c13640278d86002c282850b18e609b49688027014a090a013cb0903c60e2479d4007801612fc0058d95004e0f74005801708061b0c35f869700ea02d404391910066001c8d340b5a23e45948bb80078442001a043c3a518464d0c1a040759fa23fdc7ef83a50141001e1f7855923f2204440b91ed0ece001c8db40278d861afc0058226802f002c9a1807507ae141436186bf002e009c0438757016a0e4423d82279b2a0a3a05ac055002d021e1fb94a71a4d009e00b850b07ae0f3c28286c30d7e002c02a83af004e021c434809519f2089c11e8af700c602d2113c3d70d86005c35f800b0d6e1ab428283cf0a16009c04494b51a1e5734351864f047a046a043d4590f0652d4ae68c72804f0ebc0058d6f010e1a5c07f94ef28b2106c0134017879e142c1eb85050d5a1b0c35f84ed06c2002c9a180910f0627b411383b3091e070404882630a321fb43f787e10e9a0a5c18080172a16137416d429788320252113c0950832089a147c869049900b65d08020801f003c0164285801e11da052c00f0149078e00781e28237003c08d40a3801e028a0b8c00f02e10a0e007863a84fb003c22441dd801e077213dc00f0c4d027e007809e827b003c09e4279801e248a13ac00f0bd909ce00785d6812b003c04a426b801e174a134c00f0841098e0078c3a84bf003c2e5425d801e250212dc00f08450956007859084a7003c3e4424d801e0a12123c00f09e9090e00785688483003c2ae4237801e14f2118c00f1515)))) (q (q (ReplayFast.packedGroup 6 0x194400380ed002e129430d80db01c20adc0d788270fea038c11f81a701f249bc16681cd040a05c408187d106fa0f5c9b340e38396106442b80f081c3071420c814681b7332c90284bf06fa0812003c4a50c36001c07080e7039a1fdc3f887f90faa208c3d384650192107406d80e3047e59d40b940e38ca2038cb3a8ab70202193408c9205097e1044aac8aca81c703c40718ac481b7039c003865101d2036c328800701ce03a407081cd0fee1fe43d3967508320402074c23f02e60ef499181c681cf186c32880070c56012425280e7031208fc07484b92352169c17c40e9800e039c11f861b0ca218ac01484f901fe129407481c506e203e431c81af24de0b34410818f062a04ec1708789054a093c102817105ca57347ff40e9840a05c400d95ba81cf0384252861b03961fdc3f887d510461194064841d0832051c10281712aa6001c20c80f10c36194431580290972039c95c884681cf1944003862b0972101a071d2050c9a046425f95590889038600384fb047e036e20c80f0800f005c00384ef019e034206cc4190271034609c8419034d033e1029307019d001e30d84a50e1219440448467000e0d7401480ff024e060a044c1710092073404484d6800f05c410284a50e12119c1ae801b01a2001c7ad40d181fe007c0104017894a1c2430d8651029603dc0e084fd03fa03fc01484670fde18ac1ae874d02e2005c00d8f5a802f005c0e080490a0a0f9c0468159025e033e0b58419021d032615b81ae818f042c18d89ec81870ed406440b980e64f8a058c3c31ae21a9c282946702822254a2140ab89fa027a054c07308050276a1b859a812320ec0d692d6811712d441d962b06fa06b420e81610801022618d80fb0a160474341807326520f8a040c5e70bc6196a037c00f0832103403782b5048901be00d800f08320dc492b92430ce2002c0d4894d0e36017c03180490a26095c061818b00de129c0408d691abe0c54968833f045a1b6c2054043856a05b2011c05f00c6003c0e981f90e361ef400d9257248606e4338804700920e5428982570186062c0ef802300de02046b48d5f047a08c47d1822d041a2a841eb80428103026406f406f80161c6c00d804901b2095c07f818b02ca357c3048fa280cb003c00d804900ca0214213807d010201ba042c3ad00360194007804904fe01f4054806f0bce027c21a843e80df3b5c145900480cb145c007403985fe4bbc0d5400f872a0194001803917261eb4391800f0262012403791150a6a045c1498431004a40a41ad86510c5501be1ca8049010a022403780028113021401c800f02620a340448033018e32fa044c08500720e54007801b000656a42cf408580ca02062f3809e8073000c0078131007201247da8f6f00963eca03fc27f022251d2007c0650092027c3858065013e003c0018049072a4fbc11085e7236231e46c1400f807e01940018049072a3ed45c987ad0e4601fc88a902906b6194457780ff0c564e8c90881e9001d01fe1ca8065003601247da802100062e4c3d687232052361488a4065803601ac0018021087a0d74024839527fe440c6888fad27fe000c07f817b009a39fa027c205057e08da023c189056a049200dc3b10036011c02483e6808f006c02383af07620e54027804900ca308c3c1873f05fe022438780ff0711019600183b10036011c1d783ed00ca334c0588e8b223637248924065a4420e5404a81330ebe47ac1588294809f013c00d83b1257201241f6404f8036011c1ca804f00ca308c024807b931a0a1c10e4065809e011c00d83b100060124265809500ca09bc04240658762006c1f6800300c60ebc032924b03da08b469e835080cb093c1d89221008e006c61791b70ebe47ac04a8063075e123c1ca856503da0fbc69e80b9089655ec25e81930bce17a425d848704be16c40d5404f8762006c1d782ff011251cc9c7827f1a1e0194254870f03b9006e0278081072a0ec41d780470036017c22780631b6a10e403d807f07ae0f642a980910256022c318809d00060b14055824704f6403432885810186201c40c91d519de0a1c77e80cf1e6902ae0408351199d027604083d9072a00ec04e8517050e09bc0558351044d02ae13d8cef0ca2241476e409d8076308c804847510b1022e09583d900e60f5c1ca818103264ed40458003129e04c40e78c23052630fc0a28651044d022e247808a8123006c0278081075e011c02f844f00c636d421c807b00fe0efc03980e90c3a027400180ab032608cc04840ab8102018c02f844f01d202b430e80e3047a0d1c281827b07860fec25a89fa813b0f641ca8d5b0f5a045c13f8723044e19446ae409183264ed400180af096a039c18f407f810236d41eb818511a2074403f80e904ed01fe0408db50256064c9da899f047501ee02780811b6a01cc03183af02f22bbc8d9862b1abe064c9da800e809f01ec380817b009d01ee00d8047009e0f841d7839500f6000c4a78131007622ec1998293051a46c42f38651249610c203dc063075e0ec403f85170712492c0b386c3067605fc1c9849926fa12d4333802300f60c941a2850d0ede210ca7c883680ff0a1c79b8ee308c63cd2027c0492a39006e0248047075e0ec41ca801b2a3a1f9c0278d5b0f5602748f5807f050e36f203fcf4f0cfe3d22027c0910005006e1d8804700be) (ReplayFast.packedGroup 6 0x1c6c336892529761be2029c04905e60cbc07992ee80270144020808b008a0d14034871b005e014c1f5801324ae19cc02b86411205015e0248c63069611ac1378223085a42fc1d090ae8027199c587808300261d52029c05100d21c6c01780490cda52fc2fe85650c7a18fc93d805706c1014602080690e3601e2020c045068a01a402d871b005e0124020940b0c0a160c2c6836d06a218f402980510c0608f447c82d7065e09fa02dc0b700b601141a280690e3600bc1f580b106da2c3a05bc045005e01242c683808163199ca5d868d18c5016e022834500d21c6c01788cf0bfa19b449e863d04fe0b5c49d8360808b00bc05880b7008a016c1b040b781622a440348277007a19c49218601016e064c2fb83510a6e099a05bc71b00da32c429b86f48163012401780b110d20ea427040b180921e0c034802f06da343c058803f01e614dc29381b6816309dc148820f095101a60178413082a04a2017c27d005e01a40c982b9016a012453e80b7022e030ca5780b081873f1c86c80bf850e07ba05bc0490b722a440ab8251167e1cfa034cd5f00920ae405a871b054e094429b807d2962045a017c27d0142012405b800b00d2490c06a820b005e0ed404f83c5136e02fc20c862e817f012411e871b1ade2214264821480d309f405b800b00d24fec06f80d4816f09f405080490ce201a405b85e504fe0a44a5180bf0bce249205bc27d0ce201a405b8049016a02fe2f2807c816f1c6c11e893d297e012408589a7017e1e2c05b40bf84e606d406a40b79096263203ec07d1f6a07ac88c40b19ab20352044c089005102a610b826f050e3ba204fc3c301a902460488271050e3e72048cf0704de3b52045cc790e02357c9d18aa501ba18ac8d94069803601a2036c06d062a0264269808b0e36024492b809f020a0ba465895411099027e01e8142812301b400d858c811701b4045831501321c82045c08b00da01942c6408b80da0c5c315406d811604ec15386dd05ce058c045823d02760a9c36e82e7187a357c0368d090521022e380823d01320a44045871b0692066c0ce854502ae5502045c06d0c560a42044c419002d01b638b83170d120124364806d00e702fc908406d8d120c5c26980b6805300a4078809500da04e41898017011e01cc04f820502e20224087808b03be261c3f7874d03c6057a045c3c306fa34f49b3842b1705022604a809f005203c40368139002e05c404487030626023c4568d9327b209e44a681e08113005c04a802901e201b409c8205011e064c08092dd22de043a036c073005203c404a806d03260404184927f040a05c40ef81e10bb60c2a036c02901e201b438d80890cfa0a9c0c34089813e00a4078861f012a0c3c00b81cb00e64dec0ef84a3129a0282039c02901e213ec04f4029840a05c4014813901520902014c09500da042c175800b02e201cc08780170296023c3548ca702021d2c18b879101fe04f412e818726ee00a2036c09f000e056a00bc3210112022c0b980b1002e05ac03681a7031208140b880c9047e042c175939d24fe1e9424785010f3a0244061962a8193012434b84f722de14343dd408b81160be2058c01702d601b427981a6811701b40d381c1002e05ac27981890e1a04bc190808b11421fbc3a69654811705c40c48501094a25340df4017811608fc343804900da069c190801703b606fa045c2f900da069c18681c10312169c102817107860c8422d80ff0c3e054c12c80910a01020622d880480e71414024820526e202c2036c06d047a0224036871b02e201cc05c823f054e020413a406d82e201cc05c82f9047e0c3c036817280e702240c4870d02d601cc11f801f0016042c389813f05d60c6c1668173107e481c6f981c480e7022c34b8072811705ac190820509e219ec044817103121c3430f95e3106a1e7404581c70a02107c6dd818d251102260df80070641020627d832080db064c036832080e7042417c406d831213ec93f820502e2573428040078c361944003806d019201cc20e84350112020406784190291033e30d806d019201cc20e8651000e10d40448081039618dc0d28d39083213bc06780f0810302040e3408984e2007c47940818c6e129432f88270fea1f743c28473019e063c69c823e80e703242528709010201cc0e580e3083214646b184ef021d01ce036861b038e01cc5bc817280e701b40e380810192194425c800701da1294384861b00e64f3c41387dd0f0a05ac9d1862b0a0e0572039c65100e50206064865100da12e402484a50c361fc43f68823011210640e386370f9e007c315823f235237f404040898192194403684b9000e129430d81490f9e01ce00f862b10fd01b600b80d100da0224102817106fa01cc9b3408980da032404480cb07164842044c06d0192107406c80db0832022426080ce81b7007c2528101098e13bc06740d981ca02240e58419021e061c27794f126761fda044c651059a05ac09a84ef0d0213443f087ed01121fda064c01701a101b600b806d01b208140b8837d0386186c252806d01c61fc441180c92c4a0382036c0db0ca218ac00380ed047e039c3f7881d00da08140b880170386069a036c1892a9605ac036861481cf08fc27d8017034e062406d841d0ca218ac00380ed094a0fd40c6820502e2070caa5816b00da4a24971861481b7)) (q (ReplayFast.packedGroup 6 0x2424483b9022e008c77e8edd015200ec64840098006003c02a808905860d1c1a2828704de01241ca800900f60fac03440558006003c28b804b050e09bc00d8395164a07941dc80231dfa3c1476e86591209012e001801b0ce2012c63c803f248606e492b800f04de012402f801d0e3625341a28cb1047a02ec58d8007011206b415a822d008a03fc18a80190df611f40fa9048803b017c01f8193064e0c7c1008b83019a0074335404b8006006c3389243001e0a1c1378049072a018c025805500da32c411e848919de045c77e80a9184501560c985f7007b0d4401e404b8006006c0dc8651001e0a1c1378049072a002403d8069295e0b5438d834507f1010e007828704de01241ca80850432045c01185291c2d00de8548e6d1b3a405a004cc231c3a3cfc6ce8ee28007002454880490086009409880030a6a00dc146803300964072021c58d0013027400480490086009439f813100aa0252021c04901260db402b805b068e08f4030807b00b2010c29b8619050e1f9403b939729ba15cc3b98d0c80c30d141a383eb041a0824392926b1a11016604980570a6e01644cc87e480b714dc0178b2500b3000c9258c2300c237ba02bc36d0a6e012428b807d0262000c03f829300ce3a2488b804d0bf203d41294055851a46c2004c009281a145a029c003050209bc84b4043800601ac6f74025850202fa011c6e5197d004600780550326021c057400b804a009c00d8419001632c40118025004e1064207800b0036003c0448cb10085002e20c80250016009c04781bd047a001c044800f014e031439c873b0e9a1fcc029831309fe00441fa4053814202ca012c00b03ce064c01380630296006c007805524860e6c338808f0832014c012939d0e7a1e940ca874f01563252012c193009208dc05e8403276a58748e483c5075a13241f6400b804e006c0058025001e19c402a40518016052c75840258016009c047814b00ca022c01f91d70321002e0058027001e0154012804900a21b0c4af805724ba0fa202bc14b011203bc07f821c804b01440128697004e0e54024814b0132134c63c844f020a003c04480ef0586045c054805900e101460288027003601240a5805700521c04186803319f2179c08a405782961c0426c40518016009c00d80490f0621a4028805705fe096a02bc00b00921e0c00d886900a231cc1be825a80a308146a282fe806b08f40034027882a01d2003c19300ae009c0038317006a02d4058403580e6009c02b806d062a0b1c17584d700a2025c1ca870309f603d404d84a70c3e067c49380ff02621fc49bd8467056a1e1c33c80350036389201ac035009a1eac14c878101ad0146028865100260bec5aa40578146064c02d80510d2e357c05b84ff0172253404b80570a1a030418980890036129c8a240c196ae364c5ac40b980a219440098b55082a098205bc11f08320a6a02dc0a30326001c058805b016b106412540a38326009e01380738146005a013c027000e01cc058c6510182002c04a8013003619c2039c0070ca2012401380730e1a02c400980b502d2031c5aa84ed095e0af205ac0070ca2004c5ae40b18162006c0dc40b1929a009c5eb849d003632c401082b51775009e039802700a21944009801b0ce2183ca968096804f009c04a80510ca2004c4a6801b19620544083849d056a0082039c30508320482003c0730832001c09640a3883205ba003c007014312c4161808181420082039c1d700a2092c04b8123094a01cc12482c101020a6c20984c7042213bc05c82ac81031294a28407384c2012405189a7062e01cc14d830d0101028e18282f5278e4e8c14d40518146075c13080b10246169c34b80490c2e0144a9040b18962005a051c0a3083202c2003c007012d02c60b782c3012a0c3c44d80968147106409640a18036027e25f80938ca2004c126408d849a00be0178192810f046c1514083802e12740a6407996be2a6a033c04901260874145898c80b70c5c0854057a7ba35bcb1340518036014202ac0550325014e183805280ab00bc057811b158500f60aa81f8805f014411e80130ca2015c024803d005e16742bc8269004101160228f9a805f00f402b8049005e000c1d38d82805f00f402b802f0026196432b940d00b500f62c68051002601e401e806700aa4ed406a40798092190c434406980923c2c76282231c2d016e0248cdd2009015e11e80a1083208bc050840d0426356405e8057060e0c241778199010e0b4412182030a21015e0508057045e004c3288913257a10341098d5903e61e8440e877504524b7402d821f276e021a02bc0b5050a015c112805b802619444898acf0f4a1fd402d8069019607a406a406980920234009865112262b3c3d287f500b60fa4a9e80690142027c2d180a280d3028400984190fee08e202dc01309da142ca9e87f70bd5015e06a8285016a356420192dd048601d410f86a90331014e18980ea80a350740094045809242fc1118e6e808301248558e6d04463e62017c0490745004e022802f0092004c020858d281a0e8a020c013091e19c403440138026064c0228069009201442c6836d008208d49c7805304fe12a40108b4304e221947cd40538026011403494af0572528a028c251008901060098193005e35640db4013805e010404580510026014c02484cb00d2) (q (ReplayFast.packedGroup 5 0x438d87bd0032020c0238020800f000c00e8003001e001400380030036000400b82b5006a004c00485a7002a4e8c005830d01de001400380490022009418b89a100620dba00cccb1000900560028003003600040d98cb10375004e0028001002e0ad4001849d00260dc44a6820680270014001801b00024e5c65883d080170014001801b0002068c65881a08007027c003801500250006013801b002a00040138019011100060028419000e002c00080270036000c9d180b31962034a00ec01b0029006615a800e8003009c00c800100360032001c00501fa32c408940018032009c014801b001e0ad4000800303aa4e5c0e94003800a2534658849d029d00061ca80030056146c2b6880723aa07c4a958001003a24141d680228033001400380270036169c044800900de32c46aa400d801a00a2004c0490031001e14b800700120bdc00ac089001b12c44434009800e0a5c12680050112253465881c90aae1274040400780360932002c005002a001c0168009005e003c1de8269001a00cc00f805106f500ce2e28c36805f2c9445c402d805e2c940164007800a005433881b9248602340048007001e07e401b8033001b169c187800c800f029442281570c02001c0318322800b006c002403780f20afc3bd403380660afc5f5403395aa0acc56240078be2001a018c22b0411000e0018f768057000c7fb402580063b4a011c0031fa100760018fdc8033000c7fc401180063f02006c0031f8d0026007801b0326018c00881b924860c7c100803c800b093400d802e8007000c0078009004a0a0402e828900360124910803300321c04045801f032608ac002862b0006003c00480250032058c140805d04de01241ca800d00a6227c6114005872a23748198005224d0066001800f00120094140805d04de0a2400d8049072a0cc400e802b268e006200ec05d00920e5474d8431009a449a00cc053009a39aa006c01b0ce2490c02f803f06ce03343008d5f0be2064a004c003001e006c0248009075a003463c85850032022416181972c5631cc01c40198036495c0dc92430ce20074018871b031500360048003003202141d6800f050e09bc00d8049008605dc925821907a6024408b80231e0a3bfc7818f010ab2196421d800c8033002400180850ac6006c0dc8d210006006c0049243075a003c12a804e8013002463c803f0096000c007826f0036012401d808905864d1c287803703ca0114020842d003201bc0e94019807e4e5c05691c7134211bc00c9018806f003c1378395184600da01dcac315de13e405640098006003c28b804b050e09bc024839500c6015411e80890586) (ReplayFast.packedGroup 0 0x4001801b000e00140068128800b001400380030036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34858 : (runProg 6 (evenMask 217) (s34858,get4 s34858 0) p34858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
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
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h68 h76 h84 h86 h88 h90 h102 h104 h106 h112 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3771,(R Z7289 u82 82),(R u1 Z3 1)⟩,⟨Z1048,Z4766,Z1048,Z1048⟩,⟨(R Z2025 u104 104),Z5653,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),Z6688,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4048,Z7485,(R u65 Z227 65)⟩,⟨(R u26 Z1299 26),Z4897,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2230,Z5860,Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R Z6977 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4306 u86 86),(R Z7674 u92 92),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1511 26),(R Z5056 u76 76),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2367,(R Z6192 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3266 63),Z7099,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z718,Z4572,Z7775,Z718⟩,⟨Z1798,(R Z5372 u86 86),Z1798,Z1798⟩,⟨(R Z2671 u20 20),Z6442,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3553,(R (R Z7190 u82 82) u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R (R Z7334 u83 83) u92 92),(R u65 Z27 65)⟩,⟨Z1094,Z4803,Z1094,Z1094⟩,⟨Z2095,Z5726,Z2095,Z2095⟩,⟨Z2986,Z6893,Z2986,Z2986⟩⟩,⟨⟨(R u102 Z291 102),(R Z4098 u76 76),Z7584,(R u102 Z291 102)⟩,⟨Z1356,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1356,Z1356⟩,⟨Z2252,Z6058,Z2252,Z2252⟩,⟨Z3199,(R Z6998 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R Z587 u4 4),Z4358,Z7693,(R Z587 u4 4)⟩,⟨(R Z1549 u90 90),(R Z5131 u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2515 49),(R Z6230 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z7117 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),(R Z4653 u106 106),Z7839,(R u79 Z745 79)⟩,⟨Z1826,(R (R Z5401 u86 86) u106 106),Z1826,Z1826⟩,⟨(R u113 Z2745 113),(R Z6488 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R Z7225 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R (R Z7395 u83 83) u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4844,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2140,Z5766,Z2140,Z2140⟩,⟨(R u127 Z3050 127),(R Z6913 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,Z4144,Z7626,Z353⟩,⟨(R u26 Z1407 26),(R Z4988 u76 76),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2295,(R Z6108 u83 83),Z2295,Z2295⟩,⟨Z3221,(R (R Z7037 u82 82) u83 83),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z657 79),Z4470,Z7721,(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),Z5169,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2535 113),(R (R Z6282 u83 83) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,Z7135,Z3420,Z3420⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4706,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1896 u38 38),(R Z5457 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2801 u86 86),Z6566,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3651,(R Z7243 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4006,Z7435,(R u84 (R u68 Z179 68) 84)⟩,⟨Z1280,(R Z4876 u106 106),Z1280,Z1280⟩,⟨Z2156,Z5825,Z2156,Z2156⟩,⟨Z3095,Z6942,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z446 65),(R Z4262 u86 86),(R Z7647 u92 92),(R u65 Z446 65)⟩,⟨Z1494,(R (R Z5029 u76 76) u106 106),Z1494,Z1494⟩,⟨Z2339,Z6152,Z2339,Z2339⟩,⟨(R u127 Z3250 127),(R Z7057 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z697,Z4512,Z7740,Z697⟩,⟨(R Z1734 u38 38),(R Z5342 u86 86),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2573 113),(R Z6338 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,Z7166,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4744 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1970 102),Z5598,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2860,Z6625,Z2860,Z2860⟩,⟨Z3733,(R (R Z7262 u82 82) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R (R Z7295 u83 83) u92 92),(R u1 Z8 1)⟩,⟨(R Z1070 u86 86),(R Z4787 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5662,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u113 Z2956 113),(R Z6702 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4060 u76 76) u86 86),(R Z7567 u92 92),(R u65 Z239 65)⟩,⟨(R u26 Z1303 26),(R (R Z4905 u76 76) u86 86),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2238,(R Z5942 u116 116),Z2238,Z2238⟩,⟨(R u127 Z3154 127),(R Z6981 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4318,(R (R Z7679 u92 92) u116 116),(R u15 Z518 15)⟩,⟨Z1515,(R Z5080 u86 86),Z1515,Z1515⟩,⟨Z2384,(R Z6202 u82 82),Z2384,Z2384⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7104 u116 116),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z722,(R Z4621 u106 106),(R Z7794 u116 116),Z722⟩,⟨Z1810,(R Z5377 u86 86),Z1810,Z1810⟩,⟨(R u49 Z2706 49),(R Z6450 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3572,(R Z7196 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R (R Z7341 u83 83) u92 92),(R u65 Z31 65)⟩,⟨(R Z1100 u24 24),Z4811,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2109,(R Z5732 u106 106),Z2109,Z2109⟩,⟨(R Z3013 u90 90),(R Z6898 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4112 u76 76),(R Z7594 u116 116),(R u15 Z309 15)⟩,⟨Z1383,(R (R Z4950 u76 76) u86 86),Z1383,Z1383⟩,⟨Z2257,Z6072,Z2257,Z2257⟩,⟨Z3203,Z7007,Z3203,Z3203⟩⟩,⟨⟨(R Z591 u4 4),Z4368,Z7699,(R Z591 u4 4)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5141 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2522 49),(R Z6242 u83 83),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3325,Z7122,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),(R Z4664 u106 106),Z7848,(R u79 Z749 79)⟩,⟨(R u40 Z1835 40),(R Z5406 u86 86),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2774 u38 38),Z6520,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3620,(R (R Z7229 u82 82) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,(R Z3974 u76 76),Z7421,Z88⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4852 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2144,(R Z5772 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3061 127),(R Z6917 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4160,Z7632,(R u88 (R u68 Z385 68) 88)⟩,⟨Z1452,(R Z5002 u76 76),Z1452,Z1452⟩,⟨Z2312,Z6120,Z2312,Z2312⟩,⟨Z3225,(R Z7042 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z669,Z4484,Z7725,Z669⟩,⟨(R Z1655 u92 92),(R Z5176 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2540 113),(R Z6292 u83 83),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R Z7142 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z766 15),Z4726,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),(R Z5488 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2826 63),Z6584,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3668,(R Z7247 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,Z4018,(R Z7441 u116 116),Z194⟩,⟨(R Z1286 u90 90),Z4882,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2189,Z5831,Z2189,Z2189⟩,⟨Z3109,(R Z6959 u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z452 65),(R Z4274 u86 86),(R Z7651 u92 92),(R u65 Z452 65)⟩,⟨Z1499,(R Z5034 u76 76),Z1499,Z1499⟩,⟨Z2345,Z6164,Z2345,Z2345⟩,⟨(R u127 Z3254 127),Z7069,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z705,(R Z4526 u106 106),Z7747,Z705⟩,⟨(R u102 Z1750 102),(R Z5352 u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2595 49),Z6348,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,(R Z7171 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z935,(R Z4749 u76 76),Z935,Z935⟩,⟨(R (R u102 Z1974 102) u104 104),Z5606,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u40 Z2873 40),Z6660,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3745,(R Z7270 u82 82),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R Z7305 u83 83),(R u65 Z19 65)⟩,⟨Z1075,(R (R Z4792 u86 86) u106 106),Z1075,Z1075⟩,⟨(R u40 Z2040 40),(R Z5688 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2968,Z6712,Z2968,Z2968⟩⟩,⟨⟨(R Z269 u38 38),(R Z4072 u76 76),(R (R Z7575 u92 92) u116 116),(R Z269 u38 38)⟩,⟨(R u26 Z1307 26),(R (R Z4914 u76 76) u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u48 Z2243 48),(R Z6036 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3165 127),Z6986,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4338,(R Z7683 u92 92),(R u79 Z550 79)⟩,⟨(R u26 Z1519 26),Z5099,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6214 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7108 u92 92),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4632,(R Z7809 u116 116),(R u15 Z728 15)⟩,⟨Z1815,(R (R Z5390 u86 86) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2727 113),(R Z6460 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,(R Z7200 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R Z7351 u83 83),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),(R Z4831 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5737 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6902 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4120 u76 76),Z7604,(R u79 Z334 79)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z4963 u76 76),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u48 Z2261 48),Z6088,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3212,(R Z7028 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z630 15),Z4430,Z7704,(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5149,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6252 u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,Z7126,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),Z4676,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1859 68),(R Z5415 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2779 u38 38),Z6528,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3637,(R (R Z7234 u82 82) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3986 u86 86),(R Z7425 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u26 Z1236 26),Z4857,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2148,Z5780,Z2148,Z2148⟩,⟨Z3071,(R Z6930 u83 83),Z3071,Z3071⟩⟩,⟨⟨Z406,Z4170,(R Z7637 u92 92),Z406⟩,⟨Z1470,(R Z5009 u76 76),Z1470,Z1470⟩,⟨(R Z2318 u47 47),Z6128,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3229,(R Z7047 u82 82),Z3229,Z3229⟩⟩,⟨⟨Z689,Z4492,Z7729,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5190,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6304 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,Z7151,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z787 79),(R Z4733 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1956 102),(R Z5493 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2841 127),Z6597,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3703,(R Z7252 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4028,Z7451,(R u1 Z206 1)⟩,⟨(R u26 Z1291 26),(R Z4887 u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2211 u47 47),(R Z5840 u106 106),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6968 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z472,(R (R Z4286 u86 86) u106 106),(R Z7658 u92 92),Z472⟩,⟨Z1503,(R (R Z5039 u76 76) u106 106),Z1503,Z1503⟩,⟨(R u48 Z2351 48),(R (R Z6172 u82 82) u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3258 127),Z7078,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z710,Z4546,Z7758,Z710⟩,⟨Z1782,(R Z5360 u86 86),Z1782,Z1782⟩,⟨(R u49 Z2610 49),Z6408,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,(R (R Z7177 u82 82) u83 83),Z3521,Z3521⟩⟩,⟨⟨(R Z941 u20 20),Z4755,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1978 40),Z5615,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2912,Z6672,Z2912,Z2912⟩,⟨Z3760,(R Z7281 u82 82),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7330 u83 83),(R u65 Z23 65)⟩,⟨Z1084,(R Z4797 u86 86),Z1084,Z1084⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5714,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2979,(R Z6889 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R Z273 u38 38),(R Z4082 u76 76),Z7579,(R Z273 u38 38)⟩,⟨(R u26 Z1313 26),(R (R Z4939 u76 76) u86 86),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u48 Z2247 48),Z6050,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,Z6990,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z557 79),Z4346,(R Z7687 u92 92),(R u79 Z557 79)⟩,⟨Z1536,Z5124,Z1536,Z1536⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6222 u82 82) u116 116),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3295 127),(R Z7113 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4644,(R Z7815 u116 116),(R (R u15 Z741 15) u47 47)⟩,⟨Z1820,(R Z5396 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2738 113),(R Z6476 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R Z7217 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R Z7360 u83 83),(R u1 Z44 1)⟩,⟨Z1171,Z4836,Z1171,Z1171⟩,⟨Z2135,(R Z5761 u106 106),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z6907 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4132,Z7622,(R u79 Z343 79)⟩,⟨Z1400,(R Z4981 u76 76),Z1400,Z1400⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6100,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3216,Z7033,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),Z4458,(R Z7709 u116 116),(R u79 Z646 79)⟩,⟨Z1606,Z5155,Z1606,Z1606⟩,⟨(R u113 Z2531 113),(R Z6264 u83 83),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,Z7131,Z3393,Z3393⟩⟩,⟨⟨Z758,Z4698,Z758,Z758⟩,⟨Z1886,Z5440,Z1886,Z1886⟩,⟨Z2790,Z6552,Z2790,Z2790⟩,⟨Z3644,(R Z7238 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R (R Z7431 u92 92) u116 116),(R u65 Z129 65)⟩,⟨Z1261,Z4863,Z1261,Z1261⟩,⟨Z2152,(R Z5818 u106 106),Z2152,Z2152⟩,⟨Z3091,Z6936,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z434 65),Z4184,(R Z7641 u92 92),(R u65 Z434 65)⟩,⟨Z1480,(R (R Z5014 u76 76) u106 106),Z1480,Z1480⟩,⟨Z2328,Z6140,Z2328,Z2328⟩,⟨(R u63 Z3237 63),(R Z7051 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z693,Z4504,Z7736,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5322 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),Z6320,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3464,Z7162,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4739 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1960 102),Z5506,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2850 127),Z6612,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3718,(R Z7256 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4040,Z7479,(R u1 Z213 1)⟩,⟨(R u26 Z1295 26),Z4892,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2219,(R Z5845 u106 106),Z2219,Z2219⟩,⟨(R u63 Z3125 63),(R Z6972 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z481,(R Z4294 u86 86),(R (R Z7664 u92 92) u116 116),Z481⟩,⟨(R u26 Z1507 26),(R Z5046 u76 76),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2358,(R Z6184 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3262 127),(R Z7095 u92 92),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z714,(R Z4564 u106 106),Z7762,Z714⟩,⟨Z1788,(R (R Z5366 u86 86) u106 106),Z1788,Z1788⟩,⟨Z2664,Z6434,Z2664,Z2664⟩,⟨Z3538,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3538,Z3538⟩⟩,⟨⟨Z1027,(R Z4761 u106 106),Z1027,Z1027⟩,⟨Z2016,(R Z5635 u106 106),Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z6682,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3764,(R Z7285 u82 82),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R (R Z7290 u82 82) u116 116),(R u1 Z4 1)⟩,⟨Z1063,Z4767,Z1063,Z1063⟩,⟨(R Z2027 u104 104),(R Z5656 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6692 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4050 u76 76),(R Z7486 u116 116),(R u65 Z232 65)⟩,⟨(R u26 Z1300 26),Z4901,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2235,Z5862,Z2235,Z2235⟩,⟨(R u127 Z3151 127),(R Z6978 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4308 u86 86),(R Z7676 u92 92),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1512 26),(R Z5076 u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2373 u38 38),(R Z6194 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7101,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z719,Z4578,Z7786,Z719⟩,⟨Z1799,(R Z5374 u86 86),Z1799,Z1799⟩,⟨(R Z2672 u20 20),Z6444,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3563,(R Z7191 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R (R Z7338 u83 83) u92 92),(R u65 Z28 65)⟩,⟨Z1095,(R Z4806 u106 106),Z1095,Z1095⟩,⟨Z2105,Z5729,Z2105,Z2105⟩,⟨Z2992,Z6895,Z2992,Z2992⟩⟩,⟨⟨(R Z294 u86 86),(R Z4100 u76 76),(R Z7585 u116 116),(R Z294 u86 86)⟩,⟨Z1363,(R (R Z4946 u76 76) u86 86),Z1363,Z1363⟩,⟨(R u48 Z2253 48),Z6060,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3200,Z6999,Z3200,Z3200⟩⟩,⟨⟨Z588,Z4360,(R Z7694 u116 116),Z588⟩,⟨(R Z1550 u86 86),Z5135,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2518 49),(R Z6232 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z7118,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z746 79),(R Z4654 u106 106),(R Z7843 u116 116),(R u79 Z746 79)⟩,⟨(R u40 Z1829 40),(R (R Z5402 u86 86) u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2750,(R Z6490 u92 92),Z2750,Z2750⟩,⟨Z3616,(R Z7226 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R Z7411 u92 92),(R u65 Z66 65)⟩,⟨(R u88 Z1218 88),Z4848,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2141,(R Z5768 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3051 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u40 Z357 40),Z4146,Z7629,(R u40 Z357 40)⟩,⟨(R u26 Z1410 26),(R Z4989 u76 76),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2300,Z6110,Z2300,Z2300⟩,⟨Z3222,(R Z7038 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),Z4474,Z7722,(R u79 Z658 79)⟩,⟨(R Z1631 u24 24),(R Z5172 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2536 113),(R Z6286 u83 83),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3432,Z7136,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),Z4708,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1899 102),(R Z5466 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2806,Z6568,Z2806,Z2806⟩,⟨Z3661,(R Z7244 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4008,Z7436,(R u84 (R u68 Z183 68) 84)⟩,⟨(R Z1282 u90 90),Z4878,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2157,Z5826,Z2157,Z2157⟩,⟨Z3096,(R Z6943 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z447 65),(R Z4264 u86 86),(R Z7648 u92 92),(R u65 Z447 65)⟩,⟨Z1495,(R Z5030 u76 76),Z1495,Z1495⟩,⟨Z2342,Z6156,Z2342,Z2342⟩,⟨(R u127 Z3251 127),(R Z7058 u83 83),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z702,Z4514,Z7742,Z702⟩,⟨(R Z1735 u38 38),(R (R Z5345 u86 86) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2575 113),(R Z6340 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,(R Z7167 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4745 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5600,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u40 Z2862 40),Z6628,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3735,(R Z7263 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R Z7296 u83 83),(R u1 Z9 1)⟩,⟨(R Z1071 u86 86),(R Z4788 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z2036 40),(R Z5665 u106 106),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2958 113),(R Z6704 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R Z4062 u76 76),(R Z7568 u92 92),Z244⟩,⟨(R u26 Z1304 26),(R Z4908 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2240,Z6030,Z2240,Z2240⟩,⟨(R u127 Z3162 127),Z6982,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4320,(R Z7680 u92 92),(R u15 Z519 15)⟩,⟨Z1516,(R (R Z5081 u86 86) u106 106),Z1516,Z1516⟩,⟨(R u102 Z2394 102),(R Z6204 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3271 63),Z7105,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z723,(R Z4622 u106 106),Z7803,Z723⟩,⟨Z1812,(R Z5379 u86 86),Z1812,Z1812⟩,⟨(R u49 Z2707 49),(R Z6452 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3574,(R Z7197 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7343 u83 83),(R u65 Z32 65)⟩,⟨Z1129,Z4812,Z1129,Z1129⟩,⟨Z2122,(R Z5733 u106 106),Z2122,Z2122⟩,⟨(R (R Z3014 u90 90) u106 106),Z6899,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4114 u76 76),Z7595,(R u15 Z315 15)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z4951 u76 76) u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2258,Z6080,Z2258,Z2258⟩,⟨Z3208,Z7010,Z3208,Z3208⟩⟩,⟨⟨Z618,Z4422,Z7700,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5145,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6244 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z7123,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z750 79),(R Z4668 u106 106),(R Z7852 u116 116),(R u79 Z750 79)⟩,⟨Z1846,(R Z5409 u86 86),Z1846,Z1846⟩,⟨(R Z2776 u38 38),(R Z6522 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3632,(R (R Z7230 u82 82) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3976 u76 76),Z7422,(R u1 Z101 1)⟩,⟨(R u88 Z1228 88),Z4853,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2145,(R Z5773 u106 106),Z2145,Z2145⟩,⟨(R u127 Z3062 127),(R (R Z6920 u83 83) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4162 u106 106),(R Z7633 u92 92),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1456,(R Z5004 u76 76),Z1456,Z1456⟩,⟨Z2313,(R Z6122 u92 92),Z2313,Z2313⟩,⟨Z3226,(R Z7043 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z671,(R Z4486 u106 106),Z7726,Z671⟩,⟨Z1659,(R Z5177 u106 106),Z1659,Z1659⟩,⟨Z2541,Z6298,Z2541,Z2541⟩,⟨Z3451,Z7144,Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4728,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u102 Z1906 102),(R Z5489 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2834 127),Z6588,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3691,(R Z7248 u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4020,Z7442,(R u1 Z199 1)⟩,⟨Z1287,(R Z4883 u106 106),Z1287,Z1287⟩,⟨Z2191,Z5835,Z2191,Z2191⟩,⟨(R Z3118 u116 116),Z6960,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z455,(R Z4276 u86 86),(R Z7655 u92 92),Z455⟩,⟨Z1500,(R Z5035 u76 76),Z1500,Z1500⟩,⟨Z2347,Z6166,Z2347,Z2347⟩,⟨(R u127 Z3255 127),(R Z7070 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z707,Z4534,Z7754,Z707⟩,⟨(R u102 Z1751 102),(R Z5353 u86 86),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2597 49),(R Z6402 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,Z7172,Z3505,Z3505⟩⟩,⟨⟨Z936,(R Z4750 u76 76),Z936,Z936⟩,⟨(R u102 Z1975 102),Z5607,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u88 Z2889 88),(R Z6664 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3756,(R Z7278 u82 82),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R (R Z7320 u83 83) u92 92),(R u65 Z20 65)⟩,⟨Z1081,(R Z4793 u86 86),Z1081,Z1081⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5690 u106 106),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u26 Z2972 26),(R Z6884 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4074 u76 76),(R Z7576 u92 92),(R Z270 u38 38)⟩,⟨(R u26 Z1308 26),(R Z4915 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2244,(R Z6038 u83 83),Z2244,Z2244⟩,⟨(R u127 Z3166 127),Z6987,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4340,(R Z7684 u92 92),(R u79 Z551 79)⟩,⟨Z1520,Z5116,Z1520,Z1520⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6216 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7109 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4637,Z7811,(R u15 Z731 15)⟩,⟨Z1817,(R Z5392 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R Z6464 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3591,(R Z7201 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R Z7352 u83 83),(R u1 Z41 1)⟩,⟨(R u88 Z1158 88),Z4832,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),Z5750,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,(R Z6904 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),(R Z4126 u86 86),Z7607,(R u79 Z335 79)⟩,⟨(R u26 Z1395 26),(R Z4964 u76 76),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2262,(R Z6092 u116 116),Z2262,Z2262⟩,⟨Z3213,Z7029,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z633 15),Z4440,Z7706,(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5150 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6256 u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,Z7127,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z754 79),Z4682,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5416 u86 86),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2781,Z6532,Z2781,Z2781⟩,⟨Z3639,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3988 u86 86),(R Z7426 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u26 Z1239 26),Z4858,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2149,Z5786,Z2149,Z2149⟩,⟨Z3085,Z6933,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z414 1),Z4172,(R Z7638 u92 92),(R u1 Z414 1)⟩,⟨Z1471,(R Z5010 u76 76),Z1471,Z1471⟩,⟨(R Z2319 u47 47),Z6130,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3232 63),(R Z7048 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,Z4494,(R Z7730 u116 116),Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5191,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),Z6306,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,Z7158,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4735 u76 76) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1957 102),Z5496,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2846 127),Z6600,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3708,(R Z7253 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4030,(R Z7458 u116 116),(R u1 Z207 1)⟩,⟨(R u26 Z1292 26),(R Z4888 u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2212 u47 47),(R Z5841 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3122 u92 92) u116 116),Z6969,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z474,(R (R Z4288 u86 86) u106 106),(R Z7659 u92 92),Z474⟩,⟨Z1504,(R (R Z5040 u76 76) u106 106),Z1504,Z1504⟩,⟨(R u48 Z2352 48),(R Z6174 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3259 127),(R Z7079 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z711,Z4550,Z7759,Z711⟩,⟨Z1783,(R Z5362 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2632 113),Z6410,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R (R Z7178 u82 82) u83 83),Z3524,Z3524⟩⟩,⟨⟨Z1023,Z4756,Z1023,Z1023⟩,⟨(R u40 Z1980 40),Z5616,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2920 49),Z6674,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3761,(R Z7282 u82 82),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R Z7331 u83 83),(R u65 Z24 65)⟩,⟨Z1085,(R Z4798 u86 86),Z1085,Z1085⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5715,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u26 Z2981 26),Z6890,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4084 u76 76),Z7580,(R u102 Z277 102)⟩,⟨Z1341,(R (R Z4941 u76 76) u86 86),Z1341,Z1341⟩,⟨(R u48 Z2248 48),Z6052,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3194,Z6991,Z3194,Z3194⟩⟩,⟨⟨(R Z562 u76 76),Z4348,Z7688,(R Z562 u76 76)⟩,⟨Z1542,Z5125,Z1542,Z1542⟩,⟨(R u49 Z2509 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),(R Z7114 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4646,Z7833,(R u79 Z742 79)⟩,⟨Z1821,(R (R Z5397 u86 86) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2739 113),(R (R Z6482 u92 92) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3596,(R Z7222 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R Z7366 u83 83),(R u1 Z45 1)⟩,⟨(R Z1181 u83 83),Z4837,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2137,Z5762,Z2137,Z2137⟩,⟨(R u63 Z3037 63),(R Z6908 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4138,Z7623,(R u79 Z344 79)⟩,⟨Z1401,(R Z4983 u76 76),Z1401,Z1401⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6102 u82 82),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3218,(R Z7034 u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z647 79),Z4460,Z7710,(R u79 Z647 79)⟩,⟨(R Z1627 u24 24),Z5156,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2532 113),(R Z6272 u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,Z7132,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z759 15),Z4700,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1892 u38 38),Z5442,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2791 102),Z6556,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3645,(R Z7239 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4000,(R Z7432 u92 92),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1273,Z4865,Z1273,Z1273⟩,⟨Z2153,(R Z5820 u106 106),Z2153,Z2153⟩,⟨Z3092,Z6937,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z437 65),Z4186,(R Z7642 u92 92),(R u65 Z437 65)⟩,⟨Z1481,(R Z5015 u76 76),Z1481,Z1481⟩,⟨Z2329,Z6146,Z2329,Z2329⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7052 u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z694,Z4506,Z7737,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5324 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),Z6328,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7163,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4740 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1967 102),Z5507,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2852 127),Z6616,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3719,(R Z7259 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4042,Z7481,(R u65 Z221 65)⟩,⟨(R u26 Z1296 26),Z4893,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2223,(R Z5846 u106 106),Z2223,Z2223⟩,⟨(R u63 Z3127 63),(R Z6973 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4296 u86 86),(R Z7665 u92 92),(R (R Z506 u76 76) u90 90)⟩,⟨Z1508,(R Z5048 u76 76),Z1508,Z1508⟩,⟨(R u48 Z2360 48),(R (R Z6186 u82 82) u92 92),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3263 127),Z7096,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,Z4566,Z7765,Z715⟩,⟨Z1789,(R Z5368 u86 86),Z1789,Z1789⟩,⟨Z2668,Z6436,Z2668,Z2668⟩,⟨Z3539,(R (R Z7186 u82 82) u83 83),Z3539,Z3539⟩⟩,⟨⟨Z1032,Z4762,Z1032,Z1032⟩,⟨Z2019,Z5640,Z2019,Z2019⟩,⟨(R u113 Z2940 113),Z6684,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3765,(R Z7286 u82 82),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3774,(R (R Z7291 u82 82) u116 116),(R u1 Z6 1)⟩,⟨Z1064,(R Z4784 u86 86),Z1064,Z1064⟩,⟨(R Z2028 u104 104),Z5658,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),Z6696,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4052 u76 76),(R Z7487 u116 116),(R u65 Z237 65)⟩,⟨(R u26 Z1301 26),Z4902,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2236,Z5867,Z2236,Z2236⟩,⟨(R u127 Z3152 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4310 u86 86),(R Z7677 u92 92),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1513 26),(R Z5077 u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u102 Z2382 102),(R Z6196 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3268 63),Z7102,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z720,Z4580,(R Z7788 u116 116),Z720⟩,⟨Z1800,(R (R Z5375 u86 86) u106 106),Z1800,Z1800⟩,⟨(R Z2673 u20 20),Z6446,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3564,(R Z7192 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R (R Z7339 u83 83) u92 92),(R u65 Z29 65)⟩,⟨Z1096,Z4808,Z1096,Z1096⟩,⟨Z2107,Z5730,Z2107,Z2107⟩,⟨Z3002,Z6896,Z3002,Z3002⟩⟩,⟨⟨Z300,(R Z4104 u76 76),Z7586,Z300⟩,⟨Z1364,(R (R Z4947 u76 76) u86 86),Z1364,Z1364⟩,⟨(R u48 Z2254 48),Z6064,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3201,Z7004,Z3201,Z3201⟩⟩,⟨⟨(R Z589 u4 4),Z4362,Z7695,(R Z589 u4 4)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5137,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2520 49),(R Z6234 u83 83),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3322,Z7119,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z747 79),(R Z4656 u106 106),Z7845,(R u79 Z747 79)⟩,⟨(R u40 Z1830 40),(R Z5403 u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2753,Z6496,Z2753,Z2753⟩,⟨Z3618,(R (R Z7227 u82 82) u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3910 u86 86),Z7412,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4849,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2142,(R Z5769 u106 106),Z2142,Z2142⟩,⟨(R u127 Z3056 127),(R Z6915 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4152,(R Z7630 u116 116),(R (R Z374 u4 4) u24 24)⟩,⟨Z1413,(R Z4990 u76 76),Z1413,Z1413⟩,⟨Z2301,Z6112,Z2301,Z2301⟩,⟨Z3223,(R Z7040 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z659 79),Z4476,Z7723,(R u79 Z659 79)⟩,⟨(R u88 Z1646 88),(R Z5173 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2537 113),(R Z6288 u83 83),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3433,Z7139,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z764 15),Z4722,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1900 102),Z5470,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3663,(R (R Z7245 u82 82) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4010,Z7439,(R u84 (R u68 Z186 68) 84)⟩,⟨(R Z1283 u90 90),Z4880,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2159,Z5827,Z2159,Z2159⟩,⟨Z3097,Z6944,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z449 65),(R Z4266 u86 86),(R (R Z7649 u92 92) u116 116),(R u65 Z449 65)⟩,⟨Z1496,(R Z5031 u76 76),Z1496,Z1496⟩,⟨Z2343,(R Z6158 u116 116),Z2343,Z2343⟩,⟨(R u127 Z3252 127),(R (R Z7065 u83 83) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z703,Z4522,Z7743,Z703⟩,⟨Z1736,(R Z5349 u86 86),Z1736,Z1736⟩,⟨(R (R Z2593 u82 82) u116 116),Z6344,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3495,Z7169,Z3495,Z3495⟩⟩,⟨⟨(R u26 Z881 26),(R Z4746 u76 76),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5601 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u40 Z2865 40),Z6654,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3739,(R Z7267 u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R Z7297 u83 83),(R u1 Z12 1)⟩,⟨(R Z1072 u86 86),(R Z4789 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5669,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2961,(R Z6706 u116 116),Z2961,Z2961⟩⟩,⟨⟨Z247,(R Z4064 u76 76),(R Z7573 u92 92),Z247⟩,⟨(R u26 Z1305 26),(R Z4910 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2241,Z6032,Z2241,Z2241⟩,⟨(R u127 Z3163 127),Z6983,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4322,(R Z7681 u92 92),(R u15 Z524 15)⟩,⟨(R u26 Z1517 26),(R Z5085 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6210 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7106,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4624 u106 106),Z7804,(R u15 Z726 15)⟩,⟨Z1813,(R Z5380 u86 86),Z1813,Z1813⟩,⟨(R u49 Z2713 49),(R Z6454 u92 92),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3575,(R Z7198 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R Z7348 u83 83),(R u65 Z34 65)⟩,⟨Z1141,Z4827,Z1141,Z1141⟩,⟨Z2125,(R Z5735 u106 106),Z2125,Z2125⟩,⟨(R (R Z3015 u90 90) u106 106),Z6900,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4116 u76 76),Z7596,(R u15 Z318 15)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z4959 u76 76) u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u48 Z2259 48),Z6082,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3209,(R Z7013 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),Z4424,(R Z7702 u116 116),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5146,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z6248 u83 83) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,Z7124,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),(R Z4670 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u68 Z1848 68),(R Z5410 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2777 u38 38),(R Z6524 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3633,(R (R Z7232 u82 82) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3978,(R Z7423 u92 92),(R u1 Z103 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4854,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2146,Z5776,Z2146,Z2146⟩,⟨(R u127 Z3063 127),(R Z6921 u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4164 u106 106),(R Z7634 u92 92),(R u88 Z393 88)⟩,⟨Z1465,(R (R Z5005 u76 76) u106 106),Z1465,Z1465⟩,⟨(R Z2316 u47 47),(R Z6124 u92 92),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3227,(R Z7044 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z686,(R Z4488 u106 106),(R Z7727 u116 116),Z686⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5184,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),Z6300,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,Z7146,Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4730,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1923,(R Z5491 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z6592 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3697,(R Z7249 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4022 u106 106),Z7444,(R u1 Z200 1)⟩,⟨(R u26 Z1289 26),(R Z4884 u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2198,Z5836,Z2198,Z2198⟩,⟨(R (R Z3119 u92 92) u116 116),Z6961,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z459,(R Z4282 u86 86),(R Z7656 u92 92),Z459⟩,⟨(R u26 Z1501 26),(R (R Z5036 u76 76) u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2348,Z6168,Z2348,Z2348⟩,⟨(R u127 Z3256 127),Z7071,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z708,Z4542,Z7755,Z708⟩,⟨(R Z1762 u106 106),(R (R Z5356 u86 86) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2598 49),(R Z6404 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R (R Z7173 u82 82) u83 83),Z3506,Z3506⟩⟩,⟨⟨(R Z939 u20 20),(R Z4752 u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5609,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u88 Z2900 88),Z6668,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3758,(R Z7279 u82 82),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7321 u83 83),(R u65 Z21 65)⟩,⟨Z1082,(R Z4794 u86 86),Z1082,Z1082⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5709,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2977,Z6886,Z2977,Z2977⟩⟩,⟨⟨(R Z271 u38 38),(R Z4076 u76 76),(R Z7577 u92 92),(R Z271 u38 38)⟩,⟨(R u26 Z1310 26),(R Z4918 u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2245,(R Z6040 u83 83),Z2245,Z2245⟩,⟨Z3175,Z6988,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),(R Z4342 u106 106),(R (R Z7685 u92 92) u116 116),(R u79 Z555 79)⟩,⟨Z1529,Z5117,Z1529,Z1529⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6218 u82 82),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3292 127),(R Z7110 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4638,(R Z7812 u116 116),(R u15 Z732 15)⟩,⟨Z1818,(R Z5394 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2732 113),(R Z6472 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3593,(R (R Z7215 u82 82) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R Z7353 u83 83),(R u1 Z42 1)⟩,⟨(R u88 Z1159 88),Z4833,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),Z5751,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3023 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4128 u86 86),Z7611,(R u79 Z340 79)⟩,⟨(R u26 Z1397 26),(R Z4979 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2276,Z6094,Z2276,Z2276⟩,⟨Z3214,Z7030,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z634 15),(R Z4444 u106 106),Z7707,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5152,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6260 u83 83),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,Z7128,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z755 79),Z4684,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R Z5417 u86 86),Z1871,Z1871⟩,⟨(R u102 Z2782 102),Z6540,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3641,(R (R Z7236 u82 82) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3990,(R Z7429 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u26 Z1241 26),Z4860,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2150,Z5787,Z2150,Z2150⟩,⟨Z3086,(R Z6934 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),Z4178,(R Z7639 u92 92),(R u1 Z415 1)⟩,⟨Z1478,(R Z5011 u76 76),Z1478,Z1478⟩,⟨Z2326,Z6132,Z2326,Z2326⟩,⟨(R u63 Z3233 63),(R Z7049 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z691,Z4496,(R Z7731 u116 116),Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5317 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),Z6308,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,Z7159,Z3462,Z3462⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4736 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1958 102),Z5497,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2847 127),Z6608,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3710,(R (R Z7254 u82 82) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4032,Z7459,(R u1 Z211 1)⟩,⟨(R u26 Z1293 26),Z4889,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2214 u47 47),(R Z5842 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6970,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4290 u86 86),(R Z7662 u92 92),(R u26 Z475 26)⟩,⟨(R u26 Z1505 26),(R Z5044 u76 76),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2354,(R Z6176 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3260 127),Z7080,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z712,Z4558,(R Z7760 u116 116),Z712⟩,⟨Z1785,(R Z5363 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2634 113),Z6412,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,(R (R Z7179 u82 82) u83 83),Z3528,Z3528⟩⟩,⟨⟨Z1025,Z4758,Z1025,Z1025⟩,⟨(R u40 Z1983 40),Z5629,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2921 49),Z6676,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3762,(R Z7283 u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R (R Z7332 u83 83) u92 92),(R u65 Z25 65)⟩,⟨Z1086,Z4801,Z1086,Z1086⟩,⟨Z2083,Z5716,Z2083,Z2083⟩,⟨(R u26 Z2983 26),Z6891,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4092 u76 76),Z7582,(R u102 Z282 102)⟩,⟨Z1343,(R (R Z4942 u76 76) u86 86),Z1343,Z1343⟩,⟨(R u48 Z2249 48),(R Z6054 u92 92),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3196,Z6992,Z3196,Z3196⟩⟩,⟨⟨Z568,Z4350,Z7691,Z568⟩,⟨(R (R Z1547 u86 86) u90 90),Z5127,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2510 49),(R Z6226 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),(R (R Z7115 u92 92) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4648,Z7835,(R u79 Z743 79)⟩,⟨(R u40 Z1823 40),(R (R Z5398 u86 86) u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2743 113),(R (R Z6484 u92 92) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z7223 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R Z7368 u83 83),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4839,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2138,Z5763,Z2138,Z2138⟩,⟨(R u127 Z3045 127),(R Z6911 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4140,(R Z7624 u116 116),(R u79 Z346 79)⟩,⟨Z1404,(R (R Z4984 u76 76) u106 106),Z1404,Z1404⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6104 u82 82),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3219,(R Z7035 u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z648 79),Z4466,Z7718,(R u79 Z648 79)⟩,⟨(R Z1628 u24 24),(R Z5165 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2533 113),(R Z6276 u83 83),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,Z7133,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z760 15),Z4702,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),(R Z5447 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2793 102),(R Z6558 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3647,(R Z7240 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4002,(R Z7433 u92 92),(R u68 Z174 68)⟩,⟨Z1274,Z4866,Z1274,Z1274⟩,⟨Z2154,(R Z5821 u106 106),Z2154,Z2154⟩,⟨Z3093,Z6940,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z440 65),Z4188,(R Z7643 u92 92),(R u65 Z440 65)⟩,⟨Z1482,(R Z5018 u76 76),Z1482,Z1482⟩,⟨Z2330,Z6148,Z2330,Z2330⟩,⟨(R u127 Z3248 127),(R Z7055 u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,Z4508,(R Z7738 u116 116),Z695⟩,⟨Z1712,(R Z5326 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z6330,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R Z7164 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4741 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1968 102),(R Z5591 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2855,(R Z6620 u116 116),Z2855,Z2855⟩,⟨Z3722,(R Z7260 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4044,(R Z7483 u116 116),(R u65 Z225 65)⟩,⟨(R u26 Z1297 26),Z4895,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2224,(R Z5850 u106 106),Z2224,Z2224⟩,⟨(R u63 Z3128 63),(R Z6974 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4302 u86 86),(R Z7666 u92 92),(R (R Z507 u76 76) u106 106)⟩,⟨Z1509,(R Z5054 u76 76),Z1509,Z1509⟩,⟨(R u48 Z2361 48),(R (R Z6188 u82 82) u92 92),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3264,Z7097,Z3264,Z3264⟩⟩,⟨⟨Z716,Z4568,(R Z7766 u116 116),Z716⟩,⟨Z1796,(R Z5370 u86 86),Z1796,Z1796⟩,⟨(R Z2669 u20 20),(R Z6438 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3540,(R (R Z7187 u82 82) u83 83),Z3540,Z3540⟩⟩,⟨⟨Z1038,Z4763,Z1038,Z1038⟩,⟨Z2022,Z5650,Z2022,Z2022⟩,⟨(R u113 Z2943 113),Z6685,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3767,(R (R Z7287 u82 82) u116 116),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R Z7292 u82 82),(R u1 Z7 1)⟩,⟨Z1065,(R Z4786 u86 86),Z1065,Z1065⟩,⟨Z2029,Z5660,Z2029,Z2029⟩,⟨(R u113 Z2955 113),Z6700,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4058 u76 76) u86 86),Z7488,(R u65 Z238 65)⟩,⟨(R u26 Z1302 26),Z4903,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2237,Z5872,Z2237,Z2237⟩,⟨(R u127 Z3153 127),(R Z6980 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R Z4312 u86 86),(R Z7678 u92 92),Z512⟩,⟨Z1514,(R Z5078 u86 86),Z1514,Z1514⟩,⟨(R u102 Z2383 102),(R Z6200 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3269 63),Z7103,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z721,Z4582,Z7793,Z721⟩,⟨Z1808,(R Z5376 u86 86),Z1808,Z1808⟩,⟨Z2700,Z6448,Z2700,Z2700⟩,⟨Z3566,(R Z7193 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R (R (R Z7340 u83 83) u92 92) u116 116),(R u65 Z30 65)⟩,⟨(R Z1098 u24 24),Z4810,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2108,Z5731,Z2108,Z2108⟩,⟨(R Z3012 u106 106),Z6897,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4110 u76 76),Z7587,(R u15 Z308 15)⟩,⟨Z1366,(R (R Z4949 u76 76) u86 86),Z1366,Z1366⟩,⟨(R u48 Z2255 48),Z6068,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3202,(R Z7006 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R Z590 u4 4),Z4366,Z7696,(R Z590 u4 4)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5138,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2521 49),(R Z6236 u83 83),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3324,Z7120,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R Z4662 u106 106),(R Z7846 u116 116),(R u79 Z748 79)⟩,⟨Z1832,(R Z5405 u86 86),Z1832,Z1832⟩,⟨Z2768,Z6514,Z2768,Z2768⟩,⟨Z3619,(R (R Z7228 u82 82) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3911 u86 86),(R Z7420 u116 116),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4851,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2143,(R Z5771 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3057 127),(R Z6916 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4158,(R Z7631 u116 116),(R u88 Z382 88)⟩,⟨Z1447,(R Z4999 u76 76),Z1447,Z1447⟩,⟨Z2302,Z6118,Z2302,Z2302⟩,⟨Z3224,(R (R Z7041 u82 82) u92 92),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z660 79),Z4482,(R Z7724 u116 116),(R u79 Z660 79)⟩,⟨(R u88 Z1647 88),(R Z5175 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2538 113),(R Z6290 u83 83),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,Z7140,Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4724,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u102 Z1901 102),(R Z5481 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2815 63),Z6580,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3665,(R Z7246 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z4012,Z7440,(R (R u68 Z189 68) u76 76)⟩,⟨(R Z1285 u90 90),Z4881,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2162,Z5829,Z2162,Z2162⟩,⟨Z3100,Z6945,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z450 65),(R Z4270 u86 86),(R Z7650 u92 92),(R u65 Z450 65)⟩,⟨Z1497,(R Z5033 u76 76),Z1497,Z1497⟩,⟨Z2344,(R Z6160 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3253 127),(R Z7067 u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z4524,Z7744,Z704⟩,⟨(R Z1737 u38 38),(R Z5350 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,Z6346,Z2594,Z2594⟩,⟨Z3496,(R Z7170 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R Z887 u20 20),(R Z4748 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5605,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u40 Z2871 40),Z6656,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3741,(R (R Z7269 u82 82) u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R (R Z7304 u83 83) u116 116),(R u1 Z18 1)⟩,⟨(R Z1074 u86 86),(R Z4791 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5680 u106 106),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2965,(R Z6708 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z261,(R Z4070 u76 76),(R Z7574 u92 92),Z261⟩,⟨(R u26 Z1306 26),(R Z4911 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2242,(R Z6034 u82 82),Z2242,Z2242⟩,⟨(R u127 Z3164 127),Z6984,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4326,(R (R Z7682 u92 92) u116 116),(R u15 Z531 15)⟩,⟨(R u26 Z1518 26),(R Z5087 u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7107 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4628,Z7807,(R u15 Z727 15)⟩,⟨Z1814,(R Z5381 u86 86),Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R Z6456 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,(R (R Z7199 u82 82) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z7349 u83 83),Z35⟩,⟨Z1142,Z4830,Z1142,Z1142⟩,⟨Z2128,(R Z5736 u106 106),Z2128,Z2128⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6901 u82 82) u83 83),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4118 u76 76),Z7603,(R u15 Z320 15)⟩,⟨(R Z1390 u92 92),(R Z4960 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 Z2260 48),Z6084,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3210,Z7027,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z622 15),Z4426,Z7703,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5147,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6250 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R Z7125 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z752 79),(R Z4672 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u68 Z1853 68),(R Z5411 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2778 u38 38),Z6526,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3635,(R (R Z7233 u82 82) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3980,(R Z7424 u92 92),(R u1 Z104 1)⟩,⟨Z1235,Z4856,Z1235,Z1235⟩,⟨Z2147,Z5777,Z2147,Z2147⟩,⟨Z3068,(R Z6923 u83 83),Z3068,Z3068⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z4168,(R Z7635 u92 92),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1469,(R Z5006 u76 76),Z1469,Z1469⟩,⟨(R Z2317 u47 47),Z6126,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3228,(R Z7045 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z688,Z4490,Z7728,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5186,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6302 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,(R Z7149 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z786 79),Z4732,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1955 102),(R Z5492 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2840 127),Z6596,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3701,(R Z7251 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4024 u106 106),(R Z7450 u116 116),(R u1 Z201 1)⟩,⟨(R u26 Z1290 26),(R Z4886 u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2203,(R Z5838 u106 106),Z2203,Z2203⟩,⟨(R Z3120 u92 92),Z6966,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4284 u86 86),(R (R Z7657 u92 92) u116 116),(R u26 Z471 26)⟩,⟨Z1502,(R (R Z5037 u76 76) u106 106),Z1502,Z1502⟩,⟨(R u48 Z2349 48),(R (R Z6170 u82 82) u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3257 127),Z7077,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z709,Z4544,Z7757,Z709⟩,⟨Z1765,(R Z5358 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2606 49),Z6406,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3517,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R Z940 u20 20),Z4753,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z5614,Z1977,Z1977⟩,⟨(R (R Z2906 u104 104) u116 116),Z6670,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3759,(R (R Z7280 u82 82) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R Z7322 u83 83),(R u65 Z22 65)⟩,⟨Z1083,(R Z4796 u86 86),Z1083,Z1083⟩,⟨(R u40 Z2049 40),(R Z5710 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u26 Z2978 26),Z6888,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4078 u76 76),Z7578,(R Z272 u38 38)⟩,⟨(R u26 Z1311 26),(R Z4919 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2246,Z6044,Z2246,Z2246⟩,⟨Z3177,(R Z6989 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R Z4344 u106 106),(R (R Z7686 u92 92) u116 116),(R u79 Z556 79)⟩,⟨Z1530,(R Z5120 u106 106),Z1530,Z1530⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z6220 u82 82),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u127 Z3294 127),(R Z7112 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4640,Z7814,(R u15 Z738 15)⟩,⟨(R u40 Z1819 40),(R Z5395 u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2733 113),(R Z6474 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3594,(R Z7216 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R (R Z7359 u83 83) u116 116),(R u1 Z43 1)⟩,⟨(R u88 Z1165 88),Z4835,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2134 u106 106),Z5752,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6906 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4130,Z7618,(R u79 Z341 79)⟩,⟨(R u26 Z1398 26),(R Z4980 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6096,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3215,Z7032,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),Z4452,Z7708,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5154,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6262 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z7129,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z757 79),Z4692,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1885,(R Z5436 u106 106),Z1885,Z1885⟩,⟨(R u102 Z2787 102),Z6548,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3642,(R (R Z7237 u82 82) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R Z7430 u92 92),(R u65 Z127 65)⟩,⟨(R u26 Z1242 26),(R Z4861 u106 106),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2151,(R Z5817 u106 106),Z2151,Z2151⟩,⟨Z3087,Z6935,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z426 1),Z4180,(R (R Z7640 u92 92) u116 116),(R u1 Z426 1)⟩,⟨Z1479,(R Z5013 u76 76),Z1479,Z1479⟩,⟨Z2327,Z6136,Z2327,Z2327⟩,⟨(R u63 Z3236 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z692,Z4502,Z7735,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5321 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),Z6312,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,Z7161,Z3463,Z3463⟩⟩,⟨⟨Z811,(R Z4738 u76 76),Z811,Z811⟩,⟨(R u102 Z1959 102),Z5498,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2849 127),Z6610,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3716,(R Z7255 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4038,(R Z7465 u116 116),(R u1 Z212 1)⟩,⟨(R u26 Z1294 26),Z4891,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2217,(R Z5844 u106 106),Z2217,Z2217⟩,⟨Z3124,(R Z6971 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u26 Z478 26),(R Z4292 u86 86),(R Z7663 u92 92),(R u26 Z478 26)⟩,⟨(R u26 Z1506 26),(R Z5045 u76 76),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2355,(R Z6182 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3261 127),Z7081,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z713,Z4560,Z7761,Z713⟩,⟨Z1786,(R Z5365 u86 86),Z1786,Z1786⟩,⟨(R (R Z2645 u83 83) u116 116),Z6430,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3536,(R (R Z7183 u82 82) u83 83),Z3536,Z3536⟩⟩,⟨⟨Z1026,Z4760,Z1026,Z1026⟩,⟨Z2015,Z5630,Z2015,Z2015⟩,⟨(R u49 Z2929 49),(R Z6680 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3763,(R (R Z7284 u82 82) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R (R Z7333 u83 83) u92 92),(R u65 Z26 65)⟩,⟨Z1093,Z4802,Z1093,Z1093⟩,⟨Z2084,(R Z5725 u106 106),Z2084,Z2084⟩,⟨(R u26 Z2984 26),Z6892,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4096 u76 76) u106 106),Z7583,(R u102 Z288 102)⟩,⟨Z1355,(R (R Z4944 u76 76) u86 86),Z1355,Z1355⟩,⟨Z2251,(R Z6056 u92 92),Z2251,Z2251⟩,⟨Z3198,Z6996,Z3198,Z3198⟩⟩,⟨⟨Z581,Z4352,Z7692,Z581⟩,⟨(R (R Z1548 u86 86) u90 90),Z5128,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),(R Z6228 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7116 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),(R Z4652 u106 106),Z7836,(R u79 Z744 79)⟩,⟨(R u40 Z1824 40),(R (R Z5400 u86 86) u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2744 113),(R Z6486 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R (R Z7224 u82 82) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R Z7388 u83 83),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4842 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2139,Z5765,Z2139,Z2139⟩,⟨(R u127 Z3049 127),(R Z6912 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,Z4142,Z7625,Z349⟩,⟨(R u26 Z1406 26),(R Z4985 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6106 u83 83),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3220,Z7036,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),Z4468,(R Z7720 u116 116),(R u79 Z656 79)⟩,⟨Z1629,Z5167,Z1629,Z1629⟩,⟨(R u113 Z2534 113),(R Z6280 u83 83),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z7134 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z761 15),Z4704,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),Z5451,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2796 102),(R Z6560 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3649,(R Z7242 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4004,Z7434,(R u84 (R u68 Z177 68) 84)⟩,⟨Z1277,Z4867,Z1277,Z1277⟩,⟨Z2155,(R Z5822 u106 106),Z2155,Z2155⟩,⟨Z3094,Z6941,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z441 65),(R Z4254 u86 86),(R Z7646 u92 92),(R u65 Z441 65)⟩,⟨Z1491,(R Z5019 u76 76),Z1491,Z1491⟩,⟨Z2338,Z6150,Z2338,Z2338⟩,⟨(R u127 Z3249 127),(R (R Z7056 u83 83) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z696,Z4510,Z7739,Z696⟩,⟨(R Z1733 u38 38),(R Z5341 u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2572 113),Z6336,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,Z7165,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4743 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1969 102),Z5592,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2859,Z6624,Z2859,Z2859⟩,⟨Z3724,(R Z7261 u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4046,Z7484,(R u65 Z226 65)⟩,⟨(R u26 Z1298 26),Z4896,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2229,(R Z5851 u106 106),Z2229,Z2229⟩,⟨(R u63 Z3138 63),(R Z6976 u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4304 u86 86),(R Z7673 u92 92),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1510,(R Z5055 u76 76),Z1510,Z1510⟩,⟨(R u48 Z2364 48),(R Z6190 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3265 63),Z7098,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z717,Z4570,Z7770,Z717⟩,⟨Z1797,(R Z5371 u86 86),Z1797,Z1797⟩,⟨(R Z2670 u20 20),(R Z6440 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3542,(R Z7189 u82 82),Z3542,Z3542⟩⟩,⟨⟨Z1046,Z4765,Z1046,Z1046⟩,⟨(R Z2024 u104 104),Z5651,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),Z6686,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3769,(R Z7288 u82 82),Z3769,Z3769⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34858 ok34858)
