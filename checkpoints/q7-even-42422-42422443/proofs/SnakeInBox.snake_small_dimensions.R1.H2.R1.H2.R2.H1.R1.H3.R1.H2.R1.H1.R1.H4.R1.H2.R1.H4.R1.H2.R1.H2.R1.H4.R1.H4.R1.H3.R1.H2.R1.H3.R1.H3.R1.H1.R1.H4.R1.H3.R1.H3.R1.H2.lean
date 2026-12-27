import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s24108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848738507571264) (lf 57349) (lf 57349)) (node (lf 90068884532266470469812234) (lf 918839889180065856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 93462246801416) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 1062970465587003448) (lf 3227913) (lf 3227913))) (node (node (lf 11476885643) (lf 136349105881104) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796951) (lf 7896134315027861192776) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126020867820241050) (lf 882782497342275596) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3293509)) (node (node (lf 1946361877) (lf 1080969471201902616) (lf 1946361877) (lf 1946361877)) (node (lf 11806492703664705601568) (lf 1062954524816015372) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 2040037) (lf 891794094777892884) (lf 2040037) (lf 2040037)) (lf 702640711203520528)) (node (node (lf 103914386137229) (lf 1117012564825030684) (lf 103914386137229) (lf 103914386137229)) (node (lf 129207314800843) (lf 972885278027612228) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986667575) (lf 1062968266563715108) (lf 7986667575) (lf 7986667575)) (lf 109962102112300))) (node (node (node (lf 1597575) (lf 1080973874818842696) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 1080977172347093070) (lf 59927477723173) (lf 59927477723173)) (node (lf 761945) (lf 120952453529608) (lf 761945) (lf 761945)) (node (lf 3391773) (lf 7969939303522319876164) (lf 3391773) (lf 3391773))) (node (node (lf 112709673787525) (lf 7896071233846752313360) (lf 112709673787525) (lf 112709673787525)) (node (lf 67623924949035) (lf 1117024662674341964) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832738461) (lf 846753699786588172) (lf 14832738461) (lf 14832738461)) (lf 3211601)) (node (node (lf 14429642887) (lf 981902372551442456) (lf 14429642887) (lf 14429642887)) (node (lf 4899512325) (lf 972858889748545556) (lf 4899512325) (lf 4899512325)) (node (lf 16040943787) (lf 7969876226739257507860) (lf 16040943787) (lf 16040943787)) (lf 927831143100301328)) (node (node (lf 778263) (lf 864791188308672556) (lf 778263) (lf 778263)) (node (lf 6241755205) (lf 990907373118521426) (lf 6241755205) (lf 6241755205)) (node (lf 1007675) (lf 7231925411090868355114) (lf 1007675) (lf 1007675)) (lf 864786796906020910))) (node (node (node (lf 4630683653) (lf 1080983770423492698) (lf 4630683653) (lf 4630683653)) (node (lf 16174669969) (lf 1117005969499996214) (lf 16174669969) (lf 16174669969)) (node (lf 119311441649815) (lf 990900775847247880) (lf 119311441649815) (lf 119311441649815)) (lf 3162407)) (node (node (lf 11745239183) (lf 1117010364996435984) (lf 11745239183) (lf 11745239183)) (node (lf 35738222026781) (lf 105012755791880) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 8707745985290935238668) (lf 1892581) (lf 1892581)) (lf 3539291)) (node (node (lf 6107144219) (lf 136349911187484) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489772093634) (lf 118760074313764) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 130307833233612) (lf 846770192460890148) (lf 130307833233612) (lf 130307833233612)) (lf 117660831105048)) (node (node (lf 2214830097) (lf 963880277192015916) (lf 2214830097) (lf 2214830097)) (node (lf 121509793800333) (lf 945832893064773640) (lf 121509793800333) (lf 121509793800333)) (node (lf 909407) (lf 7969876238833885413418) (lf 909407) (lf 909407)) (lf 112162266964044))) (node (node (node (lf 9740205138888510980100) (lf 810733704497561616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 133603213631667) (lf 7896107289032050409536) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711885001) (lf 7969660049559096819724) (lf 16711885001) (lf 16711885001)) (lf 3359035)) (node (node (lf 1204243) (lf 113254932512792) (lf 1204243) (lf 1204243)) (node (lf 103916332548252) (lf 129755190755336) (lf 103916332548252) (lf 103916332548252)) (node (lf 1876165) (lf 1062930883167944724) (lf 1876165) (lf 1876165)) (lf 3219847)) (node (node (lf 51131384569869) (lf 1116994972638724124) (lf 51131384569869) (lf 51131384569869)) (node (lf 119310502125765) (lf 882810542271004722) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974385) (lf 909830483788398628) (lf 1974385) (lf 1974385)) (lf 981874339434151964)) (node (node (lf 1466531) (lf 1080962878293278766) (lf 1466531) (lf 1466531)) (node (lf 130855776862350) (lf 3758391304) (lf 130855776862350) (lf 130855776862350)) (node (lf 17249018097) (lf 891820483057057848) (lf 17249018097) (lf 17249018097)) (lf 981891933365026870)))) (node (node (node (node (lf 155655) (lf 981891934036115520) (lf 155655) (lf 155655)) (node (lf 837765199679471754) (lf 1080969475765698624) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1089990970954113218) (lf 990885382684229640) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 3244301) (lf 8707746011679214305340) (lf 3244301) (lf 3244301))) (node (node (lf 24740957921293) (lf 918833289694380048) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258023) (lf 8855401035659521736776) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869901) (lf 6567806579146423091212) (lf 6241869901) (lf 6241869901)) (lf 3227975)) (node (node (lf 85771907383428) (lf 963880277192015896) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620231151776) (lf 860280997248581652) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1974473) (lf 990873288056438804) (lf 1974473) (lf 1974473)) (lf 783715955024183312)) (node (node (lf 6936696433977169445004) (lf 864786790262095916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8634004080183119200394) (lf 909835989198389318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712130743) (lf 1062942977795899430) (lf 16712130743) (lf 16712130743)) (lf 113262784528428))) (node (node (node (lf 1335443) (lf 963882481382768716) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1080983769416859738) (lf 1433647) (lf 1433647)) (node (lf 6241689621) (lf 909830483788398600) (lf 6241689621) (lf 6241689621)) (node (lf 3522845) (lf 8707836088069808390212) (lf 3522845) (lf 3522845))) (node (node (lf 7526974222789667537028) (lf 7896107262643771342864) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916399648923) (lf 1117012568180473934) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 972854491232010252) (lf 778319) (lf 778319)) (lf 3195219)) (node (node (lf 31337759301653) (lf 136354072313880) (lf 31337759301653) (lf 31337759301653)) (node (lf 918844288368394372) (lf 12818104356) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9224444023324234301610) (lf 7748542319452104507412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1080953530431176720)) (node (node (lf 1319067) (lf 1080963973643681836) (lf 1319067) (lf 1319067)) (node (lf 6241755149) (lf 990910671653404760) (lf 6241755149) (lf 6241755149)) (node (lf 16846250203) (lf 891806189405798442) (lf 16846250203) (lf 16846250203)) (lf 918829992434565166))) (node (node (node (lf 13221666949) (lf 702640708586242064) (lf 13221666949) (lf 13221666949)) (node (lf 16174817425) (lf 7896071256936496496698) (lf 16174817425) (lf 16174817425)) (node (lf 1108004270019068102) (lf 972892974139195400) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3326247)) (node (node (lf 11745222791) (lf 85764859985944) (lf 11745222791) (lf 11745222791)) (node (lf 4094124061) (lf 6375637000) (lf 4094124061) (lf 4094124061)) (node (lf 1876131) (lf 8707773006888699510796) (lf 1876131) (lf 1876131)) (lf 3342691)) (node (node (lf 10537361547) (lf 837768497206870044) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489704943750) (lf 105014769303590) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 972870983906312228) (lf 7584211023) (lf 7584211023)) (lf 89620667007004)) (node (node (lf 4362346513) (lf 927853678659469356) (lf 4362346513) (lf 4362346513)) (node (lf 990904631520952460) (lf 81366276538376) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105583) (lf 8707809052178392956970) (lf 2105583) (lf 2105583)) (lf 117660831875158))) (node (node (node (lf 1138699) (lf 7895909104260166680592) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 8855355995265201438784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357961290) (lf 765688905285795852) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522875)) (node (node (lf 3422773267) (lf 105565196386328) (lf 3422773267) (lf 3422773267)) (node (lf 516155) (lf 76972189581324) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 945837291111497748) (lf 6912794663) (lf 6912794663)) (lf 3441021)) (node (node (lf 85837127663781805736280076) (lf 7527172387765978988572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118760746303684) (lf 118760074313784) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194349) (lf 1062952873400696868) (lf 16175194349) (lf 16175194349)) (lf 95668450738220)) (node (node (lf 1315075282931302404) (lf 7527172397661583638574) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5302231057) (lf 111055640756232) (lf 5302231057) (lf 5302231057)) (node (lf 2105537) (lf 990899676335603768) (lf 2105537) (lf 2105537)) (lf 900827140340645946)))) (node (node (node (node (lf 1106053) (lf 136352529645632) (lf 1106053) (lf 1106053)) (node (lf 8633913991695749628042) (lf 981894682009878600) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 990889780730806280) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3490065) (lf 8707809062073997606972) (lf 3490065) (lf 3490065))) (node (node (lf 81000834017446539126980612) (lf 1080962876280012816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107989974220161174) (lf 1117024662405906504) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241869853) (lf 7305676342096147333132) (lf 6241869853) (lf 6241869853)) (lf 3457353)) (node (node (lf 98966516703364) (lf 963882476215304216) (lf 98966516703364) (lf 98966516703364)) (node (lf 614467) (lf 882810540257738772) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 7453331363877431509012) (lf 7315742795) (lf 7315742795)) (lf 878301992559493136)) (node (node (lf 8117414155484147122316) (lf 102266661453868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5167996997) (lf 945866978798223434) (lf 5167996997) (lf 5167996997)) (node (lf 16577781943) (lf 882808885621522470) (lf 16577781943) (lf 16577781943)) (lf 16643547180))) (node (node (node (lf 872488965) (lf 981897979403911246) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594819598) (lf 7379562420672666271798) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 1062952873400696840) (lf 1761367) (lf 1761367)) (node (lf 3490079) (lf 8707773038774536716358) (lf 3490079) (lf 3490079))) (node (node (lf 918820095555379332) (lf 7600977371862391160848) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 138001260109995) (lf 1117024663345430614) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248755873) (lf 7969840193544191967244) (lf 17248755873) (lf 17248755873)) (lf 3359063)) (node (node (lf 48932092846101) (lf 837755296490553372) (lf 48932092846101) (lf 48932092846101)) (node (lf 1630279) (lf 105015977410596) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 8117540251321749930004) (lf 7584194605) (lf 7584194605)) (lf 89620666875928)) (node (node (lf 1269911) (lf 1080966172666970156) (lf 1269911) (lf 1269911)) (node (lf 100344827939107644646129676) (lf 666609712007053320) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893021) (lf 7231970447087142141994) (lf 893021) (lf 893021)) (lf 1080959579020197934))) (node (node (node (lf 4765048839) (lf 900799095143333904) (lf 4765048839) (lf 4765048839)) (node (lf 1378133375436873762) (lf 1117002671233499194) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1108003719927611542) (lf 666609713080860684) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391789)) (node (node (lf 1140973581) (lf 918820090991050776) (lf 1140973581) (lf 1140973581)) (node (lf 4094009373) (lf 107758515421192) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 8707854071681992327180) (lf 1892515) (lf 1892515)) (lf 3285391)) (node (node (lf 14698111123) (lf 981883685282988060) (lf 14698111123) (lf 14698111123)) (node (lf 5973286983) (lf 118760074313766) (lf 5973286983) (lf 5973286983)) (node (lf 16175194343) (lf 107756703383588) (lf 16175194343) (lf 16175194343)) (lf 107214464581660)) (node (node (lf 12953329809) (lf 1080977167783411756) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 882786895388639240) (lf 1695823) (lf 1695823)) (node (lf 2023663) (lf 8707746006181656166450) (lf 2023663) (lf 2023663)) (lf 16644472995))) (node (node (node (lf 5033271307) (lf 837748699420786704) (lf 5033271307) (lf 5033271307)) (node (lf 103366241173652) (lf 8043744292016778559552) (lf 103366241173652) (lf 103366241173652)) (node (lf 138003542139091) (lf 882782497342259212) (lf 138003542139091) (lf 138003542139091)) (lf 3440961)) (node (node (lf 12013707411) (lf 119858847760408) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 882810539720867852) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 7231889370199221420052) (lf 16040911047) (lf 16040911047)) (lf 3383707)) (node (node (lf 103914386186389) (lf 7600977378459460927516) (lf 103914386186389) (lf 103914386186389)) (node (lf 99739700883462732043010058) (lf 972882535489667132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105585) (lf 990899676335603748) (lf 2105585) (lf 2105585)) (lf 13087703084)) (node (node (lf 10847144907794593103878) (lf 1117005968963125294) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7583932489) (lf 129749620129800) (lf 7583932489) (lf 7583932489)) (node (lf 3219847) (lf 1062958370958917688) (lf 3219847) (lf 3219847)) (lf 981886984287633466)))) (node (node (node (node (lf 1597573) (lf 963880284506996808) (lf 1597573) (lf 1597573)) (node (lf 33538124898317) (lf 963882482523619404) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241804309) (lf 108856349229064) (lf 6241804309) (lf 6241804309)) (node (lf 3473689) (lf 7969885260326791331908) (lf 3473689) (lf 3473689))) (node (node (lf 86321394720907) (lf 7084387473004291375120) (lf 86321394720907) (lf 86321394720907)) (node (lf 171527639580696) (lf 8043744298613848326220) (lf 171527639580696) (lf 171527639580696)) (node (lf 6241755165) (lf 6936777489418304241676) (lf 6241755165) (lf 6241755165)) (lf 3293515)) (node (node (lf 5838921751) (lf 963883575726948376) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 945860935041040404) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 8707709960891962720276) (lf 16846266603) (lf 16846266603)) (lf 878307490117713936)) (node (node (lf 778273) (lf 119858847760428) (lf 778273) (lf 778273)) (node (lf 59928551710789) (lf 1062960569982378058) (lf 59928551710789) (lf 59928551710789)) (node (lf 17249018073) (lf 972885277557686310) (lf 17249018073) (lf 17249018073)) (lf 819750800632234030))) (node (node (node (lf 1409392645) (lf 981902379597906006) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260750) (lf 1117002670965063734) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748167) (lf 972885277557686280) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227941) (lf 8117540285406610391122) (lf 3227941) (lf 3227941))) (node (node (lf 5301739535) (lf 8043708236831480463376) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150619963546) (lf 107764958093380) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17181671584) (lf 7453367388276404027404) (lf 17181671584) (lf 17181671584)) (lf 3359067)) (node (node (lf 84628054252200188107210772) (lf 927827290380140572) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 118211393167559) (lf 111063492804644) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080994218402152652) (lf 103358119854116) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 109964249595928)) (node (node (lf 1564823) (lf 1080969471201902636) (lf 1564823) (lf 1564823)) (node (lf 130306960629963) (lf 801717702841434120) (lf 130306960629963) (lf 130306960629963)) (node (lf 1056863) (lf 8117414162626811232298) (lf 1056863) (lf 1056863)) (lf 107214598996022))) (node (node (node (lf 13745036271623) (lf 981863889643962384) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617462112403) (lf 8043744288718243676218) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106505241) (lf 6936642381429482881036) (lf 48934106505241) (lf 48934106505241)) (lf 3506479)) (node (node (lf 10035172900632860393480) (lf 100059182366744) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 106115557138589) (lf 115455096930312) (lf 106115557138589) (lf 106115557138589)) (node (lf 1990851) (lf 882786895388770324) (lf 1990851) (lf 1990851)) (lf 3482023)) (node (node (lf 8043618171440365453450) (lf 7527091322972686172188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4899512329) (lf 882810541734133802) (lf 4899512329) (lf 4899512329)) (node (lf 16040911055) (lf 120952453529636) (lf 16040911055) (lf 16040911055)) (lf 878307490923020316)) (node (node (lf 319523) (lf 136353803845676) (lf 319523) (lf 319523)) (node (lf 131405532717199) (lf 972858889278226440) (lf 131405532717199) (lf 131405532717199)) (node (lf 2105473) (lf 909830483788398648) (lf 2105473) (lf 2105473)) (lf 878307492667850806))) (node (node (node (lf 11476770955) (lf 927820693310373904) (lf 11476770955) (lf 11476770955)) (node (lf 103366241173652) (lf 7896125307828606435400) (lf 103366241173652) (lf 103366241173652)) (node (lf 138003407855819) (lf 1062926485121433612) (lf 138003407855819) (lf 138003407855819)) (lf 3547567)) (node (node (lf 12013756563) (lf 864793387331960856) (lf 12013756563) (lf 12013756563)) (node (lf 70922862534689) (lf 945860934504169484) (lf 70922862534689) (lf 70922862534689)) (node (lf 2040039) (lf 7231925398996240449556) (lf 2040039) (lf 2040039)) (lf 3539327)) (node (node (lf 88521223348365) (lf 7896134290838605381660) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509478091) (lf 909834883244310596) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846315699) (lf 972888576092618788) (lf 16846315699) (lf 16846315699)) (lf 102265520603180)) (node (node (lf 58827026571307) (lf 864791196093382710) (lf 58827026571307) (lf 58827026571307)) (node (lf 1513271052682756168) (lf 115454224154632) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 3318163) (lf 972892974139195448) (lf 3318163) (lf 3318163)) (lf 900827140743299136))))) (node (node (node (node (node (lf 90117) (lf 963875884313002048) (lf 90117) (lf 90117)) (node (lf 102816082649227) (lf 927847088434823232) (lf 102816082649227) (lf 102816082649227)) (node (lf 6107619411) (lf 846770192460890120) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 7305793462074738245692) (lf 3293449) (lf 3293449))) (node (node (lf 13624369291) (lf 1116988374763552784) (lf 13624369291) (lf 13624369291)) (node (lf 65424767508531) (lf 8855365006862502707272) (lf 65424767508531) (lf 65424767508531)) (node (lf 1126020867820175514) (lf 891789696731234316) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3342661)) (node (node (lf 99516339626131) (lf 136352327270424) (lf 99516339626131) (lf 99516339626131)) (node (lf 11806492703664705568800) (lf 1062926485121916940) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876169) (lf 909808493555810324) (lf 1876169) (lf 1876169)) (lf 89619861700624)) (node (node (lf 121506572181645) (lf 1117024659453116444) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416439435) (lf 990899676537126980) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712130803) (lf 846770192460890150) (lf 16712130803) (lf 16712130803)) (lf 109964249595948))) (node (node (node (lf 1204363) (lf 136352864952392) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 136353267744846) (lf 59926403915789) (lf 59926403915789)) (node (lf 729157) (lf 129749620293640) (lf 729157) (lf 729157)) (node (lf 3440925) (lf 8117513256112264724548) (lf 3440925) (lf 3440925))) (node (node (lf 112710479126669) (lf 1116998270368350224) (lf 112710479126669) (lf 112710479126669)) (node (lf 94905178124558541550665754) (lf 8043744299713359953998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510666272924) (lf 882782497342423052) (lf 121510666272924) (lf 121510666272924)) (lf 3244369)) (node (node (lf 14429905047) (lf 1080981565829988376) (lf 14429905047) (lf 14429905047)) (node (lf 11953832472922519257092) (lf 990896931314827284) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16846250187) (lf 8117450179329202356244) (lf 16846250187) (lf 16846250187)) (lf 927848735286345744)) (node (node (lf 516111) (lf 900819985864507436) (lf 516111) (lf 516111)) (node (lf 7315497029) (lf 1062964973599031378) (lf 7315497029) (lf 7315497029)) (node (lf 8255135803) (lf 7305712387385840779306) (lf 8255135803) (lf 8255135803)) (lf 878307492130979886))) (node (node (node (lf 4630814725) (lf 136354072911962) (lf 4630814725) (lf 4630814725)) (node (lf 1581201) (lf 1117012566569861174) (lf 1581201) (lf 1581201)) (node (lf 135804116164807) (lf 1062958370958917640) (lf 135804116164807) (lf 135804116164807)) (lf 3211559)) (node (node (lf 13892722831) (lf 8855419019271705673744) (lf 13892722831) (lf 13892722831)) (node (lf 4362575931) (lf 76972189384712) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 8707754992490189996044) (lf 1925349) (lf 1925349)) (lf 3318163)) (node (node (lf 3959644179) (lf 7379481341585722294300) (lf 3959644179) (lf 3959644179)) (node (lf 7896134315035445444742) (lf 120959097602084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131957302001868) (lf 882798990016725028) (lf 131957302001868) (lf 131957302001868)) (lf 131954482479128)) (node (node (lf 4362346525) (lf 981894675969933356) (lf 4362346525) (lf 4362346525)) (node (lf 130305886822541) (lf 972854491231649800) (lf 130305886822541) (lf 130305886822541)) (node (lf 115457138689183988937637950) (lf 8707746001783609655338) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 112163273736268))) (node (node (node (lf 9740205143286557491204) (lf 7084252365015470014480) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 133603213598867) (lf 8855337980866691924032) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354006221000) (lf 8117234002149041668108) (lf 136354006221000) (lf 136354006221000)) (lf 3391803)) (node (node (lf 3422724115) (lf 131948911886360) (lf 3422724115) (lf 3422724115)) (node (lf 105565801316508) (lf 129749620613128) (lf 105565801316508) (lf 105565801316508)) (node (lf 15906676933) (lf 81367618863124) (lf 15906676933) (lf 15906676933)) (lf 3375485)) (node (node (lf 85835946946058649289785356) (lf 7379562406379015110684) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13490512069) (lf 882803389875388466) (lf 13490512069) (lf 13490512069)) (node (lf 7584211053) (lf 945859281344233508) (lf 7584211053) (lf 7584211053)) (lf 1080953531236483100)) (node (node (lf 160531650748450) (lf 136351522865198) (lf 160531650748450) (lf 160531650748450)) (node (lf 1071970524325265550) (lf 103358119837704) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2105593) (lf 909834881834975288) (lf 2105593) (lf 2105593)) (lf 1080971125167358006)))) (node (node (node (node (lf 548871) (lf 1080969474624847936) (lf 548871) (lf 548871)) (node (lf 1053944579064422562) (lf 136352328220736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 981902380672499858) (lf 1062942977795899400) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3293453) (lf 7748524327043827548220) (lf 3293453) (lf 3293453))) (node (node (lf 42333143965709) (lf 927840488949137424) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 1117010368754532424) (lf 65424633159703) (lf 65424633159703)) (node (lf 761947) (lf 765688906225369100) (lf 761947) (lf 761947)) (lf 3260743)) (node (node (lf 98966516703378) (lf 981894675969933336) (lf 98966516703378) (lf 98966516703378)) (node (lf 1597507) (lf 860285395295158292) (lf 1597507) (lf 1597507)) (node (lf 2040009) (lf 1062930883168108564) (lf 2040009) (lf 2040009)) (lf 878297594512916496)) (node (node (lf 8117288054694580748428) (lf 900815587817930796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058123378647646346) (lf 945864779774967878) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880279) (lf 118753161838630) (lf 16577880279) (lf 16577880279)) (lf 119857706909740))) (node (node (node (lf 1597587) (lf 1080976071694614604) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 136354073051226) (lf 25841409253391) (lf 25841409253391)) (node (lf 761877) (lf 945859281344233480) (lf 761877) (lf 761877)) (node (lf 3359007) (lf 8707854102468317904964) (lf 3359007) (lf 3359007))) (node (node (lf 918813498284261508) (lf 8043681215233716191248) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 138001394393267) (lf 1117024662808559694) (lf 138001394393267) (lf 138001394393267)) (node (lf 17248788697) (lf 990868890009927692) (lf 17248788697) (lf 17248788697)) (lf 3277139)) (node (node (lf 31337759301641) (lf 136355548889112) (lf 31337759301641) (lf 31337759301641)) (node (lf 8412634141899923931268) (lf 105014769303588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 8707773011286746021908) (lf 1941613) (lf 1941613)) (lf 1080971122617221136)) (node (node (lf 1319063) (lf 136351656099884) (lf 1319063) (lf 1319063)) (node (lf 7315496973) (lf 1062968272133914712) (lf 7315496973) (lf 7315496973)) (node (lf 16846250171) (lf 909820588183715882) (lf 16846250171) (lf 16846250171)) (lf 927837191689322542))) (node (node (node (lf 107762072780933) (lf 79167790186512) (lf 107762072780933) (lf 107762072780933)) (node (lf 131954281660560) (lf 1116998273186922554) (lf 131954281660560) (lf 131954281660560)) (node (lf 972895731106496662) (lf 990907372917112840) (lf 972895731106496662) (lf 972895731106496662)) (lf 3162411)) (node (node (lf 13892706439) (lf 98966515712024) (lf 13892706439) (lf 13892706439)) (node (lf 35738221912093) (lf 12818104328) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 7969939272735994298380) (lf 1925351) (lf 1925351)) (lf 3178861)) (node (node (lf 12550643867) (lf 864790094971142172) (lf 12550643867) (lf 12550643867)) (node (lf 1646665) (lf 105015977410598) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 1062942977795899428) (lf 7584210991) (lf 7584210991)) (lf 783715955829489692)) (node (node (lf 10805813393) (lf 1080976068271767596) (lf 10805813393) (lf 10805813393)) (node (lf 1062962225558880396) (lf 765693303332175880) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105535) (lf 8707836073776157229098) (lf 2105535) (lf 2105535)) (lf 119858848358490))) (node (node (node (lf 1006739467) (lf 1116978479158755344) (lf 1006739467) (lf 1006739467)) (node (lf 8929061900174174208146) (lf 1117004870659440704) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 801717702841630732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3350935)) (node (node (lf 5570453523) (lf 109963242962968) (lf 5570453523) (lf 5570453523)) (node (lf 516151) (lf 105012756004876) (lf 516151) (lf 516151)) (node (lf 1958119) (lf 972858889278373908) (lf 1958119) (lf 1958119)) (lf 3506557)) (node (node (lf 85837127663780156267462668) (lf 7896107269240841109532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663051) (lf 882810542942093372) (lf 1663051) (lf 1663051)) (node (lf 1974511) (lf 891820483057057828) (lf 1974511) (lf 1974511)) (lf 107214061027372)) (node (node (lf 30239724199943) (lf 7600959373956556062766) (lf 30239724199943) (lf 30239724199943)) (node (lf 7583948873) (lf 115454224138248) (lf 7583948873) (lf 7583948873)) (node (lf 3162371) (lf 1062957271447273528) (lf 3162371) (lf 3162371)) (lf 918836589504331834)))) (node (node (node (node (lf 1138821) (lf 918844286085726280) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 1080973873812209736) (lf 33538124898341) (lf 33538124898341)) (node (lf 729171) (lf 1062947375842476040) (lf 729171) (lf 729171)) (node (lf 3375385) (lf 8707836083671761879100) (lf 3375385) (lf 3375385))) (node (node (lf 81000834017453136398098442) (lf 136351522619408) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 135252682399894) (lf 7896134317226884448332) (lf 135252682399894) (lf 135252682399894)) (node (lf 761933) (lf 7748398199865981878284) (lf 761933) (lf 761933)) (lf 3162443)) (node (node (lf 1237015) (lf 981896874993221656) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 882786897200971796) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 7748479269057321205780) (lf 7315742763) (lf 7315742763)) (lf 837759150552727568)) (node (node (lf 8117414157133615890572) (lf 105565196386348) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6241755211) (lf 972888583004946506) (lf 6241755211) (lf 6241755211)) (node (lf 16577650871) (lf 891816085010481190) (lf 16577650871) (lf 16577650871)) (lf 16644595756))) (node (node (node (lf 1409359877) (lf 1080977173353726030) (lf 1409359877) (lf 1409359877)) (node (lf 11745452175) (lf 7527172402059630149686) (lf 11745452175) (lf 11745452175)) (node (lf 65426780905495) (lf 891820483057057800) (lf 65426780905495) (lf 65426780905495)) (node (lf 3522847) (lf 8707809067571555745862) (lf 3522847) (lf 3522847))) (node (node (lf 1171471) (lf 7896125277042280857616) (lf 1171471) (lf 1171471)) (node (lf 7010609527555859234970) (lf 1117024663613866074) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17181671640) (lf 8117414146134136815628) (lf 17181671640) (lf 17181671640)) (lf 3408215)) (node (node (lf 31338296188937) (lf 864776894657429532) (lf 31338296188937) (lf 31338296188937)) (node (lf 47834058006599) (lf 107764957872164) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722466349) (lf 8707836061681529323540) (lf 62129722466349) (lf 62129722466349)) (lf 95668450738200)) (node (node (lf 1269903) (lf 136351924568108) (lf 1269903) (lf 1269903)) (node (lf 121509793849541) (lf 76968229961736) (lf 121509793849541) (lf 121509793849541)) (node (lf 892989) (lf 7305757423382114566186) (lf 892989) (lf 892989)) (lf 1080971124630487086))) (node (node (node (lf 13355835527) (lf 918813493921251344) (lf 13355835527) (lf 13355835527)) (node (lf 1378131176212152338) (lf 7896125300132025040954) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (lf 3359023)) (node (node (lf 1140973577) (lf 1080949679992307736) (lf 1140973577) (lf 1140973577)) (node (lf 106115557187765) (lf 108858027065352) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990891) (lf 765693303332306964) (lf 1990891) (lf 1990891)) (lf 3375473)) (node (node (lf 12550627467) (lf 1080962877085319196) (lf 12550627467) (lf 12550627467)) (node (lf 4899528713) (lf 120959097602086) (lf 4899528713) (lf 4899528713)) (node (lf 16175194319) (lf 108856349229092) (lf 16175194319) (lf 16175194319)) (lf 837759151358033948)) (node (node (lf 1319057) (lf 136353266909228) (lf 1319057) (lf 1319057)) (node (lf 5302214727) (lf 891794094777597960) (lf 5302214727) (lf 5302214727)) (node (lf 2023615) (lf 8707755013380910923826) (lf 2023615) (lf 2023615)) (lf 16644595892))) (node (node (node (lf 5033517067) (lf 864770297587662864) (lf 5033517067) (lf 5033517067)) (node (lf 12617949362) (lf 1117012567240949824) (lf 12617949362) (lf 12617949362)) (node (lf 121510733439131) (lf 891789696731217932) (lf 121510733439131) (lf 121510733439131)) (lf 3473729)) (node (node (lf 14161191059) (lf 131953475846168) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 882782499154460684) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 7305676346494193844244) (lf 16577781959) (lf 16577781959)) (lf 3408255)) (node (node (lf 121506572230805) (lf 7896125283639350624284) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291179273090748661770) (lf 891820491177246788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880275) (lf 1062957271447273508) (lf 16577880275) (lf 16577880275)) (lf 100066497314860)) (node (node (lf 10847144912192639614982) (lf 8043744282121173909550) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167980561) (lf 93461307244552) (lf 5167980561) (lf 5167980561)) (node (lf 3227907) (lf 945866977925742648) (lf 3227907) (lf 3227907)) (lf 1080966176089964602)))) (node (node (node (node (lf 1138823) (lf 981894680869027912) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 1080976072835465292) (lf 59927477723179) (lf 59927477723179)) (node (lf 680005) (lf 111055640920072) (lf 680005) (lf 680005)) (node (lf 3490073) (lf 8707755023276515573828) (lf 3490073) (lf 3490073))) (node (node (lf 112709673787531) (lf 8043618164838932889616) (lf 112709673787531) (lf 112709673787531)) (node (lf 1531963) (lf 8855401037858544992332) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 7231925394598193938444) (lf 14832853197) (lf 14832853197)) (lf 3342667)) (node (node (lf 12282159251) (lf 981897974504865816) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 945837291984273428) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 7305793440084505690132) (lf 15906726091) (lf 15906726091)) (lf 900809545336029200)) (node (node (lf 221207) (lf 131953475846188) (lf 221207) (lf 221207)) (node (lf 42336231399437) (lf 972892981051457618) (lf 42336231399437) (lf 42336231399437)) (node (lf 140754200477912) (lf 1062957271447273510) (lf 140754200477912) (lf 140754200477912)) (lf 878301994572759086))) (node (node (node (lf 2483134469) (lf 1080981571400237142) (lf 2483134469) (lf 2483134469)) (node (lf 1581231) (lf 8855355989767643299894) (lf 1581231) (lf 1581231)) (node (lf 135804250415315) (lf 1062957271447273480) (lf 135804250415315) (lf 135804250415315)) (node (lf 3260709) (lf 8707836095766389784658) (lf 3260709) (lf 3260709))) (node (node (lf 5301985295) (lf 8855364976076177129488) (lf 5301985295) (lf 5301985295)) (node (lf 9224227823600260169882) (lf 115461539487826) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17181638816) (lf 7748515293456293724172) (lf 17181638816) (lf 17181638816)) (lf 3391835)) (node (node (lf 84628054252200188107210760) (lf 963856087935975452) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127007486189767) (lf 111057050353700) (lf 127007486189767) (lf 127007486189767)) (node (lf 131957302051044) (lf 108856349081636) (lf 131957302051044) (lf 131957302051044)) (lf 113260637044760)) (node (node (lf 1564815) (lf 136352327270444) (lf 1564815) (lf 1564815)) (node (lf 121509793849485) (lf 76969572139016) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007735) (lf 8707709972986590625834) (lf 1007735) (lf 1007735)) (lf 102266662314042))) (node (node (node (lf 40133852209157) (lf 1080943082922508304) (lf 40133852209157) (lf 40133852209157)) (node (lf 133602945179827) (lf 1117012566838296634) (lf 133602945179827) (lf 133602945179827)) (node (lf 5973286937) (lf 7231790286609372577804) (lf 5973286937) (lf 5973286937)) (lf 3162419)) (node (node (lf 9731956877) (lf 102258474057752) (lf 9731956877) (lf 9731956877)) (node (lf 864795044787683484) (lf 118760074313736) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1990819) (lf 945837291111481364) (lf 1990819) (lf 1990819)) (lf 3252619)) (node (node (lf 1286173) (lf 1116992773615435804) (lf 1286173) (lf 1286173)) (node (lf 48933166948361) (lf 882798991828877354) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 129749620293668) (lf 16040911023) (lf 16040911023)) (lf 900827138327379996)) (node (node (lf 352291) (lf 1080983764853276716) (lf 352291) (lf 352291)) (node (lf 130855776895174) (lf 990873288056143880) (lf 130855776895174) (lf 130855776895174)) (node (lf 1056881) (lf 972880879511109688) (lf 1056881) (lf 1056881)) (lf 900827140072210486))) (node (node (node (lf 13624254603) (lf 963849490866208784) (lf 13624254603) (lf 13624254603)) (node (lf 12617949332) (lf 8043699260418551283784) (lf 12617949332) (lf 12617949332)) (node (lf 138003407855771) (lf 765688905285812236) (lf 138003407855771) (lf 138003407855771)) (lf 3178821)) (node (node (lf 14161240211) (lf 918836583665713176) (lf 14161240211) (lf 14161240211)) (node (lf 11806208975238779568160) (lf 945832893937762316) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892553) (lf 7748434233061047418900) (lf 1892553) (lf 1892553)) (lf 89619861536784)) (node (node (lf 103914654638229) (lf 1117005967755165724) (lf 103914654638229) (lf 103914654638229)) (node (lf 113813212455051) (lf 945863686705791044) (lf 113813212455051) (lf 113813212455051)) (node (lf 16309182643) (lf 972892974139195428) (lf 16309182643) (lf 16309182643)) (lf 107214866432044)) (node (node (lf 58827831894059) (lf 136351657132086) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513252360850833424) (lf 120952453382152) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 3350935) (lf 990907372917112888) (lf 3350935) (lf 3350935)) (lf 918839888039215168))))) (node (node (node (node (node (lf 155653) (lf 963877535526600768) (lf 155653) (lf 155653)) (node (lf 129205167055019) (lf 963875885453852736) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470404365078690807826) (lf 882798990016725000) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3326217) (lf 7748515319844572790844) (lf 3326217) (lf 3326217))) (node (node (lf 13624500363) (lf 864790094165835792) (lf 13624500363) (lf 13624500363)) (node (lf 65424767508503) (lf 1117005970707955784) (lf 65424767508503) (lf 65424767508503)) (node (lf 1126020317460381850) (lf 972854491231862796) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162439)) (node (node (lf 99516339626117) (lf 918844280247222296) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559201) (lf 105013292859412) (lf 12953559201) (lf 12953559201)) (node (lf 16712081609) (lf 945837291111645204) (lf 16712081609) (lf 16712081609)) (lf 79169333854224)) (node (node (lf 121508719730837) (lf 98967723819052) (lf 121508719730837) (lf 121508719730837)) (node (lf 129207314768011) (lf 1062957277017636932) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712130791) (lf 882798990016725030) (lf 16712130791) (lf 16712130791)) (lf 112161125400620))) (node (node (node (lf 1335435) (lf 136352865214536) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 981902378591273046) (lf 59927477723149) (lf 59927477723149)) (node (lf 729109) (lf 882808885621522440) (lf 729109) (lf 729109)) (node (lf 3473693) (lf 8707809066472044118084) (lf 3473693) (lf 3473693))) (node (node (lf 112710479093893) (lf 7527172381168909221904) (lf 112710479093893) (lf 112710479093893)) (node (lf 94905178124558541550600218) (lf 8855401038958056620110) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 909804095509299212) (lf 778331) (lf 778331)) (lf 3342673)) (node (node (lf 963870385950048390) (lf 136353803845656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 112713432342661) (lf 990873288258060308) (lf 112713432342661) (lf 112713432342661)) (node (lf 16846250155) (lf 8707745989688981749780) (lf 16846250155) (lf 16846250155)) (lf 963877532305375248)) (node (node (lf 778255) (lf 927841584031383596) (lf 778255) (lf 778255)) (node (lf 5167947789) (lf 1062964968028889170) (lf 5167947789) (lf 5167947789)) (node (lf 16846315739) (lf 846770192461004842) (lf 16846315739) (lf 16846315739)) (lf 900815593925050414))) (node (node (node (lf 10000375941) (lf 136354073174106) (lf 10000375941) (lf 10000375941)) (node (lf 1974465) (lf 1117024661197946934) (lf 1974465) (lf 1974465)) (node (lf 118211661586583) (lf 972888576092618760) (lf 118211661586583) (lf 118211661586583)) (lf 3260711)) (node (node (lf 11745222795) (lf 1117012564019724304) (lf 11745222795) (lf 11745222795)) (node (lf 33539064438813) (lf 81370235961352) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 7748542315054057996300) (lf 1990885) (lf 1990885)) (lf 3514795)) (node (node (lf 6107389979) (lf 1116988375568859164) (lf 6107389979) (lf 6107389979)) (node (lf 8486430125394151096454) (lf 129755190755364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211051) (lf 891806189405683748) (lf 7584211051) (lf 7584211051)) (lf 16644333592)) (node (node (lf 2214797329) (lf 1080973869248479276) (lf 2214797329) (lf 2214797329)) (node (lf 130306960629901) (lf 990868890009567240) (lf 130306960629901) (lf 130306960629901)) (node (lf 2105595) (lf 7748524317148222898218) (lf 2105595) (lf 2105595)) (lf 113261778591822))) (node (node (node (lf 9740205143287027277830) (lf 7379400270195359711248) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 6863008549520194945170) (lf 1117002671636152384) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 8707529812508821061644) (lf 1794139) (lf 1794139)) (lf 3473723)) (node (node (lf 5570207763) (lf 16643358744) (lf 5570207763) (lf 5570207763)) (node (lf 1564735) (lf 860268902083624972) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 846758097832951828) (lf 7449927719) (lf 7449927719)) (lf 3391869)) (node (node (lf 85837127537679366701088780) (lf 7527136358968959959068) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14564270279) (lf 972882534818578482) (lf 14564270279) (lf 14564270279)) (node (lf 8657969261) (lf 972880879511109668) (lf 8657969261) (lf 8657969261)) (lf 136350381867036)) (node (node (lf 1315075282931302404) (lf 1116992774823395374) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5302231113) (lf 107756703219720) (lf 5302231113) (lf 5302231113)) (node (lf 17249018049) (lf 945863679390810168) (lf 17249018049) (lf 17249018049)) (lf 136351656992822)))) (node (node (node (node (lf 155659) (lf 1080971125838446656) (lf 155659) (lf 155659)) (node (lf 1053937981793255562) (lf 918844287226576968) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089988771729391762) (lf 882803388063301640) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3326221) (lf 7969939299124273365052) (lf 3326221) (lf 3326221))) (node (node (lf 42334217707533) (lf 963869285968166928) (lf 42334217707533) (lf 42334217707533)) (node (lf 104465887019158) (lf 8855419050058031251528) (lf 104465887019158) (lf 104465887019158)) (node (lf 6241869853) (lf 6936741460621285212172) (lf 6241869853) (lf 6241869853)) (lf 3293511)) (node (node (lf 98966046916740) (lf 1080973869248479256) (lf 98966046916740) (lf 98966046916740)) (node (lf 565315) (lf 81368088772628) (lf 565315) (lf 565315)) (node (lf 1117024664420122824) (lf 7231970434992514236436) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 98966986424336)) (node (node (lf 8117414157133615939732) (lf 136351119163436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8634058124478159274122) (lf 990900776048754758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880247) (lf 120952453529638) (lf 16577880247) (lf 16577880247)) (lf 131952334995500))) (node (node (node (lf 7158066364012550996100) (lf 136353133387852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 136355549446256) (lf 61026049810471) (lf 61026049810471)) (node (lf 565269) (lf 972880879511109640) (lf 565269) (lf 565269)) (node (lf 3408159) (lf 7748542346939895201862) (lf 3408159) (lf 3408159))) (node (node (lf 918820095555379338) (lf 8855337954478412857360) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 103916399583387) (lf 8855419057754612645974) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832836769) (lf 1062926485121597452) (lf 14832836769) (lf 14832836769)) (lf 3342675)) (node (node (lf 31337759285257) (lf 98966515843100) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026930679425286276) (lf 105015306240036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194667) (lf 7969939277134040809492) (lf 7584194667) (lf 7584194667)) (lf 136350381768720)) (node (node (lf 1319055) (lf 864793387331960876) (lf 1319055) (lf 1319055)) (node (lf 51132458639373) (lf 1062968266563772504) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846119099) (lf 972870983906426922) (lf 16846119099) (lf 16846119099)) (lf 927848737299611694))) (node (node (node (lf 2617319431) (lf 98965710372880) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 7527172404258653405242) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 1062968266563715080) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3244331)) (node (node (lf 13892968591) (lf 864776894657298456) (lf 13892968591) (lf 13892968591)) (node (lf 4362575917) (lf 105015977410568) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 8117513225325939146764) (lf 1990887) (lf 1990887)) (lf 3244397)) (node (node (lf 14698127515) (lf 900818891990171676) (lf 14698127515) (lf 14698127515)) (node (lf 4899528773) (lf 107764957872166) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 846774590507466788) (lf 7449731119) (lf 7449731119)) (lf 878297595318222876)) (node (node (lf 12953329821) (lf 136353132675116) (lf 12953329821) (lf 12953329821)) (node (lf 1062970472097464460) (lf 81367618715656) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056439) (lf 8707854088174666743850) (lf 2056439) (lf 2056439)) (lf 119859855130714))) (node (node (node (lf 1812045835) (lf 98965710536720) (lf 1812045835) (lf 1812045835)) (node (lf 8929061901273685835922) (lf 7896134310629814681664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 76969572335628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375425)) (node (node (lf 10134659219) (lf 113261777895448) (lf 10134659219) (lf 10134659219)) (node (lf 516143) (lf 860285394758287372) (lf 516143) (lf 516143)) (node (lf 2023655) (lf 765693304271880212) (lf 2023655) (lf 2023655)) (lf 3539325)) (node (node (lf 85837127663781805736230924) (lf 8855337961075482624028) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 50033081294923) (lf 882808887433527356) (lf 50033081294923) (lf 50033081294923)) (node (lf 17248952557) (lf 945863679390810148) (lf 17248952557) (lf 17248952557)) (lf 12080930860)) (node (node (lf 56628540203047) (lf 8855337970971087274030) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302198289) (lf 118753161674760) (lf 5302198289) (lf 5302198289)) (node (lf 3187075) (lf 945864778902454328) (lf 3187075) (lf 3187075)) (lf 927843788759089210)))) (node (node (node (node (lf 1204357) (lf 927851485340483656) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 136352865091656) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973368853) (lf 103358120001544) (lf 5973368853) (lf 5973368853)) (node (lf 3408153) (lf 8707854098070271393852) (lf 3408153) (lf 3408153))) (node (node (lf 81000834017453136196747268) (lf 7527091316375616405520) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35737953558553) (lf 8855365009061525962828) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241755165) (lf 7969759128750899150860) (lf 6241755165) (lf 6241755165)) (lf 3195211)) (node (node (lf 3691192343) (lf 1080976068271767576) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 891794096455729172) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 7969840197942238478356) (lf 7181262891) (lf 7181262891)) (lf 878304191582781456)) (node (node (lf 270363) (lf 112162266251308) (lf 270363) (lf 270363)) (node (lf 7315497035) (lf 990902975072010314) (lf 7315497035) (lf 7315497035)) (node (lf 9150697582724241866934) (lf 1062952873400696870) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 98967724777518))) (node (node (node (lf 2483101701) (lf 136353267605582) (lf 2483101701) (lf 2483101701)) (node (lf 16040452267) (lf 7896107283534492270646) (lf 16040452267) (lf 16040452267)) (node (lf 103366625961301253300994070) (lf 909834881834975240) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3178789) (lf 8707836089169320017990) (lf 3178789) (lf 3178789))) (node (node (lf 1140973579) (lf 8855355968876922372112) (lf 1140973579) (lf 1140973579)) (node (lf 9224227824150620029098) (lf 105012756471820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14765719712) (lf 8707709956493916209164) (lf 14765719712) (lf 14765719712)) (lf 3424599)) (node (node (lf 48932092846089) (lf 900805692213264412) (lf 48932092846089) (lf 48932092846089)) (node (lf 98530627489893313900199942) (lf 107758515421220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 93461307244580) (lf 7315497005) (lf 7315497005)) (lf 105564055535640)) (node (node (lf 1564827) (lf 900825483422728236) (lf 1564827) (lf 1564827)) (node (lf 130305886871749) (lf 76968364179464) (lf 130305886871749) (lf 130305886871749)) (node (lf 761917) (lf 7748479281151949111338) (lf 761917) (lf 761917)) (lf 136351120121902))) (node (node (node (lf 13355901063) (lf 927820693310210064) (lf 13355901063) (lf 13355901063)) (node (lf 1378133375235407890) (lf 1117004870256787514) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 5973401673) (lf 6567707499954620760076) (lf 5973401673) (lf 5973401673)) (lf 3408175)) (node (node (lf 18143082815497) (lf 136349911056408) (lf 18143082815497) (lf 18143082815497)) (node (lf 106115557187741) (lf 111063492804616) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925315) (lf 81367618846740) (lf 1925315) (lf 1925315)) (lf 3408241)) (node (node (lf 14698111115) (lf 136351522717724) (lf 14698111115) (lf 14698111115)) (node (lf 48933166964745) (lf 129755190755366) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943823) (lf 115454224302116) (lf 16040943823) (lf 16040943823)) (lf 878304192388087836)) (node (node (lf 1581217) (lf 981902372551442476) (lf 1581217) (lf 1581217)) (node (lf 131405532717255) (lf 909808493555515400) (lf 131405532717255) (lf 131405532717255)) (node (lf 1958079) (lf 882808885621522488) (lf 1958079) (lf 1958079)) (lf 878304194132918326))) (node (node (node (lf 9597722763) (lf 900799095143497744) (lf 9597722763) (lf 9597722763)) (node (lf 103366241173652) (lf 1117024661869035584) (lf 103366241173652) (lf 103366241173652)) (node (lf 138003542139083) (lf 945832893064970252) (lf 138003542139083) (lf 138003542139083)) (lf 3506497)) (node (node (lf 12013723795) (lf 16644472856) (lf 12013723795) (lf 12013723795)) (node (lf 1564847) (lf 891817738975625228) (lf 1564847) (lf 1564847)) (node (lf 16712081639) (lf 8707628896098669903892) (lf 16712081639) (lf 16712081639)) (lf 3441023)) (node (node (lf 103914386186381) (lf 8855355975473992138780) (lf 103914386186381) (lf 103914386186381)) (node (lf 99740291233316286277107722) (lf 891820484734795844) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880243) (lf 972886377069330468) (lf 16577880243) (lf 16577880243)) (lf 100060054863916)) (node (node (lf 1400875) (lf 1117024660661076014) (lf 1400875) (lf 1400875)) (node (lf 7583932433) (lf 107756703236104) (lf 7583932433) (lf 7583932433)) (node (lf 3285391) (lf 972888576092618808) (lf 3285391) (lf 3285391)) (lf 1080971125435793466)))) (node (node (node (node (lf 1204359) (lf 981894683016511560) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 136353133527116) (lf 59926403964941) (lf 59926403964941)) (node (lf 5570600981) (lf 115454224302088) (lf 5570600981) (lf 5570600981)) (node (lf 3522841) (lf 7748542345840383574084) (lf 3522841) (lf 3522841))) (node (node (lf 112710479093899) (lf 1116994971833417744) (lf 112710479093899) (lf 112710479093899)) (node (lf 33539064487979) (lf 1117010369022967884) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 7969795157547918180364) (lf 14832853149) (lf 14832853149)) (lf 3490125)) (node (node (lf 14429642899) (lf 1080977167783411736) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 972858889278578708) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 7453367392674450538516) (lf 15906726059) (lf 15906726059)) (lf 900827137522073616)) (node (node (lf 221199) (lf 16644472876) (lf 221199) (lf 221199)) (node (lf 51132458688525) (lf 972892974609006674) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056315) (lf 1062958370958917670) (lf 2056315) (lf 2056315)) (lf 837765199141748782))) (node (node (node (lf 4630618117) (lf 136353804738646) (lf 4630618117) (lf 4630618117)) (node (lf 1433745) (lf 1117004869988352054) (lf 1433745) (lf 1433745)) (node (lf 119311441748119) (lf 945864778902454280) (lf 119311441748119) (lf 119311441748119)) (node (lf 3309861) (lf 8707854110164899299410) (lf 3309861) (lf 3309861))) (node (node (lf 9731956875) (lf 1117005966949859344) (lf 9731956875) (lf 9731956875)) (node (lf 1548349) (lf 118760074371160) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 7969876222341210996748) (lf 876647) (lf 876647)) (lf 3473755)) (node (node (lf 1269787) (lf 981870486713892892) (lf 1269787) (lf 1269787)) (node (lf 127008023060679) (lf 115461539381284) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080994218402152652) (lf 129749620146212) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 113262784528408)) (node (node (lf 855771900466610318) (lf 918844280247222316) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 130305886871693) (lf 846753699786227720) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007727) (lf 7305793452179133595690) (lf 1007727) (lf 1007727)) (lf 107214867431482))) (node (node (node (lf 40133852274697) (lf 136349105717264) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816485367955) (lf 1117024661466382394) (lf 102816485367955) (lf 102816485367955)) (node (lf 14564384969) (lf 7453151215494289850380) (lf 14564384969) (lf 14564384969)) (lf 3326259)) (node (node (lf 10805715085) (lf 109955994976280) (lf 10805715085) (lf 10805715085)) (node (lf 105565801365684) (lf 118753631862792) (lf 105565801365684) (lf 105565801365684)) (node (lf 8929278100447367282850) (lf 972858889278357524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3449251)) (node (node (lf 33537050976269) (lf 7084387479601361141788) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973286921) (lf 972882534281707562) (lf 5973286921) (lf 5973286921)) (node (lf 16040714415) (lf 882808885621522468) (lf 16040714415) (lf 16040714415)) (lf 918823944650850332)) (node (node (lf 417827) (lf 136354072313900) (lf 417827) (lf 417827)) (node (lf 113813011087502) (lf 1062930883167813640) (lf 113813011087502) (lf 113813011087502)) (node (lf 1056833) (lf 990895278289027128) (lf 1056833) (lf 1056833)) (lf 927848737836482614))) (node (node (node (lf 11476787339) (lf 981863889644126224) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 8855355999663247949896) (lf 1499191) (lf 1499191)) (node (lf 1126020867820241098) (lf 76969572352012) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3195205)) (node (node (lf 14161436819) (lf 900825483422728216) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705601592) (lf 972882532268441612) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712081637) (lf 846758097833099284) (lf 16712081637) (lf 16712081637)) (lf 107212047581200)) (node (node (lf 121506840682645) (lf 8043744272225569259548) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314784459) (lf 945863680263340100) (lf 129207314784459) (lf 129207314784459)) (node (lf 1126035163082014898) (lf 990907372917112868) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 105564055535660)) (node (node (lf 90068884532267570048622626) (lf 136351925567546) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12396716463577138528272) (lf 129749620146184) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 3178761) (lf 1062964968028782648) (lf 3178761) (lf 3178761)) (lf 918841539252813888))))) (node (node (node (node (node (lf 90119) (lf 981890282822516800) (lf 90119) (lf 90119)) (node (lf 129204361715851) (lf 981890283963367488) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361377491) (lf 972870983906312200) (lf 133605361377491) (lf 133605361377491)) (node (lf 3178765) (lf 7969876248729490063420) (lf 3178765) (lf 3178765))) (node (node (lf 1155085) (lf 900818891184865296) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 8043744296414825070664) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 1062926485121449996) (lf 1810525) (lf 1810525)) (lf 3211591)) (node (node (lf 810733704834072708) (lf 927851479636181016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17248559293) (lf 105013292875796) (lf 17248559293) (lf 17248559293)) (node (lf 2040049) (lf 972858889278521364) (lf 2040049) (lf 2040049)) (lf 107212047745040)) (node (node (lf 121508719730829) (lf 819750793317302316) (lf 121508719730829) (lf 121508719730829)) (node (lf 8634058124478226456770) (lf 1062957271447494724) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712130775) (lf 891806189405683750) (lf 16712130775) (lf 16712130775)) (lf 113260637044780))) (node (node (node (lf 1597579) (lf 927853684363739212) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856059404) (lf 136353804615766) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 761925) (lf 891816085010481160) (lf 761925) (lf 761925)) (node (lf 3490077) (lf 8117540277710028996676) (lf 3490077) (lf 3490077))) (node (node (lf 702640716170477700) (lf 7600959357463881646096) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916399648939) (lf 1117010369157185614) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 945832893065134092) (lf 778327) (lf 778327)) (lf 3162451)) (node (node (lf 13745439023113) (lf 1080983764853276696) (lf 13745439023113) (lf 13745439023113)) (node (lf 1026932878649893058) (lf 1062954525352886292) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15772246187) (lf 7748524305053594992660) (lf 15772246187) (lf 15772246187)) (lf 981874338628845584)) (node (node (lf 86441664369572614215221262) (lf 963870381587218476) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315628109) (lf 990910678095855704) (lf 7315628109) (lf 7315628109)) (node (lf 16846315707) (lf 882798990016839722) (lf 16846315707) (lf 16846315707)) (lf 900827139535339566))) (node (node (node (lf 13221601413) (lf 136355549569136) (lf 13221601413) (lf 13221601413)) (node (lf 1974417) (lf 7379562422871689527354) (lf 1974417) (lf 1974417)) (node (lf 135804116066455) (lf 990902974870536200) (lf 135804116066455) (lf 135804116066455)) (lf 3309863)) (node (node (lf 13892706443) (lf 1117024658647810064) (lf 13892706443) (lf 13892706443)) (node (lf 4094124077) (lf 12818087944) (lf 4094124077) (lf 4094124077)) (node (lf 1876163) (lf 7969903243938975268876) (lf 1876163) (lf 1876163)) (lf 3162467)) (node (node (lf 10537361555) (lf 819754098697355292) (lf 10537361555) (lf 10537361555)) (node (lf 8486466154191170060422) (lf 129749620613156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 945849385739436068) (lf 7584211047) (lf 7584211047)) (lf 16644595736)) (node (node (lf 4362346521) (lf 136352864206892) (lf 4362346521) (lf 4362346521)) (node (lf 1062970472097464516) (lf 1062926485121237000) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2105591) (lf 8707755008982864412714) (lf 2105591) (lf 2105591)) (lf 113262785364046))) (node (node (node (lf 9740205143287027277828) (lf 7526974222785304559632) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8929061901273753084066) (lf 7896125303430559924288) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398278219) (lf 76968364376076) (lf 51133398278219) (lf 51133398278219)) (lf 3506491)) (node (node (lf 3422740499) (lf 136351119163416) (lf 3422740499) (lf 3422740499)) (node (lf 532543) (lf 105012755988492) (lf 532543) (lf 532543)) (node (lf 7986798631) (lf 882786895388786708) (lf 7986798631) (lf 7986798631)) (lf 3416479)) (node (node (lf 85837127663781805736280084) (lf 1116998271173656604) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14564270277) (lf 107764957872184) (lf 14564270277) (lf 14564270277)) (node (lf 1657395039200723052) (lf 990895278289027108) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 136352529350684)) (node (node (lf 160531180961796) (lf 1116998272381616174) (lf 160531180961796) (lf 160531180961796)) (node (lf 7583948877) (lf 108856349065224) (lf 7583948877) (lf 7583948877)) (node (lf 2105585) (lf 972885277557686328) (lf 2105585) (lf 2105585)) (lf 864793393975787578)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352328081472) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 927851486481334344) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089990970752647314) (lf 891810587452260360) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3457297) (lf 8117513251714218213436) (lf 3457297) (lf 3457297))) (node (node (lf 42334217805837) (lf 981883684477681680) (lf 42334217805837) (lf 42334217805837)) (node (lf 135252682399922) (lf 1117012567777820744) (lf 135252682399922) (lf 135252682399922)) (node (lf 6241869901) (lf 7231889365801174908940) (lf 6241869901) (lf 6241869901)) (lf 3342663)) (node (node (lf 810733704834072708) (lf 136352864206872) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 581699) (lf 860290892853379092) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 7305757411287486660628) (lf 1925227) (lf 1925227)) (lf 107214464483344)) (node (node (lf 8117414157133615939724) (lf 100067638165548) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1679437) (lf 1062958376529264710) (lf 1679437) (lf 1679437)) (node (lf 16577781975) (lf 129749620293670) (lf 16577781975) (lf 16577781975)) (lf 131954482479148))) (node (node (node (lf 1089541) (lf 136353133649996) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852366) (lf 7084387493895012302902) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544200349672228290580) (lf 990895278289027080) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 3440927) (lf 7969903275824812474438) (lf 3440927) (lf 3440927))) (node (node (lf 918820095354028164) (lf 1117002668414926864) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 138001394393259) (lf 1117012568717344854) (lf 138001394393259) (lf 138001394393259)) (node (lf 17248788641) (lf 7231970430594467725324) (lf 17248788641) (lf 17248788641)) (lf 3424597)) (node (node (lf 48929945329673) (lf 819740897712635932) (lf 48929945329673) (lf 48929945329673)) (node (lf 1026932878448541828) (lf 12818251812) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584194637) (lf 8117513229723985657876) (lf 7584194637) (lf 7584194637)) (lf 136352529252368)) (node (node (lf 1564833) (lf 900822184887795756) (lf 1564833) (lf 1564833)) (node (lf 59928551661581) (lf 1062970465587028060) (lf 59928551661581) (lf 59928551661581)) (node (lf 1130536563082215610) (lf 1062942977796014122) (lf 1130536563082215610) (lf 1130536563082215610)) (lf 981880387217866798))) (node (node (node (lf 4764803079) (lf 864770297587499024) (lf 4764803079) (lf 4764803079)) (node (lf 32439284424723) (lf 8855337977568157040698) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108004270018969750) (lf 1062970465587003400) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3309867)) (node (node (lf 1187857) (lf 900805692213133336) (lf 1187857) (lf 1187857)) (node (lf 4362575901) (lf 107764957872136) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 8707836057283482812428) (lf 1892547) (lf 1892547)) (lf 3342701)) (node (node (lf 12550627475) (lf 918833290499686428) (lf 12550627475) (lf 12550627475)) (node (lf 40136939708425) (lf 111063492804646) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194347) (lf 103358120001572) (lf 16175194347) (lf 16175194347)) (lf 98966986522652)) (node (node (lf 1319069) (lf 981897974504865836) (lf 1319069) (lf 1319069)) (node (lf 1062970472097415308) (lf 846758097832804360) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056431) (lf 8707709977384637136946) (lf 2056431) (lf 2056431)) (lf 131953476264048))) (node (node (node (lf 2885787659) (lf 819734300642869264) (lf 2885787659) (lf 2885787659)) (node (lf 103915996995733) (lf 1117005970171084864) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510733439179) (lf 846753699786424332) (lf 121510733439179) (lf 121510733439179)) (lf 3408193)) (node (node (lf 10403094675) (lf 117659824472088) (lf 10403094675) (lf 10403094675)) (node (lf 1581247) (lf 105012756152332) (lf 1581247) (lf 1581247)) (node (lf 1892551) (lf 6936741465019331723284) (lf 1892551) (lf 1892551)) (lf 3359103)) (node (node (lf 86322065875085) (lf 1117002669220233244) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385855918146) (lf 945860937725395004) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974509) (lf 972885277557686308) (lf 1974509) (lf 1974509)) (lf 12080144428)) (node (node (lf 10846928735012479320070) (lf 1117002670428192814) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7583948817) (lf 120952453365768) (lf 7583948817) (lf 7583948817)) (node (lf 3195139) (lf 972886377069330488) (lf 3195139) (lf 3195139)) (lf 927848738104918074)))) (node (node (node (node (lf 1335429) (lf 927851487487967304) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 927853685504589900) (lf 59926403964965) (lf 59926403964965)) (node (lf 761939) (lf 107756703383560) (lf 761939) (lf 761939)) (node (lf 3424537) (lf 7748524331441874059332) (lf 3424537) (lf 3424537))) (node (node (lf 81000834017453136398098436) (lf 1116992772810129424) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 171528109367350) (lf 1117005970976391244) (lf 171528109367350) (lf 171528109367350)) (node (lf 761885) (lf 8707628891700623392780) (lf 761885) (lf 761885)) (lf 3244363)) (node (node (lf 5838675991) (lf 136353132675096) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 909808494965243924) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 8117414150532183326740) (lf 16040960235) (lf 16040960235)) (lf 864780748316999696)) (node (node (lf 270351) (lf 117659824472108) (lf 270351) (lf 270351)) (node (lf 5167996941) (lf 1062960575552520266) (lf 5167996941) (lf 5167996941)) (node (lf 16712130777) (lf 945863679390810150) (lf 16712130777) (lf 16712130777)) (lf 107214464729134))) (node (node (node (lf 4630585349) (lf 136353267867726) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 8855337975369133785142) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 945863679390810120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195173) (lf 8707854103567829532742) (lf 3195173) (lf 3195173))) (node (node (lf 3154255887) (lf 7896134284241535614992) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150620029082) (lf 12818571300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752254075040) (lf 7305793435686459179020) (lf 140752254075040) (lf 140752254075040)) (lf 3539287)) (node (node (lf 84628054144109948558278664) (lf 918820090991181852) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 98531217785703672605851654) (lf 108864469516324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429734148749316948012) (lf 3758407716) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 107215269134360)) (node (node (lf 1237135) (lf 927847081589604396) (lf 1237135) (lf 1237135)) (node (lf 112713566560397) (lf 765688905285599240) (lf 112713566560397) (lf 112713566560397)) (node (lf 14020102023849020457020) (lf 7969840210036866383914) (lf 14020102023849020457020) (lf 14020102023849020457020)) (lf 136352529498158))) (node (node (node (lf 108861718642823) (lf 963849490866044944) (lf 108861718642823) (lf 108861718642823)) (node (lf 102816619602099) (lf 1117005969768431674) (lf 102816619602099) (lf 102816619602099)) (node (lf 5973401625) (lf 666609714423037964) (lf 5973401625) (lf 5973401625)) (lf 3457327)) (node (node (lf 1140957193) (lf 12079955992) (lf 1140957193) (lf 1140957193)) (node (lf 103916399665309) (lf 111057050353672) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925283) (lf 846758097832935444) (lf 1925283) (lf 1925283)) (lf 3457393)) (node (node (lf 14698373275) (lf 7379517370382741323804) (lf 14698373275) (lf 14698373275)) (node (lf 5973286981) (lf 129749620613158) (lf 5973286981) (lf 5973286981)) (node (lf 16040943791) (lf 118753161838628) (lf 16040943791) (lf 16040943791)) (lf 864780749122306076)) (node (node (lf 303139) (lf 1080981565829988396) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 945837291111350280) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153058960071049406) (lf 891816085010481208) (lf 1153058960071049406) (lf 1153058960071049406)) (lf 864791194952532022))) (node (node (node (lf 10403029131) (lf 918813493921415184) (lf 10403029131) (lf 10403029131)) (node (lf 12148162708) (lf 7600977402648716738632) (lf 12148162708) (lf 12148162708)) (node (lf 121510733373595) (lf 972854491231846412) (lf 121510733373595) (lf 121510733373595)) (lf 3522881)) (node (node (lf 14161207443) (lf 900819985864507416) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 909804096918732812) (lf 1581121) (lf 1581121)) (node (lf 1974503) (lf 801722101290909716) (lf 1974503) (lf 1974503)) (lf 3506559)) (node (node (lf 121506572230797) (lf 1117004868243521564) (lf 121506572230797) (lf 121506572230797)) (node (lf 120410416455883) (lf 909834889686761540) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315731) (lf 1062958370958917668) (lf 16846315731) (lf 16846315731)) (lf 107214597963820)) (node (node (lf 32438747504683) (lf 837769598329110582) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583899665) (lf 108856349081608) (lf 7583899665) (lf 7583899665)) (node (lf 3293443) (lf 1062960569982206008) (lf 3293443) (lf 3293443)) (lf 136352529596474)))) (node (node (node (node (lf 1335431) (lf 1080973872671359048) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 981897980544761934) (lf 33538124849165) (lf 33538124849165)) (node (lf 679957) (lf 118753161838600) (lf 679957) (lf 679957)) (node (lf 3375389) (lf 8707773037675025088580) (lf 3375389) (lf 3375389))) (node (node (lf 86321394720901) (lf 7527136352371890192400) (lf 86321394720901) (lf 86321394720901)) (node (lf 32439015923739) (lf 1117012568046256204) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733389981) (lf 8707664920497642422284) (lf 121510733389981) (lf 121510733389981)) (lf 3178833)) (node (node (lf 12282159239) (lf 136353266909208) (lf 12282159239) (lf 12282159239)) (node (lf 5167980613) (lf 972882532805312532) (lf 5167980613) (lf 5167980613)) (node (lf 16040943819) (lf 7748515297854340235284) (lf 16040943819) (lf 16040943819)) (lf 918823943845543952)) (node (node (lf 778267) (lf 837769590141796396) (lf 778267) (lf 778267)) (node (lf 59928551710733) (lf 990907379560972370) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007707) (lf 1062968266563715110) (lf 1007707) (lf 1007707)) (lf 878304193596047406))) (node (node (node (lf 2483200005) (lf 1080983768276009050) (lf 2483200005) (lf 2483200005)) (node (lf 1974447) (lf 7896134305132256542774) (lf 1974447) (lf 1974447)) (node (lf 135804250415303) (lf 972886377069330440) (lf 135804250415303) (lf 135804250415303)) (lf 3326245)) (node (node (lf 9731956871) (lf 8043744265628499492880) (lf 9731956871) (lf 9731956871)) (node (lf 35738222026797) (lf 129755190755423) (lf 35738222026797) (lf 35738222026797)) (node (lf 1594332549051072546) (lf 8117450174931155845132) (lf 1594332549051072546) (lf 1594332549051072546)) (lf 3490139)) (node (node (lf 3959660571) (lf 1080949679992438812) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 115455096930340) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957302051020) (lf 93462246801444) (lf 131957302051020) (lf 131957302051020)) (lf 117658683621400)) (node (node (lf 2214830105) (lf 927851479636181036) (lf 2214830105) (lf 2214830105)) (node (lf 130306960629957) (lf 882782497342062600) (lf 130306960629957) (lf 130306960629957)) (node (lf 1007711) (lf 7748515309948968140842) (lf 1007711) (lf 1007711)) (lf 109964250480712))) (node (node (node (lf 9739988966106397196292) (lf 702640709660016656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133603213615283) (lf 7527172407557188288576) (lf 133603213615283) (lf 133603213615283)) (node (lf 16711885015) (lf 7748299120674179547148) (lf 16711885015) (lf 16711885015)) (lf 3277113)) (node (node (lf 87970662170764) (lf 112155286667288) (lf 87970662170764) (lf 87970662170764)) (node (lf 105565801365660) (lf 120952655151112) (lf 105565801365660) (lf 105565801365660)) (node (lf 1941733) (lf 990873288056274964) (lf 1941733) (lf 1941733)) (lf 3187075)) (node (node (lf 51129237020685) (lf 7379535384781250838556) (lf 51129237020685) (lf 51129237020685)) (node (lf 12101460469257547055112) (lf 1062954526829281322) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8855513644349823500462) (lf 891816085010481188) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 927831143905607708)) (node (node (lf 1400995) (lf 136355548889132) (lf 1400995) (lf 1400995)) (node (lf 130855776895118) (lf 93461307228168) (lf 130855776895118) (lf 130855776895118)) (node (lf 8657969217) (lf 1062952873400696888) (lf 8657969217) (lf 8657969217)) (lf 963877534855512118))) (node (node (node (lf 13624270987) (lf 1080943082922672144) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 1117004871196311624) (lf 31339772796967) (lf 31339772796967)) (node (lf 990912328639266970) (lf 846753699786440716) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227973)) (node (node (lf 1220629) (lf 918839882200645656) (lf 1220629) (lf 1220629)) (node (lf 96718788228421268288241696) (lf 990868890211549196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974501) (lf 882786895388934164) (lf 1974501) (lf 1974501)) (lf 734172510832263184)) (node (node (lf 121506840682637) (lf 8855401011470265925660) (lf 121506840682637) (lf 121506840682637)) (node (lf 120410282221707) (lf 972885284470063172) (lf 120410282221707) (lf 120410282221707)) (node (lf 2023543) (lf 1062964968028782628) (lf 2023543) (lf 2023543)) (lf 107215269134380)) (node (node (lf 90068884478223274941366282) (lf 900825490670551104) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513271052682723344) (lf 801734195516096520) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 3211529) (lf 1062968266563715128) (lf 3211529) (lf 3211529)) (lf 927847087293972544))))))
set_option maxRecDepth 524288 in
private def p24108 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7047234551894a1542320c0730c810cbe18c832e8db30bb475946c5861a3a02361c5151d111afe10e8e8e83d300fc0f44679863239ea181c2e7060508be176822e83fb076c0fe41ff83b607fa0f9c1d903e507c60ec81f083df07640f7423185da08c21b9c31106e5078e0eb81e284ab077412a425183ba094217fc2e705fd0bf617382fc85f70b9c17d4323861a0c8a19ac30f06690cde1878336880b0c4c202446d894a11b2234c4a508d118be33c862e8cef19e433b46698cf219a230ec6790c39069e36281a68c4f1b14313469d8d8a1a72335c6c50d7d184636286108c371b1430d463f8cd618fa306c66b0c19181633586048cbb19ac32e400f8d86003a305c6c30c151b5e36c86d68d231b6434846578db2195a357c6dd0d5d1ad636e86b48da31b9c37246bb8dce1aea331c6e70cc5194637386508c671bc431945f78de217da35cc6f10d71198637886608cbf1b4432f46a38db61a8a34bc6db0d2d182636d86088d431b8435044bf8dbe12fa2f5c6df0bd51a9e36f86a68b871be42e146ef8de6170a364c6f70b851b1e37a85c28c671bbc2e144bf8d8e12fa318c6c9097d069e31881a68c5f18cc0d3462b8c5e069a2fbc62b034d003e2fb800e8be717cc00745ef8bde003a2f5c5eb001d3b26024868485470ba415142a585d20a92235c4a508d510de2538436886b129c21a437186220dc21bac31106e90dbe188836e9b33077c6cc4687862a1a1a72ac3151ca93aee0ef8eba94970c6c5254ea38a2a3a8a208c57b082139e618c8e789ce30ba47384e7d863239f2088c31502213b1e270832c84730bd411c420983be0822106c1df0419082e0ef820a9c7f0c6471f432b862a0caa193c315064d0e3618c838c870f0c641c3428f85e60a3a149c2f30525102618d840885770bc415d42b585e20ad2159c2f10565083e0ef820e84cb0784132426983c209a2205c31b08150d1e18b8346851b0bcc146429185e60a42136c1e104d9099e0f0826684d70784135421183be08421a4c31706910d1618b834486830c5c1a04343862e0d0a1c4c31907110e2e18c838a881f0c6c207430985de0c22725c5531c95391618c8e449d5b077c756419383c2064a72dc2f31cb53b160c2810a8c2f1b7430b4ec3885a3542316c62d034d3666119807d04191a1e27186869b2f0324062802c99d733ac20984250846347a675cceb083e106c6904ceb9a5a10b4710440d86361032673cce71b3210b46754ce7884a108c6734ce99d8633a42168d969d87107c20d8ce69d83070c1608ebf827e059a75ec41f1c4518a633c86288aa305142d1840308d5153e2a8854f09b910362bd840c858b0b144b38961057e250219ec58f067a113a206c0fd08193aee18c852709b90b1616289bb058226ca75cc0451ca539560238e54856f0bc415b432f87660cba525c0f3081d094e0ee8252858b0b141658a4a9d6f0c6c079840c9d6b0c6c20646038d86180a759c0b704613ac62738289097e07cc2fd86c885730bc415c4eaf8296063a756c527010a083a2adc55b0aae1372100c1db00de0802755c5e709753aa64528969011226f2753c9dd130202244624ea59d4a04d40978c569d4b32a40968c6093f723d44fd82951415190618885150c823a8e0ed807304011a0636186809d4315c42b585d69d3f073c2e28e9d894212e2625c42b083e312a74dc4cb099a16ba74cc0c307bd3a5e17785e903aa0c2274ac5e909713a4e2a582ed016e08ba36ac6e50dce1b52748c30d07460c8a747c06f1ccd3a3632586349d0f17a47434e8b826a04bc67f4e8980e607fa32dc6df0cb53a1e0ea84ba9d0b030c06f441181fa1042741c5ff0cf93a0601b83229cff19b4329c6f10ca518860d781bb01bd02c63738620815b02b400980b09cfb01ec1c44e7b8a460e241c380250b4a1372324c0cd0c9139e603d838a9cef137c73ac51b0a7939ce0228695005939c62d18145054539be17885ab0a9e175a0c9c57b01fa09a20c8c1910352064a736c1e51cd7018472cc6370bff1b842ff45f99cd613846f384df1bfe0e8c31e85f90d0213846f3830d1aae010c72c410781e2041a735c4e11bce355c02181e783ae079a083c0450302041a734c6cd0c711ac635886f10c25399e01883ab01ae0242732c1d70076088c0f44e638a2214da730c1d7042607a2366c6db0d99396672c83229cbf1a042fc8e5d8c7a079272dc59302460a4272cc359183d395e0c181089cab0f04197456d8ada15a42eb4111808e0caa085c111002a042a729c079014d39462cb85990bad1b2e03d851b07120f842b485388d570c64293808507110cb618a836706591a5607780ed037919262ae83de86530c5419445fb8bf61922346c6c30d191a4e36f86928d0b0c5419745ed8bda1a12325c6df0c9517c62f886948beb17d43554687877e0cba2f8c5f10d0d1a6618a832c8c830dcc320864e8c9b1a4c36f86ca8c871b84321410f81e2043a320c5f90d31183e36f86408a871b6c32641218db2183a08ec11d024200b229fc543098614fa727c11f023600b2726c14d0901392e1bb83de8347068c0ce85a1054a16dc724c6610de21b8a180c2e70601391e04480d89c8b05240a6838a9c8706b40d9818e83cb075c0f24e3f808e38fa720ce411c8600c401a8c509c8739045e4803b176139060198039007e2eca71fc3b7065d) (q (ReplayFast.packedGroup 6 0xa544d54f7196aa2d24766c2f105ea3b3216dc18105b53dbe03780949edb0bc417a850f0a2208440428b4e9ed706240ae894992960b0c4a44f6985e20bbc16e4f6780f208227b2c4e3077e0c9a7b1c2f505de092a7b0c4391d6d3d7e21c83651ebb13bc1a34f5b806a2b2a7accb5504462baa2bac5790ae93d5e2d085b69eab00fc0f24f53811607040b44f518bce3b4a7a7c1d31d553d360d683de9e9701fc03a83ca9e93028c0e5818e9e8f00d47a2c0631e8739640f34f418bc6166a79fc0bd017e00b279ec13f0b420a8a79dc1d51d293ce60e984ba9e1b0b440fb8f0c91270b244494f378a92159a12cce4f005a09641484e7380f2077c73940fb8246114207bc0fb01ee06f279ac5dd0b3e123c7824f3185e2052c0de4f2b893a12e2791c14b05713c5e78b8f2315220fbc5424f2387da0fdc5554f17918e22f41f588ae9e2b017478a4f098aba03341f04f01857e07dc7754eff8c9203342ae8ead04713bbe15283011dab198c3374ed180f214741064e7f9cfe08ba707c5a306fd381e02e813a996714941074a2d8b3e16da515c95502cd289e08d828c944703c41324a1d8246113a0d1c1f7034523d618d831908fd0dfe0fb8e9311ea0a920aac37f02aa120a50ac377141717142e4848303660f7a4fec5a10b3e296a4ceceed02d12556313866691eb198c32a4893827e168477781688c57185c31547d3808a029a3e8c2e90cc217dc1518113049a0a42376c0910c1a1a0a374c5bd0b6d104608b8ef084932554124841108d3073c7844411882209244aa81cf097217a46594411945a09244aa87d10822224c0e5846914463a140518a1d0a7e14bc2498e1488d325540e582490fa20f9c50e80a31c86037a208c24912aa1f443e983f507ee0fbc50e8a151446073c74f84b9096a17642f4845d1416289c0e483010cea19ac76a8a2b0b3e100c2458e0f08d61544208813d056e27f2124ceff112611a47038eff112625547688a1d08d2092450585dd133a14d4243849d1456167c7808f0488d33bfc4498469133a0b3478b446992aa3b4450e8a2d093a28ac2cf852f0bb63bfc44983e71446030c1f88a15090e1f442db86eb0dda19ac33b853f08d23a1c7098a0b08260c040ca846a88d31274515859f090e16dc37486b508a6117447a8a270806045c234843506d60cc41ee4eff9da228744aa83f51dfe28b2768c4a112a9381e1248cb394160b344ce49e39a2a10b470349558fa225547958a0b19663c8c0e984b90bce28b416789e3143a1264297853f1c29278e4aa8f2b14163c8c65981d309720b3c2f38a2d0bb2070c24b823d133a278c2988f0512aa3cac50581c31e4632cc0e984b91e1e19b432985c50fa216842cf89fd14563b440ab8a23057202ec0fa8f129e5f185c33883029e47121c4aa8f2b1416070c1678f0f0cea189c7918a1d1e62021c7974f3389e60d1a798c9551e56282c16787d111ea042c0808c59011e2672791c9551e56282c0e182cf1e453b860dd83de9967224c77089551e56282c0e18f0f0cea189c16788f5092e32cc043810102d932ce44987d1196602244ce4ee192aa3cac50581c31e1e19d4313866b059e121c7708a1d01163cbe0b6810111e93cb605881689e571f4474b4f29829a12740c74f2782ae0ada779c20d0412149c7794f25848e14fa791cf0f0cea19ac3138ee09e4317a40ea8f1f878a12e278ec1cf09423c2278dc30102d23c6631386749e1704fc7854f178486282a0a4c147029200b2785c2c91e153c5608a813a8aeb15d42eb4f138a9a08ba788c5ab05713c3e1678ee29e1b04fc785c5a105493c262f384b89d9b147410547d18fa2091c3e88ecd1126179c0e784b91dff128477f4f078bba3c1618085b71deb1b4433747d19d9a1f4c3e88a2d039e3bd450e83f507ce224c1218a23133a030c7428533030e39b40ba8099013e172c0de8e4f0a7e27ec2498e009deb3b340e78a2d057a128425c85d90bd2282c77a8893047a278c4ce853111ea071c2a58f039d6619cc36b85669deb3b3425081cf097217a450585c50bb228b415e83ef0392288c759866f0da2267416e85311dea28ac2cf848b0b6d3c060e388f49dab053476a4eff943a0fcc2848a149dfb011c1944efb8c7e1a0a77cce4f05253b364aa82bd05c6090c11d8307060a091444989e3145a070417680b707ea0fdc74384b9143a285422e86f1093623d45138a2b1d9a129c08b81411de13bde2d684848153011405442638b4e053c13182ba9deb0ddc779c15709053bc6058862c9ddf16dc776c6290dd93bae0a285a30549325664a82231b953ba610682ba9dcf138c19346118c220c02772c11702753b8e2ee83009d3b073c74e4ee1890e126c51581410b3e11ac76fc41f02cd3b760a684829db706cc06f4ed9828212442cf846c88d3121c24e8a2b0b3e100c2db84691daf19ac3754ed586ee120a769c1d30971068e2d085b703461b8c329822e9da30ddc767c1570b5a120a766c49b14560504765c10102cd187609b861d0d813ace2ef83008c23184433a4eb1828205a2747c66f06013a2600d820e9d03030c7254e7b80f602ba30dc61b0ce939b60c384b89c8f05042cf86f9880611aa37bc54d04611bd62cf846a8de7045c09c46f1890e12e2373c1a70d911b962a983e08dc30ce422746cb89be1b2a36fc1d91d611b7601a8e6c8db7) (ReplayFast.packedGroup 6 0x39b60e78e6ca02300fc0f34fb983ae3ee2723c48d1c8d401e10e90069e7b047c1494f1b80863c6a795c2c91e793ca60e78f2a9e1f070c7874e95839e3ca20e8c1d11d291b9606186e4a01f010c191500da01a0b0c1678752a01b1f9c1648756a0170b74804c2e302960aea803c06f200b144c0ff500388de0e2a50ec5931439400627584ed0bad3ffe24e84689ffb073c25a4e1980aa0d0a61fcc3f06b20d4c70c4c3f987e0d3461c4ffb836206ac0c54ff9893e103a7fbc4f106893fd602981bc9fe7072c05f81bc95d72bac02f4ff1818606f23a0c1c702711cfe39f874109b93fbe0e181c9038e21227f6c94b020223a27f5c55509b9285624d8377142a3fa625c81a9035a120c2e783de9fcf01e41074fe5839a0c22746c1811d711b0e00a869883d3075c0f48e8d0d852d4e0198b529fc706043e94fe180f208327a2c035009a3d127bac4e3008e3dd27efc0470d3127e607589f89fbb091c29d4fdb8046004c0844fd9809a1b72306c6830c1a2d3a7ebc3d31f9d3f5628e820e9fa7147429d4fd1807607927e7c05109d20cda7e6c5f30d2e3e327e5c3bf09c63b227e4c0850a4e0e327e3c01b014d3f1600d838c9f8703c40864f1381763c4a73fc0bb0a9a39fa7e0c0f308153efe2d6815705713c162ee859f1e093ef607b8eb49db706a476d4fbb8bc63b4a734c05103e10e76038839d1cd13ee611181e89f6f08546054f9980e214447cc4fb589de0d1272ec60b1cb93ece1538eac9f630a9c1074faf88c23aaa7d6c58f09b93eae28d83889f530eac06b80969f4f0e5c1b94f8d80e214447c642018a2608741004f8f8bf618c27c6c39f06e503ee2c980fa9e3700ec01a8bbe965f03ac12a8f1b03c9190e78d81e68c6f079c0f986430c6d251e2378a4a885310a457c894716c22c4401f80e3165e2cb278dc65b0c692cbe57c8b0f96c21a1c576c27f16cd251e4a3842915f21a1c0218b0f15da2b940718b2f15dd2dbe78785f70cd92cbe13f8b2d83ce18d4591c65b04a52c3e213842d1f0e2c8a585c1c31e352c2602181e4928f251c5b5842d161d251e57c81af036a2c24576818904e21a1c4a3827f15dd2c262148af9161209c4596821316152cb657c8b6105e23dcc5968b58853309fc14c4b0b9ee62d62584c271161210b45854b09965e10b45844b3193220b0c4c94b099ee62c22597c2f104262cb614e899088532be45998429165d2c661dd8f8e93f3095432e863088532b9c4fc82f105de28bc5828429163128be17882ef03020b7a4fccb2d0d0e09fc17882f305de2cc47b98b2b053a28bc166899e93ef01140798108928f0bc417982ef13ee27e41608946967b17ec3414af995f22ccc7be841b16792c667c68b4295f32be45b7842d1631395e00a802301552e8e289853696333df420d8b1896df2be45788b1116de033c01f868716ce079c31e8603159e0134096805e96df2d445c2803f0d0e0bd41778f7304962d645678561042e144c02681e716ce3db431e812d16aa180c1f9805e96a30bd4177856f04952be67be82f105e63d6c51184d304de2be45788b7b16ce2dac5a8831316b2084c0f186350c7a180c567803516de2dac17a82ef049615bc2d98b8496df1a1c026860f05e20bcc067805f16de2e8c14a82c3133d2e8e34381d905e20bcc17789a1135a07b60f681fb097d2dbe34382f505de07bc14a898895f33df45b7841b15f12d4617882f516a12e7e0228e5696df0bcc1788a2304de3d6c26284d31efa106c2138b6f173e16cc5d183c50a813e96026806295970ef45654e6988ce0dd25a6ce690a6d1b3e29b8b4d0d9d3e8e578821516b13e8601a81e49f3f182c73345f18be20dca7cec0110d313e6e09a8f469df7079c77d83229f2f06040574f9581c603945968f7d16792d2e037807116b22d2c5bb4f5b85e20bcc7acc0f104d939661f7833696ab00fc0968f4496a7013c096806296a301e41084b4f80de02425a6c63f03c92d2e17882f51693149c0428210965314541b94b07922e28f414a8a6a95d739640f2400f801e18f2565c51b1cf11a1e5a88b0716962d3434380490d0a2d2c2708b4c8d0f2ca47ad838f16962d343438b5507860ed45758b4f15962bac5a481e516512b2e5a480710c7a182c04880d715952d265948f59042a2d22343c6870b622d4a5a5c687084e2d4a343cb2916963e5c5a6804303ca18f43408f951f2e2d343438b51160e0e941c88aeb169e01140c18e7a9f2f1a1c5a88f91160d3db629b86cf0c7e078a343cb4b16a22c1c594838f1f2e2d34024868707660f045aa8b4f15d63db401d8e6500e23e6631a863d0c721a4c30586cd06e602441f785369f2f0e3c5a58b290086079431e86811f2b0c8c1ac8aca9f273c640b34f9189c23b227b8c0710c7a182c04a4b51885a2d342158b5316963dc431e860b16a13e3e2378e789ee32d2c7aa8b2896972ca417882ef1ee23d645a58b49042a2bac7c6c18705bd3e2e1e18f898ade14fa7c3c18705e20bbc16f4f85859226b27accb291ee63b347ac4f8386ce0c9a5a8c4e116a239541df83b315d62d545a780711cce2b2a5a8c425085a2d445a68f8186ce3dfe27083269efb0bc41798f7b81fa15ec136411189c20d9c0884f7989c23dde02386849d8f01247634f6d8a263db45a44f7587860caa7b8cb290442084c7b84f7385e20bd47b349ab9376))) (q (ReplayFast.packedGroup 6 0x4486266850ca23f12847fe508389a2420a88ec2cd13fd1e063c087830059446e2d08196a2331304265853a9ddf0d1c02983de8cc707041688089133918de14a863686530124194419d8a3214ea0cbc2bf03ee177c2a58655045e065c0ce8eee8cab195432986630cda0a940ca8eb2a22f178c25d511583ae0134007c00f03c9444e27183bf0a7127de0c189f690c7071443150a18ad2428282dc58d20b541862c690609e4f16b479350798bc641e280cc5a72031164e2c981228d970c643654cc987560e546524cb999920e8c1d583951971444688883a30756328a888cdeb074a32b2883c2231a7d440e1ca8de28c1b183419150dd98d2437273dc3bb1cf5387e70f8223043a350a70fcc8f042e31c2420c83b08062102634cc69220533266648397074a387a664ccc107223322634c225043608846345103a20231bc10b8c8ca203088c88342fb8276186c17d4c93a206324c8808219083631d2649c21f0426106c6494efb80863bea887c41f1975440e8818213043e323a884c41b085a336a0f4c21503d144168849104a21b074c7424dab8a22144c6d5510b9ab632b410a8daea20f08741128d40a1df441c8775109992a352410e8c76a20f08741118bdea20b372c66782151b0142ce08482768183030406f4b2980e62ca2697c4250842104c697464fa166193a881cd43043231c25dbc213176d44066a1841b1a8d43fe10c8bde99bf35f420f8cde9a7701340278d3aa1fb33fc20d8d04a19f09ec8678272a1f710b487cc41f1bc943de87b8bd108362f5a87bc42d21eb107c61b50f38746406a878cd6d083e3362575c04d15d5438616090e0a1df2edc10b8bb29f6f2f1c7db8bf0992b085c64a50ed809a39aa875ccdd025a355a735c0351cd6079a874cd21025a379a873cd731b86084c7044e3b8426384a6cecd9d1c52104c7124d9d8846106c71d4c83809e0134641457b809e01346ce40fd8af603f2872c03f17a1438e600821717c1435e6d382171aa1249649290d6a1c304fc58549ab9356239286fccad072e37da4b8c3eb12e1437665a8dbb042a35a286dc0f7081502be00b8025015d43660e980dea1af243c22b8a8aa1ab34bc20d8d22a1a7177c18150d1838e04da867c0f1021143362ef85669e07177c78150cb813602847274e5d842a3972864c1ab036e037a863c4df0a79431618b831506d13bb62cf8141092211aa4adceed0b6d23564ad829511a9430e02881f29d97125c765508da11a3c2a860c49d1db9218e0e381bf10c542fe28b8538a17b0d1422840fd81fa103a81ed03d0975225e451885d052a225a85dc1a9097142e60e784baa16f2fb41a98d74a16b096c2be50578b9e174482b50b38c160242858d03512f503d607a9044a15f0e6c69250ad81860f72522ca4514e942ae79e8258924b116c22a8924a15313c41a050a7803e006c0088e4f00ad28d608b81151469429641b882507ca20ba851c7f910020f943fe50a189be13aa84fc141027e296a4fcc4cf13f1427628f8388a137011c053509980a60d1284bc5210419425604081bca12705bc05750918022006c057508f808a02bc0118108a10f173c2e88407210d42068408612a11b39247ab508b80360d12844c5210415406616b825f2031421e12f857ca10b100c6935083803e0d12840c1410bed41fe26684d30abd40d608081c7059e125c17d86710cea185c3139034a0fb06ac2264f2784be3c9a83dc667054527e626a855e83bb07744fc507988c23ce283bc5170a750ade0a582d704ae0ada83ac1e1051d40d681a81388ddf129c723859f0d761bba839cf2b059204fc51544eb89d614327f5c5591fd541c612f82b6a0df0b3c49f506d8032009c057506b89423b4a834c5d50d2a0422833c15705bd41964e3845b11c9418e0228108a0c3096c147505f936a0a544d1444986360c5c224505d83c20c6c2bd84dca0b7096c14845a38b4605142355049a092235a82cc07d0419415e24281b108a13bb67768166a0ab04040b550538cc23c32828c2a70415413e04589349cb7095c72d504d823210da825c10112a54126080892c9e87100c21b4a45852a29124e4c3eb07e227222ffc1b1052117be03085ff0bdd0546241847d02a23ad277ac2fb1dea28b202fcf4300bd411e13b825d05bd18ae3158138a08b03e40de4ff181863fc2821c295131d3fc603b807b1fe240941ee5041990239a465b412382460a4a81fc89107da288272fc0431cbd39a62748e68a07b06ac227503b835612ea43cc3f707d621e2811c0f9204540e635d866e9cbf397c8074e5d807639745a7400380763974001499d8282267451650379b360d3c6ce416d854e09da0b5c16b032a05b281ac19b02cd40ce15382de946f298c51b8295121940c66a8835917c105d603b8174a05f061c1e35017a02e35cc1d28c78a05b40b41ae835717c940b65f683591add40ae0ab82baa053013480d50279d6a1202812c05508820d1a811c2a904d540862fe80609f8f00447e3501d9aa240745f0417582ea029a80fc07702ea02ba80ec34f1aa500ce0198be4841f0ab41074097830e02b2049c023014d000e04b80030125406e01b80611d073a0c362501982960ada80bc3a3075631c280ac079015506260e5818884ab038c12a501381c6094a575c03515d527e618989f89f330e547cc4fa980623ea278ac1c51e29) (q (ReplayFast.packedGroup 6 0x2ae21fcc4ef06810e1e1be84a5094e2a1c1f883f3155a091c45f437d805e0df41fc8a7b15760fec1c3838b002601fc22e832b15721a241f084ad08811a262e485cf0aa645921fdca7b0952129c1c783b307762bcc356834b06ca2dd456880d7009e0fec34483348d5b0ecc53d83f90d5a00bc252845f0a1a2a3c277915c8d5b29ec1fc837d07660ee45c383bb09521294356837b010a387c4e74abb94f60fe41be802f0366020c1c5838d07660ee422e8abb0d5b2e1c22f823f041a1ab255dc45f09d6143427783e094f70fe41be802f095a29ec0d98083071a117422f8ad7094a0fe422e845f151e0d6421c841b15b129ee1fc8a7b0872129422e845f151e0d341ac8ad294f70fe41be8ac31cf20e1c20d84a515762bec22083a517160d3422e8a7a95872b0c1fc837d005e106c55d831908ba117c2508fdb070a0e341ff844108a206dc56bc3e10aa613aa220c44107ae06f255ac42d16350fe61be846f08ea0fe455a845d0956117c24e8319005e2b0c1c283ff159244b42a985d69593106c55d411d870a0ffc08e810908a203c42778ac8958710b420d8b1a956b00bc1be83f9093611d418c83891cfa2b0c01283a3074a2c0c55a83ff0ada14e2564c57d09b90fe624d83f8957f400426e43f988ea11bc1be8319005e3e0c55c8b7d083e2c4c22e84ab08be12748968fdb0712154c2eb83ff070b005c014810886fb146c1fc846f070a0df41c08abf15860eac1d1802f0996117422f832715e62df4286841f1626091c0f84ac38952117c54b4abf805e2e947c1841b170d0fe628f851b0a462b0c1fc802f1f062e1c55f84ab0bae10ec55bc41b17490fe62658ab707f12b0e25484a506f2117c5544ab78ac200bc22e845f0a190fe628f85270a4600bc22e84ab08be0fe435683b3064d0fe61fc8ab70bae106c21d8b3e87f30e8c1fc841b069a0d6456c843915a51ab62528b5b166a085c4ee46a9887211bc80184d308111a967f583db07c201ec065802c8d47178c25946a1964a10945d4469f884210ac59046898d461a221b7caf7172a0dbc5c8467f8aa63a621ffc58b1f5900be270802e84ab2e8421c8ba8834b0074084402f898612a401781a5158609541c784df170e0eac1ca8af316f22c645be8b9f0d5a1aa431f86a122e22cd456483ff0a663d5458980451cf5095626f82548cbb0614137810a84ab2b0c0d2802f098612a45c3867f0d4a18d434f83fb019e2cd456483bb16f245a434d865d0b662db40c381e3042e2d6c7f38eb905360a9c589825516c52b26067917101591a9626186930d4e45a45bc8b19173e2df233fc1a515e606945c3802f095219fc1fd86a50c7e399459a467f834a19fa561c1a51706137c2d88b868cff035c568467d80f6011405544c180f602aa1b7c9f7162d069601784c50986137c8b9867b0d06457c349863f034a2b8c56483a322d2106c56b8ad908de2c645258ac31f722b120d2c4870cfa1a8433d86930c1e130c254841b034a0e8c8b483fb01ae3bec5748b3f16322cea0f8c1830fa5069626185c1095212940d285b909822e6433f83f901ae2d1c2b3837106de1b4c0038073097a194c11781f116ad45ce8b980370d8a106c7488b98a2e72b8c56480431d21457e8af8ae30b622b7a8afc67b0bda131425484a70836108c213842d17522e845928f6122be2e328b7c27f04a52e661d083a50722130c26f8b47975e2c0c5cc8b191749130626f8b46805f137c8b78b8709820eac1d3839515e62e0c5bc802f22e3061c2d98b6c805f130c58c8b7d173e1ab431f8b351cf600bc0f34b9f894a129c20280e101ca2e7c58944c1a2de13048aecb7506a62b42260d16f09822df48ae916d883e2c4a8aed16f09822df426f8b87166a2b4401a916d15e6457431a81e6a2bb0114349916916f2105c8ae8b82a2db00d425284a701ae088c73286350c7a1a9c3058405001a0242260d16f069613045c0835d15a1130626284c122d945be1a5835906ae0d3456e84c509822b4c20d8ad922db10e41a3801d1d6945ae06b915a80eb01d403d83dea2d312a4252851106dd459e03086050d49459622f912ca2c70f0c05651618bce12ca8afc04f066919fe254900f0cfe0fea1fcc4a907f145760c18e7a86eb14441ba515b806201828acc3b51ced13f617985890bad13d627e84f509b9455e2f38553097206b41f05155802e0094055504f811a413a2c7c58f089d32ce1578cb2945704fc5158f0aa2a70efc7c145738aee15cc2eb5151882e35b26bec41b1af90fe6807867f07f1453e0df81c110a5392672482a48cff1a8c33f514d83820b440448168a2970b341805149820604146cb46f781761bda5b4cb690379451e26f850c8d63040422b81390d6210da2c2c5850b06137278ac1c9052a3cbc78a51459e5e04e28a1c5e5227d37e66fc841b1bcd1b8619c86e1228306dc1f04eff9dfe092a89fc2d91fc9381e0e28e06a27b186c8694067804a0e2a032c587089d0006033800100c944ee16b8f22a273178c23084b2a26f011c89ac4e10d3144ce08280a5032144c628d838ca25f13cc2eb512da00214324f5c5490a9627aa895c4e30d3140fe81f8a0f110e0fac4454a0f87ee0fbc507503fa07e284a1a1c053068544a679d824aa24f072418051258b8e3a72308c4d10992143206cc1c90c220362891c319062a1354263853b078d) (ReplayFast.packedGroup 6 0x129c02d82bd05920b3c524880314c229b44028a671e4e0fcc7f58e991141016e08085bf033e06640d085b9094e3b2c4ad86230c2e04dc02d8a7906de0e545bc405b86b2016c5bc839522d21a6c59a83fb8c7e079a1afc38308c2178c0918255095212940cf81990b72129c5518a871242192427589f315320d7c2508487095a25f40808a2507f629c41678ecb01623a3a1fdc4a50332129c18482d3057a29644ea81f714550e0e09184a5094e2abc09184a70726285454e83830246095401783fb06de3e0c12a802f16f20d941ca83db170e154c85f4383824609542538441095616a424d8a9d0952129c5538a8b07060fcc74c88c08b5312942538aae89d7129c25284a915460fc41f98aad0cfe22fa220c12306be09542208a0b1fd1110609183938952129c553412384aa114c01784a908ba117c27583931e7616a42d284410a1a13b448f8f1714de3b4c09185c514823b7414a90b08883117c017825508ba13ac1c985a90b4a12a454284690bce12e40d4847f080210e448f897b0202125c2208b83069a2e322d4c3df07b606b419f84b90bce14321c9c4eb08a6095422e845f07261294243849b09422a3c2d28e99094a067c0cc81a112522604462810100ba04dc30a80b11d4e0592275c02f08ba117c27545a58952129455444eb8ad613aa2c5c395170d0dbe1d0841b074a0e44216836e872700bc22e832708be0954254858b0726172425585e70a1a13bc1ed8a97063e124c5c1439388be095401784a9094a06641c98a9f1e522a5c48b882d105e25dc0808249092e16942e885cf1fd6421c203857d14aa093483945a587b60f7c21c833f036612c424243938b1600bc22e832708be095425484a5063e2de41ca839707262e1c5798b832142169425181831626107c5be843907b62aa22d2c45d064e2ae47948541211e16a458985d7083e10ec5be458b88ba117c12a84a9094a2a3c542858b14160e0c7a684b88b17117422f84a9150a1294547825509560e0c77084a9150a09542d28823005e162c1c185f507b616a419f84dc8beb09541c183db087e175a2d2c31b062e205c82b83da8b1712a42c585a50bae0e0c54244b18b4a16a426e4383805e173c2ea855322590cd62a983de84ab114c19a82550706117422f8829005e12c419a802f04aa0e0c22e83270cfa114c22f882906320fc41f9831f17062c4c20b83a707522df45c385f5087203cc28d8acb008a1b2c73e84070186455c39486a489631174193845f095212945478a85070212c425c85e70d5a2a42258c4a908be117454284a5151e0e0441181af0962073c344896f0d221b92414c02f064e19f448b8f3b063200bc25484a5033206842dc8a9f152e29ac416838107fe451414a812314791a4620d8427174117d65798b0306ce3b9a1c1c6910bea095419a8319005e129425383270cfa0e0c4148a99153a29e41c085e30b2e12e476981af11660fdc54d855309ea16942eb4383894a129c23185e309723b4c0e78843150e22a44b583830116125457f80a91649210e25383f3063e21a4372c49517051a4612a84a708c22a7423083350bea095401784a5094e1a442f38aaf15620e04356c4930a5e14e45d74691866a3b4c23084a711820fd42848ab08beb095419a84a9094e2a4c55384a70952178c2308ed315020fcc45b42558952129c12a85f506ee0cd455384a7095211847dd8a81116e0fdc2838aa484ab17d41bb84a908ba117c5428255084e105c21584970b6211044bd8b871ffe1a2e88c914684ab12a42fa837708be1174542833508a61a2c12a8b8d06a62b7a345c41b083e2e0c7638b248d130c6423c8407157d19f6216842b170517d619a8453094a0d7c2fa845d125212945478319005e12a4252884315520de41ff868b0d1219f2345d15709d62acc1f083f701862312344cf3b094a29cc2548aa9005e16e419f850d1ea23c54462467d8246290a30cc0c307c117d619a845f06bd11067638ac516360d4c21c8b1486fb012434c435f88a612a425281990342129c551837d155a3d4423491570aa6179c45f897d066212e40d78921155e1184543805d020204dc30c869106be106c2138ba1070f15cc204437d894e129455784a5094e11847dd8a8707ee22fa19ac4a9094a129c1be83350776126c5518aaf08c22a1c2838aad07ee443445f4335870e142419a43fb8952129c2308aa6866b0e1c01783fb08de3e0c1b2834b0952129c2208b7d15b22e2c01b804f066a17b433d8e911cee2e92220c38706ca00bc7c1834b094a129c34484410d1e1a2c30285f5080a106c20f800500122b445898061019e035c33e8af28d13106c5ba44418952129c19a804f08362b421fdc38706fa12942538461155d0e1e1be84a9094a129c1c383fb15322a8c54383f107e62ab437288be87f711d4237838706fa121c01784a9094e12ac24e83fb08822a041f88aa50a0e2a9a220c37d070e11bc0178327090e11d4255849d07f612b41c084410aa60f6429c868907460eac5be8af3083e2c4c02290688d132adc5c34441894e0f840dd80c30bae165c46083f315150fee18c84a9094e2a4c414897307022a7450c8585122204041fd8feb07c206ec2eb43fb8332129c2be824d04be41cc529438786fa1294253838707f62a621c3c38707f711dc237837d005e12b419383f907ae13bc81281bd1592)))) (q (q (ReplayFast.packedGroup 6 0x2d2c17782f30626268417a898703da2d8407082f10c6a18e430786930d9a1114004814301ce03ac17c8b591d5a3b341058b77170a143c1c18f8d06ea14dc78982c30b3e195217ccb7b05de0bcc18989a10eea0bd44c381ed16c2038455c868705ca0a84116822b03f62d9c0f986df09d22dcc24284530872269c21b86b70d6a18bc17c86c6890b2b3c5b382f316fe04d446c4445966600ec5a582f306261dd4222868686272c3c0f6c0e116661a1c0ec82f105e60bd41778f7b15f22dec01d831301ca2c441378f5b16d6134c10581e516b218d424282c303da2622242c2f305de0b0c4d040e585e60bc47bd8b7b06262ccc3438af900762d2c0728445a22a2b3a070c0e105e2111417789ad16ce0a5446d44458d0e099457c8aed16c1038617882f3133e099457c80e116c10996599808704463e8c7668b8481c303845998b2d006a2b3a070c2f305e2267c2038b6b01c211145b040e181c20bc41798f7b04ca09bc5bd80e51621111659980050887190c1284407966608841098b851d9a2d621c9cb4d1cc90e0e1788ead1ee62ddc1cf8af087030a54471437b874a0e8466841db83b601bc2f5436f81ae39721afc6ed0d890cf628e830989be15bc29d42ff885a106c67d4255891615420cfc6bb0d6504e68408138833312747fe411d8d3202c60088fb480cb074c25a405b8d0a32e2017c02f00b602c41c18255096612ec24d81ab035a01941c0837b07be0f742e885590aaa154c85f8317067211341b78407023a204c26e406580b6095425d81ab016212cc24d848721723ce41c18e8709520c2450e8065117a2a5c254819f033216e4537897b123e2904167829505fd0c261af802f00b602c412a84b309360c2425d81af035606a479c838309520c5c2578393117a0fcc542833d106a12c42428407088611121c9c05b04aa12ec0d780b10966126c1c1802f0b0e110423883930ada0dba257c4bb035e12cc24d84a9152e209c2c3844108e2101c222c54f0bad0d7e02d8255097606bc0d580b10966126c79c8383005e12a41af858700ca110423885d7217e0e4c08e836f0a1629da1c9c363064d0dbe017805b01620954259849b06120dba1afc8bd152e0fd4555430988de0c24764835e84ab0e0c058805b0b8e17141c98255096a06a40d58483089e0d8c18442558952178c12a80b109362a5c2f38aab093a09542f1805b1d0e170425481990a5e29bc4bd82cf1e050e4e02d82550bc612a41c9811d15090e4e02d80b10706171c12a802f064e1a6424d8011096a06ac7da844e84ab016c1c18255067f17242e386e084ab00bc02d80b10706171c22482550bce178c2864255899a134419f8254870702c402d802f0952129c1c185c90bc6179c5538ab1142a2a741fa852f1182074c74c84b508de39d45d2841317590e0e02d80b10952129c2598f3909360e0c1c988b715260fd41f98aa50a0a2a021c1c05b097606b405884b3093642e4743802f06f60c241ef85550aa614e41c1836f86de162c5bc4383833e06642538a6712e624441678f0f1e323b2a1bdc32706f60d8c1ee438186120dee1bb868500921a7c350846f06bf0d7c212841f17390d7e590841316350c2618484230842104c5c1846f16f90c265c0841b084e2e742378ba884ab3fac1ed83e1070206dc2c784dc823b04745c0835915b904761ae835715a102c602d84a5094e02c4184805b005e0e0c18b84410b4a0ce419f835f0a1a3aac2f385530356073c25983df089a128c1bc837b076617341ff8255002e0472220d1170b0e41f217fcf531e320bfa033c06709b90c2602d84a7094a0c24058c0b10bc62aba058ce87094e129453890b912fa0b3c22080b10cde3c3a220c4a5094e24840cf81991d950c2602d830907060ce42218f410b490e0e25484a5070606ac0d6844f00ca17441f08aa88707445c25d85c70b92113c8a085a486770cec2ac83e086130d7c02d84a50706110418490b9094612ca220cf3903a617242e585e3096a03dc2d284a30816103c74c83e109a6111472281bc87070d7c02d802f07063ce47a781d30b96178c07b9121081d0e0e02d84a5070612cc184c5e30bce0c24547438386be016c01784a9094a0e0c25d81af095e13ac220891b117217d422d805d15b911062a9844089d712bc02d84a50bea16fc49384eb08b62b722fac4a5094e16a454345bf80b6129425383f7117e16a62c38f4089d72a34461805d124d12be02d8383097606bc1af802f094a2a3c2d288c507ee11042a98ab288830c6c2b983e107be1024207833f06f200a426e438386be00bc2e485cb0bc612bc2f385a501ee0f84205833f0a190d7e02d84a5035a445c25d85e7151e16940618309918a0fdc559425584aa2ad45be4255883645b20d0cf991cc9048e0ab8ef680b70e0c2f1835f1e52048c12a84530952129c02d81a9035606b425681d5090611fc2e685cf081a0f7c148891912f229b451f82952069016e1af838308c2178c09182550952129c25c849b00b62444484891907e20fcc491867f10ad016e12a8123070611842f1835f1e5212e424d8441005e0c9c24384530342016c15e8308888312a4253897312d625e41f883f312fe19fc43441a1805e0e0c230835f09360c9c2f18f2902460954253810103422864085836f16250686017838308c20d7c24d8327090e048c12a84530952) (q (ReplayFast.packedGroup 6 0x52c159477f8caa379a3bac0350d9d190e18a8317187e0c5c18c877f0fb21dd477d8643072238ba321cefb071e009c00c8319009e39ac06786428eeb1dfc18c8775072235e23bac3191af243143ec8317063235d402783d32036205c32488db0ee91f663ec8efb17d91f6618c83911889190e05586428f470b4c74b477fa18a2094013802b004200643c084c709aa0c54283853b104214c47144775819e3a1c12547599032100c46c40639d06018a39bc4e921851c6618a831b19d51af612281648c830c5c18c90ac88670b1c0d1416582ca1d6421984a10ee910ce3fe86410d7a203418b831908651af640687fd07ce2002320c1650eb2073c46d90a31f5e2042219d0ad07ea1c620b2c811116e0c5c18c8165101a210c4028641101210cc38c90790ff242b41f588008c83178c24d88028867050425281c110d21e8c05b854b0bb622dc1c782ed062e0c6418d8e4708061bbc35e86bb117218b432b82c908663a4c1f78e2d05a219020b2c8b710d21e8c1768315062e0c6418d88db10021cdc25480bb037e246438c88a1090e126c3bf880907960504043810102ca187c35c85f71c8e04543ec49198e6e236c400815b0056006418b831b1ea23d3c83c849b08be1fe40848809100a04041999084916f24640b188db116e1c644089079214522de48c816311b622dc40049198ffa056c18a831911eb41b465c48db862e0c643fd4869847a21a246cc31906361fa4091881c918b14c47ab48c38e2203ec39248c18a62442a434c23b10d122fe5de8bb7176522e636086291d961cda45bc3e90ff91f663ec80fb100922ce12b827290d308fc434477f893620242cf8f1d0eb20504243802b062a00641e2877f0112453430f86b908d6042420f841b18b5228678e8027062a006418c80a7079121a638c882d10020fbc406414d893a0532421c58708be1122416c55d062e0c6406683e290530c5c18c855307c5208e71c841b1c4d200e85d88f4829b053447a47fb8aa60f6a3bacf1d22451dbe2c48257051d039612b80e48ddb08fc1064147828e040c0c6416d82da09ea372cff9031511e62eb847906191b861618f568dab074c88b45178a2e14642eb46cba09623ca363c5e321711ade4f1842508463432356c4131bc91a962108d228d4310b42118d328d3f108c20d8cca8d370e9401e83228d230eac6404689807a1bb233ec071012119561d18dfe8c870e441d28cc68c630ee473a46158bc6117c79c45f58b6e17ae36a85668ba711bc07e45c18b560aea272d04f10e912de291847507150216042852704190c362b9840e85cb1334262850c854311bc207429d827e0b240b441b989222672005c00b16e206e47b4400b861a0b940058b1f057a06e417881af036a0bbc7b58afc8017002c00785b5174e3f2c18641b9837206bc2e584b6837306e45b28f7d17360a845b8826f05390c362d98baa85cb002c7c5800e854306e45b28f7d1736002c00785b317563f2c14ec41f163d06e65a082f105ea06e45ae8ecd16923dcc1508baa83730b945b8830d0d0e06e417881bb035e06d4179829d0b82267a186c22104260c345d542e5837206ec0d781b516822da41728bab09ca088c10b8afd1ee62d72172cb41035e06d40dc81bb05ca2da42728ecd16ba002c0078687042a2bf40c08f7522c60d2c06790ed15b513962e985cb0b360bcc17789aa85cb093413b400b96820b94005430d9d9a2d72005cb4115fa002c5b88f87084e2e9a005c00b17560bd47688b5d061a2d9402182131cc20a7431a8b2f0c962e6c7518b930a362c642da8ba6861b0c7457c82e580162eac0dc81bb0b9606bc0da82f30ba60bbc7668b5d16d2166c10a89aa80170bc417a8b4100162d745a48f7305432e4c1158afc80172d04021842d163e109c5d3841b17363df45b2830d0d0e076455e82e50a26085c0f286350c7a196c25f860b09ca17ac129825101d20a844fb8afd075e002c7b745eb8d0e06e40dd81af036a170613f8b688b7f15d413642a9855209b22dcc1d300f63a642e485d50ab23fc479c45a5948a24aa2c5c5dd02821244585456d88c23a1a2a7c5a720e113ae2438f3a895f0824242c07d212911162388408886f43ec87e44078ffa1fec0164383838e3cba1bdc3a9074e3302075c0eb04a50dd627c850109b90c4e26b84c90a810be617c8ca30722329217cc3a5072e378a16dcc790426325a14fc3c922620f3a148c3a306f509961128c6c849f0eac1d18cbc845700ec0d0c223034107b6297853513bd07ae54e8457122d058e26a84c70a71050e26584c30a19046e0ef823881cf0bcc08d904501cb162414840e19c3e370c6b982151981002e01d81e50c6a192c803822b0a2618e4366865b0c1e18fc0ec8e5d174607042ed80e103e6002c31840e189ce094c36480e7034d003e59980e102c6050c0f68b4b007607ac588800f01ca2d82007c68705e6003a0f5cb3303da00ec5a581630286038434382f105e6288c5b0800f84ca263c0ec824f03d61dbc007426585ea26120f6c1630286038417882ef15e22be42148f7316c22d6414e82db16d5058e2e581af080e09945b58af11f0e12e20a1c0e116662ae434382e505e60bd417781ed16c20c4c4c389a102862bc42148f7301fe2d6414e829f04562dac0c0892f0386078c0b186350c3e196c2fb80e704a5050e599803b03ca) (ReplayFast.packedGroup 6 0x4cc3f487db047a27e43d384fd0b3a065c3c0413380a208f42b0805102c6090c0b282950c82178c4fc81330b3a13f41f587dc8267014412181650c8202e41f587ef0f5a065c3c4405181ca0144099882d047e07cc39583eb0e4507ce41683ed07ee20ca099c82d0e3a205c11f83ef1041014622480b9062e0c6c3cf826901f604cc02887e90e3a1e9c40c82bf038a02dc25381170bee18bc30986c1026e04043ad814d04aa2072028c133062e09a413e802701721354108816306160c5418c87f906422fd46198c35180a076402884e903e614547c7432189b202e4015826b062a0c5c18d90f708360c841378bf9187a2fac74b805109d218dc0b244c7a1de3eda15fc145027e20740a6875a826704ac0998269062e0c6c07d827d004e02e426a82110f3e008400c802b057e017402c87e90f4e206425384c70bca07dc3c045e5862a0c5c18d8dc5083636f2263c0b702c6141c410854b098e1cdc27486470d1a3962263c02b062a006418d823119d2196408481a7029a051440e42bf8172058c13487f9025a09f401384d504221c5438e870b0e0e1364015826b062e07dc26382bf19e609bc1638db2857f0c5439b834f0c8a33c432f826f052e0afc6d844c7862a0c5c3884269804e02e426a821109b200ac18a831704da09a40b284c70bca1c5438e870b0e0e07dc321870f04fe1c466c2834f1b0d1c3e18a83171b460d3c6d045e5817209a40b284c702c600ac26c826d0032009c2f287970f4e450c02e874d014e1c443b545e5817209a40b284c702c600ac26c826d004e135410880190bca01743f487bf22861d6c053878303ee0224644827f18f517960b185e5004e135410886430e1e44fc3de81f70ee11c3e0138019014e1c3c3aa877b0e2302245da827f17711c3e0158021004e0c5400c831703ee1e043878bf7069a2fd2387c315062e09fc607834d1819190e5ff827f17e5131e01384d504221f54494879b098e135412287770a761f8c0fb8531181509a60b182950e221f6c1fb85070fc503962858162817302e4134829501ca1c3c17b86430a12092a321c269052a02e40b188430fbe0394321831b0632048c3f08315062e1f6c2018bf9187a30dc02884e9064218dc5f5470f905a1f74387823f0fc51c3e1f787108c87058c224892908c2190a072c269052a02e407282470fc5039632087dd02c641e41f587da817302e413480e50e8e1c3c32087c7062e0c6c07d87c9022e0c6409187cd0e1e20e40b181c70a161efc39780bb0ea11cbe0b185e320d60f943e140e58e8e0c6c0b1844900560c5400c864308c204343df805d21ed02ee173814116dd02e6134829502c602ec41680e501721d9c3ee40e584d20a5405d80e5047a1c42072c1630ede09a414a80bb047a1c3a05dc72f017602cc0b1802709aa0c5c18c80b701721e5c3d680e504ae1ee205dc0b30f2620a4123870b01761c8a3c9c72f0166058c01384d5062e0c643db870b0e1e039412b87930f7306c41f185cf1dd11ede0b1872f0c821e4c3d687b320f20fac3d3479382c602ec3b3c76f0f8d1d1e3b781628e5f0c5c18c879b016e02ec38890ad0fb91c662c4829284d305940b185e505fe09a2314c0b71de2453217fc2d51fc909a60b287a302ca0c6c18c8123062e09a407d87510f9a1f240df81411c8e1b043148e97057a3b2a134c4d9005600640848315063609a467487b904fe1d4417f810119f104e6252813880c700dc0314139820204e22a0c1951c9106e60dc88d90f5912a6120819f04a911f623e81a90b8a12e2208c0a710190db60e390d28483100c82641b98a9215343d9416382c606e44178411093621141b68241107910467a888a086db058c0dc882f1e3a1d9c46d883700560c5400c83190e8e0424080871906da11744128411069a0f4c68e4411862a0c5c20d8d1a8483058c0dc882f1e3a1d9c46d8837080609041b681010e8d0db618b8319063634a41e98d268483058c0dc882f1e3a20120dcc16311b620dc18c831b0e5e3d447a781b9063e209422e883d04820534422836d08060e942168cc5030634a2120c16303720c7c41287470ece06fc3978f51071e0c6418d84a302461fdc164813f048106e60dc8845029a1502120c16311b620dc12087b701760bb47a784a908ba1d1c41e84111d9506e60b1872f1e9e0e3c46d8837062a0c6418d836d1c3a429420181b88e5f058c46d883707d21cba0dcc45d1079058e0b1882f108e0c5c18c81b9215a0f9c41b41b982c620bc4ad884682c7058c1c789210f260b440b1849b108a23d41c78921108e131c26a831506321e4c29d85310796021c0dc81bf0e8d058e891816292b70fd43974163905e211c18a831b02c6124c2978e3d083638aa494c7db00ba1c423cfc2e905da1e7a47ac5db108d20e625384a5107115061c784c709aa0c5418c854111e9248e12b827492370b2475f48c3862e0c6c461473f8892190a356c5db1125133e167858a88ab108c35644498892133c22b84550e71133e285891a8893114c22484d9098e1354267873f08b620f4285881892431d9c250882e9237115c3a349199f26449a224c4490b8e0c5c18d903b089523662a588329173070c0a08166916f070483948119daa3caa406c53b079520260448b0a900b00ac00c81089007088c6b248018d3e32f23fec22319511fe62c4828e8fb3))) (q (ReplayFast.packedGroup 6 0x136411685dd03c2077c15981a9056a17142ce814b0636009400b80a70a6631a433786d10de216da116c1e103be0acc09e814b094e009c18d84d91d2e00e41768025002e201c3eb8757094a12441168717014e0084044862918fe0a1c64c422d9d2e07840ef82b302961d5c01388070922129425387d7056a167418d84d90a7a154424f831b09b23a5c0ef822d1b7614c4123880a845b3a5c01c831b09b20bb40f0822d048e202c2ed85310b6e373c14486e28aa307840ef82b3029602bc0d482b50b8a3c7a29ec31b09b2132426b81df1fba437218dc4d91d2e07840ef82cd05a20c6c3ec8756851719b4329867505da02dc0e486d90516069a299c5dd224e3c3c37f42a5852a1d12151c1cf094213d20fdc2a303f60a9227ac5e3097113663b681e104e50a26144863289ab07840b580ff04f1110e2ed8442895307843fc44a783c2077c15a82b30b9a17fa24fcd831a72085c6ca4449848a1f3a221c5eb145910463a980890e250cce8aa831302350cb624d8f3a83f707ec36f41f38626437202dc1e102260a1c1468772807300e411e805a831b06343b1858b107d063629887490b161e2a08dc1df098d016e19681e10236077c01c85c9047206cc0d6805b0052005c0f984a1031a09cc086431b8efa0b1c3f341f383e6009400b80a683e70cb40f0811b0b8a077c01c85c9047206cc15d85e30bd2016c11f81f30666403439684c909ae077c29d90dd06350cce2508e42865b078408d85c503be00e42e4823903660aec2f4805b047e132426b8017066612847fe853b08220cb41e7441185ba07840c082768667078408d85c503be00e42e4823903660aec2f482de86371e1c1f7878c8237016c01c83331d3a08fc0f084d703be0c6c1b38e87096612ec88983c1035206b408d85cf057640340f081df05be4374139876c86373a7411f81f30992009426b8017014e0c6c29d83ce8637009426b831a86673a7411f81f30992009426b84d1002e143434c833309720c6e18d838989360e32199c017004a029c0f99083035a046c2e783330352136c014802500a212b422f9027053d0cce40a871b07de207a190c01709921a6218dc4c9004a135c00b841084830224168858a80b700e4120823f00b50c660db823880b708f40f9805a85830b0c893405b89ae132429e9155004a0e2400b805a857f0f9c1fa8720848300e411e871f0072090411f882a848300e40f983ef104d07ce066855d0235067e0cf855080cf16042544039803200e416080af03e60afc120824b1cda17242e281d3030e12d406d87b10f52136c01484c909ae13441f383f10f561e941ef845d00ce3ad472642c1857e00e4120824b0f621ea41f3910d0f55090601c8241048e4552120c24100720c4a120c0390f521da426481df002e14243d2832b063e038201cc2410f5e00e424f831b0e123eec3da424189160afc3d08241063200e43b48f050a620b0201cc1f3057e1d2c16f80270ed20afc3d082410bba1ebc0a0849110121c2418c84db0052077c2078f0f00723c1433a821d0446189c76f8d4686373c7450a87b107de1eaa18cc2bf0f42071c399431781463c7412543159e3a14ea17ec247014d00e612082bf0f4217742c5803885833c743d840398f5e009c01c879c857f1da43da82430e1209143d882bf0f320784264802509ae005c1608795228614ec3a580a70a620224643827f193d0b063ca82450f62090c264802509ae077c00b91430a76029c46042bf83c21fe43da4241857a07ce0f082730f29055e2ed88c4804f055c0134039871e070c16083010cda198433a8627027e033c2d08f0b092e2c2c7838ec1043a401c03780390c9d06e62ab823882cb00d4221416386b243b20a6c34f006e013413f87370c8e1a3430186811f9e01841f48322815301ec0544051987e0d5c02840e58032169c2d584f480a30d741a88c328057108c2098e22804f07840ef85ad057500860e181c10e2d00660728051005600840138019029a1e02099c1c7227a1d02028c73f02c6118401384d5026621a41068165037201440b180190636053438e87bf0f4e450c053875b0112210c6538c8b03ee1d620a6c24106a60afa099c1b9029a158402882f701ca04cc0e390d30ce2185c17e81f3049620b40a68051038e434c338861702c6210c18a814d022a045c1fb88c2862b01442248315062e381c3a087250e4610741998de085fb01440b18449062a0c6c4218819022e43ec3a0413381ca1ce40dc8133029906e601384d5047a08340a6824302ca033c2b08051062a0c5c32081b905fa19cc36b90cd0a66435c87183591df634ec80d42fd829a177c02882cd05f90c2e6ab8dff042e36b20a6c31502c6014418d830b1bca141c21b8163005600640848843029a2102185c0e502c6141c410841b03e509060288315062e090215fc051062a0c5c1ac8de084d3438c6114241982e0d3460c41f380a20c5418b831b1bda37941a78c1c81731604120405182c6141c05c81f305ee014437e874307de09a439e40b981720144320873d048e0fac3a14269905a092a0f9c6bd00a21d0c05c8165048604ce1fb86fc81730144072873880a3014405c813302c6190483c8843004e135411e8211048e20843fa883b10661ecc199878f03ee1792099c05102c6090c0b282950c8241e42f180b90056008401380190ac2) (q (ReplayFast.packedGroup 6 0x14ac283811b01ae133c3b24165a2aa07740b2815703f30c4c05784c9004a135c00b8509065632e41c580271ffe0b7a0b2c24507ea05920eec0af057a00e43e0878503ba091416982d902ca1fac3ae85a1027e0dfa0eec0390452092c28481df22aa0c4c3c284c9002e0cac40980e106b20cca0b2c7cf0992135c29c8039045202bc3c6915504960b4c31b41139f1a193473140298bc60f7c1ed81ad0976118422f83468043008414580af083a00a43e787c507d21f0478e82e2805310740ab841d015e044c16b8039004200a43ff87ed0f0e0b0433686611e023ffc4184029804200a400f8025002e0fa42f38e9d080e1fac3c281c90bba0afa089c41d004200bc05782bd00720bb426d81e10052009400b81650ebe1d5c2a685dd0a6619b433782df014e044c32986d10536009c37b8f130ec2103c0fc859f091628b4319821d042e139c63581dd18e90596010841d04820fb405782bd08920a6c01386410cea14cc0128017014e00840e0841d007202dc01782ed03c200a43be8807011212440a0914d0c521cd424081090c4a045462a8c510242059436d4641838202bc15e86270c821df4403808909223ac2320c1130112133c284881a88930b7c0574241804202bc16f80270f0e1d7c3ff824110611076145841d08910086010828b048a1ca2010c0210e2e1c8432081c70df5190638187170bba02bc15f871305ae1c32010c7170e4202bc15e80390dfe008438182df004e14cc393866d0922133c3208f04857f02bc15e803903ee39fc180428b857e0a2c390871f07d61c6c05782bd0c861c5c39685e308c21b1c25986fb0dfe14cc243849b020219d439386271171190e74384610e590a2e1fb83ef104e20542ed828b0ffe3a1c2308834851702bc15e91270cea189c39d80af057a20d42f184611d3a12cc3af84870936040445c8830822702bc16f8027007202dc176878b0e921e1c3be84a50b3e05040e08f0f0a9a177405d866d022618cc2bf828b05261dca320c653043a3c4a31bc03903be20ac3f98535011a07dc64b46138bd23a722ffc4df0a7517ae02a8ff48bcb124433141498292062a065c0cb0059177e2ee8535059a3bd22dbc2d71245162e2708047076e0d8c1954585876e39f42618e3e89e331341ac8e2880ef01dc849409b8136037a1bac4f1225d067e0cf80b8803300641ba44b1803212c21ffc01907fd052600c81488b0700642c24577803245222adc0191df1155e00c90ca8aa300648534541803242aa29ec0191fd5137600c8f3e84b3006412c44d9803239ca26ac0190ab5129e00c8e4e805b0064016449f80321372240c73502021d5a0e8c49b03a111b610b822318f51116633821d1a6911066c48215190d0bee0e382fa883b02bc16c81e10052005c859441189020a7a18dc1b50bad0b062ee82c08057108401542a98aee111207cc0f905510c5e22f8440862b0f1404b42fd89c6454a152c019045200e46cb42898a563252143c1bf1d9508b62c18f4083e7051470741979e92028c76d418d854a1f920abc0390452092a057ce9709b207cc00b8025032e029c057831b0072077c0ab81f7191a06343ab80890e2d063601c81f70a6619b432986611e263c047868761142a1d7a0abc19702ae063411641f3832e055c243818d09b200e47a881f303ee08b624b875283e7132426b84d90a76065c0c6831b1d2e077c6dd85310fe61d8c4058f0b1daa3c3a057c197063613640ef80af03e5065e26b8309045a00e426c828703ee0c6c0ef831321ba36ec0cb9154850f055c0c6828709261faa143c4c909ae0c54116c4d900723a5c18d822903be0c5c86e4157831a13640ab822d050e14c429a87f31e3a1faa143c4d9031a08b40ab831b03c2077c143831321ba38540c182790f750a1e0ab831b09ae12841848e14845b055c18d84d90072135c0ef81f71b7208b41848dba845b077c18d803909b207dc26d802918d2060c677819722aa0f047fc8db1083a36d20cbc1df09b214d463485310146091c4154157831a0c6c26c8e97007200940ef801702ae1d5c3a981f70b42065c3b1822d05fa31a2116c5a10bba1b842a08f0682af08b40c6831b09b23a5c01c81df05121f9c0fb813f1e1a36e433386650cc2189c32b86e3229a055c38b880b08da0a1a144c22d0636136401c81df1e1e19b433786530cc219447868289082231a410b80af0936359a208c4d900723c3c33686611e1a19d431381c3031a0c6c24f841109aa1eea24fc31b1e0e16f40c682471e061fca236c31b09b2077c00b80c30cfe392c73d81f2851308b40c6831b09b200e426484d703be36e478987ed051236ec113853b06263a042084289831a136401281df002e14c463487f3014e39ec33f422d9d2e136418d818d045a00e43ab87610ea6167c0fb8f01028a065c33386650cc21d8c33586570cda11b4789853306d619fc3af422d831a0c6c26c8e970072077c11688070fe217740fb908d21c2088c6a0422d831a0c6c26c8e970072167c0a0822d0fce07dc78686670cca1984313866b0cae1b8c8a6846d02ae1c5c1b5880b0cfe0a1e78987fe845b050418d84d903be17740e18b0b22023c120c6c28703c2077c15a85c5031a121c769418d83c2077c159814b0512021c143822d0bba04f415a859d004e0c6c585849f048e063224fcf07038e1cc2144c53d050f) (ReplayFast.packedGroup 6 0x9ea1d0c3a1074e37aa2add0750ab51d8e3b1878d0752328a3cbc57308991e566ef83a31ba91e4e70083a31bd1137605784dc8f1f305c1d78c228f1b1d8c6f4478b9e3205aa393c4290e4d1e26269852509da175a37fc6ff1d7a0c4a3c1c7831325098e13181e105751e1e0228f968caf16cc32b4785859e25023c1c2cf12591e06081810500591df616789348ef72f8c72f8c248ef310b420f8e048e231734388477787460eac657477386a635aa3b8c0fd05750d461ab83511bc11dbe1ba87028edb23744da903512691dae4da8935099e270a3b4c21518051d9e166894a8567095c1594765881a33aa17dc11505f50d2676d86211d0a0d222abc55721911d8e1d083a51955084e1098bf080bf00d402f42db83020b6c171474f8e9e34f22f8c5f1042e08846c142138426302a3b0cda51a9e085c6ef4441888234f23afc2df05c6095c15d475b8eb62f7c10d8be28eb7085c1108c028e0f1a5483142db84de1c1a10cd0dd05b6086410f8d4a889331dc2248cb08eb30d648144213842630c23abc75706b20d746e04757980a0d5c60347559c76372a3a9cd611abe01ce28a80728be334d410d8d3880e701cc1e985f11fad1d466d782131bbd1d3e6c482131b291c3e3878e3506ba310a387c3510e1d1d3685b835d06a22f9a3a5c52504151d1e16882cd058e25723a2c04f009a364a3a1c38f1efd1cfe10e822316551cf629285d6888f384c2238d808e77332486f473997762f841118c228e6b087c65647338442088c6504731a2161cc410e91068e6331b410b8c8a8e5f37fc3fe8d56855b0abc39582f106ea1cac15681f28e5b0b444a444ed89da1652395c20b0412132c8454729859a0b1c52347258e4a243a393c57504f115e62bc82728e4b299414a8a388e4723f446784cf12151bde7ed8fe28dc71bdc3714721809244aa38fd0f706b243dc1a98d1b083e385a107c5190b5d0206040820e8e3b0f3c24d8fc88e37008c1044263893e098c26e471789be1c3238acc131ba60d3c6e84077808a01da2d5c25705bd0dfe298837e8b3717442e4859a8b4f169c2d580188e27198c611458f89de163a37dc2f10bae39bc37d47118a520ffa387c353189913c6278835d06ae30ea386c5170a750abe29282ae8e1716b481544c989ae132429d4125803604921a4c5eb06910abe157820a8e1315cc75a470785760b7a381c5eb068d05460a884088dff10b418946fd8a321bee2d3849e8c6f18dc5ee813118991bde7528bb102622f0a378cc5b0836317a371cea517751b868578d2a8dbf316c632839918b91b66215842d1bd11b462138d088d7b10b42158e268d73342420f8dfa8b2316442c6849e8d1b134c13645238a46175a33fc6a11c51049601181248cfb15e42d746658cca309c1a68c248ccb0d4c1ac8e028cc70d646f54633826a18ca32bcc151baa0d3c6eb464f982a0d646ea440780aa101a326cc151baa0d6c6ed464798020d646d3464593ca0a544734643811e02344324641858e226231bc135025a34ca319c12d1a29187e16682d112c505fe0bf81770379181e6b0860700e23e9a303cd6107a6357a2a6c0dd01b606f229cc84d02022182299d0431325139e258838c89a30b8c8198276831b063440744bd94de0a5452044838e320a4c276850c88f700ec33e41db969e076c303441d883a11ec66182151b8d11ee10b822319210e36291838c863711ec18d44818962120a072c2f101ca175a224c221088f087c667441d98e635dc10e8d4482a7085c6a9414f82a6053c0164407888e3cca1fec4dd01bd0ad680482b486ff05042ed82d109220dce5168ed70de90d7e26a8333854a08e2013c037074a009a195c59308190c4e86a8417084e347a15fc50b1f690a7614e89c50a5e26f214ec5310a6a29f2145c28b025f0a7409a812f19a90a765f0813117910a2e8758bec8483160c2cd41f986a60f4c027916707f907ce2f58344800b0034002809083bb12f41b941a389d212fa0b3c3c11df9059627d849e82af088c1d78e5e823700d47d2410784de041a089c27f0e6d016e13f80ea805313bc1a4402781ae0d7a010c3bb012d005e00b8021007208a412580210e521c0c29885db0072152c38680af057a0b4c38984eb0345008612280210e3e45540fc40218e1a091438b8021015e0af40f08f1d142a1bfc2998727038619d4248814102ad005e0b28021015e0af401c8017048a009c16c82d50f9e1db43dd81f3142a1f2a013c24502ca0084057803909d6009c16980290bb61e343b187f3038202247868955053900a602d8a150051016e01c80b7015e0af417684a502261e343a487790a9607040a081671ce2046c32985f700b61b6208dc0af057a078430f811a82cf02bc15e81e10cce055e313811b83ba059a089c039022617940a08531229a1fcc829861e822702bc15e80390ec607cc3a94029815e0af401c883f0fe21e2c2a585310345009e05787cf0eda0b843a785db0a62009c2f287ca802f055c2b08165071e00841e880af057a009400b8f1d142a029c014877d0e921e2c0e485dd0602133c248859f0cea3c1c33581131db100a650a8f1d0aa6007c268811b0eae201c0a08491229a187c35c8ed906d600a4407411b815e0b8c15e81e10392177418086750c4e046c3b08089092e05ac0eec0ff04ed046e0e480af057a046c2458f048237))))) (q (q (q (ReplayFast.packedGroup 6 0x17866be8d708843108421385e0805700ac411435f84ba0d7a30fc40920fe0e1a2f0c4171c411646378842d221d14de0d981bb0edd139e1ba801b003a1f120f9c5eb037a07cc063802c8127005404944e589ca1dcc5f244e5869a0d645f341238e16021409140a981523aa2234c0d721ed116e39489b5058626ba1e3c61f0ef902a632184e4801f15bc00740a788360d3461e400f8a0e003a03ac45b122d003e054800f00ea0914284823f0f9602140538593124a118c12740a9801e0e3c12380ad00ea09142f38509217211a423180970306164c13d89fa801f01d41228509001e02a41248b0714fe164c231859309ee13fc28485e7048e005c2b0856b097640b42788051035606b478d81e707f20a4c82d863907be164475d86cd0a1e1fac29b40a9801e0f2c27b84ff0a1201d412285e7048e005c2b5823f010a029c2c9892508c60f2c04280a70b2612ec0d582930b2217843f38050814f26ac3f58724801f142403a82450bce091c0078b07015a164c0e784630975003e1238f1d010e142403a8245014e118c2c989ab0e4a02a4178800f06b210a43a386f7159902a61238f1d13f61b6428480a708c615ac27b84ff002e03b432783c700f6139a053c56b1e3a13dc27f85e7097612cc0d780ed0c9e092203ac24500ea13dc27f838f0bce091c2b5823f22221e341d080a9015a008404287950e6a1f0c13d8b3080eb029c03a8509139a29fc097c7132062088c3f98ca2814f01d41238e57015a021c2f3856b1e5211a40c184290e4501d603a83cb1e3a09142b08509047e021439890650eda1c4c323851320620e4c3ba8bba80eb3c742f38247010e04bc2a98a1500ea1f740538429002a1c8e18684368db313dc27f8509010e179c78e87dd0aa6091c00b864f078e12cc8ab837908c610fc24f86fb05be1c9a327cf1d0bce0eec36c827a825f092411f856b1e3a091c7e385091f6a13dc27f82450bce005c09784630c9e0f1c25c807b035e1f4c273c4e71d4210ec189464f810e3c742f385610776126c36c87230e26193c80e82211eda143c7f08daa8e471dac30f87968db3091c00b86f705be1f8437d412f810e3c742f384bb096601440d7849b0e4603b409787ce88f310ec23c435186a2307c36c8de68e5b1cb459847f591920a5449745af8b6616d470042b1856216ba3add05f11b90b1e02e82c684271d6c10945798af21fa2367c5130d9d1fce1ac8bba8fe310b45ec47ef885a318236cc34f1bdd1b4636c86d119fd1cf67b9873d1fcd1e3e3c78bba8fdb022446a8966871701fc1c545e1849e271c53f85e122091fae0708359098d190616686408f87091c00b86fb0b9a3c8a3b0cd25025a30ea075d01301d634123a8d0d71bd51cd639a87510ec11e5e6a78efb1ba90b1e16682c711f104be3e18efb025d115622a8df88b1f163c24f83ff0f2d1fa61398f5904f502a61c780a92222060c1d040a98f1a02a488847e7868e0fe4029837907bd1f9677783f88f1b1e348818dea8fc7375472f8d4e8fc316ac13b816d04be1c4427647df87de23822d7c5250b5d03060e980c0880f0f1405643e3880e0f8a3eec553048e01d43e947db89de1c0a103c2070471157e2eb90010abd1f66211842519fd1f5e0c080ac8683164c1a08e1909e60a4a3eac55d0fa91ef6147840705191d563de87550442085c6db47bd8f7a36023eac0cd04711f3e2b7877f183e355c6f383591df51f3602280ed0206027401647cb8ade32e23e4c37d07950a9610282a4834b00440d247b58b220a3a3a8c21b044234fa195c32b1ef503be0c28fda81db418c7ed80ef01da15343e947358ea2356a132c2650f6a1cd46ad47c7836608e23e2c1590bd51cce02491348dd70c94050804a84cb1ed439982648dd30b442ed8531011e12640b586250c4e1b5c37586e90acd1f0e7458c168f8314c42ed85e48f7f08d484b47bd9a92086c6b247bb8a7a3a623dccc210b62308a07ac0f504d51ed66508d4f0446377a3a9c3a51c11177e21186a486ff100c1bf438d879e0f2c23a838c853f3c2414f444989a6177a1bac375068d111e22387b508911c7638e83ca86f735043a98d3885230a441bd8e2b075632fa3dbd10921e10ebe25583af09450a9615281b88f6b0894401421998d208623d9c40d06251ec62f68fce8f5f31641cb8d108f5b2804167894e8f57104c65d46ff9ade104c6b643759d360dd2370c5e302ce12e21c2c0af03020e1236fc38f1cbd0ebe25885d686271bfc2158312873f1b7c370839f075e3472150d00309a60a82291c49b1f75147e28f85228cf3427433c47a988de102a3d3c7a707ea0f9c44547a791220fa451046898d121a6a355c6ab01091df63be89b48cf319e42eb46ab9e121aaa2d5c27b0b5609da3d2c8e308ae275a2bec5d10b9e15f429e45e1810a0f2a1c4c389079d177e262853a81cb1784072402786b2009a247c48f0bbd02ee0e180ba8d6306fc35846bd884a1af204dc0bd01351e8623783b309860e2c01184c5081d18a60e08628894b070448c4139837e04e205dc4a501751ac608b86b08727088c1c9479f859228aa12cd07504b11e76833875e88230ee427384108f37379c1c88df48f3332a41cb8df48f271e144dd424f849e38a41d28cce8f1b0e8c1c88df68d4b1e3421286a48f1b389c2158d2087430e843c9438987120f2a07cc27701f2) (q (ReplayFast.packedGroup 6 0xf14792406f80de150c3048201059202521c0c2470701054e6d481531be106463cb819088d7227c1fb8a6887c7361410b8d9a86831bfc0de40fb868203ea1f0c03b1ee23f421ecc9bf10ea0fbc4e24387836e0f8a1bac69f100105661698158867f15242a589f086730414025433190460cc2179c1410df10b060c1870681cb0394464413d8bc613f417990791d323b4c30c847506ea22cc15587f881cb2504160885f0672178c0728247127e24ec22b82431266071c09e87f506da186c772413d926613e4280893b027a1d2417984fd0b4e12c449882df127a0e1c161840318550ce6160885f20f224d42f180e5127604f43a4824312660ce43fa82f30b1213f479e8f5d0a0213e4258893d070e100c2d3893105be0b0c1a98e0a86730b0442f82431266091c49f80e51276115c08b836d0ce21ad483c8935048e24fc1f8835310410b06285893507ee141c49f40e581ca24fc4a082c1126a41e442f813d06622092160c9410582185442f42c181ca0fdc49f40e592821d2409e824710be117c2c385e3222e3a1c2598317035e24cc24384010bae1674238893d01ca24c40a2846b0d8219dc160433188ba0ce419f872707c104f64a08505126a17542e488c9103e24e42a98559127e0fdc1f8885f126e074c79c86151da6030c29183d908a624ec243893d07ba045c20183310e0610d409e86b30d761bd240fc3ed07d6207a410c435126e100c291893c8a0b2504282893f128241e442f8821104b0fbc49c48219282154c2ae882090470ce42e485d108ba40f21ecc55d0aa60f6449a8821a0f215b412543d98aba154c2e483d91e763b4c12543d987b2154c49f83bb21b20fdc42f481f927e091c42f481d89ba175a348c6911b35157e28f855e8ffb32cc3fe481b810a1cc21a6c34d1cbd20666298c65042e3142408c8111e1d0e064dc8247070226a240bc3a51cbd20566f38efb1aad204e53e88a507de29da401c2eb05ce28c23b4c8bf1006087c3b4480f8e8a406a406c0a301d91376292820c831f072c0c78103020a1372370d0790dc1202e6ae8d9121da30923b9c77305a2259a404d0f721da33a2403c96f14ca133c54747ff83da14c455047f7a0de26e237fc43d1f790ac62ba82b10bad17be187804f0bdd046651a8909023223da26ec18509ba05ca0bec7f702fa1bfa3b2c76504ed1eae2e38f388d3f1a7c3d547f788461bfa3e7c413186d01fe888807f05f11f361b391368dfb02bc37e4451844a2f8a0cfc9af134627040cf89c287ff0ffc22847cb9eba01423c1cc3b042e30122efc5df0f051f0e2d582e28f13082c26590248f0b131c070834f083908e611c87d521511dde11e80848ee70b343c2468d854e1a34828476f872a2ca23b3c08504311d4e10b8db08e231ddc388472d87462f1a388c753196918a66e1806f1981177e16887668b2b0b3478345479fde23322a2c02906d11486706841f1a2912fe02490ce88230d8408e42fb88a6177a103c5dd229503160628206846f148411b41fb8b7607ea131c1b304c50bbe176862885731744388429f8a421e220f4c35921e5073614a82fa835315142a384be828f14fc0e683250352433c14f81471ff906a60a38e870a7e07341da83c309c60a7c0a3824b04523ff408584b3096a171c2e28fd3035206ac14982b913f61cb40f441cd853e051c29f8017049209ec13980f108220bbc2248595077a03b4022816f039910460a3824904f614fc00b824b05ea104407687cd02f205bc2f58368882314fc0a3829f04923ff41e4851b049609ec13980171fb6137c27d876f20ee417412f8fd51dfe08e40d984108edf137c0b2459587920ee628d8308858b36c410a8cae853f051c743829e839b0734177836909be1ffc2f587c300510a7e0a3853f077e0ee41258649049209ec88f81a508920da426f830900523f4c2c981b90f9e1fa20a3c33d0a7e092474b824b028e0bd414f80ed04f50a7e224853f04923a5c1258147058a165413d87e9100e3f6c7df829e8b2b092c17a85ab100e03b43fb42c58a7e092422e8e970496051c17a84492232121c1dc84ab0936192416285950e2d0b1629585ab116609cc07f824d058a1dbc3b988b71146070c3e54147839e128474e9133028e172419e83328c8b19144f34807864a433a402cc63083e33321afc25f06bd200e87f8be28fff44fc2e2844909be3f4c2c9913b0fd111a6234859086330c6414947fd8f7e175a3fbc3c90fe7146c2ff4237846e4162086c0451cae04323f3c333049512264c88997132a2664244898e8dfb1bf415c47e1982e106c60e47dd977e106c5e041e99a9e328467e8da503d237623e9c4610d8d1f1e3e38f108f9f06cc788472387b60f742e487228f973c1478385a111351f16559840315610d1e1ef83dd0ab20d1a3e1c0c70a7a0f7a3cbd02303151df63be83f507d22aaa3bec8c707ce22f23b9ca5714ba0fbc44e476f90d6260c3b6c3ef12f51dae698841f1c710f961f883e507e622ea394cb4302be2c12393c1ad09750a7e1b2829e8e4706b425c46f788363122378c1ad222d1b6601b804117911b360b981a480ff01fc7d546c994c60b3c4b640cb8a961b22063c0c7019514de15485370ede11cc86d417d883635ea0b9c17d02e606f2327c0d721d9190e06b8ac6891312240cf45e18bc2109c8a844218ae63ada015c4210055) (ReplayFast.packedGroup 6 0x3d22c2c00b0fb50ebe00583ae8aeb002c386457380163ef22afc00b0cf1147e005851e853f002c14f454d801615322a9c00b0bd5145e0058516861b002c186453d80163942257c00b095d14ce00585be89fb002c86d44e9801615ca260c00b1fe512360059000890b002c2ba40f7801603da218c00b0d2910a600585d6837b002c0de434180160d02202ceb50707002c83f85728423002c2428210827b1d1c1c140e78c2a16242f181d31e7a030c09e834701ce3b4c2e785010f52163429e43fb9f7e3a541c1c0e5059e3e1219bc00b0b32157a11bc1c311fd08361fb83eb116107e678480850d3d076e1068d0d03b6011c0fc823705eb0edc26042f187d23f3a11bcce5041a34345e78cd7006a344411b834b06c6343c7eb83fb0d1d08de1068d0d226e076e62c8bcf19ae076c68c8e6503b6346466b82230c7a182c06b8e67000e08dc1a586dc846f18f430581db1a32335c1118e67000e00ec7cc8d110756035c0028fa90c6a1a9c1068d0d09c21e5c36e8d1506a6343c7ce820d1a1a3d747af84311a2610142468f7f0766345a106cbcf19ae0d6477d81db074634620fcc1db1a3207e41c783ab074631647bc8d0c83f3033c0fc8bcf0696083411b8d0c841b0bc40fc8bcf19ae00d41a580cf06ce0d8c68a8d0f009e339427480610bfa17b419b8fd704190bc60ed8d1919ae07e45e7834b019e31641118fd919c908361e885851a2107e60fc820d03b634642708cd704463f7c62c41f9841a2f3c27082f11a2a0d740fc42f199ca033c1788d0f06a63f6466b42f1848e33f467280cf09de14348128cd704861c64575827b0a650836686820d179e033c11bd02919c908366868359179d07e667e863311b9076e2b7820d1a1a07e41c781da83f32f3c1ac81f8841b3e2c62c823706c6343c1068bcf0ade021c8ac8d110f5e077211bc56f1eca345c5e78ce5009a3dd462c820d19ae00d406b83a900c21804304861b0ece33ba106c34b179e08dc10683531a1d08de5e7835d1a290836005856f09de1c5c8a341f99df6335a0edc3911cee34420ddc00b041906d616788ca835f154c3f287fa81970bb4065411d801608dc40e40b187061d02005c74b0c421d2c21481b5035e2d440058ac115c202c41d9822b15a902c621486ff1efd002e0d786ff0852076c005874b0852138437f85d503760f7c058811d15e902c6005874b0c862b940da8687009a11d4577400b836a07e4343804d035e1d2c3218e410852138437f85d503760eac11180d71cca002c36e8f9907660d4c34c83df01622e220fccb510e961bfc2148b010e8606d40d7874b0c86390437f842905e217540dd82f501ae002c1df83b3164e2e5c1ef84fd1ec608545af872b0ac207e45c7400b8dfe10a47c088a506ba002a0d7c1af0b9612e2321c6ff0e6610a20edc3b31efd06d60da8b51168906d63a5842909c21bfc34381d90baa06ec2e581af09763b1c34c81b5160a39045738ac700220f7c59c8f95009a3ed40ed83d3166d076e18880711f9906d617a82f116921d2c21484e10dfe1a1c0d781b506fa3dfc5738643158e2cac5828e41071e0ecc39f804d1f2a062c394870103b51d2e21484e10dfe3f7a25ec4bd123d1bfe21485cb035e0d9c25d4547904e218c2a342a187660a8235dc04d019e07a2214c4290d7510e621c83f88d77188435d4429810e1bfc214421b8436439a063c0c707b91aa621c87a900461aa2342cc2f076630a22a0c42b10410c3e1ac86c483470c3c0d1421b843608843a9421b9a86086c6ae4451976611445f84387810a12bc3a59089070e175a254c09902de129c2a641dd809e07721aac3c1012d0a863d08685002600541504337809e0d5419b40c589521502012c0250189156637f855885e71234179458d8b1a42d2370c1d30dc11046270841089b31bfc26c45d189ba3bca1c3c5d1070d20b6123876686bf07841af447988f21c2237bc4230ded1f9627787e481db1bfc076482b87ea0fa4541482998da397c65145418b121502106c4850419059628181648bc31edc16085e0904f06fc0e081c3109d201640284170856317a412c41717ad208e66f84170856336a3b3c51d0bfd16762ed859c89e71d9c1e5415985b20562225c44d089613cc1a24821884a1daa40fc34f1cd22cf43624801871e14fa3d8c03503ca3f6431a83ef0f610776038803101ae077481047f589c239523cbc0d706ba1b723acc0d720511d260c284a2868706cc0d6818a83bb1a4c2f6804f07a6077419b42398faa0d0c11c47279c56313c1a78e368e2f141c3594703823e0a320ffc1ff1bf6106c6f441ff884e105c6f240698a2601a40ff46ff8b9606bc37f818309711bfe51780870dfe2be4139810a8dff172c0d78ec709751be62848733001d1aee0078f628b5f16bc6ee85b11bbd1ace26f91190cee14322b4c5d50b9217442b487168d3f0f6c11b83dc8d3740bc1e546778b32165c38b46399c4a107c692427584ea0922087c26f021d187630e8223044231fa30ecd95043e321a30dc03b042a2d3a2cec54b0a6210ca147c26f051d031624f84d50189049609284848b0f045c0df848d05e6040430e4559830603b2037c215007601bc31c81e4821f03c40f083fd02f6043a2a4c03503cd150e0c18f3a8a0b0e9406b875889fb11ec305863d1ea911d61a98b5488e30d6434d4315862a))) (q (ReplayFast.packedGroup 6 0x10466ab8ca90bf21cbc10a856f1fa636b20bdced11b5905c61b29024808305c40bd81bc807f010c36c4033808200fc01943938996130c16843799d3612321aac53d091a0b4219ac4d51bfd087610e881919c2085467a432792562a4402e88c683171e040c5431b88fa11fa186c62f0d810bf610b86ce85eb088c12241ad8ee61e4a064c56f1f123a1c88f80c91e7201940e985c7077e0f1424d8369219213ec1a48449089a292c20780fd0e0209e42ef86b681933e2488f8e870ade137c7e9853b033a146c17a83bf0936092c16d86490192142c0d981ad036e151425d81470b8e0b7c3b8844c85eb15bc26f853b1fa63a1c25a81ad05b706e412542d1801e1432023c047057344dc1b384e11caa01920bacd8d1ab243b4610404782ea138472a913706ce011c7fe90ce82eb44dc1b3804709c20ae41688e871ca605d404f83330b9e0b6c16f835f04ed0b4689b836706aa3ff215cd13706ce395c88f8092854f011c17a428987da27420d0c8970b4a0fdc39240eb8b4e14f2036c0931ca60cca035c46d088100de1e58cb901cd000e01b8cff0006315c0358d091f1616c4685406b806e33fc27080031caa315a001cbcd006e33fc27080d7161a0a2468583ab0342340c66a8223001e0914732836f0006338c1a5835d06a618d431e8ced15d6341c680865b0c1606fc2778e671d761434036806b0822166431583d5090a045427480eb19ed06861448d0b19aa00c40d04289854e15bc06b803719fe456468183970ade33542708ce3009a456c30086090c360a22153c03719fe33542b784e106ba341c17e8d0907520dbc144cfd319d900de18e8cd5179a0b4415c8ced19fe00dc1538d0b0512085c341863f16110a9e0078801054d0ae600782d105721d9c68542d186b233fa15cccff07463354153cefb19fd0a26191838f05120a9c68283a71a120a841ca8d02854f3dfc20983671a0d0a261d18cfe84eb12643c58f0e84a300f401b80431765091606b8fd10dba18f40038f9e82ef045c7a1409f801e092a04cc177013e0264253854c846f07d43ea419391be14c4073823711fe0b4424b8f070b7a3c0a09dcf2d0c59039e0078977048a41e44b4897503262594468875d02760a544a7895901ce25c209dc61512e623444ba819312ca071c1b686710c2e045c83c896908b204ec09980ff0d6a0d4c21a8f7f080210da122c97712ea219c1fb850b12d108fe29885948327090c43383f70ada25a20b3c40d0b26064a07dc6ff0031032e5e38bb304422ef2007c6f9001d01d62168cdc801f032c27f850901f6141c123801702ce249403a85e7097612cc0d581ad0936003c2b586990766163c008801507be134c207844a80eb01d453f416789fe142407d856f0a0e091c007816717b23f7c6308633047d059e0b3830c847f035c4404167801e14240b385710ad6091411f80cb09fe13dc07d856f0a0e091c00b83270d320ecc00982510a1e127c3768485220a1ed44d58dab1bfd0946123856105720a241288ccf1bfe035c0968851112e09d4387428998ee355c14580d710a2225c13a874c84a30e4c3ba8c8519520a242239011041218d414d82a70cb6094464e430d81f6458215ccbc317da0e4c62642758b261f92065c38f019503ee07d800e835f00d487240fb89fe142427b8247002e15ac2b886a70d3200540d78e9d01f506be186858d08761c1a07dc509035e141c07d837909fe142418d8699002a1a9c1d985710ad6091476385070ade13dc123801704ea1bec15c816d049109d62998274863706bc2b8856b09fe141c28484f7048e005c18d833501f703ec23143798a0e142423143358d4a091c00b84f70a1213fc2b58571063608fc1228ec70a0e15bc74e9137079a021420c89ab01ca125c35c41af89fe14247ef81af1d8e15ac2b886a509fe141c2b784f7048e005c1e68379093e121413b824884eb09dc1718274835f08fc2b8856b048a3b1c27f85090ade13dc123801702ce1a9c34c83b3002606bc19a87fb0b2610fc37d8429023a3a7409e82df03b615e410c904886371b0c23c858d061a120421d831a83bb0d4c0ee47099b7e107c6784707896210a22f8c5f10e9d13566fe84151a15032e352800e807308a401c84d4805f00bc06546e7805e1b9a177c02f05dd18ae017862a8d7b00bc3e8462d805e18b20d3c02f034d17de01785f68c5f00bc31745c3805e170a352c5091efd050e2b78143218d0bee17d86a50d7a109c6984701a08e0b8a348c18101d911ce23983408b53117c2d4425184fe0942254c4a90d211bfe292853c81eb3cc407a46cd98460eac5dd46b3982e397c5f0452183b6109429046a79f02003a34fc1851d2d1a562a98fb48d0f117479c46798c3a319a33bc90d120e0fbc42844179a5e105a321c7ed112d087640c821d0446334a319cd3318c2088c66e4621989620945ed45418632092a20cc823100a08541118418882f15043b584171a59106667a8dcd08323722254c3a50746321a005c00b0951178600585e0870f002c1c3461f801619da092c00b024917f600586b28583002c16045eb801620322ebc00b0ff9063e005818e8bab002c38345cb8016187a158c00b056114de00585368843002c21045bf80161b320b9c00b02e511e600584788b1f002c2c744e78016139a0bfc00b02fd07ce00581f28b1b002c38440f58016) (q (ReplayFast.packedGroup 6 0x10e61b0843886e312cc7c083c31d8e390424a83bf076a0dc41e9cc4708562f521b8c62103ce18d41c7807106e210ac2328c4086e301c40f386350d260e3c5ed8bd307a6122c1b844658d26183c6108bfb07a61cdc1b8827f08ca03f460844b39f023b1c1df8bc908562fba24acec71f020f0c1df8bc508562ec2233c27b04ee0b4c7bd442f9f0212ea1efc527037101ee3c6807b222102460038090806700cc66c439788ba01921cac50100710e06195831286f70edc77684671e090dbe151911f1d3a43047fd834308c6171c20783df217906be0d7820c81a7034c186431f89c20d8c1ca430b88be1a8a0d5c59306160a4c23181ab09e90c2e2c484628607125c0449054858b05040ca42b594ca0b3c4b742b390f20472133c4d104f507761cb81dc83970e943ac4197893612ca0c8c13f0b421b9a0c5c7e904cd04f609e82b30bbd043e0c58197021e090c16e410f832e091c26f819d03161fcc224853f105a090c17182b50396028c16283bf064a043c0c842c5814612841e44197848e137c0ce87f3089214fc162857501920ccc1b384ab032e0c2c1e442c58b8e091c29f80c920d63b4c1e282c48317091c3f9830303160c5429f80a309be0f0c0ce80c908921174185c15101da0c4a0c5c3031db64324123853f099217fc41682430616072c260809b0942062a185cedb05be1704137825d0dd6074c1fe430386063b6c864818901920b1626f882d048e446476d86fd0a7e0e3c3f9834b019e0d941b38243027a0dec77d8c25058a1d1436e4303848e14fc05180a1219d0a26277830a84ab090c4fd41378e5a2efa08ec11d1396048c43f850f0a16277a058c0b102b60474091887f06de02b447181011396271418f805d177e0ca45d84123933604dc4dc80b111c614344eb845702460e0481a4123823a272c4ef9079138a0c7c11e8137137204744e580b1092a238c080850d13ae115c78781950ce219b409f86af0cc226c42178507024504de284850d13ae238c08b80b1020206fc22b89df04aa04744e584951d2e0b4c4d8891b0c46185c09b805d0ada271212ac9df0162238c080850d13ae115c0ad811d1396042c121887f015a0dbc63084610a1d02c64ef80b1137204744e5824310fe142c28740b181ca02c44ef88e313360a544d480b913620b0c2ee81c7060219d4335850d13ae178c12a8f2913b502e616b88b28163238c0e380e50a1a275c08b85dd060619c433a86b50cd60a243d28487093a02c44ed899b01fe107c2d180b9136216dc4d4428993be03940e8c1cf09e904760e889c513be0a8c2b6913901ca1fdc4dc849b023a276a0e8c1d10546277a0e8c0e503a226e43fb89df023a276c50a8523051104762ee88e3037e0c0433a866b0ce21ad4286811d13ad07460e8851b13b507460e88a1505130a2443f451b91c614344eb859f031e0174284450f87e62712286c5a913bd1426121887e8a0f093412b8f2b1361048e20084030246276a1b7c36f0112272a143c7f3050d0f6e182824a850f0f6c2aa85fe83db07b414342ef82820bba09dc14102750ede78790391db1047617985bb023901e603c87bf076d13fe285873288f31bdc23c44f789a613b428f44e984fe2c8a12ccf3d04b1105e0158721082d13564e5887707ee26f20bbc2a30215047622b817680fb01f408e41a383b2068a0d7c3f31055008e00980228087010c0d744cd86a61ec203fc38f00fd063e22b85868313063c0c444cb88461fba246c897097a0fbc2d2448181d615e429e437384ae0a32155c2e305be0aac13b42878ffe27320cacf0f059e3c64143419383263a5c24080e706e6453c0078195120a214c24689150bb6237c2988089112623ec169856d04911236240849701cd12060ca89050fa6245a1b9c195120a41e448b423f8b7a08fa0cac00f122a064c12184808327003c48a88ff0326245c0e788df059a003c48a85310bb6178c25c84bb1e52121c22f89131222100c782819506e512061fb885288ff40e4787447d88c20322228c4c70e6204b410e433388ba0322065c0cb08a2088c10f8c308047008c03c833288f31f3c61c446d83920714480445986961f2a226c4970f3d112e2f481d51d8a12e2120c5e30a02090221dc7d900c110d633f86a1084a3492063d0ad002e031a128c2511e362f940188c70883301e474685eb0f0d020e7a5808303790836409820d152a0fb445a43b78b3203ac2cb873c82e33d8426681711ebe014c2df439989de05c21cac4ef05a1007e008801f003a42441fe436f81160234072430b89be0b4216ac50b028d0a9e824810b000505ee1d2868880c3307c1b78061226e01846f383591b1605ec3bf881482f7003c6f3835906de10446fa879b20521b14067867b0bda1a4c7eb817b1bde204c7da911f1f8d01861b78d5701920d2c6c580611bea0b542c582a7076e033c355830b1fb10b566f380c90caa0d2c40a4061819237fc1a580611bce0e6440a40619b1601341b78d57019237fc1a5803506c637bc1ca8fd700e61a3c6d685fb0c0a18fc03c8e6900c23e8411480cf04423d9c04f909b05aa376a0bdcdf507a21924594817a88230ef473b436f9b16003c2088d57195217e406b85051bce10648ac8dff048a0eac1b7834b06a636b46f7808509de08f4168887707661a8a20ccca91aae035c2088df50f3211ec305863d1f41) (ReplayFast.packedGroup 6 0x405c00381551a79001e06582250cf21aec6384001815e432476d8189019e02fc00080dd000e405c5f28bb302f600f40388bdf0eee2fa2003c007178e205c61d400784a2079431e86811d222efc1d58f9900de30d411e80851809000609e80af017e033c0a1803503ca1b7431e8007009a180c340827b000204d401382451d2232147638c80804f321c6cf80271d8e366a0a1c0af017e432476d8189019e050c69e80dd202e05568148d72828716cc057413d815e02fc8648edb0312039406780df02c205740ba8003021203d42d98d5a82132f8461186cd1cbe08ac60b8c1b07663e4207ac2451fb2363a06fcbbb18da43b463e40bfa1923b6c0c480e5221a091c08e83eb1d2e0b3c4db40af81be09ec13980f104863b6c06780af03a6443486c83fd017e012438880f50d2a00a415f834b0b2626ac3f140f58cca1dec407880a81bf0864121823d010a09ec13980f101be140428587c906fa073206fc21921923b6c0c480df1fb6082206fc219010a090c1328edb2192091c057854f06e602642d285030f7612f40e983e707fa2c1c19284f281bb12fc13d40b19a6e072c6a8407b80f637aa04cc2470b4a1c941f5910d097901ee0678c232052363a005c0450862002c0844057803e08f4792878d010a0e8403d84b7048602c40f0809900ae11dc3ce813d0f2902c625b8057093a423c153879d04e1015e73c84d70132128a00fc247003e04740e98e85139a0f9c4e9401f8486074c06f80bd0166030474290c91e4a007c02b84fb0b260d24149828d0b8e3b4c05890c904120dcc12440b1819e038403584c7043240a40e58c830cba405c2288f4680af007c12380d12222064c53e8a5f13d227ac1b6866d0ca608bc0fa8730803f0d2c06e83930286074c11e8057003e43240dd87ea80af091c1a580b107e2273200fc34b01ba091c0e982e501b6164c02b8f5d0aa600443818055003e01dc80f827b01e903760aa834b01ba162479e87f90b263d7427a8559081a1c7a06ec0dd02ab432438c414590360f32071c597048e0f2c1c6833680af118c028403197c600c46b280e31ad215bc6a7813506ba015c087824311fa1b5406140e381c6051439981da828b00c42128d6481c70d8c2d88d670fea00c46b28be318de038c15084131ac5038e6af81dd1ac100c601887cd18dd00c67c08ec700620efc0a240319ad200c41d985b11acd00c676381db17c6021c018841f1ac500c66b48d610a2231bc0188f8d07a210e4303403183b231bc6b0807101fe00c434b815501c6353413d816683b3013469c41559ac20c442f981d91a7105166b3842b03b503e607c89fa825311ec13d40d194ca030e06888af048e08f454889ef028a29fc1f38a850252030c1238a910a5e0924392823d121e071c72d82570e06271c1a382cd010a3cd43858a8e828b0924392823d13de091c54885dd121e071c0a282b512de0c0433a866d0cd609ac5288257138e14c41bd8a8f093616b40aa84c084d7198478689c6828b092411e89ef048e2a440e980a309421254094c9c722362942068c0d1059a271a068c90f04d629fc06785dd038e092439283010cda19840078f17142a2a3c2cf80d11d3a3a7c2e385c9056e2944775814503ea1af418c80b713dd034654785dd038e0c0433682e712de201c0a0849101a2129409485f684d70fd40078a90833b10240ff8749086d052613982770f020b7a0a3c56f00af138c02b8699002a1c842848f65028e456479d844902920c6c7678f7b0b5609aa0a4c0570e42142407e8f65082e015c2fe41478a7e0efc88c844909c6067483b80571eea45643908699002200541b74057802e14fc19283bf07861454064847d039e0d840a383d31ff60d0c02b814887a70f4c28745158a7e0efc2718fd320ee0c9423e8f3b028e0b8c16f850f04ba1f9a287c50d0e421422286c367019114262b7853f077e142428685fd00c914362848277207e14fc1df91590c9244a2284c53f077e138c7e9819d04ee043c79d900b05a9141e3bc81da899313245e884251871132621187f0873b3b0c0014075873a01d46b744af8b2610343fc43718b2610345138eb4807b00f430641cd997212bc52f81cd048e064c0e38a7d1d6619b432980cf21b2030488680b313d227ac118822f1e0601340fa901b1c3e26f20e6c247197212bc52f8193038e29f40e6845303a60304886911713d60dc478141cd997212bc52f8193039a28cc864871914fd12be8648edb03a64364060910d017a1a5402881230f0a077c0dd84af0f7e03ac1c9412f825e048e12389c9024513062e8870a8407080c2eb44bb8326040407344b383ea089a24ac2d71d5d0ffe1c9831f07fd122e1238531146d11ee13b816d0e361a32092c1250bad11ce239840e888b16247a044419b3a0dd4111817c80d711040358444882b1a7c79d43e1a19e042a1e9c26f1f850b4627082d0876b043c0a343a98ba60a421d3c73b071e0e9c15083a91d92000a1d4c3b5082a329a1d3c3a707560ea470043a7995a0e9c65543b5875610546fe439d8846109466c4371848e07b217cc789095d0856888876309be15bc31882f882bf3e041df83b507860e3c24a8ec709660dc419e83d31c82079c31e860b0c6a1a4c1ce815f042a10ac604415f87c211ec0af8c0916520fbc232c00f02390e765ed8bcb165214541e8839d17ae)))) (q (q (ReplayFast.packedGroup 6 0x1782016c057000e164c0e9802d00ca06c40db811f2192161402f91171d0e1164068405f8b26118c0d584af0ab2037202bc00700f6015c01690c9036e164c05d8463035612bc03b405780f6001c0e9834b20f2043c03c807f01b608f405d83650aa2017c03e8057139901f6067815304d201f40278e6b1ab5017e7f084d909a6017a03fc07900f6001c2c981d301360284051855b0b8e3b4c24d80db016501e60879079069601ec003910d21b201fc00f8079017d01ee00380650572432414985c706ce3ce2032c007064200b486485571df900b62c987190526118c3d5400783a6091c003802d221a432476d809901ee0474032807b06ce3e0476384e105ca184489a8463000600541ff86e5138e03941f5810111c101ee07b80b9013200b486c80bd221a001c03f807b01620d2c0978393071102c635980b11051019607b80b9013200b486c910d000e0184832834b00ca01fc05fc6b3105201ec058c245016101960168243000e03dc04c806120ca13ec2818f390b9217142e38065017e02e486490d9063e0e9c22781eb09420ecc19282a70a52433c13182de817f03dc05c8099005a436405e90c90182001c06780851b3213742698393017e0d2c2e380f900ca0184071831f089e0924209812901be3adc08480f51aa903e61b3845d095605440ff40f78172026401690d9017a030400381d30e6209946cc84d3072603dc25a8145072e17441b3819c81ef001c01680b901321cc486c8d99017e171c1c9834b09a6030404290c9019e12ac39780e3063e113c209842500063adc06f8dfd1be608ac6aa40e3800e00b404c80b90182021439d910d048e1c740f6807a817f0e4c343829e813300b4886800703a6091c05c82430b4a026425e80bf07ce12d45838367079d02fe12a80011db6030488681d3048e26ac0c685a50c8a026425e854b06960f9c58384a105be01e4192836707fa3ce412e85d90b8a0aec0fa8f130ca61b4c298856680f34434067871d01c201ac81484c6805b074c067802d06960ae406d807900ca0b0467384c921da01d203cc079000e091c12185a504aa00b415c80db03a611741b280bf058217ac25c8b070b920f9c30c84bc817f09dc20680dc80f30ae403c80db017501e603c80a3005a074c22e80db0baa02cc24d86d08167175427e843680f300b4087800701b602ec22e80b30f1a0e8403c84ab09ed02ee0e98065058210ea059c02d021e01ec06d823d000e074c22e8365139a01f47f084d3053e15cc25581fe80fb02fc871804f02a501e63c683a1163201de2ac8436805b001c0e9824701b60b9489b802d00be0b042f58077096a0d040ff405f88761b4421b80f708e500b689b8007048e090c30882e501b6074c06882550b4a0fac1f884bd160e28542dc80a1014617ac867870101f200b4207855301b9001e0e985e320f21b5430a84f5047a02e400386e101b601f402f81df00f101f612384fd0ae611bc29b83dd0705017e06d8559019e43dc3db8ce9086e037401a81e702c601341fc83991eba18d431c870900be0f440bf80110d2604b473d876f1a39001e36a85970172140427c8243047a074c27a861520f2178c123910d21b202f403e8007094212747c0855f039a172c65c8c93024626f2003c5e320f21b540e984f5048613e428080b90b2e08f486c807d017a02cc30a8349221a02ec24d8f810abe073415e800707f502ee11e848708a6091c25180e309fe046409c811d01ca0fac4d288e1136e02ec4e74139883a0d4c2634119809204644f583c7027a04e40728451119d04f64e18451121504e640181390eb6122c221413982721cc446e40dd819e178438f8808817f033c86b81e904d102ee08a80ba80f71c4c03d40b983a6091c08784df0a7617f488b8392815f14c4024c00f004d00ee5f1803b184a012461883a3015d012601d8c250ade01240578391082230a2057c03b184a3bec2118427083610b43328c2d185e30ac0b881da809300ec6128bbd074a0cf43b4842d1cbe076c1ab8665084e106c6168c2f02e230aa01dc4e1017200ec618856f028e143460a80012192120c0af86d504a900ee01d80b909c23b24057403b81722ef4111803b0092076c7aa8f9908561a1205ccf791f1630c41e085b1185d02be0ed8bbd045630a42158c2f07660a847c0852080932f8c057804907c23b1c7fe40af809213843fa832f177a08ac6144071838a23f2013ca91121a04745098071004e25b48a18a63146e071c16680b9149e16840578a7d053a124c78340af9522009c151896c804f284c08e890d02b604040df802714c63a5c1698a4f089a07dc11d89ec80e3284c4868a9100e225b408081bf092e009c5318e9705a6293c48d86230c2e02bc2d48a88815f115c3794027804e2432038ca13023a2434548914314c6071c05784a1093a01c2057c1d1152101c653e848f1519009e0e385dd05ee1b2418086750c4e25b4013806f892e4152013c96d004e0b145464027838e177417b86c9060219c430b896d004e126c03788ad01ae2a44351830b08a62a24080811721a101be2918a90804f25b453e808f023900068648edb000220b4087824709be120c34584df09f214ec37e84d30fd100060578001000e432476d818901b9001e065802706b200f40038d72807b088410f8cc0804f032c067802721da1872013c0cb019e) (q (ReplayFast.packedGroup 6 0x12c2cb8f89047616a40928269029e0074063853704420832063cf7f053e0c6c3d480c6829f07547c48e870ada3dfc2f48f3b1d2e025c2cb85a9024a09a402584531eba0a7c1548467081a053c170849d09110a7e38f81d0843b4414212821c847b0c0414f82b90d620982110c591074a0eac31c41d1809208340bdc3f50181053e0a782ba822309840448064821b274c1f780f88007027c7848325000603b402281830302043404e85af0a1608f4892855a821b000c0768181008a027c7848325021a05ec05582730a06142c27d8735004a096c11e400380060444285822103a20924583827704f6095c04b838083a30884001850b0a06044404f8f09064e025c22e81d0864f09ec0ce42218006142c088832504420e843c680970d561cd2110c109013e08a40f683288007027c1148325071e0d9c19381090652000c368839d077608842168dd50ea21a6c26843299b1e37ac40f8df0864f0d9c2858503013e3c2411e859303a2128424d80930f8616ac20585df0a0d074611e8313081a0dc426981d0864b3e2c199847d1f120ef41e2872304e202f434887b304ed0c862988144863b08a404f411d87aa3f147fb400f801e04720a3c00f028d033600780cc8293003c0a44247801e091a18dc00f08090916007824483db003c0f6423d801e08f2117c00f045d0836007820c83ff003c0ff4311801e11b2185c00f0d950c1600787fe8343003c0d041eb801e07aa0f0c00f03c1009e007802683b3003c0ec4301801e1f12172c00f05c9073600781cc833b003c0ce42e7801e16920adc00f02b50516007814485b7003c4a942d5801e2972161c00f13c10b060078aaa857f003c48e42b9801e24aa059c00f01650ade00788f2856b003c53a42b3801e234a153c00f13e9019600780648543003c51d429f801e2ac214ec00f124d0a4e0078ab2850f003c4804261801e260a121c00f154107ce0078a1a82ff003c51440d581aa41ca05ac0b7016a40120bbc427189d05760bf80e30586043a09ec03d18e1047608e81ff137e0fbc0604109827a305c00087b9027a305c3fa815d027a305c5f0800118462eec115810918360d2c1d9832882132eec09e8c1700021ce4084815d82ba04f460b800118460f0404b85b3007505765dd8003027a305c0008c2317c208ac60d82a1083e307209ec13d1846077409e8c2302ba0c747c483330936092c20487e082bb109c610413d827a16c4610413d863a04f418e852b0f1e05745f0873908461f840308171069a30620aec31d000610b460b413d982e1f842168427000627dc61040df94d6037c2858a5e81bf003c12140d3827a003c50483ef0492003c504813d14060fd45008a15140e07cc4ff8331140a11843e9817711d2252c0ef8fed022e05042cf84571c8e2c74069818e819b0334324833b02ba0f7c28180df04c2074213ac00f02b909a613480e081870bdc06142718ade0ed2038c1c900e107c600781f084d70b3c13a404f809e11d2134c42d0439098e1698307060a139a12ec56f0c3d09562b78365050d090620687b683e704f41fb8a0883bb05cc0a840bd8ade05240a884610491009e0ee8241017a009a0dcc4ab07923e220b9c56f0bf905462b780c91d0e05440b981f30a3a1bc40dc424b8ade11220d7c7d5013d05ce2b7868a82a7054c0de40318062357209bc593095e118a01fc03f026e0eac61d404388de251c7e084d3087a400c1c581731fb500fe1d28136806700fc0218032817b06bc0ee83e70179051e1f983f10165000600081468293000481f4017802e0522123c0010ced091600082d484870004235424180020f920d7c001035d08f6000848c845f00041ed421f802e1202106c00109a907fe00082b283eb00043eb41f3802e09020d0c001034103ae00b80ea80db000403641f180020b6a04fc001013d07ae000832681f7005c07d41e98002190a0f0c0010a81077e000854682cb005c0b241dd800208320a7c017029d076e00b85a683b300041ec41d3802e15f2086c0010219074600b87b4839b00043be40a9800202a2049c0010125072e00b81f2838f000420341bb80023f1a0d5c017075d067600087a6831b00047f14189800214e20bfc0010c8105ee0009014804300040104019802e00620bac0170961059e00081f082c7005c2c14161802e15da0afc001229d05760008efe812f000404b415b80023c5a0aac0011d71054e00b84a68157000405540ad800202b20a8c00104950516000885a82870004382413d80022212097c001110d04a6000888c82470004426411f800221b208cc0011095043e000887281f3000444040f7800221ba07ac0011139038e000887081bf005c24f40dd800222f206dc00110a9033e00088508183000443a40bf800222aa05ec001114d02ee00088a88173000444a40b380022242058c00110f9028e00088ae81430004441409b800221ea04cc001111101fe000886080fb000442b407b8002217203cc001109101de000886a80cb0004463405f8002213a02bc001114500b6000888e803f000442c40178002005a005c1c31dc5001e02283e0800300b40879079000e002c88690c91db60a4c2e385cd1e723b4c1218367003e1c74250875f00020922005c02d0696001c0e982b901b6017c02b80db070a002a02fc5930ae6103426984c509b61ed202bc0cf1012) (ReplayFast.packedGroup 6 0x12403880110bd2022c17f8a51047627bc046c4eb0b39022e0388011014601244b783f50f820fbc53f8a8f142a2a12038c0af0092022c15e808d014629940388ee307de19bc54280c30212035c32884b3035d023600985e30b52027c000808d00fe024c3638099046a15741238451030e011c3d940998b2e024c16b807f0a02027c000848501f607843ea826d048e00542288699030e1eca049c07f0a02027c000826705be0aac12f8395003203ac29487651c7e0872046c26f0ff203fc0578049000213fc046810917fa2fc461d8c131df609fc3748177030a255a046c4ff04de178c2d480af000202342cd84211b39023600084ff0ff2178c2d480af0b2e1a44047806b011a0382047c09f040604940e782de811b0004046850518f1023602490ed07ea3bea045c0af0002017c0458d691bbe00ec6ca804d1f36004c70980d104e63b1c22f840d1c12106c708408b813e0f1c166845b223a299480c810502060a9400c406789f21404062825b004900060ee824b1f1214ac199824508fa0af4000808b0bd23c8479d8613090e126c204808d017a0b4c1078569085208ec2bf89fd00ce0cfc2ed85f480cf0444033804b047a04ac3ee408d84aa0322045c0c90002022c0468325077206e2046c3650191022e23e82450666092c7c48e9d061214740f885190a2e06cc3af84ec810f04f4657407f84ee004a03ec037032501ee77d87831df63d141f140798a8603b2033c06704c101be74b82d30025019e03282a705de0a4a02fc27b0025012e232801f00960acc044805f053a133c14380110571017e00f80370326285415f805f07da012202fc0370326126c89c82b8809700dc0c982a3057100de01b82b9006e119429a801f011a004404f8311050e081c166866f0ca20fa41138237057d00de1fa801f80f601bc02f803700ce012c00f8079028211fc37a407b80f6012c00f840108060c5c03e40678096007c01b849100f1012e033804b00f5019e033806f802201ea033c03700f2064c24c81190642023c0a2805f013e077c10383e704d619d406d869d0c920dac21683b08097051424d8a152272036c1f580ce806f01ec1518193028a0fc43e980ce805b060413940138026034c00882488027004c01b8067005a0b6c167807f0cea012c31381f3011601ba03fc06705b60b3c2ee91270059012e025806705b601fc0bf849b2272092203fc6750c4e0b3c248830b1171019e12487d30097004c124807f00ce01240a481470c9207cc1bb804a80ff019c16d82cf005a012415b805d0bba0b0c05b80d9011607cc0a48a150095019e02485e3028e3a740f9404b856e0b6c162817e806f004c15b402d802602ca00ec5a1027e0ba400e82850506069c83d401d8b420ba42e1801d0cd20a04795401d83820642009c01d0492004400980d2803b092400e847d006e00b42f184610fa6048c0c4810b032e02640ce852f066234cc22b8128806f007412480110fa6034c09182c500fd0076124812f0292051c09185e30022026474e80d3142a01fc162802c8027012c17b83ef07ea019c89c84870026064c50b80e70f5a0cc47878a190ce219d408b86170c4e12ec0b584570039004e0098067009607241f78037036a232c47688f11d660cc42cf867511de19ac17940378026012c01b406780960fdc1fa88eb141a253400982c51421012e1fb83f504921f4c1518a0c806f0fbc1fb8037058a142c4a6403792a2284450f8f0f059e04040ca83310ce219d40cd8a250c2e189c22b806f003b035c8684013942a126c89c8a0e802315b47438f3b003a00dc1df83b301260f040098e970b5208ec229849b0942021c072913500223d74054846500960b4c1fb809b016203dc03380e281531c640db83dd001d004e2f48e970b523cec11d8e870ada007424d84a1006e0efc1e08093010e165c89a801100263d742eb8138810f121c08f80af010d024e01b8ec71d0d021e0248087128616744a682d312bd021e024808701760dfc05f40878092176c04485e518ca040448540379e760074250849b071e15b42d4803701de071c04981bb1eba102c043871f015e02a2027ce1b1a4a013c61d40a98f6e3bec31c408781de021c01b8f3b003a128424d8e870ada08ec24385a91d2e0af407280c1018e02a2060c9c1131603044e188dd022e0bb405b81c5027503be79d801d0942126c2b6823b0b5203cc077811f81ca27044c580c11386237408b82ed016e07140a0830d1c8d03be01b801d1d0e08ec12e80ee81e700dc00e8e870ada08ec2d480c701520774077c3cb010a09a2063c5891e7a3d7409b871e8153119405483f7023d02a601b8f3b003a128424d856d0b523a5c23382630e3d012e4cc88d7023e265c2cf805d031d00de79d801d0942126c1c78e8708a615b411d84870b523a5c225869101de09bc7e0825105a6098c0b982090ff200dc27287eb03ae079423280e50c6a0fdc23285db028603dc04d80b103520bac2c086ee806f067c05780e108363bec6bf401d9d0e15b42f48f3b090e16a474b8f89012e165c27c85011efe007420a844b01de09bc0d582d30bae012c07987a9197200dc0af820d0fd602bc02480a90d5a2932025c1d3004d0076743856d1efe165c79d8e97012e16a400e8f3d026e3d742c890f70f6e33a438f864e803b07542f48f3b1d2e025c743856d1efe))) (q (q (ReplayFast.packedGroup 6 0x1ce04f806b0092006c0bd8e5e8043004c004804700ee01bc11d82d91ece02b41c7808706ca000c02b80e506563cec232802100e633a408084cd1a35021e1c7808700f602bc3b08750810f00444e34077813e0154035809a80ab01dc04f40478696006c007846507ee007600880f8801f0d2c007400980aa0d2c004801d00021b7c7c4401d801201541a58087069600cc00181e51cbe18f4340801d0752028a00ec42d073d002602a800900020ccc23e840d08d203e2004c055069600cc0f3863d0c06002426480a10236339a004c03303ce18f430180550696075c1b2801d197200fc8888fb3013a0bd406b916b0c52386c00485ee803b01541b2803303ce18f4301834b008e007417a809d1945007602a834b06ca011c0018033057a09345df822b186a3ecc602801d05f9027662d8b53196d015604e815100a9028674590e8813b05cc02a401d83ce18ec32f863d0c1618d43258109177e30ec60285650ac639741008f6f016a0704408801d052d015600d80a1013a0152050c09d00360284106409d879e00cc0f3863d0d0202741e585d3014743dc2388590813b0e3c019824d07963ecc070849b01fa18e40518bd118b6027467840a3a1ea028c09690f8814711a400f40a19972174c11040878996055c21a407d81f211941fb89c680ef09d40b687d480b308143e3402f859202dc2a582ed0bb6016403b86590cce00bc0fd823080ef189c0d381271235018e056838f00be05542f882130e6a1d5410d804d026a018a033c4470016108c04340658476005202bc05d0022239200ac09f002201744c6400b802a0d9c06484e100ce002c88f819900fa3ddc76486e3051601fc11180fd0c6e0cd2005c067002a0d8c1b38e87013e3c24285800b00ee1db4130400b9d0e002c02b82b507de29ba005c0a101ba0b2c00586730dae177403285311e6d0286165800b0cea189c05083ef0606012a050c2cb001619cc36b81c30bba028c1608567092e08fa033c01506c60d9c743809f1e12142c2328067002a142c07c40158e66017c00a807f1d0e0284007c01b001e024c7d981ae81433a1c00d805f001e07440d7911f09a102760f2863d0c1618d43258e5d04023dbc2d880d4802b004c00a82d10e66017c18f806d013e08bc2f487a31e7610bc24d837880db006c04e40158e6601fc02f84e1002a14f4008809f1efe00e415182df04be0b8a00ac4f90b2e1664399807f09c2173c0ed806d0d320054299801103c10276784800e8137006c007409988ca26d43ad813311b9024e1a5801b013e19240ff407398662fd460280731869023e84c83d707950156148820c80a7117c2308f5d034a015402981cf0b7e13d2046c46101120d9478480f900ce1192035c23b00d611840448271011a023c74e84a1014a02742e385af13560964124408f88c202244e6846507ea03e2046c46100d608ec3e6845d01da092413c840d035a141a035c23b08c20224232806b00421924086406b811a1184076806b00fd023604484610f9a09240c3818106261b444d5906106e101ae16f87cd020e0b8c12b806b0113000c00d406b93561b42033c3ef13a5000e02e809f04520d2c285836506ce3c2400181cd00ce0224035830500021c72035c00100d6038440f841c81130d2c02e836506ce000c285809f1e1207340338001098e1c7418240678002027c114806701123bec61d40898af63bec038ccc101ae39aa033cd3d17e235dc80b881f1ae5017602e80110126019c0098e9705a62582033c0110476024c033808d1289019e008809304c1017611d8011009e0174025801302023a5c1698067089a07dc153406780220b5202ec4eb009e00442ed853100ba02243e083f51126004c74b82d314b60cb452a405d9d2e004411d80a10b3a004c16980f4809f07040df801e808f3bec0278dea804700045f282231875006e00d85a900ba14042f1809f004601c4000809900ce0b7c04782390136011c09c409b80021fac348805100fe03ac12f8394811f080c102816280cf16a42f1809f00021b1c0e782a30b2e13d404b8f81030a0ce43f5807f00ce023a04cc01b0b5201742f1809f004601c400082e305ba052c36381cf0546165c2c284f5012e3e04101878480db14940ba867c80bb004400d40238132017400d8e9700be166c04f8045004601b415180aa8133017400d80710f9a3a5c04c866500be00ec27c8399008a03b40bc816f01e2072a02ec01b00e2000410c80cb06ba0174223403d800200f204cc01b00e2000404f805d0a02017c01d8213008a3f0c1af82c702b9017674b8599013e00ec11a848501f500f601e8087044a35ca01dc2730025006e04c80710076006c04d805d059a015a04dc2cd1205006e01d81eb0a62006c04c809f045200046ca804d1ad2377c2a486350c1e07bc13e81a08077026400d803b035a026c16685310569026e01d80010196017c0c185b5189d006e04c809f0036026a051c5310581006e04c809f07260c7c00d80710002028c08487130a6207aa051c0990341006e2c982391eba006c7d8870281373c240ad4031800200c465782231c11026611d80711d2e0af4049809900ca0a9c0888261016e07041f9815b1e76090c50a8487052605040b48625024207ac36d409980e214c42ed83f71e760284243854b086601bc07a40939d2e022e16c801280e3) (ReplayFast.packedGroup 6 0x197c0038bf5181a2efc13f802304a600fc00680e9012a0a640ca8296800f001c1a5800b000a00fc77d4007800e000c00c87bd00160014084803f0326007c74380df052a28cc15083f70171007e001807f000e002c0098019000a00fc3de81090732014c1c98b0704761e8c0ea820d0422131a003c019000601fc01d800b000a004c1e7849b000e11e400583cf09360f2c277808f0732014c2568083072610c40de8389010205640d740198032002c002803f004e08340fc84c68033002c78d81e70c6a183c004800300fe00141c78efb00160f3c1e580a708de001a004c0050212000c5fa8c0d022630ca003ca4b1f8216a417240058026000c03f8005000e00b40764005800a05441b28172800f00140a88003000a002c01a800103ca18f430586030c6a183c0b9834b1f120e3c00f8efb00810016002838f0032004c0018007005a02b2003c00b0042001400380210016002401a81e70c76197c00180308043002c0028019000600ac01083650076012434884a907ea43b2010c02b0032002c00480030af600ec735869101ae0082015c019001600141c78009006a000c01d869103ce085431a865b005632e414886a906b200da015c03500160064004800503ce18d432d860f000600ec3488215071e00ac0108715206e0e6c1d6834f00b638c439380431c65001600c8003000a1a4401d4005801200d4001800b000a079c31e863b0d02197c018900f001213c2018cdeb1ba2366c01e8e28800b002c00480051df6366c0268070800b002c0018009006a079c31a863d0d0200c43058089000900de6e88d9b00b63892002c66306b2035c6e88d9b000a13a2018c30f198100ae6f58dd11c36044c6cd4021990e330464f8cad029a330a00fc0d7012245aa004c01f071e00240058019000600ec0fa80070032007c1c78003007607d4005802b001200d40f3863b0cbe0082015c34b003600ac00fc01f1df60024005803503ce18ec32f8019000600ec0188229006e088c10b80450832011a01bc003006a079c31a8efb007618ec32f864b05ea011420c818d00d2011a018cefb006a079c31d865f013e01e4010c2f50089007e004800b0032007c277834b0026000c01d8021006200b40dd84190faa0d12018c34b0042006c11d803503ce18f4305803700ce3ea2010c00300760d2c01a801303ce18f4305809f045e01e418382d300720e1c156401f80160144004c0210012007c1b28054803f00240108019000600ec348800b006201640ab801e806300240108019000600ec348800b0096021465c400980420d2c00d8008805714bc23240218032000c229800b01fe008477d802b0476022402c83650f7a00c202cc229000600ec348803503ce18d430782f5208100ae0098efb000600ec348803503ce18d4307809f045e0b4c17a802b00820d9417c4041990232dc651811319350086001803b00320d2c02c823b00360084119806307320104072806788ca0d2c04981ff041a0fdc1b58377021e0edc058406380b20d2c03640218696006c010405986960064001803b0d22002c009809f060e0b4c02c87eb000600ec1a5809f060e004c169802100b30abc844820b09860d52010c34b000600ec010820c8097002c00c804b05ea007a02ac52f0091007e005803503ce18f434086350cb617b400c800309520a4474890ed05e2007a025cefb006a0bd4015c1e70c6a196c0018c8f0056320428981a3003d011e0018d851b82368401e8da6808b000c6408ca3193632f401ec135053100e601b86bf0ead00de1ac835d197900ae2d88cbe80430064348800b079e00d40f3863d0c1618d432d800306b20d4c00f8e670d7e00346c2864722de368200fcc811946326c65b805b02e232ea00cc00300fd00261f88464800f108c12740038016004c00480190036000c00f827b0a1601e427d8503000d007e00080210846111a003c009003e006c1a5800304f603c40038039020a00ac12f82a502c900ae00d80031ef600dc0c1802a80730004031826503d2019a003c009003e006c001827b04b60dc40128037000e01140bc816f02c2054a01bc0010881006601b801f0476002401e80191356011c4e385030096097c0b2803900b1012e7bd8454808f26ac0308109069619341a8835b051216cc6f54019807a007c004859b008e097c02c8018808f00f40048037045a062a01ec037003e08ec01e81e30c6a192c023808d138d011e4d5810908ca002413d801f04520d2c172839303160a6c0b985af0ab212ac10a84630cc6083432b852d0796126c21f81fd023a0ac4323403d88a600dc00f823b001209ec07f850b043e00c42ae81fe806f164c12b825b003e002413d8037088a00f44e3824509f6140c012837108f200ac6ce816705ea0dd201ec34b072601447ae8e89047100de2c98033011a118a019c3950b1203ec18c40319346026408a88dc804300f4018401f80123a5c04f40098012003e13780128013004c019800f0042002400f804700e63bea00fc057006e032402a801f00f605b41958cea803f007c3ef804a8067003c01080090066079c31e868100d60c8c039c38f012e0bea035c04700362372023c0a1021230e40988bd0801f0084743800e804300240108f89077a0c5479d8001013e024c035864903b100860048047004201cc03780890012397c1c0838f012d)) (q (ReplayFast.packedGroup 4 0x164ec89dd13fa063a000c31d000a010400080610016004a000c00f000a0c7402080c9002a002c0048007060a0da401f85930002017c88f81a50051003e002831d0082002c00780610027108c015400f800a002c18e8041002a26ac01c89ab06e200ea004c0090846008a000c4fb0a06002c01c8165004a0004009800f0b9a1c0c1468017036200c415d40158a160016002801b00f9001600d8465063a0014084800b0056006400a801f0846018200fc00b005616a42f1859702e6007c013852f0b6612b440f8021005a049401e4015802a1112002c5a900360c740058005088a00dc3ad40058016006c00a875b0066001200ac039002900ce0298034804f007c2d88026802b00cc00a4041811a0052009c28f002500fe06680148003000403a4017802e004a012c025002900f611c8014807700040be4039a0c2004a01bc001205900d600084e48063081400a402d8002354a015c0011aa1009e0008d58804700046b940218002353a00fc0011ab500660008d36801b00045f8400980023602003c2e70a6226aa002c001048201fa001c00118f22fc469e85051ae50006000800300761a4403f400180163c6c002800103ca18f434086350c1e05447c4817306ca0e3c1a5900f001100160058f1b000a042400181e70c6a18f431d865b0c16) (ReplayFast.packedGroup 2 0x23a1c000805d0002019474b808b01ca01bc008800b001e117400280071f1202b40f68002800f000479d848700ae013c008832d000e0022002c0011d2e01bc00880051f1207b400640058002015c04580e500220cb4002400f8002004403e4009803a0002003c4650f2226cc4fe909f005d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24108 : (runProg 6 (evenMask 217) (s24108,get4 s24108 0) p24108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  intro h40 h42 h58 h62 h76 h84 h86 h88 h104 h106 h112 h116 h126
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u122 := (R u58 Z2965 58)
  have u57 := (R u62 (R u58 (R u42 Z2971 42) 58) 62)
  have u60 := (R u62 (R u58 (R u42 Z2977 42) 58) 62)
  have u50 := (R u62 (R u58 (R u42 Z2982 42) 58) 62)
  have u26 := (R u62 (R u58 (R u42 Z2984 42) 58) 62)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s24108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1048,(R Z5533 u26 26),Z1048,Z1048⟩,⟨Z2083,(R (R Z6781 u68 68) u92 92),Z2083,Z2083⟩,⟨Z3353,(R Z7683 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4797 u60 60) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1344,Z5762,Z1344,Z1344⟩,⟨(R Z2344 u111 111),(R Z6922 u83 83),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3639⟩,⟨⟨(R u42 Z472 42),(R Z5009 u76 76),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1630 u24 24),Z6094,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z7109 u92 92),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,Z3979⟩,⟨⟨Z714,(R Z5185 u60 60),Z714,Z714⟩,⟨Z1911,Z6551,Z1911,Z1911⟩,⟨(R u63 Z3037 63),(R Z7285 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4274 u86 86)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4580,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1094,(R Z5563 u26 26),Z1094,Z1094⟩,⟨(R u58 (R u42 Z2148 42) 58),(R (R Z6825 u68 68) u92 92),(R u58 (R u42 Z2148 42) 58),(R u58 (R u42 Z2148 42) 58)⟩,⟨Z3452,Z7754,Z3452,Z3452⟩⟩,⟨⟨Z286,Z4853,Z286,Z286⟩,⟨Z1465,(R Z5814 u60 60),Z1465,Z1465⟩,⟨(R u112 Z2389 112),(R Z6971 u92 92),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3690⟩,⟨⟨(R u79 Z556 79),(R Z5042 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u42 Z1727 42),Z6151,(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u113 Z2739 113),Z7132,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z4018⟩,⟨⟨(R u15 Z737 15),(R Z5341 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z1935 40),Z6659,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u63 (R u62 Z3128 62) 63),Z7413,(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4700,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1218 88),(R Z5630 u60 60),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2224,(R Z6852 u68 68),Z2224,Z2224⟩,Z3498⟩,⟨⟨(R u79 Z334 79),(R Z4892 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1503,(R Z5954 u68 68),Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z6999,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3741⟩,⟨⟨(R u15 Z622 15),(R (R Z5086 u60 60) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1812,(R Z6214 u82 82),Z1812,Z1812⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z7191 u82 82),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u15 Z760 15),(R Z5376 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1968,(R Z6725 u68 68),Z1968,Z1968⟩,⟨(R u63 Z3244 63),Z7448,(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4386 u26 26)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4754 u26 26),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1274,Z5711,Z1274,Z1274⟩,⟨(R u112 Z2285 112),Z6896,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3589⟩,⟨⟨Z406,(R (R Z4944 u76 76) u86 86),Z406,Z406⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z6022 u68 68),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7051 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3868⟩,⟨⟨Z691,(R Z5136 u60 60),Z691,Z691⟩,⟨Z1846,Z6410,Z1846,Z1846⟩,⟨Z2859,(R Z7240 u82 82),Z2859,Z2859⟩,Z4170⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5428 u26 26),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R (R Z6752 u68 68) u82 82) u92 92),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3295 127),(R Z7643 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4536,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1070 u86 86),(R Z5539 u26 26),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2130 u106 106),(R Z6789 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3375,Z7695,Z3375,Z3375⟩⟩,⟨⟨Z261,(R Z4817 u26 26),Z261,Z261⟩,⟨Z1356,Z5776,Z1356,Z1356⟩,⟨(R u42 Z2353 42),Z6933,(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3645⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5015 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1655 u92 92),Z6110,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z7114 u92 92),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,Z3990⟩,⟨⟨Z718,(R Z5316 u86 86),Z718,Z718⟩,⟨Z1920,Z6570,Z1920,Z1920⟩,⟨(R u127 Z3051 127),(R Z7305 u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4284 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4598,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R Z5578 u26 26),Z1129,Z1129⟩,⟨(R u42 Z2154 42),(R Z6831 u68 68),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3458,Z7761,Z3458,Z3458⟩⟩,⟨⟨Z295,Z4862,Z295,Z295⟩,⟨Z1479,(R Z5830 u60 60),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6977 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3699⟩,⟨⟨Z568,(R (R Z5049 u60 60) u76 76),Z568,Z568⟩,⟨(R Z1760 u106 106),(R (R Z6170 u82 82) u83 83),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2750,Z7146,Z2750,Z2750⟩,Z4038⟩,⟨⟨(R u79 Z742 79),(R Z5349 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1939 40),Z6675,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z3164 127),(R Z7425 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4733 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1228 88),Z5657,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2236 u111 111),(R Z6869 u68 68),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3506⟩,⟨⟨(R u79 Z343 79),(R (R Z4905 u76 76) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u62 Z1510 62),(R (R Z5963 u68 68) u82 82),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u113 Z2529 113),Z7014,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3774⟩,⟨⟨(R u79 Z646 79),(R Z5103 u26 26),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1817,(R Z6234 u83 83),Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R Z7197 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u15 Z766 15),(R Z5382 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1972 u104 104),(R (R Z6731 u68 68) u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3250 127),Z7477,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4400 u26 26)⟩⟩,⟨⟨⟨Z194,Z4762,Z194,Z194⟩,⟨Z1285,Z5722,Z1285,Z1285⟩,⟨Z2316,(R Z6902 u82 82),Z2316,Z2316⟩,Z3596⟩,⟨⟨(R u1 Z423 1),(R (R Z4968 u26 26) u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7062 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3876⟩,⟨⟨Z695,Z5148,Z695,Z695⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6474 u92 92),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u116 Z2886 116),(R Z7246 u82 82),(R u116 Z2886 116),(R u116 Z2886 116)⟩,(R Z4254 u86 86)⟩,⟨⟨(R (R Z889 u26 26) u50 50),Z5464,(R (R Z889 u26 26) u50 50),(R (R Z889 u26 26) u50 50)⟩,⟨(R u40 Z2034 40),(R (R Z6756 u68 68) u82 82),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7648 u92 92),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4548 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1075,(R Z5546 u26 26),Z1075,Z1075⟩,⟨Z2135,(R Z6814 u68 68),Z2135,Z2135⟩,⟨Z3397,Z7721,Z3397,Z3397⟩⟩,⟨⟨Z270,(R Z4823 u26 26),Z270,Z270⟩,⟨(R Z1390 u92 92),(R Z5786 u60 60),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2358 62),Z6937,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3656⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5023 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6130,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z7120,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z4000⟩,⟨⟨Z722,(R (R Z5328 u26 26) u86 86),Z722,Z722⟩,⟨(R u40 Z1925 40),Z6607,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z3062 127),(R Z7343 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4307 u60 60) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4630,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1154 u24 24),Z5598,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R Z6837 u68 68),Z2189,Z2189⟩,⟨Z3465,Z7774,Z3465,Z3465⟩⟩,⟨⟨(R Z299 u86 86),Z4868,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1491,(R Z5860 u60 60),Z1491,Z1491⟩,⟨(R u112 Z2499 112),Z6987,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3716⟩,⟨⟨Z581,(R Z5076 u86 86),Z581,Z581⟩,⟨Z1765,(R Z6190 u82 82),Z1765,Z1765⟩,⟨(R u62 Z2768 62),Z7163,(R u62 Z2768 62),(R u62 Z2768 62)⟩,(R Z4050 u76 76)⟩,⟨⟨(R u79 Z747 79),(R Z5360 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1949,(R Z6713 u68 68),Z1949,Z1949⟩,⟨(R u62 (R u58 Z3194 58) 62),Z7434,(R u62 (R u58 Z3194 58) 62),(R u62 (R u58 Z3194 58) 62)⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4741 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1257 u26 26) u57 57),(R Z5670 u60 60),(R (R Z1257 u26 26) u57 57),(R (R Z1257 u26 26) u57 57)⟩,⟨(R Z2241 u111 111),(R Z6884 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3528⟩,⟨⟨(R u40 Z357 40),(R Z4912 u76 76),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u62 Z1520 62),(R Z5991 u68 68),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u113 Z2533 113),Z7032,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3823⟩,⟨⟨(R u79 Z657 79),(R Z5110 u26 26),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z1823 40),(R Z6274 u83 83),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z2837 127),(R (R Z7228 u82 82) u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4136 u26 26)⟩,⟨⟨(R u79 Z792 79),(R Z5394 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,(R Z6738 u68 68),Z1977,Z1977⟩,⟨(R u127 Z3257 127),Z7595,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R Z4414 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4787 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5738,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2327,(R Z6907 u82 82),Z2327,Z2327⟩,Z3616⟩,⟨⟨(R u65 Z440 65),(R (R Z4974 u26 26) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6062,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z7072,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3881⟩,⟨⟨Z703,Z5157,Z703,Z703⟩,⟨Z1893,Z6514,Z1893,Z1893⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z7253 u82 82),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,(R (R Z4260 u26 26) u86 86)⟩,⟨⟨(R Z940 u20 20),(R Z5486 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z2042 40),(R (R Z6762 u68 68) u82 82),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3320,(R Z7658 u92 92),Z3320,Z3320⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1084,(R Z5553 u26 26),Z1084,Z1084⟩,⟨(R u42 Z2143 42),(R (R Z6820 u68 68) u92 92),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3436,Z7736,Z3436,Z3436⟩⟩,⟨⟨Z275,Z4838,Z275,Z275⟩,⟨(R (R (R Z1418 u20 20) u26 26) u60 60),Z5802,(R (R (R Z1418 u20 20) u26 26) u60 60),(R (R (R Z1418 u20 20) u26 26) u60 60)⟩,⟨(R u62 Z2368 62),Z6960,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3668⟩,⟨⟨(R u15 Z531 15),(R Z5030 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6146,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z7126,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z4008⟩,⟨⟨(R u15 Z730 15),(R (R Z5335 u26 26) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1930,Z6623,Z1930,Z1930⟩,⟨(R u116 Z3114 116),(R Z7357 u83 83),(R u116 Z3114 116),(R u116 Z3114 116)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4676,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1181 u83 83),(R Z5615 u60 60),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2217,(R Z6843 u68 68),Z2217,Z2217⟩,⟨Z3491,Z7833,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z309 15),Z4878,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1497,Z5915,Z1497,Z1497⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6993,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3733⟩,⟨⟨Z588,(R Z5080 u86 86),Z588,Z588⟩,⟨Z1796,(R Z6202 u82 82),Z1796,Z1796⟩,⟨(R Z2800 u126 126),(R (R Z7177 u82 82) u83 83),(R Z2800 u126 126),(R Z2800 u126 126)⟩,(R Z4084 u76 76)⟩,⟨⟨(R u79 Z752 79),(R Z5370 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1958,(R Z6718 u68 68),Z1958,Z1958⟩,⟨(R u63 Z3235 63),Z7440,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4372 u26 26)⟩⟩,⟨⟨⟨Z146,(R Z4746 u76 76),Z146,Z146⟩,⟨Z1264,Z5693,Z1264,Z1264⟩,⟨Z2251,Z6890,Z2251,Z2251⟩,Z3542⟩,⟨⟨(R Z374 u24 24),(R (R Z4939 u76 76) u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1538,(R Z6007 u68 68),Z1538,Z1538⟩,⟨(R u113 Z2537 113),(R Z7043 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3830⟩,⟨⟨Z669,Z5118,Z669,Z669⟩,⟨(R u40 Z1831 40),Z6310,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u127 Z2849 127),(R (R Z7234 u82 82) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4148⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5406 u60 60) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2019,(R Z6743 u68 68),Z2019,Z2019⟩,⟨Z3264,(R Z7635 u92 92),Z3264,Z3264⟩,Z4428⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4791 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1339 u82 82) u122 122),Z5755,(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨Z2338,(R Z6915 u82 82),Z2338,Z2338⟩,Z3620⟩,⟨⟨(R u65 Z449 65),(R Z4991 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1625,Z6078,Z1625,Z1625⟩,⟨(R u116 (R u84 Z2682 84) 116),Z7097,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,Z3886⟩,⟨⟨Z708,Z5166,Z708,Z708⟩,⟨Z1900,Z6539,Z1900,Z1900⟩,⟨(R u113 Z2956 113),(R Z7267 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4266 u86 86)⟩,⟨⟨Z1027,(R Z5510 u26 26),Z1027,Z1027⟩,⟨(R (R u40 Z2051 40) u48 48),(R (R Z6773 u68 68) u83 83),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z3326,(R Z7673 u92 92),Z3326,Z3326⟩,Z4516⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4530,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1063,(R Z5534 u26 26),Z1063,Z1063⟩,⟨(R u42 Z2084 42),(R Z6782 u68 68),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3357,Z7688,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z238 65),(R Z4811 u60 60),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1345,Z5765,Z1345,Z1345⟩,⟨(R Z2345 u111 111),(R Z6923 u83 83),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3641⟩,⟨⟨Z491,(R (R Z5010 u60 60) u76 76),Z491,Z491⟩,⟨(R Z1631 u24 24),Z6095,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z7110 u92 92),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,(R Z3986 u86 86)⟩,⟨⟨Z715,(R Z5190 u60 60),Z715,Z715⟩,⟨Z1912,Z6555,Z1912,Z1912⟩,⟨(R u127 Z3045 127),(R Z7296 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4276 u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4582 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z5564 u26 26) u60 60),Z1095,Z1095⟩,⟨(R u58 (R u42 Z2150 42) 58),(R (R Z6827 u68 68) u92 92),(R u58 (R u42 Z2150 42) 58),(R u58 (R u42 Z2150 42) 58)⟩,⟨Z3454,Z7755,Z3454,Z3454⟩⟩,⟨⟨Z288,(R Z4857 u60 60),Z288,Z288⟩,⟨Z1470,Z5823,Z1470,Z1470⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z6972 u92 92),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,Z3691⟩,⟨⟨(R u79 Z557 79),(R Z5044 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1735 u50 50),Z6154,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u113 Z2743 113),Z7133,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z4020⟩,⟨⟨(R u15 Z738 15),(R Z5342 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u40 Z1936 40),Z6666,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 Z3140 63),Z7414,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4702 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5645 u60 60),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2229,(R Z6854 u68 68),Z2229,Z2229⟩,Z3500⟩,⟨⟨(R u79 Z335 79),Z4895,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u62 Z1504 62),(R Z5955 u68 68),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u113 Z2526 113),Z7007,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3756⟩,⟨⟨(R u15 Z630 15),Z5092,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1813,(R Z6218 u82 82),Z1813,Z1813⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z7192 u82 82),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,(R Z4112 u76 76)⟩,⟨⟨(R u15 Z761 15),(R Z5377 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1969,(R Z6726 u68 68),Z1969,Z1969⟩,⟨(R u63 Z3247 63),Z7451,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4388 u26 26)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4757,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1280,Z5714,Z1280,Z1280⟩,⟨(R (R Z2292 u76 76) u106 106),Z6897,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3591⟩,⟨⟨(R u1 Z414 1),(R (R Z4949 u76 76) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z6023 u68 68),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u113 Z2573 113),(R (R Z7056 u83 83) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3873⟩,⟨⟨Z692,Z5138,Z692,Z692⟩,⟨(R u116 Z1847 116),Z6411,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u40 Z2862 40),(R Z7242 u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z4178⟩,⟨⟨(R (R (R Z886 u20 20) u26 26) u50 50),(R (R Z5429 u26 26) u60 60),(R (R (R Z886 u20 20) u26 26) u50 50),(R (R (R Z886 u20 20) u26 26) u50 50)⟩,⟨(R Z2029 u111 111),(R (R Z6753 u68 68) u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7644 u92 92),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4542,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1071 u86 86),(R (R Z5540 u26 26) u60 60),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2131 u106 106),(R Z6791 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3378,Z7699,Z3378,Z3378⟩⟩,⟨⟨Z262,(R Z4818 u26 26),Z262,Z262⟩,⟨Z1361,(R Z5777 u60 60),Z1361,Z1361⟩,⟨(R u62 (R u42 Z2354 42) 62),(R Z6934 u92 92),(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,Z3647⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5016 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1659,Z6118,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z7116 u92 92),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,Z3992⟩,⟨⟨Z719,(R Z5317 u86 86),Z719,Z719⟩,⟨Z1922,Z6579,Z1922,Z1922⟩,⟨(R u127 Z3056 127),(R (R Z7338 u83 83) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4610,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,(R (R Z5579 u26 26) u60 60),Z1141,Z1141⟩,⟨(R u58 (R u42 Z2155 42) 58),(R Z6833 u68 68),(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,⟨Z3460,Z7764,Z3460,Z3460⟩⟩,⟨⟨(R Z296 u86 86),Z4863,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1480,(R Z5835 u60 60),Z1480,Z1480⟩,⟨(R u112 Z2492 112),(R Z6978 u92 92),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3703⟩,⟨⟨Z573,(R (R Z5054 u60 60) u76 76),Z573,Z573⟩,⟨Z1761,(R Z6174 u82 82),Z1761,Z1761⟩,⟨Z2753,Z7150,Z2753,Z2753⟩,Z4040⟩,⟨⟨(R u79 Z743 79),(R (R Z5350 u60 60) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1940 40),Z6682,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u127 Z3165 127),(R Z7426 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4338⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4735 u76 76) u86 86),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5661 u60 60),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2237 u111 111),(R Z6870 u68 68),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3517⟩,⟨⟨(R u79 Z344 79),(R (R Z4907 u26 26) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1514,(R (R Z5966 u68 68) u83 83),Z1514,Z1514⟩,⟨(R u113 Z2530 113),Z7022,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3810⟩,⟨⟨(R u79 Z647 79),(R Z5104 u26 26),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1818,(R Z6250 u83 83),Z1818,Z1818⟩,⟨(R u63 Z2815 63),(R Z7200 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4130⟩,⟨⟨(R u79 Z786 79),(R Z5387 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1973 u104 104),(R Z6733 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z3252 127),Z7481,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4402 u26 26)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4766 u60 60),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1286,(R Z5723 u60 60),Z1286,Z1286⟩,⟨Z2318,(R Z6904 u82 82),Z2318,Z2318⟩,Z3613⟩,⟨⟨(R u1 Z426 1),(R (R Z4969 u26 26) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6038 u83 83),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7063 u83 83),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3878⟩,⟨⟨Z696,Z5151,Z696,Z696⟩,⟨Z1871,Z6494,Z1871,Z1871⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7248 u82 82),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,(R Z4256 u86 86)⟩,⟨⟨Z934,Z5465,Z934,Z934⟩,⟨(R u40 Z2036 40),(R (R Z6758 u68 68) u82 82),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3317,(R Z7650 u92 92),Z3317,Z3317⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4554,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1081,(R Z5548 u26 26),Z1081,Z1081⟩,⟨(R u58 (R u42 Z2139 42) 58),(R Z6816 u68 68),(R u58 (R u42 Z2139 42) 58),(R u58 (R u42 Z2139 42) 58)⟩,⟨Z3432,Z7725,Z3432,Z3432⟩⟩,⟨⟨Z271,(R (R Z4824 u26 26) u60 60),Z271,Z271⟩,⟨(R (R Z1392 u83 83) u92 92),Z5790,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u62 (R u42 Z2365 42) 62),Z6940,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,Z3661⟩,⟨⟨Z512,(R Z5024 u76 76),Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6131,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z7122,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z4002⟩,⟨⟨Z723,(R (R Z5329 u26 26) u86 86),Z723,Z723⟩,⟨(R u40 Z1926 40),Z6610,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z3063 127),(R Z7344 u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4308 u60 60) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4640,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1158 88),Z5608,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2209,(R Z6839 u68 68),Z2209,Z2209⟩,⟨Z3467,Z7785,Z3467,Z3467⟩⟩,⟨⟨Z300,Z4870,Z300,Z300⟩,⟨Z1494,(R Z5866 u60 60),Z1494,Z1494⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6988,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,Z3718⟩,⟨⟨Z582,(R Z5077 u86 86),Z582,Z582⟩,⟨Z1770,(R Z6194 u82 82),Z1770,Z1770⟩,⟨Z2769,Z7165,Z2769,Z2769⟩,(R Z4062 u76 76)⟩,⟨⟨(R u79 Z748 79),(R (R Z5361 u60 60) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1955,(R (R Z6714 u68 68) u82 82),Z1955,Z1955⟩,⟨(R u62 (R u58 Z3195 58) 62),Z7435,(R u62 (R u58 Z3195 58) 62),(R u62 (R u58 Z3195 58) 62)⟩,Z4360⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4742 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1259 u26 26) u57 57),Z5674,(R (R Z1259 u26 26) u57 57),(R (R Z1259 u26 26) u57 57)⟩,⟨Z2242,Z6886,Z2242,Z2242⟩,Z3536⟩,⟨⟨(R u40 Z360 40),(R Z4918 u76 76),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1527,(R Z5995 u68 68),Z1527,Z1527⟩,⟨(R u113 Z2534 113),(R Z7038 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3826⟩,⟨⟨(R u79 Z658 79),(R Z5112 u26 26),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 Z1825 40),(R Z6278 u83 83),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2840 127),(R (R Z7229 u82 82) u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4142⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5395 u60 60) u86 86),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u40 Z1978 40),(R Z6739 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3259 127),Z7603,(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R Z4416 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4788 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),(R Z5745 u60 60),(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨Z2328,(R Z6908 u82 82),Z2328,Z2328⟩,Z3617⟩,⟨⟨(R u65 Z441 65),(R (R Z4976 u26 26) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6063,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z7073,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3882⟩,⟨⟨Z704,Z5159,Z704,Z704⟩,⟨Z1894,Z6534,Z1894,Z1894⟩,⟨(R u113 Z2952 113),(R Z7255 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4262 u86 86)⟩,⟨⟨(R Z941 u20 20),Z5494,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z2043 40),(R (R Z6764 u68 68) u83 83),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3321,(R Z7661 u92 92),Z3321,Z3321⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4570,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1085,(R Z5556 u26 26),Z1085,Z1085⟩,⟨(R u58 (R u42 Z2144 42) 58),(R (R Z6821 u68 68) u92 92),(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨Z3437,Z7739,Z3437,Z3437⟩⟩,⟨⟨Z277,Z4844,Z277,Z277⟩,⟨Z1447,Z5804,Z1447,Z1447⟩,⟨(R u112 Z2376 112),Z6961,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3670⟩,⟨⟨(R u79 Z550 79),(R Z5031 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6147,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),Z7128,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z4010⟩,⟨⟨(R u15 Z731 15),(R (R Z5337 u26 26) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1931,Z6654,Z1931,Z1931⟩,⟨(R (R Z3120 u92 92) u122 122),(R Z7360 u83 83),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4684,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5622,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2218,(R Z6846 u68 68),Z2218,Z2218⟩,⟨Z3493,Z7835,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z320 15),Z4880,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1499,Z5931,Z1499,Z1499⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6995,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,Z3735⟩,⟨⟨Z590,(R Z5082 u86 86),Z590,Z590⟩,⟨Z1797,(R Z6203 u82 82),Z1797,Z1797⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R Z7179 u82 82) u83 83),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,(R Z4090 u76 76)⟩,⟨⟨(R u79 Z754 79),(R (R Z5371 u60 60) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1959,(R (R Z6719 u68 68) u92 92),Z1959,Z1959⟩,⟨(R u63 Z3237 63),Z7442,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4374 u26 26)⟩⟩,⟨⟨⟨Z156,(R Z4748 u76 76),Z156,Z156⟩,⟨Z1265,(R Z5700 u60 60),Z1265,Z1265⟩,⟨(R u42 Z2257 42),Z6891,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3553⟩,⟨⟨(R u88 Z382 88),(R (R Z4940 u76 76) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1547 u86 86),(R Z6010 u68 68),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2538 113),(R Z7047 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3854⟩,⟨⟨Z671,(R Z5125 u60 60),Z671,Z671⟩,⟨Z1833,Z6311,Z1833,Z1833⟩,⟨(R u127 Z2850 127),(R (R Z7236 u82 82) u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4152⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5409 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6744 u68 68),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 (R u62 Z3266 62) 63),(R Z7638 u92 92),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩,Z4432⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4793 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z5756,(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z2340,(R Z6917 u83 83),Z2340,Z2340⟩,Z3632⟩,⟨⟨(R u65 Z450 65),(R Z4993 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1627 u24 24),Z6079,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u84 Z2683 84) 116),Z7101,(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,(R Z3974 u76 76)⟩,⟨⟨Z709,(R Z5170 u60 60),Z709,Z709⟩,⟨Z1901,Z6546,Z1901,Z1901⟩,⟨(R u113 Z2958 113),(R Z7278 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4268 u86 86)⟩,⟨⟨Z1038,(R (R Z5519 u26 26) u60 60),Z1038,Z1038⟩,⟨(R (R u40 Z2052 40) u48 48),(R (R Z6775 u68 68) u83 83),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z3328,(R Z7674 u92 92),Z3328,Z3328⟩,Z4518⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4532,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1064,(R Z5536 u26 26),Z1064,Z1064⟩,⟨(R Z2109 u57 57),(R Z6783 u68 68),(R Z2109 u57 57),(R Z2109 u57 57)⟩,⟨Z3359,Z7691,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z239 65),(R Z4815 u26 26),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1351,(R Z5766 u60 60),Z1351,Z1351⟩,⟨(R Z2347 u111 111),(R Z6927 u83 83),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3642⟩,⟨⟨Z502,(R Z5012 u76 76),Z502,Z502⟩,⟨(R u88 Z1646 88),(R Z6102 u82 82),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u116 Z2690 116),(R Z7112 u92 92),(R u116 Z2690 116),(R u116 Z2690 116)⟩,(R Z3987 u86 86)⟩,⟨⟨Z716,(R (R Z5313 u26 26) u86 86),Z716,Z716⟩,⟨Z1917,Z6562,Z1917,Z1917⟩,⟨(R u127 Z3049 127),(R Z7297 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4278 u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4584 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,(R Z5572 u26 26),Z1096,Z1096⟩,⟨(R u58 (R u42 Z2152 42) 58),(R Z6829 u68 68),(R u58 (R u42 Z2152 42) 58),(R u58 (R u42 Z2152 42) 58)⟩,⟨Z3455,Z7757,Z3455,Z3455⟩⟩,⟨⟨Z291,Z4859,Z291,Z291⟩,⟨Z1471,Z5825,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6974 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3696⟩,⟨⟨(R Z562 u76 76),(R (R Z5045 u60 60) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1751,Z6155,Z1751,Z1751⟩,⟨(R u113 Z2744 113),Z7135,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z4028⟩,⟨⟨(R u15 Z739 15),(R Z5344 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u40 Z1937 40),Z6667,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z3162 127),(R Z7423 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4704 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5650 u60 60),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2230,(R Z6858 u68 68),Z2230,Z2230⟩,Z3503⟩,⟨⟨(R u79 Z340 79),(R Z4896 u60 60),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1508,(R Z5959 u68 68),Z1508,Z1508⟩,⟨(R u113 Z2527 113),Z7010,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3763⟩,⟨⟨(R u15 Z634 15),(R Z5100 u60 60),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1814,(R Z6226 u82 82),Z1814,Z1814⟩,⟨(R u63 Z2808 63),(R Z7193 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,(R (R Z4114 u60 60) u76 76)⟩,⟨⟨(R u15 Z763 15),(R Z5379 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1970,(R Z6727 u68 68),Z1970,Z1970⟩,⟨(R u127 Z3248 127),Z7455,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4390 u26 26)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4758,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1282,(R Z5715 u60 60),Z1282,Z1282⟩,⟨Z2295,Z6899,Z2295,Z2295⟩,Z3594⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4950 u60 60) u76 76) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,⟨(R u49 Z2607 49),(R Z7057 u83 83),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3874⟩,⟨⟨Z693,Z5139,Z693,Z693⟩,⟨(R u116 Z1852 116),Z6430,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u40 Z2873 40),(R Z7243 u82 82),(R u40 Z2873 40),(R u40 Z2873 40)⟩,(R Z4182 u60 60)⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z5441 u60 60),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u40 Z2031 40),(R (R Z6754 u68 68) u82 82),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u127 Z3297 127),(R Z7646 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩,(R Z4462 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4544,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1072 u86 86),(R Z5542 u26 26),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2133 u106 106),(R Z6808 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3380,Z7718,Z3380,Z3380⟩⟩,⟨⟨Z263,(R Z4820 u26 26),Z263,Z263⟩,⟨(R (R Z1388 u83 83) u92 92),Z5780,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u42 Z2355 42),Z6935,(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3649⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5018 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6121 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 Z2694 116),Z7118,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z3994 u26 26)⟩,⟨⟨Z720,(R (R Z5325 u60 60) u86 86),Z720,Z720⟩,⟨Z1923,Z6587,Z1923,Z1923⟩,⟨(R u127 Z3057 127),(R (R Z7339 u83 83) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4614 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1142,(R (R Z5584 u26 26) u60 60),Z1142,Z1142⟩,⟨(R u58 (R u42 Z2156 42) 58),(R Z6834 u68 68),(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨Z3462,Z7770,Z3462,Z3462⟩⟩,⟨⟨(R Z297 u86 86),Z4865,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1481,Z5854,Z1481,Z1481⟩,⟨(R u112 Z2493 112),(R Z6980 u92 92),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3706⟩,⟨⟨Z579,(R (R Z5074 u26 26) u86 86),Z579,Z579⟩,⟨(R Z1762 u106 106),(R Z6182 u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 Z2755 62),Z7158,(R u62 Z2755 62),(R u62 Z2755 62)⟩,(R Z4042 u60 60)⟩,⟨⟨(R u79 Z744 79),(R Z5352 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1942,Z6683,Z1942,Z1942⟩,⟨(R u127 Z3166 127),(R Z7429 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4737 u26 26) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1235,Z5663,Z1235,Z1235⟩,⟨(R Z2238 u111 111),(R Z6876 u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3521⟩,⟨⟨(R u79 Z346 79),(R Z4910 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u62 Z1515 62),(R Z5986 u68 68),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u113 Z2531 113),Z7023,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3813⟩,⟨⟨(R u79 Z648 79),(R Z5105 u26 26),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 Z1819 40),(R Z6254 u83 83),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u63 Z2826 63),(R Z7216 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4132⟩,⟨⟨(R u79 Z787 79),(R (R Z5388 u60 60) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1974 u104 104),(R (R Z6736 u68 68) u92 92),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z3253 127),Z7484,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4404 u26 26)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4785 u26 26) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1287,Z5726,Z1287,Z1287⟩,⟨Z2319,(R (R Z6905 u82 82) u92 92),Z2319,Z2319⟩,Z3614⟩,⟨⟨(R u65 Z434 65),(R (R Z4971 u26 26) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6050,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7070 u92 92),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3879⟩,⟨⟨Z697,Z5154,Z697,Z697⟩,⟨Z1873,Z6495,Z1873,Z1873⟩,⟨(R u116 Z2896 116),(R Z7251 u82 82),(R u116 Z2896 116),(R u116 Z2896 116)⟩,(R (R Z4258 u26 26) u86 86)⟩,⟨⟨Z935,Z5470,Z935,Z935⟩,⟨(R u40 Z2037 40),(R (R Z6759 u68 68) u82 82),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3318,(R Z7654 u92 92),Z3318,Z3318⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4558,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R (R Z5549 u26 26) u60 60),Z1082,Z1082⟩,⟨(R u42 Z2140 42),(R (R Z6818 u68 68) u92 92),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3433,Z7728,Z3433,Z3433⟩⟩,⟨⟨Z272,Z4829,Z272,Z272⟩,⟨Z1400,Z5793,Z1400,Z1400⟩,⟨(R u42 Z2366 42),Z6941,(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3663⟩,⟨⟨(R u15 Z518 15),(R Z5026 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6135,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),Z7123,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z4004⟩,⟨⟨(R u15 Z726 15),(R (R Z5331 u26 26) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1927 40),Z6615,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z3068,(R Z7351 u83 83),Z3068,Z3068⟩,(R Z4314 u26 26)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4642 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1159 88),Z5611,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2211,(R Z6840 u68 68),Z2211,Z2211⟩,⟨Z3488,Z7789,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z302 15),Z4873,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1495,Z5879,Z1495,Z1495⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6990,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,Z3719⟩,⟨⟨Z585,(R Z5078 u86 86),Z585,Z585⟩,⟨Z1787,(R Z6195 u82 82),Z1787,Z1787⟩,⟨(R u62 Z2773 62),(R (R Z7173 u82 82) u83 83),(R u62 Z2773 62),(R u62 Z2773 62)⟩,(R Z4078 u76 76)⟩,⟨⟨(R u79 Z749 79),(R Z5363 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1956,(R (R Z6715 u68 68) u83 83),Z1956,Z1956⟩,⟨(R u62 (R u58 Z3196 58) 62),Z7438,(R u62 (R u58 Z3196 58) 62),(R u62 (R u58 Z3196 58) 62)⟩,(R Z4362 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4743 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1260 u26 26) u57 57),(R Z5678 u60 60),(R (R Z1260 u26 26) u57 57),(R (R Z1260 u26 26) u57 57)⟩,⟨(R u42 Z2244 42),Z6888,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3538⟩,⟨⟨Z364,(R (R Z4919 u60 60) u76 76),Z364,Z364⟩,⟨Z1529,(R Z5998 u68 68),Z1529,Z1529⟩,⟨(R u113 Z2535 113),(R (R Z7041 u82 82) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3827⟩,⟨⟨(R u79 Z659 79),(R (R Z5113 u26 26) u60 60),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1827,(R Z6286 u83 83),Z1827,Z1827⟩,⟨(R u127 Z2846 127),(R (R Z7232 u82 82) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4144⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5403 u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2015,(R Z6740 u68 68),Z2015,Z2015⟩,⟨(R u127 Z3261 127),(R Z7633 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4789 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5750 u60 60),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2329,(R Z6911 u82 82),Z2329,Z2329⟩,Z3618⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4977 u26 26) u60 60) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6066,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 Z2678 116),Z7080,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3883⟩,⟨⟨Z705,Z5162,Z705,Z705⟩,⟨Z1896,Z6535,Z1896,Z1896⟩,⟨(R u113 Z2953 113),(R Z7260 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4263 u86 86)⟩,⟨⟨Z1023,(R Z5506 u60 60),Z1023,Z1023⟩,⟨(R u40 Z2046 40),(R (R Z6769 u68 68) u83 83),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3324,(R Z7662 u92 92),Z3324,Z3324⟩,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1086,(R (R Z5557 u26 26) u60 60),Z1086,Z1086⟩,⟨(R u42 Z2145 42),(R (R Z6823 u68 68) u92 92),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3439,Z7742,Z3439,Z3439⟩⟩,⟨⟨Z282,(R Z4847 u60 60),Z282,Z282⟩,⟨Z1452,(R Z5805 u60 60),Z1452,Z1452⟩,⟨(R u112 Z2378 112),Z6966,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3677⟩,⟨⟨(R u79 Z551 79),(R Z5033 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,Z6149,Z1712,Z1712⟩,⟨(R u113 Z2733 113),Z7129,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z4012⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5338 u26 26) u60 60) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1933,Z6655,Z1933,Z1933⟩,⟨Z3124,(R Z7368 u83 83),Z3124,Z3124⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4688 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5623 u60 60),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2219,(R Z6850 u68 68),Z2219,Z2219⟩,⟨Z3495,Z7838,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z328 79),(R Z4881 u60 60),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1500,Z5935,Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6996,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3738⟩,⟨⟨Z618,(R Z5083 u86 86),Z618,Z618⟩,⟨Z1799,(R Z6210 u82 82),Z1799,Z1799⟩,⟨(R Z2802 u86 86),(R (R Z7186 u82 82) u83 83),(R Z2802 u86 86),(R Z2802 u86 86)⟩,(R Z4092 u76 76)⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5373 u86 86),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1960,(R Z6720 u68 68),Z1960,Z1960⟩,⟨(R u63 Z3238 63),Z7444,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4376 u26 26)⟩⟩,⟨⟨⟨Z159,(R (R Z4749 u60 60) u76 76),Z159,Z159⟩,⟨Z1267,(R Z5705 u60 60),Z1267,Z1267⟩,⟨(R u112 Z2273 112),Z6893,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3561⟩,⟨⟨(R u88 Z393 88),(R (R Z4942 u76 76) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z6011 u68 68),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u113 Z2540 113),(R Z7048 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3861⟩,⟨⟨Z688,Z5127,Z688,Z688⟩,⟨(R u40 Z1836 40),Z6330,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u127 Z2852 127),(R Z7238 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4154⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5410 u60 60) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6746 u68 68),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 (R u62 Z3268 62) 63),(R Z7639 u92 92),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4794 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,Z5758,Z1341,Z1341⟩,⟨(R Z2342 u111 111),(R (R Z6920 u83 83) u92 92),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3633⟩,⟨⟨(R u65 Z452 65),(R Z5002 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1628 u24 24),Z6082,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 Z2684 116),(R Z7107 u92 92),(R u116 Z2684 116),(R u116 Z2684 116)⟩,(R Z3976 u76 76)⟩,⟨⟨Z710,Z5178,Z710,Z710⟩,⟨Z1905,Z6547,Z1905,Z1905⟩,⟨(R Z2961 u122 122),(R Z7279 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩,(R Z4270 u86 86)⟩,⟨⟨Z1045,(R (R Z5530 u26 26) u60 60),Z1045,Z1045⟩,⟨(R u40 Z2053 40),(R (R Z6777 u68 68) u83 83),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3351,(R Z7676 u92 92),Z3351,Z3351⟩,Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4534,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1065,(R Z5537 u26 26),Z1065,Z1065⟩,⟨Z2121,(R Z6788 u68 68),Z2121,Z2121⟩,⟨Z3372,Z7692,Z3372,Z3372⟩⟩,⟨⟨Z247,(R Z4816 u26 26),Z247,Z247⟩,⟨Z1355,Z5774,Z1355,Z1355⟩,⟨Z2348,(R Z6930 u83 83),Z2348,Z2348⟩,Z3644⟩,⟨⟨(R Z506 u76 76),(R Z5013 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u88 Z1647 88),(R Z6106 u83 83),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z7113 u92 92),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,(R Z3988 u86 86)⟩,⟨⟨Z717,(R Z5314 u86 86),Z717,Z717⟩,⟨Z1918,Z6563,Z1918,Z1918⟩,⟨(R u127 Z3050 127),(R Z7298 u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4590,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1100 u24 24),(R (R Z5575 u26 26) u60 60),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u58 (R u42 Z2153 42) 58),(R Z6830 u68 68),(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,⟨Z3456,Z7759,Z3456,Z3456⟩⟩,⟨⟨(R Z294 u86 86),Z4860,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1478,(R Z5826 u60 60),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6976 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3697⟩,⟨⟨Z567,(R Z5048 u76 76),Z567,Z567⟩,⟨(R Z1759 u106 106),Z6162,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2745 113),Z7139,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z4030⟩,⟨⟨(R u15 Z741 15),(R Z5346 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z1938 40),Z6674,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z3163 127),(R Z7424 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4724 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5653,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2235,(R Z6859 u68 68),Z2235,Z2235⟩,Z3505⟩,⟨⟨(R u79 Z341 79),(R Z4901 u60 60),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u62 Z1509 62),(R (R Z5962 u68 68) u82 82),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u113 Z2528 113),Z7011,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3765⟩,⟨⟨(R u79 Z645 79),(R Z5102 u26 26),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1815,(R Z6227 u82 82),Z1815,Z1815⟩,⟨(R u63 Z2811 63),(R Z7196 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,(R (R Z4116 u60 60) u76 76)⟩,⟨⟨(R u15 Z764 15),(R (R Z5380 u60 60) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1971 u104 104),(R Z6729 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z3249 127),Z7459,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4392 u26 26)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4759,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1283,Z5719,Z1283,Z1283⟩,⟨Z2300,(R (R Z6901 u82 82) u83 83),Z2300,Z2300⟩,Z3595⟩,⟨⟨(R u1 Z420 1),(R (R Z4964 u60 60) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6034 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2609 49),(R Z7058 u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3875⟩,⟨⟨Z694,(R Z5146 u60 60),Z694,Z694⟩,⟨(R u116 Z1858 116),(R Z6454 u92 92),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7244 u82 82),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,(R Z4184 u60 60)⟩,⟨⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R Z5462 u60 60),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨(R u40 Z2033 40),(R (R Z6755 u68 68) u82 82),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7647 u92 92),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4546 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1074 u86 86),(R Z5543 u26 26),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2134 u106 106),(R Z6809 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3395,Z7719,Z3395,Z3395⟩⟩,⟨⟨Z267,(R Z4821 u26 26),Z267,Z267⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5781 u60 60),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u62 Z2356 62),Z6936,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3651⟩,⟨⟨(R Z510 u106 106),(R (R Z5019 u60 60) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6126,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z7119,Z2700,Z2700⟩,(R Z3996 u26 26)⟩,⟨⟨Z721,(R (R Z5327 u26 26) u86 86),Z721,Z721⟩,⟨Z1924,Z6594,Z1924,Z1924⟩,⟨(R u127 Z3061 127),(R (R Z7341 u83 83) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4304 u86 86)⟩⟩,⟨⟨⟨Z35,(R Z4616 u60 60),Z35,Z35⟩,⟨(R Z1153 u24 24),Z5587,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2158 42),(R Z6835 u68 68),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z3463,Z7771,Z3463,Z3463⟩⟩,⟨⟨(R Z298 u86 86),(R Z4866 u60 60),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1482,(R Z5855 u60 60),Z1482,Z1482⟩,⟨(R u112 Z2496 112),Z6982,(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3710⟩,⟨⟨Z580,(R Z5075 u86 86),Z580,Z580⟩,⟨(R Z1763 u106 106),(R (R Z6186 u82 82) u92 92),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 Z2767 62),Z7159,(R u62 Z2767 62),(R u62 Z2767 62)⟩,(R Z4044 u60 60)⟩,⟨⟨(R u79 Z745 79),(R Z5353 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1943,Z6695,Z1943,Z1943⟩,⟨(R Z3175 u126 126),(R Z7432 u92 92),(R Z3175 u126 126),(R Z3175 u126 126)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4740 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1247,Z5669,Z1247,Z1247⟩,⟨(R Z2240 u111 111),(R Z6879 u68 68),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3524⟩,⟨⟨Z353,(R Z4911 u76 76),Z353,Z353⟩,⟨(R u62 Z1516 62),(R Z5990 u68 68),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u113 Z2532 113),Z7029,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3817⟩,⟨⟨(R u79 Z656 79),(R Z5106 u26 26),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1822,(R Z6262 u83 83),Z1822,Z1822⟩,⟨(R u127 Z2834 127),(R (R Z7227 u82 82) u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4134 u26 26)⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5392 u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1976 u104 104),(R Z6737 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z3254 127),Z7586,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4410 u26 26)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4786 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1320,(R Z5730 u60 60),Z1320,Z1320⟩,⟨Z2326,(R Z6906 u82 82),Z2326,Z2326⟩,Z3615⟩,⟨⟨(R u65 Z437 65),(R (R Z4973 u26 26) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6054 u92 92),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7071,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3880⟩,⟨⟨Z702,(R Z5155 u60 60),Z702,Z702⟩,⟨Z1892,Z6510,Z1892,Z1892⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z7252 u82 82),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,(R (R Z4259 u26 26) u86 86)⟩,⟨⟨(R Z938 u20 20),(R Z5471 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z2040 40),(R (R Z6760 u68 68) u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3319,(R Z7655 u92 92),Z3319,Z3319⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4560,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1083,(R Z5551 u26 26),Z1083,Z1083⟩,⟨(R u58 (R u42 Z2142 42) 58),(R (R Z6819 u68 68) u92 92),(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,⟨Z3434,Z7735,Z3434,Z3434⟩⟩,⟨⟨Z273,(R Z4836 u60 60),Z273,Z273⟩,⟨(R (R (R Z1416 u20 20) u26 26) u60 60),(R Z5794 u60 60),(R (R (R Z1416 u20 20) u26 26) u60 60),(R (R (R Z1416 u20 20) u26 26) u60 60)⟩,⟨(R u62 (R u42 Z2367 42) 62),Z6944,(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,Z3665⟩,⟨⟨(R u15 Z519 15),(R (R Z5027 u60 60) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6139,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),Z7124,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z4006⟩,⟨⟨(R u15 Z728 15),(R (R Z5334 u26 26) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u40 Z1928 40),Z6622,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u116 Z3105 116),(R Z7356 u83 83),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4316 u26 26)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4644 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1171,Z5614,Z1171,Z1171⟩,⟨Z2212,(R Z6842 u68 68),Z2212,Z2212⟩,⟨Z3489,Z7792,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z308 15),Z4877,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1496,(R Z5887 u82 82),Z1496,Z1496⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6992,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3724⟩,⟨⟨Z587,(R Z5079 u86 86),Z587,Z587⟩,⟨Z1788,(R Z6198 u82 82),Z1788,Z1788⟩,⟨(R Z2776 u50 50),(R (R (R Z7176 u82 82) u83 83) u92 92),(R Z2776 u50 50),(R Z2776 u50 50)⟩,(R Z4080 u76 76)⟩,⟨⟨(R u79 Z751 79),(R Z5365 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1957,(R Z6716 u68 68),Z1957,Z1957⟩,⟨(R u62 Z3201 62),Z7439,(R u62 Z3201 62),(R u62 Z3201 62)⟩,(R Z4364 u60 60)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4745 u76 76),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1262,(R Z5685 u60 60),Z1262,Z1262⟩,⟨(R u42 Z2246 42),(R Z6889 u92 92),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3540⟩,⟨⟨(R u40 Z366 40),(R (R (R Z4938 u26 26) u76 76) u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1532,(R Z5999 u68 68),Z1532,Z1532⟩,⟨(R u113 Z2536 113),(R Z7042 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3829⟩,⟨⟨(R u79 Z660 79),Z5117,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1829 40),(R Z6287 u83 83),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u127 Z2847 127),(R (R Z7233 u82 82) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4146⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5405 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,(R Z6742 u68 68),Z2016,Z2016⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7634 u92 92),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4790 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z5753,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z2330,(R Z6912 u82 82),Z2330,Z2330⟩,Z3619⟩,⟨⟨(R u65 Z447 65),(R Z4981 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1606,Z6071,Z1606,Z1606⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z7095 u92 92),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,Z3885⟩,⟨⟨Z706,(R Z5163 u60 60),Z706,Z706⟩,⟨Z1899,Z6538,Z1899,Z1899⟩,⟨(R u113 Z2955 113),(R Z7263 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4264 u86 86)⟩,⟨⟨Z1025,(R Z5509 u26 26),Z1025,Z1025⟩,⟨(R u40 Z2049 40),(R (R Z6770 u68 68) u83 83),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3325,(R Z7665 u92 92),Z3325,Z3325⟩,(R Z4508 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4578,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R Z5561 u26 26),Z1093,Z1093⟩,⟨(R u58 (R u42 Z2146 42) 58),(R (R Z6824 u68 68) u92 92),(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨Z3451,Z7746,Z3451,Z3451⟩⟩,⟨⟨Z284,Z4850,Z284,Z284⟩,⟨Z1464,(R Z5809 u60 60),Z1464,Z1464⟩,⟨Z2383,Z6969,Z2383,Z2383⟩,Z3689⟩,⟨⟨(R u79 Z555 79),(R (R Z5034 u60 60) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u42 Z1723 42),Z6150,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2738 113),Z7131,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z4014⟩,⟨⟨(R u15 Z734 15),(R Z5340 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1934,Z6658,Z1934,Z1934⟩,⟨(R u63 (R u62 Z3127 62) 63),(R Z7390 u83 83),(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4698,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5626,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2223,(R Z6851 u68 68),Z2223,Z2223⟩,Z3496⟩,⟨⟨(R u79 Z331 79),Z4889,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1502,Z5947,Z1502,Z1502⟩,⟨(R (R (R u49 Z2524 49) u50 50) u57 57),Z6997,(R (R (R u49 Z2524 49) u50 50) u57 57),(R (R (R u49 Z2524 49) u50 50) u57 57)⟩,Z3739⟩,⟨⟨(R u15 Z621 15),(R Z5085 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,(R Z6211 u82 82),Z1808,Z1808⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z7190 u82 82) u92 92),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u15 Z759 15),(R Z5374 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1967,(R Z6721 u68 68),Z1967,Z1967⟩,⟨(R u63 Z3239 63),Z7447,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4384 u26 26)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4752 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1268,Z5708,Z1268,Z1268⟩,⟨(R u112 Z2274 112),Z6895,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3585⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4943 u76 76) u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z6015 u68 68),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z7049 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3866⟩,⟨⟨Z689,Z5128,Z689,Z689⟩,⟨(R Z1842 u52 52),Z6342,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2855,(R Z7239 u82 82),Z2855,Z2855⟩,Z4158⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5415 u60 60) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6749 u68 68) u82 82),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z3273 63),(R Z7641 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4796 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R Z5759 u60 60),Z1343,Z1343⟩,⟨(R Z2343 u111 111),(R Z6921 u83 83),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3635⟩,⟨⟨Z459,(R Z5003 u76 76),Z459,Z459⟩,⟨Z1629,Z6087,Z1629,Z1629⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z7108 u92 92),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,Z3978⟩,⟨⟨Z712,Z5180,Z712,Z712⟩,⟨Z1906,Z6550,Z1906,Z1906⟩,⟨Z3018,(R Z7281 u82 82),Z3018,Z3018⟩,(R Z4272 u86 86)⟩,⟨⟨Z1046,(R Z5532 u26 26),Z1046,Z1046⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z6780 u68 68),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨Z3352,(R Z7680 u92 92),Z3352,Z3352⟩,Z4522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24108 ok24108)
