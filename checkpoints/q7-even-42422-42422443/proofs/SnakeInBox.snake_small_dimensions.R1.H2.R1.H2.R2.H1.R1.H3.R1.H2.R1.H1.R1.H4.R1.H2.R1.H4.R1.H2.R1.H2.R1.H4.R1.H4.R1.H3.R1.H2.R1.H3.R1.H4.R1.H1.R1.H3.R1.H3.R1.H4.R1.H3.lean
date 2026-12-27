import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s30020 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342691) (lf 945857082992246840) (lf 155653)) (node (lf 4362346525) (lf 900799095412162576) (lf 4362346525) (lf 4362346525)) (node (lf 15638012101) (lf 113255335444556) (lf 15638012101) (lf 15638012101)) (node (lf 16443662547) (lf 7305676339897124077576) (lf 16443662547) (lf 16443662547))) (node (node (lf 9740205143287027277828) (lf 1080953530431176720) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8781505959233624260750) (lf 1134990677303197720) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 666609717040283660) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255135803) (lf 9002776796880513089548) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187983) (lf 1080971125167358006) (lf 1187983) (lf 1187983)) (node (lf 16711622839) (lf 7600923345159537033262) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 134153237332004) (lf 778331) (lf 778331)) (node (lf 3408145) (lf 7305757411287486660628) (lf 3408145) (lf 3408145))) (node (node (lf 10268893321) (lf 131948912214083) (lf 10268893321) (lf 10268893321)) (node (lf 1564847) (lf 900822185156345914) (lf 1564847) (lf 1564847)) (node (lf 136904835899593) (lf 945864779774967878) (lf 136904835899593) (lf 136904835899593)) (node (lf 3350935) (lf 108857825738788) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3277173) (lf 7453376426261984362564) (lf 1335443)) (node (lf 12282355879) (lf 1080943082922999824) (lf 12282355879) (lf 12282355879)) (node (lf 981897982089117834) (lf 1135026961187029068) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724936101522781798484) (lf 7305793433487435923464) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13624270987) (lf 1135014318682636312) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 9297942725255005323292) (lf 12550824083) (lf 12550824083)) (node (lf 12617996332616565440534) (lf 945860934504169484) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389566525) (lf 8560136003903971360780) (lf 8389566525) (lf 8389566525))) (node (node (lf 14161207443) (lf 105558217089088) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 1135002771931103278) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 828755796300333098) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 909808494763917332) (lf 3375389) (lf 3375389))) (node (node (lf 14698127515) (lf 1135039060579942512) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 900825483691229248) (lf 1663171) (lf 1663171)) (node (lf 1126030764498567338) (lf 127556167467100) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3227975) (lf 7231889380094826070054) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 1044943972181180486) (lf 13221568645)) (node (lf 3959808043) (lf 7084333434206809341976) (lf 3959808043) (lf 3959808043)) (node (lf 43435743043599) (lf 1135039055815114836) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130803) (lf 6789068428839538032652) (lf 16712130803) (lf 16712130803))) (node (node (lf 79174300680324) (lf 981891931620196380) (lf 79174300680324) (lf 79174300680324)) (node (lf 134153036513428) (lf 864776895999770652) (lf 134153036513428) (lf 134153036513428)) (node (lf 1646745) (lf 882810540257738772) (lf 1646745) (lf 1646745)) (node (lf 1007711) (lf 1044912086343974924) (lf 1007711) (lf 1007711))) (node (node (lf 10537312403) (lf 981894683016511560) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150619963546) (lf 7600923349557583544374) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 97862910967858) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 828755793682972708) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663781805736280076) (lf 702640711807500304) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 7896134310629814681664) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 7453115184498247565320) (lf 7584211047) (lf 7584211047)) (node (lf 3490127) (lf 7305739408983605051434) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208417415) (lf 878297594512916496) (lf 11208417415) (lf 11208417415)) (node (lf 1351112876378849292) (lf 864774696439644184) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1695889) (lf 860285394489851912) (lf 1695889) (lf 1695889)) (node (lf 13872496543863466164280) (lf 76971988254732) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13892722831) (lf 981891932828155950) (lf 13892722831) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 981870486714220572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 137453651968154) (lf 97862910623780) (lf 137453651968154) (lf 137453651968154)) (node (lf 8658034753) (lf 7748380189865518874644) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642899) (lf 131954482479180) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 1116992771199696950) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 1044940129527726140) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 101161244229668) (lf 3309875) (lf 3309875))) (node (node (lf 221207) (lf 819734302656217104) (lf 221207) (lf 221207)) (node (lf 8486466154191170060422) (lf 1117002666804346952) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 828737101985251336) (lf 1974385) (lf 1974385)) (node (lf 3391835) (lf 1098976173398655026) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 7453367414664683094076) (lf 1106053)) (node (lf 1335331) (lf 8855337954478412857360) (lf 1335331) (lf 1335331)) (node (lf 1908937) (lf 1117005965339246668) (lf 1908937) (lf 1908937)) (node (lf 16846315731) (lf 8560090965708674318344) (lf 16846315731) (lf 16846315731))) (node (node (lf 13490069641) (lf 1134996725959720976) (lf 13490069641) (lf 13490069641)) (node (lf 16174669969) (lf 9298086838244058185752) (lf 16174669969) (lf 16174669969)) (node (lf 51132995625029) (lf 860280996711710732) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598971) (lf 9002812825677532119052) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187977) (lf 900827140340645946) (lf 1187977) (lf 1187977)) (node (lf 12416639129) (lf 900815588086579246) (lf 12416639129) (lf 12416639129)) (node (lf 942181) (lf 860288695038050342) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 9002857866071852417044) (lf 3522833) (lf 3522833))) (node (node (lf 828746454143238280) (lf 138551552344148) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 96718788228421268288241696) (lf 9298059835337991585850) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016073) (lf 1098987173548294214) (lf 16712016073) (lf 16712016073)) (node (lf 3473729) (lf 111056849027108) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3375481) (lf 9002902928456405270596) (lf 872488965)) (node (lf 15503646887) (lf 9298140877041540218896) (lf 15503646887) (lf 15503646887)) (node (lf 5167996997) (lf 963883575726997582) (lf 5167996997) (lf 5167996997)) (node (lf 16980549875) (lf 7453376393276635529224) (lf 16980549875) (lf 16980549875))) (node (node (lf 7453250302387237781643) (lf 837759151358033948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416606357) (lf 819740899189112860) (lf 12416606357) (lf 12416606357)) (node (lf 16577650899) (lf 1044940126306500620) (lf 16577650899) (lf 16577650899)) (node (lf 139105067245757) (lf 882782498953134092) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7748434236364146507923) (lf 981890282822516800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 1080959575597416494) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 891817740988891178) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 9002956945263654748180) (lf 3490077) (lf 3490077))) (node (node (lf 14698111115) (lf 6420151563962208682000) (lf 14698111115) (lf 14698111115)) (node (lf 55531042054213) (lf 8043681241621995257920) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389484621) (lf 134148203995228) (lf 8389484621) (lf 8389484621)) (node (lf 3424585) (lf 846767995585265702) (lf 3424585) (lf 3424585)))) (node (node (node (lf 882786900221427845) (lf 3383707) (lf 1044946171204436042) (lf 882786900221427845)) (node (lf 837765199679471754) (lf 783709903683698712) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339913230) (lf 12818571300) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880279) (lf 666609716838957068) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 1135014318951071772) (lf 1171471) (lf 1171471)) (node (lf 31339772796951) (lf 7600959364060951412764) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 909808494965243924) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 765693303332306964) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537312389) (lf 1117002671837872200) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026781) (lf 900819986133090358) (lf 35738222026781) (lf 35738222026781)) (node (lf 134155989721284) (lf 882810542673657912) (lf 134155989721284) (lf 134155989721284)) (node (lf 3309863) (lf 945849385739436068) (lf 3309863) (lf 3309863))) (node (node (lf 103914386186389) (lf 9150287701274697891856) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821735768226848834) (lf 963875879145603136) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449731119) (lf 9002641686692668473352) (lf 7449731119) (lf 7449731119)) (node (lf 3227987) (lf 7305793452179133595690) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 878304191582781456) (lf 1122313) (lf 1122313)) (node (lf 11142112669538808283150) (lf 9298023787849274884120) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131955221397648) (lf 891817738707189768) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712130793) (lf 6936723446222775697420) (lf 16712130793) (lf 16712130793))) (node (node (lf 13892706439) (lf 1135002774548742190) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 8043744272225569259548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 107764957872164) (lf 51133398294557) (lf 51133398294557)) (node (lf 3195139) (lf 7231889370199221420052) (lf 3195139) (lf 3195139))) (node (node (lf 7896026202252887867526) (lf 138551552344140) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980123837) (lf 1080963973643927606) (lf 16980123837) (lf 16980123837)) (node (lf 1908841) (lf 909834883244310596) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 945859281344233508) (lf 3424567) (lf 3424567))) (node (node (lf 778263) (lf 7084387473004291375120) (lf 778263) (lf 778263)) (node (lf 57729259986953) (lf 9150512912042392404040) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194345) (lf 909801896485879816) (lf 16175194345) (lf 16175194345)) (node (lf 3539291) (lf 7748479288848530505784) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 9002893916859104002108) (lf 1597573)) (node (lf 417827) (lf 79170474967056) (lf 417827) (lf 417827)) (node (lf 58829174317131) (lf 131948912214092) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007157) (lf 7748461248061741924360) (lf 2007157) (lf 2007157))) (node (node (lf 2885804043) (lf 783715955561054232) (lf 2885804043) (lf 2885804043)) (node (lf 131954281660560) (lf 9298239960631389061144) (lf 131954281660560) (lf 131954281660560)) (node (lf 46734814781461) (lf 860290892316508172) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 7453313345080875483148) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422740499) (lf 963877535123947578) (lf 3422740499) (lf 3422740499)) (node (lf 16711688377) (lf 8855337970971087274030) (lf 16711688377) (lf 16711688377)) (node (lf 1925349) (lf 945860936248999974) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 882786896999645204) (lf 3293461) (lf 3293461))) (node (node (lf 6107144219) (lf 1135024766928781398) (lf 6107144219) (lf 6107144219)) (node (lf 106115624304824) (lf 1116994970222952506) (lf 106115624304824) (lf 106115624304824)) (node (lf 876619) (lf 1044946177043005514) (lf 876619) (lf 876619)) (node (lf 3178821) (lf 1044950569250865188) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 8560235113882099269700) (lf 1409392645)) (node (lf 1908903) (lf 6862891440528599253016) (lf 1908903) (lf 1908903)) (node (lf 5167996941) (lf 9298122896727891165262) (lf 5167996941) (lf 5167996941)) (node (lf 16980549861) (lf 945830694713180168) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946296333) (lf 89620667269148) (lf 1946296333) (lf 1946296333)) (node (lf 16443138197) (lf 837755297698627612) (lf 16443138197) (lf 16443138197)) (node (lf 16577650839) (lf 105013292859412) (lf 16577650839) (lf 16577650839)) (node (lf 16980590780) (lf 891789698207891468) (lf 16980590780) (lf 16980590780))) (node (node (lf 46731190542357) (lf 109956263641123) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393259) (lf 9298239972726016966702) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 1044940128319766570) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 765703198936973348) (lf 3440927) (lf 3440927))) (node (node (lf 15944730714125) (lf 684626313297985552) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 927847081589702720) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389533773) (lf 630578717038575624) (lf 8389533773) (lf 8389533773)) (node (lf 3260747) (lf 9002956955159259398182) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 9003056058540317540434) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 7600878297068635340824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 630578720997998600) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 765688905285795852) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 878304193596047406) (lf 5301739535) (lf 5301739535)) (node (lf 65424633159703) (lf 927827290380402716) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 81370236551188) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023663) (lf 891794094777729044) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 5637767203) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860061) (lf 8855337975369133785142) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 945860937456959544) (lf 7047274535) (lf 7047274535)) (node (lf 3408175) (lf 891810587452260388) (lf 3408175) (lf 3408175))) (node (node (lf 86321998758028) (lf 783705505100316688) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768159698950) (lf 9150666030031676768320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194319) (lf 7231790284410349322248) (lf 16175194319) (lf 16175194319)) (node (lf 3490133) (lf 9002902914162754109482) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13745036271621) (lf 107212048007184) (lf 13745036271621) (lf 13745036271621)) (node (lf 11745452199) (lf 8855337958876459368472) (lf 11745452199) (lf 11745452199)) (node (lf 47834460741651) (lf 945860934235734024) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712016057) (lf 6789167508031340363788) (lf 16712016057) (lf 16712016057))) (node (node (lf 10035172900632860393480) (lf 900827140072210486) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136281) (lf 819750795330633774) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556749) (lf 111063492804644) (lf 68725718556749) (lf 68725718556749)) (node (lf 3318163) (lf 6936804515414115024916) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 1080977171206242382) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 9298239977124063477814) (lf 1564735) (lf 1564735)) (node (lf 13282160193960349040712) (lf 107758515617860) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277113) (lf 891820483057057828) (lf 3277113) (lf 3277113))) (node (node (lf 1269903) (lf 7379562399781945344016) (lf 1269903) (lf 1269903)) (node (lf 13490512069) (lf 1080973869248577608) (lf 13490512069) (lf 13490512069)) (node (lf 1990771) (lf 1098953083654012936) (lf 1990771) (lf 1990771)) (node (lf 3293533) (lf 7453367412465659838520) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 9002902924058358759484) (lf 1597575)) (node (lf 1315106069256880132) (lf 1116971880478769168) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291179273090748661770) (lf 1080981565829988428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528306045013) (lf 7305757404690416893960) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10403029131) (lf 89620398833688) (lf 10403029131) (lf 10403029131)) (node (lf 11289920815357025861650) (lf 7379481341585722294300) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045589) (lf 891817738975625228) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615733) (lf 9002839847275296391180) (lf 8389615733) (lf 8389615733))) (node (node (lf 10403094675) (lf 900825483422728227) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 95663149383726) (lf 16711688377) (lf 16711688377)) (node (lf 1925351) (lf 1098983323579875366) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 891794096254402580) (lf 3424537) (lf 3424537))) (node (node (lf 6107389979) (lf 1135026963804553306) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 1135009369000935482) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 115455097012306) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 1099005860212703268) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 9003056050843736145988) (lf 4630683653)) (node (lf 1908921) (lf 7600761203478323494936) (lf 1908921) (lf 1908921)) (node (lf 6241755149) (lf 1080981565829988436) (lf 6241755149) (lf 6241755149)) (node (lf 8121147495) (lf 9003056017858387312648) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321394720907) (lf 89620667334684) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443220117) (lf 9297996768450533867548) (lf 16443220117) (lf 16443220117)) (node (lf 2040023) (lf 860280997248581652) (lf 2040023) (lf 2040023)) (node (lf 1056879) (lf 8560199054298754662412) (lf 1056879) (lf 1056879))) (node (node (lf 10182981046450943836164) (lf 927851487487967304) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260044443) (lf 8855274924974350483510) (lf 138001260044443) (lf 138001260044443)) (node (lf 827461) (lf 882810542271004722) (lf 827461) (lf 827461)) (node (lf 3178789) (lf 891803990382395428) (lf 3178789) (lf 3178789))) (node (node (lf 51131384569869) (lf 9297843639466133225488) (lf 51131384569869) (lf 51131384569869)) (node (lf 109964384813188) (lf 1080969471202000960) (lf 109964384813188) (lf 109964384813188)) (node (lf 1024077) (lf 6789032397843495747592) (lf 1024077) (lf 1024077)) (node (lf 3359055) (lf 7305712387385840779306) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208302727) (lf 878285499884830736) (lf 11208302727) (lf 11208302727)) (node (lf 352269) (lf 7084387477402337886232) (lf 352269) (lf 352269)) (node (lf 1071970524325265550) (lf 74773166325768) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 70926621122665) (lf 882782497342259212) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5301723143) (lf 927848737299611694) (lf 5301723143) (lf 5301723143)) (node (lf 101717107859607) (lf 1080949679992700956) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407790235) (lf 91265840758820) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067577) (lf 1044916484390027284) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893319) (lf 117660831105100) (lf 10268893319) (lf 10268893319)) (node (lf 8389107741) (lf 100061195894838) (lf 8389107741) (lf 8389107741)) (node (lf 15638257863) (lf 882810542942093372) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 1098976173398310948) (lf 3522863) (lf 3522863))) (node (node (lf 270363) (lf 9297942718657935556624) (lf 270363) (lf 270363)) (node (lf 127008023044231) (lf 109956800544840) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911055) (lf 8559955857719852957704) (lf 16040911055) (lf 16040911055)) (node (lf 3473751) (lf 9002893911361545863218) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9739988966106397196292) (lf 963859940119330832) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452263) (lf 963853888912982040) (lf 16040452263) (lf 16040452263)) (node (lf 102158438002440724053245970) (lf 1044909887320743944) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615723) (lf 7453250294686092181516) (lf 8389615723) (lf 8389615723))) (node (node (lf 1224996691971768328) (lf 107214598209590) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1405189058732695576) (lf 8855274920576303972398) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 12839492372788973043788) (lf 12818546724) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3211529) (lf 828743701471100948) (lf 3211529) (lf 3211529))) (node (node (lf 10330428900450345598996) (lf 119857706909780) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516143) (lf 7600923351756606799930) (lf 516143) (lf 516143)) (node (lf 16175145191) (lf 1098986069003329604) (lf 16175145191) (lf 16175145191)) (node (lf 3440955) (lf 1044942872669356068) (lf 3440955) (lf 3440955))) (node (node (lf 1564815) (lf 8043645186436697161744) (lf 1564815) (lf 1564815)) (node (lf 13490512009) (lf 8855419050058031251528) (lf 13490512009) (lf 13490512009)) (node (lf 8255332403) (lf 6567806576947399835656) (lf 8255332403) (lf 8255332403)) (node (lf 3162467) (lf 9002893914660080746552) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155655) (lf 3178857) (lf 9002956965054864048184) (lf 155655)) (node (lf 2214797329) (lf 7600959357463881646096) (lf 2214797329) (lf 2214797329)) (node (lf 13490495625) (lf 963883575726948428) (lf 13490495625) (lf 13490495625)) (node (lf 16443662515) (lf 8560054936911655288840) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268778631) (lf 1080971122617221136) (lf 10268778631) (lf 10268778631)) (node (lf 1581231) (lf 927825091759816728) (lf 1581231) (lf 1581231)) (node (lf 1089988771729391762) (lf 105012755988492) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599027) (lf 7231925394598193938444) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731940489) (lf 1135007172595253302) (lf 9731940489) (lf 9731940489)) (node (lf 12953526455) (lf 864786791604420654) (lf 12953526455) (lf 12953526455)) (node (lf 778327) (lf 134148203995172) (lf 778327) (lf 778327)) (node (lf 3440913) (lf 7453331363877431509012) (lf 3440913) (lf 3440913))) (node (node (lf 12416393367) (lf 131954482479188) (lf 12416393367) (lf 12416393367)) (node (lf 1581121) (lf 8043681238323460374586) (lf 1581121) (lf 1581121)) (node (lf 16712016101) (lf 108858027245638) (lf 16712016101) (lf 16712016101)) (node (lf 3375425) (lf 1044943972181000228) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3309941) (lf 7748524331441874059332) (lf 1597587)) (node (lf 11745419399) (lf 1116971880478834704) (lf 11745419399) (lf 11745419399)) (node (lf 1053955576127045770) (lf 1117024657037197388) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724936103172250566740) (lf 7748515291257270468616) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11476885643) (lf 783715955829489692) (lf 11476885643) (lf 11476885643)) (node (lf 16308986035) (lf 6863008536317934354460) (lf 16308986035) (lf 16308986035)) (node (lf 12618104422856248672278) (lf 945832893937762316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329235005) (lf 9002857861673805905932) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013756563) (lf 107215269232704) (lf 12013756563) (lf 12013756563)) (node (lf 94902964506261946789871642) (lf 927837186387722286) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925315) (lf 860290894329774122) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 9002920916466635718676) (lf 3391773) (lf 3391773))) (node (node (lf 12550627475) (lf 1135043456478969976) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 7600959383852160712768) (lf 1728707) (lf 1728707)) (node (lf 8389533803) (lf 127550328922204) (lf 8389533803) (lf 8389533803)) (node (lf 3260743) (lf 7305676356389798494246) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 1098987168514932806) (lf 10000375941)) (node (lf 58827831894059) (lf 7379481339386699038744) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339946054) (lf 1135043453861691476) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16712130791) (lf 6936642381429482881036) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771571798154) (lf 1080953531236483100) (lf 85771571798154) (lf 85771571798154)) (node (lf 134153036562580) (lf 8855301932278463594524) (lf 134153036562580) (lf 134153036562580)) (node (lf 2039961) (lf 882786897200971796) (lf 2039961) (lf 2039961)) (node (lf 974959) (lf 1098955282677727244) (lf 974959) (lf 974959))) (node (node (lf 86321931657349) (lf 1080973869248479267) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227823600260169882) (lf 864791189650931766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 1044940128856637490) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 846770192460890148) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663780156267462668) (lf 7600761199080276983824) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47834058006599) (lf 8043708263219759530048) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211023) (lf 7748263089678137262088) (lf 7584211023) (lf 7584211023)) (node (lf 3539279) (lf 7231970447087142141994) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355901063) (lf 819744752043212816) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 7600923333064909127704) (lf 1433647) (lf 1433647)) (node (lf 1974473) (lf 860288693024784392) (lf 1974473) (lf 1974473)) (node (lf 13872528070710259417144) (lf 1044912086343516172) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11745222795) (lf 1080959579020197934) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 1080949679992766492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 105015708942372) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8657969217) (lf 9002758786880050085908) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282159239) (lf 136350381572172) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 1135007169977614390) (lf 16980091067) (lf 16980091067)) (node (lf 16577781927) (lf 891820491177246788) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 1044936275599491108) (lf 3326259) (lf 3326259))) (node (node (lf 221199) (lf 8855256889685120040976) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 1135017065582264392) (lf 1646665) (lf 1646665)) (node (lf 7584211049) (lf 846751500763168776) (lf 7584211049) (lf 7584211049)) (node (lf 3440987) (lf 9003056040948131495986) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 7748515319844572790844) (lf 1138821)) (node (lf 303139) (lf 9150485859658302554128) (lf 303139) (lf 303139)) (node (lf 1646729) (lf 1135020364117164108) (lf 1646729) (lf 1646729)) (node (lf 16846315699) (lf 9002812823478508863496) (lf 16846315699) (lf 16846315699))) (node (node (lf 13490135177) (lf 1134986279256612880) (lf 13490135177) (lf 13490135177)) (node (lf 1581201) (lf 1080947480969510936) (lf 1581201) (lf 1581201)) (node (lf 64327672045651) (lf 765688908842614796) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315739) (lf 6936804511016068513804) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 102265520750650) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 7600959373956556062766) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 860290894061338662) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 7305793440084505690132) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 981902379597906006) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 102260219150394) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9150666052579048063176) (lf 1098987168514957382) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506497) (lf 1044946171204288548) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 909834883042984004) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 9298239956233342550032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 981897974504915022) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028069) (lf 7748524298456525225992) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1155085) (lf 878304192388087836) (lf 1155085) (lf 1155085)) (node (lf 16443187379) (lf 819740899725983772) (lf 16443187379) (lf 16443187379)) (node (lf 14430134423) (lf 1044912086343999500) (lf 14430134423) (lf 14430134423)) (node (lf 16980590836) (lf 8560172032700990390284) (lf 16980590836) (lf 16980590836))) (node (node (lf 1220629) (lf 1080969474624847936) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 1116988373153251374) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 945860936517435434) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 1044916484390486036) (lf 3522845) (lf 3522845))) (node (node (lf 14698373275) (lf 6715299469142098378768) (lf 14698373275) (lf 14698373275)) (node (lf 46734143692805) (lf 8855337980866691924032) (lf 46734143692805) (lf 46734143692805)) (node (lf 1024107) (lf 1099005865245966440) (lf 1024107) (lf 1024107)) (node (lf 3162443) (lf 9002857875967457067046) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1098989367538188362) (lf 1105927)) (node (lf 1053944579064422562) (lf 9297942723055982067736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893198023) (lf 107764958093380) (lf 13893198023) (lf 13893198023)) (node (lf 16577880247) (lf 8559955859918876213260) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973579) (lf 819750800632234030) (lf 1140973579) (lf 1140973579)) (node (lf 31339772698647) (lf 8855337961075482624028) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278219) (lf 945860935041040404) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 828743699055018004) (lf 2056439) (lf 2056439))) (node (node (lf 702645114753925252) (lf 1135017070347386952) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723839311931) (lf 7600959378354602573878) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 882806688410271800) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 93464662720548) (lf 3326247) (lf 3326247))) (node (node (lf 103914386186381) (lf 9297861653864642740240) (lf 103914386186381) (lf 103914386186381)) (node (lf 98530627489893313900199942) (lf 1080969471202066496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 666607514057605128) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3277139) (lf 8560172049193664806954) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271623) (lf 864780748316999696) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852390) (lf 900803493458673688) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728595) (lf 891787499385962504) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 7231871351402665394188) (lf 16712130745) (lf 16712130745))) (node (node (lf 13892968591) (lf 1135014320159031342) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 9298140883638609985564) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 107758515421220) (lf 68725718605901) (lf 68725718605901)) (node (lf 3219847) (lf 7305676346494193844244) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 113262784577614) (lf 1253401) (lf 1253401)) (node (lf 139101174472861) (lf 1116992771199762486) (lf 139101174472861) (lf 139101174472861)) (node (lf 66527500755017) (lf 945863686705791044) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506487) (lf 103360267517988) (lf 3506487) (lf 3506487))) (node (node (lf 778255) (lf 7379535378184181071888) (lf 778255) (lf 778255)) (node (lf 57729259970569) (lf 9298086864632337252424) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194345) (lf 945830694041714696) (lf 16175194345) (lf 16175194345)) (node (lf 3178845) (lf 846777891189915704) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 7748524327043827548220) (lf 1138823)) (node (lf 1368227) (lf 963849490866470928) (lf 1368227) (lf 1368227)) (node (lf 58829979623499) (lf 136347495596108) (lf 58829979623499) (lf 58829979623499)) (node (lf 68727597867123) (lf 828737104401334280) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033287691) (lf 878297595049787416) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 9298275989428408090648) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 846753702135431180) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846119099) (lf 7748461250260765179916) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422773267) (lf 1080966176089964602) (lf 3422773267) (lf 3422773267)) (node (lf 1515673) (lf 9150485876150976970798) (lf 1515673) (lf 1515673)) (node (lf 1990885) (lf 105014501277734) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 8560172037099036901396) (lf 3326229) (lf 3326229))) (node (node (lf 3959644179) (lf 1080983768276009050) (lf 3959644179) (lf 3959644179)) (node (lf 1597507) (lf 1135009369000869946) (lf 1597507) (lf 1597507)) (node (lf 876587) (lf 1044946171204460618) (lf 876587) (lf 876587)) (node (lf 3195205) (lf 1098993765584617508) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 9002956971651933814852) (lf 2483134469)) (node (lf 15637880999) (lf 7084252369413516525592) (lf 15637880999) (lf 15637880999)) (node (lf 6241755205) (lf 8855419053356566134862) (lf 6241755205) (lf 6241755205)) (node (lf 1135043461982863588) (lf 9002956938666584981512) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 42333143965709) (lf 107212853313564) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685090965) (lf 837755298235498524) (lf 12685090965) (lf 12685090965)) (node (lf 135804116066455) (lf 81370236092436) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980541628) (lf 8560181039900245147660) (lf 16980541628) (lf 16980541628))) (node (node (lf 46730922074117) (lf 109962102145096) (lf 46730922074117) (lf 46730922074117)) (node (lf 138001394393243) (lf 9298276001523035996206) (lf 138001394393243) (lf 138001394393243)) (node (lf 7047258181) (lf 1098983323848310826) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 801731996492808228) (lf 3473695) (lf 3473695))) (node (node (lf 33537050976269) (lf 7600743184681767469072) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115943859833552900) (lf 105558754033728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1024113) (lf 6124949611188743929864) (lf 1024113) (lf 1024113)) (node (lf 3293515) (lf 1098969576328888358) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4765048839) (lf 89619861889040) (lf 1099005860212703324) (lf 4765048839)) (node (lf 4093992997) (lf 819738700702728216) (lf 4093992997) (lf 4093992997)) (node (lf 13893165199) (lf 860268901815189512) (lf 13893165199) (lf 13893165199)) (node (lf 9150697582724241866934) (lf 801717702841630732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154239499) (lf 900827139535339566) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407855638) (lf 85767544733724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 1044916484390510612) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023615) (lf 909808493555646484) (lf 2023615) (lf 2023615))) (node (node (lf 5838675991) (lf 10939433036) (lf 5838675991) (lf 5838675991)) (node (lf 4362575901) (lf 9150485880549023481910) (lf 4362575901) (lf 4362575901)) (node (lf 6912794663) (lf 1044940129259290680) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 909824986230177828) (lf 3440943) (lf 3440943))) (node (node (lf 103364630364308) (lf 783705505637187600) (lf 103364630364308) (lf 103364630364308)) (node (lf 127008023109831) (lf 9298239982621621616704) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194287) (lf 7305577260705321746440) (lf 16175194287) (lf 16175194287)) (node (lf 3359063) (lf 7305793456577180106802) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40133315338245) (lf 927831143100301328) (lf 40133315338245) (lf 40133315338245)) (node (lf 11745452175) (lf 9150485864056349065240) (lf 11745452175) (lf 11745452175)) (node (lf 63227757748243) (lf 945830694914506760) (lf 63227757748243) (lf 63227757748243)) (node (lf 1121531563521933496) (lf 6936741460621285212172) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1224988445433233416) (lf 100066497495094) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524816023577) (lf 9297978763947629002798) (lf 66524816023577) (lf 66524816023577)) (node (lf 51132995575837) (lf 111057050353700) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326211) (lf 7231952420594004721684) (lf 3326211) (lf 3326211))) (node (node (lf 31337759285257) (lf 1080977173353726030) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 9298276005921082507318) (lf 532543) (lf 532543)) (node (lf 13282196222757368004680) (lf 1044942878508122180) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326265) (lf 909834881834975268) (lf 3326265) (lf 3326265))) (node (node (lf 1564827) (lf 864770298393133072) (lf 1564827) (lf 1564827)) (node (lf 110514274869385) (lf 1117002666804412488) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852679251) (lf 6272640657369000624136) (lf 7852679251) (lf 7852679251)) (node (lf 3342685) (lf 7748515317645549535288) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 909830484996472892) (lf 1204363)) (node (lf 1368103) (lf 1134986279256686608) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 1117010363385823308) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13724936103172250681444) (lf 846751502910849032) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476770955) (lf 107212584878104) (lf 11476770955) (lf 11476770955)) (node (lf 12550856883) (lf 783712102170083356) (lf 12550856883) (lf 12550856883)) (node (lf 64327135043605) (lf 891789698409218060) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615677) (lf 7231970430594467725324) (lf 8389615677) (lf 8389615677))) (node (node (lf 12013707411) (lf 900825483422752832) (lf 12013707411) (lf 12013707411)) (node (lf 16711622809) (lf 963865983540887598) (lf 16711622809) (lf 16711622809)) (node (lf 1990887) (lf 860285396771553322) (lf 1990887) (lf 1990887)) (node (lf 3473689) (lf 8560181044298291658772) (lf 3473689) (lf 3473689))) (node (node (lf 10537361555) (lf 1135026965952036954) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 9298122885732774887482) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 1044950575089516626) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 6567806593440074252326) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 7748542346939895201862) (lf 4630814725)) (node (lf 1908873) (lf 8855139800492854706200) (lf 1908873) (lf 1908873)) (node (lf 12249052438445024641036) (lf 1080983764853276756) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8121147479) (lf 666609713080860684) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321394720901) (lf 107212853379100) (lf 86321394720901) (lf 86321394720901)) (node (lf 103366442500244) (lf 7379562406379015110684) (lf 103366442500244) (lf 103366442500244)) (node (lf 1761433) (lf 801722103908155412) (lf 1761433) (lf 1761433)) (node (lf 1056863) (lf 945832893736435724) (lf 1056863) (lf 1056863))) (node (node (lf 10182981046451145187332) (lf 109962102210632) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 7010609527555859234970) (lf 9297996782744185028662) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 827429) (lf 882803389875388466) (lf 827429) (lf 827429)) (node (lf 3195173) (lf 1044926379994693668) (lf 3195173) (lf 3195173))) (node (node (lf 85835946946058649289785356) (lf 6715317483540607893520) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1026930679425286276) (lf 1116998268757835840) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429788193594113032268) (lf 6936606350433440595976) (lf 13429788193594113032268) (lf 13429788193594113032268)) (node (lf 3408207) (lf 9002812842170206535722) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355786375) (lf 734172510832263184) (lf 13355786375) (lf 13355786375)) (node (lf 499749) (lf 837753098675372056) (lf 499749) (lf 499749)) (node (lf 1695945) (lf 860278797419986952) (lf 1695945) (lf 1695945)) (node (lf 66528306077753) (lf 891789696731217932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301985295) (lf 95668451049518) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669463) (lf 1116978477548535836) (lf 135802102669463) (lf 135802102669463)) (node (lf 137453652033738) (lf 105014769303588) (lf 137453652033738) (lf 137453652033738)) (node (lf 8658067569) (lf 1098959680723779604) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282175639) (lf 119857706909772) (lf 12282175639) (lf 12282175639)) (node (lf 12953559227) (lf 963870381587398710) (lf 12953559227) (lf 12953559227)) (node (lf 15638257831) (lf 882808887433527356) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 846777889042399268) (lf 3162419) (lf 3162419))) (node (node (lf 270359) (lf 7084369458605781860368) (lf 270359) (lf 270359)) (node (lf 8486466157489772093634) (lf 963880277192048712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911023) (lf 9002677715489687502856) (lf 16040911023) (lf 16040911023)) (node (lf 3490135) (lf 8560181060790966075442) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760533807327459983364) (lf 963877532305375248) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452239) (lf 981868287690899480) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020455122562727954) (lf 1098983321566609416) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615707) (lf 7748398199865981878284) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956877) (lf 963877534855512118) (lf 9731956877) (lf 9731956877)) (node (lf 12953526455) (lf 9297996778346138517550) (lf 12953526455) (lf 12953526455)) (node (lf 12839352759550854397980) (lf 6376095780) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3293449) (lf 8560117993903508357140) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345598984) (lf 119859854393428) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581247) (lf 864793388674187322) (lf 1581247) (lf 1581247)) (node (lf 136904835915977) (lf 909835989198389318) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473723) (lf 1098986069003108388) (lf 3473723) (lf 3473723))) (node (node (lf 104463940632718) (lf 8855301925681393827856) (lf 104463940632718) (lf 104463940632718)) (node (lf 15638012103) (lf 9150666034429723279432) (lf 15638012103) (lf 15638012103)) (node (lf 7718199347) (lf 6789167505832317108232) (lf 7718199347) (lf 7718199347)) (node (lf 3195235) (lf 7748524324844804292664) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 155659) (lf 3211625) (lf 1098979471933538360) (lf 155659)) (node (lf 4362346521) (lf 900799095949033488) (lf 4362346521) (lf 4362346521)) (node (lf 15638012101) (lf 981897974504865868) (lf 15638012101) (lf 15638012101)) (node (lf 16577880275) (lf 7231925392399170682888) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268778629) (lf 1116999919636250640) (lf 10268778629) (lf 10268778629)) (node (lf 1433745) (lf 7896134288639582126104) (lf 1433745) (lf 1433745)) (node (lf 1089990970752647314) (lf 76972189581324) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 7748434228663000907788) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731940489) (lf 1135014320695902262) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719513) (lf 8043645202929371578414) (lf 106115288719513) (lf 106115288719513)) (node (lf 778319) (lf 765703202493775910) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 846758099980615700) (lf 3457297) (lf 3457297))) (node (node (lf 10268876937) (lf 136352529055828) (lf 10268876937) (lf 10268876937)) (node (lf 11806208975238779568160) (lf 8855337977568157040698) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712081641) (lf 1044943978019749958) (lf 16712081641) (lf 16712081641)) (node (lf 3408193) (lf 1098987168514752548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3342709) (lf 891820484533469252) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1134986279256752144) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173196812426) (lf 1135039055815114828) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104933028083) (lf 882780299929878536) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624369291) (lf 878297595318222876) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 7084369465202851627036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248573974) (lf 105012756447244) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389369917) (lf 7305793435686459179020) (lf 8389369917) (lf 8389369917))) (node (node (lf 14161240211) (lf 927847087293972544) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 963865983540953134) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925283) (lf 882810541734133802) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 945837291782946836) (lf 3440925) (lf 3440925))) (node (node (lf 14698111123) (lf 1135043458626453624) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 900825484228100160) (lf 1613893) (lf 1613893)) (node (lf 7584178253) (lf 134148203970623) (lf 7584178253) (lf 7584178253)) (node (lf 3293511) (lf 7231970444888118886438) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 9003056051943247773766) (lf 13221601413)) (node (lf 102816082649227) (lf 783709903146827800) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322848423038629232654) (lf 9298276037806919712880) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16712130775) (lf 7231790286609372577804) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771370446980) (lf 1116999920441557020) (lf 85771370446980) (lf 85771370446980)) (node (lf 1499191) (lf 9150449837458353291292) (lf 1499191) (lf 1499191)) (node (lf 16711753881) (lf 891817739512496148) (lf 16711753881) (lf 16711753881)) (node (lf 974943) (lf 9003056020057410568204) (lf 974943) (lf 974943))) (node (node (lf 10537345173) (lf 1080973869248479299) (lf 10537345173) (lf 10537345173)) (node (lf 1548349) (lf 8855301946572114755638) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 1044932977064927282) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 882798990016725028) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736230924) (lf 702640712344371216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687899719) (lf 9150512907644345892928) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584210991) (lf 630578720796672008) (lf 7584210991) (lf 7584210991)) (node (lf 3162451) (lf 7305757423382114566186) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13356032135) (lf 878301992559493136) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 864774696976515096) (lf 25841409253391) (lf 25841409253391)) (node (lf 1646737) (lf 882810539452432392) (lf 1646737) (lf 1646737)) (node (lf 13872528070710125199416) (lf 1098955282677268492) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13892706443) (lf 1080971124630487086) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 1116978477548601372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294605) (lf 105015977410596) (lf 51133398294605) (lf 51133398294605)) (node (lf 3162371) (lf 6789167512429386874900) (lf 3162371) (lf 3162371))) (node (node (lf 14429642887) (lf 136352529055820) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021021) (lf 927841584434233398) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 891820484734795844) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 882808885621522468) (lf 3359031) (lf 3359031))) (node (node (lf 778267) (lf 9150404794865009737744) (lf 778267) (lf 778267)) (node (lf 57729259987013) (lf 927851480038883400) (lf 57729259987013) (lf 57729259987013)) (node (lf 8657969257) (lf 882780298319003656) (lf 8657969257) (lf 8657969257)) (node (lf 3473755) (lf 7231970454783723536440) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 882808887232200764) (lf 1204357)) (node (lf 319523) (lf 9298059812248247402512) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 117653516222540) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 7231952413996934955016) (lf 16309182643) (lf 16309182643))) (node (node (lf 7379382255801213173892) (lf 1135014318145765392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1974465) (lf 1116976278525345816) (lf 1974465) (lf 1974465)) (node (lf 51132995624981) (lf 860285394758287372) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315707) (lf 7231952416195958210572) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 107214866579514) (lf 3422724115) (lf 3422724115)) (node (lf 1581241) (lf 900815588623450158) (lf 1581241) (lf 1581241)) (node (lf 106994141370981130044981282) (lf 882810541465698342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 7453367392674450538516) (lf 3195157) (lf 3195157))) (node (node (lf 1946378259) (lf 1080981571400237142) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705568800) (lf 981886979388571706) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 945866978798223434) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 1098989367538040868) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 8560199085085080240196) (lf 2483101701)) (node (lf 1515687) (lf 9298275985030361579536) (lf 1515687) (lf 1515687)) (node (lf 6241755211) (lf 1080977167783460942) (lf 6241755211) (lf 6241755211)) (node (lf 16980582645) (lf 891787499184635912) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140957195) (lf 864780749122306076) (lf 1140957195) (lf 1140957195)) (node (lf 12685041813) (lf 8855256896282189807644) (lf 12685041813) (lf 12685041813)) (node (lf 16577650887) (lf 1098983321835044876) (lf 16577650887) (lf 16577650887)) (node (lf 139105000128700) (lf 7453376395475658784780) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 46730922074131) (lf 1080971125838446656) (lf 46730922074131) (lf 46730922074131)) (node (lf 103916399648923) (lf 1135002771931168814) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 945849386612178986) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 1098959680724238356) (lf 3359007) (lf 3359007))) (node (node (lf 8043618171440365453450) (lf 7084234350616960499728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926090784102505085681668) (lf 9150485886046581620800) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876621) (lf 1099005860212703327) (lf 876621) (lf 876621)) (node (lf 3195211) (lf 7748515307749944885286) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1044950569250947154) (lf 1006706695)) (node (lf 1053937981793255562) (lf 7379517368183718068248) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714443) (lf 127556167467103) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 9002677717688710758412) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973575) (lf 878301994572759086) (lf 1140973575) (lf 1140973575)) (node (lf 30239992635415) (lf 9150485866255372320796) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978123) (lf 945837291984273428) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056431) (lf 846758097832935444) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 113260637044812) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 900819986669961270) (lf 4094124061) (lf 4094124061)) (node (lf 7449944167) (lf 891817741928415288) (lf 7449944167) (lf 7449944167)) (node (lf 3375405) (lf 1044928579017981988) (lf 3375405) (lf 3375405))) (node (node (lf 103914386137229) (lf 7084333429808762830864) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 1116998268757901376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194347) (lf 6789068426640514777096) (lf 16175194347) (lf 16175194347)) (node (lf 3293523) (lf 7748524317148222898218) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40133315338247) (lf 900827137522073616) (lf 40133315338247) (lf 40133315338247)) (node (lf 11142328850567594852366) (lf 7600959361861928157208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 909832137216704520) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114409) (lf 7305658327697637818380) (lf 16712114409) (lf 16712114409))) (node (node (lf 7600842263877932630150) (lf 878304194132918326) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558553) (lf 9298239962830412316700) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398229021) (lf 108864469516324) (lf 51133398229021) (lf 51133398229021)) (node (lf 3285391) (lf 9002776801278559600660) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 963883583041880142) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091037) (lf 1135007169977679926) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642313) (lf 945863680263340100) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178809) (lf 1044938474622779428) (lf 3178809) (lf 3178809))) (node (node (lf 86441664369572614215221262) (lf 8855274904083629555728) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477220814650114056) (lf 963880277192114248) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1974511) (lf 74772964999176) (lf 1974511) (lf 1974511)) (node (lf 3244381) (lf 9002857885863061717048) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 891816086486958140) (lf 1204359)) (node (lf 1400995) (lf 981863889644388368) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385855918146) (lf 138546787287116) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528306159701) (lf 8560117987306438590472) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5033517067) (lf 878304192119652376) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357227327522) (lf 6715398554930970476572) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327672045637) (lf 882810539720867852) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298289549712696230074) (lf 828739303424589836) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 1080971125435793466) (lf 5570453523) (lf 5570453523)) (node (lf 2039993) (lf 9298059828740921819182) (lf 2039993) (lf 2039993)) (node (lf 1876163) (lf 91265841201190) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 9002893894868871446548) (lf 3375385) (lf 3375385))) (node (node (lf 6107127827) (lf 1080983770423492698) (lf 6107127827) (lf 6107127827)) (node (lf 565315) (lf 1080966172667183162) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 1098989367538212938) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 127550328897572) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 1044942872669552708) (lf 4630618117)) (node (lf 15637733513) (lf 7379400274593406222360) (lf 15637733513) (lf 15637733513)) (node (lf 51132458639373) (lf 9298140911126400680014) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023543) (lf 1044909887320719368) (lf 2023543) (lf 2023543))) (node (node (lf 5167521805) (lf 927831143905607708) (lf 5167521805) (lf 5167521805)) (node (lf 16443220153) (lf 8855274910680699322396) (lf 16443220153) (lf 16443220153)) (node (lf 1108003719927611542) (lf 860278798225293332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056891) (lf 9002902897670079692812) (lf 1056891) (lf 1056891))) (node (node (lf 10182728842672787832836) (lf 109956263641155) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816351084699) (lf 7379535399074901999670) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 1098971775352168490) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 846767993437601828) (lf 3490079) (lf 3490079))) (node (node (lf 51129237020685) (lf 8855121781696298680336) (lf 51129237020685) (lf 51129237020685)) (node (lf 125907571875973) (lf 963875879145537600) (lf 125907571875973) (lf 125907571875973)) (node (lf 925773) (lf 6272523563778688778248) (lf 925773) (lf 925773)) (node (lf 3342667) (lf 6789203553321033809962) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9597689991) (lf 109964249595939) (lf 9597689991) (lf 9597689991)) (node (lf 352293) (lf 8855256894083166552088) (lf 352293) (lf 352293)) (node (lf 16040714383) (lf 666607518017028104) (lf 16040714383) (lf 16040714383)) (node (lf 2039929) (lf 828739301008506892) (lf 2039929) (lf 2039929))) (node (node (lf 5301723147) (lf 95668450983982) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 963856087936237596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 1098983322371915796) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 945837291111481364) (lf 1958079) (lf 1958079))) (node (node (lf 5838921751) (lf 13086916684) (lf 5838921751) (lf 5838921751)) (node (lf 8389140541) (lf 9298059833138968330294) (lf 8389140541) (lf 8389140541)) (node (lf 16040927463) (lf 1044936275599810616) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 97862709297188) (lf 3457327) (lf 3457327))) (node (node (lf 103364630364300) (lf 7895990169053459496976) (lf 103364630364300) (lf 103364630364300)) (node (lf 118211393151111) (lf 9298276011418640646208) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 7748299118475156291592) (lf 16040943823) (lf 16040943823)) (node (lf 3408215) (lf 7748515314347014651954) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40133852209157) (lf 927848735286345744) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040452267) (lf 927825091357147160) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222141603906) (lf 74773166784520) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2056315) (lf 7231889365801174908940) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971784716) (lf 107214598144054) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1405158271937331224) (lf 837765193303277614) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 68725718556701) (lf 115461539381284) (lf 68725718556701) (lf 68725718556701)) (node (lf 3350935) (lf 7305739396888977145876) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188937) (lf 1117005970372755534) (lf 31338296188937) (lf 31338296188937)) (node (lf 516155) (lf 7379562422871689527354) (lf 516155) (lf 516155)) (node (lf 13282196226605860044872) (lf 1044942872669577284) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359035) (lf 945863679390810148) (lf 3359035) (lf 3359035))) (node (node (lf 1237135) (lf 7600923328666862616592) (lf 1237135) (lf 1237135)) (node (lf 1646791) (lf 1135017065582329928) (lf 1646791) (lf 1646791)) (node (lf 7852679219) (lf 7231871349203642138632) (lf 7852679219) (lf 7852679219)) (node (lf 3318163) (lf 882806688208945208) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3539313) (lf 945859282015502396) (lf 1335435)) (node (lf 10847144907794593103878) (lf 7896134284241535614992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 1135024762163740748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936103172250681428) (lf 8560136001704948105224) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13624254603) (lf 927848735823216664) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 783712102706954268) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879316) (lf 909832137485139980) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8658067573) (lf 7748479264659274694668) (lf 8658067573) (lf 8658067573))) (node (node (lf 14161191059) (lf 105558217064483) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1080959575597350958) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 801734198536060970) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 9002902902068126203924) (lf 3490073) (lf 3490073))) (node (node (lf 10537361547) (lf 1117024662070427760) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 9150566947541339553850) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 1044950569250971730) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 6789167522324991524902) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 945864779573641286) (lf 9463472261)) (node (lf 127555698213000) (lf 9150287705672744402968) (lf 127555698213000) (lf 127555698213000)) (node (lf 1695823) (lf 1135026961187029076) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 6124985642184786214924) (lf 8121147447) (lf 8121147447))) (node (node (lf 702640716170477700) (lf 963877533110681628) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134153036562610) (lf 864776895462899740) (lf 134153036562610) (lf 134153036562610)) (node (lf 16711868617) (lf 860288693830090772) (lf 16711868617) (lf 16711868617)) (node (lf 1007735) (lf 8560235083095773691916) (lf 1007735) (lf 1007735))) (node (node (lf 86321931657363) (lf 109964249694280) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150620029098) (lf 7379562420672666271798) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 891817741525762098) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 1098969576328445988) (lf 3260709) (lf 3260709))) (node (node (lf 85837127537679366701088780) (lf 7084252365015470014480) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026930679425286276) (lf 1135012667535753280) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 7231754255613330292744) (lf 1957999) (lf 1957999)) (node (lf 3440975) (lf 6936804527508742930474) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208351879) (lf 878287698908119056) (lf 11208351879) (lf 11208351879)) (node (lf 303117) (lf 9297996766251510611992) (lf 303117) (lf 303117)) (node (lf 16174932169) (lf 747672311309844488) (lf 16174932169) (lf 16174932169)) (node (lf 13872528070710259515496) (lf 909804095509135372) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731956875) (lf 107214061338670) (lf 9731956875) (lf 9731956875)) (node (lf 135801968418983) (lf 1134992876326453276) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410617757850) (lf 93464864047140) (lf 120410617757850) (lf 120410617757850)) (node (lf 8658067521) (lf 6936723450620822208532) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429659287) (lf 119859854393420) (lf 14429659287) (lf 14429659287)) (node (lf 106115557187741) (lf 981884780365316150) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911047) (lf 891816086688284732) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 882806686598234148) (lf 3195187) (lf 3195187))) (node (node (lf 270351) (lf 7379517363785671557136) (lf 270351) (lf 270351)) (node (lf 7896134315035445444742) (lf 981894675969966152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040714415) (lf 747672307484622856) (lf 16040714415) (lf 16040714415)) (node (lf 3539287) (lf 9002902918560800620594) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9740205138888510980100) (lf 981874338628845584) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96218744414351) (lf 1080947480969445400) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 1098953083654496264) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615675) (lf 765688908641288204) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956877) (lf 981891933365026870) (lf 9731956877) (lf 9731956877)) (node (lf 1515703) (lf 7379562416274619760686) (lf 1515703) (lf 1515703)) (node (lf 12839492372788973043740) (lf 127556167467044) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3326217) (lf 9002839851673342902292) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 131948912214051) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564859) (lf 8855301948771138011194) (lf 1564859) (lf 1564859)) (node (lf 16712016103) (lf 945864778902454335) (lf 16712016103) (lf 16712016103)) (node (lf 3506491) (lf 909835981346619428) (lf 3506491) (lf 3506491))) (node (node (lf 2214830105) (lf 9150449830861283524624) (lf 2214830105) (lf 2214830105)) (node (lf 13490512009) (lf 9298239987019668127816) (lf 13490512009) (lf 13490512009)) (node (lf 16577896691) (lf 6936741458422261956616) (lf 16577896691) (lf 16577896691)) (node (lf 3260771) (lf 8560181064089500958776) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 7305793462074738245692) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 8043681215233716191248) (lf 4362346513) (lf 4362346513)) (node (lf 13490495625) (lf 1080977167783411788) (lf 13490495625) (lf 13490495625)) (node (lf 16577880243) (lf 7305712368694143107080) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268844169) (lf 1134986279256350736) (lf 10268844169) (lf 10268844169)) (node (lf 1974447) (lf 9150512885654113337368) (lf 1974447) (lf 1974447)) (node (lf 8929206034056095482002) (lf 860278797688422412) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 8560090967907697573900) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187981) (lf 864793393975787578) (lf 1187981) (lf 1187981)) (node (lf 136902151184567) (lf 9298023799943902789678) (lf 136902151184567) (lf 136902151184567)) (node (lf 843877) (lf 860285396503117862) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 8560136008302017871892) (lf 3490065) (lf 3490065))) (node (node (lf 12416393353) (lf 138549404860500) (lf 12416393353) (lf 12416393353)) (node (lf 11806492703664705601592) (lf 9150485882748046737466) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175145161) (lf 1044943972181205062) (lf 16175145161) (lf 16175145161)) (node (lf 3440961) (lf 945866977925742628) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3252619) (lf 8560181070686570725444) (lf 1089541)) (node (lf 12282290311) (lf 8043744265628499492880) (lf 12282290311) (lf 12282290311)) (node (lf 51132458688581) (lf 1135043453861691468) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712114419) (lf 9002893888271801679880) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624500363) (lf 878301993364799516) (lf 13624500363) (lf 13624500363)) (node (lf 12685090995) (lf 7379517370382741323804) (lf 12685090995) (lf 12685090995)) (node (lf 14430134471) (lf 76972190040076) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658288700) (lf 7453367388276404027404) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161436819) (lf 105564055699520) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 981880382318870574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 882798991828877354) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 8560235087493820203028) (lf 3473693) (lf 3473693))) (node (node (lf 12550627467) (lf 5756068777307456864272) (lf 12550627467) (lf 12550627467)) (node (lf 46734412161093) (lf 7896107289032050409536) (lf 46734412161093) (lf 46734412161093)) (node (lf 925803) (lf 134153237332060) (lf 925803) (lf 925803)) (node (lf 3342663) (lf 7453331373773036159014) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 945866978596896842) (lf 13221666949)) (node (lf 129205167055019) (lf 7600842268271616311320) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339945998) (lf 105012756471820) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130743) (lf 7748299120674179547148) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771571798148) (lf 1134996726765027356) (lf 85771571798148) (lf 85771571798148)) (node (lf 31339772796967) (lf 900805692481929244) (lf 31339772796967) (lf 31339772796967)) (node (lf 136353804779672) (lf 891794096455729172) (lf 136353804779672) (lf 136353804779672)) (node (lf 909407) (lf 747678904554389524) (lf 909407) (lf 909407))) (node (node (lf 10268876933) (lf 1080973874818842696) (lf 10268876933) (lf 10268876933)) (node (lf 4362575931) (lf 9298023804341949300790) (lf 4362575931) (lf 4362575931)) (node (lf 16443547845) (lf 846777891391242296) (lf 16443547845) (lf 16443547845)) (node (lf 3260711) (lf 891806189405683748) (lf 3260711) (lf 3260711))) (node (node (lf 86322065875085) (lf 8855139796094808195088) (lf 86322065875085) (lf 86322065875085)) (node (lf 47833655336967) (lf 9298086860234290741312) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449960527) (lf 8559919828922833928200) (lf 7449960527) (lf 7449960527)) (node (lf 3195219) (lf 8560136020396645777450) (lf 3195219) (lf 3195219)))) (node (node (node (lf 7305658333200028598407) (lf 837759150552727568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 8855301930079440338968) (lf 61026049777679) (lf 61026049777679)) (node (lf 1974417) (lf 882780300131205128) (lf 1974417) (lf 1974417)) (node (lf 16712130805) (lf 6272640659568023879692) (lf 16712130805) (lf 16712130805))) (node (node (lf 11745222791) (lf 1116988376039227438) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 1134992876326518812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 103360468844580) (lf 68725718605909) (lf 68725718605909)) (node (lf 3187075) (lf 6936741465019331723284) (lf 3187075) (lf 3187075))) (node (node (lf 14429905047) (lf 138549404860492) (lf 14429905047) (lf 14429905047)) (node (lf 12953559197) (lf 9150512902146787754038) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266164902) (lf 909834889686761540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408183) (lf 891816085010481188) (lf 3408183) (lf 3408183))) (node (node (lf 188431) (lf 9297978747454954586128) (lf 188431) (lf 188431)) (node (lf 40136939708425) (lf 7896134315027861192776) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200723048) (lf 891787497707962376) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3490139) (lf 7453331383668640809016) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 8560172059089269456956) (lf 1335429)) (node (lf 352291) (lf 927820693310636048) (lf 352291) (lf 352291)) (node (lf 50033081294923) (lf 119852807913548) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224480056519836713138) (lf 7305739390291907379208) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033271307) (lf 878287699444989976) (lf 5033271307) (lf 5033271307)) (node (lf 1974417) (lf 9150666008041444212760) (lf 1974417) (lf 1974417)) (node (lf 64327135158341) (lf 860288693293219852) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250203) (lf 7305739392490930634764) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 927848738104918074) (lf 5570207763) (lf 5570207763)) (node (lf 12953526425) (lf 8043681231726390607918) (lf 12953526425) (lf 12953526425)) (node (lf 1892581) (lf 882796792805621798) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 7748515297854340235284) (lf 3277077) (lf 3277077))) (node (node (lf 3959660571) (lf 1117010368419266646) (lf 3959660571) (lf 3959660571)) (node (lf 12953559225) (lf 1080966172667117626) (lf 12953559225) (lf 12953559225)) (node (lf 909419) (lf 111057050501194) (lf 909419) (lf 909419)) (node (lf 3547567) (lf 115454895603748) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 945863680062013508) (lf 4630585349)) (node (lf 1368201) (lf 6715317487938654404632) (lf 1368201) (lf 1368201)) (node (lf 51132458688525) (lf 1135020364117213262) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712114405) (lf 9002902895471056437256) (lf 16712114405) (lf 16712114405))) (node (node (lf 42333143932939) (lf 900827138327379996) (lf 42333143932939) (lf 42333143932939)) (node (lf 16443220147) (lf 9150404801462079504412) (lf 16443220147) (lf 16443220147)) (node (lf 14430036119) (lf 1098955282677751820) (lf 14430036119) (lf 14430036119)) (node (lf 139105000128700) (lf 7748524300655548481548) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 46731190509587) (lf 1135012670153392192) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916399583387) (lf 9298140893534214635566) (lf 103916399583387) (lf 103916399583387)) (node (lf 860261) (lf 105014769713194) (lf 860261) (lf 860261)) (node (lf 3408159) (lf 9003056024455457079316) (lf 3408159) (lf 3408159))) (node (node (lf 1286173) (lf 7379382255796850196496) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 9298059838636526469184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 925797) (lf 5460866824533992112136) (lf 925797) (lf 925797)) (node (lf 3244363) (lf 9002893904764476096550) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 1098993765584699474) (lf 2617319431)) (node (lf 1053944578863022218) (lf 819738700165857304) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893197967) (lf 860264503768612872) (lf 13893197967) (lf 13893197967)) (node (lf 16577781943) (lf 747674506507878412) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 837765199141748782) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258023) (lf 9298059818845317169180) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 105013293318164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056383) (lf 882786895388770324) (lf 2056383) (lf 2056383))) (node (node (lf 1677910035) (lf 113262784528460) (lf 1677910035) (lf 1677910035)) (node (lf 8389107771) (lf 7896107283534492270646) (lf 8389107771) (lf 8389107771)) (node (lf 7047274567) (lf 891813887665029176) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 1098971775351734308) (lf 3359023) (lf 3359023))) (node (node (lf 846763051944411276) (lf 7379481334988652527632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 1135012667535818816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194343) (lf 6936642379230459625480) (lf 16175194343) (lf 16175194343)) (node (lf 3342675) (lf 8560181056392919564330) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40133852209159) (lf 89619861962768) (lf 40133852209159) (lf 40133852209159)) (node (lf 11142328850567594819598) (lf 7896107267041817853976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757764691) (lf 909801897895477256) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712114361) (lf 6567806579146423091212) (lf 16712114361) (lf 16712114361))) (node (node (lf 1187857) (lf 864791194952532022) (lf 1187857) (lf 1187857)) (node (lf 66524816023607) (lf 819750794793762862) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 108858027065380) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293443) (lf 9002812830075578630164) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301641) (lf 981897981551394894) (lf 31337759301641) (lf 31337759301641)) (node (lf 1135012671898730652) (lf 9150666024534118629430) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860044900) (lf 107764958068804) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211577) (lf 1098981670956531748) (lf 3211577) (lf 3211577))) (node (node (lf 1269911) (lf 9297996761853464100880) (lf 1269911) (lf 1269911)) (node (lf 13490512069) (lf 981894675970031688) (lf 13490512069) (lf 13490512069)) (node (lf 1974505) (lf 1044909887320260616) (lf 1974505) (lf 1974505)) (node (lf 3277149) (lf 7305793459875714990136) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 8560181066288524214332) (lf 1335431)) (node (lf 1466531) (lf 1080943082922934288) (lf 1466531) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 981902372551442508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727597867093) (lf 7231970428395444469768) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9597722763) (lf 900827138058944536) (lf 9597722763) (lf 9597722763)) (node (lf 11289920813158002606098) (lf 7084333436405832597532) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995510293) (lf 882782499154460684) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 8560117989505461846028) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 1135009371618508858) (lf 10134659219) (lf 10134659219)) (node (lf 12953526425) (lf 927837185985052718) (lf 12953526425) (lf 12953526425)) (node (lf 1876131) (lf 1044926379995160614) (lf 1876131) (lf 1876131)) (node (lf 3408153) (lf 7748524305053594992660) (lf 3408153) (lf 3408153))) (node (node (lf 3959644171) (lf 1117012567442522202) (lf 3959644171) (lf 3959644171)) (node (lf 581699) (lf 1116994970223018042) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 115461539463250) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 134148203970596) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 1098986069003305028) (lf 2483200005)) (node (lf 1515657) (lf 702645109854011416) (lf 1515657) (lf 1515657)) (node (lf 5167947789) (lf 9298276019115222040654) (lf 5167947789) (lf 5167947789)) (node (lf 8121147507) (lf 1098953083654471688) (lf 8121147507) (lf 8121147507))) (node (node (lf 5167620109) (lf 927848736091652124) (lf 5167620109) (lf 5167620109)) (node (lf 16443187349) (lf 9150422815860589019164) (lf 16443187349) (lf 16443187349)) (node (lf 1761481) (lf 747678908379611156) (lf 1761481) (lf 1761481)) (node (lf 1056887) (lf 909804096717406220) (lf 1056887) (lf 1056887))) (node (node (lf 10182981044251920580612) (lf 109964249628744) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001260109995) (lf 837769591886659638) (lf 138001260109995) (lf 138001260109995)) (node (lf 958565) (lf 860288695843356722) (lf 958565) (lf 958565)) (node (lf 3522847) (lf 882796790993436708) (lf 3522847) (lf 3522847))) (node (node (lf 51131384569877) (lf 9150269686876188377104) (lf 51131384569877) (lf 51131384569877)) (node (lf 125357748953282) (lf 981890277923455040) (lf 125357748953282) (lf 125357748953282)) (node (lf 1024101) (lf 6567671468958578475016) (lf 1024101) (lf 1024101)) (node (lf 3375437) (lf 7231925411090868355114) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10134560903) (lf 734170311808974864) (lf 10134560903) (lf 10134560903)) (node (lf 499755) (lf 9297978751853001097240) (lf 499755) (lf 499755)) (node (lf 131405532717255) (lf 105012487553032) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528440393833) (lf 846753699786424332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3154239495) (lf 107214061273134) (lf 3154239495) (lf 3154239495)) (node (lf 101717107957911) (lf 981870486714155036) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 105014500835364) (lf 138003407855771) (lf 138003407855771)) (node (lf 137455464202430) (lf 81370034765844) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 10268893331) (lf 117658683621452) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311901) (lf 927841584031563830) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 1098983324787834936) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 1044932977064558628) (lf 3506479) (lf 3506479))) (node (node (lf 103364630315148) (lf 8855220860888101011472) (lf 103364630315148) (lf 103364630315148)) (node (lf 127007486173319) (lf 927851479636213832) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943791) (lf 666607517815701512) (lf 16040943791) (lf 16040943791)) (node (lf 3424599) (lf 8560172053591711318066) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40133852274697) (lf 107212048072720) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419407) (lf 83568521478168) (lf 11745419407) (lf 11745419407)) (node (lf 102157552558725185994768402) (lf 1044940126038065160) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615731) (lf 7305676342096147333132) (lf 8389615731) (lf 8389615731))) (node (node (lf 1224996691971784712) (lf 927848737836482614) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1405189058732695606) (lf 837765193840148526) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725718491165) (lf 115455096930340) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178761) (lf 7748461254658811691028) (lf 3178761) (lf 3178761))) (node (node (lf 10330320810210796666888) (lf 1135020368882270286) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516151) (lf 864793388137316410) (lf 516151) (lf 516151)) (node (lf 13282196226605860028488) (lf 1098986074036666436) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3391803) (lf 107758314094628) (lf 3391803) (lf 3391803))) (node (node (lf 1564823) (lf 864770298930003984) (lf 1564823) (lf 1564823)) (node (lf 15638012103) (lf 8855401035659521736776) (lf 15638012103) (lf 15638012103)) (node (lf 7986896947) (lf 7748380183268449107976) (lf 7986896947) (lf 7986896947)) (node (lf 3514795) (lf 8560172056890246201400) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3178869) (lf 1044938474623041596) (lf 1597579)) (node (lf 10847144912192639614982) (lf 9298086833846011674640) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053962173398212802) (lf 1117012562409111628) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13724918087124272316500) (lf 9002857859474782650376) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11476787339) (lf 1134996726496591896) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 8855220867485170778140) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 909804096918732812) (lf 1761367) (lf 1761367)) (node (lf 8389566557) (lf 846753701934104588) (lf 8389566557) (lf 8389566557))) (node (node (lf 12013723795) (lf 105564055633984) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 1116988373153185838) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 860288695306485802) (lf 1892515) (lf 1892515)) (node (lf 3522841) (lf 7748542319452104507412) (lf 3522841) (lf 3522841))) (node (node (lf 12550643867) (lf 1135039058432458864) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 9298239979323086733370) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 1098993770618060882) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 6936741474914936373286) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 8560235114981610897478) (lf 10000343173)) (node (lf 1400875) (lf 9297861658262689251352) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 1117024657037197396) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575))) (node (node (lf 702640716170477700) (lf 981874339434151964) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134152768077972) (lf 7600923335263932383260) (lf 134152768077972) (lf 134152768077972)) (node (lf 2040009) (lf 860290892853379092) (lf 2040009) (lf 2040009)) (node (lf 1007727) (lf 9002956940865608237068) (lf 1007727) (lf 1007727))) (node (node (lf 10268876947) (lf 963880284506996808) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150620029082) (lf 864791189114060854) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 891810589130145842) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 801734195516096548) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736280084) (lf 7379400270195359711248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125357547602052) (lf 927847081992372288) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584211051) (lf 7305541231908302716936) (lf 7584211051) (lf 7584211051)) (node (lf 3457359) (lf 7231952432688632627242) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 783715955024183312) (lf 13355835527) (lf 13355835527)) (node (lf 499725) (lf 7379562404179991855128) (lf 499725) (lf 499725)) (node (lf 1974479) (lf 860280996443275272) (lf 1974479) (lf 1974479)) (node (lf 13872528070710259515448) (lf 945832893064970252) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956871) (lf 963877534318641198) (lf 9731956871) (lf 9731956871)) (node (lf 135801968320663) (lf 7896134290838605381660) (lf 135801968320663) (lf 135801968320663)) (node (lf 137453652033690) (lf 105015306240036) (lf 137453652033690) (lf 137453652033690)) (node (lf 8658034801) (lf 7231871355800711905300) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159251) (lf 131952334995532) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472891) (lf 1080963973643862070) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911015) (lf 945860937725395004) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 891813885987192868) (lf 3277107) (lf 3277107))) (node (node (lf 778273) (lf 819734302119346192) (lf 778273) (lf 778273)) (node (lf 8486430125394151096454) (lf 1080973869248512072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855513644349823500462) (lf 765686706262540296) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359067) (lf 9002920932959310135346) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205143286557491204) (lf 981891930814890000) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384971431) (lf 1116976278525280280) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970954113218) (lf 860268902083624972) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255266875) (lf 8560054939110678544396) (lf 8255266875) (lf 8255266875))) (node (node (lf 9731956873) (lf 1080963977066709046) (lf 9731956873) (lf 9731956873)) (node (lf 12416639129) (lf 864786791067549742) (lf 12416639129) (lf 12416639129)) (node (lf 12839492372788972978204) (lf 127550328922148) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3375377) (lf 7231970434992514236436) (lf 3375377) (lf 3375377))) (node (node (lf 10268893333) (lf 131952334995540) (lf 10268893333) (lf 10268893333)) (node (lf 1564855) (lf 9150449853951027707962) (lf 1564855) (lf 1564855)) (node (lf 16175145189) (lf 945864786217418822) (lf 16175145189) (lf 16175145189)) (node (lf 3522875) (lf 945864778902454308) (lf 3522875) (lf 3522875))) (node (node (lf 2214830097) (lf 9298023783451228373008) (lf 2214830097) (lf 2214830097)) (node (lf 1646789) (lf 9298276015816687157320) (lf 1646789) (lf 1646789)) (node (lf 16846332147) (lf 7231889363602151653384) (lf 16846332147) (lf 16846332147)) (node (lf 3309923) (lf 909828285973217336) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p30020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x203e42586c89003213c36447ff909a1b223fec8470d91172e40785ca8a1b1ff428647fb8ff614323fcc7f90a191cde400850c8e6b1ffc28641ed8e6a07b2399c73303d91cc639b81ec8e5b1cc40f646f38e5a07b2003c6f3000d1bbe37780068dd31ba400346e58dca001a191c37506450c9e1ba832686530dd419444cf8a02133a251c5030945128628184a0894b140c25244458a0a1112221c505088511262828448882f0e6420b441b8732106a20ac399082911ee1cd847aa28f08548a3513b86fa44ea1dec39d0779448e1be9122a2570e8c8955153861e0e42878c3a121e143ce1d090f2a1c30e8487050a7872a429a85fc05b217d43761ba90dca1d30e8487450d5872e43521ddc39d0775454602283be8773011c1dc428187020a02124c2150491093610a824c8497085412543b7873a0eda210c3a10841107e1d0841e85c70dfc17142e786fe0b9a174c37f05d111fe1d1847e86870df41a1433d86fa0cf219dc37d067508ae109822a849f08541275065813e4192243c3a3090d12061d1848087c30e7c1f042e186fe0b82172c37f05c90a9610b82a484a3085412843df873e0f7a1edc39f07b50f761cf83dc88470e84211442587421092242c3a3090941861d09060a223085488850ad86fe42b28a7c04520e91ece02387b28e3320bc38c472f8e5e07b28a6c03907611f6e3fb87da8ed320bc3b45149a292187a8a5c61f076245263cc88229f5f04345bf4edf9dbe3eba8a3c273013e09327d6c7111045039e2b1855b0ce5038e07380e300490ec61ca83b09dc31a1c35744838746120a76fcedf1dc2126c7d64edf8926123c76f514584020d240c781bea287124c8175141835203740fd472b8f1e1caa89fc1bf04be06f289ec1990d0211b4267513b8d120cf289cc0b121ce06f2890d1211eea3b3c2468f76877b01041de513786fe056c170482d905e20b289ac0d1162d44ce79690370922413a7d8c6cb0d552dfe1ca8039026e441c1d844838c1a120a55bcb7f158a0d1c55b4faf9dc63ec42488fae8907049c24150958086425219fc37d067d44c60f78188a25f0624896c1ef03a544ae08e8484a2530a940128245034e0d02893c5630abe1b5a14bc211052d2dfe1a6835316fd44961d1811d0905448e344833ea243448476a84891dad448624b84911f1d447e1d18482a23b153c0288573223701fc88cc8070df71fd437d5083873e0fec2ac83de87230dec1b483908e9f420c3a75117819e09ba1a0c37d068144561be86890681444e0cf81d4a223167c053824ea21f14cc2b945d78bb6175c29543ad872a0eb275bca0101622b1a753cea71d6e10a4754510d87d614cc1d84eb7885a3a9e75b84331d4d442e01a91098a720eca3ccc7f50f311c463fa87108bd717ac36b51078f361c4e3c087129c6f38c471b848f1c491a5628c851b0d29441628885130d29440e1bd8390a203140c3dc87bf1092206437f87d901ea076c25250ff8b8a0de4067826ca1fb1b741c450fba1d61b5a3adc8370eb543e629d85371ef50b4e1bb82d2a1ef1be43c950f5805e0eba879c09d084143c60d0819d084143be0b08025033607ea876c8490e9d1c8e41f8722a1d71a14341852a818f165c2ef40c38186002c06350e9813a108a873c1e301e943960c884d0a1c717142f350e1813a109286fc04320fa009286ec68103320c9a86dc37d0d22173436b50d986fa1a4c36b50d78936043409c42198a6a086286ac55300a60f3a869c07d21a31cec37cc8390df1433e01e90cd820a02fa865c1070181432610587390431431e34486d6a18b082c10c50c38fa6212438a50c18dce1e4285fc5150a1e0fe41ef50bd8d3e126431050bb807a42c285cc0bd216f071c0fd50b5865e07ea406c827101942ce0e581faa163040c06050af8d421882376c6ed10421882856c65102ce0b92854c09921511eae3d588370f2142ae00f800b077942a6009800b012e0414046817d03f5429e29e803909360eca852c493021e04e2851c39b0be6043c23d50a18e7a1c3e408870e877701141dd509f82a618ec0bd909d8cc6426e38e87f7106542661bb81510c7a0b543318765109220a284bc68709bd425604d80bca12710242c5908b8cd21b5a83fc3a10b3e029c211507d8232045c0fd4743a0fe1d0a83dc0ef20fa41ec84550918bba1162847cf3104ae3cd2846cf6d04ae3d32845c02f005a00ac7678027018e03040e6809b21133d9412b8f448e97056c17f81888deb1bd43a550878e921e963fa87a487730e741dc50858d92179c42390839092204a3cec8370f551b9e373879ca1031e7483fc837100541f6014802d005e396483dc39d004e0ee61ff83b88ee71bd43b947cb8dda1f2a402c54f07991bae37588048ebf1bb43af479f8dd61e7a83cc39d077141de1ce83bc877f0e741df480b8f5620dc405474590721d1283ac545073a10041dd47b3873a151c1df46f18de21eca839ce590a8a398a838c8370e851c1640c870482c305840b28024a0df058c0af8024a0db05640ab8024a0d7068426f5069819e03da833c775109220ea1c5c373071503c605880f0a0cb084c13e8248a0c707bc0ea5061833a0684212505f886210dc7f8505d83e2075282dc4950912400a82cc46d12b1415e02e806103f5415682a9057005200b471d5057a0aa372c0198daea0ab00ac01880371b61) (ReplayFast.packedGroup 6 0xdc9328d0d0a824a3c39f90c4a51f335c2a080370f3210cc1d952838272188434b9282a50b06bc942476b8a8e454238ec76b0e3a05e2941c1af06fa0dec0db9282a51b1804319528386de342a683c5f52506341a688c10f021a34449448d06880b1014945c545076d4a261be837f250f049c30682a4a50b1a5c1b7528386fa0dfc2f885f3054a049c6885281a502342a83ac04720e94a0612d8cd697a32f441788b44a4ff0e041bd927d8bde0a4293dc8130bcd49e61be838124ed3eb609b8fad0c3d49de04d8248a14304dc8508218a4eb0fa42a78051079d49ce01b813724e34284862526f87ca153c887526d87020dec148526b894e4492934c4a707f6499e2ac83e0a4cb151c1dec4070779498e084808ca4c31804895525f86ea19f43fe525d8eca1e0a92dc6e32307081c8c1504788da103c27290468c0f182c30352598c7619728e4c0db2391434603f90d121890eb687b83aca4af06ac34984dea4ab037406f8024a2c345841c65253831e19f419351b586b209048da525182a618ec251524f85261844160524da0de009414e82e4a1bf026c10a90de96732cd42b68b38a4970bc40a8863d05a949260b384b4a48f3a9c218843720550486092812103f5491620191f6a48705440a98b5aa483067c1b081cea47f0df40cf81faa47b067c1a0523b898241da91cc07723c148de1869102a46b08841405233868e45fe120917ea463162c11e522f865248b61c5922b8eee1e128ffd1ff075d475e1b291d6a453067c8915227a1da1e0c1c652258d024822873c1ff0e0e1ca48735223a3b603d2910c03d0179487e027821ea43b01dc0bd521b8b3a093a90cc03f0119485e1d183a109b9482612090ff24120ca290ac24121fd484e0cf81d2a42306a427051aba3561ef2907c7310f8548360d281faa417447407b52098eee1d42903c21b105d481638c872ca407013c2a890e4a4031cac35351ff8ae647f63758792a3f71b3c35851f9807e43d401251f7808241e28fac7190f0e0e328f9c56107c1460612682490b3e46028f8d1bd088d47be09881bca3db0e2c8f5c1c123d31ca43c551e781a203d28f2d19f076143be05d90eea367063c8d951e38336067401251b386a246ca8f0c15102f5477e0d081d4a3bb180489251db8e0a1cca3ddc7e10f75476618b9102a3af067c88a51d58d961ac28e9c6dd06aa050a8e8c6890d61473e36e834b230547363dc84468c93192436b51cb881e47262e484468c0f181c36b51c78b9209b28e2c57323871bac39d51c18d0e1ac28dfc18f069207028bac35722e946f688e80f4a377033c07a51b98da20a028dbc23f21fd46d60c791b38cfa0ca28d8c54720ed46be41087848287081c05a9182827b050c09e8024a35b090419451ab8fae12928d4c07701ed469e058919ca34b011483c51a38e321c0a8d0d0c5233f1d043cd519d819e090407a90ff233743b437f519983ea06228cbc681081e13428cad06f05cd464e06d8448a3231a4c271518f8c7e46360aa84a4a317056c172515f8b86457a8c4c0d108920fa42f35187819e460a8c2c043017d460e1c5916101e946060d584e08e571cac422517f83321a0419447278e4e03d28bec15b05cd45ee1268342a1cf439c0e05179a2c20e2a8bbc15302f545d636e838aa2e7004c1f05171834213828b7c56507c145b6876826ca2d706ac34984e0a2d304c40df51678e3e1fa28b2c20122c71b8c1c551618e0e1e2a8afc0d1088d457640b85e6a2b7063c0e051598d0e13828abc5c3078611228aac6b50715452e3c6881ca27b1c743c5513988da133a894d0c901ed44763dc86fea22f172413747278e0a1c9a886c7cb0f2d442e33d84cea213003488f50fd8f321cd287ac05500ae07ea872c6ef0e69435e0f68800a1931c2440e50bd8a7a452a85cc0d101ed42666e584931be141a610b912890a314f4864484f83fe44e2426c0432171212e1f4911c90930bc484c48478a6e42f241fc53f215d03c60ff80f0907b140489e4839886e442a41bc02f221920be1bc9116904f0dcc87e4819872a4422402c39521e91fde28090e48feb0e5c4024219841608623f3c03921ad0e361b9838c84db0de4136441d873210723c7c20720d10f261cb83c8879f0e5c1e742d586ee0b5210fc20d043d0876106821c84df0de4137426986f209a220cc39908310c961ba832484d70de4135429984220a6214ac21105290e261b98388870f0dcc1c3438586e60e121d7c395075d0ece1ca83b288f30e6c23c43cb872e0f2a1e6c39707990f461cb83d088eb0e6c23a447d873611f223bc39b08ed134628084d0888f141422347318f1e1cc23c6c78f0f191dfe3c7877e8eb31e3c3ac471f8f1e1c7a384c78f0e1107b63fb81ec8fa31fdc3e847298fee1ca23e0c7f70f811e063fb87e68e0f1fdc383471d8fee1c72003c781000d1d063c087408dfb1e0437e47638f021d8a377c7f50ddd1fc63fa87f08f9b1fd43e648179032205a3dfc8190f7d1d5640c87548faf20bc3eb47a9905e1ea2410c83f10791f8641f87e08eef20fc3bb47fd90921ff2379c8490de51f7e42487de8fa721243e947b990921ee23bac8490ee91d9642487649023204441047ef90221fba3b8c8110ee11fb641387ec8f5f209c3d745cb9072172a3b7c8390edd1fe641b87f88dcb20dc37247c5906e1f12364c8510d91)) (q (ReplayFast.packedGroup 6 0xdf41bf810f092204e40d78d67054a4ad6006801b020e02fa6b3c5f1072a082c10692990e7104d664a8135043200dc6609279055a359a09acc9507020dec39f873d0e761c4440886eb256e319409a85e1257504d69448d6b041615441be837f0ae215bc1f192b51aee0ac43018cc1054a00dc00d8015021e00f4081808d02d604d40d79220a577040c14852b784161544034873b0dd61cf44088c95256e15bc2f092b9820e49b295bc5690416086c95a8d77055608f295ad2891ad6196c2f98d49054e0aa46ac8cc1092620fa959c73b0dd61cfc37d807d00fe15cc067820302a20bc431e80f505a61da438152b187d217e2957c07d223215c2951d2a3005e00a464a52a398ca00d4627529d99124aa464e519f8a9e15c202cc05918c5355e300911e9a6f355c1588d3698b743148cf83ae8417316c118820aa51f2cf41788baca4df148412851e58cda162a8d0c10f21fb0df41bf9289054a180c6cf50d1821a043c66f928919e93ebe01783b121ee01f265ac37d06fe0e04643c24b196a0922105cc87041636866d085350a6633a26d0cd730a8233f2105cc870416316a6c8c2531a611efe3df87d89b0b0b0c69482bc9acf34941298d589a87094c6924d3d845a0aea694c37d06fe31b608d82a498d30414631c03f030a102c0464c61a13605e2428c49719f1201e24d8fae8bf3014403f45f798f6196c63143cf806e05cc868420b879e4a3c1058d631ae633a42a7822f18ca0fa401690c50e761bac2b9865b045a35222d4d1c30add082e1e7928f041617d46b385a919da17e494792b1256631b42c992a91a5116a66b385f5100e08bc62b8c490a9e08441ca83710bee33c49548cdb0b264abc39a420b879e082c67e8d4300764a246cd848f218a1cfc3cc881908663682105c395251e21446768d3d041600ec9448d7f0be6123c86287390e7e1cf43cc8811106e20643108c690b521fe2428c85118c135ee8f290c490a34a241f2854f072a0df41bf8381100e33d42f9848f10a208ac28c851b054a006c08d82511962336c01c820f0b2643f41d84851872a0df41bf83810026005402c82a518ae148441b82510f22336c107929c900f00ec10583e50a9e0e5486288510e7e1cec3cc86eb07620ebc93785710c2a16943fc43cfa51e0df41bf83cf1b0a36446308807002a016415286031aee362463d8d01005e47c4862480798c246841be837f070208ac28d82a502364a24947880719da35fc662803b043212448f2480786fa0dfc1c0822b0a360a9408d810b0a324a246bd8d0119ea32c4155849116fe338c0b988069af700ec10c91f11af531869478d391a7a337c01d821923e208bc63051a19aee33a469c825b055e35626c8d28f1b22358c1f492b49b234a3c1f283eb2545361667e8dab1a860abc12d8d60879f0f3c6b98d6799fa08bc63b928f1b0a0f9c01d8d671b2210a48d08804a537026c1284d67a552095469843cf879e4a6c6b352b5845e319294dd2b1253631b61178c6ca5374aa4117929aa56700ec1ca8c6904224a9439b52b1881a4ac2634d28f06fe0e042a5854f0456016463452b18d9e0df436a837f070235ec28c85a10456004c12452a3845e31a26bdc37d07020954125822f18bd359e1e78807845e315a1e7d28f079e358c67685f980760fac2fc8d7b08524a9c1d745f9a51e4aa412a8d28879f0dc46b38ce9189217dc1e78cf08bef00bc2a783e900a20e5c10884290b220ebc3c8879b0f261b9c3fc86fd25450f3e0178c490a9e0fa4028839704220dc49548cdb0b264abc40387350ae215cc2fd85f90bee1b7c2f188010fb64aac1d787910f361b9c37e83cf24a201fa957c3e90f322014955c43319f147c601783e90e7e1e644028437085247c26b3c54f07d201441cb82110d9e07cc01692ab0432095439c8d250dce4aa41e78d67093e16443fc85f10bf635ac270847ea5574abc1f492ab10094abe016854f07d201441c0837b0f361e4c37e86eb00fa15c407785e105214ab62da8570a55700b421b8429043247c62a783e900a21ce439f873b0dce1bec37587f500fe01f42b8820301a2178c8f852a986fa0e042cf80a704a14a9e3cd92a58e820862951c6eb0fea0f3c2fd85f90bee01fc2b885730b86494436f92a18fb62002643c3ff190d4a7e0168218a53b153c1cb9298990f316c643838106fe143c115800920f14a6e12a8c5ea533164c3fc529794fe4a4e9498b60a52b1464211529385da0bc45dd51c58a6a471410c52918a7e43124d5c9ab05de26b2850c10d21414a3e1bf83811a1b1594032822a99af00dc0b990a0996b1464009822a98b7316c65a8cd707723432940c08d1a27004c05f4cd79a2610cc66b4d19820e0a4266bcd1318b632d466b84951a320ae49404cd799ae4a0e01d854123420eca8a8c741218934468f481be9a0f112c83f43c98a9e0f2262dcd0718b6346424c8d12990f0ffc1db4c5b9a0e344466b803718b6344c24b8d0d0a8e4a4439f8711026a06d48a88c869a13016c1f04c5b98b60ad49404c5b9a0e34240b98c5b24ca343424b8d129a170d241ab8b989a0f344c66b80371a16346429f90c51a1634646838cd70a7e344401b873f0e7a1c4440892829a17344466b8037251e316c948873f0e2204e409b81b702e6342a948ccd7006e4a4429d8cd6a523431466b4d0b9a160ad4684528f99ae) (ReplayFast.packedGroup 6 0x44e67a848919f1044629c8cdf04160b1c641837d06fe0dec2c38cb1022205ac5a18b3705e62dac08982b90c5a33941a58b6c8227337c10582c700860bac68082bd0bea187c0e6881f02961d6c08582968223082c1638c8318921bd40898111020e0dc41bf838106f62bc45a189e1019e081c91146f59962320c083820b058e0df41bf838106f61bd468085f5052e1d6c40f862115e227845a18b37019e081c8e746f586fa0dfc1bd8b4314a62cdc15c814519ca0d24555458799be320c0868039020e161c09b870f0f2e4aac1d945878072082c1638c8302e6315c01e85870416012c02d8ced0aa608ec67e83e50762087c350c6f50f35161e20585868127041463d407986fa0dfc03c8c830126340430182a50c37003400d90ca8b0f05ac0b9808d18ad04ee1a88b7a826b49e466d409380f24a2467a85f30126320c67481351a5232c41be837f054a0034085801b0276061e4238cf8827700e424788230e2204e40d780c4826b14842c38cdb026a434409d41358a42161c66d8135027732c4156825719c904d6290928919ea123c2f98135104604ec31041358be604d209dc69f19f104d624887cd0f3211ec85384c908524384678409380f214e467440798a764a241be837f026a061c30d803b00f204ec6508c7f021e12440498cad0c060aac1528c8f001a0054862873f0e221e6409b83b102d605cc1f1808d189d024e30d8187026a01e409d8c7f25123284248810f188e00ec2f990c501261cfc39e87111022314a09dd2890d4204ec6cd8ccf0922043c626803b218a024c39f87110f3204dc09c83b102d605cc0d783e318f631da667d2891b361244087803b06fa0dfc6d5860305560a946a9800d002a431439f87110f3204dc1d8816b02e60f8c0468c769997006c0604cbd8f361d04638c03b218904ee944813b0922125c6cb413b80764a2411c8cbd218a1cfc388879907620f8c06181af214a04ec6a8816b02e631c401e8cc5811a32fe00980c0997b00ec65e90c50e7e1c4409c8c9d835e030a63dc03d250120fe006801b017d1a869448ccb00761a8465f90c50e7a204463d8cd5091e17cc41f4c7b86fa0dfc30182a5168b006c00680c08d434a241578ccb0076335424790c50e7e1e641d98433199d01e60c38079020e31fa03cc20b0d4203bc30d803b026a4a24862873f0e7a1c4437d881100f22d1464e8c7b0922040c6384c7b841600ec07790c50e7e1bec03c871118f532f608591a098f700ec081928906fa0dfc6388c7b021e180c09c92b505493276944849b020631c408785f318a704dc30f837f06f6312e17882f316852d16105803b01de431439f86fb00f232a411d8c4e8d43186c01d8187026a4a240838c47194231fc6478093055632b230dc187026a4a246b98c4b192a35ac660803724fe1a8430d8093a18a17cc249810f0736082c10683710e721cfc39e87c50e22204423c847b214a04dc30f86210c76054c33d84ef032207f436c8663213e20cc027878103da1b9404984d08c3703bc01b8c950c36082a350c0ef006e082c6bb82ab1a92186e862873f0df601e40818c6480f3013c0b980788b4b124c2f990ae830f04d46948521055a061c64a8d590b0e350a0c3c03b030e104e8a88824830f0ab469482b12512061c20985a50c3608ec6b0461b8be220fa2d2c23b1b55161e1be83812535104e2c3848f092a365a0c3c2ad1a5217c41589289030e104c2d2848f0c361a846af45a58826161e6cf84891b4d104e01d90c50e7e1e641d9861f0866369a0c3c65500760dfc15682a91a52144c28d82b12512082c367837b218a1cfc37d87990bee16941d883af030e104c027807f05e20bcc59e85870d5e2d142d88b468bef082c10d823c8b4b0f8c2d1c5ef0b15104e638848f18f5061e1549289052634dc2478d50826b4a24149820b041a154409a83950076061c1588d290be20aa410c87390e7e1cf439d90710ff21e6440886eb0826168c2fb804f07d6087c959821c8b47082c2a885a3075e16942b845f798e231ec2fb87f7891e187a209cca1195a104c64745a387ca314c2d1865b0fee35322d1c20b0aa215bc2d1861a98a736243fbc05b18d1104e247865b0c3d061e09a928906fa0dfc2098ccb18fe061c2478cd50c060a94006801b05561fdc8588c528fef082c2b4821b00d208f20c3c03b072a061c62992a7106d061e1be837f007a061c66a8603054a006c8584187a512332c2f9803d0076086439f873d0f3220441d8861f07c60f9432d8cc5197a041402d81870119104e09a803b072a082c2a89289041a0df41bf82190e721cfc39e87110f322044695849b214e20dc1d883e307ca32742098c711afe00f4082805b011a05ac0c381371aa2042c32d82a50be2187a209c7c5021e17cc85281370ff211e423d861f0c4207f40a984130cf613b43fb865b22ce05ea64ec7c5041608346508c4f1932043c2f9805b0ff211e423d849f08260f742258c9c9a5700ec10c873f0f321c441ca928906fa0dfc6958ca1195a043c2488603106e0ec409b82a5189e0f8c0b58d33801a00549314d2b8076086439f87990e22359c93c839525120df41bf8d2b1a66043c2488603027220dc15281af18be003400d90cc9acf00ec10582192512359c87e8d9f001a006c1558d51216231c402783eb079d4ad60d792b49acf1cfc388820b0aa2))) (q (q (ReplayFast.packedGroup 6 0x43c12e813708f613242128dc10996371209bd2a50f9d02be2f9810f0a2214b428781711aa235642f9810f0a2214b4287839b0362084409b87110f9a42940da8d6307d201445ec80af0ddd06c6288850f03621f1c3e4879f0f5e14342188f530846112c21e8f510b4b153c1f48051079914362878bd907d23d441ef8ccf087a3d4c0478591083106c623c847b093e13241f084251ea235847a94137904617cc30f8655026e1c2c3e2870c826f208c2f9861f0cae196c32a86210d32211c2d2810f0736429409b81b102d605b43b387cb1eaa1d8410882970a1a0a623b3cd2b08f1143618e87490ece1544027821d0a1a098c2c982511e951d9e16a87670eee096419445a58b4a06cc41187112149358e23c849f07c23e026a8c50f0a5a35442f9810f1ace207c41187c50e2211e48528137093e06cc6b1817307c20fa47af82a71ecd359e287852d1aa217cc288861f0caa196c38687cf0e2642940d981b51ed60a9c7b04d63816e2f62386c5f3021e11e423d849f09920f8421284c702d604dc38686f9108e358c1f48f809ac72f642fc84311ef935862188d5f87d22f626a8c5f3021e35620b8c5f3021e05c46a88d59a18a1ce439f873d0f8a1c444088d2e9aa335442f988250c3e169432d8e57054e39526a8c10f0e26429409b81731caa0a9c72b81b71cc11c3e2a8921e82e317cc0878171026e1c2c386870f0f8a1be439e84790432127c1f092b11cb505c60b8817302da05ac2f9810f1aa20fa46ac847908f6127c26483e1084a3ab42658eb09ab31f3c3e28741103e0864310869f1cc135462f9810f057e0b0418a830d05fa0d142638bf3174a2d3424f86590cae0e2423c87870f161f3c3e287690e521c4c3b1881f05a6429414c86210d3e46fa037c10f0a5a143c013800900de39946e48d511d1217ec85090c502d61ce439d87c50dd611e424f83e1098e3ad432a8d538a9e0fa42b94d51821e399466b8e99218a1cfc3888139054e3a8c0db8ec29a9b11841ef406f80de352612e8df080df143c013800904ba01bc21c8f9680df043c1cd8bd912a20fa47c283df089610f47c6808f0b2210643da8713000e01bc09b4d43886210621e2cd1f078a34e67cc825d1d890f16013800b001217cc08785110a5a143c1e290731a7211ec26484251d72132c7604d39a2a21f3a697c1370c3e11e40b58d2e9a57127c26343c584ba37bc2f9810f078a11e43e2881f108e3e521e2c25d0be6043c1cd849f07c23e0c0288d3917b225441e28d2b08f613242128f8b011e16448724d2b8f9e1f14389881f026e187c0b58d2a9a7310e47ca4d378f9e34c638981369a5f127c695c655098d347e76c825d1c95346e21b83ae99e319449244ccf8a22143c22583df1997004c2114cc186ca444a65ec033005a36f2650d10d07650b3e16790c49923096c15c8c9098ff431410f8c658e8a1cea351c81105321f9c1a88620848715046384093822201e408980931a7232546608037021a090c3518c538e722cde29d90c48d47082c838875b052e142c2f885fb043e35ac027805318ca358c01e8103094e332c88f43218a7e17d48628297059f1d6c39c42438222090c03c8d3904160b1c6a48321093235ba121c0791a72043464a820b04860b1c6a482cf0bea0c82167c2cf06430ad46bb42cf806e14fc1674243a4f21a8c69240938226044403c820b007615040498c8d18fe04341218c890642323c16390c50e7241c43ad82970a1617c42fd821f1942012c0278053189e32641be838107fa129c1f0911f0a32006c12843218642126c59b432186422cde15a8cac864301e4646810d0a8200ec2fa82cf98a64312121c10d0a8200ec1ca8345041608341c0837b166e32f464782b5195a17d416785512142431439c873f0e7a1d6c3fc87110f32204414c81390766188412181fd09ee0c845814cbd84160b1c3514cb9a2ea31de3798782966f125c65240938126095459b4c5f840247b2626c10701852cde93c8cb9092e34ba049d2790a8200ec1ca82551a3632e40868b37214243140b5873f0e221e6409c83b1106e06bc1f1809318bd2cde93c8d1b1a622cdc6268d1e98a70df41bd873f0e7a1c444088139250a1882626d279047234c259bc10d0a8200ec862873f0e2208ec09b817318bd0c8614b8299058e0c840e091e9104d0b3e2a0803b041643142fa810d0e721cfc39e875b0e221e64408829705321f9c09b83b30c42187c16382cf064207f427b86d90382198c41687248deb150465e46a386fa0dfc1c08b3704822bc22c3d271027104d608a85fb08f5044e08881131922095493c8d228227096c088c07919d2320c088811319be1bd4658813519c60adc680858719ca1b3c1be831f0d461abc5cc46a38d4633e237accdf03e604ac0e986f498930a64428c7630e6d1bd642886f4988f1b8432f88350f1a0e325bdc6e107191bd6672837d06f649e466d831f15660d4c5bd411380f233a40888ce30226337a0c3c4331031044e089837d06f60acc15a8cb11a02043401c85f5030e208c3888139035e0dbc36786aa82270acc15a8cb109363402088c111188e337c10582c702261bd2352c0ef0185044e35281129677144429086328d4b1b3c0f9811d0c02121467c84e12552336c35282b90d611a961be837f05723394352831f1675311e4288cb08deb34042c3c49519f1) (ReplayFast.packedGroup 6 0x19f41a8883b0d4d4cae3f0880ea65315542c545d58bb21752993c6d90c2e197a992c011003e0312983d3070d594c7e17e8221263d4c8e2b6931aa643010c0a5531f853e0b8a98ec29f05c94c6e1778f88a6330a7c8c546659f060f9c7bc46618cca1adc3305317801208aa98ac1a103a14c4e1a5867d2623185c353530f81da07ea986c09f04994c2e88f84e28f77465c3dd91a0a357036c0aa91aa8e571a9c39581be8e5f1ddc39753098cfa0c928d5c3c30c7e46aa983c719068a1e1c1c441c38262070a959c31525654c1617e92fc98c3318432f53038656092a980c7070ef94bfe00d801501d94bf614d90aca5f7059c17452f982aa128a183c3070ce53a6602892751d3201f297bd2b70ecd46ae8d58448a5eb11b42514b6f85e60bb45b750c3a18605ea979c2fd05853aa61d384f31d514bc614d8d58a5df054489146f98df21ba28adc34d22b5138627084db034a447a976c63b09490b563b482d4a5d7079c22448498ada2122974c3eb07d23dc2973c03b07654a6e028929b233d4b9683e8168a5c718f41788662a40b48140bc52e1824607ea82fd05f1d1a10a474852df8aa60f4240cc4291031426e0bd909b0cbd4b7640190710ecd319663290c4a5b7059c17348498dbe212296cc01501194b5e1f38fce8ecf154c3b3482784020d5c41352d5824212120e2c32b057d070e0e181d903894b4e0f081bea5a329ac5d082f317c14b3e195836ea59b30fc5e582ef16d14af604c92bca5973044964c5b318294b1e2d98bbca1ef16cc2da8be2810343dc040509d8c7a42748d752c5809e4a0292ec55103621d0c2b84e398dc2081492e4e2f9c5e38e41f28e26a587018c25783e0a5833c4c8508f2ea57f18f40a890d69a27002468952b59eba4ad46f052bd839602f295dc42910094ade3a487a521a9487e005921ea4bb492c92e8388a56b0f9c7af52b38da218bc2c18672a56300ac6f252ab865e093a954c3c309494a6e88c807ca53308841735285844235427c4c63d0cc53dce7c48f77085a3dca7c4c42908663e22940c02f00fa49c687b8804a4a720b440a52498f32370291ec27f0bbd397672e8f730862396272ec4370852397291cc09b0181487e009808ca41f0d0491e81a7018947f601783eb1d5b013c0d88ead00f947c622690e8a3db016c1ef51db8bea043414c4d439a860eba8e7c6a1075d472e0868f60a38720a432f4e3d814609321cdc39b1c7946fe29c91f0a35f080c91c5187840e461a7aac5331ea9431e1be90c69b3700d46cd51a181b6472a8cbc199232d462610391baa2bb15048ae50a582c642928bac35322c935460ad8d50997b00ec65e516f86a2494a8b3c20122e920e61ca8838906f0e5441b515d80760eba6e0c5331b8131c62998c70a29315542ab86d6a24718f416950fd8a3a14542c550e580c60f72866c1ef03a142c62ae83dea15f017c0fd50a5844e0b9a06fc0df03f5428624a849b1e55427e0868586a13340a434f9024a0e708140bc501b84260e7c2b290ea934f08041038205134d3e367c684330852406a7c6d00d085a40227c2c5c301a21e2c3c487070f82205c8c480f68bab17542954f8181a2170c2244f7d8136093a7b7c6cd0d551c9e10080b101a21c9c8df4f618bea0a5a7aac3e522993d4e1a281ce9ea3043c9394587806e161a66bc1cd21290f3e29a8cd700060f3a769c03721893b468e190c496ff00e41d887910eb6043414b924b16fd3ad63ca880d0b753ab683886f69af700ec6bd421d809e15cc3a1821c9d47026c1264e998dfa1e9a0b8c489084e05c2107c20f0a5e4a6271ec1150bf631226f6d1fd221d37a6148822d050137061f588049b5f15442b84daba3b603da6d3d20f088d04d626581348fff20b43ff43cd80a6154c1e64d9fa2920eca376c6ed0f2d34c61c7836e81b334c43cd40d581aa03643724d9b886a0eca6cbc2e505ce0a7c6c4c2290a5535fe06d91c69aef1b8c2e18207071a35ce8ae87889adf46bc35346a38bea04341d887910f361e5c3ad87130d4535ae02d83dc9acf18ec0a986e105e60e343c387190fae20b40bd84a507d2198a6b1c35706a229626b0c06522dd35661b191229aa30c241734d43a3fa15c24a8c121223d1d9e029821c8e1b15641ef470b8656444232bc7cd0ec10ed6195824e859f1a1c26d41718996303a057c59f084901be0228041008e009c00583a50a8e0ed42a2806f015e124c0b8909904ba37220b8c00b004e02bc16784930a5a3994288810f04aa096c7408ea3049e0c7419581711d110b3e0058027015e124c69c810f0a22097412c825f1e9e3dbc127824d063a0cac13182711eb23cf42fd8551009e08743a3875f053105c62fd82cf053102be68f8171015d0f160c181fa82e30f140b8450d84ba3b6a1e3c1a109c50f1612e8edb09163b5a0b8c511078d01be2888027001600241e2806f015e05c41e3ce3b04321ce483882551c7e093413182711c7a06c62a8804f043905c6296850f0736097476d85f302e23b441ef83e1199e10f47698591086204dc5ec89510de21cd42b584b9182505c61f48bd908723b5a09bc08f0b22350a057cdcb04ba36ba037c5110a5a143c013800b0012043c03785f3015e04dc6d881710f8a207c2f988471bd905c61cd847908f6127c26483e1084a379c6f4854f011e16442188bd912a20f1c87241378be6)) (q (ReplayFast.packedGroup 6 0x48728b0c20722c1501e31d8662a2c3458407b540582a618ec370838d0f0e1c643eb882d20e64944249865ea5db054c976521d86ce440a89ec2032439160689e938c8af715ec2c090eaa8071b0c2f3540183a202ac04953ff87b64dbc9fec5610dad4fee8a4858aa0a3122424a9050a7f3084c14053f7a2220a029fac36d03ad48be116922ea37346e417453f380be0f729f8c5c510914fbe103838a9adf35bc1c552538ada17149299258a7db081c3718f8507154fae2e2826f0e9e212636f8848a7d317248e4857f04dd4f9e273846d209d4f6e2e186df0ada179c40a881b0fae4f6a9f2d16101e94f062b693c0a7c7067c1b081d2a7c3056c0c453df847608e40c453dda06a123481852318426147c28b9230a7b71f0497553d98c0211fa9ebc51b0b154f562b68662a673147c99c5179a2f203e29e9c0d124b54f4630182a4a7834f042f35253a4a6179a63fc2ed18fd4f3e0239078a79b166c20f53cb86ce47629e4c369246d48be1178188a3170c248c541d9868e090437185c503b209b40ee81e3245d07663a890ed0eee1e0c19481d922c54f1e6bf91c90aff1f043ab45798af215fc8754f518a8212447a84fd5821e04347ea53c58aaa47929e1cabf16f20d445e353c1a4a6197291ec59924793d8e3448f62a6c7080c9b1531f8c964c7a977c2f125dd464e2e49192a633192c98c53bf8d0e45c296dc65125b547c62cb91f0a4530d949144da78a0a369a624c21118914ef622890b0a77709747a053b9a772097412c8f44a77339d412a8e58a76f26344ca846d130539ce7398f4384be095c12d8e509ce73d0c72b82551ce53d0e12e8f42a76b05ec89e8384a7670ecc27c87ed8fda1e5262dc5410076316a9d8caf716060d2454e53af97660d4c569523d8abe48f29d6c53507d2014486952d382624b4a7a1c25904be3d0a9ced39d04b209746ef53ab892a0eca9d4cdbf07ca371a822c3eb07ce41126b3c2051acd38ce24a84891c654e9e7c78ed709263e5a9d2c53d1f314e8e02780511e713bf67798efd091e3bda9d0c2c3270a0af2801d3a10936124480153a19ff2124c7f946218bea18829cfc5f30c414e661a49398a6831b849a0539d9b6a09546d84a5185de294296fc04f25bd09fe13f9358a5bf14ec869c02d21a6431222bc457018d0206402802f010142f601c849b2179183630692dea54f00dc6e850f98a7243e27dfc02f254e37026fdcdfb04aa37827aecfbf04aa3d72330c6610d9a18b4355539b8dc635cc8b249fd881208f2330c285051e11843308313010e1b3423293690d621aac15c823d13fa06229ccc18f18bd2d061788b40a72f04c453d4f6386c60d02330c1090cc1318612e8f62970706440c78b82947b0bc46304a2f945e28f2919d23304821dee3bd87551afd4e56750939384ba3db2330c4650cc14e461a68b768dab1b5499bc12109012ad61a98347156928be1798a2e8cc3041c3305307848235fa424c56d0bcd1986983828b050a0a3c7b7846126ce0edc9b486cd0cc21ac426382b5055e42b411e821b0abe031c7538ba117762cfc530884917714c1e36693368cc30a141478f6f0c2211849b383b726d21b3435884c7068a0d8c15a82af057242b49a3823d0abe031c7539391271619845ec8b49158e29ac0989306a723304c53f8adb16c22e4458f813105da090477246618dc24e2c1c38787105a198432f856d0c7a2d7a9c7cf25091e3c429c6c6e307194e2e17782f3149d4e261a98384a70f08140bb53858236052a9c1c24104d54e061f38eb2a6ff0b1c191531d8fae1c928f7c1fd23dd452e31686729b2f452c8b14d8985fa4cb46cb4b7385fa4cb40b392db263a362251ecaaf05da28f2549ca9305da2dca923c1ef03ea02a48364ea79d4e10e4923537d80a6087a8b4c4f522d14dee31d90d6987b13dc27684f318794d8e10281fd13794b7e093848493fb056c9b149e5828a06224edc05325bd26de01e808c935726dc4d582f305e2276a4dbc9fd136e0bb44f25379801e007405f537787ca467a517ca3305de28ba9bac51f0a4a177a5e8c6e10711299e08e814a94ab29541778a6696df2dbc5e8536380c24d8a9b9cbab17f60bcc53853298a864ca29b8c54526514dbe2ae83daa6cf143c9b3506f802e004c004822720de019a9b6c2f317d12d3e0a98151169d4dae37086e317f54da636a86cd22924ca49b3c5110bbd2e760c8818f17394d9629c9280a667147499953638daa1b349aa5361a06e414c1f29042a6bf41041f39034a6bb026404b81faa61b1b549a3930d21694d6e02f83dea5d718ec1e192eb09494d662cc824ca6af028c0fd5355a24e08aa9a9c145062644bc0e980850106066c0ce8025042e0aea9a8c29b1ab207bc17240c58012004c062534f808603149a6c01b02954cfe178933ea6971b841799340a693004c1ef53478b32092a9a2c353026213cc96953438fb61e2a9a0c353026213a4969533f8db207f4098933d8c2e318299dc7c10f150fb61f6849109414ce600b83dea6330bfc98c533786da1ac299ac51b0a42177a995c505232e1a0499552d383fa4b4c1c45307840a1b84366815118c241cc3089306a5a71e1c3c587190e524b4a630c1510c7a318271ec33d1c7a0cfa395c4f50e554cce29185dea6631efc8ab532f833e0d8414d833ea65b084c10b82e2a5a74b4c0bc525fa4be) (ReplayFast.packedGroup 6 0x1b748b054cd8786464aa65c6e30bcd344668893eea457008c00c801f002222628b7c5c512e5328648891911315317e915916e904b02c462f47f78ca61b5a09ac03b0a82109c65081348ec714f42fa94250ec620943fb54c98c8e0b8aa63c19f067553164ac83c3129d11f6281850108f9530e3839188a8e30a6c17182e10d9651c2a60c35b22054aee29c92baa97f17142e188d72956253a938d27100fd4df62a9937ca97b02d407954bb920a33c44c854b9a17225daa49c28d1247248c0839493124552de2c28672888311049024923873a0e847538922a96b0e841d1890923222502820ccf111e940fe4328cf110f5409e1ce839f074641048138489207d52ce1b59102925b0a0c49654b18622440a42ec8bb10ba22baa57c29b057924b614389230b6a24b2a56c3a107460b3aa55c5dd073e0e840758458a9530e741d18ff52002123c8025021873a0e8c810902f09263c42810c39f074637541f2903d09223c626ead04d09223caa2e8c39f0742174422c485d911e0f8c00c839d002221740468dd4885f525c0118019073a0044233901310ba118c457842f117a12ec046888f0296375603b8dd51c6238942488dd69c6312342448dd0885f118c4578467003e0e74008839f0742117c45980bf116e0e9c1e18ea5204a10bc8104dd5873a0e8c6ea8e31092e388a809c467003e00440609012a94f11b4817549b8342485a809c46308be119c00c839d0742418c0eb91df2226318c8098ea7293552961d394a0a94713c4272899aa9430e741cf949fa06a3894a4ec3e92049526e4ae8969126e2434273834f073a0e7c8069499a02a0f9c70d5013873a0e7c1d083a31d4e47544ae894f126e12d44ac846d0786404c12f8eaea92f52541ce83a11d4e2552a4ac1072927007c00880c0a12303ac84842e585360b92a48c19b0282074a304c60908fd520e8d293cf03a107160e282c2864b19f419244d38dae134ca414305860a4b6aa47c5610c8a342220cc43d0831430e17690c2a61f4d74987518d86a6272a861c63f02a6430c8c6548d8a7614e42978f788c571894315852aa91700e41d740dd81c2037421142998bea0a62a37c5330aa2350a532d46f14c9522673181b51db135ee2a08d7a80df41e403783b68f7f18ec0a985c301a2111c3df84a28ae717d42b952fb8ca24bea6f6c3eb1bda37022b2c565045a42b411554878026002c93154858896507a053c0a70b3e0932a41c6050909520628885a2a8ff146c289858a999f333c22590770012002c94a83dea8fb112c1ef547b81a202c407a5179840e0d4c0589178a7ab18ec9ea5165869245928f0c2ed23c151e604e90caa8ef151c1f183b6a8eb181c1525429816e317a7d6c5f3021e3eb2196c32d05492a3e5b78a8e83bb00fca1440f381e6077407c54038dbe1e1c3c4882d102e500c331547386ee0544398547183de0cfa905c6dd032213bc62f4f81840e03449058f80a8df29dc14685b515153ebe29983eb1f5d51b60d093bf03a650d40ea52d58c0a4b52a35c24926af027c9ab51a783fe469a77ed0031df918363068cf09137248c48f80249133226c44c8024a8d308bc96d5467855a42b4263546588da49428fac20523e9518e33984c6a84b0454a1254618afa160c2954c919922320a972d2e503f5147e28f85170b15517e30b9004a8bb097c72a4b9386aa0d1c5c953a58a664e92a2dc519083d4fe62da85b9188131162da85b91889349628c85110b1533a610a93f885cb191c172429d853a0b8264acce928b6325493c82551a49516e12e8ce8a35717248d55459813a42ea2b9c551058e15cc40190710eb6087c0018296a73f10a462d44138a7e104c9cf545781360734083918488f7043c24985f308f551560d081d2a8a7139c41e545180ee05da3f0c0cf2445133e26787d58fc21f52a27c3110721513615790ac835315641ed41a583520692a25c3f128850bee17d9102a89306ac349833ea88f0d5c8b454458a2e14a43195201851627028b4c4f5240245a2a21c547076d51062a18632834b0694012509d85e242728f4d1e9071146460d591908d1f1a2c347852aa87f14142808c2aa87b003c010814aa69b002c9a645959d46098c97b441d806a105c3d583ae812b141428080950b2a1072405c591082a202c2dd542b882a50ac27c543b802a052a1f9c3f320f150e61fe9437807e06140465435813a010c0605433813a030220bc5050a02105a27cc50109f150c628085030be611d2a17c2311a1d13e634f84f8882b1414280859108290f2628285030791105e0478416a21b4434a16c5010a06043c23b542b8f3a1faaa14c11d0049509e02883caa84b17ec14b441b8b22106a9f4c0db27d1508e1bf86470dad02be05380aea83f0194a0f542186da1acaa0ec6450ce54ba6007801d01814b5e82b822a9f970fac96b4dff9f923f2c1f48dfe8ccb50749748664a83f15941ef541d9bde37941f28de6a4370cc490d46058c12181436b541b89163dd28d9c48f1f1d3b5e24a849b1dad419e36c867d2366419c35354198bfe17f436b541783fe0d6405881c086834384348859f06815056103941386aa0e2aa08c1410292038a192d22b0649503e10383470715445e06d9116a81b1b0c33150e38c86190429550c98dc61e3c86490e2a8170e340f387870e3244f28d7c20705da47d48d754098622)))) (q (q (q (ReplayFast.packedGroup 6 0x8c00f889912aa0e7c1d083a31166052c0c881fd02623c7c2208f16885f40bc442839d074610bc2668955129e2564a55845f08b6235c4b090fd126e1b7c2b6925320621254826442f885e1336817895520b220f2217c39b205e0a2400f8011085e243449b8465087e22cc0608cc0887f40bc4aa883d09d206bc0118019003e00441d184c11132052c0988f24885f40bc21783c312b110be21e839b295a262c8178885073e0e841d1903b1afa40f44aa883d09d213343ff9012873740bc4b4839b292e139c41e439b8736257429385150c66525c44286171b4a1f8c415842f087e1b64282839f07461a9c41d87fd0c7618f44c28cf1205e23d24c2d02f12b11a6e1d083a3194110be1cf904287371a6ca4b88850c2e263c1a280190a3a10bc49689230456440c29385150c661f8c2c894970a4e14543198289073a0e7c1d190372086413c8998fb30a720aa4106855307363f82217c345292e221430b85270a2a18cc817839d073e0d5c4c284b7085e40dc87e936118b63e5a4c2c35706e60d14a4b88850c2e26124c7c345292e221430b839f074633c417d892306e60d5c4c2c9850982525c29385150c660a241ce839f074610bc82790fd26c220024c2c82b087a525c8178885098e118c23290811079257633d883c92930d84422c24d067519e633c86770ff520f6817828907420e8c486919112b920ae41583e3292e149c28a8633205e0a24442839d073e0e841d1890d12d2253c8c8861708be257487e84e726c120ae817894f08b624da400c93f08da52d23f1c3a120951f5631e82ef0cbd1eee1cf83a3122233c44764781832213b41a99428871303448e94289851216e444282890a4e14543c08633073e0e8c3dd949b12aa257430b838919e24f9c4ac438992aa0a243dd88852936257447a863d0712256425d84e70a021b6433e837524560bc4993882910561ff441094bf2626524c4b047bb908a22ca1e3c94922de23621c4c9750faa514a144c78112d21e041cf83a3051233c44c88845119222144c48389078e266c41e846d0fc61f5c928898511410f1e3c08845293623221c4d49b29450a26422878111922624a4d896929461e0442288c92936266c442837513120f1c482838912ee25a4144834529aa1eec21789a08f770dd436f898e87131404a6a94ab08be23ac4d089970dbe1b24400871f0fb625d44c884bb1142116c23094bb05e2252c89e888c85131e0442288c929361e04482884511922624442899b051213944b4428993360a2436f86e1134224b422f88eb12d21eec4bb4289851223ac1c489978b9217144bb845f13410e260cc8501078e53541ba86c90efe46b2144d4d506ea52ac496897705de265c3c18389040e223414489a1131e25a24cbc7df232e25a21e3c3a1074619d434083c7133526164c4899b09761304813894a908b1e04422867d208225a2422c781108a261427b84f3131126164b484f512a921163c08885208225a44aa86d906a2185c353883b108a1dd43c69167125a46d446b4781a95a1e0237cc6f900fd1e061ba8885130a1404340902f132e1ffc84e86810a020dd4442895509d24bac2318961133a1e0441e84b712b14bae4aa84e9073e0e8c49b92d30976256423683c320794b4e49b887112aa06bc0118019003e00440468899029604c403b8dd68fff008c00c801f00220e7c1d1846708ca258449b86df297e26742b687db0f824bac4ac8cf1097623d444c863d0ffe4b8a84ec997087a40bc4c2868106ea404a842c6df0ada4272809c88512aa22cc840836d2025420628080230032007c008896108d2267426084b70fb62264a328958932f40bc4c286810a020dd4442839f0746253ca55845f08b6235c4b089370b8a1b7c2b689972109411e230894ea08306bc992502f803e0e7400883a129cd40ae102938ca04f22141ce83a3074e38d4817846d12da117c9db90fd0ada40d2810c6e105e64b4a4d2c4b10ca5267636f839f074652fc40089978c7618f48208958931f170c9954985930a26542da895c930b007c1ce80110742119c0608ea712b925d623692f892cb170c2e28875295621824a4c5c30b922392462d0811aa522164b2898f08ce263c22f8975130a118c4a48885293638d44cb4885930a263c2318949110a007c1ce8011118a02fc0598ea8931f2614810845b12ea259425b898f134a265ca56899c934b0e841d19046933b25944ce85b1134940864c285270a2a252487e94a70c66269481589972936231427a8023073a00441cf83a326c240840a581851c6e52841f583e7204d40ae4a48985294a40ac4ba54a7a95a265ca528975295a265c4a489852057259471ac39d0742139420783a7205538b67128e2d07ca38d2a52d0fd1292261400c839d00220e8c230896509ca0e9ca52808d0976529c4c754ed91e201dc43254eb87d21292070c39f07420382468c37506f22342a74c0d1019e22dca5588a4913b52ac44e54e7a1963a9aa72c90900ee21a2a71c6df24a553561cf83a30c765352a70c35d298d537e1c78e72a9bb086c88b498b8a0614044c554db913a054c4b654d9873e0e8c71684cb1c554c961ce83a1264a3a9aa6bc39f074623dc678896ca07f0e7c1d1903ea9770e7c1d1815302a252eaa6ac63d2975237e1cf83a3119a33c446f54d38b0a08f2a68c0d1230503860708458a99f) (ReplayFast.packedGroup 6 0x1c400c801102d6023413f8077003e0384291825110d20904118839d073e3f2c6ff42f787d63f3a13fc071043605bc0ba839f074609fc67880e111a22424436893f019e140c03a81ed0eae065e120826880eb06640c78941293622ba038c16f02ea06fc13f839f074633c4162801f01c2148c12888d1003200440b5808d05d601d403b806b00e22424469893f0a0608f43368197127a09041ce839f07463f347e4848f1fa1065e0678855037e19541c985690b0a19b44a385c507364df43a487470ee20bdca65881b03da064c0cb86ee873724f4011839d00220e8c1378edf0eae052c0f6949b0332250203ac0e1037e0bac13f94c902e60b1400f852304a221a4436886100ea0e741cf83a304820e6c1d48eeb1f9a3f2415882ad1fa23d1c7e2848f069e104a1d4c1bf0caa0e749be83e70e8e3ba43b882ad05ee0d1c7e1439b873a0e7c273427f803e03842918251003200440b5808d05d6149c011839d0a3a0e7c152822b04fe248c1cd83ab10d221b443082410752128416384e79f420f9c7d144a1873a0e7c7dc83e71f6d0eae17580e104fe248c1cd81bf0032147411580230a4e0a94008816b011a007c25088d3281201dc45280bd0755128617580e104fe248c1cd81bf0032147411580230a4e0a9400f852304a200440b5808d094201dc4849409115e02f412080b11cde0b1c73344a1803e148c12882eb0752487400f8011017a090445583ab816236cc1638db6875337e41638df28737006400f852304a200440b5808d11da53b443288cd0736229c05e8241016236d21cdd4b3120a0a342d9890084ff038446882ed11da53b443288cd087e1e3c135c205037e1bfc25c88fb0a06054c3798199031e23f4a4d88a681c309ac1cd82ed01c212841c1827f08c60a4213fc39b05da09ac0df84b911f6038413f83a30742464447e84a100321474115816b073a00441cf88f1011a23e42368df71c56388c029855307560ea463f8dea894352ac47b84a1050e2402250c865037e12e447d827f1f020f0c25f88f084ff06fc25f94ec81c30e6c176826b07460e848c888fd01c209fc172c28f120109fe23088f7037e12e423288fb11e2054c1e191570f7a1f5c35384a084d709ac13f82eb09ce06fc17281f50c8e4d4444688750ba216cc44144e7837e0bac323935108c225dc230846712e616c44a7427f837e0bac14d94c90736038411082e503de191c9a8839f074633c41d09191097e1454273827f1181139e14d82eb037e191c9a882e503de0e6c07094c904420e7c1d18cf1097e145434d871709ca139c4b4471785360bac0df864726a20b940f7839b01c25324110839f074633c425f8515003e148c126833b06860d8433a88c90dba06fc323829b2992088417281ef040a007c2918231049a19cc19d8611068a35ba34dc01f0a46252445d4515829a0e8c1d09191131608141b9851503221cb43eb869b132226244a5846d0786128234dc205029a1d9228ac02302d600440d7814b07460e848c8831d073e266c34d897b296a13d409883c31e3109fe00f8523129109ae0df82eb04d609fc1d183a123220e7c678898b037e191c070839b040a0c7417582e526a2053438b869b13221d9445e83610a291c5e07781bf07460e848c8816b003200441cf871711c2237423684bf011a234c03b83c31c551c5e0df86470536532410d82e503de05349a883a30742464400f8523222e1d4c87687d70f061c5c9f7834510891c5e35b86dd0946266c23689888883062c0f78733085e1d5410d826e84ff0e6c1758441037e007c1cf83a105ca0a6c0f781f529921c5c13f84588ecb0dcc0c88cb88e2f06fc323935112ee1b7446c8515068a0d848c380b1116d14560df829b05ca07bc00f8523108903861cd820505da0bac0df80e129561454068826b11ed14561cd82ed040a038428a828510c91a9e23688f88a2b0e6c176820501c20bac220c1bf04d70a6c11094c881c30bac0df843f0c8e09ac9a880e084d703240df801f0a460e7c1d080cf01a22364172829b0a29038621f80c905d6038413585d1051e218406d887484d710fc06482eb037e007c291839f07421104430888312ca0b9414d826b0a2b07bc22c86cd22f5110621f83a3074246441cf8461078e09ac46c88e111be119446988dd0786139c236903c84d71b740df81e307460e848c880db12de535c172829b03de53244b5821b09ce11b488587e50fd21d543c6826b071608fc1a2833a81c306fc00f88eb111a036c172829b12ee07bca6480e104ff1b3413f8342887f233406780db10ca118447b442f8c8e0b9a1aec35d22050e6e17594c112450b4e017927085130d7c14841bfa05e008c00c801f002210bc25d8899085e06fc25b843e837f0e7c1d1842f19e20e6c8178289110a24344aa883d11ea1a24266850106ee18f40a882f1116607f409884e9032205e490287150e2e1d9439182d3037e0a4c1a2833f03de12d436880e1129e036c46b9341125910fe8178937085e12ec00c8011011a10fc1cd902f0512008c1ce890d12aa21c426680770296110471881311bad110601180110296217221fc42f09760e7c1d18cf1073640bc14488850046006400f8011121a255441e88f511320ddc0a882f1099a22cc22084e9087e411c96944cd8d120d94914819f0d5e0ac40e94441907a140400c8011205e)) (q (ReplayFast.packedGroup 6 0x242c36f815304060dd4340819921ad0c3e4378213042a23cc187828110de008400b801d001e12dc25f84c112a6255c4b1889905e2080ca02891f06ce4ba482e430f91e6253406885050a4a007421183810042005c00786cd04f613048b88953096e22644ad895702d2054c101863f08da07ec251818b28e61f72181c33b06060c3c68c433b86060c3c14888d50a4a145c00e800f08c211942118311a0ee3a9a187c8d5051e217c05a830f0a2e00742928215001e118c22f907708464ee472e842904aa39e2187c28f25d10c0e18883a30606232c19d88910622239c178830f042a0c341e3cf5b04aa3ef2188c31906210e8e473830311960cec448836906ce23a41d188a286070c0c188d10306220da4474433ba2a60c44474430f861a0d1418788cf042e0af415d833b11d20d44451940928890ceea59915328790c462d9828d11c50c3e10b821529c2228c1ad833b067a440c1878891042607bc36582e911960e84474831111ce0e8e99f88da80e306ac03843a1842e08541b1913a852b1b848b0419387861ee43e984490d864aa20bac63d02a21c643b4882d02f24bbc32f812b249d05be2fa83e70aa614f40178395009e0834163937d0e921d1c3a287a50df61e643af87fb079a17e403e83af1ec20a542e3841101a205d40b781931b4d0e7e2538d60873b0cfc19d82e58b3a3a8a0e7c6670dad06fe04e918481f331a408290a900ae015442640e1892e124480040758c86159a038c217042a1a4c1a14023934e0e1200fc01f1c2e0fa4807401f87ce0f9470e4019840a16048394011837e12fc00f852300ea24b4126892301c2073c03881bf00220e8c011801910da234ca0480bd115e02c425c8e931ce224f41208800804701d4491892d01c2073c01181bf0986440c42c889328120d6c44791a7112900660708019002205ac04680e1039e0b941ce8071205e21c403b8e0d1c2612244aa407581c2073c01185e100e20064008838300ea03e40b58205011a4e343c3871907420b9414894ab004601c4102938d0f0e1c6437181bf09720f1c89e839f10ed0f1e0b5802302a2054ca6d8f85207d0e7e038839d073e44f4839887b10ea12441e18fee8743008c03881bf073a0e8c25c893f127a054c83990030c5a16cc4a540f980ea03e407081bf0986008c37183830bc201c442c8207271a0a447c2889c839f0c540df40e1837e0c5400f8523050a0934011828b12461b8c2f083a10ad2038423083c71ae6008c3718071070e4e348ba8355068e081444a81cf11410e861d081bf229618b47d843a1804601c41ce83a1020e417c2d98968875714f41d843a78dc646ba1cdc3e91fdd008e03a8023128e0e6c233886c873701d400c8011128e06fc18a80ef01c212e404683aa804710bc0118983074e2582011c1bf062a008c217839b00ea006400884130986498a217c42f295601c41cf839d037e0c547f78075050e251c4b983c309722632217c01f0a4609341ce94952771008e0df858513060e740df831500e20e8c2178ff30cda161477e84c3037e008c008814b0972526c9db442f837e19b418a8071074610bc82d94a8885f06fc2c28982882701c41ce839f1c1a383c1f285ef1c290eae03880230032007c1ce8011073e0e8422f80c120be226449b94c500ee383a1d4ce0f07ca38521cdc071073e0c9e1f383eb1ff90b96038839d073e0e8c7fd8ff307ce3842135c63f12e9073e8eb888e80e306fc03880230032007c00884c3205e226207cc89701c3130c0df407180e20bac145892305da038417281bf0516248c102837308c212e4142828f131a25cc1e388e50a06054c06d844108c225cc4c18465128e258490b8e351329038603881bf0516248c176846108ca03842f080f9121223c4142933311a6508c33a81d881f301c414285e100e206fc145892305da118425c933301f21af433a942311f623dc21f815326624aa207cc0710516248c23080e101f201c4070828b1246081417681cf01b607643dd91570f861d643c68d7f04ae458a0e7c5b511ad03e648781d911b101c60388075897e06fa038c0e105d606fc00f852307420e8c038892d05da03e40b794ed04420a1c21794c903de07d4149824f05021b3427194e5125a081403a88830dc60d1c43f922d21b901d6496820506e652ac03b8939128e01d428280d10dc607b43c5940e81f324b4102837329560e7c1d1839b01f240fc13587bb29ae33c40e7426b925a52ac488896d050e26343718f85281d03e61cd892d295603e4434890f050e0f0c7c0891481f30e6c496820506e652ac07c88f710ca073e068826b01ed03e6a558019002205ac04681bf04420a1c21794c903de0a4c07c839f074221d41e18e29242e536443f40f982a624b410294ab07521f4c07c87050f120d1c1c591630d6e4aa44b940f987521dd44968205295603dc07c80d1015625cc0e781770e321e1c8b2916329d20d140ea41cf815603440f1892d040a52ac09581cf29d204c44b541cf839e0d141b683270cfa52e21d4c92d040a52ac38a86ff0f0605dc07b80f902560344055897322ca458c7a994e8873724b4102837329560e7c1d1890911e221b449c8cf10a0a034449f807502a636aa038c019002205ac0468071003e03842918251003e0044060939c87271e3c8cd882e84ff1dbc39d407180e2218403b88d280e3) (ReplayFast.packedGroup 6 0xb4418180cf06f2085c1098215094222b448380b104820c8c6458e6f1cce07b4166814d082623ba168c20703fe22b2038c289089201c410381ff125e0d9c463407185120c0c131844905a2245c038836106b60a444cc88c7032202c44978303019e11241a2846d01e201a4340878b0e520c3a340c449068a084c9f783850dc20baca6989a288db26644638191016211241a287010e460c3e0e084e9061d0b461448303019e005c224824105a2063c4638367125e11b437f870521da1e24294c26d0d72503a236c303237602d44b342d1860609040678449068a0c8c16886c12412117c4cf42d186060de410b821303da0534168841312050b46109821505a2054416482cd113e0c4c7ce43238606090422483450eae1df4188c26d0d7e46b2168c449068a0c0c1bc8217042608541918f9b0efa07b40a882cb113e0c4c7da4289802e117c34b85b3117506661ae829080430e3c148401785120084168801708920d9c2d988c680430c0c18882d1002e098c2f0937508920d14294802105120dec1b5835f116a22a40cc8241117e4f1c343840d0dae136c254911e85130c0c14482d08623005c16884490606216c43985b311120dac1b2831110ce09040ec93c70cea1a04206917110f90a262f0846c802f0c0c13182d10bc24dd400e801701da0a243b2887310ce063c1818449068a16cc1208889278e35fc206875121da1ddc3c1832922ca19d4340886b10fa0dec26d86d70d5612a42e8476585120b440ff8765016222da3b2c2d105121d940ff8303019e02c407a86ff21da43fc3bd8241120d1dee1b484488ecb0c0c0678449068a1b8c4524635881a05446d3428985a218d43b28303019e178422483450162496c144835b125d0a26224830304c60a223b2c5e108920c0c1318289111118d62d982d0888309043bd91b4862311241a28303124a24bc1b2890704824f1c6bf840d0ea24efc3bb917f12510b46188886f12e2226c4cf8881118607fc18185c90a0a11241a282d1132601c4489867d031e02c48d6930123750b4644088c303fe0c0c0678449068a0de428b8525032219ec27788bd12561b7422087650f0605343fe863505a2219447f48bd88920d14181835b122602c48d690e70ef9226e43788810622230c0ff897108920c0c13180b123761bfc8768d7f04820a24489486f8622003c28b846320ee005c00e80bd08920d1418182170042085414685ef277222f44a6886f1162226c49980db016207fc45291890dc21bfc382896321da1ee43c4843f1afe445c8c9838511e609541f282c71ead22f6292801d08463a9a188c44906ce4ba4292801d08460c0c1318517001e0a44188846320ee3a9c22483450606008400b801d001e226c4a6886f12ce104436e8783230e43b412c8d7e8623149400e842308920c0c0108017001e0d949df831111362534485923312b50c46007851708c60c4245dc95f0b72267a45cc40d278d22de181919d0b66245a459c1f3280122be03190ae915702cc87348a783561a4c92b8483067d22960589182914721dc0e848a181a2081c05a8143081e227607a86b9239a1bfa44cc4250b361ac244bcfeb1fd212247f240e981d2009244ac2ef17a1224e033802491231b44339488f840601dc446d129109115de95b937c8aeb15dc2838574910b15749fe4883a10e1d9a315c23105010046008862a83bb00440ee487f80225182347c0110d1d069600881a490f7004487748778022478a2bcc0110af115ee008857a90eb0044871487180225042436c011232921a6008924690cb00446c4486180222dca42fc01120dd217600893528bab00442ea48598022495242ac011249904f6008813c908b004486f45d78022175a41ec01123f120ee00890689057004487d4801802243aa3ffc01120d905860088160804b0044012452b802214aa3f4c56d24b11f9610b821305fe44da3f1c25504ba399a3eece4f04b23cc23e9c20527691ef60f986d687471b741d14135891204d23ddc5c529951dc610594188acb01942b2476f8dbe4f5220ec42b08391ade2a193c4865b09d435b412382460cb23aac54127490a7629a8ed282bf057c14e47478136486a399c3ef199d038e00882630606038a396c377257d1c5e1c18a2e8d6f166498646a78dc24c8a34dc3e91d31190e36e93128ba318044a8452785da38e2291c6e1263514760838e7283330664912451583ae07548308ea70f661aca273c31505791286483818f115911b6131829088cf02dc4374449842a39cc08392e885a31e0c876878b06f2033c103882f05a207b2220c6dd27de459c42d443f842e084c18594c8885f0c5411e441385fa0b82208c6dd28290cee103938c861f25e445c8927130e02c4905430386060cec18743bf83ea0a0219dc28506761494974801d0846145c00783bf1d4d0e8e1a593ee861f0c0c1428303061e0a1c19d8468861f21bc181830f26f20e8c143895e874722c4181833b129a034410a80b11e86496c141891e861f0cec187846312bd0cee07585dd19d10c3e43782170042005c00e8525042608540078423129a14142e180d1061e4bec4ab833b19d246e4366814d03de056c8b88343113212fc4ad890b0406258c1ba868103321b7c9bd433b842e084c97d89570042005c00e8215001e07c40fa82e90c6a1b2c32384c122e20d0c4b1889912b6))) (q (q (ReplayFast.packedGroup 6 0x574329432f92be262c1be888513160cbc29449958cca09744a549938a220eda174c1670ca20a6c17449918aae194a4c7c14d147d26365c98b77069e2ef24c5c24b049214649a4498993122ebc1a78b7493130d541a38b888e871d0c9be4987930629cc52682ef14bd2616a0c86070581182e30582bc93074a3c17682f316a525ee9b68a6c91134a5c444938b14c1222644492928e3b054438e924a92f3028c95549778932389206cc49b01b125d600d824892e707dc0c449718146093a4b7c5430d524fea4b6c09d08b125ae0b98f5092d30a6c1b7468d8d1a1a4443f49638d96258a4b3d0b528d52596467921e81cf039c3398647045521ee05c887a92bf16744af49638b42192a0d1c1a303f6047c1a149138026244a4b0c1cb26ba4c3c00480c092bf0cc4125495d8c0a447a4adc34306dd256645783e092af1a1c9e68ea68603449c96b40d38602034c33949558cc20dba4a5c94b27520fac9c0494f893e1a6a4a6c6470602452a4a5cea51d560fa46de4949892e126c7cb4947892e1dea4a0c77b093644ca144c4ed051124fe18980e28c931924326852a91d723ac5ea493d87d60fa481190290916409249cc9f714460bbc4f044b1898e12c40fd40118022224205ec5310cb602f249bc519122924be748842d1d2924b63028950911322241788b3e92572f2c54582ed16d124a644283de8c9f193c7898dd907ce3c6a327c64f07d60f946e9464f9ba20fa4785464b8c9e192c295492784c60c0c1c08245065e1ffc0fd4925849e248e29082a4923f166c36b491781a60afa48ac5210ca5244e00d8168922312c436b490fa0fa072446f490d896205a2485c66b0dad24262bc86b081c707d40718188920f36e474683e71d1d12ce03184b2920b027c076490395860d345be4901889643c247fc02f0a664a6a17bcdff11fe0bdc70048ff87ca0f9c70148fd894e0f7247dc0b7016a26fa47cc0b1157523de0bf81fa91bb007c46e900691eb27a41a789fe8ae7196c298857291e7159c400439d81360e7412448eb968e0bc453448e791d6239a187d009201a3bfc187900a91e307c40e948ef8d9619ca46bc8ed11ae2aea476c35506a62b3a2b1c4b10ac60b7c0b484c50ca523ae1aa918c91d310f483f48e7937a0d644ff48e587d24a6a471cacb06a62eaa470c0452471213604d884d00c2211246fc16903f5237680b83eb1c31236e24d8d7a91b31d0494f48d786b22eba46ac4af07b9234e2998d4291a3013c2a892ae919f06040fd48cd95fa290c1798b1291974d7406048c990ee07ea463c11b004903ee07d81fa918b14ec2978e62825307c40fa81289187200435548c193ba282c17789f0917f4b3c15f44db8d1e136a45ec11f02d122ee5b78a55151d22de5e282ed16cd22d629f8ed2915b22b412a825d1ced135e26b87bc84a30ce412848ad9cb609647a348a99e960964730489f84aa3d7a44dc1a703460092259c4b323e504f6021817d26ba04f405f81c721e9222617682f316c122061bf815b03f521f62e2938281c704fc0a380e290f3064c93d42fb86b60bea09ec00f26ba010c09e80be90e713d4317486f86b64762435c54125cd219e2eb886381c60a0242dc271014d215e1fa839e90a70fac6bd407f80a20fa40b9802b00fd201e96d84828fcf14f48a647b789361f9c88383aa8ef71dec3db8f29092a3c3a3dbc48909163c523bdd38f1e590c1e32383068ecb43dc3a8cbdf0b722ff2397c4230842166c26f45ff8e823b4a2fec6330d0217f42ff85ea8d034f5c319462f8db24c42313c201069247a48a24621862e52ca294c8af07bd13466ac8632899700b48e244a18a7a201a242c283049111e600d824e88db0b1c9be44678a7e1882223c53300720eca06cd0a70072036221dc37301a210441038c7687430dd406d83238e5e46b2187c4cb091a303a168c009197d0b3624286010d061aba164d079076e002428783de85130644207843b0f6e1ee43ef84470d7e1342104c0d1238d05366b18a31069628ca0a1c2b52899035e31f92f881a718bc313852a817b231493a407182e63eb200bc10f092211e2007c449068a0c0c144801711120da41d0836d10d6219c42d8201031e003c3be878b22aa46b2007c30300e2034c06b801708920a24444836d10b60e84433818f04820da44358201003a003c05e8853068a085c10482150e52050c7288e6f037600dc08686e518a5050e00b8289111211241b6846710b501c600b8449051222241b4836d10b60e84433818f060609044358201068a0de4191807105d60c4c17e838510ae218c3c1815121da07b4363826c80e3005c224828911120db442d83a110ce063c1b4832306060904435820106f2085c109821500e2218c0a18f9b1a3a3ed416581ec82870c0c1bc8213042a050c0f682cd05923e720a1c213042a34141638d2080e3005c224828911120db442d83a110ce063c1b4832310d608041818379042e084c97d82e110f2053428181ec802f0c0c067801708920d1400e800f00e20da41d0836d017a0c3c168846d028622c2236c44906da1b8c22f88c28827090406787570f1614a2168c44900e20da41d0836d003a003c05e830f05a2005c20984a108da1e2a250c449068a458c22f891288db02c4a618302882702c4224807106d20e841b6801d001e02f41878303019e063ca618322861f) (ReplayFast.packedGroup 6 0x2b02711ce231c6d3d3e0ad88658c9621927a6d31704793d2e11892da8803100411e4c2189d230827a4c1c921e93c9624c8f249e8f405480f83e520193c2e00692d88eab3c2c3aa8f7b0a623de226bc4ab0952135a7a1c63d02a2426a7a0c8af1e35381e1f28e069e631254a4c4e1fa02240641f38e1e80bf027c02f80ec8fff1ffc0124ed79dae3b6a6e5c02f0072372a792c4951dfd03a65d58bfd06ae2b2a072c0e501d13c7e4a094749e1f0f4c32646098d0e1822785c7550a7e14d481c4eeb9e163bac7874f1b897e12e41ee4f199c3640341f5901e9e2f4d0c9764aeba0a22baa787d41b1ef52bae818848b2071139627884f309ca2baa785cf9723663dda719d053206a123c8264e239c66388c2458e269dfb30545d9834b1715219e77082cc85430a844334eeb892a12247c947e186f21f82774c0b301e5261699a89849dbf3dac76681b51cad0cf614d8b6f0d960cf275bc59b21d13a660618149119538be21984391b792fa6717904520520fa481c44798b3a0cdc23c947487132e945ec8a0517ea0e245f24b4b97d20bbc5a54b8997124e4455e4e65809e15447324e9784c64972748caa705de2b32747c25d0cc91ab640086ac8a5322bc0fd852901ca009273fcb4917420bbc5f047ff8ffe019a73cc64b22f9038e07182809cef05fc9ae918491f723ec75b40718cb614c4038495987c2256400981ac9ce3252c21c8437293d39be5ea81d099970df492b841e96d70f6c1ee851919950ea6596839b84822e62193c39b064e0ea2484c28f001e24222e7cb6b05da2f32269c4a909a5173617b82550cc90046863828f001e17342e780109173090445c48f991f227c25b1cbbd16c60bb45404e61a202464a1a7c077069d395648f90e08c17182c4c74e1988963a9a562c4371c4925b604b896c9107220c1e649dda4f227747be49af94160bcc4d74aa581621c5e38b8aa514660bc4562439b9fee0e6c7064d198bde08f252cce55086e10cc74a48f591ea0d544ff834713dd201e73084331a310f1e40383c6869f3864534834f14b1399e53a91931489333e66782c29ccb446c2b84e619fea10b47f84e5da6ba02fa72acff508723a32636c60508fd1d8e1638762931f0af463682c2829b05344c78a690692297213fc2f904fe43124e2ce55016e02d44e24e5595a602c45084c6198c23a5a715d41f1c55391625984589c73257c36b4e359e92096472f4e318bba424407593f69b4f170c6d344d789ae07ea715d2db07b643942b082e69c5306c48fe8749016a492270ec5dd01d60a0270cc355068e297270ac6d7110a194a708c00928750b8e32582e29c1f399412c8f4e80f700bc03d480784ae096c7a04119820e238208bc807250d03ee990934d0232045c07d91849c074b1c5dc4e0192be321c9a390650dae0b7c4b34dff92820a92685c3350359268e08392388c47342c4d1945c8c3b07147be45098c46142430e4dfd81a246f26fcc09b1bef09d49ac4d0b9d1609747ad4ab39d5609747bc413b9a162acc09d8bce956b2ad41f04df3a01a3bfc6ecc48d2015375e01e822f10c5342e6858ab29ba71b849138d7e91e73dbc4794cc1834a33026e8c4830ef52ad634a888489c70694271496388920734a1e49478da2258a4a0c11f25c1240e55a89028ef725043bd8499128d36e63698672841f17d4107441f923e107a26bc4d725a936de48f842491ff4b046db88fe923f165c48f4033807600ca6dbd2c12142125c8294db588964a548f64dab866a49bc1524969858625a415f4b53806a2d4a019c033006e39126d2c6d10d9a183c2ea4d89926e1b5a559cab315ce0d2c56048ffa072126481a456387ca23fa030c0610ac5213665a884c9afb00b4862443b8a0a10ea452c353114901c6249807081f3102c07c4d598db235626b9c205280929561f48a548f6f00e43db47d58dc21f52315c5dd0c551fa636f87e890c319444304c7f843631fa688c1ff1a2135be0fe91689ac71b74a234d5985e24cf2412c3531049350e1a8906690ab4cb442a4d2197762ef430b8bb282470afc09182c29a3b17a43de4947891a251c819486da65a21b252bc2f305de295a68cc4291ffd32962198437194934262188ffe928344cc4a091430ef5341659f8aff176a2e848d58bb099d3058425380668c93192436b4ccf857e0d8c1524cc1814a108205dc0b90176009243dc16510f532fe36686b0997305040a480248e2b054c0bd81930e29328637083869923051c09f8024948721dc5214c8b9462342263fc20b224d31de28c85210ca6436a629c88512b12f568788ea6978b14c44684b93834a13725c4c34706a62ac25becc9101252dce349930a8b5316a410c414ba0fa052a46fd0f511bd2dbe14d918a96cf50643194b53807238ea326c64d0acd02a60548877034e0dba5a3d08d04b6423412a8fc692b707344ad4ac3a11e095412d8f9e951f00eca374a7384aa097473f4a558a6a2952536ca6d1bbe095c6f14a6d84aa096c6fe4a55805a4a6a4adc2ad12b5290e44d836e9463143c28d863280e300ac0384a2fa5b6131a4f4c59d0495278612c825d19b527762ce86d6937b36e412e8de09347096c12e8e8a9343257ca11499f9cc609647a648d5915e23540fd499d9296096417b499b9296097c46e4999933209649dd49999caa095473849978496092428890aa82bb)) (q (ReplayFast.packedGroup 6 0x1a0255bd2671f410c8e1ba80cf064527de2ac83f728f92616244886a92af125c21992828bfb19b420485fc80c712bc031493d8ada2ada076c05501d91936253864c92672f345a18bcb13ee421453248bd86ee0dcc59e452793ce27fc516852713711ab6711893d087d0b2670185b905911a6e6e28ec107d23ac233ac07d2232354a025c239009515762ce824c8097012c1598107050a15747399063222651aa2aec465050a012c159810700f64d3470893cf0a9219d4739824d0a32157233ace73049a14645a78d2a8abb1124356404b8472012a275c4eb187a2b8222bc95f065a1b5a1d0c55d08ad018e031816886674fe496542c98b6a2f4a025c101050a041c34d804b00f639cc17e82c11b56018c25788bc83b3118423282c880970c5434d846108ca4ce40838285020208b414580ef05fa0764920898b133e074429782c9273a01247e28bd5277221dc025928083b31184232834501de2354197818b133e0ccc1b786ab0cea0b247e2895717c20e842b68b09174207645c043a180f60a3c5af8bb9163a301c53e8b8f02a208141d04333a6720ccc0d393ff125233a402582c90ef63eb234dc3150d360a1417e8107058204047398dab08c211944a0807b051e1acc4c28dd9054a265419b8bc48d370bf40838285045a0c5434d899508c211942a48d2b0cc23ec4355856712ae24cc4004d2b932a3762622cc45184e16cc611469b88ca041c82a807b01de3534456899f273a34ac34d4d4d88c21194080807b051e257c4b38bc5978a24449b383b6978b244c6fb8d8904992d3e2328d4c94df00ac5e2495189562542479c6ab1f6223ca526cb4f14de055452640dd923e0372043c313031101ee043810700f605146f148698a1e21a26f1c07b062644c40e84dd9851e1d92442c88507c115861ed936f0ac2094269bc4490a921ab2665c45909b3029426c87bc90f3036c43c425181461ef42ce82508837023c20d4cb589060afa03dc08700f5310e32d8e0e8c1b18348564bf387fe469203dc10700f52db63de833913b92d565e78b6d05de310a5a6cb5918260bbc5d94973974a2d341778bf289a32ffc5d782ef16a90c0669b90a28103125c6ec4065847a084c032802480f70c4c147810100f6020420484bb08c2130c83f8d2528fe0c04945828527c244c44b98ea7049626444a88ccb0ef6150c9948f5b09a11dc612e8cf486030a3c6928285049609341be80a311ed020603d846109860c4c0808301010205fc1478285047a086c65a923d0ee223dca35896701460ce412686b10a2218ca040c28502fe08f465a808086030c4c261807b050a0c0411e818902b225cc9f0886926aa321c3448a3086030b0c4b9913127c2257c180823c99972f646008c11181a4f6c60949499fea038477c451f84be378a040c8f728d6259c19a82bc80f70c4c14784bb08c2130426180810352147c692947f25160a2c118807b0a86510473c8faf13324ee47398e7f194a25ba03dc4c108c212ec147807b0c173ebc3b2407b82d603bc355895700f63ebc4a493b8810302041898101050a0a3c26084c3246208f43058a311f7221a2472c0a5084521a610d820b27c244c496b460b8976086c10585d10982510c2308fb90436082c9f091310c164b5c84b945a8c173ed40c44081851e13042618313050a0a2c23084bb020205ac30593cf01de08f46b0899d0101182e25d818912e6055c7e1818902b225cc89893e1246208f49aa92d70d96143c1db804910d2107c665909706de182a040c081273a00bc9dc40818eaa4e749dc899f115a23942da808089b313642124fc5a73a4ee41f5899e9f87254499a895c9f7b2fc42d98bf480f74e749dc88ad1f5e014403d4fb9857239ca7dbc68709c13ed60248868924b028c4a0833512490eb64a0833528e901ee01783ad00f53ece125851925853ebe9ce93b907ce22b2755cd61050238749b746ed8a7a1bb2521ca431d5610cc7604a43887210dc81a406780ce290a7d6d3b9133e3ebc9ce4d0b86fe22044a08d0a9f47267c9ce83e911593e866b0823c92470cac491930285ff48fc15381d303360bfc1524f9f8a5e14dc7cc4d0b8146342a790c56d280529ce12f8e62933f29cc4cf4dab83f625046d54f0f833a418449b8db69daf092c7394e8184aa3a02761c2551f85392621984291e41252662d89491dd6449476b4e33a22e20bc5074a638e5e1372519c09701d918163028e14934f269c5194a5194a2298a6dac48d1fe52e3663f822a968319f433d8b8c95d709f4482443f95d638ca094c2810252218a069c43f01a5037e06f82d0916f2d0445b4dab814636aa6bec3f91b6914fe29f8d7c9ae70bcc6b945d98bb23c3a6b1c6dd282518ae075862a918f085c463497f801e0a3c4bf40a9802602a243cc5c310f105d6178817499d3002467443a18a0a0e825eac1cb17a9034e32380d28bfb150c2fe4899813a22625b9c2051ac5192e0d58b72877f16fc2e087f8853f0a7c32582e70bae0efa5a0c2f3168106de74581b9036e3902151ce491d86124c75d42a185460a827cec87703a93e6e1488f97844a0a027c2d29903ea48d24fec40b13f93e0611088629ef708b470e82909eef37dc36b4e8b9de23fac0da8e8a9ec3416c7fc4f5fa1220a427adc4790dad3d4e11082909c6f09ec1484ae584424b6a560c40b04792aae5558ae505de) (q (ReplayFast.packedGroup 6 0x25443df81351e510f360908ddb11963c540448f591e5e0f341f38f1d089615c21e6c8cb1e2a45743c886e70242376c7ac8f2f011211a421e844b1e3a0f3475d41218a1a3934082803d1f36102c2868e4d020a00f40078f2d119608ec2a48edb1e2a33545478f1d00b626dc0c0935d004a3c7c7ca845302422504794813512a13c7e76d8ee39196316c78a4a8f9db608ec79788cb1e2a23861f28c5a91973b8c76d810711c209547764089951e02246958f2f1bb63b6c78a83eb050e232c77680a7273e3c8a547ca8f1dc714347264a8f91963bb414788e09197095476d40899db63d840448407851e0b42044c089080e3c745478edb234a3d82203c50d1c9a0fe47718407234a3c52203c28f19aa1434726803d080e0f8c4db8181051e232a203cedb04763cbc2f084069dc747dc78f4a8f9db63c5401d823b1e5e14d42f09377254a2022203ca8f045e3b8a044c089080e3c52044c08907c63b6c12e8e4d007a316c21b84291c9a3e6ea198f229f2b0f8c11d8f2f097635ac78e83e524763c527bbc03d28653d667ac8f6184ba39327accf59020e095477688e11f7e3c527acc25d1c9a041c12a8eed11c23c7e78a8f1188663cb275dc2311dc53aae2538eba9b4b28644d889f31ace284a6c8d4891f29348e0f881d0998b358470e93f31d552b066d2845882c7058c170495b92b63d84802495b92b640042478ff492b7416c2458ff28ae3102423443bda572082c10d83bd047208ec68c43bd8ae2256c105821b015608f45608d2900f2144c1de4ac195820af24add27915821b3c0f9837b0d56256a2b8d2790bc202ac11b82b3198a0ee464a811104863644297820b0aa21cec375857107d629b2662cce504aa348a560c10724fe0adc105821b1582082c10d8043056e08f40c28103198939e61148e78876700e409c910707653c36138823c9ddf267c758c8ad07ca4ee2744c1ef03e6259a73bc25d04b639a2724c89b2229391648993568cd719ac2634e3d84364b6a711c62d062a19ca705c45f15a103ee26680fa9bc7006c005824510c51f9e24d87e68acb15946b04d978a8647923dfc4a724cd17e66a9919f0b4a49d43df85f89a7b0fd4a0f4b6d85220e3c11e49f78ab2047493584a70902144c34581a908a2424a4a8cf5912a2041c69e49519eb234f47ac8b6d1fb200ec6cb873f0f322544004803d0086382c77789f71fbe206424b8fe093ef3d645b68fd9007614ec6cb873f0f3227dc1d784331fc127de1f583e71fc627dc7ee49519eb248e44a84d979eb22db41218fd896db3d645b68d3d84ba3a225b6cf59020e23844a8c2551f75227e01f818514cd22661fa94848fdb073462644cd80f639da1b5c0a512c903e607c9420861f227c7e040f981f20b361b6885c81f30dac14680f9051e228c231944316da133400785e11a7a0b4493b87ed136e0db43189455225a1ac444c8909059a232c40080270a960c3c469ce3d1f190c3e536830f11a6388c4a848d397160d1c5d9430f94da0c3c5a383eb11a534f607c93f49147003c0068015168a228a5b6c28706d703e41b593f493bb29dc5ec8c1314222f145d9486593e62bfc5dd8bb9179a29821e9ceab21210dae1b68cbf10ca03e4a2a889903a607c422c86b123aa2db41b583d31c3a18c480d43d390ca118407c836d28aa1ac465f889903a607c422c836b001e116c318880107a6378c9e5829086d7219469e845b08c21acc7b78fb10d560d941b587ed13ba1a1c72a8f5f08a642cc7cd92c29a7b116c8d24951a242316c6cb486592a2119400783f5081203e41b694210c624f8c89681d323f61ac48ea8cbf100207c4342856710ca3c7c69e4e3f9c923c442168f0c9c7b096c7b94e3b8a06140460b495192a211a2711d1211b2e37ce1f58b469b2f096c6f94cf184460a424a8c0f906da041c0eb48b3852221ee13b823c90ef00f408290f5136e060446548678d5605260a482f68fdb03e4459451592a207ea07cc0f90a2a118487881071b2d145607c836d28da47ec35891d51caa1a1483081d4896b498489586830d550f663f683b280eb08b403a42f791de1aaa0a4c6850d0621fa07cc14506da112407c8e232966052435986b123aa32fc3168631098e2004231840907ea159c112829084a727f4263414988ca131c316942081f34efc1b6949110ce11240a480f910b2094c22491d523f612d443d906284a70db4a48844910b212bc35986b123f618c40fd880107b221da07cc36d01f232fc25b84490292524423480e508b212bc1ea8f9d24da3a6207cc4b7277e0db4a48886708be388c0b894b301f105c67158cf081f30a3c71184b9096e4efc1b6949110ce05141dc81710d6247ec34486851c76261c4448909050e14547b989e901f23a64129806305ed38ee3588689050e27a41e3417182e23e344444e23856e5082433d26110cd378e31684c69bb307d47224dab83a20acc0ea4d9786da07526c4ce31052134ae11c8d2a8af3150c36b857916cd05c67f38fe91fd605c47f24d4d832244e219dcf21067534ae1188d1881a71a340694ce9a8461a0c342887f1299317e0a9913c97ab081431d82f3188d2f3606785c5111d2f1610180770dc20bcca059160971f034485c81930dfd0ce6a35833904a2166471e4b53a4363dda5a7ce3f04aa38ea5a1c03316a52b8662f91668f77365c3dd46818a86) (ReplayFast.packedGroup 6 0x3c041f38c5a870310cc782437f820e390c12e8ecc86fb4b74575437b9dfe3b340448f252505012e002804a86e323ec03d8a35016e29aa18fc0050f5108662f98493021e34ba105c2030b0244f20fbc005128107ce0418085113507560ea8c4b14a60bbc53241d58b9e2a32089c29d0e7a204432d84990d3e1422088c08f0b22480a049d1f520e50016088809320f20012088c005008a0444049800506fa0e046418259132e336a088c005008a002c1be838104ba09541248c8881b322dc5288a8681270ffc00240798db64d8c4d34017810602140124005800a005c03c8093077a32a203cc017000a106200bc017046e01e4250825d18ad01e600b84a101260ef411b8c4e802f005c1b8801704ba338a00bc079022201ec18f808b02263254936807b02d6097401a85e1041610dca3783e503ee33b465890d101b234041578cdf058e005c22f8d6a8223325400280790416086c11e837f06f615340ea8111192a01e401a820b0a9a14cc08982b9055e32c466f82c703e6086467683e5239e4df210ccc9507fa005c26341f382260abc66f82b91962082c2a88c9506fe0dec32a853707c60f9467681091e16005c6b58d5708be44841d34017893e129c67a94250bf6195c00b41d5800a082c10d823d192a01e42a680350aa2316c10c81d50e761bac1f283e30a661284367837d03e60dfc369838106f6222432a914b097215bc5b185e102123c2c1f68d5709be2d020eac00506fe0dec088cdb9111101e61058551192a01e40ea8111012600ec10c83bd0e7232b46469071058e37b22a6c0ab194914de29991fe8943325408980050416128403c81d501260ef46548cad191a0fac2b982b3191d12860028da10416013c64a802f00d2044c10d841907d61284077807d0dfa1e6c11e82b3056a434c65887e71a01128664a80051b42044c20c84a100d2082c10d838116d9128610583eb005e178474480b511a1106612e8cfc86e3024c1de8c8e8643102c785431f800a17da089c11304be097467241f787ca33b402d8c6283ab12845be40058832277c190823919c60dc40028537081251fc672820b03ee0df40f9837f07020dec0ea8cf903721c5c03d93df1a52337c1638aa7155a2a8c4dd8a95155e0c7c87f874f27e110661908239000a32541b880350cda10dc32a8d0109ce361429e92890be233d42478d9e86e30444190c0050a6e09745be807904720af20b7c60124d5001629b8c95047649fc11c89df01de00146418c5719c6082c027837d06fe0e0421b89e126ca092412583e307ce004c00d8d2519da248c32a866d24d2337c68087630ee1001693f80ef047208ec29b825d25463254105837107022df46568c8f00f2313c646853f25be0954163816f0e720f8c644929d064232643ce84290b22001420c832e8a6f02ac250c3bd01250ec62538d5684cf196c6a9421184b6095c76441ed893614f4351404d8a6e17d401586ed0fce42f434e86990f2201343c940d5889643a2048c3b10f261bac3cb88110c3e142c887404d8f6e12840fe875b23b6063c8e585f5021a084424d8039072a035419485930ff20134726854d0e59013602680910dc9035631e837702a204341088039072a1de43be87770ed220b40f6880f16fe4b8c06a854d0bc6163c13385ca9d130faca374301821e0c02726d473106a4b8a725c20116f51bb637683aa8ceb0fa402886749c9302bca2491108ea7422412d8ec285ab0b543a947f7a68e1fda28fc51f1b6126b6053946b13d24d1c4d686d69c7302d4a6184129bdb0c84001821e9bb720043584d2b9a56398a6ecc0a101ca108a695cd2b1a261ccc75992451b8e01441ff944300de41e41db8ec51d7a002c00685110a26108c88f8ec1087a127c45a87390e7a1b9c408884787a2142c4234d4d90b6267a695c3b91c95344e6898431085210b481a8bf31d81344e7c58d1304ba3ae2689cbf3205a10cc8244cd5889239225a1c1f11d1113361de84cc95d714cc9bb47e58fca3d3a1e9c4e91a9907e607583d283470df40d140dd83f20372547c3bd1d3104f61de813c908b0ef44224a3d8aba4602509c3bd2151277e11d8d2a935b1b446ec48cb874a2d0a02ec05d15d50a7e1de90b68153002c0544217842e0a7a258c6d309610a8610b82a089a7134c4ae47f786f638e238ec2f10e3911e636684788f7f1a1c35547a9a6ae0932387c043039a397236dc1fd03fe08044d642a385461b6c044848d1d7d1b6e24584991c8d06de9d381b71db612347c941b78916126476a41b3836e3a2c74a81b31df11a8625b87f68a1b43b4134401985da00621f6c3a70bca14341f68a6b17422d245ed8203218514364f989d11426277c50b83730a1917962f286e30dba30922f2cbb90db62ef21f6c3ed17722bfc5da8b3f06f214321f6c37307da29f453c8a45149e1436281863f0b8a4a848c743eda48646bc5ad8aef0f1e1c0c38c87a90fae0fb49c343a797662f645ac8c1114220e9c53b408991963c5478880891db50f36027802f0a7237041f585510f2251bc94082d31bda41c42f28203147a1c3a090c3e70ece1a84402408991963c5404483e318b50226044825d020e3932044cee3079a3c8c4658f150242376c1f583e71e5e3c7412e8e4d01123cb42ac92c311963c5466a825504b63bb4784809b0e8e37dc8498511228e3df4859832b1a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146417f415782b2117c03d84bb03f2055c0a284c3033a07441ed892d1ebd0f6e0a2819d03a207c486683ed0e9506760a2819d02b61adc85d874a833b056422f807b098612ec0ab81f9033a0a4217fd0e1122a242a0cec0eb212202bc870890b0bb624520acc07b098211a41438313028a0564043d0cd03a2021c1f6913082b305640e5819d028a42ec189912e82b3021c0fc814500f6130423480f90ef20f1444081fb1a3205649f18698810f05140f881d103ea130443b808683331b4c487845508d2174c0cc41f9828a12ec03d81a1262a074c0fc8183078a1adc17f88a311a10bfe26e844f14c507e60a2931503a6515426081a12906055c25d84c301f201ec43b8b4527c2234426f84dd24ae3adc3a386d708be0afc34085cd0ec9074e36691f122e1066636a92ff0901055e26084bb02ae07c422983dc82af130425d8381028a03e403d82ff03f607443de874f03a60f14407815708be11443a388d103f213740cc88de85ff130425d80f9033e068417f83db0d2a1a7217fc14503de130425d80f9033e068446f805b03120bac00490790da60e04261845f0e2a148459d877b05fe4f2c19d42ff8982002483c81451d4e0bfc38d4715898212ec07c819f0342237c1eb845108be05140f7805b03120bac00490790da60e04261807b001e1c54295883d0c0e1dec38d81d71d4e0d9c19d471b828a2324160471588a205140f784c1097603e40cf81a111be016c0c484c30a26441418488d486771304261807b06751a6634c8695171916f610393e48b0b2f5c5d08be31402034436e835523050fb603d800f010a020c1f6433b97b22ecc6098c11067628421eec74f07b914de54a89d3151a292429b83030e2a0bac38d8b0305da2bc4323858516521b8c47b85690afa160c42f8b2d26a2173c2de85e7103a2a9c3c693ee91ef1c6c581858516521c545468a4905da2bc429b894d1545161638d8b030a6e2a34524871505da2bc42c2894d165a217e2dc8b188e370a3447b8b288e2b1c6c42f8537151a292454a89d30406034458680770e2a2a7238dcb2316322a345248a9513a614dc22d8b0d00ee12e45928c5f0e361c14a5e4a9d89722c92546c4c30a6f14dc42fc463151914de5958a9513a62c3442f8b2301a22a745248aaf0a6e2ca2557c28d153a29245868a9513a62cac5e28b02953b217c5958aaf165a2ad45818a9513a62c8c06886e101f2229454e4ab589762c9442f8b23161a2ad45954aaf89762c94586885f16462cac5578ab5a7b60a345944aaf952a274c581885f164603448e98b188e1b1d3c3864aa796062bdc9d8834b01f22cb242fc85f08be2ca242fc85f160623de91b83691545217e54a89d3161a2cac36f8303178a0cec52482eb05de2bc40ad84bb154e27943a58a9d028e04fc0728881155e089c0b1885f07ae0a4c14d82b1055a23dc57b8ae11dc22cb2557c18b028e0c0c0958a9d07062a544e9889b034a4ec45938d1109da2c62553cb2b152a274c5868bc514920cec17582ef15e2056c181808501062a9c0a283ed01ca48bc0af4aa7952a274c03486df22f22a7254ac28515292a962c98687083d2a8e2d98b2c952b0a3c546cb290b6a2c62543ce771c9d159e8ea85671bb5294e13c829094a32a944d54a4d969e096412e8ec8946b3ec471149f78bb60a424f0cf8f036a3b522edc5db1f2d0236117808c8d43259c90d408d9aa20232002c0050d4126b600289ac8e1f001438749df800a37fa0a5c005029526ee0028e4492cb00144b249a7800a27da4b7c0051e9103ee00280fa86d700141b54339800a0ce24b3c00526ad2586002896092bb00147a04959800a38022bcc0050af121de0028876928300145a94911800a244222bc00508ad17f600285fc910b001444243ad800a0eb2492c005124924b60028f0e8c0b00143024929800a3d6a26bc00509ad247e0028e5c89a70014269490f800a31b2485c0051ca923de00289588a5300142944479800a11e246fc005156923560028e1491a300144ae48cf800a36da464c005216522de002891e883f001420f4649800a1922457c00512cd20f60028b669057001446f480f800a314a3dec00511a91ede002896e8f5300144874793800a23da3bcc005119d1dde00289288ee300144854763800a415a06fc00501bd1d3e00288ae839f00140e7472d800a4b92376c00521150f1600283c48db70014a3546d7800a51d2369c005266d1b3e00293fa8d6f00149ae46a3800a506234ec00527fd1a6600292d68caf0014906461f800a45222f5c0050bd5174600285d08c0f001430345f7800a20f22f9c0052281178e00290f48b9f001441545cb800a41f22c9c0050dad07ee00281fa8b1f00144964019949a2f7c5d08b49003229aa28ac0050a2916062c086b70f7d160600286870f7e45242a190928ae70bbc553456f939e02c454c454d840646a229bc5c3111d142610291e0896b0bcc5e844a1847e4c2220cc1ff0402298403d89f287db001446443bd8d561a1c25a43a7800a0fd48f8844b07023adc46a84ad0f790e062258b6a86ff001425385d086f73b341bd825d1c850dee1bd8bf31dfd0dee1bd8dcf06fe3b3412e8e43007a48e412a8ee686f73b341bd8f071f7e0954773837b1e0e0fac29c84290b6a3c0c42d80a71d2e3b721bdc381074a17bc2048f0506f6150c336858b0ab2) (ReplayFast.packedGroup 6 0x31d41f183e51b060dfe2538d6b08a60dfa1edc6010a8617f4204866d22b21a1c7db86cf095234720f5c491285907a609d81a1037e332429c841c83bf18c42ea413b88f604ec0ab807b037e12ec1ed413b827606fc06a85050a02077c22d846503ca301450784f901622b420f2c1a103ca06fa0efc13b034206fc0ef81e5885610d46c741df83be14145eb84610a022f740df80d509f223ea0efc12b029a04ec0df80d522d613e415c923703c90536282850103be07a40f58c0514f611840bb8a14827704ac28081df03d207ac21b813b08be116c230814d08f6285453d817717b911ee06a847b09f30ae48ef447b886e11ec0df80d5056e0ae4881944903cb2e2412e8ce6829b035430886c70d8a1aec28184bb09862f6c60c93c1183504ee06a82b9029a477c09d414d815e39ca09dc43709f2035415b82b9220611ec28291c1289213f4856814d15062efc09d8b6505da351a0a6c47b01aa0ae4a2491c1086e13e415b910302561844360850503ca077c35d814d09fe2afc5e393c30e55053606a86110d8214140f281df0d7628e4544814d0e5513fe06a82b9086e47042828c0b01aa10dc30886c10a0a07945b98ad089fb035430886c10a0a07942818c2915be2f045428b73186113e628285030976300a23dc2b101a910de0d08437037d068623d80d528ee068223ec48d285911ee36a81be87b714042818ae91c7602cc51341a1837e0f6c21381a108f611f4282850108b6118c07c9315186630142d88c3488fb330c282845b08ca11f45688c01026212ec53a447d8a0a02dc05a89c288f706840df847b0a0a140c232845b15be300c0598a1c88f7068421383db0a0a140c22d8e6f180506861ed8427198606fc0d08d71036a10e456341a1884e35c41ed81bf0a0207440d0843917b90f6e0df86d50f6603521e4c3c9028231e208ac5fb022a11f20dfc1bf1902035415c8c8504b6324a0dfc0d5194e06fc65584090bfa1a5c1ed84478a02125c01c853908664eca0dfcca7037e326c2138c97092e03f2213c0d5074f0ffca2141bf994e03541fa81bf091a125c6518c970c02129c88491b0837f0e9c62883f5194e03540df83dba886325a0dfc3eb037d0e9e65380d50a06499464b8497074e111c3c887c5285a328c2538c0c874f03549328c9707ea109c64f83db1af906fe2828bd917ca109c2258c9e81fb0f942f58f5481ab141428080d50e3603f40df83a7190210149228c851956314494f87390dce1f142d28c9b07de41e41db80090a1e0f8423d84a719450f660d784fe874f0ee407e41bf97e603f20a0c5050a06509a07ec71b01aa03f40a081bf074e325c6b88499198633ac1ec87390a7d0f663ce94351ad210b420a43a7837e050406a8495091e366467d853f0e721b9c3ce83cb08aa14546c141bf828203540df802f07b206fc0a0802f114603f41d380430f6250cc6c743a7837e050401780d5074e13e43f387c509fa50c406a83d91b321ec428ac6951b1d13e60df8141005e035439c88b509f113f606a83d91b0513e606a83d919f50e9e06a83d919a106fe07e871b01aa140464b8d710d3e06fc3f583a6837f1c6c64b80d51ae21a7c07e8501037e0e9e64e84fc837f03546b884f91ad21c6c64b80fd0fe2208c1d381bf039a20621d3c0d50dce35c427c8d690d3e0504282850119860e9c6b2844b18561efc61743a78a0a140c0288846828303f438d80d50282325c6b88c67074e13e47bb8d6889f310b4a1543a78282319c6b8871b192e03f406a84990916330c27c8d6c828303f406a83a70282125424785d318ea366427ccc63113e0eae02b8055053d05061d380fd001e0eac63a84f919a233ec01d87b11b1e02740df81c7028217da27cc0fd00721ec47bb8d8e875703541d5803907b10eae07e83ab01aa32cc62c84f918c601643f5805b19b21b9c41e8cee8757035401d83d8874f035438d8ca7092a228c01d8c8481fb03f4083871b0a2903f638d88df0e36035407e8495020e329a07ec02f01aa228c3d880fd07b2363c1d38d8307ce0f2c86083aa87b314f41ec44f9886613e246fc107192d1f9e1f383cb21821f9a451c0d50a7a1c6c65383d988660f6427c4877886631d204ac09d0136025242fc79f107920666ad825b19d51ec622a87ab10311c6e3d8885f0e9e1c6c06a869f0872097412c8cdd015e1efc60a485f84ba33ca3d8c71b01aa10c428281370f621fbc27c874e907b141428189da8e371c6c3a7c25d19f51c6e06a849509321b541dc871584ba32ca36ac25d19d5025669380951ad11a666ba83e918cd14560848c5089ab113c26a8514812314f4048469587ea1a0625383808bd743041e445d3892a126c66844dd87ca0f221f6c69322e10f760ab80c287b7112c05080a50f79035606a8d0285ff00d429c8d1a81ab0f741f68d7907b60bfc39c86e70f3a11546ca81070796362c06a844b0b3613741f183eb070211a46d684ad0bd513761f68d7905fe1cfc3cc915d086636a21e5c5050a0601441f383ca88ab10a420a42ff820e14ec17f80431da602221f6c25d195e011408382fe87b70f6c63e436b81420daa1edc3db07bb097465743db807a041417fc255247234d216dc2df05b634620bbc0770a9a468c0bb42d589722eea0fcc2d5105d06762ce86ec82bb092c3fb86db0a3214840ad815c82af4f2c0ab4159a1c2)) (q (ReplayFast.packedGroup 6 0x254032816f02721414280850319fe33dc67d83eb036a1224659804317ca24ec5f68bef07aa112c5c94095824a05bc034809480cb04940b78069023a35c40328d6d012b215c11e4065823a35d40b78ceb0a6a04946a5810f1986019408d8d3b030e0452032c11d198604e40218d7502de33ac0928069253e1ce43ce809500c9043e0b9810f091a49ca092c16f01aa04ec337811d1aea33ac15b8d71198604946b6847d030f23643e7412587ea035430084a707621a0423f8015024a456451883e0823b04e408e80d48277035428285030cde0fd415b813b1b46334c24b81871b3a129c1d88c29098e049422983c4830f125c0b7802f03d61f2c3cb81868277035415b866f02de0fac0d081dd036a3344244813a83bb05bc1f58cf703ba09546c68d071a5906861fa813901aa141428184a707622f9c263800d003611840ab80be82df07a400080d5034231ac62c8c7504861cfc3cc887710d6261424b8c7302de3152109c40b06fd07a6000813901aa07a49328d6519d6016c1098c690f6a330c3a0829d1ae907a6000813901aa31ac08e8c66820b026408241b58922443441b4105820a07a40da4213827204140da809503d3055c910411d8a8e0fbc1dd40bb823a010c03d8a6712c6071c05d885902ca07ea0dfd2bb0f5611520dac3f900b626da09dc0d5106e1e443e28115055632ea013c3ab2431000606a800107c6009c09d85fd0d2e06d41f381e910ee31bc29c8455037e1eb442f8c5c83d304e40f2c03d020a026406041bf81aa19b42a182350ab631bc2c585e1101506d601384271ad204ec6b8842d082a1eb43cf883d285d04ee0138427027635a40da87a10f5e06fc20a413b8002009c1f285391a26364c20a87b50f5a1d043cf813b1da633fa013c00107c6009c0f281e907ca0f9c63c41e9884e1a620f2c13901aa19b42fe81e5051e1edc69291c121c1079606a85fd0272050607c80c2804f516409c40018002109c0138d6d0282363467b81dd885211543d5915c828300040138139013a050485d8c728283000421380271ada33dc01d8541079645443d34027884e009c0a081bf1ad233ac0ee82551a4d077621381390a06216c2cf85951a1d06fe2168d708283109c01381a118ce05043d3874119d606fc94f8d74837f035428084090bfa17bc2c08bdc8343068409c40278272009c0d0c105029b102c07ed0bb0133025c04c8964804f035407e814d03424a34013813901f221dc01783cb00a21e9c37e86a500f9068606a866d07921e9c3a0824319fd05360d084dd0dce200c2a780fd01aa18041e08139007a0414205800f0299068626e87a70e8206846388c58834313743d38741253e009c2198cfa829b2bac88785e10caa11a494680f90baa25b405f4027804e14cc26e86e70f223704373879122ba04e40a68c59020a003a013c00103421e8c3d086e70fde1ebc3c8915d19fe06fc06a85010cda10242fe86970a72115401383d903b9009e8ae83af004e33cc09c8505013a2f5c23080be83bb2f6406a86110d8a1aec24e87d1106619745f041bf8a72522a0d0c3cb107a068462d8cff046a33620d0c83d079208c462e40fd81aa14b428b854301fa053441e84dd079233fc0d0915d0bfe1e6a0a6c1390dce1e448ae880529163164659840b1426227c1d581dc81fb10a42198d8f01aa1444300813921c213548744001827203543b5800101fa053466140fd81fa0004087942d0f8e1e7c41e8d0f036a08d41198c671a9605cc675853b24e506d641e8d0f0a0a35d42d2822f18cd03f6000814d01fa12346b8414d800204e40da81150f9e1f1c3e487410f3e1ebc41e80951a1e06fc0f2814d18cd079641e8d0f042604e402180d50a0a140c028814124ea0f441f18d750a96150c33685fd0b16131c484828f02c21c3a0dfc5050a0606146338ceb00a200b41e88507218906d606a82b11a7503f609c80d50ed6330a000c0010912124407e81150f9e1f1c3a0879f027503f666880d505623502001c2b11a89000600087910f361b9c3e28741285a04ea000c5050a02140c07e942d022a11dc23a80010006142c1e887a70e8206d40c38cd0836b0354158824319c103f63e787c70e821e7c07e813b89ba20f409d823b034304e46698d17029b041402c413b8796090c62c40fd807203f43e3879f0f9e1d0409d8cff0a823b4a09dc187083904e60f281bf034214042158435027204ec0da81e88277053409d81a101aa1844663844b07ea521499c8437196e31541e68cd30a8619b42ac81a90b1612b42f48578827306fc0d0843502760f6c09c8cd31072105c3c84139837e068421a80350a0a140428181b509f61fac3f987ef0dce1c4c3cb8d9b0a0e0f440018138886f102c0a680d50896016c9de90bf1e361ddc351943f0d0e18ca0f2c1a103ca125c215c74f037d10761e5883d18ea08d468a44178dce0f2c41e8c55046a32da1edc1a10a6606fc01a83e50bd60eba0f2c13b0e2a06fa0a6c1e5027606fc0d08501029a363c66481b5092e07a627d87ef0f2e20e20a6c1bf034200d43d881bf03ca105c3ce87910276068406a842b19a21224666814d19a614cc6e0841d18aa0f8c1f2837f198d05360f280d507b64f640f484bb029910ae0f281a101aa140424b84911b3210ac6d185fd07b603e49ec84bb272e2b5a215c1e5034203542998dc12916) (ReplayFast.packedGroup 6 0x67455e86e1034a053456a863b03e628dc03d89c1040e0e343c3882d067a118c56386630bde1f5c1a083e9231e0f621a0c14d033a2af40f98a37067a118c56385ef034a01ec4e0820706820f6655483090e9634649e78d61064d0d060a68ad508c62b1c19fc15506810cf60d2819d157a0c1437081f3146e01ec4e08207071a1e1c416814d15aa2b643b784c1158d07ce182814d15aa35cc569419da40206741868305029a2b5431d86df22060a0c1ad8a9b15621714067824104da1d641b48379023619f456e41a5834a2af40f98ad90b664f2456e41f387b20696175830511621b8417782f3155228dc03d815b1382130456383db15b20a1c54d80bb16de0a6c36591370436089c0d290ed0f064fbc1a2833d067e259c0f98c9127c1069688b8e0a817701ec4e08ac707b62b641438a9b019e081c18286e107062ac45c4838b0f0643b43ba80bb032f086c0cb40bb82b605344588d5105c2057c36586d10526437456b88d11a32021404184e3034a02ec01243db80f6270498c815b029a2b5418293db15a20f6c54d92990442387407586cb05c2342c14d911109c10f6e2b682070706033c9f587bb04360d14a388b88829b0f6c14789c1096e2b1c182814d157a12ec5e28a3687b7053455e8305097628dc17986e1040a0e3425b8ac71e422b620a6c14d240106761468ad8829b12dc5638305033a28dc1468ad9179a05320cec3050caa06721ecc28d15790c1656d8305051e27042618a370406118c563807709722b540a98341851e270422f8b8f15a10c1656d830506810e4e0a9820505da18fc81587870e321f5ca75817a860b11945638ad9060a2af437184c3146e0a1425c8a9b15aa054c1c9856908c221e45684393898628dc56c8305157a0e4c1768aa9129a16cc56e439395b2119456384c3146e0c1455e902b0f161f0425c8ad5050a118454d94cd15a10d0656d8ad913820d0425f8ac68683130c51b8077060a2af410286e3235e2aa4185834115ba0f6454d85c50f1e0e4c382821b0f1253248b1829b17110f661858abd04425324149829b15622e241d193ed0f062b443ba84a11c390d06323830b157a22c49a8894d171215a42be858327da43242e78ad10bba2a6a182c4c3146e16cc56e828b06320a0c4e0910315360d7c0678ab1048243fc3ab84bf0e0e153456341a3a23a53320cec28d15b613040ce8ac715b215b436f807b0506270454d80cf27e24fac40a821b105a1dbc56a83051f122aa20cecad9158e067451b807b0506270454d93f1102643b487f81a304822ac20d1c2eb29810676145828313822f3454d414d85062a6a09ec0b30b79031e0ce887e803311841428107051e4d9c2aa85df0b324da411d83b7003203e425c936f0c1500661479367076e041c00c8555051e031c7534019820e0a3c2aa85df0b3239cc2aa828f0bbe1664366810126d20a2c4aa81a3020e08c411c80c7266a08ec03d866d0972192c355928b09024dbc09e812b055a53247d78018827b0a3c3bd92ca820b47c409e407588c60a3c0828bf3029a030c20382870bde02ac2f6828d07aa1b2c1ec8075082a0fe409583db11e2105c4c6858521b2067c1a08458882f0a3c5f985ed0bde0a1c203814d07aa0f6422f8eb711a50f6e1478bf301860a1c05583db08be3adc7c643f9882a041414780c317e617b42f78287080e05341ea86cb07b201d4172828d08c602ac1fc837b07b6010ca198f8c87f30c54a5b898904220ac4a6343d9882a02ac08285ef050e0a3c061814d17e6118c14684070bda0f541728345039a0fe432a85e108be3adc1ec4415850e17bc203828f029a17b40828bf307aa0b942e643f9851e17341edcba114022c248c386dd01f22f8a1ecd48d1c7e3dcc769873b0dd615d468940758bde18b4a5b80751a6d0f56a118771171a08f21e8c6e10b790f368cd82088797161c6bd8fd4820b0a3c1fa8105062a346425c8d60879336c412d8dba878b015422c413d8b261a3c4674027827a009c63d43bb805a4a9a1bfc2bf06c21b5a191c03d136e4af42f142df889e03b2121c2df03f508d643087e5098d08ce29e93aa83d7026c91041e98c56444484841df847e095445441dd88a24dba0dfc6d10bda294c8be41b5895a2352040c08106f506862f68592809b098c18185d680030004026418780020c8a0b7c0010fc104ee00090d68273000492f41358002488a092c0010de50476000873082370004364411580021ff2087c6a90b25035631481de81770284440405780ae486204ac6dd000722940f188248003000c00083fb01aa01962a185590cda168a000c00119de00046c180010272000c8a78d6501aa19b40328d810c02510434b8447198e096c15c8d5c80cb00040018139229e359421980d5130a1e443e281eb022a331c1588d3e8007000409c80d5000601943b58d6480cb000400180d500ca025415b8cc6812b00040018cef1b0e05bc6c1849710a5019600080031b0600040018d4f1b0e05bc1f58cef00ca331c24b83ce80cb0354032813923ba12ac05d8a8e80cb00040018d8702de33bc09d8d8080070254032812502de01a41fa810f0236368c6ce8003023a364a001c16f1aaa25ac66980d5026a000a08dc10f07ea0254032812502de01a41f5811d023606fc6c7411b87d6046c09dc48910a50476a42823c823706fc6c6410f87ea))) (q (q (ReplayFast.packedGroup 6 0x14249258a6f20e5128611c8f4a893b0bc47a14491850614da224c48d149a125c9dc4357a8861efa0edc3d30d7a0c420b0c09b1281021e0a2808681bf1f6c38384a303ce076c07a40c189ee209c1ab91ea817338bc2484097812e051418a80b90086030454782fd122502e604b814508ca131a04bc2a9096e03e40e681450156037c05c921f012e027404d86b717e612bc255816108be08e42e6923711a616120b0c2b7039a112411c8549158211a206fc1cd0892071c021816101be32e2248cac51b890b0659d82c0891b22a412a825d1cf90b7e264841a81ff03fc16f42678a62099a244c27112b10eb60f883ac886f22dc26c43bb801610da018c8cb006100662328018807700ec1dd441983fa106223fc20509690f660f8892481530c241ec4005897e001200ec01d015111f61fa89a688f707c4665447789ae163a23ac29b05c1119e4b78e1088ab11547958f1309123c9a22ad3dd092e3752229d4df13310fce05a80b713910c062498300841701dca6781e7041509f627284eb15cd068e0d180ba8413006423441a384fa308460a414382862a0400f85b314f9050e53b81a301f202ec0a184e90f7e29ea0a1c14314c2007c53e80f9017645d43c58353041226c414ac0b121cd082614a814314c2007c53e80f9017645d43c48817041229ac2308a750b86212425c8a7e852b050c530801f14fa03e405d91750f161f041048a6b14f2118453a83c3050a399a0d1c0f90176068c104c14314c2007c53e86e308b6119453a83f31361068e0a18a61003e29f48ba8789102e1e1c416862d14fe18443718a6b0ada197436188488287007c18694b301760a2c4d88a7d22060d7c1418a5b234e291207bc19d0dfd007e146801f08be29d200fca61034629fc37085ef051e26c4103843d01a2007c1e782eb16f61e2c3c187c121da03dc14a85bd00d202ac14382091cce08fc1e08fa2803f007c07bc46314d5007e14789b101a229840d18a7f0dc217bc103845307820f0c53c88a5017603e45408a7708220d5430b87870f1620b438387d501ee293c034801f02862fa2229c28f1362034421e8a61034629fc37088a5017603e454084110f161f041438e6683470c5422f846314d612e453c8a61050e29d41e18a451cce068c3e180690eb2537468c41a3851e26c422f878f034629d21f9c0d10b66229454080f9017508264d88a45041229d21e7c3ff050e491468c844717e60a341f983cf20f24f3c1db9443098e0024287822b0c1a1efc228d31512d1111e23193cf10d20eda1f9c3f307de117ca0f43f39a3201041f943cf87fe01ba151c1c5049106de9ce899902e62932037c4b920f200341db8513223e4a2ca21806f23ee2fcc9e7811305463dfc7c88deb036e357a151c25d1d263abc75e8dc30546391c1f483ce87930f2412e851e886f006c04d8862886b033c8c4918307571bfc35c916c83d700f40f58cd70756009216cc50d0dfd09f627a84ef181d05f65b484f51559015e16c827d03f500a601a8cbd1bca00a472c403382fa015a018c0331cb200c4767419da1da1dd40ce442d89a641aa215c64710d906e60dc80ba87330fac01785390e9241c43cc8803075e16d46d7400189360002088c399022108ce2ce8232873b10e405d40258892425404d81c7118e00941ce82730b95109e9ca841d84b629ca1e2c05b07890446014852f022110562ac841483db196c0484039807207b220bc6370cee184c36c8115238503864a480e11b6910561fd92c2839307240fd440781a2100e5f8845b1859100610380d1113a460a1fcc03b1b9500de01c803725610fc652c90f3100d0d9628c948086831bb430f85a2867b21945d0411387e247dc19e944b07e2469403783b70a1e41e400483e1094e0d040058511279e044c72f87331f0e10c40db89e11f1e02ec34f8c151c6a0d941274113a8960fc48d2806f080a0edc287907900120f8425393cf04ba3af475582a302250d067c9825d1d7d0cf61f891a500de0edc287907900120f84253833d0682097474e434187e2469403783b70a1e41e400483e1094e096c19ece5f04be3da2089ce5f1d7e391c6e1869f02264a7c749825b0e7a3a744088467054e3a12196c68d0dd90b6e16d8b8c84670cdc12742138426390412e8eca8427084c1a08bf31de6084c1f18ef908663b2c8ae879b0e823734196929f1df5084e1198ecb17e63bcc77c843304260cfc2ac8ef50476316c1f38dcc84272fcc7798ef907f2122477b823308020cf41098ef4867b0cf477d44019df63b2c5f98ef31df210cc7df8dcc867b0f9419e43f997e63bcc77c843325063b2a119cbf31de63b2c01d8ef90866022437a823287b7027402290ca865b37341d2832d04b63bc21ecc07b001e143c28c8e788683100c77983e3067b3b2c19e8c5a867f17bc6cb432d84aa3b9419f85ef1de60f8c1f38ef50ab24b0c19686a10dda34948a3897903f50cfe779833d1d96316c779433d88663be201ac035005e00ec6d841b3836602ea188c15325e90c16007886683e7100c20041a5844e058a0cec18f04820c420a6c153040601dc5c740bb833a2af40a68ad503e628dc03d89c1040e0cf42318ac7068201a405d833f155102ee1a0819d157a07cc51b833d08c6053418481a5060a2b5431d807b1382081c623861115a6185c56e818501760d8c9794341860a) (ReplayFast.packedGroup 6 0x29640d94065881219b4032811d050a0d9408385fd23a23b5a08ec4090cda0472032c4090cda019408ec33f0aaa155c0878a3080cb102419f866d146201942f7857080cb08e4204833f0ab6019488191d11c6249f207bc4c300d6513c07b811d144a12440b684bf17e905b60678263070629942a686ff21da43fc18c835d075104762d9806a81ef513c03580f70b66289207bc06b01ee52c41ad944f0b662e648d3849081ef513c03585b315cd0306316868906c61aba035c32915c603dc5e5835301822a2c035811d144212e461c8153097e2fc403b81f50fa503de0608a8b00d60ca4571811d144248dca27828306b6310429b8b95019e03dc220807708050306261806b852a2a2c1808c3f02da2f2c179806b023a28845e584110f161c1c1948ae303fe03c40f180c1002101ae14a8a8b060205b408e8a21179610443c3882d0fae1e3461f82f312fa260403b806b17e20bec25b8c3882db0c0414a8a8b06522b8c1ac811d144202c40ff923706b60a0c5ca8537031e19f48da80cf030e1df43948707037605b4078429586522b8c1808359023a288405881ff052a2f2c1418537019e46ec37f819d10de2e5214ac30106522b8c14a84f700210a56180811d144210443c5832915c60d6414a430198820d1c8a98bcb06522b8c1a98300868f310461f8a8b068e4f245e5434786522b8c08e8a21016207fc1a986e127de1e2c38380f5178a101a028c7870f1a1c643eb882d09c645dc02882fa81ef0c5408e8a212812440c571834506b603c407b8b9486670c5c00b818886030474510815715c602c42618c3f097630e431d84c117e2055c5718333023a2884103816b114a45e49f781e303ce01cc3c3878b0fae20b439480df094a06ec00883e90f020c0492c43338dc2130c61f411d88ca0474199429385fa4b6a08ecbf105162f2c07c8ae300f62a2c1028a9506f2118461680db068e30e40a994cd23561f0c5b4829302390d1e54a80db0b92198403d8a8b040a0de425c8c3f0dc20d1c61d86870b2612a43289097059e2da40c58634868f1e040084325895a19aa060c0b301810a4e0c5818f25e22e520fac4c3040e03bc1c182eb12562a2c1798c3f0522191c4bf8221263e4a64a6481f505260a6c5ca834706be33a491a8c41047e0c946b1435fa566013219dc6b50d7e179a17dc6dd06e6501c9768bd50c7614c48cf854f0c26200c37586e70ff219e43fa85c70235045e08b877a841723fc5f4864f09361264a4e8be912ee193a0b7c05b110900460088bd908ca05bc105833b27924ebc5d98c1100222f6450889c527a60bea19dc20b06650ca607c833285f7116c600416f841603e496540d381a62ecc0b7828d182105be0698bb302de01ec50882830a6e4b2431091d901760d7c8d38b8a82df034c5d9801117b2050c1458a1104060bec60984bd181a054ca0480bb138a12448d391bb02de16cc5c586ff0316305487691b71ec50bee17580d317660a2c50881430bc20bc45ac828305f614dc5c592cb234e52cc05d40d380222f640698a11051e01ec0a182ed05e62d6460986470b12388c19940d381a63044105c01108c62f62069c38300222f6406980bb0416050c17984bf1825082e0088bd9011613140a2820a81a71b8c103801117b245e48ba80b1114a0d4c3c581e30e5206ec0b984c1028500461f180111822104c5d986e30726284410380d313ba055c05d89c522f213948ba88a500d21e2c0f18729037604ac19d820b8e962d32069c4c30286104c5d98393142201dc0088c110dc6034c8bc80ba81a70e4c5088077002230442098bb30dc6254c07c8c15041646bc5ac864701a62e2c77e83a30cfa4fb43c5878318021c1c3ba854d0f1e078c29b83290bba08fc7c2420b81f230541c98a1108262ecc0088c1105d6082a272c41317664ebc1aa80f918290e4e0088c11152a171403d814308262ecc27280f901764ebc9cd85690ada304c25c8c0d072625345ac44e580220cca209c41305162842209c01118220a0c29b84e50286138418b80bb2206469c20944e5850614dc0678011182215345e686ff182643b418c90ff22060904209c5b317160d7c60a40118022130c008828d1766304c370816b09c22ecc1478a11138a4ebc8c384e480230a345d9828f1422050c1018077178a304c14385370f1e1c1438387890826358c5c58c1500222d64176838501f24eba008c5ef0616191c008431f8db631dc18f41d192ce005a0cdc19b1c0e38220cdc3e707d63f6a052d0cd03a2418405289010336149444944e3840a3c5c5bd44478ca2059c30685f310a9075627181d502ae2aac03d8939169a02cc22381ff08c625cc1438537019e03d437f87b909d6117c5df44eba99a12ec5e444e389c64b32223c1d502ae01ec275806909c64b34061844689d707540ab807b0186075403d893902ae2aac8bc86dd16aa1b8427192cd169a111c03d8083010a13ac5cb836319aa117c14384dc89d738e4272c2870a6d111e1438b4d03aa01ec49c82eb02ae12ec55580b309c64b342f784631a3225cc6b084471295138e2da8b4c89c3055c0a144dd801e060404280830db6226c482877889b322fc16144d7a8d2222226ace0f04ba3a0213ecc3d04f913261798c2284532c6c0a18aff1ace2c7a069c36128e24cbc114869101a512d627b88aa89570bcc0a885230faa)) (q (ReplayFast.packedGroup 6 0x14e2e480cf0bde0a3c2f080b523761bfc87687b9105e09b48c9821b00a6154c10f823f20e2200c04ac23d01fa23148cf899e800704bc04a80d7130e01ec46082cd1d2204d41b1810900061c9c9b5845f169504d60978987012a0b3403d8e7f04fa035c74880c306a63a7a097c09501ae261c09782cd1d2104be73f84f303a9025606b84d1026a3a4404a84f503a90256268898700f6230406b8135012a3a4206bc13915fa04bc06b85b309a104d60ab898681af261c0ab80d6825f0a1c5d540d7930e01ec73f827d15762304142813915fa2cf448c891b130622f425d81d5174e13cc0aa812f026a032406880d717463ba42ee87030e02163c3eb872322b609ac5ba8ba90d1206ac26f412f8322063c5d48b7506c6229a06bc1e30196033483d86f9025e11c40de931d01ad04e64c38157130e01ec5d688c105962eac145828508be04e45d48e7f174637f48d0413985962eac22f8ba30272261c03d91c11cfe0d5c06183631d4e22e408441399576261c03d88c1050a0b2c5d580cf175a2cf431e88bd09a21b6422f8ba30b9204ec5d481d51cfe185c27a827d027203d45ba86ff0d2606ac87687b904da472411f840d0686464425d8482827719ec0c8813a859716d473f413b819e046c09d8759059620ba15bc07b07b90a2e47c80b10ae50a160ff820715750936716935f07d65272122c0cf01a22c2a0b7c3fd0b2612b40b74215887e3bac768857483b314d42d4417193ce27fc17689b882132dd45c382ef1669041e25488d0820309144a040dd828604c405d40c186c2444a037c2bf038a25d4491404b9376250200cc10908c21194142804b003205c425c806f20f20edc004850f047a0404115406f82e201bc00c80c1050a041c084828f1ce23a9c25784ad0742037421b81fa82e301bc00c80c1020e11940848171035339c40c9c3811d4d05c623293cf2886076400c80c100960a1408381091f4607144cb40ef816e1c5a037c0190182012c2328461021203bc037819302e20c9ca0f823c832703bc084846108ca012c0608019097201bc14281070516064c682417188c20a2c14280c1003203bc25c817100f6050c371820505da06a45ad8aef16ae53343e187590f1a35fc12b838a83531184060801901de012c084846500de041c0c9ce2b132905c603d8143051e2ee458e8c071832081417680db02a62d7c0c9894d0f06358c61240ef80f6050c145828f01de05c42648bb882e30a2c03d80ef1112050c060804b050a1184147817105e606a41ac835306aa02ec07c8c2683530a14077807b08c20a2c0258889020e059c97e83730db639ca0b8caff17622eec06d83471c7a4faa077c07b02860064060804b050a041c1458461051e266411f817101de40ac5dd856d18c105c65dc8b1d180e308c1028dd281df1e0c79090ed163e35fc604401980960a1408384650516118403d801906ca03bc7159083002609340b88889133105c6232801906ca1184077870d11ca10140838ea681df1014060810708c204240778ea720fe3eba077c4050182012c083810901de4ad412e890681df119400c806506ca1014060804b050a041c1458461021201ec44484a106b23ebc1a294af049500662328461097206a400c86ed080a03041428107021203bc19689e91f5d03be10a8fae81830a2c232810700960a140778b0908c22f5c06d828f17be2e8403d876501f202ec8ba83530f0643b40ce8d7f170208fc4cc80c125a103be23283a902e2041c7538465056e03bc23081070516012c03d907f1332261c25084c681df05c4a468109020e00a415b828b08ca012c230807b01de3a9c52c907f130e06dc28e8e2b05720cfa0b8c32508ca0adc025828508c20406080807b051e131c1db817126ce11da192c40500960a142328109076e41e42878f4c856f012c142846502120adc2028379112223bc83c800907a90ade08384611d4e41fc24684332771029683f899880970a2c1428465064a041c084804b28861184308866f067208b40808ea720fe103405c823914860adc1758029009202941d4807b051e03bc263894f07450ea603d828f0b6a29c21d1c3a3040a4dac1d4838d0f161f0422191c90b862c421d4cac9268a2f921d1cabb174a04c4526433985d601ec147814316122f5c5d08bdf07462f84102902b093e311c3c587830c7a1f0487691930aee445a192c10900961194a218239020e2654083810900961194a218461050a0ea411c807b064a12bc08087bd1f8a0cbc15583388753041c084804b08ca510c11c828508c23f141d4832f13290ea6084810708ca012c11c94431f8a0a14230899b020215843de43a380f6050c5ed8ba117aa0c545f043938fc61f721bcc46528850dce23282eb068a042403d888925a238ac1428359215a4bf4328860d055a429498a844700920d5c1b7435980f6050c14783470452306c5dd8c2318120814371838b267653321a3c2f317722ed49ed8bb0867f267c9ce88ad275a310c33a4331839a025c88141eb820607aa194cca10f0e20b43ea4301866e0cc415e42fb890a0dba14acfb30db508262f4844d041109f646080b31d222aea108c275125107d61b08e3080cf07bc0f8806683772d141688169151d068e13e81a28367096c6f241ad84220dea0c3d25b0b6623aa070c0e1042500de01b8ece82db1e4c09f81ac823b) (ReplayFast.packedGroup 6 0x85202bc287051e015c58a80f91532273c1468afd161202cc22f8b0b06a622842008b0f081a1efc25c86251f6d015e1478287139e0a3457e820708221e2c3838b09016a479c22f8b0a80a3011c02b828700a208146b1878321da117c0448b0917ae445c10d831500f50226023828f07061a5c22f838909e20a1c18a80750066346424680c1190d015e02885b9008e0e0c02982051ac61e1c4168be1169218f49938bd880a308146b1878321da011c147805105fa0a1c01985b914022c2468c80cf032d01460238383040a015c02985b9126224d45c08be100a24c145ed407b8bde00cc11e4057808e358c3c190ed0f161c1c143830b0066346410d8047051e16e45008b09019e09a412c9188808f1d9404480f911c6015c5388acb008e01ac5ef84f3016e070c39287210fae1f7c31684b917ee1efc0ed8bf880af130c023c09517f603a45d586e100f62b2c02b806b14e204240988d730126084c5fb815116a24bf48568b85270a0ab415883490c4e011c7f284951fd9025603d8acb01d22eac04a8bde81d3015c07491028113015c1c8407b82ae015c03d921d021101ee5fd806b00ae29c407c8bfd0c2e131c044910317560814623807b0c7a0d2c5a892fd1709022607c8bfd17f60d1403d8367175501ee035861714e232841028c470f0a1af4410862f09e22f7a02bc31517f6015c03582b502ea2eac9b5808906da0d8c3df8acb17f22e0c274934b104a29c403d8a088113015c15a82a717f601ac5fe861712a20acc044810d05d60d140ba8bab19421e1c4168943128a4c9c19486390c6e16ac2db8851052d05d602b80e986d21d4202bc0e9062629c418a8bfb00ae2ff407c8acb23822fe49a5806a80af015c074c30d1755015e0358bdf09e20c4c53882eb040a1b741c687870f061e14876882101d20c545fd8d7302ea190c5fb8b51170a0a6c0b3819f05d2531c91f821b047e015c064826916210146102805116f503a656582050dba1a5c1c180e907161e2c00c8a09096a2f7a0ebc065047906f60a8809282c704c49414111841a04420aac1cd269d040e0818099244104f621882de826704cc5f98e5682670ee40558f6b03ae3b7c1ce412ba2d628f44f4921081db4e4c0768ea08247125c00840ed81da2fcc80740fd812e4252076cb471eda006491c804306f6255c80f40e1846e00ca012c0430049034e7ab825d1d0d01be32d84d480b34994777403380660214019845f08c6491402c806f0302055c147800f123e3a9c1b5801680df055c147800f001a005441f82871d4e4bfc660877880b34914019815700b200440c28181051e003c04281d1123e112202cc45f248a00cc0c2801102ae0a3c41f828709ba1122019d24508c6117c1478321243e0a1c076803300b217b40378477017d01be1478463006601bca1b84670c4502fe070801080df0a3c23180fc80b30a3c52c880707e200f405f91f11d6e10b2019c033051e118c2f7921f0642491422f828d0bda08bc07e80591d4e41fc21184211afa134c45b859b09be199c0f7815505c20abc7394059851e118c07e822f0bda00cc14385ef243e0c84922828d0286016432a84b9039e355c069855d00de39cc052c2b9149901be2f0812b0266448422a81d90aa21f8a02cc4d7098d00ce22f846300b200cc1478287248a0a3403480fd014a296409e81430d5617b4117942325b608a46d280cf0406153438187050e321e248bb8bb51ac6307202cc03308be0a3c2318287243e03b419085ed01fa04f42c9862313322d0c45785e3121900ce14784630bde487c922828d006603f4037805911de22240aa8d7d1d4d01661478463006601bc07e85ed00b217bc922845f050e487c0768321051a05bc2c981550c821914091882a80df0164019828700dd0166019828f08c60a1c90f8321001e17dc2f68059075a2d0c15e4059851e118c2f785ed286e016c013803f00660c84922828d00b2055423384e682ab014c4448eb11485016630382ad054a03049d04033851e118c143921f0642003c0aa94370066009c02c85f702c60ab473983350db505561478463050e487c151828f08c605544db9245243e08bc22f84631c5617bc2a4828d051e003c47981bd08a210820ded2db051e003c2a4894728c505561478463243e0024113842b145d01be03782c2827b188c4af8998814b0a3c052905f14022f5c5d08b0913321e3c11f83cc827707ac84a8097047904d61cc81b0812b0d4c9b5807b141202cc8c38b110706025403d8a0926d604d40f1806b09e6209209ac07b026a282209cc0b323cd04d609e8bde825f19f4439410980a64dca06bc019012a014c148409585d6000c1318303012a2b9426340958442057c0ad92850da2025400589671f01025694286d10442056c23a815f002e038c12783650479014e001805302b60a3c175815708be0a1c06b809513e2282c4df8a030dc208041a980db0b920e2c3c190ed033a09bc4f5821b08e902560ab816b06e2055c2f7845f02120a140678e2b051e178416280f50dfe43b4097826d047e086c06188ad0e860252084c0cf0d721724084412f819e09bc88b86b902132e8c4528ac881af273c57e8b1315322c2c2b786e106a65342029c28f00060b141758287119a4b4406b89f114be080c22f80531745035e14789af040e4b440018287119a0b14175845f12f6)))) (q (q (q (ReplayFast.packedGroup 6 0x2ec4068854d096e2e82092cbb9024a03e4963419188b62e8484282d4824b00440c88bb7024a0b8625d8142824b02ec20c8bb90dfe1ee43818719167e0ddc0a08151026251445d0845b176203448af8125081a062c8ac92c6832302ec00887010e46050427481910976050c05891ee85bf15b436f82df103a20d4a06884885bf1c2438f854d03ce44f205fca59017d09a6134862d0ce2100a16bc62d08050a6603b80b101e509a63168a3484b306bc9dc41bb8c5a1aac18582f682930c5431681490d5d00e61d481ba800300e40004217828a1ea20e8c9a3241d04e60ff8138825f0d4409741078302074207fc6d1020d028605080fe84170514266405b80b610fa0fac3e90bf107861bf82c283bf1bb41ea4177840605da082c09d020906d60da859283a7085c171419d869a06720e4c3f50f7907061d68c4c835f293424d84d4831b18ac219417b88ce0ee20bcc3f3017602c410a40a381460f72099c1331ec904ae053812a81871b64061411b8392384207ec2591ca501f60e9802b831a09f40ed82df05c2077c07e81f502460d141c4847f0f0e1f0c41a81af0ed24bbc38c8151040a1b8441a863d06ee05e40bd8f890cbe12ac086804f0056154429885f500fa1bdc3ad83bf0ff20a6433f811a835f11fc3c3871902a2081437086a725c6067c0bd83e908be0a1c1479193056106360fa883503be03f40ed81af0246055c1a2836f063a055c0ba8201112a1e2c39487870ed21b8431e82e1021202dc11484f31f12197c0e0852f0b5a15ac30a81e1031a312489141f583be03f40ed83450f1a074c0918bd108fe080413e815702e9074e146819f0b6a042207ec1db05e20bbc13e812301fa0a340cf881d05060ac42e281db109206be260826881fb0d6c165836702ea063c146819f068a03f414182b081fb1dfc3ac824126fe21f2028cc4d1d4d00ee65f8412806f0fe401d8036809b0ad407e84b7189a055c5f982390a920144010861b05a20e3c0d786d10d9a0dc40e9804d11921b4c0b482d70c1d06be07e845b096e313411c8bf3291a0f8c0288021045a186c0e58097035e0eec468872f0ef600447b98e3f054e0f2a07ec05100420e3c62680930bba0de40758747119203f4259859281fb31340288021012608b40fa405184720b4411b8c4d0396025c1438bf3291a117c231842d00121ef433282b50c9e06bc105909f054e014200cc01901f906ee00c89f682e300640b8413b803204ea033c0190375003e007806683a3003c0e8443f803250e2199c00f066503de00c80f6802f003c00b4149801e0522010c019004110e600787fe886f006471943f380320fca19ec019067910ce00c927c820b003c08240278032009a191c019064510b600c8a32818f003c063432180320c820dfc019037d108e00c8a5088430064529419980320662209c00f0acd101e00788f28133006404c408d8032023206ac00f01a9100e007886680bf006402f4401801e245a03cc01900f10ff60078dd887e300647a943dd803225921e6c0190ae10ee600c9218876f00645b6436b80320daa1d6c01912c10ea600c88b28747003c64843a1803233c21cec0191b110e4600c8de8871b006449943898032149a1bcc0191ef50dce00788c286e3006471b42e3801e0b8a1acc00f1725017600c805c81cb003c072434b803223ea1a4c00f0a510b4600c82d0868f00644e24343801e192219fc00f09b50ce600c884c865b00644734325803223d2011c01900450c2e007857a860b003c43a4303801e21c2179c01913550bb600788008523006414842e9803226d2170c01911150b7e00c8886859b00644f642cb803227ba162c00f0a550ac600c89d8854700644e8429780322732147c019143d0a2e00c89b2850b00644fa427d803226e2137c019140909a600c8a0c848b00644e7422980322892113c0191445088600c89fa843f00645074215803228620f7c01913a907ae00c89a883bf00644f341db803228b20ecc019138d070e00c89e2833f0064515419b8032275a0cbc019142d05d600c89ca828300644f94123803227fa084c019143503a600c8a2881bb00644fc400f8032003a061c6171add02ce06e8010812b24bc21c8d08812700642344025879200641688093004a29b2049c37b17e6385c70d84330245011e004804681130bac161407b954a3a9a02bc28f028101460cd8fd71fa60fa4702401f82b600cc4f2400988be002402883830dba1a5c147828700ae091445291d30176055c00f40578d2e015a004c00900a20e0c029828f08be0a1c03d808911f6024c5008a0b1406273c4df86e101b60d4c72587810f06281c0ce91c106c627aa049c207048a16f407a86e10e0a2b343c49388811301ec143800900a20a3c4768a0d17fe2b3c58a80b10dc2461a03dc28708be0024028838300a60a3c07c8a0d17fe2f8c12286e1016a16f2028c051051a2ebc2dc8ba080af28042dc8a0c80a30a3414789f1050e2bf422f80f917462aec47c8285174a2e8406191e709e61bfc87681df1afd0026028862d062a0022028c4c3062a0024a21866f00ea00cc68c821b08be015c1468287051e0e2400f8ea7081a029c9f4848d09e22faa00fc28f0bc22f8c5d0801f0b0a014447d40098bc20a3414386550bde0a3ca0e88ef112201d422f803307aa0c140048015071241e446890f90052) (ReplayFast.packedGroup 6 0x178412e8def1e763e2c10692c5009e023c2c880ff026e0b4c37285bb032a053c21d412587fe01862f7828702823134092814101760a340038201189a0a1c01980610bc2011c17585ef08be0d4c4cf8385047e1e0c87681470286053405880771b8d05361518d7f043d051e0a08c4d0bde00cc4cf828706360c2425d8183063d0506143828d006601842f080470bde0c4c0a080070286051c4cf8427168636aa0a3c057009a03b412d83551bde01dc084414180660a1c2f78d13014e04fc0268b46827f0a1c2f781259a26029c0964061846e00ce09f85e108c6011c0198d19024a17bc6898141290a01844a54141827e04942f783db1a5504fe2f781251a2600cc68c80ab1a9904b62f7899e824b00cc143812507c634641e785ef08be507c33285cd04ba096c4a580ed05a20b940e082db02c10496231800880c31784030804700660a1c2f78bf31a26029c2e640618bde00cc11e82871a261174168861b1d6e51e487481a1171a010c290806105ba070415d411988460bcc0c388ba822b507c9ad828082230c4c0b58feb06f60aec7b5944300ca03b414e873f0df61ce4373900d1ea2407409383b11aae40547a3849f00fe4354012822f1f5103960728e0d137a04646fd40ff8862106a072c0e5137a378412d802528ae37ea072c3a5042638346f089571c2503360ad800f031101ce3718d10801f0c4c0074053919e24dc212400f80a60194261836500e6082c0bf813f028e4f3c0c2800f046217bc89b847522fa024c15686d101ca47640fd843312e248d2007c3650976003c00881d51d4e0a341fe82090702024ca3f81fb132211ea007c365097617bca3f8991001e440c14184570197135424684952771003e1188433127e07ec00782bd131e0f640d38cc50871003e4bc8cc501c63dbc007405380e6130c066805323b2035a029c4c300e60334065828d00a5032e06580d6819b033410593cf030a12ec07f82b9035200447d086ac81ff03fc066820b028e4f3c0c284bb02ae476408a8d6103ae358468c86b302220e0404983d706b103fe10593cf030a055c092811501fe4f3c0c284bb1ac2075c2a44125819a082c9e781850976055c15c8fa1025903fe066820b279e06140ab80ff05720494096c94b0d5a0d1a092c4bb1f4103fe10593cf030a055c07f811591ba252c1268e71037103fe8ec80cd041605fc09f8147279e061425d815706920f840f8801301fe05b48e8811183463c640c980bb06a6001a07fc381067d033610584c3279e061425d80cd224a146c28985a31f422652066c4bb0986120c09f80ff231601cc0019103051a032e1b4876480e7082c261813f279e061425d815714b202ec0088073090203fc6ab91250906462c28d85130d16168c3df80cb17c62f8427a945e81970c9c0ee860480e7082c9e78a590022055c05d895b057247640038353112d01b60198092800f050409680f90176001c03687d90e0a01cc14c8ba080e7116c09680f9017601b43ec870508320b840a0406d822a2eec0888bb5000e04b431d925108d601b484b8bb706220042036c011031604445da8007022a2eec928846b00da2ee40a9816b025a03e405d84190c7605041888bb703560b3c2638b77081a116c1ba8bb101a2369a036c00702222ed40a0845f024a2ec2003c12d01f202ec0888bb5022a2eec31d8141028613045d080b1000e0a1c22f8aff1762033c1e18e60800f04b407c80bb0282050c0588111176a00442608ba1083204545dd891d12422ee42b6806d0fd2184400380f50dfe1c1c3ef881b06760f4c3df8bb6800f2ee40a18111176a04b400884c1174204545dd81411242247407c80bb083202c403687e90c76078c0f380070e061c043eb87230946124c245913e800f050406580cd03c604545dd812d028600445dc8111176a13045d08921123a03e405d8419016201b43f486190c2a18443b7856d0c7603cc03980df1036212419d85bf0b820efc39b876d0f7e001c17a8bb708e213a4267826a81bf02c439480df0926122c427406d8c7620cc418870701be205c07980f508e211bc424806d00e6032c37785bf0b8216bc39a412d82222ed408a8bbb0c760504164828708be2bfc5d880cf025a02ec0a68ba10786464c0589100829b118c164412d8592117c5d88111176a05042708125829a118c5d041158322130c0a0826902222ed40a1814d1762117c7014111897212ec25b8ba1024a02ec20c811102ce19440a0814300ee04b422f82871762045457f41258972055c092812d896e2ee45dd8143022205045d0833d05be0bac57241258282055c0a182030222059c328828708c6117c57f8ba1176201dc08ac5c921721bfc876843704360bf41734111967e049457f817702ae03e427082d51742116c2318bb11772179425c888902a217240a08bbb0c7a07e41018bbd019e0ddc0088d211ab24c9c24e812d082e20cc41488310e0e1f0408a881701ea4724088833a85ab12e40a0817709c201dc10180f9177a2cfc5dd86d91a4212720bbc01105aa2ee42318ba1017605040928aff019e05dc59f42d58bc204949638269097612dc19e4191897e2e820bbc4bb028605440988176824b0a1c0928141032202ec20c82d505c351ec5d842d588b62e8425c8bbb050e2ee459f8141210a0b820c8c28717722cfc0a084e1032205042708287024a)) (q (ReplayFast.packedGroup 6 0x51c1378be527924f4c5d2419580d616cc0ca4123824616cc0ba4115947e16cc08a4197845201ac5e793ed185d0656114806b179e35dc617411982ae309c0038143096e30746b980108013002408c4039801200e207bc00901ed01ae004806a80430024010417d801205f20c9c009188906460048420831700241f8418980120f320c3c00908f9060e00483b682ff00241d4417780120e820b8c009073905b60048fbc82cf00241c8416180120e320a9c00928fd054600482c8829f0024481414d801222ea0a3c0090ec905060049370827f002459c41398012177a09bc009052104b600482e882570024166412580120882091c00903b104560048a3a81eb00240e140f38012067a074c00903350386004819681bb002457c40db80122a7a05bc009155902d60048aec8127002404940a780122c72044c009184501d60048a9080bf00245e9405d8012309202bc00916e100ce0048b9e805700245984023924e0dba00fc3fb0ab20452004c5ef050e117c05380230056118c0708009003e025c019894b00ae4f3c4cb812b0d36490402e805f16422cbc2768aa080bf0d8c8e8405d8dba0d542dc9135230500ce00f8463001203840158023014e117c14385ef016a02c474783cf01760bac27080770065015e04b823f129610d402e9443279e0d14044401f88c6002407080a70046081c22f8287015631340ab805700be1bfc38290ed0f1210441c2838b05d6007c35c92071a31017e10380f301ea462403b80d1148d015e626815700ea015c05584630012008c053828706aa095c02f805d16662f14525405f81c2118c0048257014e0d540558023050e0bac68c821b003e033c16c9188803f01d402b8b33178a007a02ec0cf23120eac2de4033840e0f241a283850f161c1c85c878f162d00ae22f82870bda0fd4015805f039215842568250805703841fa80090bde025c070845f1a7a346417583c1014e008c103828700ae01d401586ff0e0a1ee43c4841116f630dc8c98b3280572fcc05580a708be0fd40048023040e00cc07a80f301920fac0e4875303963132011c45f050e17b42f780dd08c603840048c4d012e008c015898b218e1a2409f402b8056008c2f780e108c6002406e8c4d012e0a1c2f68e71132e431ca218fb0805717bc0708463001203746268097047e029c22f8287051a0a8c10f80bb029a10641a990ed0f060e1406d82eb12be2d0c68c805d0341008e06e8c4d08c60024070845f0bde008c68c941f00560f3c4ca402b88c6117c07080231a32507c2f7800901ba313404b8287005616e434d812b02ea13b4074402b81ba02dc2dc817480470374146832d014e0bac01583871942008c36e831b03b500ae2f780e108c6002406e8c4d012e08fc22f8287051a1e2c3c187c121da04b40a682fd062a16e401540dd81f2038414380dd024a1e2c3c187c121da04dc0918109056246848e4930701d210341f682ca824704dc07080dd024a1e2c3e0812d0f0643b422f82870bde118c0048139028216e422f8287054605341e79193047e08b409141418b9a16e411f814c8273002422f82870bde507c1978d19009a025a09bc45f027104b606e845f006617840128137025a464c09cc28f0b72087a096c287056216e415140dd868a0372092c45f014e04e4143812d01c217b414685ef01b605042318157001209f4102847f070a04940ed81711342025a0a0c0a71ac608142dc84e082730a3c6b18157040a0a2a096c2b102ae358c10281ea81b717840198025026e029c06d9193025a1f0c11f87591ce6445c10d8d1905d60e1c65086dd024904de2b18a5502650376053845f050e00cc1aa828f0562118c06d800904ae04b41f483e507922fcc0d940a788be0a1c2f6828d0bde001c06e8285160202d40678137178e015c23180e101f22e8c55f809703fe029c8dd86ff033a2de4863868902721a6c09fc4ad0d3904e6276916b178504de14685b9000d03761468007050e00cc06e86ff0f7204dc14b80b501a2118c0048139160a103c22283e505122a5c2dc80f9160d04e6143828d026e118c00480e1000e17bc095809700ae16e4583413781ba1bfc3dc90ed0b92036c1369117232608fc10d8123806617bc23180e1001234641f48097009a29b206ec28d000e0a1c01985ef0bc2037405a80d10272479c07982030246231409b813f07d2118c023413f80d200cc2f785e1232604b43e1823f0eb2025c4569117008e39941f78028826f29040ab8a96825b17240969192824703741468007016a479c1018057189a055c2dc8a6881bb0a3400380dd00ae16e409140dd88c600240708287051a0a5c00385ef012e08fc9e3840f02560372096c57f04d9049602b807503b503fe12d8e58803f0bac02b8075189a2ccc52582ef003e2bca04bcfc502263e8a047cc4d05a2013446484af156d017602e876304862e32030cd491b9100d601a83f9067204ea022c52f133213549ce88ad0cb6212a019c5ef0066023c0268061008a268c5a340618bde00cc047804d01da018412d8f7880c3023c2f7948d189a00cc04b804d046e00dc0308287051a11741f180ed0bc22d1c83f8ea31a26163400383af06aa3ad2047c033046e0184092813f07c617bca4680291566023c62d8e62811f01841f183af0f2a20343c8879d072a0a340038033045a1174096907f0bde) (ReplayFast.packedGroup 6 0x5403380af012e000c4cf865b0325003604b8067015e08c44cf865b045e1844116800d036e4154022803902264ee2006c0671ce6000c0108071045e08c4116817f003a062c0bb80af074602746b084b9001902760338231045e000c04e407180ce08c41178e7300060e0c1418071055a159404ecfa3028d01c604b8067015e08c44cf865b0c2214bc117939d045a06dc526905500e2011413f839f1c69025e1178067045a02cc04e80970157000c0a3409d8156027204bc06701661354032822f012d02ce11680868157021c0338fb909a90276260809c810f09c404380a5a20604da04ec1b700e900e626a83a5035e00e2048c0fd1e7d023e07f8e9a810f09c409b835b0911019e033803b026e09dc117818b02ee019c010861b189a232404384c1096e05a2043c08f2122024a033c22d22060adc033407f94da37cc3a94067845e04dc1388a6d078e062c03f802100ea05cc0d6808700cd01fe3b58bf3045a01fc1618089026e09c4117823102fe062c0bb802101f60b0c04481c7028a1cb41e3808791a612e4444407f845e08c4116803b0322062c0bf8c4d039a232415f811f03c1018e2d08549058900ee1b38c4c8073267c9dc8fc500520242010c03b013a0ae401c8021189a08bc116885b036e01d42608092807300ec117885b00423134057809d087a00e422588ac807301949ce899f0b4a1e9c37e807f0149008601c85970abe11340104039813a08bc116803b00ca00e41b3817e80730274117822d0076019442d80870c360f6c46480ab031600e43548eb702ae018c2e6845b028d00e603280390d46164c33389a481570d9c04e4087813a08bc116803b10b6021c03a82b9036d0276117822d10b629b473983c7013a432c6268043035a05cc04ac15700e900ee04a885b1ce6135405782eb015608c44cf865b007604dc0bb818b045e21ec04b939d055a226445683970a9e099c05e84cb1006127c10b80b3069612fc0bc40b39ca2083c729403b90b608c426a80af133e196c739836900760c1c0c9403b90b639cc1b4823109aa02bc4cf865b0326216c05582310506267c117939d1a1a22b426a80af04ce0bac32d838310121dcc17c816b007639ca055c231045e216c4cf80af05d641540db80ab02260112057c22d133102ae82a885b1a9a135404b93b904b207b204ac09d0c36432c62691f1012a010c02683670316078204ac09d2196010c11682c281130cc462640818816040a03dc40b064501e6186835d189901d60a185b5000616e403a4073828616d409640498c2e01aa00ac319220612e426180f705060124039835b00f20abc18388ef11221b5c00a832103bd01e618c804900f20e9c15f40798632440c25c80f70506012403c835b057e199c3fb9409189a112203cc2af1ba101ce032840500a332d43bd404986320a0c07b84c322060554024806520ea50241ad934d0492032a024c4c3097e0c64881817b050608f401dd40905723844073402184f204e2001c0030d6618c4358868500a2008401d91d1238248dc0a480f9189a01cc25d831303460664032811d01ae075422a804901020442039c00300a2052426380510126000c35986310d620bb491b806503721762028c03b00061acc30891d123aa32fc8e09237029203e422d84c1189a01ec25b81a88077000c35986310d620bb491b840528860fbc0dc803a809324f40a740218006052411a4003800608b400182b5047200841ff854907ea101a010c36901f2000c189807904720bf418a8021046e0ad47b786ab054e0acc1b182eb068a01cc03584c700a215241b984070bb2193425786a10252059c02480c90156066c0b0838524b63c841134073898e01442a4877b094e101a028c113000b38c4049400380060014028913722fa0abc7d8405181f2014400281810262130404981a300e612ec2618089012a113c1b5805380a6195c00b4095878a3a9c00881ab0d5222141b49091026d022604980d51edd014600284c10126000c02880d5034644c425d91990ba2425c26086a9101e0194066809309861a8c08784590ca602bc2ed818280a300140d18073097603e435587bf0356182400880510346130406684bb0986056405f836903a901ce26084bb098649149e783a7022641e41ab8093019a46647b7800b00a61162002c00500060da416b800d25b6094a002c00301f200146268a59080a491411e4005802202cc10982b9077a256c0f993ce800703e410d81c10006116c26081bb06d20d8c6268079001a00147d887bf083e025400880bb028602cc03980890e3a13a45ae400586d21aa43148c7f03220012006c14d0b6a2222001c1c100061aac341800d06d208c40dc81c8801b41e49e7800d199d000ea2181c30382000c3548c7f01f208ac1388c4d1331000e3548c7f0382070c11582830c5a000c0ea86a901f2024c2ee86a30b26194c25d88890e2e03bc0d341c38446070a0e4c54906e5070e1b4813683830da40c541bda90e075a0dcc225026d06ae35586090ef504c635b90ce80e703e4134801100e6050a044c00701121b8c0088143026222240de8b6080e702ec0988007171240840448215173a01ca0d4c0110176001c0d4808902f2307c5c886e309d24e620d4c007028602ec5ea934b182d069e6268ea88347130400741a191d6295c549419f9ee20bfc72d419b80d6))) (q (q (ReplayFast.packedGroup 6 0x23a00dc35b246d00660ff81fd00e5004e04484d480170c3400689fc80131d9c6f34007809a08f2002c01d0caa001400380190472019416180fb04160c0c263829f02ca21143158092800f001400e8655001a1fb40038081007e002c11c83650c3a00341418005000e020401f87ed001608e415f801d0caa03141a28bf3015618ac84180130012038c3688d510976120c3bd81d48013000c00e865512d20022009c0e51eba0f9c187400b801a0a0c0028007010200fc06287ed068a2fcc055800b01d609cc2e688fd00061dec03585b3032d002e0028007010203145f980ab001a002c70e85cd21620a02005c005000e0204006823d06262fcc01f8549003a19543a38df9098e000c69882470685001e002804d001a0a0c0028157064600fc1b0836d0fda2fcc00e8655047a0afc2b48365022e3df43158a2f03aa0652002c00500ca007432a836502a608e40038e73057a09d40058559002611e40da4013801a0a6c96d9173049d002e00280071ce609d4139823900ca0af4161801d0caa00340059471066a004c3c984b0802724a415e4007803a19540028365050608ec11c800d068a001c31589990036004c2a2814103a60a0407180031a460022009c01b0506001411c899900ca007432a8365047602ac7d782590026075200dc0050c5608ec05590751f5e331400f8559082a0f7c25d827b0235001e00e8655000a0d944bc8273000e10540fd4007803a1954002836512f209cc003879300ca054c11c946700160c0413a827303f6040430f89110ca5002e00281e90125001e00e8655000a0d9413a827300ca054c11d8239057e0714385824f00360a94009845901250016003801900720014013800b001a00fc055801d0ada024c001803d00ea01041f4807701e6038470c90988083389c71280b90d3e0172003c0ab003a009c2b6800b0072001414183eb0172001c070803d178a01d2013c00b001a006401c8005007e1d5401382a705662acc0698d391a3e126c0868a43250636441d9403f856a075a01ec3131e19002e00c8027054e00640138039000a002c055801d0ada195415a828305d60d1418982fd00ea00f432c806b0006185c02b805f235e01f201ec06100ee049419480f48017034c141802700320acc68f8039000a4154189801d0caa0ad469c8263001a131c001800b06de0c748ed87610eba1d7c3ad87110f9a1d1439e881f25223e7c79d82190ece3e442538f828017006401c836120f2002c4c9824e804f009c01cc01d001a00e401e823d133e2664932806e807b0064055801d046e267c05e939d0ada000c25d82b500d601d426a80770c2e03ca01cc0ab007208dc7e24039801a3874055801d0caa00e44cf93b91332196c1f284d5115a47b40018a3080732664055899d198a003470e8283003a195400184bb012d006600c8e730156006401c803d03ca011201ec23700fd00e600c8bf31ce5006600c8313004f0034002823c80330a0c00c8427000a0f241318003004e00e403a8077065a444c19240398006262488988d6804f009c0d890710e724a7c0998e291cad009e0068e771e6900660028045004e00649098c4c804f026c1398005008a006400e8655049e1484013800313be0b02013c00505fa0112002c2370072001401e8027030a0a0c01f403d84e6001401c823705760cdc19a8779050600fc01e81d0807f007432a800d0c46109c06b856d28e20532002c039013208dc139801d0caa00341278521000a0aec01f87791a6628bc1524005801a016c002403f807208dc139801d0caa003415d83d903ee4b6c08384c6807300e41b082830132486c13a800d02de01c201cc2830072091c057403984e625e43bc80991282007432a84b0803b00340598039007e04dc001804b00aa0dbc18a823d0082010c123832b0a1e00742004041807e04dc0598039062a12e4662800d009608f405584c300f634cc4cf8059115a22441f2886300824ee202ac03f026e02740598315007e04dc139803900aa14444bc81fb02ae012c059800d047a019c69985e30c8e243202ac0b3009600fc09b8039001a010c18a823d00ce523c043404b816600fc09b8039097201b40ab805504ea19a4063931f0095015601f805480db02cc01f8583000604dc01c836f008601560c68092808704041238304807f005405940398166003401c80431ce608dc04c8df7013e061401f805b07720154036801502e203040a5409f85760b0c11981ce8133027c0514043807200f401380b3001a08dc040809905760b0c881842b0c06199c09b885d042234cc1af8dd6807302cc055800d00722fcca5881370192010c11e81d7004a19a4065857d0b060b0c3a98e1d020a03ec1f38f8d038e257470f8f671e624a0a021c0b3029202ac0068137019208f40eb80cb0b060b0c15e8a6d0086082c150834f064900e60598e730072032e03294b1047204dc15e82750c0e031a047c25f011d032618a80b2817f00340eb40bd998a3e8a04ec00d0139004e00692db198a2adc00983b5034902ce00181928013002417980d101b102be001836e813b387404940979c5605342d981a0810f0034038c1710125019e00686731282130c0de4045801a08f201cc00d085d008609b82630aa2087200ec18502f500361168087001a007425f818b00ce02bc01084c111120ffc753401d8462) (ReplayFast.packedGroup 6 0x33c4474001800e440c1b394c10002001c005801d22060d14001801f0b66011c03a8077025619f40c780c300d5007e0a3812300ee0452000c0070056002c00e800d0036440c1b394c1002a000c013861100ca0abc0eb81bd06460bec00f80010726267c16384c7052604fc12085b302fa350a015c0070016003400d910306ce530400a8003098e0a4c01382af1676075c0de80170646007c0008393058e16cc05b4027800e002c00e8027047600142d98048804f001c005800d0036440c1b394c1000608f4191948705f6009c00fc0070c4626641ad801e8053098c014400180020242010c26302b9007e1318248802f098c125401180023772007c0011bbd00260008260800b37c4000c017001202fc000801700220af43f682be800300240078405197a08c403290f9218a1ce4838800500020fdc0104001800a0f8c00784050002002405c8c5a800b005c00780090002007c14194c1000a4e72010c0170012000407280111bea38142368e20800b092c00a8364800300040028011002e003c03282bd046204dc1b48030800b00b40158011002e003c03282bd0fda00840028e19031100161f1800507c600ac0088017001e019415e87ed0042002409b835b006e3eba016c02b001e008401a800118b6004400b8065057a1fb4118802d166e1ce4838813706b60974017803907f60a5201cce6b1d4a3a342368e82806b0f8c00283e30056004400b800f00ca0af43f68021026e0d6c01b80352772097412a84d52506123c0c38e7a806f257c9a3824b0a220d0201ac011002e003c03282bd00561fb401080091f5d003e00b800e806327f40a3402f84aa39d2010c017004100ae00b8009002202fc15f402380ee03ca00bc30d000f001c00f401180222fcc00b8011080a002401182a9045a0c3482a8137166e098c39c90710012109c1e481b11ced008e0088021880a003a00bc011080a0a9c00740118002004418681368023029415682af054e004400b800f0462102400f807906d2045c0b64017802200ec1f1801e80230a9c003800f0022005c62d8d7b0ef63a9c093820909a5005e0078005003a00849dc401180220024006801f000a0d6c0498117135a4a0c70c8fae8023007c00293b906b626b4049400f808a0026008808b0012003c008c40b046e002400f817b2205002611b840b23ee08ec017800903ca440ca6084c309760a0c0ae801700461124008402383023a9c01580a100a500260178157000604dc042822f012603ac70e84d900460aec30181f7001100be03a9487047652340f28031218a1ce4838822f003e5304881828304920d9c017801d08a60e4c75382f126fa35f4456402f80ea079405d93b902c62932015c36b1d4d005e98c8085010608bc054808d226e057c36586d1055e005c1b5806280130aec1178083010a04dc00b802b001220ec3668de2805704dc0ad81bf12ce218a00dc283003500960ce86fe803704dc00d8003004900a618b800d226e056c36d9103055e057c156833327be1adc0058453004f13544cf865b00390096014809500520094013802f0055009e0058075097614dc01385b301b5009e00e8617031e04bc27a8841108620b43949417004e03a2014c029002a000c59982b1005600d457990850016051a01ac015061a00340b592db0016131a017c5b5164100a62d985b9014d009e0f787e9048900960018afb01ba16c457a40218caa0d94981401f800a04da004c009058500060018001000900269e882ba800f000c000c409001a102c11e801f000e0024026800080130ad47cf40018002001c004820d001604dc131840b07c60ffc6f280291566396402781b124ba3ab42a8874920e21d142d380ad0f4a1bec3cc86f110060fd40cf839725ee1fec374849f0be2042c2398f7503ea04f42434009801a0ffc79b40078002003412e800700120ffc7354009801604dc000825d0a76001c205826307fe36f401480091565001e003801f8002007c006813304ba00847348bf31f490086205801f004a0004099802d01da14bc005813704c6002663281b08003007c005813704c600340048021000203b409a8f3480030084004800d0016102c11e813704c60f8c0138135056a0acc1538f991db200047ab4027801a0acc76382a71e66000415a8f3c8043002429c83e30042009c005813704c604d412e802f001a43148df83f51cd9009e1d28a4318b50086004800d0016102c11e801f026e098c1f1800701da04d4561813b06f6236c7d58c5b055610a47248fa6800f0034205800680130034205823d003e0094004804d04ba002c09b8263001a102c6e38db307ea36fc47085b506f90026006800b081608f409b826307c637740268db105fe1e441fa90710011007e1fa8409003e2fcca468345001604dc131840b07c6008453681b304e600d4006825b1bce37746f7837d0ece16d48e740218812102c00f8bf3291a0034005825f068a04dc13183e304b6095c9d1802700422b0c79b8f390a9e00dc3fa86e70f22200c9568804806f096c204801f17e6002c21e8c4d02a241fc1aa84bf1ee60462010d48d001a08f4175813704c60f8c01081b10e920e643d28f451ee2169409d80371d5a03441e88150804f52340068f83168e3de479d8121110623a4689401f84be0d14005813704c6003420583c9150e10740d883ff0732)) (q (ReplayFast.packedGroup 3 0x2e6c31d80df29c5001600380150036440ca608001004212ec005801d001a0d9c0028069007e01142d9840500d6014430b8012800b001c005801d002a000c2d9804700d6185c007806504760012007c0070016003411e808109aa322c02c4001800e002c00d80030002051c0078011004601d2008c007000653040a38017003a440c1b38011003d005e52e8077059500462da91a70211003e00380030016000400d910306ce530400a800f01e600cc05a80cf004a03c2007c007028e0074006801b0b8a15b400f8019004e08ec1b28011002e003c1208265111a0b2a013c00d047a0c8ca4382fb133d007e2e28175147e) (q (ReplayFast.packedGroup 1 0xd9c1a294c1002a000c005801d000212ec0148005028e01f4067800d006602d412080b1033a1d34004400da7e2206c409870721da43fc90a839b1572) (ReplayFast.packedGroup 0 0xe0c34003801b2206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30020 : (runProg 6 (evenMask 217) (s30020,get4 s30020 0) p30020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h44 h54 h82 h84 h86 h88 h90 h102 h104 h106 h108 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u118 := (R u54 Z2753 54)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30020 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R Z7674 u110 110),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R Z4859 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1856 104),(R (R Z5789 u102 102) u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2946 113),Z6784,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4038,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1181,(R Z5028 u102 102),Z1181,Z1181⟩,⟨(R Z2131 u106 106),Z6031,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3140 63),Z6945,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4460,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1424 90),Z5456,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3393,Z7119,Z3393,Z3393⟩⟩,⟨⟨(R u108 Z600 108),(R Z4663 u106 106),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5663 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2687,Z6579,Z2687,Z2687⟩,⟨Z3613,(R (R Z7261 u82 82) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3847,Z7733,(R u65 Z31 65)⟩,⟨(R u84 Z948 84),(R Z4886 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1919 u102 102),(R Z5810 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2990 u26 26),Z6839,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),Z4120,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1267 90),Z5101,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2211 u44 44),Z6078,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u54 Z3195 54),Z6989,(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4519 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,(R Z5480 u102 102),Z1464,Z1464⟩,⟨(R u113 Z2534 113),Z6303,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R Z7148 u110 110),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z648 79),Z4728,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5708 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2750 u118 118),(R Z6690 u110 110),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3645,Z7297,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R Z7791 u110 110),(R u65 Z65 65)⟩,⟨(R u22 Z1025 22),Z4955,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1990,(R Z5851 u106 106),Z1990,Z1990⟩,⟨(R u127 Z3045 127),Z6889,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4172,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5141 u106 106),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u112 (R u108 Z2286 108) 112),Z6130,(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨(R u63 Z3239 63),(R Z7031 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4572,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1497,Z5600,Z1497,Z1497⟩,⟨(R u49 Z2551 49),(R Z6435 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R Z7190 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z695,(R Z4759 u102 102),Z695,Z695⟩,⟨Z1765,Z5726,Z1765,Z1765⟩,⟨(R u63 Z2811 63),Z6723,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3686,Z7425,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z5003 u102 102),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u112 (R u104 Z2065 104) 112),Z5978,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R Z3095 u44 44),(R (R Z6913 u82 82) u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),Z4352,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1388,(R Z5173 u106 106),Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6183 u82 82),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u63 Z3271 63),Z7062,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4612 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1532 90),(R Z5623 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2634 113),Z6522,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,(R (R Z7234 u82 82) u110 110),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z731 15),(R Z4831 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1815,(R Z5759 u102 102),Z1815,Z1815⟩,⟨Z2859,(R Z6752 u82 82),Z2859,Z2859⟩,⟨Z3735,(R Z7629 u110 110),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,Z7689,(R u65 Z19 65)⟩,⟨Z811,Z4865,Z811,Z811⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5794 u102 102),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u113 Z2955 113),Z6815,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4046,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u88 Z1218 88),Z5035,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2141,Z6042,Z2141,Z2141⟩,⟨(R u127 Z3154 127),Z6970,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4476,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u84 Z1428 84),(R Z5464 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2511 49),Z6246,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,Z7127,Z3399,Z3399⟩⟩,⟨⟨(R Z612 u80 80),(R Z4672 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1629,Z5671,Z1629,Z1629⟩,⟨(R u84 Z2693 84),Z6598,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3617,(R (R Z7268 u82 82) u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,Z7740,(R u1 Z36 1)⟩,⟨(R u84 Z952 84),Z4897,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u54 Z1930 54),(R Z5817 u106 106),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u90 Z2998 90),Z6848,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z244,Z4142,Z244,Z244⟩,⟨(R u90 Z1317 90),(R Z5118 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2218 108),Z6090,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3210,(R Z6997 u110 110),Z3210,Z3210⟩⟩,⟨⟨Z455,Z4534,Z455,Z455⟩,⟨Z1471,(R Z5491 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2538 113),Z6314,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,Z7162,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z659 79),Z4736,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1726,Z5712,Z1726,Z1726⟩,⟨(R u54 Z2761 54),(R Z6699 u110 110),(R u54 Z2761 54),(R u54 Z2761 54)⟩,⟨Z3654,(R Z7349 u110 110),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3881,(R Z7812 u110 110),(R Z87 u82 82)⟩,⟨(R Z1070 u86 86),(R Z4959 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2002 u40 40),(R Z5887 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3056 127),(R Z6897 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,Z4188,Z300,Z300⟩,⟨Z1344,Z5149,Z1344,Z1344⟩,⟨Z2295,Z6139,Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R Z7038 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4584,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1503,(R Z5608 u102 102),Z1503,Z1503⟩,⟨(R (R Z2593 u82 82) u118 118),Z6454,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3505,(R Z7196 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z703,Z4766,Z703,Z703⟩,⟨Z1786,(R Z5732 u106 106),Z1786,Z1786⟩,⟨(R u63 Z2826 63),Z6730,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3701,Z7444,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,⟨(R Z1150 u24 24),Z5011,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5994,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u108 Z3105 108),Z6921,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4366,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,Z5178,Z1393,Z1393⟩,⟨Z2355,(R Z6194 u82 82),Z2355,Z2355⟩,⟨Z3319,Z7072,Z3319,Z3319⟩⟩,⟨⟨Z562,(R Z4620 u102 102),Z562,Z562⟩,⟨(R u90 Z1539 90),(R Z5635 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2647,Z6539,Z2647,Z2647⟩,⟨Z3575,(R Z7242 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z737 15),Z4838,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1828,Z5766,Z1828,Z1828⟩,⟨(R u104 Z2891 104),(R Z6756 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3741,Z7637,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z7696,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4869 u102 102) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1874,(R (R Z5799 u102 102) u106 106),Z1874,Z1874⟩,⟨Z2965,Z6823,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z206 1),Z4062,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5055,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2145,Z6058,Z2145,Z2145⟩,⟨(R u127 Z3165 127),Z6974,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4492,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1433 90),Z5470,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2526 113),Z6270,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R Z7133 u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z622 15),Z4692,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5678 u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u54 (R u49 Z2706 49) 54),Z6618,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,⟨Z3632,(R Z7280 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,Z7756,(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4909,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u54 Z1934 54),Z5827,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u90 Z3009 90),(R Z6870 u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4154 u102 102),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u90 Z1324 90),(R Z5129 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2225 108),(R Z6102 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R (R Z3227 u110 110) u118 118) u128 128),(R Z7005 u110 110),(R (R (R Z3227 u110 110) u118 118) u128 128),(R (R (R Z3227 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z472,(R Z4553 u102 102),Z472,Z472⟩,⟨Z1482,Z5507,Z1482,Z1482⟩,⟨(R u49 Z2543 49),Z6338,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,(R Z7173 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z676,(R Z4742 u102 102),Z676,Z676⟩,⟨Z1736,(R Z5717 u102 102),Z1736,Z1736⟩,⟨(R u54 Z2767 54),(R Z6714 u82 82),(R u54 Z2767 54),(R u54 Z2767 54)⟩,⟨Z3666,Z7387,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,Z7841,(R u1 Z92 1)⟩,⟨Z1075,Z4983,Z1075,Z1075⟩,⟨(R u104 Z2009 104),Z5955,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3063 127),(R Z6902 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4324,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1361,(R Z5157 u102 102),Z1361,Z1361⟩,⟨Z2319,(R Z6155 u110 110),Z2319,Z2319⟩,⟨(R u127 Z3257 127),(R Z7044 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4593 u102 102) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1510,Z5614,Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6470,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3538,(R Z7218 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4804 u102 102),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1791,Z5750,Z1791,Z1791⟩,⟨(R u127 Z2840 127),Z6738,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3713,Z7460,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z152,(R Z4016 u102 102),Z152,Z152⟩,⟨(R u88 Z1156 88),Z5018,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2087,Z6006,Z2087,Z2087⟩,⟨(R u108 Z3117 108),Z6934,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z374 u24 24),Z4432,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1404,(R Z5436 u106 106),Z1404,Z1404⟩,⟨Z2365,(R Z6202 u82 82),Z2365,Z2365⟩,⟨Z3326,Z7107,Z3326,Z3326⟩⟩,⟨⟨Z576,Z4638,Z576,Z576⟩,⟨Z1553,Z5651,Z1553,Z1553⟩,⟨(R Z2670 u20 20),(R Z6555 u110 110),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3585,(R Z7248 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z748 79),Z4849,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 Z1846 108),(R Z5771 u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2912,(R Z6763 u82 82),Z2912,Z2912⟩,⟨Z3747,Z7644,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,Z7704,(R u65 Z27 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4874 u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1894,(R Z5804 u102 102),Z1894,Z1894⟩,⟨Z2979,Z6830,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z225 65),(R Z4086 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1260 u26 26),Z5092,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2155,Z6066,Z2155,Z2155⟩,⟨(R u54 Z3182 54),Z6981,(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R u65 Z437 65),Z4513,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1438 84),(R (R Z5474 u102 102) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2530 113),Z6290,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3434,(R Z7141 u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z634 15),Z4706,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5692 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6659 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,(R Z7291 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,Z7767,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4913,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u54 Z1944 54),(R Z5840 u106 106),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u63 Z3023 63),Z6882,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z275,(R Z4162 u106 106),Z275,Z275⟩,⟨(R u90 Z1333 90),Z5137,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6110,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u63 Z3234 63),Z7013,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4560,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1493,Z5595,Z1493,Z1493⟩,⟨(R u54 (R u49 Z2547 49) 54),Z6410,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3488,(R Z7179 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z691,Z4750,Z691,Z691⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5722 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u54 (R u22 Z2773 22) 54),Z6719,(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩,⟨Z3680,Z7414,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3976,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u54 (R u22 Z1086 22) 54),Z4991,(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨(R Z2029 u111 111),(R Z5963 u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3082,(R Z6907 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z318 15),Z4340,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1375,(R Z5162 u102 102),Z1375,Z1375⟩,⟨Z2341,(R Z6171 u82 82),Z2341,Z2341⟩,⟨(R u63 Z3265 63),(R Z7050 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4600 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u22 Z1520 22),(R (R Z5618 u102 102) u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2623 113),Z6494,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3543,(R Z7226 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z726 15),Z4812,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1811,(R (R Z5754 u102 102) u106 106),Z1811,Z1811⟩,⟨(R u127 Z2849 127),Z6745,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3721,Z7596,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4026,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1162 88),(R Z5023 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2107,Z6019,Z2107,Z2107⟩,⟨(R u63 Z3126 63),Z6938,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4444 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5451,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2369 u48 48),(R (R Z6218 u82 82) u110 110),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3352,(R Z7114 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R Z588 u44 44),(R Z4654 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5655,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2680 84),Z6567,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3593,(R Z7254 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z754 79),Z4854,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1851 104),Z5780,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2930 49),Z6780,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3765,Z7651,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3793,Z7677,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4860,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1857 104),(R Z5790 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2947 113),Z6790,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4040,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5029 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2133 u106 106),(R Z6034 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3151 127),Z6961,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4466,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u84 Z1425 84),(R Z5457 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6231 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3394,Z7120,Z3394,Z3394⟩⟩,⟨⟨(R u108 Z601 108),(R Z4664 u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1606,Z5667,Z1606,Z1606⟩,⟨(R u84 Z2688 84),(R Z6587 u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3614,(R Z7262 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3848,Z7735,(R u65 Z32 65)⟩,⟨(R u84 Z949 84),(R Z4887 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1920 u102 102),(R Z5814 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2991 u26 26),Z6842,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),Z4130,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1268 90),Z5115,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2212 u44 44),Z6079,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3196,Z6991,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z449 65),(R Z4520 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1468,(R Z5481 u106 106),Z1468,Z1468⟩,⟨(R u113 Z2535 113),Z6306,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,Z7151,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z656 79),Z4730,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5709,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u54 Z2755 54),(R Z6691 u110 110),(R u54 Z2755 54),(R u54 Z2755 54)⟩,⟨Z3647,Z7298,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R Z7793 u110 110),(R u65 Z66 65)⟩,⟨Z1038,Z4956,Z1038,Z1038⟩,⟨(R Z1998 u40 40),(R Z5852 u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3049 127),Z6890,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4178,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5145,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6131,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u63 Z3241 63),(R Z7033 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z496,Z4577,Z496,Z496⟩,⟨Z1499,(R Z5601 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2569 113),Z6438,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3498,(R Z7191 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z696,Z4760,Z696,Z696⟩,⟨Z1770,Z5727,Z1770,Z1770⟩,⟨(R u63 Z2814 63),Z6725,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3688,Z7434,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,Z5004,Z1129,Z1129⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5982,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R Z3096 u44 44),(R Z6914 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),Z4358,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1389,(R Z5175 u106 106),Z1389,Z1389⟩,⟨(R Z2347 u111 111),(R Z6186 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3273 63),Z7067,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4614 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1533 90),(R Z5624 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2635 113),Z6534,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3561,(R Z7235 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z732 15),Z4835,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,(R Z5760 u102 102),Z1818,Z1818⟩,⟨(R u54 Z2860 54),(R Z6753 u82 82),(R u54 Z2860 54),(R u54 Z2860 54)⟩,⟨Z3737,Z7631,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,Z7691,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4866,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5795 u102 102),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u113 Z2956 113),Z6817,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4047,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5039 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2142,Z6043,Z2142,Z2142⟩,⟨(R u127 Z3162 127),Z6971,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,(R Z4478 u102 102),Z406,Z406⟩,⟨(R u84 Z1429 84),Z5465,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2515 49),Z6250,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,Z7128,Z3412,Z3412⟩⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨(R Z1630 u24 24),(R (R Z5673 u102 102) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2694,Z6599,Z2694,Z2694⟩,⟨Z3618,(R Z7269 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R Z7744 u110 110),(R u1 Z37 1)⟩,⟨Z969,Z4902,Z969,Z969⟩,⟨Z1931,(R Z5818 u106 106),Z1931,Z1931⟩,⟨Z3002,Z6850,Z3002,Z3002⟩⟩,⟨⟨Z247,Z4144,Z247,Z247⟩,⟨(R u90 Z1318 90),(R Z5120 u106 106),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2219 108),Z6091,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R (R Z3224 u110 110) u118 118) u128 128),Z6998,(R (R (R Z3224 u110 110) u118 118) u128 128),(R (R (R Z3224 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z459,Z4542,Z459,Z459⟩,⟨Z1478,(R Z5492 u106 106),Z1478,Z1478⟩,⟨(R u113 Z2540 113),Z6326,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R Z7167 u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z660 79),Z4738,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1727,Z5714,Z1727,Z1727⟩,⟨(R u54 (R u22 Z2762 22) 54),Z6706,(R u54 (R u22 Z2762 22) 54),(R u54 (R u22 Z2762 22) 54)⟩,⟨Z3661,Z7352,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R Z7814 u110 110),Z88⟩,⟨(R Z1071 u86 86),Z4965,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2004 104),Z5915,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3057 127),Z6898,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4318,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1349,Z5154,Z1349,Z1349⟩,⟨Z2300,Z6146,Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R Z7041 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4588,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1504,Z5609,Z1504,Z1504⟩,⟨Z2594,Z6455,Z2594,Z2594⟩,⟨Z3506,(R (R Z7198 u82 82) u110 110),Z3506,Z3506⟩⟩,⟨⟨Z705,Z4767,Z705,Z705⟩,⟨Z1787,(R Z5735 u106 106),Z1787,Z1787⟩,⟨Z2829,(R Z6731 u82 82),Z2829,Z2829⟩,⟨Z3703,Z7450,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z146,Z4006,Z146,Z146⟩,⟨(R Z1151 u24 24),(R Z5012 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2083,Z5995,Z2083,Z2083⟩,⟨(R u108 Z3107 108),Z6922,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z346 79),Z4368,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,Z5186,Z1394,Z1394⟩,⟨Z2356,(R Z6195 u82 82),Z2356,Z2356⟩,⟨Z3320,Z7073,Z3320,Z3320⟩⟩,⟨⟨Z565,(R Z4624 u106 106),Z565,Z565⟩,⟨Z1542,(R Z5636 u106 106),Z1542,Z1542⟩,⟨Z2655,Z6546,Z2655,Z2655⟩,⟨Z3578,(R (R Z7244 u82 82) u110 110),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z739 15),Z4839,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1834,Z5767,Z1834,Z1834⟩,⟨(R u88 Z2892 88),(R Z6758 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3742,(R Z7639 u110 110),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,Z7699,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4870 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1879,(R (R Z5800 u102 102) u106 106),Z1879,Z1879⟩,⟨Z2966,(R Z6825 u110 110),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z207 1),Z4064,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1235,Z5056,Z1235,Z1235⟩,⟨Z2146,Z6059,Z2146,Z2146⟩,⟨(R u127 Z3166 127),Z6976,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4502,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5471,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u113 Z2527 113),(R Z6278 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,Z7134,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z630 15),Z4698,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1659,(R Z5679 u102 102),Z1659,Z1659⟩,⟨(R u54 (R u49 Z2707 49) 54),Z6619,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,⟨Z3633,(R Z7282 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,Z7758,(R u1 Z41 1)⟩,⟨(R u84 Z1005 84),Z4910,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u54 Z1941 54),Z5829,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R Z3012 u106 106),Z6873,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z262,(R Z4156 u102 102),Z262,Z262⟩,⟨(R u90 Z1326 90),(R Z5131 u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2235,(R Z6103 u82 82),Z2235,Z2235⟩,⟨(R (R (R Z3229 u110 110) u118 118) u128 128),Z7006,(R (R (R Z3229 u110 110) u118 118) u128 128),(R (R (R Z3229 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z474,(R Z4554 u102 102),Z474,Z474⟩,⟨Z1483,Z5508,Z1483,Z1483⟩,⟨(R u49 Z2544 49),Z6346,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,(R Z7175 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z688,Z4743,Z688,Z688⟩,⟨Z1737,(R (R Z5718 u102 102) u106 106),Z1737,Z1737⟩,⟨(R u54 (R u22 Z2768 22) 54),Z6715,(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩,⟨Z3668,(R Z7394 u110 110),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3895,(R Z7850 u110 110),(R u1 Z104 1)⟩,⟨(R u22 Z1081 22),(R Z4984 u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2010 104),Z5958,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3068,(R Z6904 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z314 15),Z4332,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1364,(R (R Z5158 u102 102) u106 106),Z1364,Z1364⟩,⟨Z2338,Z6159,Z2338,Z2338⟩,⟨(R u127 Z3259 127),(R Z7045 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4594 u102 102) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1514 22),Z5615,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2610 49),Z6482,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3539,(R Z7219 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z4806 u106 106),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1808,Z5751,Z1808,Z1808⟩,⟨(R u127 Z2841 127),Z6739,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3716,Z7588,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z154,Z4018,Z154,Z154⟩,⟨(R u88 Z1158 88),Z5019,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2099,Z6007,Z2099,Z2099⟩,⟨(R Z3119 u128 128),Z6935,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4434 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1413,Z5442,Z1413,Z1413⟩,⟨Z2366,(R Z6203 u82 82),Z2366,Z2366⟩,⟨Z3327,Z7108,Z3327,Z3327⟩⟩,⟨⟨Z579,Z4640,Z579,Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5652,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2671 u20 20),Z6558,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3587,(R Z7249 u82 82),Z3587,Z3587⟩⟩,⟨⟨(R u79 Z749 79),(R Z4850 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1848,(R Z5772 u106 106),Z1848,Z1848⟩,⟨(R u49 Z2920 49),Z6764,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3749,Z7646,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R Z7708 u110 110),(R u65 Z28 65)⟩,⟨Z917,(R Z4875 u102 102),Z917,Z917⟩,⟨Z1896,(R Z5805 u102 102),Z1896,Z1896⟩,⟨(R Z2987 u26 26),(R Z6835 u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4088 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1262 90),(R Z5093 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2156,Z6067,Z2156,Z2156⟩,⟨(R u54 Z3186 54),Z6982,(R u54 Z3186 54),(R u54 Z3186 54)⟩⟩,⟨⟨(R u65 Z440 65),Z4515,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1440 84),(R Z5475 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2531 113),Z6298,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3436,Z7142,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z645 79),Z4708,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5697,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),Z6662,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,Z7294,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,Z7770,(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4918,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z1946 u40 40),(R Z5844 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z3024 63),(R Z6884 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z284,(R Z4164 u106 106),Z284,Z284⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5138,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6119,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u63 Z3235 63),(R Z7023 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4562 u106 106),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1494,Z5597,Z1494,Z1494⟩,⟨(R u54 (R u49 Z2548 49) 54),Z6411,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3489,(R Z7185 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z692,Z4755,Z692,Z692⟩,⟨(R Z1761 u102 102),(R Z5723 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u54 Z2774 54),Z6720,(R u54 Z2774 54),(R u54 Z2774 54)⟩,⟨Z3682,Z7422,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3978,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u54 (R u22 Z1094 22) 54),(R Z4993 u102 102),(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z5966,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨Z3086,(R Z6908 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z320 15),(R Z4342 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1377,(R Z5163 u102 102),Z1377,Z1377⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6174 u82 82),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3266 63),(R Z7052 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4602 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1527 90),(R Z5619 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2624 113),Z6495,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3553,(R Z7227 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z727 15),Z4827,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1812,(R Z5755 u102 102),Z1812,Z1812⟩,⟨(R u127 Z2850 127),Z6747,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3722,Z7602,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z163,Z4028,Z163,Z163⟩,⟨(R u88 Z1165 88),(R Z5024 u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2108,Z6026,Z2108,Z2108⟩,⟨(R u63 Z3127 63),Z6940,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4448,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1421 90),Z5453,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2370 u48 48),(R (R Z6219 u82 82) u110 110),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3357,Z7115,Z3357,Z3357⟩⟩,⟨⟨(R Z590 u44 44),(R Z4656 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5656 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2681,Z6570,Z2681,Z2681⟩,⟨Z3594,(R Z7256 u82 82),Z3594,Z3594⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z4856,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u108 Z1852 108),Z5786,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2932 49),Z6781,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3767,Z7654,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R Z7684 u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),(R Z4861 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 Z1858 108),(R Z5791 u102 102),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2952 113),Z6808,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4044,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5030,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2134 u106 106),(R Z6035 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3152 127),Z6965,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4468,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1426,Z5459,Z1426,Z1426⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6235,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R Z7124 u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u108 Z606 108),(R Z4668 u106 106),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1627 u24 24),Z5669,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u84 Z2691 84),Z6590,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3615,(R Z7264 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3849,(R Z7737 u110 110),(R u65 Z34 65)⟩,⟨(R u84 Z950 84),(R Z4888 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1922 u102 102),(R Z5815 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2992,(R Z6844 u110 110),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z238 65),Z4132,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,Z5116,Z1287,Z1287⟩,⟨(R Z2214 u44 44),(R Z6086 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u54 Z3197 54),Z6992,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u65 Z450 65),Z4522,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1469,(R Z5488 u106 106),Z1469,Z1469⟩,⟨(R u113 Z2536 113),Z6310,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3454,(R Z7159 u110 110),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z657 79),Z4732,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,(R Z5710 u106 106),Z1712,Z1712⟩,⟨(R u54 Z2756 54),(R Z6697 u110 110),(R u54 Z2756 54),(R u54 Z2756 54)⟩,⟨Z3649,Z7343,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,Z7795,(R u65 Z68 65)⟩,⟨Z1063,(R Z4957 u102 102),Z1063,Z1063⟩,⟨(R Z1999 u40 40),Z5872,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3050 127),Z6891,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4184,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1341,Z5146,Z1341,Z1341⟩,⟨(R u108 Z2288 108),Z6134,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3242 63),Z7035,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4579,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1500,Z5605,Z1500,Z1500⟩,⟨(R u113 Z2570 113),Z6439,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3500,(R Z7192 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z697,(R Z4761 u106 106),Z697,Z697⟩,⟨Z1773,Z5730,Z1773,Z1773⟩,⟨(R u63 Z2815 63),(R Z6727 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3697,Z7435,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,(R Z5005 u106 106),Z1141,Z1141⟩,⟨(R u112 (R u104 Z2074 104) 112),Z5990,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R Z3097 u44 44),(R Z6916 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),Z4360,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1390,(R Z5176 u106 106),Z1390,Z1390⟩,⟨Z2353,(R Z6190 u82 82),Z2353,Z2353⟩,⟨Z3317,Z7070,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z556 79),(R Z4616 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1536,(R Z5625 u106 106),Z1536,Z1536⟩,⟨(R u113 Z2636 113),Z6535,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3572,(R Z7238 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z734 15),Z4836,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1821,(R Z5761 u106 106),Z1821,Z1821⟩,⟨(R u54 Z2870 54),(R Z6754 u82 82),(R u54 Z2870 54),(R u54 Z2870 54)⟩,⟨Z3738,Z7633,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7693 u110 110),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4867,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R (R Z5796 u102 102) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2958 113),Z6819,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z189,Z4048,Z189,Z189⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5040 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2143,Z6050,Z2143,Z2143⟩,⟨(R u127 Z3163 127),Z6972,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4480 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5466 u106 106),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u49 Z2524 49),Z6254,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,Z7129,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z619 15),Z4684,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1631 u24 24),(R Z5675 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2700,Z6607,Z2700,Z2700⟩,⟨Z3619,(R Z7271 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,Z7745,(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4903,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u54 Z1932 54),(R Z5820 u106 106),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u90 Z3004 90),(R Z6852 u110 110),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u22 Z250 22),Z4146,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u90 Z1320 90),Z5124,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2223 108),Z6098,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3225 u118 118) u128 128),Z7001,(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨Z463,Z4544,Z463,Z463⟩,⟨Z1479,(R Z5493 u106 106),Z1479,Z1479⟩,⟨Z2541,Z6327,Z2541,Z2541⟩,⟨Z3460,(R Z7169 u110 110),Z3460,Z3460⟩⟩,⟨⟨Z669,Z4740,Z669,Z669⟩,⟨Z1734,Z5715,Z1734,Z1734⟩,⟨(R u54 (R u22 Z2763 22) 54),Z6707,(R u54 (R u22 Z2763 22) 54),(R u54 (R u22 Z2763 22) 54)⟩,⟨Z3663,Z7356,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R Z7837 u110 110),(R u1 Z89 1)⟩,⟨(R Z1072 u86 86),Z4981,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2006 104),Z5943,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3061 127),Z6900,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4320,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1355,Z5155,Z1355,Z1355⟩,⟨Z2303,Z6147,Z2303,Z2303⟩,⟨(R u127 Z3254 127),(R Z7042 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,(R Z4590 u102 102),Z512,Z512⟩,⟨(R u22 Z1508 22),(R Z5610 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2595 49),Z6458,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3527,(R Z7199 u82 82),Z3527,Z3527⟩⟩,⟨⟨Z714,Z4802,Z714,Z714⟩,⟨Z1788,(R Z5736 u106 106),Z1788,Z1788⟩,⟨(R u127 Z2834 127),Z6736,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3704,Z7455,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z148,Z4012,Z148,Z148⟩,⟨(R Z1153 u24 24),Z5013,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,Z5998,Z2084,Z2084⟩,⟨(R u108 Z3111 108),Z6923,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z349,Z4424,Z349,Z349⟩,⟨Z1400,Z5191,Z1400,Z1400⟩,⟨Z2357,(R Z6198 u82 82),Z2357,Z2357⟩,⟨Z3324,Z7081,Z3324,Z3324⟩⟩,⟨⟨Z567,Z4628,Z567,Z567⟩,⟨(R u90 Z1545 90),(R Z5637 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2664,Z6547,Z2664,Z2664⟩,⟨Z3581,(R Z7245 u82 82),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z741 15),Z4846,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5768 u106 106),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6760 u82 82) u110 110),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3745,Z7642,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R Z7701 u110 110),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4871 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1892,(R (R Z5801 u102 102) u106 106),Z1892,Z1892⟩,⟨Z2968,Z6826,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z213 1),Z4076,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1257 u26 26),Z5089,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2153,Z6062,Z2153,Z2153⟩,⟨Z3175,(R Z6978 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),Z4504,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5472,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2528 113),(R Z6279 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3432,Z7136,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z631 15),Z4700,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5690 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z6627,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,(R (R Z7287 u82 82) u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R Z7763 u110 110),(R u1 Z42 1)⟩,⟨(R u84 Z1006 84),Z4911,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1942,Z5831,Z1942,Z1942⟩,⟨Z3018,(R Z6878 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u22 Z263 22),Z4158,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u90 Z1327 90),Z5135,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2241 u111 111),Z6106,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3232 63),Z7008,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4555 u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1490,Z5588,Z1490,Z1490⟩,⟨(R u49 Z2545 49),Z6347,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,(R Z7177 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z689,Z4748,Z689,Z689⟩,⟨Z1754,(R Z5719 u102 102),Z1754,Z1754⟩,⟨(R u54 (R u22 Z2769 22) 54),Z6716,(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩,⟨Z3670,Z7411,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3934,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u54 (R u22 Z1083 22) 54),Z4988,(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨(R u104 Z2013 104),Z5959,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3071,(R Z6905 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z315 15),(R Z4334 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1366,(R Z5159 u102 102),Z1366,Z1366⟩,⟨Z2339,Z6166,Z2339,Z2339⟩,⟨(R u127 Z3261 127),(R Z7047 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4596 u102 102) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1515 22),Z5616,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2621 113),Z6483,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3540,(R (R Z7223 u82 82) u110 110),Z3540,Z3540⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4807,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1809,Z5752,Z1809,Z1809⟩,⟨(R u127 Z2846 127),Z6742,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3718,Z7591,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z156,Z4020,Z156,Z156⟩,⟨(R u88 Z1159 88),(R Z5021 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2104,(R Z6015 u110 110),Z2104,Z2104⟩,⟨Z3124,Z6936,Z3124,Z3124⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4436 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5445 u102 102),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2367,(R Z6210 u82 82),Z2367,Z2367⟩,⟨Z3328,Z7109,Z3328,Z3328⟩⟩,⟨⟨Z582,Z4644,Z582,Z582⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5653,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2672 u20 20),Z6559,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3589,(R Z7251 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z751 79),Z4851,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5773 u106 106),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u49 Z2921 49),Z6769,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3756,(R Z7648 u110 110),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3832,(R Z7719 u110 110),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),Z4877,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R Z5806 u102 102),Z1897,Z1897⟩,⟨(R Z2988 u26 26),Z6836,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),Z4092,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1264 90),(R Z5095 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2159 u44 44),Z6070,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u54 Z3188 54),Z6986,(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4517 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,(R Z5478 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z6299,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,Z7144,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z646 79),Z4724,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5700,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),Z6663,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,Z7295,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R Z7783 u110 110),(R u65 Z62 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4919,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1977,(R Z5846 u106 106),Z1977,Z1977⟩,⟨(R u63 Z3025 63),Z6885,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4168,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5139 u102 102),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u108 Z2276 108),Z6122,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u63 Z3237 63),Z7024,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z486,(R Z4564 u106 106),Z486,Z486⟩,⟨Z1495,Z5598,Z1495,Z1495⟩,⟨(R u49 Z2549 49),Z6414,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,(R Z7187 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z693,Z4757,Z693,Z693⟩,⟨(R Z1762 u106 106),(R Z5724 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2806,Z6721,Z2806,Z2806⟩,⟨Z3683,Z7423,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3980,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u54 (R u22 Z1095 22) 54),Z5001,(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨(R u104 Z2062 104),Z5967,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z3092 u44 44),(R Z6909 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4344 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1382,(R Z5164 u102 102),Z1382,Z1382⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6175 u82 82),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3268 63),Z7057,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4604 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1529,(R Z5620 u102 102),Z1529,Z1529⟩,⟨(R u113 Z2632 113),Z6499,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,(R Z7228 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z728 15),Z4828,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1813,(R Z5756 u102 102),Z1813,Z1813⟩,⟨(R u127 Z2852 127),(R Z6748 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3724,Z7604,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4030,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1167,(R Z5026 u102 102),Z1167,Z1167⟩,⟨Z2109,Z6027,Z2109,Z2109⟩,⟨(R u63 Z3128 63),(R Z6942 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 Z383 104),Z4452,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5454,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R Z2371 u48 48),(R Z6222 u82 82),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3359,Z7117,Z3359,Z3359⟩⟩,⟨⟨Z593,(R Z4661 u106 106),Z593,Z593⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5660,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2682 84),Z6577,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3595,(R Z7257 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z759 15),Z4857,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z1853 108),Z5787,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2940 113),Z6782,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3771,Z7657,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3799,Z7688,(R u1 Z18 1)⟩,⟨(R u15 Z766 15),Z4863,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 Z1859 108),(R Z5793 u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2953 113),Z6809,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u84 Z184 84),Z4045,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5034,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2135,Z6038,Z2135,Z2135⟩,⟨(R u127 Z3153 127),Z6968,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4470,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1427,Z5463,Z1427,Z1427⟩,⟨(R u49 Z2509 49),Z6242,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,Z7125,Z3397,Z3397⟩⟩,⟨⟨(R u108 Z611 108),(R Z4670 u106 106),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1628 u24 24),Z5670,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2692 84),Z6591,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3616,(R Z7266 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7738,Z35⟩,⟨(R u84 Z951 84),Z4889,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1929,(R Z5816 u102 102),Z1929,Z1929⟩,⟨(R u90 Z2995 90),Z6847,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z239 65),Z4140,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1315 90),Z5117,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2217 108),(R Z6087 u110 110),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3200,Z6993,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z452 65),(R Z4526 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R Z5489 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2537 113),Z6311,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,Z7160,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z658 79),Z4733,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1723,Z5711,Z1723,Z1723⟩,⟨(R u54 (R u22 Z2757 22) 54),(R Z6698 u110 110),(R u54 (R u22 Z2757 22) 54),(R u54 (R u22 Z2757 22) 54)⟩,⟨Z3651,Z7345,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R Z7804 u110 110),(R u65 Z70 65)⟩,⟨Z1064,Z4958,Z1064,Z1064⟩,⟨(R Z2001 u40 40),Z5879,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3051 127),Z6895,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4186,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1343,(R Z5148 u102 102),Z1343,Z1343⟩,⟨(R u108 (R Z2292 u106 106) 108),Z6135,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R u63 Z3244 63),(R Z7037 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4580,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u22 Z1502 22),Z5607,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2575 113),Z6451,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3503,(R Z7193 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z702,Z4765,Z702,Z702⟩,⟨Z1774,Z5731,Z1774,Z1774⟩,⟨(R u63 Z2820 63),Z6728,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3699,Z7441,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z139,Z4002,Z139,Z139⟩,⟨Z1148,Z5009,Z1148,Z1148⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5991,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u108 Z3100 108),Z6917,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4362,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,(R Z5177 u106 106),Z1392,Z1392⟩,⟨Z2354,(R Z6191 u82 82),Z2354,Z2354⟩,⟨Z3318,Z7071,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z557 79),(R Z4618 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1538 90),Z5630,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2645,Z6538,Z2645,Z2645⟩,⟨Z3574,(R Z7239 u82 82),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z735 15),Z4837,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1822,Z5762,Z1822,Z1822⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6755 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3739,Z7635,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,Z7694,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4868 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,(R (R Z5797 u102 102) u106 106),Z1873,Z1873⟩,⟨Z2961,Z6820,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z201 1),Z4052,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5054,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2144,Z6054,Z2144,Z2144⟩,⟨(R u127 Z3164 127),Z6973,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4484,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1432 90),Z5468,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2525 113),Z6255,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,Z7131,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z621 15),Z4688,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1643 88),(R Z5677 u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u54 (R u49 Z2701 49) 54),(R Z6615 u110 110),(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,⟨Z3620,(R (R Z7279 u82 82) u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R Z7755 u110 110),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4908,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1933,(R Z5822 u106 106),Z1933,Z1933⟩,⟨(R u90 Z3006 90),Z6855,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z256,Z4152,Z256,Z256⟩,⟨(R u90 Z1321 90),Z5125,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2224 108),Z6099,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3226 u110 110) u128 128),Z7003,(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨Z466,Z4550,Z466,Z466⟩,⟨Z1481,Z5502,Z1481,Z1481⟩,⟨(R u54 (R u49 Z2542 49) 54),(R Z6334 u110 110),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3462,Z7171,Z3462,Z3462⟩⟩,⟨⟨Z671,Z4741,Z671,Z671⟩,⟨Z1735,Z5716,Z1735,Z1735⟩,⟨(R u54 (R u22 Z2766 22) 54),Z6713,(R u54 (R u22 Z2766 22) 54),(R u54 (R u22 Z2766 22) 54)⟩,⟨Z3665,Z7361,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R Z7839 u110 110),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),(R Z4982 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2007 104),Z5954,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3062 127),(R Z6901 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4322,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1356,Z5156,Z1356,Z1356⟩,⟨Z2318,(R Z6154 u110 110),Z2318,Z2318⟩,⟨(R u127 Z3256 127),(R Z7043 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4592 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u22 Z1509 22),Z5611,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2597 49),Z6459,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,(R Z7201 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R Z718 u80 80),Z4803,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1789,(R Z5737 u106 106),Z1789,Z1789⟩,⟨(R u127 Z2837 127),Z6737,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3706,Z7458,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z150,(R Z4014 u102 102),Z150,Z150⟩,⟨(R Z1154 u24 24),Z5015,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2086,Z5999,Z2086,Z2086⟩,⟨(R u108 Z3113 108),Z6933,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z353,Z4426,Z353,Z353⟩,⟨Z1401,(R Z5434 u102 102),Z1401,Z1401⟩,⟨Z2358,(R Z6199 u82 82),Z2358,Z2358⟩,⟨Z3325,Z7106,Z3325,Z3325⟩⟩,⟨⟨Z573,Z4632,Z573,Z573⟩,⟨(R Z1550 u86 86),Z5650,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2669 u20 20),(R Z6554 u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3582,(R Z7247 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z747 79),Z4848,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1845 104),(R Z5769 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6761 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3746,Z7643,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,Z7702,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4873 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1893,(R Z5802 u102 102),Z1893,Z1893⟩,⟨Z2977,Z6829,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z221 65),Z4084,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1259 u26 26),Z5091,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2154,Z6063,Z2154,Z2154⟩,⟨Z3177,Z6979,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z434 65),Z4510,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1437 84),(R Z5473 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u113 Z2529 113),Z6283,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3433,Z7139,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z632 15),Z4704,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5691 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6658 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,(R (R Z7289 u82 82) u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R Z7765 u110 110),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4912 u102 102),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u54 Z1943 54),Z5837,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u63 Z3019 63),(R Z6880 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u22 Z267 22),Z4160,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u90 Z1330 90),Z5136,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u112 (R u108 Z2273 108) 112),Z6107,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨(R u63 Z3233 63),(R Z7012 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4556 u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1491,(R Z5591 u106 106),Z1491,Z1491⟩,⟨(R u54 (R u49 Z2546 49) 54),Z6402,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3467,(R Z7178 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z690,Z4749,Z690,Z690⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5720 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u54 (R u22 Z2771 22) 54),Z6718,(R u54 (R u22 Z2771 22) 54),(R u54 (R u22 Z2771 22) 54)⟩,⟨Z3671,Z7413,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3974,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u54 (R u22 Z1085 22) 54),Z4990,(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨Z2015,(R Z5962 u82 82),Z2015,Z2015⟩,⟨Z3073,(R Z6906 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z317 15),(R Z4336 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1370,(R Z5160 u102 102),Z1370,Z1370⟩,⟨Z2340,(R Z6170 u82 82),Z2340,Z2340⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R Z7049 u82 82) u110 110),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4598 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1516,(R Z5617 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2622 113),Z6490,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3542,(R Z7224 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4810,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1810,(R Z5753 u102 102),Z1810,Z1810⟩,⟨(R u127 Z2847 127),(R Z6744 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3719,Z7594,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z159,(R Z4024 u106 106),Z159,Z159⟩,⟨(R u88 Z1161 88),(R (R Z5022 u102 102) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2105,Z6018,Z2105,Z2105⟩,⟨(R u63 Z3125 63),Z6937,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4440,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5447 u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2368,(R Z6211 u82 82),Z2368,Z2368⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩,⟨⟨(R Z587 u44 44),Z4648,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5654 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2673 u20 20),Z6566,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3591,(R (R Z7253 u82 82) u110 110),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z752 79),(R Z4852 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1850 104),Z5776,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2927 49),Z6773,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3763,Z7649,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3842,(R Z7727 u110 110),(R u65 Z30 65)⟩,⟨(R Z941 u20 20),Z4882,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1918 u102 102),(R Z5809 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2989 u26 26),Z6838,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),Z4118,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1265 90),Z5099,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2189,Z6071,Z2189,Z2189⟩,⟨(R u54 Z3194 54),(R Z6988 u110 110),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4518 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,(R Z5479 u102 102),Z1452,Z1452⟩,⟨(R u113 Z2533 113),Z6302,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3439,Z7146,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z647 79),Z4726,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5706,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),Z6670,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3644,Z7296,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7784,(R u65 Z63 65)⟩,⟨Z1023,Z4920,Z1023,Z1023⟩,⟨Z1989,(R Z5850 u106 106),Z1989,Z1989⟩,⟨(R u63 Z3037 63),Z6886,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4170,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5140,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6126,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨(R u63 Z3238 63),Z7026,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4568,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1496,(R Z5599 u102 102),Z1496,Z1496⟩,⟨(R u49 Z2550 49),Z6415,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R Z7189 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z694,Z4758,Z694,Z694⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5725 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u63 Z2808 63),Z6722,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3684,Z7424,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u54 (R u22 Z1096 22) 54),Z5002,(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5970,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R Z3094 u44 44),(R Z6911 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),Z4348,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1387,Z5166,Z1387,Z1387⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6182 u82 82),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u63 Z3269 63),Z7058,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4610 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1530,(R Z5622 u102 102),Z1530,Z1530⟩,⟨(R u113 Z2633 113),Z6510,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3559,(R Z7229 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z730 15),(R Z4829 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1814,(R Z5758 u102 102),Z1814,Z1814⟩,⟨Z2855,(R Z6749 u82 82),Z2855,Z2855⟩,⟨Z3733,Z7611,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4032,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1168,(R Z5027 u102 102),Z1168,Z1168⟩,⟨(R Z2130 u106 106),Z6030,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3139 63),Z6943,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4458,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1423 90),(R Z5455 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2372 u48 48),(R Z6223 u82 82),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3392,Z7118,Z3392,Z3392⟩⟩,⟨⟨(R u108 Z595 108),(R Z4662 u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5661,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2686 84),Z6578,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3596,(R Z7259 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z760 15),Z4858,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5788,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u113 Z2943 113),Z6783,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3773,(R Z7663 u110 110),Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30020 ok30020)
