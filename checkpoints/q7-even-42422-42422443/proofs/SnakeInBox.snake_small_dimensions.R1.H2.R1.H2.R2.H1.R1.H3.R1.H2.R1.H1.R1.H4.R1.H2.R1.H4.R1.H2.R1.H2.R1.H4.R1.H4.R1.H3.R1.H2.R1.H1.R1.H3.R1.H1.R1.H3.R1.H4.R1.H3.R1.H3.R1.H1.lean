import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s34192 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 7305793462074738245692) (lf 57349)) (node (lf 1384489) (lf 119852807815184) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 1080981565829988424) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846250187) (lf 8117450179329202356244) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 878304193193394216) (lf 115462277578826) (lf 5033517067)) (node (lf 33538393350181) (lf 9297996768450533867548) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 860288695306485802) (lf 62128917192777) (lf 62128917192777)) (node (lf 13872528070710259417144) (lf 7453367401470543560740) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691175943) (lf 1080971125167358006) (lf 3691175943) (lf 3691175943)) (node (lf 1387141674337452052) (lf 963862685677174824) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1794139) (lf 14966997074) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 990885382684278826) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 1117024662070427760) (lf 270363) (lf 270363)) (node (lf 4094124061) (lf 837765193034842158) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 7453313342881852227592) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 13959299120) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3539325) (lf 936852083834486844) (lf 1597587)) (node (lf 57727112224777) (lf 1117010363385823248) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053955576127045770) (lf 9298239993616737894484) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 1044916484659019796) (lf 16040943823) (lf 16040943823))) (node (node (lf 94568470102148) (lf 783720904101576748) (lf 1044956067077619804) (lf 94568470102148)) (node (lf 11142328842871013425166) (lf 9298275991627431346204) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 102158438020456222074355730) (lf 778288) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615675) (lf 8560226089090658467876) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237129) (lf 113260637044808) (lf 1237129) (lf 1237129)) (node (lf 135801968418983) (lf 7822203208151649861676) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 7674512142180183867400) (lf 6510321755) (lf 6510321755)) (node (lf 17249050873) (lf 107763548586026) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 92363808899088) (lf 1237135) (lf 1237135)) (node (lf 138551150198956) (lf 7896161322331974303790) (lf 138551150198956) (lf 138551150198956)) (node (lf 15638241477) (lf 8117450172732132589576) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 8560172053591711318066) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 107214597963792) (lf 111063828348996) (lf 11074183301)) (node (lf 828755251310133384) (lf 8043537106642709839900) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465358) (lf 1004413776705437704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419314385) (lf 7674611236765148987428) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10035244966473436872712) (lf 1135001675037114412) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 62125695688721) (lf 7895990182247599030312) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995624981) (lf 14966784056) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926889492541) (lf 990883183661023270) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6107144219) (lf 113260637192270) (lf 6107144219) (lf 6107144219)) (node (lf 12416639145) (lf 8855274919476792344620) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556701) (lf 747672308155727880) (lf 68725718556701) (lf 68725718556701)) (node (lf 3375377) (lf 945857082320945200) (lf 3375377) (lf 3375377))) (node (node (lf 352291) (lf 981879282806915088) (lf 352291) (lf 352291)) (node (lf 565315) (lf 837769592691966006) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 115457848393736) (lf 16577781927) (lf 16577781927)) (node (lf 3162451) (lf 8560136028093227171896) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7305658333200028598407) (lf 136352529055760) (lf 7748569368537659473990) (lf 7305658333200028598407)) (node (lf 129204227498123) (lf 9297933718055750565916) (lf 129204227498123) (lf 129204227498123)) (node (lf 5436465225) (lf 1004423673115541524) (lf 5436465225) (lf 5436465225)) (node (lf 8121147479) (lf 6936804524210208047140) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 1080959579020197934) (lf 14161240211) (lf 14161240211)) (node (lf 837769598262853778) (lf 9150422822457658785832) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 47834326425623) (lf 108864469827654) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056887) (lf 103365233573926) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280084) (lf 1080981569252753494) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 9298113870836938735660) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 846751500763267080) (lf 1827031) (lf 1827031)) (node (lf 3162407) (lf 990899676335603760) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 100060390408208) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 954865382027067450) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 7231889370199221420052) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440993) (lf 7674755362948341383224) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 8560172059089269456956) (lf 1106053)) (node (lf 57727112241189) (lf 138546787188752) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 136347495694408) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389533805) (lf 8560181044298291658772) (lf 8389533805) (lf 8389533805))) (node (node (lf 1663115) (lf 954870334661230632) (lf 13556875338) (lf 1663115)) (node (lf 11068316686594672508964) (lf 1116978477548503068) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16107839694) (lf 11409285162) (lf 16107839694) (lf 16107839694)) (node (lf 1693423836756508728) (lf 8560172045895129923620) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 1237127) (lf 107214866546746) (lf 1237127) (lf 1237127)) (node (lf 30239992635415) (lf 9150566937645734903848) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 14967079004) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445859000902036996286) (lf 7231952432688632627242) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 774704900767711248) (lf 221199) (lf 221199)) (node (lf 499741) (lf 9150422825756193669166) (lf 499741) (lf 499741)) (node (lf 1925315) (lf 828737105475076104) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 14764703792) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 990895279363031100) (lf 2483101701)) (node (lf 57728185999369) (lf 131948912312336) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241787979) (lf 1135039055815114848) (lf 6241787979) (lf 6241787979)) (node (lf 16040714415) (lf 6789149506826970382372) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973575) (lf 837764099630121004) (lf 1140973575) (lf 1140973575)) (node (lf 131403384938639) (lf 774711499716657192) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410819158163) (lf 1044940128856637490) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980599019) (lf 115459727441956) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319061) (lf 119859854393416) (lf 1319061) (lf 1319061)) (node (lf 9076653869361651826838) (lf 9150368781461153497132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 6125057697579801018376) (lf 51133398294557) (lf 51133398294557)) (node (lf 3162371) (lf 936842188229836842) (lf 3162371) (lf 3162371))) (node (node (lf 1826959) (lf 981877083783626768) (lf 1826959) (lf 1826959)) (node (lf 1564859) (lf 9298113871936450363438) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 7674737322161552801800) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 111062620389426) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 13086818320) (lf 936856481880997956) (lf 2617319431)) (node (lf 1044936279962468488) (lf 9297915703657241051164) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912858300559) (lf 105012488142856) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541456) (lf 828752495148138532) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 82209907429036952849072136) (lf 878304193596047406) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 62125695672337) (lf 9150368779262130241576) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531274456545771540) (lf 14966816828) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 114852675792889672121417788) (lf 97867675353126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 1117005970372755534) (lf 12550643867) (lf 12550643867)) (node (lf 136351858475176) (lf 963864884029227052) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766813) (lf 7305658325498614562824) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293463) (lf 12348489776) (lf 3293463) (lf 3293463))) (node (node (lf 1400995) (lf 1135001672419213328) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1116992771199664182) (lf 1614019) (lf 1614019)) (node (lf 66527500755017) (lf 127552476479496) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359063) (lf 7453367412465659838520) (lf 3359063) (lf 3359063)))) (node (node (node (lf 22541129293829) (lf 107212853280796) (lf 114362497499206) (lf 22541129293829)) (node (lf 6862972516324592599178) (lf 783712103512260636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412361) (lf 860285396368900132) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130803) (lf 7674674287159932289060) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946329107) (lf 1116988373153112110) (lf 1946329107) (lf 1946329107)) (node (lf 8929061901273685835922) (lf 981877083783888936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248573974) (lf 1004417079669555274) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 974959) (lf 7674755353052736733222) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 119857706958938) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001260109995) (lf 1080958476085887020) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600452128) (lf 936823494652854280) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424553) (lf 909835981346619440) (lf 3424553) (lf 3424553))) (node (node (lf 88859811120682653817520134) (lf 100062001020944) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1135009369001033786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063144) (lf 891794094777827348) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539297) (lf 111063023042616) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 8117459208518689669180) (lf 1597573)) (node (lf 31338833174537) (lf 1117005965339246608) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 954876377143345230) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 909808495837659156) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 92369916264488) (lf 990906274479308880) (lf 13624369291)) (node (lf 12684992683) (lf 9298113862040845713436) (lf 12684992683) (lf 12684992683)) (node (lf 16107839694) (lf 111063492804656) (lf 16107839694) (lf 16107839694)) (node (lf 17249018089) (lf 8560181053094384680996) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429642899) (lf 963877535123947578) (lf 14429642899) (lf 14429642899)) (node (lf 11437512781245968695318) (lf 1134999473396383784) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 120410684874907) (lf 15571083368) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067553) (lf 7231970447087142141994) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 927827290380009488) (lf 1319063) (lf 1319063)) (node (lf 8389107741) (lf 963865983540854830) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 7674692286165279014920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 7305739413381651562546) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 107212852920336) (lf 12617351228) (lf 4630814725)) (node (lf 128104447402149) (lf 1135039055815114768) (lf 128104447402149) (lf 128104447402149)) (node (lf 7315628107) (lf 1004384089891045384) (lf 7315628107) (lf 7315628107)) (node (lf 62129722695761) (lf 8117315080136474017828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222795) (lf 94568939520044) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664227982) (lf 8043555127638289121320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361344659) (lf 860290895269298232) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315707) (lf 1044925280752042020) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416458889) (lf 131952334995528) (lf 12416458889) (lf 12416458889)) (node (lf 3825655849) (lf 7896026213243641315372) (lf 3825655849) (lf 3825655849)) (node (lf 6510321749) (lf 6936714436824497684488) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 11409391658) (lf 3285391) (lf 3285391))) (node (node (lf 270365) (lf 1134999473395925008) (lf 270365) (lf 270365)) (node (lf 3825606689) (lf 8855419035764380090414) (lf 3825606689) (lf 3825606689)) (node (lf 6912794663) (lf 108860778528776) (lf 6912794663) (lf 6912794663)) (node (lf 3457353) (lf 120958225186866) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 117658683621392) (lf 115461874925636) (lf 10134560903)) (node (lf 90068884532267570048622626) (lf 774704902646890524) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405532717199) (lf 14966390792) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 936838887815643172) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570224147) (lf 954870335063883822) (lf 5570224147) (lf 5570224147)) (node (lf 7583703057) (lf 7822239234749645635624) (lf 7583703057) (lf 7583703057)) (node (lf 121510330785989) (lf 1044942878508122180) (lf 121510330785989) (lf 121510330785989)) (node (lf 141304224522429) (lf 7674674288259443916838) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627467) (lf 116554675683363) (lf 12550627467) (lf 12550627467)) (node (lf 33539064422427) (lf 1135001672419442732) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135028616763703452) (lf 91268592222216) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3522845) (lf 936852081955274800) (lf 3522845) (lf 3522845))) (node (node (lf 95119098552453) (lf 927837185984806928) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 9150539923744552026166) (lf 1613893) (lf 1613893)) (node (lf 62129453998121) (lf 7305649324896429572116) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490135) (lf 8560172056890246201400) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205152082650513412) (lf 107212853477404) (lf 1044943972449714246) (lf 9740205152082650513412)) (node (lf 8633913991695749628042) (lf 7600878299267658596380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412305) (lf 12819136548) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880279) (lf 7231970443788607258660) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 878304194132918326) (lf 10537312403) (lf 10537312403)) (node (lf 4094058533) (lf 1134999473396187176) (lf 4094058533) (lf 4094058533)) (node (lf 14430036119) (lf 13556768842) (lf 14430036119) (lf 14430036119)) (node (lf 2105583) (lf 120957419880486) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 1135026965952036954) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227824150620029082) (lf 9298239971626505338924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 74774038839304) (lf 942183) (lf 942183)) (node (lf 3309867) (lf 108858899480624) (lf 3309867) (lf 3309867))) (node (node (lf 100616656707719) (lf 102259413696528) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575865442498) (lf 113256140750920) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621449384) (lf 97866467393556) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3342691) (lf 114361557975096) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 8117477222917199183932) (lf 1597575)) (node (lf 26940786647049) (lf 1080980466318344208) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314800843) (lf 8855419056655101018196) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 114359142055956) (lf 16175194347) (lf 16175194347))) (node (node (lf 94568470102148) (lf 1080971124227833896) (lf 13959528528) (lf 94568470102148)) (node (lf 26941189349415) (lf 1080949679992864796) (lf 26941189349415) (lf 26941189349415)) (node (lf 63227757764691) (lf 120959097602096) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153058410315186360) (lf 8117477209723059650596) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10134659209) (lf 1080966176089964602) (lf 10134659209) (lf 10134659209)) (node (lf 135802102669491) (lf 6715398563727063498796) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 6051198663690790535176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056889) (lf 846770195682263082) (lf 1056889) (lf 1056889))) (node (node (lf 1269911) (lf 1134992876326060048) (lf 1269911) (lf 1269911)) (node (lf 139100906021037) (lf 1135002771931070510) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047258149) (lf 103363220307976) (lf 7047258149) (lf 7047258149)) (node (lf 3506497) (lf 7674692309255023198258) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 107213926793232) (lf 891820485607211076) (lf 13221568645)) (node (lf 101716168319113) (lf 6715371533333206204444) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315628101) (lf 882810539452432392) (lf 7315628101) (lf 7315628101)) (node (lf 111225898279995991999184976) (lf 765702099828031524) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892968591) (lf 1080958476085649452) (lf 13892968591) (lf 13892968591)) (node (lf 3288719401) (lf 9297933724652820332584) (lf 3288719401) (lf 3288719401)) (node (lf 8929206032956583854226) (lf 990896933730746424) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298289549712696230074) (lf 846767993437683750) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828750302433935496) (lf 138551552344136) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 466985) (lf 9150404810258172526636) (lf 466985) (lf 466985)) (node (lf 6510321693) (lf 8117306057544056471560) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 882806686598234160) (lf 3178761) (lf 3178761))) (node (node (lf 794657) (lf 94562832187408) (lf 794657) (lf 794657)) (node (lf 1441222253529727008) (lf 1135002771931267118) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 15638257831) (lf 8117504215927661133832) (lf 15638257831) (lf 15638257831)) (node (lf 3359055) (lf 7305757431078695960632) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 13087014928) (lf 127556503011396) (lf 13355835527)) (node (lf 96218878664843) (lf 8043555121041219354652) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297806) (lf 1004406080929234964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 11006246948) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 95663954444323) (lf 14161191059) (lf 14161191059)) (node (lf 102816619585683) (lf 837761894499958824) (lf 102816619585683) (lf 102816619585683)) (node (lf 14295802005) (lf 13154115652) (lf 14295802005) (lf 14295802005)) (node (lf 1153060609606779068) (lf 7231970444888118886438) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1286173) (lf 1117009268907638868) (lf 1286173) (lf 1286173)) (node (lf 11585104750433446281258) (lf 9298086849239174463532) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 778331) (lf 7305676339897124077576) (lf 778331) (lf 778331)) (node (lf 3195173) (lf 891820483057057840) (lf 3195173) (lf 3195173))) (node (node (lf 1026915284316102818) (lf 95663954444304) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125358554259650) (lf 9298276005921082507318) (lf 125358554259650) (lf 125358554259650)) (node (lf 136905372803303) (lf 90169885884436) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490139) (lf 7748524324844804292664) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11342520453) (lf 878296496611885096) (lf 8117504252211544850506) (lf 11342520453)) (node (lf 59926672416811) (lf 9297978754052024352796) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436416017) (lf 11140849702) (lf 5436416017) (lf 5436416017)) (node (lf 16577650871) (lf 8560136017098110894116) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 981891933365026870) (lf 14295474325) (lf 14295474325)) (node (lf 4094107669) (lf 954855486422417448) (lf 4094107669) (lf 4094107669)) (node (lf 1761493) (lf 122609506025552) (lf 1761493) (lf 1761493)) (node (lf 2056431) (lf 846770192460939306) (lf 2056431) (lf 2056431))) (node (node (lf 14832345237) (lf 136352529055840) (lf 14832345237) (lf 14832345237)) (node (lf 499771) (lf 819750796135940142) (lf 499771) (lf 499771)) (node (lf 1990885) (lf 8560090965708674318344) (lf 1990885) (lf 1990885)) (node (lf 3506479) (lf 13556596784) (lf 3506479) (lf 3506479))) (node (node (lf 8486322024707362447522) (lf 1135009369000722448) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486466157489704943750) (lf 116554675683400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 103364025614356) (lf 7315742763) (lf 7315742763)) (node (lf 3309929) (lf 120958627840056) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 7453367414664683094076) (lf 90119)) (node (lf 26940786663461) (lf 6443040784) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453641) (lf 119853210615880) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846250155) (lf 8560172037099036901396) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171595) (lf 92369916067880) (lf 990902975944425546) (lf 1171595)) (node (lf 59926672416805) (lf 954848888547246108) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750363153) (lf 1044940128319766570) (lf 53331750363153) (lf 53331750363153)) (node (lf 1693423836756623416) (lf 7674728330355460833316) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 5838921751) (lf 1116992774085738550) (lf 5838921751) (lf 5838921751)) (node (lf 1387141674337337364) (lf 8855401018067335692328) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 67626072694859) (lf 122610311331932) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023615) (lf 1044928579018031146) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 1135039060579942512) (lf 270359) (lf 270359)) (node (lf 8389107771) (lf 7822257252446690033710) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 7674674271766769500168) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 14093533232) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 114361826410556) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 1135024762163740688) (lf 31339370061833) (lf 31339370061833)) (node (lf 1053962173196812426) (lf 1135026961187078234) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 127553281785876) (lf 16040943791) (lf 16040943791))) (node (node (lf 11544002692) (lf 878297596391964716) (lf 127558113624156) (lf 11544002692)) (node (lf 96218744414351) (lf 6420241649148895789096) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 1826864) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255266875) (lf 936838889694953508) (lf 8255266875) (lf 8255266875))) (node (node (lf 1515671) (lf 113262784528456) (lf 1515671) (lf 1515671)) (node (lf 7010591510958326464662) (lf 7895990184446622285868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 8559955857719852957704) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050865) (lf 8560181056392919564330) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 927833887449874448) (lf 1564823) (lf 1564823)) (node (lf 138551150198940) (lf 954858784957300782) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638241445) (lf 8560172030501967134728) (lf 15638241445) (lf 15638241445)) (node (lf 3260741) (lf 107764085456946) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 102265520603152) (lf 7748569367438147846212) (lf 13221666949)) (node (lf 1044936279962468516) (lf 756690505747988508) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929432590) (lf 1004417075240370184) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731804368) (lf 8560054952304818077732) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10035389081661512728584) (lf 1135014320024813612) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 3288703017) (lf 8043564134837543878696) (lf 3288703017) (lf 3288703017)) (node (lf 46734814781461) (lf 1044940129527726140) (lf 46734814781461) (lf 46734814781461)) (node (lf 68726792364093) (lf 1044926379994775590) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 113262784675918) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297257) (lf 9297996777246626889772) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369885) (lf 6789149491433807593480) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 990893079265738800) (lf 3457297) (lf 3457297))) (node (node (lf 417827) (lf 94564442800144) (lf 417827) (lf 417827)) (node (lf 581699) (lf 8855274924974350483510) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 8560280116893024223240) (lf 15503777959) (lf 15503777959)) (node (lf 3277139) (lf 846777892263657528) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1122313) (lf 138549404860432) (lf 8117504250012521594950) (lf 1122313)) (node (lf 102816082649227) (lf 783712101901647900) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510223439) (lf 122605479493652) (lf 6510223439) (lf 6510223439)) (node (lf 8121147447) (lf 7231952429390097743908) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 1080971124630487086) (lf 14161436819) (lf 14161436819)) (node (lf 1089973376620322978) (lf 927833887450136616) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426781003799) (lf 13289119814) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056879) (lf 7674728331454972461094) (lf 1056879) (lf 1056879))) (node (node (lf 10478164998020239958042) (lf 1080981571400237142) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 138001394393267) (lf 8855401020266358947884) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 882780298319101960) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 1044942872669356080) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 927841584031383568) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 8855392020763685584954) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899561) (lf 93468420816916) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473761) (lf 8117477220718175928376) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 882808888305942588) (lf 1138821)) (node (lf 31339370061863) (lf 954876376337989648) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259970569) (lf 138546787385416) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194605) (lf 108861583835156) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 963877533915988008) (lf 8560235120479169036368) (lf 11476787339)) (node (lf 11068532865974057410602) (lf 1134992876326420508) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1712334) (lf 14966669354) (lf 1712334) (lf 1712334)) (node (lf 16712130793) (lf 882795694166409252) (lf 16712130793) (lf 16712130793))) (node (node (lf 1499287) (lf 927843788759089210) (lf 1499287) (lf 1499287)) (node (lf 65424633258023) (lf 9298140890235679752232) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139091) (lf 127556167499880) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 7453313361573549899818) (lf 2105473) (lf 2105473))) (node (node (lf 188431) (lf 783712100156669968) (lf 188431) (lf 188431)) (node (lf 1024061) (lf 9297996778346138517550) (lf 1024061) (lf 1024061)) (node (lf 1925283) (lf 101164197019656) (lf 1925283) (lf 1925283)) (node (lf 3440955) (lf 127550597431344) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 120958896275516) (lf 4630585349)) (node (lf 89464347826477860678582280) (lf 136347495694352) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7315529803) (lf 1135043453861691488) (lf 7315529803) (lf 7315529803)) (node (lf 8855513644349823500462) (lf 6936723459416915230756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 94568939323436) (lf 3154255887) (lf 3154255887)) (node (lf 855780147877691534) (lf 7600833269868454576168) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 105015306715186) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599003) (lf 8560280132286187012132) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416360585) (lf 6443040803) (lf 12416360585) (lf 12416360585)) (node (lf 9076653868811560468630) (lf 9297942734051098345516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 6272631650169745866760) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 114360618450986) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627507527822) (lf 92365419511824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564855) (lf 963865984212058158) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 8117459179931387346952) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 114361155321906) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 113260637044752) (lf 114362363281476) (lf 4764803079)) (node (lf 1044936279962452104) (lf 6420241642551826022428) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 131405666967751) (lf 122604674187272) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731804368) (lf 846766893926055972) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10035389090458612408328) (lf 95668450951214) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 3288670225) (lf 9297942731852075089960) (lf 3288670225) (lf 3288670225)) (node (lf 14832804051) (lf 1004413780731969604) (lf 14832804051) (lf 14832804051)) (node (lf 14020088513050138345532) (lf 7231952430489609371686) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14698127515) (lf 1135020368882270286) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 94564443029548) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 7674593206973476683784) (lf 139103053717661) (lf 139103053717661)) (node (lf 3391773) (lf 882808885621522480) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 819750793317302288) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 927841585239539766) (lf 1630403) (lf 1630403)) (node (lf 66527500738633) (lf 9127690248) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408215) (lf 7674728341350577111096) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40134926016521) (lf 954870333855924252) (lf 115462009143366) (lf 40134926016521)) (node (lf 8633913991695816810658) (lf 8855220867485170778140) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62127843434569) (lf 882810541331480612) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130791) (lf 8560118002699601379364) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190509587) (lf 1116999921649516590) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094107699) (lf 92365419773992) (lf 4094107699) (lf 4094107699)) (node (lf 14430134471) (lf 1004423676739420234) (lf 14430134471) (lf 14430134471)) (node (lf 14093889000144529899614) (lf 8117504232420335550502) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 12684861595) (lf 119859854442586) (lf 12684861595) (lf 12684861595)) (node (lf 138001260109979) (lf 1116987273641721900) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 945830694041813000) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162411) (lf 936857579513495600) (lf 3162411) (lf 3162411))) (node (node (lf 100617059377319) (lf 1080963973643681808) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 9298239979323086733370) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461608) (lf 936830091722620948) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162467) (lf 8117504242315940200504) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 8560181066288524214332) (lf 1138823)) (node (lf 57728185999399) (lf 1135020364117164048) (lf 57728185999399) (lf 57728185999399)) (node (lf 6107553867) (lf 8855392031758801862734) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 111060607123476) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 92365419733032) (lf 120960238452816) (lf 13624500363)) (node (lf 12684992677) (lf 963856088607408156) (lf 12684992677) (lf 12684992677)) (node (lf 1966289) (lf 114362027737136) (lf 1966289) (lf 1966289)) (node (lf 141303956185273) (lf 891802893421166628) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159239) (lf 981891933633462330) (lf 12282159239) (lf 12282159239)) (node (lf 11437512781245968597014) (lf 9150666016837537234984) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956933029675210) (lf 1564780) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 7453331375972059414570) (lf 1056893) (lf 1056893))) (node (node (lf 1319055) (lf 85768349646864) (lf 1319055) (lf 1319055)) (node (lf 4094009373) (lf 95663954657326) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 8117414143935113560072) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 7674674294856513683506) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122437) (lf 92369915805712) (lf 7674737355146901635140) (lf 1122437)) (node (lf 101716168335497) (lf 1135043453861691408) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241787973) (lf 860280996443275272) (lf 6241787973) (lf 6241787973)) (node (lf 62129722695729) (lf 8560036937906308562980) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892706443) (lf 107213927219244) (lf 13892706443) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 774711501327269928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056162730178) (lf 1004406083345154104) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846250203) (lf 127554355527716) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319049) (lf 131954482479176) (lf 1319049) (lf 1319049)) (node (lf 8120639543) (lf 8043600165833586163756) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057749) (lf 7231862342004387381256) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293443) (lf 936846584397054000) (lf 3293443) (lf 3293443))) (node (node (lf 6509830173) (lf 783720896249823248) (lf 6509830173) (lf 6509830173)) (node (lf 8657510449) (lf 9150566940944269787182) (lf 8657510449) (lf 8657510449)) (node (lf 16040927463) (lf 7674755336560062316552) (lf 16040927463) (lf 16040927463)) (node (lf 3162443) (lf 127555295051826) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 117660831105040) (lf 8560280149878373056580) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 7600833263271384809500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532684431) (lf 105013292957716) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 990882084149395492) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 963877534318641198) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 819747497601056808) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510330785941) (lf 107764958199876) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754468946140) (lf 8560118003799113007142) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698111115) (lf 116554675683395) (lf 14698111115) (lf 14698111115)) (node (lf 32439015923739) (lf 7822347323339725979692) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553297944732) (lf 765686706665242632) (lf 138553297944732) (lf 138553297944732)) (node (lf 3359007) (lf 1044938474622779440) (lf 3359007) (lf 3359007))) (node (node (lf 125905692598437) (lf 954858784151683088) (lf 125905692598437) (lf 125905692598437)) (node (lf 5704851525) (lf 1080963973644025910) (lf 5704851525) (lf 5704851525)) (node (lf 66527500509225) (lf 7674584206371291693076) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359067) (lf 882806689282687032) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205152083120300038) (lf 1116999920441557020) (lf 127556637229126) (lf 9740205152083120300038)) (node (lf 1417261) (lf 7896026204447548293148) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 11006631972) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880247) (lf 7305757420083579682852) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408787) (lf 100066497462326) (lf 14295408787) (lf 14295408787)) (node (lf 4094058517) (lf 927833888658145320) (lf 4094058517) (lf 4094058517)) (node (lf 16577650839) (lf 14966931530) (lf 16577650839) (lf 16577650839)) (node (lf 2105567) (lf 127554489745446) (lf 2105567) (lf 2105567))) (node (node (lf 12684894365) (lf 131952334995552) (lf 12684894365) (lf 12684894365)) (node (lf 9224227824150619963546) (lf 9298276000423524368428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 9127198728) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 13288128560) (lf 3391789) (lf 3391789))) (node (node (lf 127005875314855) (lf 954865381221548048) (lf 127005875314855) (lf 127005875314855)) (node (lf 963883583311200390) (lf 1080977167783411784) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 7231952420594004721684) (lf 1925227) (lf 1925227)) (node (lf 3178857) (lf 115461069619256) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 909830486070214716) (lf 1204363)) (node (lf 57727649128485) (lf 1117009263874179088) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416439435) (lf 1080980466318442580) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 115458653700116) (lf 16175194343) (lf 16175194343))) (node (node (lf 10470113412) (lf 1116985077504344104) (lf 120960372670546) (lf 10470113412)) (node (lf 61026184060971) (lf 1116978477548699676) (lf 61026184060971) (lf 61026184060971)) (node (lf 63228026200147) (lf 127556167467056) (lf 63228026200147) (lf 63228026200147)) (node (lf 2056315) (lf 909817291930681380) (lf 2056315) (lf 2056315))) (node (node (lf 12416376981) (lf 1080971125435793466) (lf 12416376981) (lf 12416376981)) (node (lf 101717107859607) (lf 6862972516317008347180) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 666607514862911496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969249) (lf 103365502009386) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 774711497837576208) (lf 1269903) (lf 1269903)) (node (lf 139100906021021) (lf 7822347324439237607470) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 7305793433487435923464) (lf 7315693637) (lf 7315693637)) (node (lf 3522881) (lf 846774593728774194) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1220741) (lf 95668450738192) (lf 108864805060676) (lf 1220741)) (node (lf 128105521160357) (lf 756690504137375772) (lf 128105521160357) (lf 128105521160357)) (node (lf 1495245659191197764) (lf 1004410478170505224) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 111225898279995991998988336) (lf 6936741473815424745508) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 927837190347636870) (lf 1080971124496269356) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 26941189333009) (lf 6862972514117985091624) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206034056095482002) (lf 105015709368376) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072701) (lf 882796790993518630) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 954876383787122766) (lf 1269787) (lf 1269787)) (node (lf 991289) (lf 9297978762848117375020) (lf 991289) (lf 991289)) (node (lf 68725987057693) (lf 8560027915313891016712) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211529) (lf 891813885987192880) (lf 3211529) (lf 3211529))) (node (node (lf 1319069) (lf 927836086473162768) (lf 1319069) (lf 1319069)) (node (lf 1441222253529661472) (lf 9150666020136072118318) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16040911047) (lf 8560226073697495678984) (lf 16040911047) (lf 16040911047)) (node (lf 3440975) (lf 7453331383668640809016) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208417415) (lf 131952334995472) (lf 13154222148) (lf 11208417415)) (node (lf 129204361732267) (lf 774704904257503260) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125265038) (lf 1004410478975811604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 7674647265562168016932) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 95668451147822) (lf 12013723795) (lf 12013723795)) (node (lf 133603213631667) (lf 7822257249148155150376) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330671253) (lf 14966882372) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104999932092) (lf 7674692302657953431590) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 51131384569877) (lf 1135023667417153620) (lf 51131384569877) (lf 51131384569877)) (node (lf 11585104750433446281242) (lf 8043735273822407524396) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 778327) (lf 8560054936911655288840) (lf 778327) (lf 778327)) (node (lf 3227941) (lf 909834881834975280) (lf 3227941) (lf 3227941))) (node (node (lf 8412490009117514285188) (lf 1080959575597105168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 116561454579844) (lf 102261024423994) (lf 116561454579844) (lf 116561454579844)) (node (lf 132506789404841) (lf 7231871355800711905300) (lf 132506789404841) (lf 132506789404841)) (node (lf 3318163) (lf 8560181064089500958776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92368171745412) (lf 783718705078321192) (lf 8560226109981379395658) (lf 92368171745412)) (node (lf 33538124898341) (lf 837755297430192156) (lf 33538124898341) (lf 33538124898341)) (node (lf 7584096337) (lf 14966636582) (lf 7584096337) (lf 7584096337)) (node (lf 9150697582724241866934) (lf 846766897147379748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408773) (lf 100066497658934) (lf 14295408773) (lf 14295408773)) (node (lf 3825508373) (lf 8855392010868080934952) (lf 3825508373) (lf 3825508373)) (node (lf 2040023) (lf 13959422032) (lf 2040023) (lf 2040023)) (node (lf 2056415) (lf 882798990016774186) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730837) (lf 138549404860512) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094124077) (lf 8855256906177794457646) (lf 4094124077) (lf 4094124077)) (node (lf 1876163) (lf 97865662087176) (lf 1876163) (lf 1876163)) (node (lf 3211569) (lf 990906273405468720) (lf 3211569) (lf 3211569))) (node (node (lf 8486285992611741450374) (lf 113254932742160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453701) (lf 1080980466318344264) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181262891) (lf 7305793440084505690132) (lf 7181262891) (lf 7181262891)) (node (lf 3244397) (lf 1044936275868319800) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 155659) (lf 3506545) (lf 7674728343549600366652) (lf 155659)) (node (lf 31338833174565) (lf 131948912115728) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 1080983764853276744) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 882786898073387028) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269899) (lf 107213658587176) (lf 120959835799626) (lf 1269899)) (node (lf 59927477755949) (lf 85768350007324) (lf 59927477755949) (lf 59927477755949)) (node (lf 62127843385361) (lf 105014769844266) (lf 62127843385361) (lf 62127843385361)) (node (lf 1693419988264484920) (lf 7748515306650433257508) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10256777044238822162438) (lf 1116999922186387510) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1499191) (lf 981877084186689576) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 14765514844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 93465736511530) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 1135043458626453624) (lf 270351) (lf 270351)) (node (lf 68723570860061) (lf 837765194645454894) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 7748461248061741924360) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 1044956066809086000) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3383707) (lf 115461338054716) (lf 1089541)) (node (lf 57728186064937) (lf 1117012562409111568) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634058124478159274122) (lf 9298239996915272777818) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 9932996628) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 819749701120606252) (lf 14764834908) (lf 1171471)) (node (lf 131403384971431) (lf 6715389554328785485864) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211795902611) (lf 860288695843356722) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255135803) (lf 114360215797796) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805747849) (lf 116561319460936) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651925158) (lf 783720899605282860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 666607518889443336) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018097) (lf 891806191956049962) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826967) (lf 954855485616750608) (lf 1826967) (lf 1826967)) (node (lf 1135011022429847708) (lf 8855392014166615818286) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15369543845) (lf 882780301003620360) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 8560181060790966075442) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221798021) (lf 107214866432016) (lf 8117504248913009967172) (lf 13221798021)) (node (lf 1044928033423917192) (lf 8855193845887406506012) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858300615) (lf 945860934235734024) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663541480) (lf 765702103854563364) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10035389090457605750792) (lf 819750800632234030) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288702993) (lf 783718700582027304) (lf 3288702993) (lf 3288702993)) (node (lf 51132995510293) (lf 12819333180) (lf 51132995510293) (lf 51132995510293)) (node (lf 14020102025499227553884) (lf 91266713255974) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537361555) (lf 1080977171206242382) (lf 10537361555) (lf 10537361555)) (node (lf 16711622839) (lf 927836086473392172) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766869) (lf 6936723444023752441864) (lf 139103053766869) (lf 139103053766869)) (node (lf 3490065) (lf 1044936275599491120) (lf 3490065) (lf 3490065))) (node (node (lf 1351843) (lf 1080958476085461008) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 100062001168438) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 120955406614536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391829) (lf 103366441533496) (lf 3391829) (lf 3391829)))) (node (node (node (lf 22541129293831) (lf 878296495806578716) (lf 8560226107782356140102) (lf 22541129293831)) (node (lf 129205167055019) (lf 7600842270470639566876) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965263) (lf 12819005460) (lf 7583965263) (lf 7583965263)) (node (lf 7986798679) (lf 7305739405685070168100) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 1116988373152940067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089971177395601554) (lf 954855485617012776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12618104422856248672326) (lf 13288333382) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007735) (lf 107763280150566) (lf 1007735) (lf 1007735))) (node (node (lf 10537361557) (lf 1117010368419266646) (lf 10537361557) (lf 10537361557)) (node (lf 103916399583387) (lf 981879283209945132) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555735073) (lf 891787497708060680) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227943) (lf 107759387836464) (lf 3227943) (lf 3227943))) (node (node (lf 56628540203047) (lf 954863182198259728) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848834) (lf 9298113878533520130106) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905372803241) (lf 828743699055116308) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490145) (lf 8560199078488010473528) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 107764756545596) (lf 1204357)) (node (lf 26940786663433) (lf 113256140750864) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 1117024657037197384) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389500973) (lf 7674755343157132083220) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624270987) (lf 981891932425502760) (lf 115462680232016) (lf 13624270987)) (node (lf 103915460059301) (lf 954848889352650780) (lf 103915460059301) (lf 103915460059301)) (node (lf 16107839694) (lf 105015306240048) (lf 16107839694) (lf 16107839694)) (node (lf 136905775456441) (lf 107763145932836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1761431) (lf 927848738104918074) (lf 1761431) (lf 1761431)) (node (lf 11437233557518980268054) (lf 1080956277062631464) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 138003542139083) (lf 15570821224) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 828755797172748330) (lf 8658067577) (lf 8658067577))) (node (node (lf 10551960966120767406094) (lf 819740897712504848) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 4094009373) (lf 927837185985019950) (lf 4094009373) (lf 4094009373)) (node (lf 1990851) (lf 7231970428395444469768) (lf 1990851) (lf 1990851)) (node (lf 3506491) (lf 15570108464) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 1044938474891575356) (lf 2483200005)) (node (lf 101716168335525) (lf 138546787385360) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241738821) (lf 9298276037806919712880) (lf 6241738821) (lf 6241738821)) (node (lf 1974385) (lf 7231871364596804927524) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 107213927022636) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260774) (lf 7822194198753371848744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410953375891) (lf 12819251250) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980598971) (lf 990882085223497764) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220745) (lf 6443040835) (lf 1220745) (lf 1220745)) (node (lf 1515577) (lf 819749695013699628) (lf 1515577) (lf 1515577)) (node (lf 6241869853) (lf 738665108900970504) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 120957688315946) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1080956277062172688) (lf 1318945) (lf 1318945)) (node (lf 1564847) (lf 8855401021365870575662) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 8560181037701221892104) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 115460666966066) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 113262784528400) (lf 8117513256112264724548) (lf 4765048839)) (node (lf 1400875) (lf 6715389547731715719196) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 12818907144) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663492304) (lf 882795691481890852) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 3422724115) (lf 107214061240366) (lf 3422724115) (lf 3422724115)) (node (lf 7583703081) (lf 6863008542915004121128) (lf 7583703081) (lf 7583703081)) (node (lf 14295916741) (lf 1004417079266902084) (lf 14295916741) (lf 14295916741)) (node (lf 14020102025498287898684) (lf 7305739406784581795878) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12550627475) (lf 963886881576763476) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 1080958476085690412) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297944788) (lf 8117315064743311228936) (lf 138553297944788) (lf 138553297944788)) (node (lf 3473693) (lf 891816085010481200) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 837765192095219728) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 954863183003811894) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 738671705970737172) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424599) (lf 7748515317645549535288) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740061023700435124228) (lf 963877533110681628) (lf 8560280150977884684358) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 9150368772665060474908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523123217) (lf 1004417077119418404) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130775) (lf 828752498637864996) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946329093) (lf 1135002774548742190) (lf 1946329093) (lf 1946329093)) (node (lf 3825623077) (lf 1080956277062434856) (lf 3825623077) (lf 3825623077)) (node (lf 16577650899) (lf 122609103372362) (lf 16577650899) (lf 16577650899)) (node (lf 2105595) (lf 936839989206581286) (lf 2105595) (lf 2105595))) (node (node (lf 14832345243) (lf 1080983770423492698) (lf 14832345243) (lf 14832345243)) (node (lf 7010609527555859234970) (lf 1135001672419639340) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 990866690986606600) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195179) (lf 945864778902454320) (lf 3195179) (lf 3195179))) (node (node (lf 96218610196615) (lf 1116992771199516688) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821735768159698950) (lf 954876376337989704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129425576) (lf 1044916484390125588) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195235) (lf 8560226100085774745656) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 891816087560699964) (lf 1204359)) (node (lf 57727112241161) (lf 981901273039798288) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181393995) (lf 963886874932985940) (lf 7181393995) (lf 7181393995)) (node (lf 7584210991) (lf 8560226080294565445652) (lf 7584210991) (lf 7584210991))) (node (node (lf 11611119755) (lf 107213658783784) (lf 1044949470007853136) (lf 11611119755)) (node (lf 103365704237220) (lf 981870487116922908) (lf 103365704237220) (lf 103365704237220)) (node (lf 1728595) (lf 122609505796144) (lf 1728595) (lf 1728595)) (node (lf 17249018041) (lf 108862657576996) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642887) (lf 102265520914490) (lf 14429642887) (lf 14429642887)) (node (lf 101717107957927) (lf 9298239969427482083368) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 884831) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 7674692304856976687146) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 1080949679992307728) (lf 1564833) (lf 1564833)) (node (lf 8389107741) (lf 1080959575597318190) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 8560136001704948105224) (lf 7315726437) (lf 7315726437)) (node (lf 3440961) (lf 828760195219259442) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 107213658325008) (lf 8117459212916736180292) (lf 10000343173)) (node (lf 128105521160359) (lf 6346436651858344083484) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315529797) (lf 860285394489851912) (lf 7315529797) (lf 7315529797)) (node (lf 62129722499121) (lf 747687705345048612) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222791) (lf 1080958476085461027) (lf 11745222791) (lf 11745222791)) (node (lf 3288719405) (lf 8855211866882985787432) (lf 3288719405) (lf 3288719405)) (node (lf 8043744303020015894674) (lf 882810542673657912) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846250171) (lf 11006738468) (lf 16846250171) (lf 16846250171))) (node (node (lf 1515681) (lf 136350381572168) (lf 1515681) (lf 1515681)) (node (lf 3825655849) (lf 819749696624312364) (lf 3825655849) (lf 3825655849)) (node (lf 53332555767837) (lf 7305649318299359805448) (lf 53332555767837) (lf 53332555767837)) (node (lf 3318163) (lf 11945787440) (lf 3318163) (lf 3318163))) (node (node (lf 270353) (lf 819749693805658128) (lf 270353) (lf 270353)) (node (lf 1441184869865881632) (lf 1080959575597514798) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16577798375) (lf 909801898767892488) (lf 16577798375) (lf 16577798375)) (node (lf 3293515) (lf 11946262578) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 119859854393360) (lf 120959433146436) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 7822194192156302082076) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 860288693830090772) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 1044925280483147812) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 981880387217866798) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9150404808059149271080) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 122608700719172) (lf 14832804037) (lf 14832804037)) (node (lf 140754468946108) (lf 828753598149492774) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14698373275) (lf 116561319559252) (lf 14698373275) (lf 14698373275)) (node (lf 67623924949035) (lf 927836087681400876) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297895580) (lf 6936741458422261956616) (lf 138553297895580) (lf 138553297895580)) (node (lf 3490079) (lf 103361341259824) (lf 3490079) (lf 3490079))) (node (node (lf 125905424130181) (lf 963865983540641808) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115941660810297348) (lf 1116992771199860790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807456308923179341512744) (lf 7748371182666264117268) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391835) (lf 107764488110136) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205152083120300036) (lf 1135014318951071772) (lf 13288439878) (lf 9740205152083120300036)) (node (lf 26941055131685) (lf 819740900531290140) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223433) (lf 14966620196) (lf 6510223433) (lf 6510223433)) (node (lf 16577781975) (lf 7453331372673524531236) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 107214598111286) (lf 117108525670547) (lf 117108525670547)) (node (lf 3422855189) (lf 8855364989270316662824) (lf 3422855189) (lf 3422855189)) (node (lf 9076798001593970114710) (lf 1004423677142073424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105535) (lf 11140956198) (lf 2105535) (lf 2105535))) (node (node (lf 14832378013) (lf 131954482479200) (lf 14832378013) (lf 14832378013)) (node (lf 9224227823600260169882) (lf 819750794525327406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 7231925392399170682888) (lf 1892581) (lf 1892581)) (node (lf 3359023) (lf 936859778536783920) (lf 3359023) (lf 3359023))) (node (node (lf 100617059360903) (lf 102261024309264) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035941177349128326) (lf 1117005965339246664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255283307) (lf 828743702544842772) (lf 8255283307) (lf 8255283307)) (node (lf 3211625) (lf 8560280143281303289912) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 111063291478076) (lf 1335435)) (node (lf 31338833158153) (lf 1135023662652096528) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173398212802) (lf 1135023662652194900) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 990873289130475540) (lf 16175194319) (lf 16175194319))) (node (node (lf 11543855236) (lf 1116999921246863400) (lf 127557442535506) (lf 11543855236)) (node (lf 11142049619144025096206) (lf 1134992876326617116) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 102157552558725185994768402) (lf 12818677808) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615731) (lf 111061680865316) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237141) (lf 1116999922454822970) (lf 1237141) (lf 1237141)) (node (lf 135802102669479) (lf 783720897994670124) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 7231790284410349322248) (lf 1810525) (lf 1810525)) (node (lf 1056881) (lf 7305793452179133595690) (lf 1056881) (lf 1056881))) (node (node (lf 1564827) (lf 783718697226534928) (lf 1564827) (lf 1564827)) (node (lf 139100905906333) (lf 927837187193028654) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693605) (lf 7453367386077380771848) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 103366038880306) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 107214061027344) (lf 7674755369545411149892) (lf 1351813)) (node (lf 128104447385737) (lf 7600815248872875294748) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 891817738707189768) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 7231889378995314442276) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 26939175854089) (lf 1116987276527599660) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719377) (lf 783718698971414568) (lf 3288719377) (lf 3288719377)) (node (lf 1744981) (lf 12819300408) (lf 1744981) (lf 1744981)) (node (lf 68727732019261) (lf 891803990382477350) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1946378259) (lf 963883583041880142) (lf 1946378259) (lf 1946378259)) (node (lf 8120639529) (lf 7822257251347178405932) (lf 8120639529) (lf 8120639529)) (node (lf 8389369941) (lf 738665112927502344) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 909828284765110320) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 954857684640038928) (lf 303139) (lf 303139)) (node (lf 1441222253261226016) (lf 9298239972726016966702) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16040911015) (lf 936823496532164616) (lf 16040911015) (lf 16040911015)) (node (lf 3457359) (lf 7674692312553558081592) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 131954482479120) (lf 7674755370644922777670) (lf 13355901063)) (node (lf 102815948431499) (lf 8855211860285916020764) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 1004413777510744084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1126035163082014898) (lf 801730900873592868) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14161207443) (lf 95663954616366) (lf 14161207443) (lf 14161207443)) (node (lf 133602945163411) (lf 837761896110571560) (lf 133602945163411) (lf 133602945163411)) (node (lf 990909030104334484) (lf 909835989198389318) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754468700348) (lf 8560136018197622521894) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 10478020867438799962132) (lf 981902379597906006) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11585104750433446215706) (lf 954857685445673004) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 778319) (lf 765686710691774472) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 936856480001851440) (lf 3309861) (lf 3309861))) (node (node (lf 1026913085091496068) (lf 1116988373152940048) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125357547602052) (lf 1080966172667084858) (lf 125357547602052) (lf 125357547602052)) (node (lf 136904835915945) (lf 8560036929110215540756) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375457) (lf 891813888537444408) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138699) (lf 878297596123529256) (lf 936859780415881290) (lf 1138699)) (node (lf 59926403964965) (lf 7822257242551085383708) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223377) (lf 105014769352746) (lf 6510223377) (lf 6510223377)) (node (lf 2039929) (lf 103365099356196) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 107214598307894) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4093943829) (lf 9150539916047970631720) (lf 4093943829) (lf 4093943829)) (node (lf 2040021) (lf 14094426194) (lf 2040021) (lf 2040021)) (node (lf 2056383) (lf 891806189405732906) (lf 2056383) (lf 2056383))) (node (node (lf 14832607389) (lf 138551552344160) (lf 14832607389) (lf 14832607389)) (node (lf 4094124061) (lf 9150404811357684154414) (lf 4094124061) (lf 4094124061)) (node (lf 1876131) (lf 7231952413996934955016) (lf 1876131) (lf 1876131)) (node (lf 3244337) (lf 1044949469739221040) (lf 3244337) (lf 3244337))) (node (node (lf 8486322021408760414342) (lf 116553870278672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 1135023662652096584) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 7453367392674450538516) (lf 16040943819) (lf 16040943819)) (node (lf 3375473) (lf 127555697705016) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 8117450201319434911804) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 136347495497744) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 131948912312392) (lf 57729796874309) (lf 57729796874309)) (node (lf 1126030764498567338) (lf 107762072190996) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1400971) (lf 927848736896958504) (lf 127556905664586) (lf 1400971)) (node (lf 59927477723173) (lf 1080949679992668188) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192721) (lf 12819185706) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710259417144) (lf 8117450188125295378468) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237139) (lf 1135014320695902262) (lf 1237139) (lf 1237139)) (node (lf 31339772796967) (lf 8855419032465845207080) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 14764728412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 97867943788586) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 756690501989793808) (lf 221207) (lf 221207)) (node (lf 499757) (lf 8855274920576303972398) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 8560117987306438590472) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 120953527566384) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 8560280145480326545468) (lf 1409359877)) (node (lf 57727649128457) (lf 1135026961187029008) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436432453) (lf 1117024657037197408) (lf 5436432453) (lf 5436432453)) (node (lf 16040911023) (lf 747687701318516772) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973579) (lf 878301994438541356) (lf 15570141288) (lf 1140973579)) (node (lf 131403384971407) (lf 6862963506918730334248) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361361107) (lf 860290894866645042) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980599027) (lf 8117513238520078680100) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416458901) (lf 117660831105096) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925142) (lf 8855220876281263800364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 81372987424776) (lf 6241869909) (lf 6241869909)) (node (lf 141304157634800) (lf 8117504234619358806058) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1564815) (lf 963862685005709328) (lf 1564815) (lf 1564815)) (node (lf 138551150084252) (lf 9150539919346505515054) (lf 138551150084252) (lf 138551150084252)) (node (lf 127558718357668) (lf 107761266884616) (lf 127558718357668) (lf 127558718357668)) (node (lf 3342661) (lf 108863597101106) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 10939334672) (lf 8560226106682844512324) (lf 1105927)) (node (lf 8560118005452542083208) (lf 9150341751067296202780) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 131405666967755) (lf 990896930509520904) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507124957392) (lf 93469494558756) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10035389090458612408334) (lf 878301994572759086) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 7583703085) (lf 8855220874082240544808) (lf 7583703085) (lf 7583703085)) (node (lf 1531274456545771588) (lf 12617244732) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 14020102025499227422780) (lf 11140464678) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537361547) (lf 1080977173353726030) (lf 10537361547) (lf 10537361547)) (node (lf 16711622825) (lf 954857684640268332) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 7231871349203642138632) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522833) (lf 101162317971504) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 1116987273641295888) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 1080963973643829302) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 1044909887589253128) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 7305793459875714990136) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133315338247) (lf 878304192388087836) (lf 936857581392625734) (lf 40133315338247)) (node (lf 129204361715851) (lf 7822203199355556839452) (lf 129204361715851) (lf 129204361715851)) (node (lf 5436465169) (lf 14966489108) (lf 5436465169) (lf 5436465169)) (node (lf 7986667575) (lf 7453313358275015016484) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 1116988376039227438) (lf 1220629) (lf 1220629)) (node (lf 1089973376418857106) (lf 963862685005971496) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12618104422856248672278) (lf 14966898758) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007727) (lf 7674737338654227218470) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186389) (lf 1135024766928781398) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393259) (lf 8855419034664868462636) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695248) (lf 909801896485978120) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3309863) (lf 13153894448) (lf 3309863) (lf 3309863))) (node (node (lf 88859811084653856798556166) (lf 963870381587218448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 9298140900131284402234) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465828) (lf 882786895388868628) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3514795) (lf 909828287046959160) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 7674737350748855124028) (lf 1335429)) (node (lf 57727649128487) (lf 1080977167783411728) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532530700077023240) (lf 1135039055815114824) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 110016824881924623630630956) (lf 8117477200926966628372) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 92365419511843) (lf 8560280156475442823248) (lf 11476885643)) (node (lf 11611234469) (lf 8855392004271011168284) (lf 11611234469) (lf 11611234469)) (node (lf 16107839694) (lf 105015708942384) (lf 16107839694) (lf 16107839694)) (node (lf 16712130745) (lf 7674737337554715590692) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159251) (lf 954870335869190202) (lf 12282159251) (lf 12282159251)) (node (lf 11437512781245968695334) (lf 1116985074618466344) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 138003407855819) (lf 15570108511) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067569) (lf 101166478721066) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 85766739034128) (lf 1319067) (lf 1319067)) (node (lf 8389107757) (lf 954858784151896110) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 7305757404690416893960) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 884784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 107214597963811) (lf 127555966140476) (lf 4630683653)) (node (lf 92919941079177) (lf 1117024657037197328) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315480645) (lf 860268901815189512) (lf 7315480645) (lf 7315480645)) (node (lf 62129856913457) (lf 7674593222366639472676) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5301985295) (lf 954870334929666092) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260750) (lf 7895981175048344272936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092909203) (lf 14966734898) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315739) (lf 120957285662756) (lf 16846315739) (lf 16846315739))) (node (node (lf 1515669) (lf 13087014984) (lf 1515669) (lf 1515669)) (node (lf 466999) (lf 7600878308063751618604) (lf 466999) (lf 466999)) (node (lf 68725718605853) (lf 6789140484234552836104) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 1044928579286925354) (lf 3219847) (lf 3219847))) (node (node (lf 2214830097) (lf 1116985074618007568) (lf 2214830097) (lf 2214830097)) (node (lf 4094107697) (lf 9150548926545760272430) (lf 4094107697) (lf 4094107697)) (node (lf 7986798631) (lf 891787500258377736) (lf 7986798631) (lf 7986798631)) (node (lf 3424585) (lf 990889781804892210) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597689991) (lf 116561319460880) (lf 945863681135755332) (lf 9597689991)) (node (lf 32438747504683) (lf 6862963500321660567580) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 9127583752) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 891802890870849572) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 927848737299611694) (lf 5570207763) (lf 5570207763)) (node (lf 62125695639569) (lf 819747495990444072) (lf 62125695639569) (lf 62125695639569)) (node (lf 14295916693) (lf 1004423676336767044) (lf 14295916693) (lf 14295916693)) (node (lf 139105067049149) (lf 7453313359374526644262) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698111123) (lf 981901280086278228) (lf 14698111123) (lf 14698111123)) (node (lf 33539064487963) (lf 1116987273641525292) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510666338460) (lf 8560036922513145774088) (lf 121510666338460) (lf 121510666338460)) (node (lf 3490077) (lf 909830483788398640) (lf 3490077) (lf 3490077))) (node (node (lf 88255274378863047984037892) (lf 95662343831568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 8855392018564662329398) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 7231862348601457147924) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473751) (lf 8117450199120411656248) (lf 3473751) (lf 3473751)))) (node (node (node (lf 79791760605864921497911300) (lf 981891931620196380) (lf 120959567364166) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 9297942725255005323292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 1044940127917113380) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130743) (lf 101166076067876) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704491029) (lf 1135014320159031342) (lf 5704491029) (lf 5704491029)) (node (lf 3825623061) (lf 1116985074618269736) (lf 3825623061) (lf 3825623061)) (node (lf 16577650887) (lf 13557555274) (lf 16577650887) (lf 16577650887)) (node (lf 2105591) (lf 115459861659686) (lf 2105591) (lf 2105591))) (node (node (lf 10805813397) (lf 1117012567442522202) (lf 10805813397) (lf 10805813397)) (node (lf 9224227824150620029098) (lf 9150666019036560490540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450596896) (lf 1044909887320358920) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3244331) (lf 1044943972181000240) (lf 3244331) (lf 3244331))) (node (node (lf 127005338443943) (lf 1135007169977434128) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393151111) (lf 963883575726948424) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465768) (lf 9932505108) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3309923) (lf 936849884811231288) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 7674755365147364638780) (lf 1335431)) (node (lf 31339370061861) (lf 116554675683344) (lf 31339370061861) (lf 31339370061861)) (node (lf 99740291233317385788735498) (lf 8855401042256591503444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 936830093601931284) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611119749) (lf 1080956280485314600) (lf 127557308317776) (lf 11611119749)) (node (lf 1433647) (lf 9298140883638609985564) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 115461539381296) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712016057) (lf 7674755351953225105444) (lf 16712016057) (lf 16712016057))) (node (node (lf 14429905047) (lf 107214866743354) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957911) (lf 9298275998224501112872) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 1826924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034785) (lf 8560136020396645777450) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 1116978477548142608) (lf 1826977) (lf 1826977)) (node (lf 103916399599773) (lf 1116988373153153070) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047258181) (lf 846751503984590856) (lf 7047258181) (lf 7047258181)) (node (lf 3473729) (lf 101167015591986) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074084997) (lf 94568939094032) (lf 8560181070686570725444) (lf 11074084997)) (node (lf 128104447402121) (lf 6420223628153316507676) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315628113) (lf 860290892048072712) (lf 7315628113) (lf 7315628113)) (node (lf 62129454063665) (lf 91270471270436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892706439) (lf 1080958479508570156) (lf 13892706439) (lf 13892706439)) (node (lf 26941189365777) (lf 9150359772062875484200) (lf 26941189365777) (lf 26941189365777)) (node (lf 8929188018558074372242) (lf 1004418177973239864) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846119099) (lf 828753594659766310) (lf 16846119099) (lf 16846119099))) (node (node (lf 1515657) (lf 136352529055816) (lf 1515657) (lf 1515657)) (node (lf 8120639543) (lf 8855256905078282829868) (lf 8120639543) (lf 8120639543)) (node (lf 8389402717) (lf 7674584199774221926408) (lf 8389402717) (lf 8389402717)) (node (lf 3482023) (lf 846777889042399280) (lf 3482023) (lf 3482023))) (node (node (lf 6509830161) (lf 837764092583575568) (lf 6509830161) (lf 6509830161)) (node (lf 1441222253529727024) (lf 1116988373153349678) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 15638257863) (lf 111059801817096) (lf 15638257863) (lf 15638257863)) (node (lf 3490125) (lf 7231970454783723536440) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208351879) (lf 10939531280) (lf 1044942872938086468) (lf 11208351879)) (node (lf 102816082665643) (lf 7895981168451274506268) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 860290892853379092) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 90167201628196) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 981891932828155950) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 9297978760649094119464) (lf 3959873587) (lf 3959873587)) (node (lf 14832803989) (lf 13154902084) (lf 14832803989) (lf 14832803989)) (node (lf 1153060609606779068) (lf 101166210285606) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8043618171440365453450) (lf 1080980471888609364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11584825526706189451290) (lf 8855364991469339918380) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 794719) (lf 7231889363602151653384) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 12616958000) (lf 3178789) (lf 3178789))) (node (node (lf 774711505958748292) (lf 981880382318559248) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 125908377182341) (lf 9150666024534118629430) (lf 125908377182341) (lf 125908377182341)) (node (lf 108807751456828358694338600) (lf 8117306064141126238228) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473755) (lf 7674737348549831868472) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11342520455) (lf 774711505823563816) (lf 7748569370736682729546) (lf 11342520455)) (node (lf 33538393350187) (lf 8855256896282189807644) (lf 33538393350187) (lf 33538393350187)) (node (lf 7583965257) (lf 12819152934) (lf 7583965257) (lf 7583965257)) (node (lf 16577781943) (lf 7674692301558441803812) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 927848737836482614) (lf 10537312389) (lf 10537312389)) (node (lf 4094107685) (lf 9150512894450206359592) (lf 4094107685) (lf 4094107685)) (node (lf 16711868629) (lf 1044949475577888848) (lf 16711868629) (lf 16711868629)) (node (lf 2056439) (lf 828755793683021866) (lf 2056439) (lf 2056439))) (node (node (lf 12684861589) (lf 136350381572192) (lf 12684861589) (lf 12684861589)) (node (lf 1548349) (lf 7896026214343152943150) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 7305712368694143107080) (lf 1925349) (lf 1925349)) (node (lf 3408175) (lf 111057922768944) (lf 3408175) (lf 3408175))) (node (node (lf 6715398561535624495238) (lf 1080966172666970128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575395639430) (lf 1135020364117164104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 101165002326036) (lf 7315742795) (lf 7315742795)) (node (lf 3228009) (lf 990893080339775544) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597579) (lf 3506557) (lf 8560226102284798001212) (lf 1597579)) (node (lf 57728185999397) (lf 117654187327504) (lf 57728185999397) (lf 57728185999397)) (node (lf 981897982089117834) (lf 9150666041026793046100) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 120956211920916) (lf 16175194287) (lf 16175194287))) (node (node (lf 11544002698) (lf 1135014319756378152) (lf 14093746258) (lf 11544002698)) (node (lf 11142328842871013457934) (lf 9298239962830412316700) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 102158438020455122562727954) (lf 1564720) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615707) (lf 8117504231320823922724) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416376969) (lf 1135014320964337722) (lf 12416376969) (lf 12416376969)) (node (lf 100617327796375) (lf 7600842279266732589100) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817045) (lf 7305577260705321746440) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056865) (lf 8560172049193664806954) (lf 1056865) (lf 1056865))) (node (node (lf 1826971) (lf 837761893560287248) (lf 1826971) (lf 1826971)) (node (lf 103916332482716) (lf 9150512897748741242926) (lf 103916332482716) (lf 103916332482716)) (node (lf 6778560549) (lf 7674728314962298044424) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 7305793456577180106802) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1613957) (lf 100066497314832) (lf 7748542345840383574084) (lf 1613957)) (node (lf 128105521160329) (lf 7822176177757792567324) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523139655) (lf 909832137216704520) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192074449) (lf 7305676355290286866468) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44533509398537) (lf 1116999921515298860) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583703087) (lf 7822203205952626606120) (lf 7583703087) (lf 7583703087)) (node (lf 51132995625029) (lf 12348809272) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727731888189) (lf 936839987327270950) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 3959660571) (lf 981897981551394894) (lf 3959660571) (lf 3959660571)) (node (lf 8120639529) (lf 837764095133827116) (lf 8120639529) (lf 8120639529)) (node (lf 6241820701) (lf 90169080578056) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 936849882931986480) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 963864884028997648) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 9298276001523035996206) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 114358336749576) (lf 16577781959) (lf 16577781959)) (node (lf 3490127) (lf 8117414170323392626744) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 136350381572112) (lf 111063962566726) (lf 13356032135)) (node (lf 129205167038635) (lf 9150359765465805717532) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 1004417076045676564) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 97867541135396) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 107214061436974) (lf 12013756563) (lf 12013756563)) (node (lf 133603213598867) (lf 8855274917277769089064) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 990900782491205702) (lf 1761367) (lf 1761367)) (node (lf 1056891) (lf 846767996659007526) (lf 1056891) (lf 1056891))) (node (node (lf 10478164982626875818004) (lf 117660831187030) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 103916399648939) (lf 8855392013067104190508) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 828737101985349640) (lf 1827035) (lf 1827035)) (node (lf 3326245) (lf 945863679390810160) (lf 3326245) (lf 3326245))) (node (node (lf 1026915284114751620) (lf 1135002771930857488) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276495052932) (lf 1135009369000837178) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803301) (lf 91269397528596) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408225) (lf 108863999754296) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033385995) (lf 878301994170105896) (lf 114362765934666) (lf 5033385995)) (node (lf 59927477723179) (lf 837755299040804892) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965201) (lf 860285396771553322) (lf 7583965201) (lf 7583965201)) (node (lf 1693423836756623464) (lf 7305793448880598712356) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1237015) (lf 1080963977066709046) (lf 1237015) (lf 1237015)) (node (lf 1387141674337452068) (lf 9298113868637915480104) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 16644751572) (lf 14093639762) (lf 16644751572) (lf 16644751572)) (node (lf 2023663) (lf 936842186350526506) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939732) (lf 1117024659922944112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107771) (lf 9297978763947629002798) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 7305739390291907379208) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 114356457701424) (lf 3424565) (lf 3424565))) (node (node (lf 8486322024707295297670) (lf 117653516124176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 117654187327560) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 7674728321559367811092) (lf 16040943787) (lf 16040943787)) (node (lf 3408241) (lf 12348915768) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p34192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46961e791a4a31f07248c7517f838a45fa894c1cb225144361d5910ca3f300fc3da464d838e19328fbc05703f547d601783d48ed320443b447d18fce1f423c1c8110f0547ce30f8644a3e3095c1b651ef83ee07e4004857503b947b602b91e503f547ae2e085b90d3147a638482a90355479e02f85c307f1479605a80b100450f561e083d4a3c7160c00c81faa3c30eac337810b064d477e2ab871f0ad5431e0a890c6a3bb0df48ec44b7879e12da8edc38d23b314d48db51d7838a00dc8d391d58aea028a8e9c1b106fa04fc0b047cb8e2e156c74284970fa61f54412881d0fba1f2c2b5818309cd471638b8535238a47460d987e902c21d463ce8750a36f06e48db4e8582861a9424b85049bab37547428dcf09823a1a2b7c5570add0f7e01c83dea39f16e42f651cd8c3618642c851cb8756042c19151c9828a008a8e3c7e1101f204440751c58aae06cc29a856aa38716e42f4517b8b4a45ea84dce1f20aa130c84d51c18dde1bdc36944b78cb612da8dfc7230da93bbe6ef8eef09863b928decc671a02130c66d50259bf24094261900ca3773d9c6f784c31f0512de07184b6a3731c8c89691a30b2146de2ab871f0ad644e41dd51b5879a18142c8437187520dc28d9c18f033204e28d8c197034a04e28d7cea7235b06ec0cc817ea357036425c51a9a346469e02981fca34b157c2b084b2a34717042de8708a343095c1b74ea7837604e26ebc6ad06e137567538dd5097e375a753c4c509863a9a896c7232259467e1e784b68baf16ac02585d7233b01c48cdc7f90e7b1f6c39e519982160ca28cbc3cb0b6e0fd28cac1c70b7207e28c9c0ab05410dce1d48372a3230ea43568372a31f1814049826ea31b1c3436342b1875a0ac28c5c5970bad462615691878c4e188c2c851858816165c1ea5183972e0af45035181838a0a4c0ef47a58fb61e928bfc5a5008a07728bec03d03ad077e01e81dea2f7011405150d58b8643528bcc0ef02c145de24381b722eb02ac39b51738e260ee28b8c5570e36121c2b646dd812a1b7402b8022a2df168c745516da2961c8438446938d1a1a4c38440818102094a8b5c1c5008207728b4ce8d0b3a416a716c219041a38b275dce4d040e3aea8b3c0e30975459639d87a0a2c7168c05151618796016405c83f8a2bf0c5486a515d8046437416e8326a2b70a3c8acc03d0145455e044841ea2ab052c0a3841ea2a7158486f9151804605140d5514f8f221dd6412877482bf155c2b6815f229b1f7c3a5c81d0e95452e35486a70b21076e7288ebf040e35a2051c1c503b5027e04f800b014507ee0e381faa293022421050d5838e43527bacf7f085e3dd28a3c6010842107400e86af0b2136ce6cf8dbd085e36ca8a2c189018d450e35585490db111662b180b908b145060448422a27f152489ec39d0db544ee2ab81b9226a15b489cc7990fcb1f9c3f25137866a44d60dc83bca26700ec0698022a2631a940a1835aa25f0ea435a912d8c321c22895c55f07521adc38451298cb6038c17251278b6201341f55125840e448e0e7806f22431d6439dc8190e75447e30f8648a23b012c038511b8d5a1c2288cc7230da5445e11081cea22b15ec2ba83f4a22702640b2816f035544461b281aa8ff720243fd510f82e60262886c679022e0c9a885c61d0c91442630f82b0a20f1aac28b41d98b460762882c087013143f62f390f38d161a4438447fd879a1ff2326c5b9046a0c6c02d81fc8c8f191c378864c8ffb181404984208ec33f0c1168ede81a7035406981aa817b43f43b04025817a00a401380251b9a00943fe90f288b318a422c42af875a0aba857c5630c52117236ec16502de02540d580d3215d1b6e36d86ed0db942be0e3809b004605940b790aea20710c47ad50fb8ac611621eed0db0355009687d85a5079200941ee51018ece1eb63ed87ac8ffb009487b47b38dd618f441188250ff91ea640b87b28e571cac3d450ff8f5243f640b87f28ed7205c3b550fb80563d9a87cc4311ec11f0e08681aa8e631cc43e147f58b560fa2397c72f0fe91eae39787aaa1ef0f2426c83daa1eb0f242d283dca1e700ac0148e4c8e6b1cd43b8476390321d8a878c5a11d191ed61e485a107b90aae1d682aa8e6b1cd43da476d8ec620643b650ef89b243b61e483dea1d7205c3b050e987920f723b7c8090edd439e0e281dea1cb036426780fca1c7032c870c7e30e87200c3a150df8222045401150dd8226043c01150db8212041c01150d98d56052c28b50d781560af406450d580be07f2869c47b0e36156405581b70ada1cde3f187370e86031a868c0d705c92b5619d832f06722b52867c1c7054609a2866c6370c6a3fea865c4391b7143260a3814b0845431637a86f302d205c40d541cf837a073a861c1c70b020b6c0ff50b7a18643248624e5ba16e432c17582f71cb5432e7cc82ed1ced432673e82ed1f39431e37a86ed04ba0dca861d0c305d60bdc72f50b59e920bdc72c48e3a16a238c15e885ca18b3f14861ce6f05e23e5a860c2bf217f0b444e64631a17e18d43188f52a17f3d5431b902ca17342e485d90bd980e11f450250bb88ea11e42308a0ca17311dc23d846517e142de7c98e6905e23ef285ac2bf05a220f2859c6f50de642c602b90af80b606aa856c2bf05a22772855c03b01f938e613f8285050e38e2854c1b90771) (ReplayFast.packedGroup 6 0xc7e18f82e4a40f17440359206a58705248c852c18dde1bdc36c52bf81e205fa95ec713071e4a4a95dc71306fe498295cc6710e114ade20992b58c2e1102959c6b106e2195632a8708a563185c14f52af8082439a956c72f0eb14aae864845ca553180c13852a78d6a0dca952c25724ba066c8c852a38e861f8c2b452a181560af4063529f808204e294ec53b0e2215b294dc2570dda1bc41b9819b24b945de1609176a5331be41b9529783721c7c2b747c38ac21f0a94ac8090f254a4e0da82c524c14a462e391f2a51f06d493047b18f621f8a946c0f701e2008a945c7cd09d14916052818924894a263f28566a50f00fc1ed528585560ac4311826ea5070624930528182c61d2c3ef8568a4ff1d7c3d3527da1c215ba93dc7750e8149e60d08138a4ef1a942098506a4eb096c3035273a1ba0ca2938c7990e9e058a937c0af088549b635b851a9043208427a526b87c6199c08184e8a4d3121c1689230a4cf042c1935265857a02ac93052638076026a930c3bb246e031a92fc6b1029a0b7c1ba525d84ae0aba410d12906e91e3e304870f0a86050434f84130d921e3c28347518ea2208292dc1430d4a0d7292cc0a50355495e0a18506a4ab0b64191525380a607ea902d2050ad945168a28162a4a316e40fd524fa46e0eea926c14b0a31492e3098440a49301ac064481f8b860fda3c7c78f103d486e90d863aa48f055435b8518a48b0d7412682aea48714dc2b35241836248e291fd235247b1e643f2856ea47706cc29c9230a4731c741dd52378e8a1e6291ac71f077548ce01b81dca4631c7c1dd922fa27215b2916c71f027e4892915c7df0e96058a914c8010c79489e04480a0a44b058c8a6856ca447184c910c3e30885487e3cd8806a43b00dc8d4521ba42615ba90cc3e3081d485e8d0807aa42b050434f84970a09484e3f28804a423187c157520f8c520aba906c5b70bd9482e149917ca41316841ec520781921d1c31e52058d92480e40487dea403438406451f1842a39528f6c7990fca477a8f4c7a50e9146e602091a98b4607728d0c04f00a206aa871c48721c645c28ccc18d0fdd4626063863b0e8f1d1c40351858c3a192a8aec03703ad451e388853b23f944de8828099225b02c415551258c3e0ab2889c0e30cb60b9a887c009002a03f286bc8090d99434e0e391b88dbb00ec36e4ebb875a47a2742c03b222538b61d5915c905b148486947cb8cc21f2a415c3ab233120a61d691888baf10142eb4827838e46a20afc1b302bd209601491249047071c8f6481d9c5a3aea2b5c7170ad5206e1d491f090331564742481780564612408c6a92259200e1d691a0810317ec04047f587861fd23f3c71f226d1f6e019910e8fb30f348a34417806601ea128c1c104a109560e0825484a7070412943c5878a105a3cec1b521ad15b62ab856c87cb0f0c1f243eb87860faa0f4c1bf03d1079e0df81e687cf0f0c1f343e987860fa21f6c3c307d912861e384a0893b0f1c24e45078ab2141a220c55d08811e6e3ce879a8e8f1e743a3418d8fce06323a7c7e70e9d1ede3f387b68f7f1f9c3df478f8fce1f623a2c7e70e891d7e3c7875e8e7f1e3c39f41058fb60412003c7db000d200640188008f7b200c3de47b190061ec23e3c8110f8d1dfe408877e8f9b20443e647af90221eba404c81d10351f5640e87d48f8b20743e24789903a1e223b9c81d0ee51fae41287ea8e67209439947d3904a1f4a3e4c8250f911ee641287b88f0f20943c34781904a1e023bec8090ef91dee40c877a8eab205c3aa4729902e1ca23e0c8170f811bae41586ea8fe3209c37547ef905a1baa3f6c8290dd51fae41186ea8ae71fb42b947558fd615ca3a9c7f10ae51d263f78572831b1d540c647338ea60632082c7490209001e39980068e5b1cb400347298e52001a8ffc1b30aae15b43ef881d10361a8436345058ab21412272c55b09c9139e2ad84e689d3156c27444438aba110a24fc3c7093d47f62ab856a8acf155c2b345698aae15a28efc1b923bd475e11791d687bf0f241ef51078abe441a8d3c1c7234d46d60e491b49baf0ea46eb51ab879e46aa8b7c5a122dd457e2e1915e83bf07140ef517d838a45f28b8c1b722e144d638f9134a2ab0f348aa5157879a455a8b3c65b22cd45061e69140a22b015488a41d9838a07628a4c3cd2291449e1e19126a2130eb488451fb807e43a2877c5a121dd43662a490d8a1e3168c87850f7808643da156c3ad05590ace1d682b283bb07140ee41d7838a075a22ec56308b909a60e4826884db0724136426b839209aa289c55f0a250f6e1e483da87b30f241ec4425879a109220fc3cd083d10761e6841ca1a3072c86844578ac6115a22ac56308a9116e2b1845a864b0eac192432987560ca2195c3ab065512ce1e784b286eb0ea41ba436f87520dba1b6c3a906d907f60e381fc83f3071c0fc41ff838e07fa137c1c904dd433e04590ce85c3072c17042e583960b9225dc3cf097512d61e784b483ef071c0fb43f787960fda27ac56109e90c8e1d58322864f0eac19342e983960ba2171c1cb05c50b9e0e582e684e3072413843f987960fe21fac3cb07e90fc61e583f087e70f2c1f94421879a1082211c3cd084512e61e784b88a37157c28d45178abe145a28ac55f0a2914662af8518a1930f3486451e78796479a8f0c34523c1)) (q (ReplayFast.packedGroup 6 0x30d463f8221224209f40e74c3f80620ea41d583ad03f207fc100801300a630d489081cf04e609f49d74c3987520eac1d68c3385c60b842c0801503fd15ce2b98cd68f5709c414a4573a74e15ca0e1c1c30ca31944668475f810e09c23a9c17d0529194668587070dea191421a849319ed070e6708c71038630e49bb823305da32d20e1c1c318924ddc11982ed1975070e217875f2752070c2fc8c3326ee08cc1768c80838710bc3af81c30c9e19443a9475f80624eec9d38c3f19ba4ee49bb83fd04024e223a9c3ab075a1d4c10081f703f24ddc009857f188a108c2848439188d1d4e9d48031274e0eac1d68753187a30cc62283fd04fa073c3ae87a507aa10e425e93b7188d1d4e01893bb274e0eac1d6805303fe15fc63e81cf0eb21cbc3a98633192e10e49cd8c988ea717542b9c3fd19c5070e217803107824eec0e183a90ae61d4c3d5875f277a08040e782ed04e609f49dc918f190208cc61953bda74e0eac1d681f703f24ddc02380130afe30f461f842107fa10f43fa53bba74e0eac1d685a90b5607fc0298c3ca7731bf41d4870707560eb41398c7d0afe181c0ff801304d131f61d483ad04e60a0c13e826b18f93386670822118e133869d38ce0a76f142404484b9084600542bf81fea24300ac202804b22414ea61d483ad26a94e260e7875919221cbc677c6330ba933861d483ad19ae338c6388d130062102c6708c87085e33bc9aac08927113386025827d19bf44840e743c398ee4e9c8fd85930b4a16841d683ab0aea07e410081ff00a60ea42bb80130af200541748c4d00120f6c68683c319c213549d48cdf084610c466e43c387520eb41388c8718e207042d583c3005232b468984cd0bf209f467e81cf0ca24d529dac5f90ea94ece2bf8420a243448403853b18f561cb29d7c26918fd4eb61358c7ea7574cac85d8bf108ce280a9d4c6fd033a133426a8516a74f0eac1d693a58b86017c0ff53a38afe004c0ff53a18026026a26dc04309b60f6a9cfd2db02c14e7622287fc87cb16ac1f2539b8a1245029ccc05507ed4e5e1d483ab01c6196c17453958b424dea877c04321dd4e4e3fd860ea7230ea41d69384a71f01142d290eca71b068c0ca8138a717022404d53898c0a09c21ecc4bd07b14e1e0bc90aaa70b021c13443eb880a16ac02583eaa6f316840d1819526f1462e1fe85ab23154e0e27593818b6e0fda9bfc3a907560b8c170937d8af200340ee537b807243a29bcd0ed26f2010c09c53798b420f7a9bbc3ab075a014c0fb5375871645ca9b9c37f0206199c16b832f062245cc3c08790a4c31c740da82d124c149fe93f81cea6e316041fa84aea6df07240e382ac895f12bc27a536d8e4a179432246558cb219529b5c66305ae0ccc18746c98d421b229b4c33b1fe14bde01191e525ed20b6160882ca6330abc158825b03de1642986c615090a0b0431e52b5815e4ad294ec6ef0dfe19123e7c5230d3e1c440d9929d072a4c323e4c1b7015a4c642b746e3815a1f3c3e487bd0fba110c3719358a6cf055435b8516a61f1c449875365a46e0ef29b1c13f26c31a841ad535f873246429aec71f26b142ce37890b305614d6e0db847125b14d660db84830add0c4e333810306254d5e29d81628f171e0c3c553558ebe1d4a9a9cf6f07fe3d8a9a8cf8b1b8e0864758534f843a39529a6c59f07a94d2e9a5934d1cd608647a2534d844e0884724534b9abe361c10d8d2ea267021c0e49132a45748ac8fe53498cc60c4a9a3c5cd16194d1608b84f481c3198434140dd81c203740d553438c1618245b94a978a6e14e42908a96a68314dc29c853115214cfe2f08646a67b0ea40a481aaa67705241b953398dda192218fd0c3063d4b96136862125c94cde31480b908b54bfe08192fea4b70dec127925aa66b4c4485b533386ba4cc41dd5235849e0dec3528143246a0d74998c7890f254cbe043826ca5870e6c961532d837248d2995c46308fa11d44fd4dd78292375a994c32f13d917c60a0852922f117be2f785750be145160d787450e9e4512963c1af08fa1cdc94e518982924b1a3c2c71b036e46220c6c1030cce06343c2831081f702d40fa82b081e703cc07d8022a4fb06dc93e80c8a64f00cc04c5325809207a2991c0f902fd4c0e3149302a6431dc4246531f85560684195531d801a027298dc60304dd2a6e29b854315354c6622093178f7a1f8a98ac3230ce60b9a989c2d706b54c4606b82e0a61f47f4986d2030d8d4c2e05680ab173d4c2625d84dca40b1c449025307a3ca0ac2982c3cf079a1452981c0b905614c0625480e4a5ff199c188528ba5161eea97ec6ef0de24bd297dc75102c54be601d8098a3ff14ec8ff52f784b20aba07fc7870e660d6c07f82d5064d4bce0f582ad05561bfc97952f583d60ac4979c1a106514bc60f183311d6d483e12b87718172483a003c0070ee14bbe39787a0a5db018c0f085c704914bae35a825f06e54ace1d492b2806b00d48d08022a5d3480c8fe52e780720f6a972c60521f54b8e02e84f10b7e0fda918c1b924613dd67ba8f5ca59b097496652e18f9a1f8296fc7d50fbd4b7693883baa5b71d3c3cc52d9815a031a8c4c613015a462296bc723223d4b5637c925ca5a749ac3e492d18fba15ba967c10d09e94b3616c8022a597014c01152c98b4617b2963c25723214b160a281470045) (ReplayFast.packedGroup 6 0x366c6d48d9f0802368a6cdcd9b206e40cc6d64d9b9b52366a819d037081a40ca6d6cdad208d40de2049036a84b50941fe83fb212d5096839840720d1508e2d681e6a843386417a8faaa83f3e9c17a8e0aa83b3ecc17a8e22a06f102c1ff90649b5b103420190369b5336b46dd83fd1b5136b620383fb1b59487611e921c988f081c623541b8caa0b9a80cd41b087210bc80c541ba00e10c480151718c0a024c2a484228e6f0b0405584870e6e45c289dc71f227550661639240a82f021c13754158de21be43695413858e0b444e154118e2e03829f3ccf327ce322a8fac3fd23e94f9614682aea6fb304c60d84711431469e029822f00f5469612b935ea2cf119457943d9a34a0f6407385610abe46f41e7916705ea32ba8d2c3d918ea12f407385610abe469c8de8c7b045a12d49be91a4a36315e40ee51a7897a039c0d285610e02157c8de8c7b079e459c8d291b1064e16048d34d09807a07721ecc3d9097a15e48d293e51a121304680540f8f5a1d72a06c0272239502e1cd86d6a813035c07e5407862a0d229f7c5c727dd50160bb92f8a80700cc043809a95eb2c342348af4a80316ac2d693f6a7ff08b48bf51a7845e469a39cd0eb0e714ff60e0827705320202631c1772155317662e8c6298df0c541714c5f8b32086c6374c5d8abe158c62e842b27de317a62ed15718b930969da8c63276a30949fe8c5a984b4fc461253fda76a158c2af9157085e31729fdc55f09ae153a9dacc2502f2157c2a784d71849438e0db90e298c307042ca93b4984b1bec37986d318c230949ff93fb27f94ffe14993fd9a2e34243618cc8a7f705dc1d34c2985ca0dd2612c7050de619146888ca3184a18cc68b4c259a12157c6128521185131866308c630abe158c8ab843118b91df614c877c904b012441253f98b5a012410a81e6a22f166488b44d38b32073a06cc4d301b147b60dc871f23da0ef29e7c5610ac64f3a93ec471015a49f29fbc5610ac631ec8f38ce6a7eb035c17353f3847248ca3f6c80f0fd90fa602685b107d14fc626a93e4a7df1c1437985630c8a12229f6d1c70d0d4fae2b0856327914fa62c082e487bf13341ef53e78abe158c0498605084943d602290f4a7cb157c2a6854f0df61bcc9f1c17d0da94f864078686a7bf15842af93caa56302bc95853dd8e0a1bcc32253db8abe158c8ab53d9a4520ef29ebc71b090e45c4909d2130c794f560c1856ea7a71c741db5229a4521e5a9e8c1b90e3e1a7c291838b26ea4a5436353cf87e60fc4004857521d14f3614c81e681b315842af80d909694f2e1e79166996b175465a806ea79301541f952dd8e221b32941c54308fe06bc387839105a24a0c96e53c78d6e05541b953c5838e0714121481f80be207a9e1c5570a6615ac9e0d1c70d05446e391911aa77f0d0419453bd844e33ba9ddc31521860b929dcc04d03cd4ede2f585ed0c3a1a4a9d7c5b923d14eb637f8642a74f1aac28953a38c0a108a9cbd2ad039d4e261138e58a6ff04d49a2c12303554aee2a6814b0aa94a7e2a68555246b052c28d51ef8b56101402583e8a3d30c540fe51d58d5a1b5267bccf7039d466e18a82e4812302440498372a2cb19e49a24d138aee15d422283f51a1b004c2104d0b84ba05441b6477d83ce0b4c3be876499fb080c0e74cf78ec61d62662cc71037e3312671c719077232043414cc5998a32b2670c01b013933760d892dc99a70a449c84cc585ea319265ac2c103cd321e34b85e699031e6c40a4c4d8e320ef2624c1b5257506fe6248c71196a4e5c05181bf07520eac1d68c811a260b84171937f0036193c2c3857904e2335c6328cfd190e0f048c084c30bf2331464f83af197a08e411d8c4d1a1a205c2d691e899a30a3c9c84cb9a1d6079a65accd70b36344a624cc8119ae31941d483ab05fa0b8463e8cc502fa312264bc0130139311e0e78c470eb930f62048c3c99030ea41d5931098fb003400d809a98ef01bc8cd85d498df18dc2ea4c39856a48d21e1c7f30ba9070e2d585d4814731dc1e180a303860eac1d69195046231c41768c39195931a688e916507a9311e39e806c987b00ac1ea916500dd070e1d583ad0b7207fc0098009232a08d465a809b07560eb48ca8235038605e465c84391975070e1d583ad232a08d411b938c81470f0c63b81c3014630f41168cbc988b0ea41d589f705ae27aa051c0a3187231146468293075e329a622c0a305260bac6624c3d838e0eac1d691ee814734346238cd7274e311461e80a318d231bc015820107560eb4038804703fe15d40ef4c6987560eb40fb800918d131be6228c4c98d30eac1d691d503f130f61fe840b1879028e62280a300563132051c73f0f4e0f5463480a298d74a7c8734c69897a31140d1819507560eb42ba81f903fe08b40ea8015027203f40d18195027205e4624cd1308723412051cc45014608b487381a3032a4a7a051c3ab075a07dc00480a284d30ea41d583ad04d64e8c1344c47988e33442cd8d0a988f16542cb8cd2988b08bc9bb41c38786070c62285990b2e31aa622ccd10b3e31ba0e1c3c3038631da61fc2bd154515ce0be809a8387070c6868573274e0ea41d583ad19c6335c61c8c69195600c461f857f188a07dc1008c47039e09cc13e93ac988f08042d587590e5e17543198c8c988b30fc2bf803107520eb4009805304e2))) (q (q (ReplayFast.packedGroup 6 0x514e33186869e333c6474384311d013c6621784391d3132d69fe8eb3046a18d475282850df20afc1688cb525963c629fec28528c20a1430490148edb07543b68e78a77b01548cb52cb8c52123a80ac2cd15711db62d0876c9e2f11c45ab476d8aee1db2789c2d1059a266a0eac5a322fa075480a828504f23c4c78b50158df21bc436a9014a22b0b444e45015a02a45f40ea9114a25b471c2b75115a8ce1ce280ac5a3205d3f76168860913913c4e2bb9467282d3bce779820d1b910b260488f1305913c662bb932e996b3c6499d8cb514960e445954f1993920dfc4db4f138df21bc436a838728c60b441c589c8996b0dcc0cd82aa8ecb0e2c59546398fc6200431c44478d2e17ba164d02d0b4639ea048c2c90122111c37c86f10daa1d92616c2c50efb0cec517476f8c1a30b23b2c633058a18345184761938a0af459344478c661bc42e386ff0d322dbca3183c386763f12164c2c9070e40c2164c091059239ec1d78e6c85931bc42bb85750df2169436a82c9040240c4a3187390c6e1d84a3b83c32872445415f83af1daa3f4c7f38fdd009a0ff4a1187670eca1eb43b783e927fa10f4786862b04c6510a1e1c6f10df21b5439c82bf07161df2164c5c70dfe1bc434c86f90daa40c416483c3088e2d0e55a8ab70b9a2aa23bec38916562984152933a8ec30ebc7f7473987160de45a14447841e089476a43c38de240c437c86d50af6514c1b98151029a516411282271b1200dc96542c9996a0b3455c837f154d02462e3857707860b24048828504f2111c39c8e3a888f0b241e180910df2169411681d5225a09e414285770ec210d49de8447085e505c7894761a82e3c42048c6330b8e0244a3887608edb39c421784351cea51bc73b47618df21bc436a8cb51cf9024631982010aee1be42d2822d0472518c806877d0eda0244a3b84210ec218a422892e48edb40343be84470ed91df6217901c8edb15dca0b87618c66408c21a946b1b1a3c442d68049017e1df239cc08704da0a94a21824485931db41e185c7059239ec2d38277007e209c72242c985921be40ea912c859308e419685770e724ef41c385a5040215dc2c9900b0ec2365ca0b90150b5a3c6414c82c928bd1ce611c85a504020cb42bb838720161d846cb9417017e3c6414c8738a77b505c9de5471a8a209140199466a8a315e42bb85750df2514418a82e5002a05340ff82a506e53bd61bc8b408edb0f0c75a86f9045a08e40ea903128c618dc77a912d0ed9519e37c912d904e38da3b6d0990eda372a223c5770aea111c8c7862b225a10823b6c577282e51bc8448f3105324ff43b693f8a8b7036c1724e3786e64cec0a880a0904f021c04e43c3a2fa0f0c3198e5d041e089c413828504f238aca298e3a904f15dca2d86f90e0a1bc436a8cb51c6e34fc4139450a8b704dc6984e5d8df21bc436a9470878745f41e18e7b0df21bc410782271c6a514c722827728b50f0ea338e5c85931ce487582c907851ce6015840b00924fe439c806ea8cf45f41c38e7a9cbb45f473d85770df21bc4a3986d91cba0de4553947528cd51e6a218d3ca8ef1be42238091084151d6043826d0c522aac3fe8e9b08262ac42a4809ea8cf38d472283730532066c1558aa29cbb39ec2bc85770df2514c722946705d22a9c1a68e5ca8e745f4a368e7aa8e32ad43068b14a8df111c8a4546d87162ae2a2ccab906fe2a9c0a49458a02b102c1fe90151b2d51ae76c8407169951a602a83f4a8b71b54a2d5467a8a20dcc18a946581be0b92a31c6f90de21b54a30c38b16e1517e9fc94231b2e013480ad015222b112c88a54538aee15d4a29545d8082075aa2dc5770aea34f402991e928a20b3465a545995720e4451a5457854a4cba65acb7106fe2d023d0c0490f3e1e9c3d090eb0e7e1cbc65a545585821752a29c2a503f6004c13654518df20dbc1b882a5289f023c1364827862a209aa26c2a504d50ba62bc8575062a47a400a82e8a787051407253bda77a0a1413b8f28a77b408413c8f148dbb071c36e4c478052311a97bd36f25ed4c668c39318831b156c0c653398df24ce2716c58d1c59367e0da8d9ea6ef1c349e153578b2a4ef2371c46d0dc51f2623887c8863f016c18f478588e61e1295bc1b326ad49960da9264a3ff0e0c8ff4827a6ee209a39bc1b70e6d47d62cb91f4a2370ea488d50b3816a42ca950c0af256d49de0a19276a4d306d4950522388d6488a90ac1b724d114a629492148ad7155c2b541f1822607c2a0cc38d2831445e0149116a77f042c9df44af8ce212ba9b1c38526c546261cc9188902f0f0440b408183820202854c71f2151458e01b9162a76b039c9da50d98abe436243bc2b5057221daa25c3a128930e9c0a48374a88f16948c05445a696085c1128d3aa88700cc04e54418a12108aa1fc04102f603f2069c0d301f950f62d985b50e1150be2a3942ea877198c18854398482168c1245437872e50d612b93c6a867021ca18c083055d50be251942aa85b006c00681750135458e11e9162a857052c28b542985f634faa13c6ff0df219748e653718b0615ec2f3534f802a04449b8514f8bfa1092823c483090211a450750378b760fd2819c059035536b623a847908ee28a20f8c1f1065136a61118229269d2f2e5e5846d1789367e15e83b5229e464a6cdcd9b1b3e40dc2028dac9b3f) (ReplayFast.packedGroup 6 0x18d478994729c7b1c448ff48b5a3ce458415546c187ea02d41554637a8fa017c31490368beb146c2a84091812217d431b86c1293238f4019857b0e0e1c148238e3f046e22e445a8e67291d38fe8238629091a411c12182a52906014c31485770aea515c5b383f5080238fa71ec22f208e00cca468033104e0aaa695c225041638ca360c6370bea02442bb8575293250e436085a10b4638f4a3392cb290e4cbc6954e3d8b4616842bb9457291215dc31482a51c7a10d4213945e8d83092c01e94390af21b0482350cda19a3fbc3198feca08f0b1c823549d80b607f2a4dd49b1b0e083c6a1549b844e083476954998c6a17d2695cd2b1c7a0ffc71f54978446082c69454959d6234f42058e8aa92713541ed4e3d9c7a3a2a71fce3f04f23a4a5b3c2c716cd5246044809c8c6b0b1c31a548f83565236058809ca91708e48ae54898b4215dc9978d2b2902521ca4484091c7b09e471e5487858e521aa44d16f1a7a10247515487856a2e52a42c15506e93c6678c8e9b1d1610b47565483a9063ac2a3ec05f03f5390e694820f1a752bd657a8aec87f318a4a3e83f88efb34ac3be82791c86101471f548384f2390a72ec09d0162397205ec5ad27f202f42ea4d2b9a7a09e46955457a8ae5202507c2c5141e118c51454819d4609e4720547f858a11845074e8f9a6e3a3c741547da32e002445a48b9833622e415554719b6237241fe8da6a7c3017427883f6a50b0d841734b67858a281231bc0910bea18dc5b35047858a0ad44ed4b6786ee411a1fccb6707f1411e19682c5140a28a40dc82b513b630b431490468c6b0b1416189ac87f318a4383870507f2458400994708c1f18d43074b678c521c1c38284f1206e004c05a92848c6f0b1c2fa46358c6e18d4710460f9c2e18cc70a45f5812217d49f08b67169a51cca3e83770dfe51fc5b787190c1e171c11b93bf138a2cdc0da83370cc640e2307c37728fa51cca3f8b6f0e32018c12189c5057a06d4593862903d62d5c59b846d066e0ee43cc87450c1d51fe37886ff0bc61a62a3ec57528fa092c12085e30b422dbc5a6833b1a5e398c7ee840928ce39a2a3ecab528fa2dbc19f85ef269551f615c8b270c522d5c2ba8b4d09f62d8c1f883e31d2951ee37886ff0d3151de386868296cf04dc5b3547586be0caa5b3d3e128ea2d9c3b085e316de0cb42e38b4d06822cdc331862916ae27149a2c719036a11b46cfccb516d12d9e04883770bea4f84a3a832d0c2209140f0834716de0f5c5938d9f13890f5e1a08b37048a078419687070df21c1415481ed054a0f5c0d681b114ba05ac9a243d78cc61c641bb857b07721e543cc87830e9e0c3c9b582d516820dd40a4815102aa053452e8b67004617c45af83d70b4d51d69f09473956a0b2c4e24b3986760cbc59c4fdd9cc63f74697547180ba4a16942911105551eb63b387ad224d4ff6a38863527f951c675886371d454f862fa93e0a8d7135494354678896017c1fa5463810a05ac050545fa2923a6a9f0c2c90c524f8431a82c90c521244752477d9d621df469e545985a226e29fec6331d414f8685c84911d454a2669f83ff1d293a3e1ff8e8e9fbb0ffc73247b18f6215ba61ec0bf187922e61b2808f25091df62028e928beb22e42fa85a30de21bfc3be86991fba2dba3bec8b9012217d43be8b6f22fa0d0459b866316de0cb41bb89c521e31c640da9039877240569f08794917322e42fa85a30dfe1bc434c8b731fbb0cec7fe4ebb8e0e1c1417282e306c2036c0d54b3b837232d245cc09116760cb431a837705a222e40dc89c29ccf068486d8e5d810e0aaa45cc2d1185a270a45ac19302e6441415547fb87c613a22facb3b0b4602441bb86f10dfe18cc2fa869916de0cec3fd86330e320cec4e282bd036a2c9c1dc86290f322d5c3a290b90c1d1fee3198b69169a06e42068c2c8beb024459d917d0c660d1c5b78341166e198c2fa47f7837230b22fac7190c660cb445a88b906ee164c30889c5057a06d459383b90c521e643c88b570e8a1efc2ae87eb0bea119c307c0ad018517d62fa80ad0c6602fc22185ab080a4d5c3f987f70eaa1fec34e860e96772cec2d190a6985310142059038967702446148b3a9c57477c89c90a8985b1c7c91e90a89677271415e8b270c522d5c23381d516751b0637c86f10d8130a631b82c90c52123c84c4b7385a2271a360c1eb054a1b04369817d01320e7c00d808518511b0615286f90e0a1bc437f83a1074e05240b986c11d752cee2d2857720b64264852842d28de42223bec34722f91b06a2d837485930afc16889b283ab05f404f409181220b240ea86c1050a2cec73c8e61058e0b145b985e30ef92dce14282791c7615dc043826d054a38ac1058e5c96770a1437886ff0b461a647e082c718591b0604882c903aa1b0459d8b73075e39ba5b9ce7916e62ad42f183c316dd2dce19c8e6096771bc40ea85770df22cec5b985a10daa182415f83af1656398c314842f2292399a65ad3ed0add2dce59d81d5075e39aa59dc6f103aa1be437f8e791cc21b5430490150bc60afc5b98b2b066e2cec3b6c1eb277d1b0637886f90dfe168c36a86991fba2dbc1e183af1ff9075619686f90de21b540ea876d050a4ff465a8b710d821b0c75990f1047e178c69f8b6f169a1024344881325122da265ac6f90de21b540ea8cb50ed9)) (q (ReplayFast.packedGroup 6 0x182313c32f21ad11ae31386290c3e5164248829708d6540437f82d103724d143f087cd28be1af427d88be8d7b1af4a8183f1137e0f8c834545f852e516423581b9268a1f84407871b2a021bfc5b985cd29061db4a2f550383d60d0c59349bb83960f3c32d8590917f26ec4da926b137d22f645e88bf0b2122ce45888b30b21540630f8e3ea93352648e246898cce040c37c86ff0f9a1e0c34454ff8ea22d8a748ce9107fe3a22a7dc5cd0ba62ad2a62c1e106251a2627392ff092a0b5432e46858d121b8434254b1907220dc2c85445a88a088c9a54765856a53ca048c0910c3e52c41628765298d2c965928ab2a97f271c15e8b28a963024430f8765245d52061a081fea5172c7415e89b8a45f52fc4e14f299e5252023b2c0910c3a187c945922f058648bc15a82c50eca024430f86f10dfe52c44ee85e129e948be048861f0df21bc4a7d82b9067248bca628b2aa45f06e438f8537245e53f619c9374a9f71d94048861f0de21bfca5885e129f60af4a7a89c6a9f71bc437f8b2929eb0d1c34c52438e22490a945d4bd056a4a2a3b2c0910c3a187ca7a876505862c7a3b2d4f50586024430f94f5067a1be437882b90fee0ddc36a8764a87f042c933813901ae135ca1f54f986ee0e2c39c838914c24cbc99d54f7817606aaa68c7170a625342945c475251553d6048861d0c3e52c42f094b6a9e70b144e754f1a976191a264c0ef099153be34486830cc62cb42e98aa4a9db26ec23489b8a9d71f843ef880f10121a0c372918ca97b11f4a5e54e987361b52a73c08b04d9539615c8e2b15652fde23a846317ed4a2e5c9846317193ca61418f288ea3040c94541618d8e1d440b054e38826405a794cf2904ea3a8aa70c6a106b14a2e1f186672515537e265851aa9bb0b0c15a8abca9b70e2c7154b2585722c92a67d4cf1551536610d82031a9d535e5a2847508c22d52a6acfed1fae0ff47e554d387163bd2a12d42520b2100481d4b459696118c5a254d1a782159aa67c2b916395336a668b1f85722c7aa66cab32997118c5554b1f963e118c59254c9844e083410c8e32a98f0ad44ec54c58daa530e1bb87f6a983152492654bf857a2c92a5ec9bb08c6270aa5dc61d091552e623e8467173952de2458646a96b1c5c2b7430d8f021e1c186829906b152ce95180c2987f30fca5882c3057226caa58cc3f13360ad44ce4c3f85960b1461f54af822e0caa974c51b0996155296ed2e925b952b6a0e931d080a4712a55c10309cd52a6247948ea3a347442b654a3890e528aa53c1eb0485529678b89c4a94711bc4dd54a1a29a47f2a4fc7171625526611382191d655076a0e8eb2a91f508475251c5a38a34fa31cc4810c711eb63d6860ea91b1c4429991fca5174a2c22154898a760e4471554878a961b5aa41c33728a50b2682382c888d711ec5928b4b0c5211ac5aa547fa84a412aa32ce890432368a6ddcdbb044e086c69b473b8e761cb26ddcea1043236eaa28c3870fed507e38f922f21514ee61f1866109d14e4e404880ca68b1c6c2b7531da83e3a528e4c3d301de37ec68e84051c05435e1c487f6a19b411c1648760a0e3102c2028e7ea0cf34dc741840b1d4118e62e68638812315f40485057917206aa77ac4690fed0f5e1eb8dbc8c731c6c31c856e96c314dc5b04ed181be06aa75dd0d70f25399e3618ff89b8f0e247154d9f86ee1b5267bc049188d32e60aa814d09712c9e08b83288fb704dc121475b99721d5a35ec2d113750fe6241871716810f766e3905707fe41c20c8d3930eb502460c890470c5212342bd80911c7e06443ed83f9208e0a04141827500ee1af43148b6728fe0f721fcc27505060a040e690470c521234823862916ce51fc1fc47db858e06421eec0330e0e1c148108f29010e0a9c3ed83dc87f315d46de90211e520a9412285a107f20f5e82483ff20cd06460c8806307ae27145a682bd036a2c9c3148b57015a11b406187430fc64d745b443d7832238fc04886ff05925164314813700ee40dc3b6848d07ad1af6019808523924c9a1ebc2c90c52521c14b8201039a164ca2f83d7048616842f18b73066e3f2c35e803119ed2d060db856f0fdb438406146bd9da23f5c307c5b127710f5e11b90cd05f604b430742a985ca0dc20c8ce3f012207340c889c5169a0af40da8b270c522d5c23682a9049609042e385e303d62dbc59b87190cc60cdc6cf42a9938a2d34314848d065a18a45ab846d06820d1c59b8b6f0cc60aa42e3934485530d1c5b78341166e15e41eb824528a22d041718ef505ae3e620c8c2c90c521234a2c82c90c52521c71f8091039a064412582410bc607ac59c8ff0832351641648629290e38fc04885790aee0cb41a38b730b9a0aa40c8834128be198c35e8e6728423aec17280b126391af638a86f90de2184436a9115204633ec84c86810d7a1fb20d6c17d282906462e68715065a0b2431494870e0e1c140d6819103260aaca0b80871d0a5194a2f8663196a504aa32c6ff06560d7c70c82fd20450aa6a2c82c90c52521c2bc87070e0a07ac1549483024604bc0d594652841521e242846b1375520e0dd809ea8e73f2c6c183ff1fad517e16889b4a8af037c94252cb83620e448b951ff8d2e169a8e2cd2705ea35ea8b0c02d039d3c4e07791c4956344c45584e678e0e1c140bb92f9023602c404281aa9c7f) (q (ReplayFast.packedGroup 6 0x4a1638387050dfe0cac0d592851da31c1c38280db1da1543638e83b8a9db08e411783288f63023ca76440f8f62103a31cc6090c7154062e6941ca9ff1c641dc54f99f560bc475254f3a04218cc80f54efa9de146a902c609240940e638c9038a9df14642548554a24700a489154ed8bfe09c2a75c5bb07e1385e1798f969c1b383470b842f1bfd2fd637c8bef8de21b5235fcbef0d7e118c5fa4e2d83e238b2540c37907120e2c54054cf86f22fa41ca8a7ea99b074c2d354cb86762f225fbc7190e3a303235fc71f0372155c37c86f10c2219843438813101620543f287eb0f36477c1dc851d06ee1afc36c8bf697df118c5f74b578e0e1be438286f1287a2d5c2bb862aa97f250c230892ea97b38aca58c51d2829405e8109005085e405aa50cfef1f963f862178fe0a8ff0e2c1e152db83620e2445392db02b9519e1c4838b15412a7e54f82bf289f0e241c58a6e953f0e241c58a9ea0db17f42105053a0da0ffc82953d58df246fa3fdc1b910c91eee1f184430f761ee43e687dd27aa1feaa12c7070e0a4446042808303553c9623e84631345283e50795011e49415e3838705054a0a9c82b4b598e0e1c145ac94e72221504e004800b0175441606f836105c13cbe02c83f49e4b283c61f4d5d8bfe09b23bec2d725fd09d63be827505063cbc79284051ab9283e2359105208e1bfc3b68629058a0b1c51789eb066e0b1c5078b52a20b187c30e846b220a0ad4a0994f3058a27441c3833b1de9504e16289d8a7db0594050531f85ce0caa95bc4cd0cb948960cd8374a20b0ad416289dc8f171e2c1ab47f18e2e1fc2717c5392449352e29d94a1256d2d662ff826a859318b41644b53858a28a2598c03d22092cbe13c8e3a964b151ca094a0f941e5142591cc8121512296a5a866127d91d860e481c703964c7a235c46b0ec222942f286ff0de253d208bc6ff03e2443408b9037137613d258fcd4b043238ba450c5bb28cd219623483e3163e15ba341c5b30bd511ae23594bf0ec2187434184f90dfe219423586f90de248bc9458b2311420d049df81f124ce52c419d90c30fee0ddc36a8738963f4c5c93748a188d62c7c4504b23890653b258fd4b10d1252f2450c9bf057a2c8a432c7610c3a11ac59288a1163e2cc44324b1f89f21a0a450cb1f299521962358b2f0c36186404888650d122282598c68309f21bfc235861b166204dc929882a966311ac04886830c3a186c1f894cf0bda2d4c30d861908d60244432833b16612d4e8fd8d9a9663186437c845f0fee0ddca27873929d65442597caaf05722c8a460d48f238a100c98e48bb87c611b47eb48a783620e241dc48a588d630fa451d42528fd1d8645d846b0ec11a0e341846b297d228658c82b9154921e60e381c5048121de2e3948290cb21942c888771141219645182b910f11a0e235922f06765334a898b5310ca1c5c30e846b012206e4a6d88c116b2229c2b787e10fba203c3dc86832822198c4528b3116662cbaa5ecb19057a26d25acc61d0c3211ac37c8b5929f253fa460d5130c36186404886ff02160d0419388c10372187437c86f1297a367c61648c191820b6ca8654e5836e11c42b754cdaa26219438b861d08d60ceca7281b9299a15bc3f0880f29dd542633194d0a9cb0cec235861d012206e4a668c2d06ee0de4a84950f16352196a898b5308d60244a72833b0e2e2194a8f8a4d0cc61a0c40987e5118714c48ef4865a9b6186c30c86ff02160d049df8327294a07c4a8a951f10ca164446190c3073e3f12a8ac3a714c20e247e254e588d60ceca72951f0572292aa72ca35154614d41c494e496a711ac5ae86190c3a1be430881b916422d4c05787170676548ca9284630ade1f743dc844108225304a8a5525a9f23bd45a3552394aa548629c8dc6aa2722ec5b48b6f16be1be4378833b29b6544c5b854db8a66536aa8fc5351b8f0cec6e3551d83620e448b9951b990251daa8cc5810b0e18aa3eac55d24ee1a943ea54b18c36186423580912962546415e88a0aa33186c30c846b012252c48e69517857a228aa8acb5308262d6aa89cb5f0a62367c7154b3389564362597cb19165e2ccc869c4632541230ea8883770c321be4a2788c307122192461c7070df21c1437f91cd21a607240e588c2aa230e241bc8a4eaa1f0ae4553550d87421ce47e2550b864e0c9408981faa9ff3bd45a8544f85b60dbca278370914f1874a6b48a5914e22948e648c3a9fe0caa460c8c111861642a84c6190df2052499d8371039209b416d801f239905862a08160a30f1c348c3550783fe0922a82c10d09fd461e0d99186aa0704fc1c09178a9ff06641ba54eb8df21bc42a586d2a94b071c0e58324a8bf17fc99752d1a38e1a128c3c3950a761fc6a7591fc8fab1f543f84b578b66179a45dc62d08d60b22344c1b90d1111ae314861f08d6024445b88bb230e540437f8b570eda2cdc27c8b6309fa2dbc5b489c5036a5294344c71f066e15bc34487e08dc302b41f186e3088613a43dc86e125a11d46236875096af5404235945f0c3e18a45b494a516ae271405686110dfe1db427d8b3729fe2d32a2fc6290c3e2da4a5289c516be2dbc0db87170ade1fa43cd86f90de21bfc3b68b37066e42a4331937706ee1b545b854598022007c0505413894e50aa8a8d0db22a122fe08187fa88d711aca0946bd83da) (ReplayFast.packedGroup 6 0x1fb43fd8717022e283c383870511c627bc9e28453117e025c04a81bb0d12436c23e806300ee008c5a0814524b122fe229847d0ff60cec229811713de28440db87fb0e2e15bc3f187430fd21e6c45f8a1f00c6030c05588a714d5287e50789ed049528461688453822e27bc9e288e30ff6283c38387051422025c04a81bb21b61a2403b953300464a340a281ab0176114c6d684932a660cec0dc8c2d29aa0ddca49817e8d13025c9e2809521b61c1c38286889423284419d87fa942328440dc87fb0e2e15bc3f4879b2a621fec08b89ef2a66124c2e68fec93df1fec196834113de265c33181b70e2e11f49e0856e917f06dc45f49ef93de28466d6953293df1fec50886f106821afc331832d0df227bc0dc8c2d29a20ddc1c58a19290e28c24f7c71713de204c3f281b9268927be1a086bf065a27ba508c7fb03720d0435f832d0e2e15bc3f48a110f3654c2508c7e1101e27bea2985cd2a6527b637c86f105261b52362c8090d89265e1688bac917f2a7c61646898d123a9c12480150db922ee7688022914b092c121807703fd1fee85687ed822e53c23e4c7ed0ad91b8638b88a48d1302549468ea68c4f0afc4c545b381c612e2271cd8b07fe3f5208bc6890dfe189c0f894a50b66171c30887c90bc218fc30c861d022e0fd43fd93bf24ce26ec45d81b5057a0ecc19d930b2a6e2ebc5cf8b9726560f8c37087bb09c6418245dc4ff097a18740da82bd132e22eca9d8b93171a473423890c3185a0de45c048bb8c3a22fc5ce88bb2a71265ea9b8baf173e2e5c99583e31fad1fee2d986890dfe189c0f887c90c3a0fd408b863f0b8e18443fd833b0c3a18443fd89972a564eac7eb49978c3a4eac0dc8c2d144a0ddc1c5866127aa288a3fdca0713ba28445158a210e3e1fea3e4c689215a54943e48b950906124c9b447c98d121f224c8d04b20d20ffc6df47c9a15a54cc2498dad26d1189e4c885c713de1784313833b057a1d461978b7c8c4f187431386f90de206d415e87511b3e27b23a8c1b5057a265c3e4838b0fee230c5bc46278c3a1d4431349efa15a0cec5ca90ad2a4a1c5c9ac87e1101e171c3424991941a1a244c885e10c7e27ba506c33b265127be30e861923f645249d594a0932342b419d85c7215a1afc331899093c73cbc27a4997857a52e23e4cb7f17722e6433183370f91264685687192a6654940dc8dad1969230e33183372071045e2d985e10c32187408b46bfaa5a27aa344cb570bc208ec11f89910d7e0d0409791f9065a1a223e4c1b729791a2630e863f0b8e0af4a5c87510d12137c27c87c916ea2e4ca848b8e8f931f243318b79117f4b449ae47c98c3a52e40da94bd207254e41e98e8305fa37fa344c2bd0c3a18fc2d985c707e21f24a9d8b7511962e4c5c8868923991f260da8e8f0f922de45bb866129791f2638c81b50cc6514ca5e903910162eac178878125fd1d4630e82bd29721844a9b95410ea223ac5cf871f0f921fdc8e6841307162ecc5998bbe8d7f26448fc8b570c7e08ec11a823f0b8e0d0430c861d141e452419682730df21bc44cb86bf13c2278c4f48ef506ee0e2c8df89ee8d7f1c64308866328a6204c3f287bf0d7e13e445f8a03118627f245fd0bb144a27645068a1724de0f4c6d9804b1d063b8c62390488d7f1c64a2988130fca22fc50181b90d7e15ba45fc71928a6204c3e886632176289450688bf143d289638c8b3a932f281c4ee8a2b14224cac0dc871f0ade3bd43ee837707161ee451992a1228628924c8cb570b8e0d044cb8990aa5306dc33194bd8e2e120c65a4a65873246fa4cbc1b5057a187419686f90c4e265c4f68377237d27b681c94bd0cc62de24cbc99714c629a4532944f1de9265ea93866316f252245bf4627857a54dc9958a6d0c4e2df24c8c5c713da0ddc30e832d132e2644a5e89e92a6a264a4f6c32d0b8e27b2509c38b071226624f6c61d132e187437c91bf132354a44f68a13131e264c77a8990942706c4a4490390cc627a24f6ca1313da28b2a94d5292a860e2c4f6ca0913de26642348626932f265c4f68a2b2656189aaa2c2bd11d5550e4c8839114251d469858b7d172e2e7c3a88baeaa830af4473553b857a23328e3c2bf10b52eb615e8b7a96af54ec8e38b9504762d5c2d985e7215a15e419685c70e0a1bfc2498dad2a4a1c5c0db812f026a048c1a08cb5291e198489482e3175a4cf422984f4aa5b0afc4e551c7941e54ec11d8b570b66179ca9990ad0af20cb42e387050dfe124c6d695250e2e04bc09a81230682523c89482e3072e052499e817f08a6147427a8567238e54b2a9fc3ef00c154ee2e3953b065a42b4a928717172a4b449ac553ba15a549419683412a760afca9f8995071252f2a9fd53d057e52244ca553d93be0afc5184b9585a22e52a93c1b12a4d54ee4c589cb2a6b06c43319526aa6754cc5025525aa6a54925d6c2bd175954d61689534975b0b445d65525aa4a28a2a9ccbab09f22e8aa9bc2bd176d54d615e8bb4aa670afc4e750adaa6642b415e8bbaaa6742b45175531914e2652a97c1b90add54b6343945313cf19844f3552b941a280c1f18a1e988f16746235529aa520af4a2755298712264aa93c3892071549615f89d8aa47003c00e809aaa2b2e4c15e8a02a74300249d0551398fa0b9a5cac2bd172952fea5f846308ea248aa87c3fd0385))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc2bb85ec9c3b19541714e119c3a38142168e10ab13004c05881fd2211561e3fe943108415616148809e8ca7195c3298708ab0719c4384865709e95606058826eaaff465c2db8f2f00be4422abec23b03b1483634b920caaf708d48e755798d5a0dd2abbd1410d6a18141b95575836a55ce1c783baa4930b2c0da846d24910d669988358aae31c9488f556f8cd619a42c84747890a1c743ce8747261955b630f936caad70d144155569868e090aab3c66f0ed93c561688f1489631c6c258556588361172ab1c7210da55586374863c896306dc243856e80eb1c8c32440738962146a000c075000201caaacc61501563b0a3fdd559158e0af44d646898ff61a22a77c3cb00aa01e48a94637a9de18dc10f82131c4d557e1f894eb2abb16fc384553386661afa5efc38b17bd2e565ca953289c7138c7ef555b87fe3d9aaacc2d1057e2672aabc81f056218a4a75555581ee03c41d691e50356051c9465553a6de008c8f28053056155464d782d11625553e10182171da555360e382b2802f003c00b807a8d7b01dc35e4ae795ce2bc2aa5c1b507752f7e1bc8bde9f771c547dd5365a6ca031aaa4c10b027141a60da9068aa8f3d747bd84c51bd554dea9b954385a20b145af554196ce26e41688b4caa7328bc1628b6eaa6f286416389bca13b427482c524f870e0e2c5a848ada49e032a455c8ab115a008aa9ac5811e5d52e6a5c8f88aa6301ec027805508b553be7a294ef1c912b9e5738aef14222682a96c3f700b243eaa95c05500f5546e7b0840b1ad9405680a83bc8087010c1ed55098c0210725bbc7950f221e0c3c38b77062154162a586daa9ab1be43768644a9831be4376947d0c8952863af8294a6671c6477ac1b91de90d762ef85d922950a7e085832a83030ad41bd824f0e3a18540c0829f030a062499941818eee1dd43c4879106ba060491c4779a5624ad43df8778a8fb176c2f0914aa8df17949e0c7250c9535be6b793c0a177535485d8fd107f63f6a18fc0db063d30e60dc8c388f97147c3e5526f8c2e49baa26c5ff28994d3e338934e964b1abc59253b78d565302593c679164d481e2e1947c895f17f4a374111822212ba6ebc39b1bad3cee2b193b69d8712149034bc99e8a3ce41fe8f3a8c6f3b0c1028e54866b528419f83348b7b16f431b4335866a2f22225c44b206d53be1048eb6a9b310ac7e447698072524a115c22b0ed21e52a64c96312da125c4ab54bd8bfa1072a43caed08f62baa8b3c053290d427684e84c31c453aa67548dd895eb2bd423d9166a97337bc2628f66a96b0cdc56841f98b7a07e26b7c2b9059a2ed26a7cd4f1add52865778337159d48fe6af8f45042a3ada90fd1b715d547c66b882211cad18ee31d923895a72b4c19b8b0ea0e73d1479c840b1abd3bbe20583ff20e518ee90f863a9c873bbc103923e9c6707240e282949a9f5324a6c8e429a8308746a04d299c66353c69d8d29042634ba6a7d1f1043e08146a751f1a3e2361a719d4a10452084410e8e32a943528471482151cd5528611082071da536d66d98427086a36d274dc427086a3a6aa43c5bd03f55046751842f1d2d47c61048d429fe73f542618ff29d53130c7544d6fa3e235bca088d2ca3e3521c8f88e26a90f08841038ec2a8a735bc10f8d2ca82308841048d40a47f3bbc10a8eb29aa734b413e8d529acb35947ae94111ac5359691f941107f6359291fd23f1ad1504620184091eb14f567bf827d1dfd4a060d99280a7832c3415f8ac4a6d34da46b48f7d08163d729b4d369080e10346b153699ade10247b15353a6a635bc6b283fd1ac54d4e9a9840508163d62967d2cf09fd480e1be9202a6533f2c6c1840b1fd94c2e70184091a45407e80f8d951b1a101c6c8501fa03e10342059004a03f4024204901e9abb0a946ae48bb839622ea75ec04b00923af22d9c65b0b654b460168d1ca4b3166c8b44ee780960124773523f87fe3daa91ec91d122e23c419b913a9edf3ce479d83ff1abd3c467b28f7107fe35c277cc87106fa245a13dc27b1df13c0e72a8f0304fa3e2a782c42b086a3d6a77ecefb04fa3932727ce4f04fa3bf271cce391e223d8c1fd8f6e9c733d747b583fd1ef909ee71c8f0504f6395a77ccef91eaa09f4725522d836648b2914c71d2452490290dcc0d066e2f1a901c13f19b94636a828138a177535420384011f8d182e38d860aa0d31c644cb83bca0c3037425a460b88f6182c90d4fbb8b9a18f278ac71d07790c3e331830e8c771c7431d4f118802101c7ac4ef5a47a44d26aacf111aaa102478a4ed183723aee38f923e9c5f44e49964d9fa43e48e265ac25702920e5c1b94c4784ae0e6414a4c2d829e53ba5d9c13704892ebe0e880790495288e1c58a23114d2eb626a938e9757117c3234b9faa364dd2186c7910f0e2ddc1864b9d8e2e44b4a0848c1825e23025a0c47d16812dfea1d8b77830e0d6a45fc2d1117d2dd62a286d296af14746e34b41836e38ba59dc533261d2cce231884c9467480c8c64a238a863aea4cbcc810d0907a602681e88d93182436446bf932e1afa510cfb71f8610bc7dd47ed90b20af446f41178fda045a50fc03301351f5629387d4822f045ca924a118e1a06d419d9375190203824f7c2fd1c311fee16887fa9017202ca3b48bf857a2ef23fdc2bd17491a2650c82bf13a5114e0db94b4822f) (ReplayFast.packedGroup 6 0x56b61e683cf2b594b7e1e583cd2c9d14a629d81b30e2214a496f91fc92e321bc4b88874acfb163401082e51bad59ee095941cacf30c740fe56778aae15744a156758dfe0ab2b39c88124da2232484c3cd079e24249368928ace323f48b2895e9667596c599566f90824594429566d8e2e159ab35ceaf05ea3ec2b34c5350a3e20c6418964b10a9599eb3389790e362602b33c7150e2e25d2b32c33311f941e6217907892e325c44be5305879a0f3c982851303361be415749718a4a25c29d3c3cd079e4e9ab31c47d08ce250a437c86f0a5e14ec4b5486f90e2148c4375661803e00440ac809a82c303bc0b0565f836e03243a187e30961596e314965aacbb0f8c371926aacb70f2c1e680b908b921f643e82cb057220f243ec835057a21f2b2cc6d90df21912b2bc3cb079a187422e5653aca60f3c1e4909b07920f2c09696559b8a41bc1ff9054a09b0f241e7849707a64132b29d64b2ca314c4293896aac9f187422a564d8dee4b3ab25c14b2609545e29e852712e140d620290349073545c41c82b51079545e1629516ac9321acb24814b129e0524487819b02762554427871f03721a94b25893b08e25772b25c3cb079a1174314861d11a220b44ab50af817242bab24c6db12b60e2c4aa86db12b64c144a783c9079a148c80c9028a6634cc489856478aea16042ec8cf4ac8b19bc19291eb2a15590e16289aaac830cec55b563f83764cf2b1ed5c5055d58ee1658988ac730dfc59d56379fe23a9417b902286b31a841ac56359d1a58ce7ea82fb1c0d58c66d69486ac5f57846ec82f31cbd58b601b952a8a1f1c242879628ac572b2415e89aeac53194c25c562780aa105ab12c2bd1579588e27c8554ac430af4562561f867638aab0ec4832c370cec3fb56198b7e0ca29ccd489147516fe2df8679273157fe0d9852523a1553e09b8d2baa9e34acaff56178a6e14c457f5615a912261a43dc833057a21eaa7bd11129ed49fe2cf927eac272b841bf8b1694630b2c5185611935e0b0c4e34f17938a3c5c5b44e81886a10ac740560da60641b4b06560f932a0af4535560d8ffa0ab293fc03124fe0f52aa8ce6905063fbaa9cd433264d28beaa882cd059628ba5b9d539058e2dcab05ca1905962beab04d3030ff953ce31894f2ac0f09e4b035595839201541e580332b29581e14c85f92846000c12956058a12154ab01c2b90596274aaf6c5872bd9580616682b90596276a579c46715e557feaa78e29041e39aaafec7230c95553e10d954eabf7187c08b55f9810e0a529d6c28f265d4c5e37793aca44702b49119317096157de0d985250ad957d639191f2a93b042ca4e55f388d61912a57c679295d57c679a82f51bdd573eae78e8cabdf1ad41ba55ed84b620a2286c6010a1a108aaf5c44520e157a68588771083d02360468449083d579e2c085790bcd344e689844521d2002400593b307e9579622283f4abc7142425c55e1abc20bd417e8f9cabc337e41788df0abbf07ac158556b8cde55aa456c1b5071a22b291bd23701894ae61ca86cc99a30df492047d7827e0e140b143ef8c3a0fbc22d47bd859a0b444d8450799a23312220c56125710d5e2c085790bd9061620986a5028649dc28387d7030a1ef422040cb827e0d5a062c0c5030a032aab0c7150f2a1e5c40788012ac21a1a3e2c7c50fbd577629084130a0f15b496f8506a1f310bc87c55db8dca0d6a387c2b70156031a364c70f0d910cce1c18332a26b0b2c19f9134840b08141038d5e9a83350475b52138582185438d84b1090e484a7f9cff31bed57662bf858705ce542a978c2b925e1575e2f28646abab17742f18590aba71bdc1b855d18b0a15f42f355cf9f460bd470353438b36165c853476fa6861dbc5b755cd8b0a15f42f455cb8aea0fdaaa6c57f0aee179a681c1c92a9933d68e6864496330eac1d682d7163133ae22293bc999f333c9ed8ceb0ac6340c215848919e957262b085632b6d333e9ee95c923f2333aae4c55f0ac6455c675842f1a05571e0439442a5bb11ecaba4b7f8e224b72405cdf109863eb23adc75b039d0cce19982d70cc61a8440587810f0e2dfaae2d207017241c289cc4b122723c52915c1b3245556de2db83f082a7054cadb55978066565aae1ca99090a264a94ac6c7252a53faae0c4552b6a43eaad8d5b108b54bee97d86c6aa3b0cdca8e55bf8d561b62adec55526cd56ee0aa86b706e156e62db9398ab6f053c01155b58336113c28d55b388aa115c37f95b1834213d2ad7c19b0a3556b6355851aa4db055493655ab8d5e1acc2c855a98c3a43ea338c5b50ce21642ad3c479142d12ce27584cb0a1251042c384b2ab4b00fc9c555a3807a0262ad0c44f1e5d567e01e809aab3b09cc04f559b80664e2aaccc03b02f2026aacbc089004556560438022ab235654ac88cd8ab2b345421b946b1a0d0f962ae855b07c9564e2ac855b019e1272ac8c4351a2933f62cf8cfc808b01142d290e6ab1b14ec1c89214aaeb1c6c2b6541f8372507a8d3c037234d55661d5866f0e114e8e1629574a6370b2c38e9558a163024c9d1507180be563278fc5df0bb21642670c66d0d3100760068ce0801f003c00e809c9e3b42c40ff4d579e3a3c7c2028d569d234c6c8388e90ab1f04dc09794acab1b170c1fa531b9a7634cc1fe8d3486cf0d9c98d55818c3e4424ac082acab17)) (q (ReplayFast.packedGroup 6 0x2bc4a7896b11ae215429887368e9b599c057874d030a253c4b5896d10aa14c4231856705a21f8c3a1935a8f5f0f2c1e786610cc65a7a0c2c7af0a42118c0c247af8e1e02bcb3887d512a91d36373861312ea25b40dc846302865772317d6670e1e02bc49d8943128e24fc2ab87cb08f6147c35288f70ace198c3f087e50fde203c19b94830c5e44ea305c2c70c1510ee1e9843a8a275934289470f90c21d344bc847d015e256429881b70ad21f8c3a1870f11d6596c4a482c526b51d3643087af0f661d3447547b392f211f405789590a6206dc8ba85688f5f2184aa2874d8b1215ec2c68583117a21843d7898112f211f405789590a6206dc2b487e90f361f8c3a187e1101e596c4a487b3102a1aec3a64815acb625244bc886108fa02bc4ac8531036e15a43ee87d3003e0044289896f24ee026c65a891c8a270f341e7851b2576144a3d9c0af07960f3cb2647af85a225e423e80af12b214c40db85690fc61d0c39b88eb2cb64d6c4a4474d90c202b44bc871f015e0f2c1e7893709fe4b3c92491650dfe227448287af11dd140e6d08dab07fa370a057c503015e25e449b88b30af6160c38f952f0fc61d0c430874d0e461ecc44e85ed00d647cc3ce88ea8e9b140c430874d12f224dc459871f2a5e1f8c3a181b909f225944c092232d0a031a3d9c50310c202bc4bc893711661c7ca9787e30e861aec3d7926911d51d3628180af12f21aec43082d105960af44c0889d0f5e23aa281c0af10e613e4281874d015e20544ae87bb10d91d3628184f912bd140e057881507960f344c1896b10b22614281874d25be250c209905d07c624ba3a6c0af0a061c8c4c18859130a19843a681b50f660ddc1bc86d90d5a245a3d9c8592d221c6419d928f20724a443f6474d815e20544b58859130a5a4428e854b10e2122c0a081af2cb61ecc0b1874d0e861fb406347b386ee46fc3568ef88a07124c057898312ea5a4cb338859130a20544b586610ab600641e4801107960f341e7892f26e217346cd906520f6422c03d83e30a06250c3d9965b022e11524c2d66312ea12144974983930611d459180af102a215438b85210ace1fa43cd8b9d037226125cec0af003e00445ce4b23815e007c0088b23173b152c04d4b238e2e260c9ac87e90f3606dc057898586761c5c36d83770771260e05789671092114c3f4879b0fba1ee440a89290d76260c4b891351109260e40a89290a4254ec19d91ec92e32124b2d87af124624cc056924a92cf11f4424490788d212044a3487387920f3c07c886f8a96137241cc1b906762e7240ac545274d1eee2928dc681c33bdc724827d1e8d02be0578985067613e44b3897d127206e45ce96a90902260a057c0e109f2205405787bb126e22cc439896f0a460e2c8db82bd10c11eee27c8661124e1eec92188318fd21e6c409c38b067642a23ddc48310a502be27c88150e2202bc41c88130fca490c22f87bb29ca12c424196ab12651eee41891de815f038427c88150e22259449b88b310de185c05787ba90df038427c8815126e21bc3f1874310c25a1415e81b7126e22cc0634873879a0f3c93696a7123a38f443948b389062182437c71126b2218240ac81512bd20e619d9476902b25e4508885881c320e427c886f11661c341c588152cb6234c46f8b2301c12056483967112be24bc4a19477102620543e8879b2772060c9ba4907871652fc3fb48b391d625e449b965b29a62522437c58d00420cb419d88eb06720cbc44e8907120920e61c58971107225c443788b3058a4e4a459c58d0af616242c188b32c3e22f2437c01f0b120f241e683cf0a3a137407c886f24da09bc982539390b238ac19d886092e316342bd801121ce00841e683cf12e249b4b5382e7074642dc9c9851d236e5a8c438539387920f3c09784dc92e30f241e793930a3a25c407c84dca72746dc4bc896b2ce20cecb47939328ed5aae96f8922ad53117c23492df1295219630b88649d870cfca4442cf859e3b0ab53c5472c95598e22f92df2cc55a9600f8011013959c61e583cf0cc2198cb38568590c225240559684ad2302b40559690ad470564a2c48f787960f3c47b9165127959be1e583cf2cdd5a861e583cf118e4594469569f92ba459447c46c58d8a1f7ab4ec32f26e95a6e46f82bf12e95a6679c8f3d085e3d1ab4bc6a10d3e244a6a4c2031a915a5638e82bf0c795a4e30986152d23250cb2d88dea497104c925539fa73e552ab47c69f0e261b1a66ec2c519b95a360cf8708864b19bc192568b82920db2a59c47d036e52ca6a5c7111a955a2644583e3110d5a1e2cf81cead0b596c47541e98b6207a2b41c6992d031bdc36a48ef836a4db447782bd065e0ef2477c8ef11d61c8ca41967f8b8e19123d7c7af2433596c2454a258cbe0cec512490783d64bcc8e5825705cd1ebe0db871f08fa15bc3f187430fc2203c3d7921900c65a0430f946f25ae59fc4c285c72906241c1a092fd223d5a0696f83c907965a049ad82bd2a7623bc6cd87230bca045c324568187920f2c4678923057a359290cc79d25be486439192d7119e1924aeb80ad022e032290cd2df07960f3c477894b1272187ca3789852cfe171ca419219120e45944b3567f8c3e51bc4c2893907920f2c6cd864b026e1bbc3b690bb066e241a456c2c5115920c628e853b0a4620c231bcd2b0c6d) (q (ReplayFast.packedGroup 6 0x13ecab3870e8d8b596c35290b9015e213442c885d09f6559c9a288530d8a2102160c2a92cb60b0405742a9815e1a94471887d0e7620f427d88d30fda06149ae87dd0f721bac46780ad07c6110c30882a88dd71bac057473b90fa238c1d983b1015e1a9415e84fb10a6216443286eb10991c3e480897525a6258a362d2e124d51a9636280af10921a94168953b1266596c16046a5815e24bc27e8925109206dc0c28ebb0d4a0e2c49c46a5909206dc0c2871f0ade0f3c387892912124364352470f8d761f743dc8849030a02bc4b888cd22ee434c49989230dd718749b645cb909206d40c2871f0ade172c3f189230e86596c3ce88cc8d8b0ce444246a5a3ba21a2305c7250bca1a62150c6150541172e0568471240253922e4c2051a81149e3ce927b2325144e717935c8a0b1be436b449b88163c8a20ad0e10f390b0630f82a9891651ba150c1e105410a6e3378328830b120c4b340fd879a0f3c42a926d108903464938497121102be05782c108be4b7ca5f40af882a02bc0c280fd082a02bc1e483cd079e034424d85552102410426181791c25034607e83c9079a410420a82c101a21c3c14d84c7122e172441c86630c150a6e20a80fd09360a6c1e982a885370f341e7908104e60f34261829b1c25126e1e690848553008400c801f002222aa14dc17928b103f620a80af01fa061628e9651274e061207ec0d1079a0f3c07e926d122e0a6c1e783cd24da4364ad686ab0582105409d80d110ce172c8df429b879e03f405783cb0a2503f620a80d1015e0f2407e829b1212126c1e982a885370b0420a80d1015e0a6c48b892f07a6141435685270a9e0e6c8df4527925e0f2c00f8011079e41344af91652cfa026a282c0af07920aa62a690548537156416080fd2cae066c05283cb2cb6034438780af003e162400883cf0e2e159c3ee87e30e86126c2a692cf09fe197c37b91652d4a026c154891f2d2e211413888c90fd606dc063829b1e590aa62c68021072e0aa224dc2c12cae066c1e5965b015e1634010801f0b120f3c24d86ad098e09b41ba86eb05c9131e3568a6489370f2cb2d80d1015e0f3c42288c909fe459415e923c81fb0b0406880af0936131c486893f01fa153c2a687230d5a53a207ec70f0e2e0f2407e894b0d3e141482a40fd81a224341608415015e00841e48011079e1ab439186d7073603f484d44c78e1e105420987af0b91126e4b5841312850b0620a80d1015e0f341e7849b123649b44b689750582532424983c907960f341e795b3128e118c20986a520790b0624d89752cce10541e783cd01a2246c936896d0a4e0b0422f85670fc21f1c26386a587a624ca160c3cf079a0f24160903f208610ac82742c1879a0f3c8408427211906160c2853d058221d224dc41501a2126c36286a50e764e9c48985271f111a96362849b01a21a9448f473b8d8a126c28e80d1015e0f2c1e7891708f648f4375d16509fd1b1624d86c5079e10541e491bb015e00849c346c5882a0f3c1e6926d2ca23e22352c6091f1d126e24d83cf0cbe02bc1e592ce8c170f2c1e7891122ca23c22e5c70f06ee3c4a24dc49b08f61c3c20a85c98676534224dc2d110b110560578955015e0344487841512b6126c4ab870f0e2a17241e783cd24da253c3dd886a8b931724468965b2312255449d88af0372184c30545c987360564b2489550a3a11ec2b39177109d126e05780d1121e10544ad86ad14ca1c3c38c80af079e0f34068890f24da253c457849b10d60504296838d19ba213a24dc0af115e10544ad83cf079a0344487926d129e007c2c4839b258609b4b2d893b0826126c162884e89370f341c38f4e882b02bc068890f0d760f3c1e6926d0a9a02bc1e783cd01a2243c936894f0a561052068c49b015e598438780d10e1a255429b886b082a17241e4817d06fe40322e4c6a1079a14140be837f2039141629b8427085e1b14921441587920f3420a449b8936034438783bf2cc9126e1e583cf22ca02bc27f4415a10a415421790a4877f1a840dc963885831474b25951681a30344b308875015e256c160854d2ca624e2160c0d12cc221d405783cb079a0f3cb269234830b150c29f895a8287406480d900b085a40a2082c73b00e1034600f80d100220f3c86c809a81a30b04068896b015e253c391853123be1f84407870f12d61c5c05783cb079e4b3c27f86ff22ca191443b88f881a30b040c280af0a42050c35285590372477c3ee87e30fa61d0c92b9277082a1d34b2d965725be029422f873301a22344934884e81a31a940a191df0fba1f4c28280d10fc61d0c2ac87230e1e02bc1df83cb079e1f2c24d84ff259e459432f86eb105e23d4b3796a1144a17242e5879d0e92019c082474d8d4a1564391870f015e24ec3e588f70cc61baa0c2c2c1030a2164245965b11be1fb405781b5030a117c387871907960f3c27f916511fa0cdc1de86178f321d1493441858e1e1c6496f8943030a185c96b88de8dd71c5c8ef87e10fba203c3f594830c2259fa317c49729550b0638780af07960f341e7874d0c5e0b044ab897512da1f2c4b184932b650b063a6862f2cb6599c38787b30ab21a943ea967111be5a4c42c86eb058211fc4008fbb125d1f5635285592cb6599c38783cb079a148423d85670fca1f543f78611092611523eac6610cc65a84416966e8f67) (ReplayFast.packedGroup 6 0x340a2c6c58d001d172e24193328b7f2cbc73d458daa46236c2c6851d0b7e172c29b852111da235439195be8b9716341ce853711d9163671983771076163446d941f0906232a2dfc58d11b623840dc9139107516360e3833b065e239cab588c48b1311ec91d4583ab9a18da188d5db062115ee31182b28ad31b3436f86ca882b10549ae452789d6207a272c603265d13860bc84978112498a207c81f0b7e20aa1f1c59f0b2e39521e7c03900f50f2e30e87250d2e192a1e4c61d069f1a5c1a743b380221ac435a8f1e869f1c9432242c1836614e423e87c8830f58043fd418587160e2454840d195f228fca448afe815f582c16882cd1349008638e93d8803f007c6c684052011007e1ff83fd1b2900460c2801f002212040c3401f8042061405780d1003e04dc7f84187890a2162057c01f015e0f241e580631b361a5c16083ff1f950616008801f125e212407ec1b722710086057802101fa13f44aa40fd803e0f241e780fd026e04b47f940fd925e0044316801f015e0f241e580fd068e3dbcb4d965b091103f649780110c5a007c2bd83c90b0622542f585d10912596c1e991e31fa2149c6d1402188be004431684912cb60d3a00cc4051f8d004607e818507960f241f180af002217946cd80210032160c1a392192a0d06161f180110042007c05783c90796240442e84fb068e258c4ba8f6f2cba0ecc47140fd826e061c057813707c6004400f83c90796179485d8bc924321fb422f80af09fa13ec010801f0e3e06e43fb856f0fc21f340c2884110a6213c1bc86670c5e03f20c2c2bd07c6008446388d32cba061430e88ce87c7004401080af0032160c49985e507c607fc4668347125e09240318849057a172a1f1c933015e55b400843cd8e4a47ca1a7c8e309c10616008936d015d00460c2834f079a0f8c4248011003201ec24580d0879b0d3c0c28019015e0f2400883cb109201ec1e6869726a50f3600f8d5e869f0d3c0c283cd0596172c49743cd8022006403d834f0042160c0fe83cd092e02ba1e6c011003201ec1a7801f07920f2c1658f6e81a3007c05783c90796366c34b8d7d01a235fa1a7c021113221fc41a8885069e117c23692df110d0d3e1a784e111290d3e44280af09f6222c44a965d07c6221a15bc0ab056e03220c2c021015e13ec27e840f113221fc4458889112a040c333855b110a007c1e683cf106a59740db8185110e595c052819b0a6215a43f087dd0fbe1f343c18733101218bc188888d24da146cad688810d36227c1a787110d8d103e05784fd003200842c181fd09ca103c293c0af0af60f2400883cf0d2e04bc0ee8e4289cb2494035884e881f02bc27e840f125e21244b382cb09c3007c1d8440f803e01ac2078859109e08348f6851d2cd1125e2bd80110d2e07746a744698a6244ea207c01f07920f2c76683ff1d950f8eb2d887c8767596c4a343b18e3e3bd21a8c29106cd0b0600f83c907963f1c2048fd6855335fc1fe8d8684ab0ffc2058fda81ff06e443240d187f6360a010c0ff015e19bc1a291e12ad60f2c1e79165003e163401084fd04aa478c30f82a9125e2494173834b29b6034449c8cb722350aa612a8019002201ec05783450796007c1e484e284ab02bc1a2866f0c1503fe07f80af068a061e00f80af07920f3c27e812d1fe6255a07fc0af23c20d141e583cf22ca163401083cd09fa24cc07f94c924da0b9a07fc01f07920f2c1e78fd91f9a0ffc6c2407f8cce18ba00fc01f015e03fc35283c9079601fc4ba871d2d26216424281870c7a171c71c93530922018cb2d88df0a4e0784ab5832f11f9061e057807f10b25a4400f89750d4a12140da84fd12aa13ec4af80ff100a09543a2896b0192125c031818684ab201c3cd87ff1012007c4ba80ff079a0f3c936891719a221c4b2593b70a3a25f41bf86c880ff03fc35283c9079601fc12a8d6480ff01fcb2d801f015e13f407f83c9079e04b415485c72376255c427921311a10aa635280ff07920f2c71c8255803e124a03fc71f003e02bc27d80ff0d4a0f241e589072a5e1f8c400807f12c624f4309863d0b8e124471c407f815e13f407f86a507920f2c1e7807f127609546b2812d2375095600f848880ff03fc352801f120e0f2c1f184891ed5007e05784fd079e13ec07f86a507920f2c00f92df1aca04b48dd8955127625341f184691ed5007e22f80af09fa03fc35283c90796122cb2d9657014a066c154871f2a5e1f8c3a1801f109e23443ce806300d64d4c2f28888803f117c057848b2cb6595c052819b05521c7ca9787e30e8610f427d801f10a649a4469401f8e3e54bc3f187430fba06e407f8ebb0aae5a9413986a5003e16241e483cb079a0f3c1e98f591eb63d7c27084970e6601fc77d8271069649b407e926911ad01fe03f85fb06a2095439a83c4855302bc27e83cf09f603fc35283c9079a257c4aa885907a63d7c24b896b24da56b448b8c4912f9061e07f86a507920f2c1e78d6b1eda0ffc7af40ff881e1a9416082a92cb659dc1d983b1065a02bc1d783cd079e0b2c44384fb09fa11b405696891116225444486e32cba15bc43f87dd0cde1ee422186e90dce13a42728187092e03fcb39440f815e1a9416082a92cb60ecc1d88835109a13ec112822310a621641f18b33081d0b06154965b07660ec435280af058242e436282d1128e)))) (q (q (ReplayFast.packedGroup 6 0x9fc41981e3107d0d5613f829710f50aee6a7864b08be224415a81c5038e353c419800f06ee0aec76842b5825607140e382b50bca234a15ac3550b0609fc0e38f49056a0a6476b458386aa003c1bb858310be24d44bb85fb89061fda2c1c00f06ee160c423885708ea586a2c1c5fb0b06072c0e28747025e04dc8e24747801e0ddc0e281c700c609142e38737836a230a2fdc1cb038e0d048e54583907e240c479827f057a003c1bb87192a961e643f2935d11f50d5609581cb038e0cb49e285e523960cec1aa432588fa0c921aac32f12050ad60e48f0e82570ad442d835510be160c09588332b9a2142095c583056a216c1aa885f039607140e385fb048a04aca8088468bf70d54ae84583856a0d542be85850b06179c9e24583838a071c2c1883286ab0ad413f81cb23c220fc2fd88370ef2078c7a4834710650ad60e581c70e6e20e41aa890323960d0415a889a86ab17ec39b800f06ee09fc0e581c70e8e472c19683412b9a0d5444b81b5076a18543cb8883100212147dd4851839607140e385cf2cf6353a3a3c5fb0e6e1d1c4254779906e072c3bc4839860a17ec13f883703c620e2425c34910872b547a448398bf620dc3a388831072121444b47478e6e16142be85e704fe0a5c0e281c7048a04dc4524737839607140e385fb23c220dc39b83472ad221e47a485c700c61d1c3bcc3071e691d1e13f88ff0e8e23ca39bc5fb106e072c8f0827f10721cdc0f1877911fd20e613f80ab001e0ddc41c81e324c223fa41cc27f0156003c1bb9261112d20de0e38ec68faf09fc007837724c91e260db80c68ef3121c47d4737912e20cc2438890849f093c39b846708f224823bbc1af0a861f5a39bc84b049e1184423430d8a721cda15ad5cd06a9093ea9182b5001e0ddc1278ed110ad093e007827f11a20c344bd894107360e7448a88b1049e1de495884110eee4edc3c4925b12d10c9629b9230861b003c1bb8ed0856b09fc15e82b5001e09fc0e581c710ae20dc15c8397073a20cc42188630d420c3441f94af064a214441c885e861b003c1bb827f065e0b5c18690a890f70ae443d42bb84fe0a5c15d887a91a709140e281c72ad2005a468c27f001e0ddc3899264919f06940d48060919b017481948cb8a6e4b72464c0930c0a09b2463c6ed0df20ecc321437b86f63b42462c32d1c5522f605b802291770e3491848b788f6435a45ac1b7167522ce1ba81ab054647da457c2c513410c2e2a3830a9157025c04a87fe879f01541e748a9847645aa44fc0cf093d22762ce8cf691331aac36a4895810a4fb2446d47b0c89222e8a4926c911308b417481dc910f164440885e68b7716ecaae48858b62013414c83ed2202183a440c33b173d0046008964690ff0044983487d802257b243bc0112ba921d6008959690e70044ad54671802219c2438c01119e9054e008815290db0044aa9486b80225302434c0112589219e008947c86bb00441ae4861802255ba42ec0112aa92166008927290ab004478f4853802222ea427c0112599213600894269093004497b484580224c62420c011251903ce00880f2907b00448994035802200d2411c011104520ee00891cc9053004441446dd80221b7241ac01122d920be0089152905b00448a5481580224372403c01121b51ffe00890de80470044011459180221642188c7950f221e0c3c383108ff700441d6943322a24c9a3f7c7fd2bd252f4a1847eda20e0e8a3eac19d2d191f2e2be85850bd91f260d98d4a8b1b06d42c647c78c2a5a522b9c0330ae51eee1cc92a48f670ddcb174205840608123d7c6ab16e91e160188cfc8dc706d498d46bd816a1af2352d0570dc5163e2c786a48ec300c4b4343ef816e0fba3a6c61f2bbd053e0da8f1480e7053c0394351810e0d423a4d59119f51cee008829704fe479239ac71314451cce0d991d08e1f06dc3e446eb87a236d2371c5ff16b11b7e19d95268d4b19cc716463d8e32520a31dc771116918de2e48e271c920844696462fa7aa39422fdc27f057a471c13f400f9c66003a234c47d08d1163615e83bc86ab07140e38637026e353a1a9c13f0a7248aa15ac2b504fd0c960e581c706860c921a6d0e124d10c2e0a581bb26450c26388856e84ff09fc2c685fb0d9a123a13fc58d061209fc352830b08e21b3442d427f8612163413f81cb038e07249b7912505561bfc30886f910b6066c3b08375108607140e481b9069a20dc163837b1dfe394413e863a869b20fc1a6832f0fed0d360e281c906ee0a5213fc309036e163413f835305a23aec2c6830904fe0d4c16881cb03923ccc1a68efe86a70d2c0e281c906161b341a98377052a18f21a9d36f0dfe1d8447f87f7066e25fc27d89312cba258213fc58d061209fc0e581c703924dbc89282ab0df2489448c430b8bf6071c0e49125128909fe0db82d11d7617ec0e281c906ee18bc485827f052a22a213fc1c503921e1413f82871c810c262c685fb12821b344b986130aba072c0e381c926de0aac42b86a50dfe1be4052819b0ec20dd447d89150396071c0e482d10e3a06d47998eff1d7e0d4c1aa830906164662366c1c703924492365d579073d1b2638993a28d8b04fc5a046a58b1a17ec36286a510ad1b162c685fb090e11cc4a046a588de212a31ec8b706f62462317c1cb03920db41b7819b0df2340a2fdc0b90c52) (ReplayFast.packedGroup 6 0x192248fc10701c92476085832892370bec752432985360ca42da85e692331b0c84c49178572276248ace4f1ee109f67298f0104fa3e1a489c59d1c49244615e89fe921f28341978bca921b0af4560462f9e5218ba485c9cf05722682484c65505c9241e415956b0b6a17b2482c601084908ae11583bc920721cc28c43b387520ecc2b14901a226491c9e548ff85fa37ba473c5630da60ea41d1415182a205360a68022824b1874341411980760464092885711ce026c0b2870891fb3dd47828f77084e3d9247dc481252d23e624183b091ef064c93c48f58756042c0d548f3a8920dba478c34325e523be2db93e091db578473e46b388321accad7845c91d7098c0a89299055d22ce0e688b30432086c6e448e7802e215c01d88410135238e2b188cd0895238639d82b291bf016c02b81aa91b7066c8aa90c90c42116a46bc0e30cb6466a46ac5bd2c7a481a069c0d311a705940d548d19c3e386c25f8e068c27023c0d542cf815a184c16748b39cb23e341108d7281b3036445948cd81b223322ddc0d90b75221e06c8886919f036470e47fb81b21fea458c0d929ed143e06c850e91530364b14489781b258fa448c0d921e5222606c937e90f70364830485f81b2560a42ec0d92835216e06c885c90af0364888465381b2194a425c0d92abd211e06c8f1c907b036490b483581b25562069c0d901a520ce06c943c902f036488d465581b21952408c0d926791f2e06c883c81bb036406e403581b200d23d0c0d925651c2606c91a08e0b0364742470181b2204237dc0d923451b7606c86dc8d27036434946f381b220d22f4c0d9225d175e06c90fc8ac7036438441ab81b206aa2b0c32d1b525114a29455f81b223341fa448989b24e3a214c5810af217aa0e1c7590e5e070a20ec1412bfd06962bc85e882f70a3c8be40d982f61074667817d083a333c2af80d9097a153a06cc1a509124fdc651842901b2011466d442988520364abe8d112802217ca45804510f64d0c0d48c4b007a489c2178c408353083c0d441a5885205ec06c81a51a220a4cabe41a58e0a4fbc37985c70c8650041f0842902f6036442f88910ac61224a4580451b3642e4425885719f20694666448982f60a4c06c41a5a6ae4bbc8fa40d9885204bc41981a507c20364214841d199e1c04633802d091213542b08d110f964b3c33e813718a208842eb4561883a333c26a85610d2e13fa244c1a507c203640bd8429083a333c66d91bd026e314444b848924fe09cc0ea41a581b215842b18c7519ce479cae493eb18f6344462e8c51040e50043e5802d279e336c8de881708161e84651417b82f631d466482fd0349122610c8ca2834b06946334197846a4eba06cc41d199e125406c885a82f705ec0cb93df195d065e0bd8caf0852065c1ecc23b033f168c68441978852158c0cb823922fe48cc2bb8d172292211a0cbc6fb033e065c1b983d9083a4fc466743d99a225004214885f1a02322c6288cdb237a0f1c01e88171112345c3cf8c7b21d6318410a93250c9e0c1417141a988161e8440b4197807a10a438281a9051e439c8be8577045a0ac49d6417b832e0bcc178817b18ce31d41ec93b4832f33240cb842982f633020cbc19701ce0b5424484290472482a214c19708523444628920b040208b463d8ca32302164c2d28d1719b618cc20580bd053210bc9f34429906e10a20cbc2d5032e0694244889198ba20de2d1918087b333040f18c74834b05ec0978cc0832f31640bd812f196505ee196817b07b2168c0cb804111221c040d2883703c20ca490e81c50df6067c8c08cc905d632bc06b931106e6097401195c9119d065e19681a502f60f6490e81970271225e6288cdb07fe339a448c32d034a05ec1ec85a3243a065c635483782f60f6441b81d9046231ea441c00903f520de0bd83d90b461c140d48c7b110608c42dc8c6703ba0be40048cc927ca07ea1ecc17b1a22309417c889118f60f649fb8cc905260694380804519b60ff48fa87a70e7e20dc8eb94ed22b920de41b8c50912305ec61282f919920a4c37981e10e0a06a465182b10c8a43320bdcc7511220bdc664841d199e05ec9fd489198ea0bec63348378452009c038940d106d220e2d1823122d521ee43d802f005630c243dcc5b004e30ea43cc20d1879212e2b184911095218e2dc85ea90bf078c9da485b8abe158424493cb1a01211e4238cda90af158c85c8c4290a313f41a4484ba1723252423c42f19e50d561aa8c10907f06e433088808f131f8c3a18788907328542998a26906f01249fb48338ac64eac2458c6c8e8f00cc04e858b802601ea244cc67195e10a617a8c74883b4f6c20e8563091210a220ec7050de6191441985630abe162c20e91f90e8e33b2419c431085a4f748fc8cd48faf002464b47cb8b3231d23bccb930a6e2e622c5c6f327b6162c3a38ced085a33523a3c4390862332a214c429086e10c4674442999da10a467c458b8aee162c2c391f910e11cd637f936c8c9714dc89d4583826e2f221aac47108e6306a15dc33b0c121cd215ac537283d093e15e82cb1589078e2d188a8825744a49364017849e07140e3812b0c3a0ad40f183550f96005c15d435583c60ad40e581c70dde0d5414f884a83c70ad40e5801723c20d5441b8d730b06078c441889109061c7c3eb41e384fe078c03588f28b07)) (q (ReplayFast.packedGroup 6 0x158a161c4cd01ca21fa142c2c3050a191c513c7710915286e26288d093e71fdc26e89f3142d12b6256854c93e7573c6ea88d105ea202a4f2c6b10b210a1616195f5050921b6004886c8e0b110433a8590858306241604285850a0b0c382822f260652da4b1c06f06ee0b1449287f71405148e0378377058a24942914705850a01bc13983a7074201e44b187da850b0b0cafa870500de09cc1d383a1050a28fc12442858586191c116828492bb06dc45a86e526ed148e2918a0292770ccc6044839943a286c4f2833313e51c1616195f504e601bc12282a304960eb44ae83a08a4738ac41c851f0a4628721eec65309b90b0e139893b144e1c1416183dd049207b45608b2328f60aba591c8f701620a5c13f8840958309cc50782af016209cc24dc03d01390f76139893b008a289c3828771045a0ab415580b52a8240dc13cc49b04f20f72382c037045e0ab404890e6858709cc49d8a270e0a0b0c15780b12b451c16139893b045a1c12237ca0b08de285a532ce211c0a102c6924a3f807a258a513c2731276288e01e8826942b03748cf43a58da2158a1b2c36502d60e924bacff9098a3f524b6c96d1c06348c1ff8e0892db25b420583fd1a3d25b668e84051bf519de33b86730b2124ee4ba896d075a01bc139803328c628541218a2302e624ec05c82a3092242e47944a258c02158a511c27328f654e250ac27312da00cc1198e5c92eb09cc507897512db091412583ad00de09ccace816b2a8225b44c242c7858e2d4a4e7c2f51f2926163b8907104e9260e748828307b925ce24888a292df398c73583fd1cc9258e14b827f0546098c4b1496d854622224b4d5cf238a102ca0e495d86ca22224adc68f0d2a158a4acc96912b2363c1fd8d8c92b3100c2049000850b4c0c245427791ee4842037c06f04e6077c2bb8959265e09dc81882791e3509de13b82851e612566139806f03be024401e94330139255604580ba929b1bd438386449287335c61b840b19850f761ee8c291b4a0ff46d7449b9aae250c24d8d5892870ff41ff8d5a8ff7047409481aa803f007c4b690008ecf0ac443f81a1011649541374705807a44da2e0d47b26d916fe2e09678887f1c8c32282c3a8f6283a152c5530aaa21cca6f42818e421b52037c273050216fc04382c3050a01bca218d3080df09cc4a182810b7e021c21f82a500de0b0c14289571ce21c1498183ff12de39ca382d44312990b0e13985bf010e0a04a3c827312860a042df8087087e255c152806f05863a2c98183ff12de3a4a161d443292901be4a182a5260609cc2df8957050201bc1428e71085e1ff473a406f84e6250c15293032a8222bc2df808728860914abf82c312ae0a0414b8e351d1634f401580491d26183c3b3873d058a01ba152c273087e16fc4ab80870502250c00782a3054a25543828e7b1ce21f2c69883ff1ce657ac2178e748e0b25541398943075a16fc1518705054a10fc4ab80870502003c1428e8b0ff61f2c69e83ff1d26207c27784930c82158c301941706d21eca3fdc28104e616fc4ab895512860a94151800f292a00cc02981330ff52556140838704e6250c2df82a512aa2d9c21f86410b7239ec4ab8e71115e178404f842f1cea18148c790c90f4246d24aacb6704e6250c2df828112ae0e1c7388e7b010e47cc39188af0c1a10e46059443118a092a4a5c1fd10d220540d5443f8b7e021c1399443087d21b600a886c887f25cc2df80870502250c139894b2606256430f8647267219244ad88af2afe1c8c99f85db12ba2554698843f017e27ea4acc28104e6550431a82450482260c1428d310812100c7388e730b4225624c1c2811a7a1024201916f12b23a4a4b9c2811cee0a14751494b8b7e0a044a182a51296191c32495710e46256c161895d1a6239dc05f8a07134207ac11a89e1066e39824aec2851a7a3a8c05f897292b7191c140895b0c8e34f4751840912b9252e140894b16ce260c4adc2851a6239dc204895a92970a044a58b66930716e469e8ea30812100c745916f1d2600fc87685e709ee207a4a5c983050a252c73c49839a7a3a8c2068eb09303066c0c9817e92ff1bdc376869892fb419c4be8d33081a3a224bec407081234ea4bbc17502da06aa4aac605084a25dc2888605231e25dc4dd83708b7f0a044aa85be92f7205c895854c92f308d48e14705810e1c1497c49619baa25824bbc0870c0a463c445842492eb50cca214973871e28224b8c4f9103d25beabf84908f9700cc029932703761fea382c0870e0a05bc02d87ca915f0b0c457496da026102c6c7496b83761f0a4b3c3ad054a16e44b34969a01e36441ff900492cf179c4b2c8610de5258e403889692c31374a9b495f807e02724aed1f91d15256e8fc8e7092b316dc6434957807e209a4a1c387050209cc73d82791c764cbc2bb88c91cea47ec4a1495584ee0a14722443f9cea10fc739494f89e20fca4a6ce79081634c2098c131023e215a4a5ce77081a34c2140c283050240c24a4c3412749251e18a93a4928b01242d68c76928710bc7384941a6720dca49fc857013924f6099893b824206aa49cc869035524de06b8022926b1b0c7ab493382821a7c97d4931abe23962497c721105a1b4a494c2fb1cb124164398904924f0bec728492593c20cdc5034923936a0cdc4e3490fa656243a490c6ef0dfe) (q (ReplayFast.packedGroup 6 0xea40d54b2f903a358a56bc4fb29d528e626290a4941f291c19b8a3893e74ca44f9840d08123f424f9cd7d080e361a4a2c2151289220e8ac81d70aea220a4f2cee3085e3ba21b3c06f06cd273e3018562930b3b44575496387622baa143cf371c920a1c7a341c98d161c940e4939107662244301941686f701bc575837b15b125861978ace92af3b44588494f919a253c0d54925a016365c205902c923722642aa491595ae0cdc58b48d5881635c245ccf531ac2102c7a5436786ce3d92457c06f122a3c441b383ff1aa519ee2da867a8f970ffc6b3426bab1209aa3b3c5e103bd18d6a2091ba8b7f3d547a7842f1e950fe63248619229223f21b3c06f1df9038603780e086cb00bc6e642c592420c9a161c59d1f1d044648d8e1881b319dc1934091825a27ca037c1110c6a0444048806f04e630fc06c861f075a50cca028697058a0d9c597921081b30fe409a812f024604dc0888273187e187c1d68365012201bc45782c30b7255ec5ba85a1032e16fc06c86410ac60d44291c8d51885036699c86490e460e9c1d0816b01b10b0e08888af0122562c1fc812f026e09cc61f836500de449498195812afe0d7c16143f984e601bc0488111187e187c00b9433280a0d9c88485b90f965274753809e86cf02d420b88f686cb09cc08881d901210a0e05c955704cb124c99b411185060d1c04885e304ca0eb4088806f04e646044f28491217218bc1a88b2f1122090445c82a712790b161d6895705590b0e8fc8c42850709941398a0f01220a0c11a82b101620684156806f1172005ca028341063a0b142d0803f058643b2162c27304ca283c0488283046a0ac405a9303232e044411f823b05890c761af82c785c6161ca0b42c584e6124485c831d2a810a0e08882c704e62dcc1628a0f04ca005c048828300c608dc01982b126060ab4aa0954d014a124485c83f90ece2834aa8428380de09cc50782652866501447b82af06ce04445b982c504820cec04885b9075a5504aa685e7282e16841af8c43139e149c40f84ef050626141d28960858b09cc048916300de08c46204265a08e04461b28091022208dc13995c7224904461b280910bca17842ed8c3b058a08d41a09303091601bc8928351260644247978273141e005c32486ef0e460e84132835f0b22044495b8b532756258a088d30304e6283c00b84ff259e0444255887f0a4600fc5a942c581220d94139806f0bca283ca1994051876176c12088f703d648448fc806f06a209cc5079433280a0eb4048959d02e605f4753918d27c20b143208c250ac50b1699b93ab2aa20c741628924984b13e41ee867a96a74eac18e436581220d949ca827300de0244090959d02ee05cc0199163198a24fa3b2c6070b210d9661d809106ca47e4139806f184a1d940518cc503c227ce09782408ecb117c1bb809f02e605dc0b58b5318790d9604887650bc2309461b8c5d012217942ed85e104e6283c3248723186e1bd40378087270a23241b2940506be31841d38c3d11ee0cb44f984552826209a4f9c06f02fa09cca028c250eca02441bb8b9f09d647e423a82c513e530f647a8889187a0902630c1bb074d317623a862e98b708641068e3098b3167c92c8eb498a3022422e4c4b8b464aba624c0850ff5028608e80a098874c74ae783ff23893106a1c9181048130f62dc8846987702442f08c36912b00ec44a4c37a30201ba597c351010e357444849e5875a1dc4314895786a222424a3c6b10d6a21da479c3a90ac622862f489e4863b0f5c1418e8e850b181c33842798d620dd2048c09100de09cc597894d0066518c49e8083013909d635b948484db1c8c32240a190ae0282048cb2f0c8e024439194bb0c890246597806f04e609b413a87250c8a02448c0427584da2cbc4a68647050a01bc1398a0f0c8a1bb461f8765063a09241d383a1008a052413a88f304f20c7c838844d02e606aa13ac27304e90c761428b2f04e61d941368647129a01bc1d383a1008a0524450831d04f12286139826d04eb01bc1428274863b122c226888884eb4cbc2bb918084db2cbc3238285128e1c94322826d29ba0c7413a8c3708950c76142827328bd09b659787250c8a186437c80170022191c1428273048a0c7445080130eca09b413a4947965e2534142806f04e630fc122824b128e0e9c1d081490682255a4a3c28504e62cbc5078c3f048a092c3b286450dda01bc13a894728950c76122824b063a07fa61bc2730fad30c6004809c9853194c8cf4c25858a531a49dcbdb12762f125e5c72511192f2639183a6973f23341fb4b9d803602ea5bac00928c6237a5b3c8df03ed2cbe1429046930b283c39385628687198ca8e431d83c2028c18e8343141e158a1d2c6cf0749255e444826984d2064ca73857f108d0a161428957165e187c436841692af0a1459788af12ae44944ab8771050a09cc838898522f609e25acc05703f921b6009886c967715542a984cb24d9255e59791f30e461bbc0378273010e0d94a218957021656140dd88f507420a8ca3a495784e601bc59780870c8e117c30f828506ee482ca0289570562353c47b8b3b2c85255e139806f050a255a5a9c8f716770cb43fb498395e24e645754957a416255c86a8983115d2cce3fb8aea965f09cc1428e3e939f39b44e78df496471c8441a4ac1836606bc4d54a3f863a) (ReplayFast.packedGroup 6 0x3cfa78fc6f710b100667e880191af93c7623c847513553c6e2a391409e2b1ab41cf4f0fa6764f1ca8445178aaa145a780cf0f1e0234ee21c8d3a9e1f3f4c7fb842d1fcd3c168f68af8957b524451041e599fa18b44858abd159e3ce46af8eb71e8a079473b802b00923c0e8ce85d4947b28f49378a369e033f3c2188fc89def215c04d490b92163bda721cef71c863ce2701c61f1c053bfe9d083f684c3098404d4efd9f6e10e47e14ef984be164277bd62513413bd615e8ac884c302241308606842f085c1118d369dd309d42a94ec19d8205e46924ee38c3e21fa76bc33906762bba760c4971d613afea9695b69d770cec5874af39e4a2bcc4d541918322073a758cd531fa653647e54ae98ba22dba35cc6030d711e3e578878f15d13aae05692bc95a30cbc5684aab95662a94557899b155259745554ea988ba122a750c51d22753a4e2db8b9e9d1342d47ab462b8ac620cc315463788b602dc928421d9ca235a410e8f3e840b18dc6578205292d0ace31482b29d0b268423e8aea98630fdc0098c309cff19b41fb42b381720aca618cc3107ed39ee95385909cf3542c8ca4e778b2e166c7fd4e7580de55ca739c8df24a139c692880152bb139b60378387236d39ae68f82e6850f01bc1434511944a10842888451035539a65878487135d3996546837d17c1391e6f18e4705ea3c1a731d347161d2b66578837f15b12a2e1c58389151529f653e839106fa2f92321c643230a41b2730cea91d1923b6232847f14151ece3d988ec9cbb42c422c4e4f82a6146a722c17302d606aa721d27f1c91347e06d8d1e943738fc8848c3e91a3426c50d88d096a72aa45a785cf1699037e06f80db16a60b8a720c9291e9138f651284229c77392c93f8f4a9c731c8434c4e2d9c5a4162512c5fd14490b7616e832a8fb341b43ec46018bfa18044ad4e358a1212d2494c9291bdd38ce11282171d4137ae2cc9396924f249c6f54e318de60e8a6b5cd6b1cd1387670e89bc9c4f389c4644e2f8a722a2a716ce23098a428a714c445276651a26f2d60d1bc91f663ec85628a6314c484942139f1a084c76345eb8afe15dc2f54e27a66e1ff2710c5350a662a2a66ac14919a938765ae848716bd379685895bb26a906962c081a495ff0dfc56e4adb95b60dfc57f4a919e7237942618f4094fb29f41bf8a909c133ee47e083fd1f6d380e07d88489beb19dc42c4dd5a40e170c31d4dcda53a21621d9c725076509f6037827c90f3012443c438d871a4a4a264c541099136d6085931e90b706ec42d4daf80de3c0a6d5c3872a2131de1c38c76863b0a4418e4269854609a243fd36f10fd21f603795f290d715dc43e46cd8d9a21aa13dc06f04f5211600b88449b0701bc8ed4829802e20a2145c06f05150a26037828885a701bc16940418082360a651c65919452cc61478b3094470a3c5114da98366451a359c6210d6523ae05888ea9b4700c49a6478580de1e1235ec1090d7901ce35780728df7078437d4da1837653ba6cec1af273d05861ca816099bb0e3466e4d978e1a4ae205ec2150179213e0e5884e88d701bc2354d9585960ec26c7cd8f1559364617e8df69b1f0b2c4de4d539aa610d47f04d539fce109c7f74d259aa634926c6d42510ae1bd43244765802e1d9264bd6031b19038619a80e1192e2aa220ac483082904460888ff09b1b269415e8abe92170b2c4854d878066026c2c5c00b0b1535761c58d5c9b0b10e47bd48159ef636e410c8e9e864f0c9ca52881481b303640e383229b0746c49fa4a1b8982286c8284d4d9a9a3cfa6bfcd83043239a26a9cd53086610dc7e94d6b84363fb26aec3891539356e386929490b3529442c4d59865e532a6abd1f921ea092a6a9cfef1f9610e47f54d4d9e8e10d479c4d4b8026465a6a1c663110133ee67d8a9d0a7a2a326a0d4b515f934ee2178fe29a633f0c7de84351f6d34967fb8fcf086a3faa68fc0df035527964f28eec9a2f3174a0f8aea9a2328ec1c88af09a071c9434c4d019476435c5754cfda93648fa566cacd066e2b8267dc53f0a86307267cc2e1269e0b8a67bc6db1132153a67acbb916f22edc1998b8499e71c34340493b9276302a426c707109933b62c386030cf6158a3b2c83b0ec933a60078ce786ba46fa66dc69706913356047827098b7316c6b68ec1040e394a667d2e90aa5333610c8eaa999736e4822840b211d332619d8b4e99832d3c19b8b2c996f219c2b145c18bca1702382c7050ac50046392801096932d1c27c8b48932f265c4094cb38baa4ab43b04caf840a3924697820d1c511b6639186d88b933a444b682fd003d08162e482050432085c6a14ca386c60b8a64bcb2d25e22c720fdc8df03f532562158d9c98b7316c6a682031a71322e5b08b5c990f0d8c42e450b8a16153263dc3910fed31de1c5838914c131d63308b48876f1c641db42858dee0a12636c8f528ae472a365c6cb074d31ae2018e7e98cf4d9c25b82748df7028c37d4c618b762e7a5b0c53116c131765788aeb0a7628ea61ec1530a292906290853914812dfe29b8b7e8a331adc28c4a838a762a0a61dc2e5289530de5878add14861c649014c25960a14b452145618ac24d2a5bfc543148519d629d8b7e8b8b19d42e245198a32146c265919e96eb187c8b348539e723cf42168f42909b214c01180dd1099218643083b296a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x242cb15801907c2117c79696210ece114c3ee87e30f721d0c51e926929122b2a12ac0e11a52027c139862d04a91d9e2228f008d5f0384323449781c2125c33bd263010602144a687fa8c87020c3fd449781c2125c124929d10562b54323809f0526158494e94d511ee442412482732b0a4e849c691b30c5a190c25783a52c0a3fcc721848b088a0062321cccf1afa0e942258018892f03841248643092e022404d803d0c8e12bc13680170aa6169c56a848b1056106433b449781c2092432191b3092e4c5c33fc82b15a9190e070824919fa19fc044864308be122c22280191a01190e4f986430e463444698467fa3663ac424bc48b0c3a53543228723199d09861d782eb1e690386130876701c2125c07c84ff002e025442086719c92122a24bc2610ece0d0e00b8f4284c3038431f87670ce20eac13091cb01ae190442e801706861784415867704be1bdc24b86068ce309841a1867f188219c46a084ff09ae125c6ac8143075e1f2a33fc2610cfe13fc26b84971e0119fe130867189f216d663e90aa88831c5c896841b8e2e19fa152c33b140d09861a18c410882005c07086410c7e1d9c1a185e10bb646cc9c6882d0482074413085b5002e13fc1ee848b0aa6026c20d82a48b6b043442f426181c2190431f938d068617842ed8767088223dc12081d1002e09842c845518f4237e2130c261144a3aa2130c6f704c111060708767068617842ed80170c8218fc8d985b5105a4e3453e85910c8218fc32980171a8213e422086710d5e39dc2a84a7d8c8218fc00b882d1a8213e427784eb0ac6289443985518aa2234453e81428f430bbc7ce45b58f423be469a43438ece0d5c2da834317aa0e649fa91cb15aa32f44834bd5868616d41d183a9120d2df6226855e920f04a408e8c928687067c47b91090b6a0ddc3b383430732241c070820506ae2df48e5882b2a920b9ca1691c096fb0d5c22f8ad505c6310c5994907920e35021a1c0e1040a23dc88485b506ee117c2e38bd506860814593882b15ce197c5be8ebb1da20cecb15434395aa0d0a5eac5b501c20e8c47b910923660d5c2db890727020fc427f8015088a2cec28c9308920f13e459384eb1c822b547f98c968b6b1d9c2da91b917a916d6070958b0ece18fc47b9109120e35142da8817033e52826a2d58b0bda168c26394a0920f23dc8848d45164e20ac48385b50b4608145738eff09c639047a3833b1de9351656a8d45033e2b54102834389c60d0a6a2c5b70bda168c1028d4109f213ac7f980d09a834e849c04c9390ae498a5becf2d036a2df25ead5f924c52df67968f6f20723bd23b3c09f0ece03c407b80f918963b8c1208c3f1087210c59384fe8ecf027c0dd88f72a921d9c56a8a1b1e9120b641686d4928323340d5855f0166008a487c32f06762f5244ac06f2515088e31e8a4c81c3088c2ed80e1002e357c6a08895052635644a08b7d0376025407c8165108213fc1f7890f192657ec32486f50abe0ebc4ac4c939aca324c4664b7d9282088c6af8d41112a03846ac828f224a28341498d8d2bf6192403a8ec126220ebc6a28d551db63e6414c830706762df2760c293218e498a6c6c9410446357c44a8d590bb635949f081291b1a498a4a0c2231abe350444a80e11ab20a3c99c8921052600f42ed85a3002e46cc47b8f4312823b04afd83af12b24e2c7a04d45817e120ca678cf51aaa0a646a24f418eca56a475f84eb19f21972760c0171e8623dc01e938b2b52243c7ba4d5f81c2088c6a08293051e34c47a087231d82005c8d98f4312822a026a0c0e1007a168c8734061900e0182111c19f01c1084654082110446082c6a240e18482225456a8ec101c12b3e33b882a81c3090407080171e8631f4490882b06ae0b940888fff086a573a44ac92110550386120809f003a06ec070811d112a00ec04e8ee30106215c61f88f515aa323a070c09f1d4e042447b82412212562c99780e086872bbc5678af1068628ea62ecd1118ba242c90f40e1848223dc50d9109040a248441580e11abe35942db83f709f213ac8dd8d409e8f26c4a3f89ae9e8b35742418a129e87025c04a8613900e3a9a045c08b0c2539ee23a8479138534d63d08e7a98d734d46358d329a6b0fec2048d349a1b215c97c4cb384ea232493642a987e20fcc2bf8d0c84ab41cc6594019803209541544f41a24a192408b8d4c9e7b11ac3244f1190ce4462287c4ed0a1d1f2e78890f91eb61f2c7b447678ece0902798c7251e5353c43224f2588be092467e8f309cff19ac73f4f0da8f6205a785c4bd233e3fca784c38b16213b561c3946c9ccf399c7ff46b993620dfc4cf436986d21ae2767d5bb0a993ae630193ac9d6f179434585df0bb21c9400b8eb90c7e224437988731d6d3ae68858f3f15e6482c6574eb79e8e3ce421c85531e85084675c82111ac139de51291409c9304547944db187f636c26f2c4f707ba4c22628c08318a1357e79c8f251abd11a64d08aeb121611a47214cb39e723adc7a28e4907c616b46594d89812637926bed6991afa3fec7e98ed51b123c3473b8d809afb35f47678fd11d963c242ca8d809d9f39dc2178fe51d9e3c2c6c0c299017935f66be842f1b013cce3fb89aa9e6341cc4b14f2d935658544d84f29816e54fa4bac9751bed273e9c889cf282d3c962048f3e9e471924885846b29ae) (ReplayFast.packedGroup 6 0x2622159ce5d056538c623582ad219938564e182d116d137e6b0488c89bab0a9ca734dc9868255226ddc34105c9364e2a484b8938b364c23d847d1389364e4e1847f16d1364607d81f50dfe216236ec1e101461b72357c3ad0d5d309e1d88c2685ef364417b8e7d05f237626c8cfc51b2239ba21fc6ef087d363629c90e29afb123c85c81109aef35dc7a442f785f60bdc6fc45518aa23f12470c6ff11c135de6f782f91ead35b668f82e09847150c61141a78326069a6b4c40520c5189687d84570c4a0fda6afd66b1c3d07e686a90af03f1310e7a28a8a946336b462147bd8f7a28c458a4d5583da21226a8d011204e0ff48034d4f86320d8c2b14d45917a116a6a0c3a905c134ee12c8c8e9a733dccaad8d729a6b2cec5404d318d824e92555c3fd1aed2a8e5518aab080e10246e448bf917e54f2360c7710d8134a6aab80b501720fca68bc82924be323a680cdff1c2a102c6904b47aa363e12360cb4720e215d43604cfd9cb23b1c1038d72984714b46114cbd8476111a095c12b05c532ee10682031a6d01860308022997342c422e4c939a9e0c546494caf91663acc9c48d3e9927526449849f593ea28aa647c73b05552cc6598902298e3083c1138d5098c72c5c587853b148d3176113821b1a71310e85e847f08f6280a620cb47240d1e263c4856693eb28b44f4833313e90c361868ac89863089c10d8d3297cb2f9416582cd140930963b890b1215d2fb65fd82d113f92fa67268f630442358a5f3c095012e008a5f2c9a105a22bb25eac315186518ee2e1805f1baa18eca404bd1a90e34024a4c94904892e0e1bc8b82968f1dc483888292a6a0aaa598cfab05e638623b3c18515021d9c46844c59bf2131480642ddacea0b7257fd48713092bce6dd8e511efa08846b44ad38e760aba566ce531f0a08846b642dd90520aac0d082dd0e752af62058d3e8fab4f1c685842286d70c5c18c836b0faa06aa555cda7081a41620fcd20703ee07e402b845c917b02cc45e4aa980ae116a53dc37914f52a8e84b904b081636fa0b8c3e127ea05c2282c6f10a092a465208c24853f0a7c1a4407380e60b820b8d4f9204505a60b88169035529f617e8e06947b16b43ad4a1ba622434432cc65926750dae0d5836b1cd5283e00a91e893e7364c803840b204d27be1c5837917c925361bc8be6922b0e2c1bc8be8915f1e0ca62485f95fe2c423b3d3c70b660dbc1b68657197116d60a585148a3716cc9e3911288d340ac178ceaf05e23ec221fc6f70dfe1c0c38240df81be0b921f0d02313de3a921bdc3392c810d364208ea6842305bc49f41c982ea05b445840e183923cc40704205a8e23bbc81d840520b1079615e8a36839303842f2819f03ca07240df8c7105da32b20e4c0e10d16005c102863f076613f40e487252ad6233c10881bb012e02547a180f1100e008c24580b701a5084610890b6840b081407085e503ca1c94ab5864922162b5c579899112c1081607085e5033e08120e4c0e10bca1a2c27d85d9002e07641f0845f0c7e30c410283b3039244941bd88af13362acc551834d26b90dee1bd8aa887c303842f281d909f61c94ab582050c92442c88f8aab15e6517c317434390e6146a143c3d3192d08462ef85d9002e0ecc71841e58422092410880e10e4a0792108c211007a03842f291a8842303843928241042207968f980e10e4a55ac32281e50c3a2b5c00c421181c2084412084fb04e6005c14381bb012e02547a1959901e205940bb8caf052a3b8c23484e31d26335c65d93a91a750a1e07084fd0b6a038412084fd09f655ac47b938d050e442475b8c9712163fcc89483359a82310a143c8f701c209042ef85d909f61c9400b882d2212081462e8d4109c5084607082110e4a21f47928646842303842f28335013e06ec10880f7023a24fa108c09f037603842f2833509fa13ec8d988f71d2608440be8a1b040a52e47b78ae48423179419a84fd0bb2177c3928017235e20b42a68873112218fc1438f2281c3038412483e104210956a6a91be8423084412a81791ffe3f5421c8ff884ab09541a18210866b0eb461f8c8e84ab0384108833504aa1c8c0bc81772cb1095610881bb2a9203843b380e110be084419a872301c210fc0be8254887f038410883350e46091c694938d037646cc47b87c3087e46bc8a1851d0a963c1443d8a90866b0384124833501c20f8219ac0e104220cd407c80f701e2318c124945d1a523b5455e47cb86760cbc5e84335842206ecaa4833501c21d9a19ac21103760cd49c691b311ee1f0c0708019173e15d419a80e103be091c50d9072866b08443e5833501ee06ec0b2809d010623d46ac433584221f2c07b833529223c023e5c211037646cc9c688f70f8603843e5885f849245f23e5cd29048e2b9a3e4cb4713fa2ff47558bec866b038412483348f4310d421590028d5f03c407b81690e761fea19ac211037605e4aa48335042205e447b86af08be038467e8a1b12c5069e0cd81a718c11d9e1248ad48cef01242d68f02892f344468b421181c219dc070824907c203841088723092e09563238645095e3c02108d1b3013e0384124849704aa2cc414994d5253a0dcc4158767042224545078a81159a04fc3e48ad28ecf2a0433fcefd1f7d0956070824904aa0f8694e867e84ab038469488f70492125c12a86472212)) (q (ReplayFast.packedGroup 6 0x11744558e928f5702e43d54a5794fa4032103c049040e337a52ac39d14a705e436d4a5184763bfa527c00f1059293600b8a4b86ba535251acd09052906462ce8190941f007417349898b42473a493d0cd126121de432814305fa3c62432ce111b8638042188dfc903b3e3c7778f88903300cc41e48058da61f9c35486a710ed12fe7b384bf1f111f9e4bf86d28fa70474108436b86d6037a3e3c5790aea283c8cd45178016025c28b84228c7b00dc11e952a8a3f20740ed840907f631ac6a48d6483b72c7c0ed44f5924e3cfa111c22314b50cc61688aed029d088e3e3851f149a26240db833114c20c243f4879b1032297411184f50fce0ec451a833726da297a27aca6109ea204c52f44f589ea088c9b6451f93120cc4111851f14be0d14337863d09ea0af497a8a4a8c7b31dc645451f931206dc1988a6110620c22198c3310c7a28d44c492971b2a1f7419f87d30a3e297a198ca4d0c7a28d44c483311b2918f640c8a5d0c7a0ec419685c10676297a31ec81914ba4a5c3f0880f0e3e1c8c4c48223057a292c4028a5f2cfe18f4526876d0cbe0cec34348199032297c316833b1c8520664c481b7268a1fa43cd87dd0fa62064526862d065e390a40cc71b0a3e26241688c772a95147e1118b2309fa1ab43558a55149e296428f881914ad20161d685c1065a256c3fb86ad1b55088e52d880514ba187c525861d14a626245b6886514be294423586110dfe1c5c9ac927d0fc21f74035880f0eea1ee451a919324de078420293bf044520165b6886514be294423586111f7620143f289890962296a5b6ca5116da294c30e847714b92db6236898890cb296c432851d1b3e2db427e8a549b3f1be4ab148659312294423586f10c221bfc4328a5d27ae171c2e894f51469219638f89890c3a294c30f8a4b036e29444328a5789f6295a3e3ca5b08fa262238ac7150e36527a38acb0d0e2a2c3a315ca250c550afe15f8d9f0f8d26a6824903d086241124d2c43920f1268e01c94931f61104e87080c481ff03fc79889ae81ff104c4d280ff09f2269a209c33b1356191c22f929d1e664a5ca6d945106ee0de41c487dd1362266c4cf89870f721c8c40b9189228618744ce89a92542268a07fc0ff135e191c22f89ab1e0a26c4391864523e618744ce929713461f743dc92b50822104c4d493b72a42261a782c0ff135e20fc4d540ff8e4a19148f9899d1e0a26c44d587111342187407f89a29e0b1c94322864708be5354a3d8281065a0ddc7994f038b6e579277fc231047a038266fc02919bd3bf60bb8f5695534e9455481fe850f0a1c4854b91801a005403d40bb809e02ea2e2c4eb0b8924464888b9089eb01bcb1d8a3483f343540fc850f09e928fe9818629147d3be67b38d7308163e3246ac8d51ec93bbe87c84391eb53b3eae590e89977021c9724c8b9da2296a480c4dd09d6240249ac9351f1d0da632a83690ac52f5e5eb8de69237246c2a74ae3845a45f24b1cdd71d9d173e2e78ae312c52c7e65d8b1e96c32d8464545bb8b760fda53dc38914f530c6a088e8288df11bc5234be998622fa2688c22d051e0aaa4c2cd1113093ba6356828095c7173c5714edba0b6372c1ff90749dab0e648ea40a1807602825b6cb6d0a6a14cc5304ec1ab9e523c21a8eb79f6a3ad417a8e2498b331648b44b6d96da150452d484783c2028caa491b3108d3aae3698f150db53aa6593956b09fd3a3e7688b5c8e6714d4399443f887e13d2731cd29184937b6124881f003d2f5e6f6840b1a352d4e1c3838914a12d0e197833b17ad2386470882a95d32d0c5a994fb15d139462c38db48b4b16949bd47eda6ce1fb262ec4d90271309e44b8c2702fe06747354c2782d623d41714c2398ba308a2e7c3b10b9d2bb62e695608b9f173c7288c268b9f174c2e78c0695c70ec47314a3b8dfa1b523c7cae315da1e3c51d4e518ba23022724c2f51f5d279e33189e69c6744ac18c95ba9b4b08547c64d33851e0ab264ac4331ec92cbe64a8da4903b2cbc40e8d330406351a618cc3128c9383e6e584391b89370e21c842f1c1d0f8e1f18e4d0b323d8a6bfc09f02ea24fa6b5c46b2bbe43326a0c1eb2605342e23590cd075a158a484cd4112112d865b0853d16d9084604f803b042112fe25f8f8296b348445ac82ac973b0b9c5ce9284999b392426e4c2b9dd20e8a10ec21d042f085c6bf421f843e38cc6b5421f9efa394410f8f3e85830b045a04c23999a370a4ccc9930a6e26625bfc6fb03fd06a62cb81a895432dfc7478a48952f308c54b8a9d0a562a520a6c36d1a160532505c2b913a9118e2318a1708ce3042231c46308fa282a54dca9b154214e46154e8f8a722c4207ac0f50db939f607886dc92ab0a8c4aa4e7585ee4fd485b48618bbe21820d4c02b03513756107960698d731ac7474ceda66a0bda611c5391845321e3fe8f0e926f1bb46434739870e1ce22c2c7131ce909a60cd826880231614008486b802e21aa2ffc5ff1ba9072e0e589369297071c4a54967838e259a142c6ff050924ce2ff8cec90c31c94430452f8a5e24ca069c03b01a506a62d681a89cef160c9a949978676265a643c6f9190d14660aa851888df2c242928b0e86ab4df41aa846e9cbb44545b84e5385ee434485b44739e2e528c4e1847316a90d5624383549c9305fc0a2814b0975390e52d8a5d01fa) (q (ReplayFast.packedGroup 6 0x5fc4b184b7075222f416c82df08a2069c2a686b7278e256c5118e52834f052439085490d5a55dc0d344518de21be422886d5253d0ece27e84fb029206ec00b86910d160ecc1cb85eb012a05fc4b180970a9a12dc40393c724da44ac44b825f08a245221d9c14903760ea427d8e930d16005c39a933727563e0423588910766251c71f47358d221a2c3bd87351f011dee00b846b0766433239ad3ab221628c2379c0e1146243347c046ef89f64f24451464d88d655049e0868b0e4a25ea307c1bb02921c941d484fd002e025404b897b100e1cd441e8ea6834f069c22a436b8caa0daa2b8c1512321036630193e10de621cc1b480d889b71bbc18c8908894b0b3451444a1a5aa200a200c719067e0b2c80a43fb93fa11f45fc41c98fae072404f43cf903e4cdc55442d3a1ea294213fc129023a3bda043d53321590206118886280032db472f80011d9202047d580871f6608242d682d31af600a4206827e85a72db400080871f6602047d582d3080e10047d18fa70fb60f3a169c2d316da397c0168df1195a0462169c0011d92021c7d985ad16da397c10480811f5609fe79a823380de37ac62f4087810e12f411992091f4508ce0408fab086a3ed2043cf35010e02047d580011d922db472f8cad04663e8c2cf8879084e35ec7d495b9277a589c22780892b36005c6d04233a72a00047648d7b01023eac05f8b6d1cbe01bc44e8fb4810f2db472f80870b3a3ed2043cb6d1cbe02047d58fa71e6a01bc0008ec9040608cc7d1804d010e4e546bd423387f649fa043c06f017e2df2040cf3500023b245b68e5f00de080c7da859d01021d5c3c291611f4643dc6f8408181023ea41698b6d1cbe3ed42ce80011d92080c037876b21d61f043078fa71a264e742228fa31e0e00c42fc8253000600148ab875b0a020aa42b884df094213ac7d6408185a609fc5b68e5f1f6a0004764820300de10bc7d191f9007e3ecc25287570ed643ac040860f28464fe47838fa7008e35ec04394031d9e08ccaca44a59f6a10bc7d184311f622db472f859d00023b24101806f22c2136c6f842d380023b2414c8f07052e0b4c7d48d8905222322169cfb5085e202c7d140938b5a1e143ac872f0eae43ac2cf820300de102c9fc9455104900063268fb31e6a2c7c7da809316da397c3268fb31e6a01bc0008fa7038635ec01c8053038e4dec973857705a63ea421889a28003024c000880b1f51000602f80011e6a071c6898fab017e35ec01f808910ea566c76782338ffe4b9c2528a6081272db472f8f350c9a3ecc10d859900de3e8c3b087590e5e10bca878fa91f4e10d4af58faa80032db472f8f350c9a3ecc10d859900de00046bd8fb50c6608cc7d187610eb21cbc2178fa92a1e3e9c0499626846700046bd805316da397c656803900f608cc7cb811905f637c2169c08910ea4504acd84a9100e2982049c0011af608cc3268fb31e6a3ed4319805316da397c10d859900de170c1fb910d274a34c414b809305a61dec3ac9161216e37c41489404800319347d98001081636047d18fa91f6a202e218946b1f6100063268b6d1cbe3ecc79a806f222e1d7439e821b000119367088c8b1e6a19347da8b6d1cbe086403791f91f4649fc2178439097a3ea47d8817d09c231f440595e30b0e4e6a326cc8b195a36ac7d390711c2e193411a920721aa57142de82af1c8a0d441488693147e2f242f74e179b563e9c02f85b907ee41c46458f3500de32b47cb910d274a34c43148351052244344488b389b570ffc6d54c8b96da322c3d94e119af637f611b8dc380a6105a645cfb5191636ae8fc8fa29b3f05dc050c129014136062058405081a3e8c7d38d131f55070e2cc8221222e10140e14d498b32070c8b04d478b320884202804b19bd31c63378e3896fb100c8914b6d98e2078e7ce81e31f2e0ebc79a4b1f8c663ed23eac81f221a34c20f1c1371af6078c3ea8fb3047645fc7d183ff16d91f560f181371af6102c58f41e3826e35ec7da87d503c63ecc2ca8b7d1f6a1f54645c439085e3ec42708fa88fab1f547ce8c719f6a0a4ca238fa3087207547d847d5826e35ec7da803d15b63ecc2ca87d516fb3e8c9ff80451e6a3b2414786331b023c1a56dc23b23511f567da859b026e35ec3ea822d1d923cd431980bd14460a6478347d5807a0ddc684817b22fa15dc79a8227087210bc7d88fa901124e6c3ea91410136202c2a390d915b52db67d38b238b4608ec9064b1fa1ea3e8a576c17316fa3912568c43d091922ce77c8205040222cc55e92070d8208040bd4abd98e23bca459c8b317d22af47594a7d8e4638fa47fcf5711fe396251dc2d1246e053a416ce171bed1aa6354927482d31b6c0b490c514751eae1ce9505250d17ae3d58a31073a1b6c0bc85eb14fa08ec41683e094fb0e7436d81790bd6003c04b8095100e3a9c11e82f6905b1eac24945dd801e1c842ee85e31059298607893c294bf1bbcb4045eb873a2fd43d58a5f0bd60a540c385a310c60ab22f5d13f23f21eac2f58493228223f252fc39d0db605e43d5828f14bb124c52dca3107c1296619c8ad094ab025c87646818e321a023d5c7ab073a122c455d339237d1eae89e854b24121eac2d18a511a110fb61f6804b009a351a3d5c39d237e295489e854b241233140ba816d012a18741ce800f0d5a1aa428687ab0356) (ReplayFast.packedGroup 6 0x37646fb8761085e1d5c70990eb03d24f341838de3000219548da42879c4a33ac10ac42f1c2508467128def272a381c2c58287085e10e427e8e131c3e562c0198f1b0135081e87a8dd88257377c10a812b0422081c703803f1a26384c119ce25292610c470f42078b32102c1034215805238642068ddf042a16b41198dee84ff0bb4000426188723892095c06f1bdd01ce894812b24da01ca114c2290a8614dc54242299c5e302a02dc1e101464e8402b805b12ed078e12186fb1149066627981211b9219ea0c7cd4b1209053637c942b229d03d60ce87d281af24d47c440d382260c8a020c12f025a034c0b7816500824abc8be8017033a50e446f86431081034e04f8041825e034c1498f5700820a3c149803b0452035c07a9409012a286c0a6848881eb08a4149819d0076078c06b8041007603d498882e7150202542c740f58082074c1478293002e00ec0c78165012a286c07a92a71be9063e02081d3051e0a4c00b819d00760b7c0c781991ded08a6069826083c7541413f41198c461aa2069c19d08aa005c020811903c6498c0ce816502de025442088cd0d790106097819d0076034c06b8d090aea08a441187fb01a600ec06b8293051e0104684857905ca0534085819d031e3bda114c0d30076035c149828f008234242bc82e5029a45fc8dc82eb0232238441581e31eae297c77c8a8a829b00ec04a933b1cfa3c7a069c03b23520bac1498119051e05344bf84fb09fa0474094836f05024e3c06981e317ca0b4c694801e81a7034c6b08f371ea622e41148afe81a7005c0ce885701a62f7c540819b26a62334420414d852605347ab826184c23d220a6c29302320a3c00b803b03c628bc0a682d3078505360a680b509410b4e149811903c60a3c01d82d3191e0ab40788bf515010b4e0ce803b096d0466169812f033a00ec08c917f096e0382169c12f05a613d60ce803b0232092425bce7d04fd0b4e16991b8896b4e8492841e3825e078c06b818703a60a3c1498017033a00ec08e812910ae09fc0b28a1b05be12262c782e685d7067408c42df86e60b7c35890d083c711a4244809502ca0a4c00b819d007603c4096812f0ff6210445e8059091a2e544ac84e305d6078a234c19d120d11560418c4888a305e41f9c4d718fa4e1a0cec19d21ee335c22a84e1193a10bc648419d833a0fcc22880a303c20eb40488186833b115426b845508d205e437e86f5033a138436a85f488d305e401d90e488ab43dc66b8455193210e464e445588aa05dc37e87070dea1c0c4734455896a115487b81bf08d112d61d684510dea1bf436b95250a6e22fa22ac4510dfa1bd41d683f30dae327ca9288bf0a6e34121f9d0f7037e0a4c1f944518e0e1bd432280a303c204b4877812f01c102f605180bd0532321463f8c830c660af462240bd87560eb435f80a308a20b5c61a8cab1952165431980bc88a30ea41d690bf170d0fce9c8819d02ee1b2a1e4d247255249321d9ce671f890dc626c92e685bf0db497582db0b220ace0f98ace8423351c70541c98a4214ac58841a7834e0ea408e8211002e069c078814907521fec07b88bd2756122c39d84fd008604bc08e812d03760e5c36e88b12ad6038402c82b303921be4a8c90d106e107261cb81491212574c0e442b38d22366c5ca8f8083930e5c1d489090ac65a2c75c8e5a834f069c249848b07920ea40a481a70916072449e80b32886069c24584930c3a05240dd83970c1e05fa0e4c4fd034e124c39281c901c2482444641c99d4e04240d38493037655240e488472ada07f20e4c72523d5069e27e84fb0376069c0e482df05660ecc6eb854d19660f3e6949336876713f415981bb034e07241d983cf0a9a1adc27d82df24da389c0be933a879f05241cd8549258655dc15343b3856613f427d8149075206ec1d9854d0e421ab463043b3839213ec0a481bb07522e7c2c0881f2ad613f40d382df0d6e56d406f42b3837613ec27e81a703920b7c0a483a902fe4a1c00e936706ee0e6c159835f0766207c5cf956b27d10ece3eb81bb003a13f427d8017266e0ecc8a088750afe18042fe9549079e1bca1d9c7d7002e189422a964f117a11ac518803d0c5e551c74742b3a6ce0acc1d990b1054d0ecea2595ef0df2450422a42b3a6ce0ea400b881f173e0acc2ba857f03be4cbca2588c7124d0b7e0a483a9096e375c16f801d096a467c35b8275249a16045cf8e2685bf12dc1d4850b0a9a14241ba8459054e2e7c466857f29ce1892153c4550bfe115a0e4c1a709fa13ec0e484b705be0a9c4b142df896e00743eb84b507e61adc13a8e2724990a9e1d981a703920a9c0d084fb09fa12dc6eb93ab02920ea40dd850b06ea1a944ad8ea725ce3e04377864c854f13ec27e84b702920ea40dd8017129e21ec50a95bb04ea16042bc8e2702fa240a0e4d3ab034e0ecc27e8149075206ec0e4893d1112253c153817f190e51ac9368d9b0a9a19349618a2309e90a9e1d48149129e4eac0be839b250e0b7a0e4d3ab034e0ecc27e84fb075206ec0d081c907360a9c94387d7127e0fcc01982df9b3623443e442a7834e05f40e4c1a109fa05241d481bb02fe321c6bf81c924da00cc2a688f70d5a4b0c153895a834f13f427d814903760e5c0bf8963096e069c643926d1dd215320d3c01703760e5c04a8097100e225c27d84fd0292)))) (q (q (ReplayFast.packedGroup 6 0x2f664f83a90b8e335c38386f5033a141c0df8cc5060e04dc32286bd052602f42058943186a0bcc61746bd8e0e1bd41d485c70c8a1bba183c3a90b8e1bf438386f50e061b5c0ce8cc5037e0ea42e387070dea0eac1d682930c8a1afc37980a319620c1c65346518c8a061a1d4c65107521af40ce81bf18a60bcc64646bd875206740df8cc50d7a1bca1d4c3a9198606740df8c57198a329c35e82ef1961141e0ce85068de70ebc62a82f319491bbe38186fd1a150ea60ce86ef07511af611d86bc8ddf20dc66246d78c8a342a1d4cc9b00de028c1d483ad037e32a40ce8cd3198a320c149829916322c6a35ec3ab19b51aa62dc8e7888af22f422b44b389d612ca106c04b0b6208349e646a589960232259c4cb1c6a006c259468d95ca0b2c4fe41e583ca262c15c898683cb0b2c0f2440d8362313210acd012616340420682148c6b18d4a5c464d84764b22108c2111ba6009c69b46438a72088a317c5b9105118962f08a4e8c47452422495a5219224f2300d087085e180482c460f813657e404f4601a8d6421c21890a28b6753b475345718a9615242d9400f801e15c2050c19d014117fe21a89a489b71bfc26d4107820e2982059c0b32ac917f602b89548beb1bf449b45d5807602640b7819d11a516b61bb87668a231bfc28845a99ce24652287c50f1851165e0ce8d0c89e716dc75f44d388fe119c5f944898912545224cc189168112264858b9509a657ec8c1848909e6126450444f389120cec44a8b9500ea0fac22f90d7131d122619d8895172a0af42448b9900ea0fac22f90d714c5134e5ca890b096f575ca5d936c895f0cbc4f04499a30654540dc848906764dd441f879912221f94a4684f913f9122615e833b071620fc4ae891109f22e3a22ad42f1401101e323933f0bb616421f5c5eb07b71c8c79443c3a9aa44621e0c0bb10990dbe21a8433084e420a182c38b071229220f9d0c30b2207cc17242ed8eea0a72130d50d2152301a119c06f1b1d085669184071a390846014802d1a41081e38c871f18110706019834700f504ae98185c3266d02369cd85090b0e023425c942d01b901360268e191c4a047c21a8e06809b013424940818b46020208fc04d09263864712946b086e387a026c04d1c26389408f842f1c0d047e08f8206809b047c6ec90f51c4a047c6ec812b0c8e288c6f185f9038202247118595009a349c6f782270c5a381c1e0802b081610e470f81e91c16543c17685ab0fe61fe421e87550e561e9420f83eb07aa142424c8e1a83d31114245412b8112047c6ec8e25009a31942d191f91c0e29448ad84351c32190409585b7088a31042f687d90d1a0382095c11f1bb2168c8fc8a5101123894703804d1a4e10d470c8641095e456c6f78c651c160ffc21c8e1f0a1a20cc2f6890b106a2d6208fc11f1c0e07a470991f91bde01bc0268d270c5a04aa0f4c11f1c0e00fc119412b9c46191c0e18d131c15047e0268d27039a38946328435085e3864709811f08160ffc7118e0b0b6e3c0c9ce93e100b21f5c9d08e450529047e6f78e25009a349c21a8e1900de244c10c8029039e10bc70984af01121d5c875872b18ca10e470f850d023e388c32085630256377c02481e91c163c0c971805912ee4e820f4c5b107d24f340f4412b9bde01bc4898e25009a349c10c8029039e10bc70984351c3210e470f811f1c461d7439e805b1e064474705411f9bde01bc0268d270c5a070c09595eb1c15013608f8e07060a013470582012c4d047e9bd85771c4a00e41ed811f28d6387a08fc01718ca10c421b8e131c320224ad29149228211244038e45061501360268e23042a37642cc8c6507a20c14705803304c2387c08f84071c32122c0998121089a25dc77b411f842a3764018804d1c46015400b862d18ca00cc1308e1f023e1d6439785d50b520fd41fb810d04223864099844d10ae20bc77b411f8066134c1398d7f03aa047c17b4305842a3764703804d1c4618b46f780310b3201bc10d84d3255a543a176c597044e47bc87f950e85bf022400b80332b36201c4bb421585da0134711836f1c0e0ff470582df1c323894245844504290b7e16f804d17550b7e16f830503a60bb40268e230786101c9bd8e06878700dc17682df04723864248804d1c46469c1918df700ee377c6f781c518ca0484099836f1c0e0ff47059619089a1afc0d5830702a235b4000436f860a0b7c0e9937a86474c0c24842df85da0134711962705bd0c168ae830505da37bc0268239045e37dc191833b16e50c8e27e84fb219a4e3c9818d2912e50b7e70583fd05bd0c166f7915d047237dc8d3806f009a4a742e093bf16710bb6176915d1bde0bb411c8df708d601bc0268305169a1704322889525fa3302182cdef009a388c3198e2485db37bc1768201045e377c712804d1c4616b42ca86330baa1fcc3b590eb1baa0a3c6f142ed9bde0a1e143890a85bf16947034287806e469c5c8828683d310f40f442d392160a1e7718be4809b4e54703804d1c32084621a8e2483d31ff46f1404d892637f471293951c0e0854320863f1bde38949ca8e07050e382c6ef82d31722166c0268dd9006e3b8c108404d8b1616c40268def00de005c10180310ec21d6c3ab8297053243ac6f181e90c0a09c4182886115aa04dc6fb42d38b6201340378c65040208f411f85db0bc2) (ReplayFast.packedGroup 6 0x1cc40e740058e9247e4687855d0ab2156c39587a90f8247bc6728d1319e24a1c2fb83c5097a10c40028d07093a134467f40a3989e1ec466c82eb023e0bf466380a319e224e42188d0692731ec4a358cd8814700cc05194908f6310bc67880890872341c2b99599198e1e8e17e804c8e6301bc65046a580de00c42ae855b0432012c1ff81cf281e0f9a0e1c0890e9210e468381c3189e38a46728041009a1a9467f84c32b261cc43d191f5243a343a0e1c4391a0e00f42cd8089013600ac3a48179009a1a9467f84c32b261cc43d181e907aa0ffc67240a38e9247e46878d1319ca09cc1498c73194218cc0e18c4f23f615dc05147478426487410081bb0e8e00cc0b588228e8f084c10081bb0e8e0a5404b882302921ec466a958b0c061f1a49bc811112924d69448e8c8f87052c0dd95c1259e0fdc22787c290ff180484a48718aee161c43f887085eb219417a8f189267219478c82fb1e01249e4f78142922737147578d4720dd24460da93649207005c39d82591205242e019816d1045241e00b807900ee1d62482c017089a01543ac4903900e06aa297c1af0a5d239e3ad8c468f73325c2f2868887d72e3c4e983eb157e2e8c24183391b290fae5d183eb11ce2e921f5c3eb17461c7c4e98b8f090613ec9ac8ba10fba4db43dc86110c3a2e6c056922091cf0fac4e988e714ce069c5c187f891cf274c16883890b11238eafd8648917701bc45d43eb971e2e9c5d183eb13a61a2419d88f887d72e8c5c78ba711c60fac1c38b2091c758744e943eb87d60e2453343eb87d60e2c5d444c189820132470c46b055e433246fce6f009a0bd617a800091a704fc1ad48cf8362088a260cf8909823e0a311cd6f2c4203fa051c0a30c450236051808c8d4b028c35240d98146036216fc0a305bd23360518aec8117028c045481981462062315c0a30c5516ee05185ba86d7028c1b541f9814607e21b4c0a306d1231e0518d6c917b028c6a741fb814607ea458c0a31ded143e051850e9153028c6f248a5814625da450c0a3128114460518510913b028c7394897814630a244ac0a31cd522460518e3c911b028c68f4889814639123ecc0a30fb1221e0518a2490ff028c499470581461c121d2c0a307490f7605183dc8ff7028c3fd487b814624f243cc0a316cd2186051896a90bb028c4b248578146237a42ac0a311c52136051894a8abf028c2af484b8146221a423c0a3119d20f605188b09077028c454483781462222419c0a310b920be05188568ca7028c32948258146212a411c0a310791f0e05187c29017028c41947ff81463cea32ac0a30ca9037605180dc806b028c01a470981461c22380c0a30e011a4e05186928baf028c2eb45638146158a0d5c0a303551fe616884871da11946077804c8c1706844f145a98146022c13843638b520d143378e39002e16a41b18ce706c61fe4ab5880b068a3a222d4c3630ffe1ce41a2866f104a55ac4058363068a19bc2d4860b104516a6ab5880b06c60d1441180a323c255ac3ff86911052202c1b18739068a19bc00b85df0ca24fd442a883b11ee16a44488603055d1946051865508d6513430e863f0ca23d42414c0a3046e2e44173885d16ea10a23ffc363034e31dc1a2866f0ffe209668187f91ead1ffe1b191e105b655ac1a2801710161ffc42a88238ff23a223ffc0a32ad60d8c1a286b51122202c2358e8886c70d8c0d383a7068a55ac3ff8c71101708c40ec43638ffe202c37686f906c5202eab583450cde0e841cf81bb234e50fcab147ff8ffe0d146388803874e069c1d047ff8146367c348834506c611ac72043638146478441a8363003a21723fcce3f2ace43323edce1d1d1d1f4e16589c88f930004179804c8f8f028c44847558dee2282098c0a30262287a005c00b0ea916662cc8a3c8f0b0e5c12b875b05291dee1cb83068ecf3504245475b845a074c0e883aa8eb3028c0dd89388eab006c69d4735a0e202046cd472f851a2562383ce7d24c51c0e11882aa8dfb355443f46fb8906122237ad29d0de7028c3918cb70c890c9e00682d9064d18962ed87230c490aa622282a88ddf122c05e845c85a7028c099883c84271bcc10782131e910a1e051893e841f1bbc09b86ef1a56169405186ef040234ac107828704163fec7e8803700f6013c2178fe505be10e47fa42879a5608043778041041e3b4c6ee915d05260be476e422597220b4a107c20f04021bbc143954e841f0804377954f041e0894b1381371d9a0ff487a8eca8de704dc377cabd1ae6369476346d7845a1f1c0ee4343833611241a146bd8bfe41f42169090854f4cdc46482a68ca30a5413d94d68c6f187499b86368a0f2b448f744f38146168c59185b7046202042de881f2b8a473c86a92070c8213bc90880d9112112863b88488875b0e241c58a788757095c68b43a98c3a13ccb27436d826e4da2183c25706da066c25041e380ee01e40a841bfabf2287a0d1c40b212906762ce85991f150656acc804c817b52ec24940a3817a028c0d192088147327c38386f5075a19440ca819d014607845d941a3832a067405181e103462ecc0ca83ab10a1068e8fc80bc832b02f40d18195037e31749ca819d193e028c0f087070dea0eb41218650837f327c38386f5075a06fc0c3864526f202f20dfc19d017a1bf437a83ab075a4de40f1419da1ea)) (q (ReplayFast.packedGroup 6 0x46240b685eb0f56042400b8bf514be533408c92f51c7213fc67c934f020e16440f785c486ab05f408484930d9a46fa13ec3a51e2209b20c0c62504a905b609781ad02da0e741cd817d06f6020c1dd9113030209f4a9b928711a109f64af84dc830305b41cd83bb22260dec0be9415073a06b40c0812f021211cc437827d091e020c05c8bd5003a283ca2185f50b0215e42eb824484fb444c2608f8106aa38747b380b9270a10cc13e44738106257a1ddc181025e24c41bd816d073a06b40c0812f00de433405c847329510dee0b68123111105b636d816d024622920b6c181025e23fc36d8181025e1ecc2b8810906820deca8281ad02da04dc1dd801d04d20b94af382448777060409781090f5617ac12282a30d12398402682fd20490dee0c0812f02120a54961801d06820b843d941ad8e46042400b81ad1e22219c9f14181821208ec0c081ad8e4609540d686448303124c5188f8121ea0424116823b04722a8c2449541073a2fd4699416d868e04220b4c37b06c60ce41978aa4821318f4084816d030205a40ec86a482d3060434b8169073606040dd810903b205b4037834906ae042c49882e7001a0a1a0c0c16d00de05a4905893102d205b4905806f1c8205a40b681810de21c8c390839b24160eec03786a71b5e0cb45ea82132c62173a353c2ad280e1a960378e40877705a40b98109073605b40c0920b0e4601bc9c294170b0e24c444a82a30172084c57a836b89223e020c0c16d02d205f41dd8109073605cc0c0917d00de0d4649883151c8106068be806f06ee084ca0a86d30c8a1a6c3558351055a24c4720892905aa0dac0528181160e2c3456f8c39158d060603793d30f221e1c0c08add133e121c9304181830244c456143bb877606b40b443bb82da01bc0b4839b0212211c8be893082db04240b68e3f14fa21f4084816d1c7e11ac0b48377002e0eec200ca4b0f8d0eee71f8a7d1e7a117c195837b0fed0cae4e182cb156505b60b4816d241624c20b6c1690736444c353810902d20ddc1cd82d522264364195816d036a0eec3c8878708021a9443783391e921a5c4288137008a324a1ddc3b5265a0ce4559432b938626dc4e09331265905b60b4839b06ee04241bd86d502da271c4de89b7076e0cac3c882d522261e1c86c9131138105b636a816907360ddc084816d167e2d745b581b50e320eec195879105aa444c3c390d922622d9236ac1690736042425e86d5222624c402281d722b252e400685791b251b560b486a782fa1302195c1090a960dec7a483492382042c498832b03b2220c7c695f515d105b6084816906ee4cb43c8878702da2ab4200893103b2084c44195f50fb510061cd8b3d06ee0b54889913121b22d6a0b6c16906ee4cb43c8878702120dec1cd854b238205b4022893105aa444c86c86a5080223e45a746a595622a9a200c10906f63d241a481b702da0114498831509f2084c2e388f918ea10020b6c10902d20e6c1bd854b1e92137488988f9076224c414f8b4508be220c293933682d304248be801d02d21b5453e88fe82d31a9c35682e70f6504261ce85eb04aa05b439886a5030e03dc078873b073a2fd40b4810910911a961ce85eb04aa1a465188f8082db1a441ce8bf50db617ac12a809702da20dc352817b0e92061c05c82ad091e42e436b8b308e93025489f80970d4a07742bb84230f5623f4398c39d0bd6095424946a5873a1a4436d816d106e17ac12a829511fe061c05c82a3042658c424783e08d230e7436d80171e8606ec485465d82161d6231ec17714a518ae22681aa87f70fec23a95a68b570e340c48cdc8b37166c6058a850a822fe22cdce2115062ff22aecc510915156e0418085106d156615494428aaf21cc9f088a50aa513ce45293a087fb47e482a843107f913460b588cc87fb083c8fc9040841f19047818445002656dc277820e87cf113441b43e585520ca600b8033100e287c482848a85bf017400a803b02ca05bc45042a98106021443d420f910e1082105c09b0236049c41741c385be1124245418f8b6e4f840dd81aa814713ac1544005800a3452046c44910f500160468749000a33c4222818f0aba155c5f84005800a31cc21780a2831f070c0c791f919b1063e046800518e6070c31e85a3038a1d241e88b2309e60384650806f031e10bc678418f8b6e179c345869127c20ca42ae8557088a3c0c44383f1031e00242c884eb0c5619745aa83ab19f1070e046800518e61d2468790f519b2102c6278133024220bc2178e2919e102360028c7319ca02340e18d0f07fa101466c85a5189d070e672808d000a31cc2ae855b0b4647ec6508cd907fe313c8b18dfd27e60a3c63c8cbf1912082c442408d8386313c1079395011a3362107c1c3189e001463983e50e561fcc1f38c790b62343c6508595041e33ba1f3c00518e6070c8d38c4e87cb00dc2ae855b07ce449c1f2804718f2343c118807a811b070c627800518e615742ad8041009a02343cf872b07ce449c1f2804718f2343c1188416811b00bc2cd874907aa10bc21c84bd098633c4683808d19fd070e0028c7309a210bc0e18cf089a315742ad804b07ce1cac3f98cd923f2343c2d593571941028e87a8cd8800b32843a4800519b210bc67880a30b3a1a940f48ce4878b01bc10c81ce800b028c014859d23f2343c11080050eae) (q (ReplayFast.packedGroup 6 0xbc6e88d1900560a9a017c08b23f2294412f8047047a3a340f48c59097a080401742a787fe31a2017c02f126a34fc74a83d50f4e1cfca06423da3f2294474691f914a208f42178e9c80db01b4245427d89de158c3798556847b47e45288eb480db4f8422684f32701011e8fc8a5106aa011c7458e831d0209f412f85db054e4f842f288e30e4608f2023c35504be135c8fc808b008e00a4968404786aa176c15393e10bca09f4471872300de47e4528825f18b2132c26b84bd011608040e787570eba1f0439e8da72096416c0269051017e033c02384df093a140421583212081011e9c0804700d90d562ed82a727c2179413e88e30e4601bc12f84d7097a022c10083550ec21d5c3e0837b213210bc1cd84bd20fe013419080cf0a02151c24e93a109be4e021cdc4cb047a41da1bdc06f24fe10d42048dca86ab176c15393e10bca09f4471872323f2097c5288355047a3a6a1aac5db054e4f842f2827d11c61c8c8fc8a5104be3a8c2178e97047b0c842a393a104790c860448553083e113c452431da09640ec2018da6854f179413e88e30e4657ec03791f91242097c26584d714a2022c2e3831d064256c4b27845b11ee0d04153899108f239ec23a8a2b13ce1d4c36f8992854f0a9c85882910a8e256462183e0864347e4045831d2756264218ec27d00de47e45288c5901160804244933727560c742f2827d275612242f0957b03d635647f8431da66e44943fe8db318623b9c66f427da3f2097c25e8a510116080413e8d65063a0c8413982a703aa09ea190cf811ece10d493f8e56863b4eac7c0427d8bb6097c9f0827d09f20ea49c0844f09e509f62ed825f09f20fc212fd1f914a2022c2f085e50bb6080413e825f09160c743918320863b122c49093ab09fe15542a692bb037621842af860b0a1212ac3b288fd1b6630c462c85fd00de3b9c4c88cde84bf09f42f284ff0bc2176c00b861d04be19041bd85630e0a13bc18e86b301ba153213ec5e10bb6005c43988670a99097e30e84ff12424ce488583ef0e4615542a687c309d61424b27423d89f24e020f1c9990a72150c516408b826601dc03c85e105524e5404580170c3a187c1e0408b83c6022c03a807900ee005c1548023046e24849df812d047e08f42f2825f09fe04441fd827d12ea12b47f9427d9ab22834241890e84bf08fc63e823d046e24849df85e504be059c26e829101c6237c13e890e84bf05f417b41e38116248411b93bf047e08f42f285c7025a078c17b837706aa01bc12f89c7124626d44e188c30aca38aa1aac23d047e022c09681e305ee4e541bb8355047e17942e3825f1246353212fc25f0e6e2d3c2418b6a84bf2cb42418b3483c704b40458107847e08f4088408b8116156205dc04f1111022e03c81330116041c11f8121025a01dc11e93950c7e19042f085db002e0aa401180bb0ca613b42c88563110e180c1cd4107846e08fc593863f0c82178442383ab04bd02ee08388b08117179427f863f0c824e5411b823d011602ec1dd408b824204cc096807700f2005c2c386530caa0f741fc808b004603940cd81e3221209c21fcc29507bf0aa42b943bb825a08f49ca8641047e17842f285db002e164433d8871110e0e6e14a82a90ae624ca05dc12d046e08fc11e85e10bb64efc33986f701760a1614882f68177005c567886b02660a543b282a9017631b212fc0170bb6178432086550b22242442380df003617a412f82850177112405d437b89fe13b4329884b0a16158a1b2c2fb00990d5613985588643238c1fc41298d7a26a208ec86910790286094811d105e1c1c02bc11d025220bc00b80a10baa015c420431d89161acc2a7427d9c8204449d584750941099e083802284c70aa450f425585a2189a117c2cb1de9077e71f818704ae0a520d6c319064209020bcc5bb1ac905b6055891082cf46bc8d68981120d001600287ea823304641b28e4c823300c40168de6821f01044c0410982123dfc64a8f86821304247ae84371ec1042621a8d8481bb0374084810f02da0e742f584f51aed0376084810f02da0e742f58255175e037400b8a5f1c7213d404a8f4305ee201c24994ed1462021c7f8410f821e05e4087817d01ba0464866816d1aed0466084818102fa043e087863d02da037400b8109282a1b6c8e0827d219a3902087c0dd02da042400b810f0db64704a0a81ef04fa43347a48a0d121e0ddc2898d58821f18f40b681090db647041cd81df0af2499c173810f0b65037608c81ad01b904660dd811902da04241ce85eb175e141437e8145257d037608c816d0212005ca0a80dd0ee20ab415781ed034202c442d834d045e35f206ec017021205b408c826303de06ec8c793b7282e15fc2bb858703be059c13384f90bce12ec12190cf01b9099e00e84b882cf04240b680170232098c36d81ef231e059c0dd94170aee099c0b5837b063a4704a0a89cf21660d5443788d107750d5600b803f0c26008c1ef891e82cf059c07880f70e761fea131c1bb0232005c0a492c30736098c1aa817f216621021ddd5370f96214a1bdc119021247043b643558d5a502a0f7c721100904661aa92d706aa07bc22c811902fa05b485c9637007a0074511873b17ea0aba0f7c54922e21dc43f741198d5e04240b685eb175e05f42a58549002e3d0c04a8121120e01dcaf480230172) (ReplayFast.packedGroup 6 0x1eca195c60121410c86170865905c90bf6b0b8b110a7a2be216fc32105be0bf43238a3121310bf687a832121ee47ec2ba9287069e3ad402682fd20610b7e16f920886434a1c19090f509aa0cac7528eaf1a260d0e2188e9c86570c8426684d909aa47ec2ba93e106560d0c1a7d3e109a24e8427c83f686870c8426684d909aa47ec2ba93e106560d0c689804d08620bf480e4343809a0bf4815432ba12647ec2bc90f507c25084a2b832b086241fa195d1fb0aee15d4ad0914111121fb2190d28705be2eac518431d9e3a3a1216fc5a10b6e1ed416c800909ee4e0216cc5ed0056179a159c03f0c1d0a9e052891084fb209c718426f928e1f1a135c81f0481097e4a4824a849f13f427d919e8073093c6c580390b4a0bda01cc24f1b163ffca358ff9007210c47f492e726f615dc2be914922820224acd805d10ea11240a9880703762234980424f849e43d4737424f849e47e47fe424fa8d63fe4026822104be3f7c202824f222e35243ab862d0e56141a12fcd131fd210c47ff424f80de3d22119c0170aea15fc159420f86be237a106c4f91cc5022e0258e3f041a1c9461f801708d6083c32287250bbe17643e38b590eaa180c045420f86c60836119806f041a2adc55c806f133606d4195883129190836037832b041a0cfc10794db046708cc037825f156e01bc55c84f9049e2aba12fc23300de083410782cb04be13e44df425f80de093e41f832a841f01bc3e9420d85965842105c6a9002a0b9a0fcc1f906ca362a0fccd2f285234620dec31d081236c20ccc5c300be21320bac02b078505be015864682db093c48b89aa81cb00ac12240e387fe37a206cc28d0555015e73e80568177104c22940a18a6e2c12006c725001a00ac794405da742014405d4031922a148429b894c80230e2c578400d9e621a5c245800d0c7e31448fc85df00221c9400b87c70d1621cc0188c2508ba066c0c98819113a0382006c725001a43dc175805d014205bc0b288550df20d3c070881f20e213c431540a188d2003202ec0170cd6028416f93a080b30b645f3400d89fa4a1c02c801b002a31f4194844b26da1c9400a80a10ac6005c00688690022037432293e10bbe1a5c9c1887301c203941b48c4080b301649438725002e112c050856307ca017401585d90bbe465c34b938127c203840fc80d91881017639280590896191202cc72500ba016407193a0822b017c02a867081c7222445281a7250e13ec0f480bd0db6225c468892681431bdc33685ba811709ac137407d972605b4501406d90d637d2023c3f51e5e045427940318ac621cc448402f8076082a016c439086a3a7a015c5db0bc247e4528802d0056190431f806f04e6005c02389311c82007426d88f3106500ae016806f005647e4084402da3f22944017802d006210e475a4031a3f22944016802b1d5d00b6017802b23f2022c100802d085e10e4018843500da42140f4909280db49fc21c9654806300bc04591f9005600b402383d3086a234410084390ec210bc3ae873d006237148429093223a028c837402d80da47e4528802d009901b6100802f005647e40458a3924fe01b47248433085a426476d81e9211101b6036802f040247e40158a3924fe022c2f085e50bb64294219842d1db6426484484ff088a190404484ef0fb101b6073802f005647e404585e10bb6080425e84dd24fe038c4dd865b0c320d9417e911305ca383c8188fff117a10243209098805f47e4017905a8097037404f402fa3f2294474691f914a2316403e823500da012c017820122c21d5c87585e52bf6039c01591f914a2022c2f085db2b9e41546d38ee5086e10c482590410c820ff432a903b236a0834790407da3f23f5401782fb23f22944746406da3f23d9a025c02f005647e452885e10bca09cc03783671c9a3d94025957b05f63ce2025cf611bf2440a017d1f914a2012c017827300de0d9c6f3803b104d012e8fc8a51005a373a017d1f9008e38148fc808b008e3474014802b1c0200bc43285e52bf617842ed82010b3a10dc6ff81cf0c82122c1078757087a37ec39590eb009655ec1b28df2809734746ed85b1041a0fb46f084df236a0f7427f4047a3f22944016402fa3f229446f3802d81420242015c02b04be135c026402ba3f200bc015806f1ecd00ae015802d008e18b410091f904be132c017848b0c7e17842ed801720b6012c820806d0bee11740c883430d76154c0be82fd2019012e01791f904be132c82880cf078e416c10084bd008e00ac31685e50116294426b802d18b2073c3ab87c11b4e122c0de863f0c8217842ed801703d2112481d804b0e5201f4286856302ea140420c8199093d00be12f84d7009a00ac023825f09ae12f48fc8a5101160804017806f24fe09f40368edb085e417c1ff8db684fb022c12f84bd0996011c0158031040247e452884d7005e01bc93f848b0ec209f43ab87c10c7e19042f085e50bb6005c31681e908923b6c044850d0ac605d42808419113e0666327859082eb022410084230be6161c0c886bb0aa622940ba819884fb370484f83ff085e41ac222908080db011c245844d0bb618fc32085e1002e09f4036402f80623164017875d0f4a0f5424582a7088a34e2153cf8f047b10bc7bc402f8ec209cc0ea88fe8057011c8fc8a5104be316426b84bd0116080411e81e91d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f443a284e70316060c06340f9814a1c3a07bc54325960e4493840f1a3e2089c10d8d3c812320444634035806a0104048816881bf00e4070409182ee0a5201ac16901e203dc0dd803502ca240a01ac177006a4d540ec804102d203e404a875f079203742bb858714aa4fd40a1803105e100d6097803502d20e5c0a480f101ee06ec39d8cb5103623d435880de806b05a41cb803500820a5201ac0f9034e05a40a4809101e206ec00b825d108200d442b8843030e4a1c07041698122022c0978169070e3bf20b4c08b02d23d2218fd31510550c5e5b0902a81eb0cbc19d8bd8812303c407a80410dba02420ecc0f101f24e1a0eac09f073600f4a48803903aa076406e90e703ae15e4a6a801d104e02745698083063e512c4448559062d0c7e71b831e873700f404e8083002e027c3eb8869104e0374037839b2922003401c81d929aa0f1441b8f0102fa4cec39c8a20878b197459c439b83b2191a0ead0f50df2075430f945f013e4cec06e846b007a524418fc7390b7d0c5e507945b063e0c5c12441d588d600f4a4881d51039076601581d8871f0e241c38222870b0e041cd436f80123642193c02b0c6d0c361b786bc858311e4269423386be20b2117c0290789006e00d8326841f0d0411941f3973a0b8a0e3c1c703e50826649856083671bc428841958e421f9a0c9c2090b3104e6037922e823f0b2c50540f3841e0bda000c04d00020bbc46f40598d564462021cb0f023e0164523804315c204fc0ca8b17070a1c445a089ae8087010c5648195162e016452389af015608bc9634043832a2c5c388805918c6291c44d8257085a0e444d7877124222bdc0c981a1016a02c42388c7b24620cb402180f30272018c160419580b2291c0ca8b13071e06cc55b83991cd228bc186943508de0e24918430d832a2c4c4d78059061a291a0d9c059148e14e40ca87151626016452381b308661fa48fe44338f3650621c7cae100b2291c09f837d135e065438a80591682291a0cac059148e26bc38f8195071e047c38f89af00b2291c35683990db215141c48b09072705045a0438f80b2291c57e8535023e26bc0d991df0fbe1d2c1c4950323b22b84117861f0f750656570837d0d89047e02c8a47156e0e4c4d7847d00b2291c29c808b0366047c95180c6823f016452381892501016602c8ab7011626bc06e8b17071e0c9202cc9af0866016451740c38a6e481202cc19501ba2c5c44d811f135e112c117861f08a60ad456a80fb0216216c75380c315c201643bd40c380c626bc0db83090fc61d0c3ee87870d424914061445387162c5a225c9af0867037458b843187160c920cac47d135d047e4d781b701ba2c5c388847d0a6e15b43f4879b065a4dd2021cafd0862291c57780b107a606540778043023d06562a080ef032a4152218c0b9161e03740458aef135e2bdc2368afd0c3e122c323933906aa482465a95870a62584c0be9016885b2c5c5238b13250626ba198c485066110ae242879710021e443ba87990e8a1c7430a9193261a4bb43ce4423a1ea0fe220fc19f0c8d0e861d080dd073d0a864f4848113d5091e05581b50e3a552c15f87910b8e1dd4150824688330cec3a844138922101e85c8f808807124c7c043fd9c9a34b42058e5484ff3d2413f8e5887f7267c1688ade87f300ac125431b86360a8c0d543f78d2e0f321f8c2d118350fbe349861d206d0fb6045825709110f7627e92e687ab01bc5a78b5113722d2c9278cc912ba20fc5a443c781160f1c1a38b72878f0f1c1ea83aa878f0f0c19683c7071642a40dc87990fca523427c953687ab01bc38c83c3065a037411188cf138a15bc3f4879b114d0f1e1e1806f107e26fc1688b62878701bc70a43c184d21b2a1ddc72119c2207a1d5c06f1cb9015e02b8dfd1d4d0ea635082d707060d6a1cdc13f26250dee0458f80824b16dc275938307e200548cf85790cae0d5c09287c683b7076c34b898886e312f4a5c91ab097d0d9e50382d118190d7e17c804c86ab15fc2bb82d8837b06f44c8434f857a552a1a1c7210f5d05ce5038a0914063b0c4c7403f8f8e0b6201cc03902e600fc154809a807305cc8fd857725ce13342d2876906e247e41a7864729aa50ac8a0835500720d9475783431d690d5609b8172869f05cc2d28371026e28c4249811082e751ac0b941c9802e393c91a93a082e705cc87b9287099a07241a791b30a290d3e00b803f0112184cad241c985be47e40b990f521ee355c2b081c923f615dc8a080a1069e191c05e848b11ee11721a7ca3104cf124c84941c9807e0374a0a809b04da31446be4173a1ea4a1c26c84cd007e156c04e809b23f20724122946b002e0b7c8fd85770af20d3c0b58173072e215c6378266869f005c14a898114ba101ca6a80bd091650ac65c41fb8ab6026a0e4d1fb0af24a1c266946b21ee45fc00b832d007e47e416f834f03925614ad28c7d0136027c9d08085187a07ec79486470de215720fdc377002e124c518845715e607ec9af8bd105ce52b20fdc0a10f1e36e46b4908e839347ec2bb857522fe03740fd849314622bcc1aa9093014307240508b0a86ab16d40448421266e061c7c041fb82e605ac1bb832d29aa3ca4323942b0e161bc422f848b228242bc22e81fb014a084c07f87f70c464a3a1a7d1fb0af251ac87b917f056626048d681bb184e) (ReplayFast.packedGroup 6 0x58c28e81e7183a001c1158bcc800f33443c887870f321d3c09f81b502ba03a43a2895112a60d8c8f08bf904e60b54242835b01961a8c003422b8e420e1434d86d283cf04fc9b183a905aa079a003c71d24c2499406280a70152094c012800683cf47845e640678192285c1f88bf90456019c1f58bf9034e0d1c546838908564902033cbf9045608040648a17090a1c740da83f112a2254c14b82b516ba0e1c91c87950f321f343c1874f034e559c5468bcd115a0e34197802500ce06240c580a702ba03a439684fb0ec63054189836903cd0ad690784128457032438e8a17036a0fc457c86e30ba20b3c03583eb18224c0c0f083390455032650c80c901f202bc19c8bfb11f2306a132c5390f110326192845b019213ec60b40c99432306c38f826507d603243cc87e5056903260648a8f14320e241a742659836137c192845b1432559c5e78bfb1a5259741328c12864b0324547838914322fec2fd8c1a856b4d645fd40c99432115c06e8c21036a1c4c15a8c1b0a3a15b43f4879b26ea032427d845a819328640da80dd18421c4c60d8457056a14742b687e90f360324a7e80f88193306c5fd8c17143206d406e8c210e26115c15a851d0ada1fa43cd858516be03245e7965d18260a0c1f584150b19032650c81b501ba30843898c1b08ae0ad428e856d0fc61d0c01a81bb1b92112c03180c909fe559c34442b59432306c0db80350e3e11f41928c190a4215b43f4879b01ba308422980af08b2507c19682b502cd116606e838b1841114e50c871f0716552a192cc1b006a06ec0a5817f056a114c61042b586ee286423e871f24ca0fac15a8325065a550c057829125e60cbc5e7445388a6052c0aa8a8f17c611b460d44539836114c50c81b708ae14e42368be308b222ec2b68b5f0fc646943a1926907d511b629c8457070248b222dc33b183d116638f8c1a88af286423c8bfa88a70374547444b815602b41f58d41182510ce01a8ea6882b005c196812717f6306c0318414885b3a642178eac884f00cc02e807a84f3430c13c43ed87622e4a1e4cc2315990f161b28934872b1c842ee968286d319942d884e8869b1004136427da2922072135c0b9106d07d60cd92aa838307045558d7883830ffc2058fa4835756e413541079462124c08385a3035608fc17581108357124c5188f81020e168c2bb8033272a54ac0c3933705d645240948d8702fa0f82083cdfd092628c47c0803304fa06ac08382eb243a0a5402e81c10221041e2498a310bde0bac08341ab892628c47c08033035601ec0c3868310d906ae2498a31047e0bac511811082b313ec2f740f983ea2bec58680f9160e26b40ac8b150d3e0e2c45a415982b20da207cc9ad02b2291458681b70376037458a814b072a58c418487e90f361f8c3a1871103ea2bec299801724d21b245638ab5286a025404b8adf100e0dfc0d5941f01f202d4196806306990e560fa8afb02b2291458680dd162a14cc4d681b706ee0e540458187286e2b7c350930e872b05645228b0d01ba2c5419289ac82b30f240fa8afb078a2c0c586815907da2c542948395160e1254ade43ed879207d457d8b0d0a6a26b40d791df1b060e243ef8ab5236e1d2c0c39179027646921e4c1f515f62c3429a8adf01de004a1e2c1f515f62c3429a84fb1b8e010a1cacda90f8a13220fac4fd008607d458a8b0d107e13e458143918712586a0fac1f5161a58c406e90d714890da606e8a4483eb0cec27e80428027474c8a691de8013002400981f510b1095612a960e863343045c382bd13ed09c6138839485d3498c3d9427180560d241748355072257e414a8319041a04ac1e282710c8218fc7198368872b0ba43d982e9072a0e421e2c2e9072257e40b8802b05d20e4414a812b06aa1d7c1f088ff07da11d40b642e98056067a095c02b033e04bc095848b07220a5412b869700564c0cabd82e90f650e56afc8171806a498a095c697072200ac88f929b02e24c0c095957b05d219341ca417182e21a5c1c8911f253616e4326802b2af60ba41cac12f0f6505c61c8861f055a447c94d869700560d5c9d58a2302e108361c88ce9005622ac24583550e4603742638cf71132067c14a820d0ebd0e46015808b025e55f447f42598c6601bc17e406da5e609640364335866a25a21c7c54322890cc6295968e85fb2da417e833b065e2dbc1b18b3685fb0bf432180dd0a6e2dc217ece2b28c238ac06e838e82cb0e540b242f18466154212ed34119f5086e01595fb0de9076680b87a12036109c805416982d203740bb4183806a06ec0bf417785fa00160bb8537135606d400286e50305001627e81770a6e07647848713135606d40218ebb22e61e44002866109f22c020ecc6e902ee14dc4d581b5030713f4440804282ef05a405089b1162211f40bb8b1516221c7c4d88017006a0c2c1bb92651596187c4ab87f701160cb4a1980970522184c5c88ad282ef2c444d8830b06ee1fe20b4caa100b31474548816900b2022cb18840282d305a40bb8a9103060ddc1cc8add027e1aac29f8af90a3a0d0c0218ebb0e324b6c07680e9223226ac449888f161a58c49308a3b014e02a419881048307147436d4177948605a629c851d1482261c35586db22320ddc3fc8a4482cb1c4424c92c682870cb4093c0351e85046e093811b0b2d047600b811c818f)) (q (ReplayFast.packedGroup 6 0x1e543c880dd035e1e0c3c3833526d61df406580150f5a09343608f908477064c0d6c2d12a82122407681010716303a0c9c36709122f94aa0819302022824502823b0f0a06b211dc367091255040c9810114122814a3f8397035b0aec19a419386ce036c4f0833b17ee2f9424489f1081e0de416b80dd035e0cd4453813f062208ec08189ff092242e467c8f9281b72f94aa08489002e07ac221806d0482041ca53401585aa0b4490d8bc717ee0d9c244801722520e2445380ed0f2a114c17182e10f0604fc3be85810b0e15e400a80db047630041fa843e82c3005c0f58d4106821db48e5800b00da06b41b7835d047d050616a837d027e4d843c6874f0eed03b6aa08be505a206d4244825703260cd407688f1178e05046028155064a469416a8c0f065e1c4c1dc87950f064bfc160414183260cd4076954105a206d4244814106020c1c1cc8c0f0e261a7c0b084fd17d90c060c9833502820b445f295410912095c07688f1178e483c5f980ad036a0b54197818d831a0b0627d8c0083270b442449541241e2fcc1cb8cb5286e23ac35a8425180a123416094e281db0d9c244954104ae2f9416881b501da4bcc5e38d43181e04063dd86ad07322fba076cbf706ce0cec4538795101e1e0c3bf954117ca0b4415e848900de239c607852f180a0c9416a830105fe03b41a08bc70cc650ec1878cf30202064a221c34117c906be06e83d52a8212244738a7b065a0cd414b8201068e0d9c0d789e1140a1c644f8866305ae06c41dc813f04761e543cc8b77062227ec3c187bf0dce062c081830f0f5a1194221423ba6061dc40f0824d0f160c3a0d7c3d501ba0cd4aa0848911ce114c09f81af065a0d1c1b38a7b052e080416894ff178e1e543c882d706221e0c3c38103061e032c60081e10f5a093400593030d820ab42258cf9282a08ecacc931c88a70b445ee423f88a608fc225445387aa35f2225c0dd07aa5504244844b08a6074411684578016026a229c44b07aa124c06e8c7d07aa550424488e706820b8406e802f1462523a225c3d52a821224225824b01ba098a225c0dd03a6074463e918108572fd437e406d83a2074c0f5806c87ab1224015861f085609b4244956d07a910ae244802b0c8e1d9c244802b079a081ca6a929d002e187c37a8d590856280c5e2893b18160e2c0da83b904ae104c3ca82ad115e2ffa215c4890c3e00ac00b86f5079a5354323845f1ab210ac65a8a8b0fed10ae6ac841597be1fda209d25d04ae066c0d086c11041103e4f08a0713e20ccc5044401914a027a1f8cb91049d0ea601c904a870f3ffc7ea842f1fd10e161cc8ee886d331dc0a4873881e303c49a8421f8b9a1744021421d9232424a0edd04b21ea0804825821d03b62bca10ed04b272a04dc10f41db83b608721aec03b03950d6e01a8468838f006c0e3434f88ce4b6219aca8705a2263a192c25704e90c4e302857a85d31a046408c4c859f42e48a4812884ff432c6de4235a5821c02105c5b905b207f62f5805b046a12d4089c11300b608d422387710e46122c88f411385220b3a02dc2cf0b4215dc0fe81130056082c0f582910ee24524780805b1d61082e10581fd1e91082e089848905d2017a0f9c015097a443c785411382260b3c0f985790bd60a4410593a1144e4942105d2d71242082c928411383fa0b3c2d085770bde044c14887712292122c75841fd83e607f402f827f0626177c08984fb17ca0f3c20943139dae09fe2d185790bc635640f584891c824fd413f41fd83fa0ba6015849283fb0b3c14881fd001a4c8408941fd8bde07f476b405b8da21b3c02d848d0ee22dfa167c5a32bf20b3c2f585a305d10b3e0f985790bd6544a0f9c5a3188e07cc2638489058b124c34841f3898e0566249805e822715e439085e324a24654b2280151daa0b9a01fc0bd007d017e8fc80470102044c11a815900be07ac360825b12ce15e436082911ca5017e0ac881f022608d40238081274a017c27d8399221a444c33c80472bce4fd47208117074a234426e868880bf08d440f93a5221a017c0408395052a0d543af884f00760bda0acc113046e06f2089c047020e011c0de8159103d011e023802b0b7207f40f992d724a6481c16791cf0b460d5c8ca92510226005426382e711820b12167c02b008e07f42dc92d724a2005c2ef805b125d07ce015808b008e07f439182cf239e16840f98648859f00ac04581fd002e0d743e38f810c3a4eaa0f9c02b16ea16f46b2404783fa011c03a41e79b661bac5974047805603748fc81e700561a5c1ab813723f207f4455861f0c3a1bfc0238d650116131c1a4829f021636d409a801503e5011e30d94150c3a011ca7542b5a2260a7a0fec1fd23f2058c06e863f0e4600ac9d0809f18fa105c07084c704560a4c1a48833005e52bc19a422b82c609c20fec0dd013e16e4263802b01ba18fc39193a118fa07f492888330456443451395851132398c245422b898e037463e87230c7e058c01591cf0b464e84928943324c620cc6e191f904e20a4429141e79b0e03820b1c63f00cf005c20040578b02161c2bc885d06ad001e02b80dd000d015e60e800700ce2f8450b8163179a55ac085834509f610cc249803900ae2fe420788a282c706d49b984fb1829001e0648a1700ce2f845468e6507e233443c887870f321d3c09f8a17036a) (q (ReplayFast.packedGroup 6 0x287c015929d01760bac01980a1002e018c28e85730386201c48380a500720bdca768387141a52cc48740bb806618740b795308143017430e8f3100560034019953080bb4eac245802c809300e479882eb0ab2063402e80a102ce0a4c02440a1806654ac03d8225009e1bba02ec18d0066018c07d952b024201ec6e182250266013c02e845f091602f41698811029607d411a83130e8e010c0508d5110be1ae41d780ba81f705bc24584490242241a024c86505f63c62016c16f083e00b41f0812b2096012422880fb0bfd01260248451212104ae8778646809314740168647025605bc00b816903b60f4418684390112012475183d9007a349404d8143030654ac46d404982de05a40ed84390a3a080a016c19104220ddc323812b02de071c1488f8126720ea41e88129005a167c10184391e4e08ac13f8815045e1d5c875800b07fe418c2db88ef0d825684903888901c23bac9d0832d07de012414c93cd0b5e010c878899c845705bc21342039f0205bc84881690432080c6de8dc31dd900b61d48191042200b4751419182fa06441f9804c84230a4c095419182de06440be8d86832342641bb812b05260a440be93a101ce191c0b780390322038413b9250832300e4825842f0c8e3a942ce89211f02039c108851d025605bc13981c70c5a0cb434b8f2b1b7e41fc2fc8219045e08ac0c880430eae1404284870d0d0a1f04846880d0986227c404869d0d8d08ae8a087010aa5087610e9022844b00cca9588a2825704ac32341c78b8e191a0d7c00b080506665038a03141227f41c581b90a661fc20c6cd59065a3b5c0cc818d035b00ac97e91f283330a941038d5902163b5c055819904e606b40da838d035e018c03c82b70e861f8c0e381bb050d071e94b8a84835f0a941038199035a02ac1968d5902160e34219833b151106b60b08ed683333b5c0b082a501560a5c1038d5902163b5c015832d0016332494e882b03c206641bb81ad00c653b43ce82950e82093417641ad80564a74933882b03e2042c21983f9151629ec0e98701038d0666055928e832700ac8f9418d86762e5a0b9c173031a064c23e8c08832705cc19f831c831b268419f8a0682e70a940b0847f067630320b0c45f02dd053601595f48283140c829840b206904ae015837a815b02ac0568b8c822700ac124410d8542120c2428bd28203040421e80ed080d040633e88a3020203b41008f81021a1cac3f984351ee2462c7c5410d886a3dc41f48ec48203228c0058f6681f702240b840ed9146002a06dc4fd271d032e3698ca30db5005627e92868023469c39a400b8016122430f83d50116004400a80ed04da191c22f94d5065a036c0658cb50829032e00583d501161224008801501da191c22f83f7065a032a076c3f706ae09c432685a3051a18ba00ac0110016122430f83d50116005407680fb0c8e0404afc829504b6025c2459303026a0a8c41b819903e9040600580fb0c8e117c00880db065a530a07dc00b07aa1224008801501da04d4097861f0116005c34b835702560d541cb834901f604044c48c6f012e3adcae788690cba0c6c05c87530916561c2ff4101811604ac1489124802b187c04592d704da058c00a9125052208aa076c011025e03b400584890c3e0a5c1ea808b00de040434b8355069209c41d1943305220d2c3b891252af6262418a8593064a391c75b95cf238a10942fc8251085e1dac74e8757045d0406008832d001612241ea8647079a117c065c0cb092d03b609b8011801612241ea808b0022449412b810101da191c109845f15b20f3476b8b3281db002c00883d501d90406244800b0022187c1ea826d01db47e407080330449036e00583d514060b2c57540118016122430f801701b60d34086800b07aa036c27e868d0e4a122430f80ed067226844b08aeb002206d441a85330d364c3a076c00b07aa036c39284fd23d652740768100821b002c1ea810d15e104062cd8100821b0b2c50441018aaa3fe206dc48900160f54045801501b6043427c868d1dae03b454580cb1342010c578895d15d503b600583d51b8610ca06dc00b07aa370c00583d50116122400a801715ce049c065c2cb02e5005630f826d0226473a005d54117ca1224005801501da032c12b88f113c212bc0808a0907164dd43ca87990f061d3c0d384fd09f60cd45f689ff0be24bfc50082d50649032e00a80ed140a002c5f2848913e20de406588f113c212bca8687950f061df427d89fe819700544f8824d01b6278425780cb01db06e450140cb85ae0de400a8a0501da5434504879101ba1e1c0658334802b002c5f28489036a0b440d68453002a0934ab38379178e0cbc16b80ed181e037419a80cb0f0e1e4413040ed85ae0cbc1bc835926e900560d6845305a206d40058be509121dc44788bf3178e02b41978015150e03746079373058100565e382d7027e0632005d54117ca12240c9801503d6002c12b80ed05560ab41bb819b2531002e2448be5002a07ac0c982d106ce0584607800b295e2844600400b86ce0cec0c981b505a20584607845306f21a846ad851d29fe1e443c3954109122f9400a81eb0016350416a9113028244c4a708a87180a09342da814d055905862448be5002a0584aa0401583260b440da836706762f941008489052e2f1c11d845306f20b5c19994ff181e) (ReplayFast.packedGroup 6 0x13c90e8137234e00dc451810100163e040b98d4c806f0a3c149804f0552034c04c8493175a01dc0908133026e04b401b86c1143e241c08e8a31089e412c6a981d905f23832069c04f019f04dc01140cd8b82086a04cc0990ab102ee19190cc81330aa40278137025a00dc1498167013501160228d7680f70aa404c404fa43a469c109803703ba15e403d804f024204cc09b91a7019a02ec593829b105631b452f8ae681770334005813701763d22066c03703ba15e40eb8133104604ec03d804f1722162c90e8137025a469c06680cf05ca034c0249109179603fc31181e5008608cc38b8b4081a7061c06c82f0819f37341b78186819b00dc0ee857900f6013c0998121026e469c06680bb01a620ac636893714be0c147ab40cda2fe58b490e8582817700dc0ee857922fe04b456a84fd07e246ec52c4057ab72207c121404b80fa028201fc3db0056067c1ed804b01ba00fc15988ab041a06fc006820b01c100fe06e87232b0a00fc513911e807f012c06e958501761b3c9d08c7d098e0f6c023802b0e46494401f87af019a015c2ef85a1019e002c76b802f2d31015e39180bb01ba0f6c023804b098e1b3c9d0802b24a2561401f87af019a202c3b2805d0056005c30e8056819b202c9d08c7d0056005cad2887509c2455c07080cf0ffd00fe4058c7d270e033c0668619007e1922066d209274200ac928880b18fa005c0668875011210843ff80e0819f15e4173800b12610336904854f274200ac928880b0eca03340e4803301c21ffc02e40cd8ca6187402e40c786720cec02140bb8db605d400b80c701ba31f404f80bb2232470452585f5053d031e21380dd013e02ec070911923f2535205dc01722325354525820a80d307047d08f9f080a35d2032c065068a01a419680bb0016280c5428c09081a0e243cc80c7071e302a063c065068a02ec604800b065a01a4542840d0f320e240638bf9019a300c501800b0a5a4512066c7230f5d031e05d8069140630240058065065a2a1420687990e8a031c3ca877f071201f457580ef06060884834406980ca02ec034834518120cb40058a03036a31343c98809040e06ec1c583311806052c15388f480d303746054065818201f4034867d1dae1c6403280bb0016499c50182d5036a31343cc87910e8a1e1c54280cd069e2fc2066c1b500161874488818901ee302c39188170ac62f6c34d837d11a5031e00580c480d302ec016800d1811019605d866f1406302438c80c100fa19bc76b86790cbe02ec00581b500ba313421e87950f322bac495892d17fe2a143e6880f0e8a0314488806900ca06240c580a7019a013434380c709d2033c9d887f4819b039c96d40c18216033205dc00b076202ec03e800b005a0cb476b80dd02c619bc7868a7b1da102ee05d810b01820cb4066c0490865030600583b0817701f40058985067202ec005864a817702ec060802c8177003403e8ed70016302c06083b080fb00ac323845f096e063400583b100fa037460584b7040e06340058a03036a0ef43ca877f005207341c5830305fe033425b8207031a002c50181b5077a1e643a2892d12560804062928f0167009405380a9020901f654280b3045212dc103818d029a01f2059c4b7040e06340058a03036a0ef43cc8389228900a625b818d0056002c014814d0c8e117c0598a8b02d21e6411492311406451454240b3805200ac323845f029a12dc0c6800b017600ac323845f096e063400580b30c963022059c02903261bb4385802b0c8e117c25b818d001602cc0da83bd0f2a1e0c07d80a5031644243a681e12692192c5e240fb8052064c38584b7032100a60b080288183282423e8c0a8167280c35d883f03324f4422a89fe805312dc0c6800b00520ec45014029896e063400583ed096e063401483770c2e05a2056c00b01ca0fe41a081ff0b02466c4984029896e0634100800b005209ccafc8295015a3cdc05982b31c7616fc01786050c6902ce056802b205e00a40058e4b02de57e413982010c5a00d40268d491e9a0ca412f40ad82de117c01594d5096e06340568181151605240058183040e3a8403e40ada37e2f7a014c0fb025609ec25b818d02d21e4c3b9812b005640bc12684e505160a242ca8029237e02ca014c24d096e06340b487910eea1e643a2802b205e0804316800b036a02b405580c100520a72056c4e5096e063400581af014a02b465d8b9308be44ec8df8778835f12dc5cb8719032300ac0c6800b175624420b4c00b076e0ed40da8a06825712dc4dc8b4f163a1c640b0926481f7493c06e8b52805300a433b40bb8762302a03ec00b00f902ce4dc860d1411028651881ae813b288c14981d5008a2b8c71840839ffe09647fe40458526011401e9463013a020c43d40458526027c0e2803d052607540208045014202cc0be80bb0112207205dc293093502ce1d3861308d601bc17e943305910286149804a811b263c2438a8680ab10b474340238176005c015929d02de02f4379805d29aa014403c80770092154c0a980b300460234616405187ca05ba024c0510056191c0288559012a0ca4050804880a306ec07d8dc300ba18745c881bb006a105c02880550e120c7c0fa82e10aee48cc00040fb8292206205dc07902de048409988b100930484015803900ba241c02484491e01028602e861d18a2)))) (q (q (ReplayFast.packedGroup 6 0x24148808a801300b4045819f03be57e473a82f7216e33b4334803b0012072a078c771005a1b04005848b2172085c1eb860901f103461688986805b0034392802d223e442c00580d105720b2c23089d081a30c7401640ad81f240bc319903081473664113902e813b00b40834059836a264a02ac09f000606fa002c2c5092628c4005904b10fe102c0f3400380aa00141bb832d00b2117c02e800301160a443b887f702d9000e02a805d000605ac135800500b2117c1bb832d013a1fdc09c409d86820014001805500b2027402e817d006a0e5c04b809501a62224224813701ca30cc01c82f480b301540028647005a00ac04582910016017423a877102d90156002800301ba05f402a808b030e0a443b880590f7a42e4849853702ee0b2c25240558006015406e87270d2a01561a3805480e30c6445f90ad06661afa02ac00300aa025c1cb800502fa01c4249834105c6211c2c38579022e18a487482ce80e3000c02a82930522001406e817d006a3adc038848f0ee2549445f85371abd01c6a4784371abd01561e38005800a0b14323845f1e6200a400282c50072000c0b58647065a39dc1f3805c805301940258348800b000c01c817d02d61a5c1aa881d0212028c13e4003807203c404f8293000a03440148131015a091402a8c7d27423e3c001807081e300bc04f829300aa24c2068c055015a04c477c40ad80aa001401582c480070a5cac28771013e09cc149802f000a080402a8003086a0daa001c3e30232393477d8d63039e17e43ab876b04a6000c66f4071a7762f5202ac09f00aa0e6401f8039000a00bc1498c7d06820b842498ec080ab00bc04f82932b0a0e8c02a827518562a5c6af4055874607ec0198005013e0a4cac28c7d274201542a980ad01ca01c412240ad86c2466c46b858704f21dc4445407186820b9434b95e680ab0e8c01c8005005e561463e80551b760b6c32d80f109ba23443b8868880ab0e8c1b08c7d0bea01c40fd803300720014100802f013e0a4c13995850c5a00ac072863b2336235c2c387ed09ba145c54b8055065621940a080d080e307ec0198039000a00bc04f82932b0a31f49d08341068e0e8cb1180710056535494e95fb01ca02b488282e5082609e2056c02b04ea0dd454b819b2422097c0a080ac80e331f4ac280052c460e8c1a3834100720cb4078877100e103c685c848f059e04a42c3915705ca09d2068cd4920dd0336908932080e3095445f9525230e42b2002c039012601c4017809f0526561463e8005007e0e640c387710d2e122c0d282e71d8100160498447013e0a4c04980cd00e20344049863f001a1904002958506920e8c45e8c2a81a304c434b802d00160d54635831d0432147c0f3832722910336049800527424e04223803f2c45024e03880052b0a0ddc04986c10a3a23140b640938072024c09882048127002c038c131005e027c1498273012603c4038819d007204640e780cd1ece35cc7c691211ee50336049809f01e201c40178039000a0ddc066851d06da07a4249803f001a2cec4628c36819b09cc7b3927f1f1e46ec21784b31ef101c601c8131019a34e40668093013e09cc07882c3005e0a4c08c81cf0eba1cf4098958527423e3c0688d731d7a01c2066c093013e03c401782930262033413982c30232073c3ae87a501ee368c7b340f7897a04948dd40cd81ee35c46b18435085e03347c040f79f1e3d9c2048f8103d208f2078c09f05263962049c09f0526396404f8293005e024a068d2510ee2122c7c084351ecd024e9d081311ae6088404940cd83d2359a049ccfd1f1a065c4984059891a1dc40c340058072027c149802f000a016434b91ff0d2a3cc463e83a3282a03dcab1857f0d5622a48a0883b11a202bc40e4059800a00e4098809f0526024c1d1803f00b203c45f4843907910166b18805904cd024e002809f18fa0e8c1a4803f238206946da81fd12f1001601780390262027c14982732b0a31f49d08399000a04d4091882f019a0d2404980d129722344092813b248e09d40d9850f11ae111c00586410a3e3c74016413b86ae12e2068c25d065a034462d831524a209d43b895e908c6122c09440938b4e0cb412e83c901a252e47168eaf1b8a4154489809318823bc2066c135024620bc01c84fb0d2e1a3c34a8f3118ce124c51888910251005e00b80cc80db005c0364133802e050a030c01700c104ae00b826e824f005c5f34121802e049a08ec01703dd040600b861281f7005c0a840f7802e24ba073c0171a89036600b815281a7005c40340b7802e1642002c09f10a200e401784dd073204c41498c7d065a13e427e800506ae111c25d805d016e055428c80a3889220da002c20909ba0c744c1800512d2332c0a080a3120102de069803509ba12a42518b2501ba052c05b83a10a321adc1e788c918760d040458108816f005c5f380b7106d034e069958501b2039c13a83412251039e04f80d902de034c25384cf052656143b88c7d05ce0ddc1d186ab0da624c438582552a4a0d4c18c40d981a6133c04f82932b0a1dc406c803f06860e648e0818710a20d4415a40d98262034c04f82932b0a1dc49d080d927064944223802d063a147c1148c5a81b356143b88647030e0422069c02f09b9026601c81d880ef0964817404f84aa194434440378ab2034c04c8493175a) (ReplayFast.packedGroup 6 0x13f4041839914fe2a143be8a750cde0d147548e39008e056203fc0dd00b2020c1bb872104e601bc755839f0a3a0274542899309fa13ec1b18a8d152629d43338103065e0ed43ca87990f9a1edc273807f092a2a54936841108f210ea04ec0dd0e4209cc755851d1cd9023e00480830d1610a41d283708107023c1a38082811f0e54041406780ce57f2041c00905022934162407b94ee488c53840798376463203bc03502cd00be01a802e80c30024517405388f6030a028c035020100c601c8053006200740dd803500c20d542498a3102524324028406180a604dc00e8a310926412c6658439034609fa018c347002a002434b803106d9014ea358031026e00740298cbd1545014e018801d006a05f452d40318926007600e817d0062003401883cb00b900c6091803100ba0074452844d007709c43234031806251ac00e403180620d24015804b026e0812018c3410216017400e81bb114a242c05c802d04e24d4c01d401d806a01dc0018183130200fc0a2814b00f201ec1a28271003a025c093805d1c06020c014806100a6481c01c801f00620502030c0770006060c01a898100f201ec0dd834504e200fc00e809700ba051470180830c3a049c8d6806108ba0b7c08a84ff011e16a466685791469023e2c38ccc80c301dc0018183006a260403c807b068a09c401f801d012e01740a28e030106051c2228060810718740a2931701ce56a49038e51219101ee03d86971e6101ee03c834880c304dc03040798006060c0a28035007e01dc196802b06820d1c00e82e1012e05bc79480bd0dfa117c385807919ea27d448a926480f31f243fb4077806a06ec0a48051800605fa00ec01d06ee0da40c1401d800604dc81780011b32007401dc6470053117c0068028803b102c01c8f4a800301bc045846b00a200ac136807700760074000809f030607541b480e5062e00e427c881f0b92002a000c001006a046a00ec001025e027c0008123007601dc000808b00a20d0404581d508020074072826906421eca03bc003000101461e38000807704dc000c001007611ac045804300a20eec9b6800b092600544514051811600ec235936d00de0bf4000880300ee31dc02840778076022c401846b26da01bc17e8001034e1ce4028c49329e500ee03b808b000201ec03b806f011600ec0d68b39000257d463b83a7001601e402880391c1101e603c808a80ef01bc03b80dd04460f0c0378b73138a0e4203bc08f0002022c03783c300ee00d40dd82f7010600dc0714077875601bc1118c77119e01dc33a408f87860eac29b806f05fa1c6c1bb800b138a159c3ef8809011e0ddc3b78568811f1c6c2b387e1101e173404786e50835023e519966c8077000404590cd007601ee02480798736092a01dc08b000200ec125807900f500ee1cd90cc8003022c015846b219a02744708d6b056208c40f6803b011e0b1c000408f813a022c01588e1219a11ac15881ed007608c46b5806f02562ce4079403b807600d43fd808f01aa036407d8156813b022c01590cd0336068405a80b1013a23dc219803b0396312c12090b703d60f0204ec06f011600ac17e800b08ee08dc05d809c81e34a1c8254069ab8612040344059836206e402c40e39b922ce2068cd1b01c6379a051c4c520550246243965e80eb057c0c4878880d3120c4ca4043848600dc124402d801202441a480a3007200b402180750426481c18a800b0426174c6e1902f00d204bc179896c80eb028c0c38075057a03fa021c07500120ae402140a3812200b40048271001217ba048c075057a00240688043012200b40c380f128fe028a078c0470015034615c8074812301d415c80ff030d01d604889d90016002404889dd030e00b403a89df01ba011c136850516ae262a03ac0090122277400580750ba6265a048c2cb00eb01d4051899d158a0024021800b10624d7203acac5133a002402180dd01e2002c2418390805b00b415c802d0596022c03a802d072e05b406e800913be27344ee83bf107e0fac27c811e80eb00b4165802d0122034403a800913ba0cf44ef918713b101d6016800913ba0cf40c3837701160e644e68719114e06c409f87990fca01d464b8f1313b101d600489dd09f227544ec8075296215aa068c2b90059024601682b9131500b606880090086022c07880dd072e028c048816d107e0efc01684f9192d03c651b82bd130d03461bb80d11582002402184f9005a19840638ce281a3325c00480432a3e05b2051cacb057a26c2048cabb057a267a03ac26d00ea171c22f86e0805b24344d34009805a061c0048697002a04dc005809109ee34a4102409180160024048802d026e1a5c00a808b01a203743de88b3040a1b0412b828d01460e0c1fd40d1805a02bc0058009026e1a5c00a812f01e203e406880ef042a29944b683230c66149c84e40f19166002a048c0f100121a5c0168345024613ec0768135001634a4048958e81e3002401680f101f203440978009026e1a5c00a802d09fa13ec057800b1a524722078c009026e1a5c65740ad81a203e2004c02d01e2002401680ac81e313ec14140ed817202b627d80151a52123c07640a3814602b2004c02d00124c0c27d80152172002c24795b700b702740de4009801200b40404009805a002402d87bd020e00e4078405b805a022c02d88628013)) (q (ReplayFast.packedGroup 6 0x151c9c5403b801a005c0118033002200f4149822d0616115c45f40178066005c116803a802f0034002802300720a4c45f80f5002e288201dc005004600e40198293008a08e401d4045808a03d45104045801a0224b0688be807700340118039002212f4147803d15b622fc3b8803a807f416c0d48ede8077003485c848f22ae412c375887f03522792002c023000a0e2c1bc800d13f20b445f54005807600e4019828f05264f1c0a49577001a00f4020835f070e2b6c11c800480770034011803d0526026c54088eb153d00ce01c8023051e067c01b802d0ee2002c2458aa28023003416280110066010400680af009a03bc01d800d059a0b2c4ca403b801a02b2008c033007a0104008822d08ae00340274011801a00dc019804111ee013c019828f05260abc378803912360042019c03d012a00cc00480d3068e00dc21940338082002c01b803100f10046006828f004600cc064868900221dc4476403385260a3c02088d10146146c3e44011801a004414986db01921a24019806d0f960ecc1688a1c8067003414786890192074c01e822d0eb6344416e89ef014a498441c4011801a0a4c36d804100664e3c00894b9008a035c064832d143a1c7448880a5015634441f54011801a4e3c01982930db60a3c020800b006e00442d680a3068e13ec47b86890e0637b2008c00d00160a4c36d828f021e004445f8493043900460068771055612340084033801a28c2015c00d092500a6006810680470034162401f86ca3ad200ec39d01050036011800d0066162c04d800d003a0122006c02b000600a400f802b001a09c2014c0290056007c34b803a805f10d476c4029800600aa00fc02b008e008c04986470072003422f812f065a00fc014805109f200bc00f405184ba155427f814113e613ac4688184808f0074015401f9172007c694802c805f0c146ae8d95142500ae011802f06b646cc023803901c212d4011802f06b600e407092072366011c015864726a6117c9d0806503ed011e01180c1037621e406f402f8c3e50cc0b8802b004623dc908817b1c8100ae011802d0c3e50cc015959f0056008c016861f2866498c011808b005a23dc14292108057008c016861f2866022c04b80508047008c017804900d5008e015802305260752011c02f00460fe2015c02f00560fe4019860e805701f401b803d03aa0a3c0239287007e00aca6a809b010a0dcc12e8555150227ca017c02f007a00740fd40558062012a017c01d008e00fc2aa816f008e4a1c03e8055005e000c01f802b00ba09740a0844510ed011e023804100be00bc1fc405f85d6011e067804680ab007402a4047807200fc0b7802b008e01a402f800300fa4d4c45c81e9003a34d202fc04700d200740238069065a000c025816f001a00fc02f802b11aa2f5c5a388b902b61b0c54d81e30b962a72035c3f902420752034c3f903aa04841fc81d5052600f4147803f0056535404d938b010a0dcc54085be808f05bc00695fb005601f402e804700d2314400e8003013600f42e44069808e007401594d5007e05bc00695fb0c8a01f402e804700021114034803d12e20912034c003013602148638a81124a333c80c404782de017403e800d2bf600fc01594d502260fe40ea8a23007a074c3b88069088a4e942e187d5008e02dc4dd858f1202072404a855280d30fe401e81d50056006462881330135019e0ff90c324cd017e015804b00be0cb40188347068200fc001902f1aba284ca3395290759017e01590a70096008c089802b0c02019c034801900be0fe40e88133271501a6af5816e80cf008c211405f83aa027c02483f880b7362c02f805b020d017e01c8d8b1e72017c323904b1b5a002a02fc49300b7012413140478c42181a010c0e902b9005e04495e880271ba401040078026020c1bb8697008e13f41a38137025e005400b8009000e03bc5eb404780261a5c347832d0e4213f427d8347068a0024023946b271e032c16f958e808f020c3908e77008e1b3c1d2861d1049011e52691188027004c5e58013032a51ac28e87210d3219a4638801709f613f406e808306ee001c0778047065e01340f9812d1cfe0062023c01701060ddc27e800701de043402391d917a61c742d58d9d166a04fc1cc8bc0808f002400086bf299a03b44224013802e037402c84fd01060ddc390868b008e001c0778493002a019c28e86cf074a1844034806b065e016c00082d10732017c4158bd300262f0a02dc32f0bc603bc34585c709f613f48ec807b00fe016c068810d046e247203fc4fb15ae207c314882b16f22f4c08682be80f704b4887817880d7020c27e84fb008e0ddc003801701de124c00a80670d9e0374390804d025a443c2dd8a3128e501a627e800701de171c004806900d60ce4026812d1b1501a6b18922901f1019e39086d3023a5054355808e800f03243fc8006802f01fc06e808306ee13ec033800900160d1c00b806904aa1fdcab3832f14e6124c4c683cf00f5019e06e808306ee3b448db845f0a3a50540338069011901fe06e807f0446016406e808306ee027404087810f2248e41da8a99065a0ce42e08a42813b264c00482d1068e005c54c408189fa03744c98a8501060e641bb8721013a0cb4197833914ea290c8f08ea918e217040f58081105201a454c824714d1027606e84fb1526) (q (ReplayFast.packedGroup 6 0x8a001c00d000a0d6c00780390016001c0018041004a007c01e896922be00b4004400f826e002e0018023000e0104063801b1ff9000e1ad80050056003c008800b000601141f04011800623fa007c02b00720444720800b001e07e42049634801f00a401c800f0056008c0058137003d003e01c824b0086008c015801d0016228c02b852709f200cc0344009804e005a003c0070012008a003c00d068e0d6c008804d09fa13ec00980390046003c01b91b311ee138c003818f007603bc01a401389f60044021881f002a00bc01b80188023008400880db006208c41ad8027006e23dc27d80130916001c1af872e8043004401882312ad6008c19780208063004406d8043006e13ec40f82048023004401f803109f606aa01fc0290023092c1ee824b09f6015c008403180720d6c1e28030805b0a5c016400f801e39ba01ec00f07f900ee14b87b8806b0a5c02f4033801e3982018c00f1fb900be007896e800f34a40034027a606001a012c00f1d21008614b804e803f003c4be401d801e4ff2009c2ab000d003e01c835b001e1e8c009400f86b6000c006802b2c66003c0e681f90812044200dc06500a1003e1ad800f0f4600e4009ca57206210d40159022801f04dc1ad800e802300ac451400f80c607341b2801f00b610e41ef8ff8800f001c0078bb7004a011a007c007001e0cec00880fd00e90046008801306760164007807913b2237446c804914d2053c3cc87450e3a11fc036813d029e1e643a2874f07121c7423f802100d9004e19d800f0e3a004c45387990fca23ec02480228027262c02f85cb14d10046003801101ba011c5dc4011800e003c01a8bb713b201245c981b5090a004a003c011000e03740d38052800f004400e8007070a006c013853714dd009e00885390037004400e8007070a003c0068481037255d43f4879b004e00bc4ef89d72d3a006c4e5402f800e0044007801d070a513c90a4007801a0044007806f1366088c003958d1655009e00e8385001e00440068481289e48544ef87cf131500760078011001a120438e803b00a6020c390800706ee262c09f807107d61ebc4eb841d2bee14943ee941f0f0e0bbc898401193b2003c1688022801f00f40308027002200cc38f805507d600c400e8083068600bc1bb8393001d00c60308027002200cc38f803d00620ddc1cc839d00761b140174031804e004402a83eb00ee00fc017854b0062012a01fc03f006600f403b83892c3a012a02ac027002200cc01e807700aa00bca8f803f000e012a02ac02701ba0042013c6bb00d6017401386bb007a0154019802f00a6003424187cf001e006e33780770682006c107956b03e2019c35d84fd049e56f202ec6bb00ba01ae023803280bb003435d8055005e00f40198483065e31ea02ac1a700a600ca009c5cd0676004a029c05300ba008a029c03b0d42015401e81b906fe014a02ac0470076015427e83ea80ab0dfc35088b4808f01ec023403b807601545c489cd00e62e1202ac055171627340038b8080ab27345c2806b0861011e01a8bbe804b01d403c803f11ca23a4023805507d603745368535090e1c6c6c6802504c9015602a8077172e01f4536839d0a9600c203ec389008e162401f407b80ea00d4039801080eb277401e833b00ea22dc4c54075806a03744ef4035837200d44ee803d1062232a01ac035008e10c202ac06f165100d603a807b036e01dc01a805500fe01f425887e90f36020420c8c4c810300d40dd810b120e552203fc055065a03f202ac07700aa00d40dd81b700ee01fc013810b2a92018c483800d014a4d74241920080ff01dc19b85cb009501f605288f700c6024203ac2d10d761bec03a961a80f706dc03d8a6d005e121c53185cd08821ba431c407b836e11f418487df0fd220243cd816500f6011c304853b1b2d01ee409803e80f3080403bc02d004501d61c580108027004c17440658cfa019200fc01f1ffd01ce19d80fc804b01d405380a9004a03ac08283d3005603c2032c5d300c901c6077873280c301bc0304031806201da037c06f004501b606280b31221019610f8064801b0034050406b801a0c62034c00d0191019600680f880c3003417e405f801a095202ec00d117d01460068060809f003435f4049801a5492023c00d215901160068dac808300342f7403f801a2eea01ec00d13b500ee0068b86806700345da402f801a29aa013c00d16f5005e006848c802300345de400f801a2ec2002c023001a124c00280dd18fa005c0168293007a0a3c9d0800f2716004404c4017800a0a3c01e89ed15a5004606e842b001a09541c08318800b008c01c8033002212f401e829300820014026801708be07649c58027006e0482013c45f15b608b411c902f0c62366480f803f005e009c05f85951289005e00b84fd0021005e0028023007200cc0e980110526005c1a08037041e13e400582d91bd9005e00b8005052600cc11c8d99007a2b6c817822d004600e400884bd201a06a47704017801a005c002802300720a3c01e8293008200ec02286091686288433f8089271657a4286933b00e1011600690211f86021c01b88f7019900ee0068017000a00e4008803d052601145a1860906160a4c01e8011007200140228041009a4e2c03982ef1f35005e0028039002200f41498017007603d4022ca210cfe) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34192 : (runProg 6 (evenMask 217) (s34192,get4 s34192 0) p34192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h58 h70 h72 h76 h88 h90 h96 h100 h102 h108 h112 h118 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34192 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,Z7688,(R u1 Z3 1)⟩,⟨Z970,(R (R Z4863 u72 72) u100 100),Z970,Z970⟩,⟨Z1824,(R Z5776 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2743 113),Z7133,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4208,(R (R Z7807 u58 58) u122 122),(R u1 Z213 1)⟩,⟨Z1087,Z5137,Z1087,Z1087⟩,⟨Z2047,Z6302,Z2047,Z2047⟩,⟨(R Z3093 u58 58),Z7249,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u15 Z529 15),Z4460,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5299 u112 112),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2295,(R (R Z6672 u58 58) u122 122),Z2295,Z2295⟩,⟨(R u127 Z3258 127),(R Z7407 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4724,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u26 Z1506 26),(R Z5444 u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2531 113),Z6821,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3572,(R (R (R Z7551 u58 58) u88 88) u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R Z7716 u118 118),(R u65 Z32 65)⟩,⟨Z986,(R Z4892 u72 72),Z986,Z986⟩,⟨(R Z1920 u102 102),Z5851,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),(R Z7170 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z4254,(R Z7849 u118 118),(R (R u70 Z298 70) u102 102)⟩,⟨(R Z1154 u31 31),Z5192,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2109,(R (R (R Z6399 u58 58) u88 88) u122 122),Z2109,Z2109⟩,⟨(R u63 Z3128 63),Z7275,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4558 u100 100),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1382,Z5320,Z1382,Z1382⟩,⟨(R u38 Z2350 38),Z6741,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3291 127),(R (R Z7452 u58 58) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4774 u72 72) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5488,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2570 113),Z6844,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3633,Z7594,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4000 u72 72),(R (R Z7747 u58 58) u122 122),(R u65 Z69 65)⟩,⟨(R Z1017 u88 88),Z5068,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2001,Z6000,Z2001,Z2001⟩,⟨Z2902,Z7195,Z2902,Z2902⟩⟩,⟨⟨(R Z374 u6 6),Z4310,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1192,Z5216,Z1192,Z1192⟩,⟨Z2143,(R (R Z6492 u58 58) u122 122),Z2143,Z2143⟩,⟨Z3192,(R Z7316 u88 88),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z622 15),(R Z4634 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u76 Z1428 76),Z5360,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2367,(R Z6765 u88 88),Z2367,Z2367⟩,⟨Z3392,(R Z7506 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4794 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5594 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6873 u58 58) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3697,Z7640,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z139,(R Z4044 u72 72),Z7776,Z139⟩,⟨Z1059,Z5087,Z1059,Z1059⟩,⟨(R u38 Z2031 38),Z6156,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u63 Z3024 63),Z7227,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4358,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1282 u90 90),Z5256,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2204,(R Z6594 u118 118),Z2204,Z2204⟩,⟨(R u63 Z3233 63),(R (R Z7352 u58 58) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z694,Z4682,Z694,Z694⟩,⟨Z1479,Z5402,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6795 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3498,(R Z7527 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z917,(R (R Z4828 u72 72) u100 100),Z917,Z917⟩,⟨Z1765,(R Z5689 u112 112),Z1765,Z1765⟩,⟨Z2686,Z7072,Z2686,Z2686⟩,⟨Z3760,Z7660,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,Z7694,(R u65 Z19 65)⟩,⟨Z974,(R (R Z4867 u72 72) u100 100),Z974,Z974⟩,⟨Z1831,(R (R Z5784 u100 100) u112 112),Z1831,Z1831⟩,⟨(R u38 Z2767 38),Z7142,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4228,(R (R (R Z7817 u58 58) u118 118) u122 122),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1097 u6 6),(R Z5155 u100 100),(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z6347 u58 58) u122 122),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R (R Z3097 u44 44) u58 58),Z7254,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4476 u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1355,Z5305,Z1355,Z1355⟩,⟨Z2326,(R (R Z6700 u58 58) u122 122),Z2326,Z2326⟩,⟨(R u127 Z3263 127),Z7424,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4752 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5452,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2535 113),(R Z6827 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3591,(R (R (R Z7563 u58 58) u88 88) u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R Z7728 u118 118),(R u1 Z38 1)⟩,⟨Z990,(R (R Z4898 u72 72) u112 112),Z990,Z990⟩,⟨(R u38 Z1926 38),(R Z5870 u112 112),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2852 127),Z7176,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4266,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1174,(R Z5198 u100 100),Z1174,Z1174⟩,⟨Z2116,Z6438,Z2116,Z2116⟩,⟨(R u127 Z3152 127),(R (R Z7282 u58 58) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4572 u100 100),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1392,Z5325,Z1392,Z1392⟩,⟨Z2355,Z6748,Z2355,Z2355⟩,⟨Z3317,(R Z7472 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z755 79),(R Z4779 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5493,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6849,Z2594,Z2594⟩,⟨Z3642,(R (R Z7611 u58 58) u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4012 u72 72) u100 100),(R Z7752 u118 118),(R u1 Z91 1)⟩,⟨(R Z1021 u88 88),Z5072,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2007,(R Z6022 u118 118),Z2007,Z2007⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7203 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z378,Z4324,Z378,Z378⟩,⟨Z1198,Z5220,Z1198,Z1198⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z6532 u58 58) u122 122),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3201,(R (R Z7331 u58 58) u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),Z4644,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5376 u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2384,Z6770,Z2384,Z2384⟩,⟨Z3428,(R (R (R Z7511 u58 58) u88 88) u122 122),Z3428,Z3428⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4798 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5615 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2655,(R (R Z6882 u58 58) u122 122),Z2655,Z2655⟩,⟨Z3716,Z7644,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z153,(R Z4152 u100 100),(R (R Z7781 u58 58) u122 122),Z153⟩,⟨Z1070,(R Z5098 u112 112),Z1070,Z1070⟩,⟨Z2035,Z6182,Z2035,Z2035⟩,⟨(R u127 Z3045 127),Z7231,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4363,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1287,(R Z5272 u100 100),Z1287,Z1287⟩,⟨(R Z2214 u44 44),Z6604,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3241 63),Z7370,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,(R Z4694 u112 112),Z704,Z704⟩,⟨Z1491,(R Z5412 u112 112),Z1491,Z1491⟩,⟨(R Z2476 u44 44),(R Z6799 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3510,(R Z7531 u88 88),Z3510,Z3510⟩⟩,⟨⟨Z941,(R (R Z4834 u72 72) u112 112),Z941,Z941⟩,⟨Z1788,(R Z5704 u112 112),Z1788,Z1788⟩,⟨Z2695,(R Z7086 u88 88),Z2695,Z2695⟩,⟨Z3764,(R (R Z7666 u58 58) u122 122),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,Z7701,(R u65 Z23 65)⟩,⟨Z978,(R Z4881 u72 72),Z978,Z978⟩,⟨Z1871,(R Z5819 u112 112),Z1871,Z1871⟩,⟨Z2806,(R Z7150 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),(R Z4238 u112 112),(R Z7828 u118 118),(R u65 Z238 65)⟩,⟨(R u70 Z1110 70),Z5177,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R Z6370 u88 88),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R u108 Z3114 108),Z7262,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4492,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1364 u31 31),(R Z5309 u112 112),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2339,(R (R Z6708 u58 58) u122 122),Z2339,Z2339⟩,⟨(R u63 Z3267 63),Z7434,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4760 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1516 32),(R Z5467 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2540 113),Z6832,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3614,Z7569,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3980 u72 72),(R (R (R Z7732 u58 58) u118 118) u122 122),(R u1 Z45 1)⟩,⟨Z1000,(R Z4902 u72 72),Z1000,Z1000⟩,⟨(R u38 Z1932 38),Z5960,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2871,Z7184,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z340 79),(R Z4298 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z5203,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2128,Z6450,Z2128,Z2128⟩,⟨(R u127 Z3163 127),(R Z7290 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4578 u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u26 Z1396 26),Z5346,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u38 Z2359 38),Z6753,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3324,(R (R (R Z7488 u58 58) u118 118) u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4783 u72 72),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 Z1623 32),Z5500,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u49 Z2610 49),(R (R Z6855 u58 58) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3656,(R (R Z7629 u58 58) u122 122),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4026 u72 72),(R (R Z7758 u58 58) u122 122),(R u65 Z116 65)⟩,⟨Z1045,(R Z5078 u100 100),Z1045,Z1045⟩,⟨Z2019,(R (R Z6028 u58 58) u122 122),Z2019,Z2019⟩,⟨(R u49 Z2932 49),(R Z7208 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4344,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1202 32),Z5240,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2167,Z6558,Z2167,Z2167⟩,⟨Z3219,Z7336,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z658 79),(R Z4657 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1455,(R Z5381 u100 100),Z1455,Z1455⟩,⟨(R Z2397 u112 112),(R (R Z6778 u58 58) u122 122),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3458,(R Z7515 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z902,(R Z4805 u72 72),Z902,Z902⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨Z2666,Z7044,Z2666,Z2666⟩,⟨Z3722,Z7649,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4176 u112 112),(R Z7794 u118 118),(R Z165 u12 12)⟩,⟨Z1075,Z5119,Z1075,Z1075⟩,⟨Z2039,(R (R Z6230 u58 58) u122 122),Z2039,Z2039⟩,⟨(R u127 Z3056 127),Z7238,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4424,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u26 Z1293 26),(R Z5276 u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u108 Z2224 108),(R (R Z6627 u58 58) u122 122),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3250 127),(R (R Z7394 u58 58) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,Z4708,Z710,Z710⟩,⟨Z1496,Z5416,Z1496,Z1496⟩,⟨(R u49 Z2515 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3524,(R (R Z7537 u88 88) u118 118),Z3524,Z3524⟩⟩,⟨⟨Z951,(R (R Z4839 u72 72) u100 100),Z951,Z951⟩,⟨(R Z1812 u100 100),(R (R Z5764 u100 100) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2699 u100 100),(R (R Z7106 u58 58) u122 122),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3774,(R (R Z7672 u58 58) u122 122),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,Z7708,(R u65 Z27 65)⟩,⟨Z982,(R Z4886 u72 72),Z982,Z982⟩,⟨Z1911,Z5844,Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R (R Z7157 u58 58) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z4244,(R (R (R Z7832 u58 58) u118 118) u122 122),(R (R u70 Z294 70) u72 72)⟩,⟨Z1130,(R Z5187 u112 112),Z1130,Z1130⟩,⟨Z2086,(R Z6386 u88 88),Z2086,Z2086⟩,⟨(R Z3119 u122 122),Z7268,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z593 76),Z4502,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1371,Z5314,Z1371,Z1371⟩,⟨Z2345,Z6731,Z2345,Z2345⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7442 u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4767 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1535,(R Z5472 u100 100),Z1535,Z1535⟩,⟨(R u49 Z2545 49),(R (R Z6838 u58 58) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3618,Z7581,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3988 u72 72),(R Z7739 u118 118),(R u65 Z65 65)⟩,⟨Z1010,Z5060,Z1010,Z1010⟩,⟨(R u38 Z1941 38),Z5990,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2880,(R Z7188 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z346 79),Z4303,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1187 32),Z5207,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2134,Z6478,Z2134,Z2134⟩,⟨Z3175,(R Z7309 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z612 76),(R Z4588 u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5350,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u38 Z2363 38),Z6760,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3351,(R Z7502 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z4789 u72 72) u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5505 u112 112),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2624 113),Z6865,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3680,Z7634,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4036 u72 72) u112 112),(R (R Z7767 u58 58) u122 122),(R u65 Z127 65)⟩,⟨Z1052,Z5083,Z1052,Z1052⟩,⟨Z2027,Z6128,Z2027,Z2027⟩,⟨(R u113 Z2956 113),(R (R (R Z7214 u58 58) u88 88) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4353 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1273,(R Z5248 u100 100),Z1273,Z1273⟩,⟨(R u108 Z2177 108),(R (R Z6567 u58 58) u122 122),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3227 u118 118),Z7343,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z671,Z4668,Z671,Z671⟩,⟨(R Z1469 u31 31),Z5396,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6784,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3489,(R Z7522 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R Z912 u90 90),(R (R Z4809 u72 72) u112 112),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5652,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2678,(R (R Z7052 u58 58) u122 122),Z2678,Z2678⟩,⟨Z3739,Z7654,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4192,Z7799,(R u76 Z181 76)⟩,⟨Z1080,Z5126,Z1080,Z1080⟩,⟨(R u38 Z2043 38),(R (R Z6291 u58 58) u122 122),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3063 127),Z7245,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4452,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u26 Z1300 26),(R Z5294 u112 112),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6648 u118 118),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u127 Z3254 127),(R Z7400 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4716 u112 112),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5439 u112 112),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2527 113),Z6815,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3542,(R (R (R Z7545 u58 58) u88 88) u122 122),Z3542,Z3542⟩⟩,⟨⟨Z965,(R Z4848 u72 72),Z965,Z965⟩,⟨Z1817,(R (R Z5770 u100 100) u112 112),Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R (R Z7127 u58 58) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3799,(R (R Z7684 u58 58) u122 122),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,Z7689,(R u1 Z8 1)⟩,⟨Z971,(R (R (R Z4864 u72 72) u100 100) u112 112),Z971,Z971⟩,⟨Z1825,(R (R Z5779 u100 100) u112 112),Z1825,Z1825⟩,⟨(R u113 Z2744 113),Z7134,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4214 u100 100),(R Z7813 u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1089,(R Z5150 u100 100),Z1089,Z1089⟩,⟨Z2048,Z6338,Z2048,Z2048⟩,⟨(R (R Z3094 u44 44) u58 58),Z7250,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z531 15),Z4462,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u26 Z1314 26) u58 58),Z5300,(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2312,(R Z6696 u118 118),Z2312,Z2312⟩,⟨(R u127 Z3259 127),(R Z7408 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4728,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u26 Z1507 26),Z5447,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2532 113),Z6822,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3575,(R (R (R Z7556 u58 58) u88 88) u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R (R Z7717 u58 58) u122 122),(R u65 Z34 65)⟩,⟨Z987,(R Z4893 u72 72),Z987,Z987⟩,⟨(R Z1922 u102 102),(R Z5865 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),(R (R Z7171 u58 58) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),Z4256,(R (R Z7850 u58 58) u122 122),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨Z1167,Z5193,Z1167,Z1167⟩,⟨Z2110,(R (R (R Z6400 u58 58) u88 88) u122 122),Z2110,Z2110⟩,⟨(R u63 Z3139 63),(R Z7276 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4560 u100 100),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1388,Z5321,Z1388,Z1388⟩,⟨Z2351,Z6745,Z2351,Z2351⟩,⟨(R u127 Z3292 127),Z7458,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4776 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5490 u112 112),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2571 113),Z6845,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3637,(R (R Z7596 u58 58) u122 122),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4002 u72 72),Z7748,(R u65 Z70 65)⟩,⟨(R Z1018 u88 88),(R Z5069 u112 112),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2002,Z6004,Z2002,Z2002⟩,⟨(R Z2906 u118 118),Z7199,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R Z375 u6 6),Z4312,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u32 Z1193 32),Z5217,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2145,Z6522,Z2145,Z2145⟩,⟨Z3197,(R Z7317 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),(R Z4636 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1429,Z5362,Z1429,Z1429⟩,⟨(R u38 Z2368 38),Z6767,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3395,(R Z7508 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4795 u72 72) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5595,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z6878,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3703,(R Z7641 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z141,(R Z4046 u72 72),Z7778,Z141⟩,⟨Z1063,(R Z5092 u100 100),Z1063,Z1063⟩,⟨(R u38 Z2032 38),(R Z6164 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3025 63),Z7228,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4360,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1283 u90 90),(R Z5269 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2205,(R (R Z6598 u58 58) u122 122),Z2205,Z2205⟩,⟨(R u63 Z3234 63),Z7355,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z695 u6 6),Z4684,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1480,Z5405,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6796 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3500,(R Z7528 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z922,(R Z4830 u72 72),Z922,Z922⟩,⟨Z1770,Z5690,Z1770,Z1770⟩,⟨Z2688,(R (R Z7081 u58 58) u122 122),Z2688,Z2688⟩,⟨Z3761,Z7663,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R Z7695 u118 118),(R u65 Z20 65)⟩,⟨Z975,(R Z4876 u72 72),Z975,Z975⟩,⟨Z1834,(R (R Z5785 u100 100) u112 112),Z1834,Z1834⟩,⟨(R u38 Z2769 38),(R (R Z7144 u58 58) u122 122),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z232 65),Z4232,Z7820,(R u65 Z232 65)⟩,⟨(R Z1100 u6 6),(R Z5156 u100 100),(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R Z6348 u58 58) u122 122),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R u108 Z3105 108),(R Z7255 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4482,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1356,Z5306,Z1356,Z1356⟩,⟨Z2327,(R Z6702 u118 118),Z2327,Z2327⟩,⟨Z3264,Z7426,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z735 15),(R Z4753 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5453,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2536 113),(R (R Z6828 u58 58) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3593,(R (R Z7564 u88 88) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R (R Z7729 u58 58) u122 122),(R u1 Z39 1)⟩,⟨Z995,(R (R Z4899 u72 72) u112 112),Z995,Z995⟩,⟨(R u38 Z1927 38),(R Z5871 u112 112),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2855,Z7177,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),(R Z4274 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z5200,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,(R Z6442 u118 118),Z2121,Z2121⟩,⟨(R u127 Z3153 127),Z7287,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4573 u100 100) u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1393,Z5326,Z1393,Z1393⟩,⟨(R u38 Z2356 38),Z6749,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3318,(R (R Z7473 u58 58) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4780 u72 72) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5495 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6852,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3644,(R (R Z7617 u58 58) u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4018 u72 72),(R (R Z7753 u58 58) u122 122),(R u1 Z92 1)⟩,⟨(R Z1022 u88 88),Z5073,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2009,(R Z6024 u118 118),Z2009,Z2009⟩,⟨(R Z2910 u88 88),(R Z7204 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z379 u6 6),(R Z4330 u100 100),(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1199 32),Z5221,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2163 108),Z6540,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3202 u58 58),Z7333,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z648 79),Z4648,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1447,(R (R Z5378 u100 100) u112 112),Z1447,Z1447⟩,⟨Z2393,Z6772,Z2393,Z2393⟩,⟨Z3452,(R Z7512 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4800 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5628 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2661,(R (R (R Z6883 u58 58) u118 118) u122 122),Z2661,Z2661⟩,⟨Z3718,Z7645,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z160,Z4164,(R (R Z7786 u58 58) u122 122),Z160⟩,⟨Z1071,Z5099,Z1071,Z1071⟩,⟨Z2036,Z6194,Z2036,Z2036⟩,⟨(R u127 Z3049 127),Z7235,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z466,Z4364,Z466,Z466⟩,⟨(R u26 Z1289 26),(R (R Z5273 u100 100) u112 112),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2217 108),Z6616,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7379,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4696 u112 112),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1492,(R Z5413 u112 112),Z1492,Z1492⟩,⟨(R Z2477 u44 44),(R Z6800 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3517,(R Z7532 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z948,(R Z4835 u72 72),Z948,Z948⟩,⟨Z1789,Z5706,Z1789,Z1789⟩,⟨(R Z2696 u100 100),(R Z7088 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3765,Z7669,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,Z7702,(R u65 Z24 65)⟩,⟨Z979,(R Z4882 u72 72),Z979,Z979⟩,⟨(R u38 Z1873 38),Z5820,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2814 63),(R (R Z7151 u58 58) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4239 u112 112),(R (R Z7829 u58 58) u122 122),(R u65 Z239 65)⟩,⟨(R u70 Z1119 70),(R Z5179 u112 112),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R Z6374 u88 88),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,⟨Z3115,(R Z7263 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z555 79),Z4496,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1366 u31 31),Z5310,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2342,(R (R (R Z6710 u58 58) u118 118) u122 122),Z2342,Z2342⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7436,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4764 u72 72) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u26 Z1517 26),(R (R Z5469 u100 100) u112 112),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2541,Z6835,Z2541,Z2541⟩,⟨Z3615,Z7571,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3982 u72 72),Z7734,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,(R Z4903 u72 72),Z1004,Z1004⟩,⟨(R u38 Z1935 38),Z5970,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2872,Z7185,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z341 79),(R Z4300 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1181,(R Z5204 u112 112),Z1181,Z1181⟩,⟨Z2130,Z6452,Z2130,Z2130⟩,⟨(R u127 Z3164 127),(R (R Z7291 u58 58) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4580 u100 100),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u26 Z1398 26),Z5347,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2360,Z6754,Z2360,Z2360⟩,⟨Z3325,(R Z7494 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z762 15),(R Z4784 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u32 Z1624 32),Z5501,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2621 113),Z6856,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3661,(R (R Z7631 u58 58) u122 122),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4028 u72 72),Z7763,(R u65 Z117 65)⟩,⟨Z1046,Z5080,Z1046,Z1046⟩,⟨Z2022,(R Z6114 u88 88),Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R Z7211 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1205,(R Z5243 u112 112),Z1205,Z1205⟩,⟨Z2169,(R Z6562 u118 118),Z2169,Z2169⟩,⟨(R (R Z3224 u118 118) u122 122),Z7340,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4659 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1464,Z5390,Z1464,Z1464⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6779 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3460,(R Z7519 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z903,(R Z4806 u72 72),Z903,Z903⟩,⟨(R u38 Z1723 38),(R Z5647 u112 112),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2667,Z7046,Z2667,Z2667⟩,⟨Z3733,(R Z7650 u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4184,(R (R Z7795 u58 58) u122 122),(R Z166 u12 12)⟩,⟨Z1076,Z5121,Z1076,Z1076⟩,⟨Z2040,(R (R Z6231 u58 58) u122 122),Z2040,Z2040⟩,⟨(R u127 Z3057 127),Z7239,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4430 u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u26 Z1294 26),(R Z5288 u112 112),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u108 Z2225 108),(R (R Z6628 u58 58) u122 122),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3251 127),(R (R Z7396 u58 58) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4710 u112 112),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1497,Z5417,Z1497,Z1497⟩,⟨(R u49 Z2524 49),(R (R (R Z6805 u58 58) u88 88) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,(R (R (R Z7538 u58 58) u88 88) u122 122),Z3528,Z3528⟩⟩,⟨⟨Z952,(R Z4842 u72 72),Z952,Z952⟩,⟨(R Z1813 u100 100),(R Z5765 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,Z7108,Z2700,Z2700⟩,⟨Z3793,(R (R Z7677 u58 58) u122 122),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R Z7710 u118 118),(R u65 Z28 65)⟩,⟨Z983,(R Z4887 u72 72),Z983,Z983⟩,⟨Z1912,(R Z5847 u112 112),Z1912,Z1912⟩,⟨(R u127 Z2837 127),(R (R Z7162 u58 58) u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),Z4246,(R (R Z7839 u58 58) u122 122),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1133,(R Z5188 u112 112),Z1133,Z1133⟩,⟨Z2089,(R Z6390 u88 88),Z2089,Z2089⟩,⟨Z3124,(R Z7270 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z594 76),Z4504,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1375,Z5315,Z1375,Z1375⟩,⟨Z2347,(R Z6734 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3272 63),(R (R Z7443 u58 58) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4768 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1536,Z5481,Z1536,Z1536⟩,⟨(R u49 Z2547 49),Z6839,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3619,(R Z7586 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3990 u72 72),(R (R Z7740 u58 58) u122 122),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1011,(R Z5063 u100 100),Z1011,Z1011⟩,⟨(R u38 (R Z1946 u6 6) 38),Z5992,(R u38 (R Z1946 u6 6) 38),(R u38 (R Z1946 u6 6) 38)⟩,⟨Z2883,Z7191,Z2883,Z2883⟩⟩,⟨⟨(R Z349 u72 72),Z4304,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1188,Z5210,Z1188,Z1188⟩,⟨Z2135,(R Z6486 u118 118),Z2135,Z2135⟩,⟨Z3177,(R Z7310 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z618,Z4624,Z618,Z618⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5351,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2364,Z6761,Z2364,Z2364⟩,⟨Z3352,(R Z7503 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4791 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5506,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2632 113),Z6866,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3683,Z7635,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4038 u72 72),(R (R (R Z7768 u58 58) u118 118) u122 122),(R u65 Z128 65)⟩,⟨Z1053,(R Z5084 u112 112),Z1053,Z1053⟩,⟨Z2028,Z6132,Z2028,Z2028⟩,⟨(R u113 Z2958 113),Z7220,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4354 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1274,Z5251,Z1274,Z1274⟩,⟨Z2180,(R (R Z6568 u58 58) u122 122),Z2180,Z2180⟩,⟨(R (R Z3228 u118 118) u122 122),Z7346,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z690,Z4672,Z690,Z690⟩,⟨(R Z1470 u31 31),Z5398,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6790,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3491,(R Z7523 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z913,(R Z4810 u72 72),Z913,Z913⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5668 u100 100) u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2680,Z7058,Z2680,Z2680⟩,⟨Z3756,Z7657,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4194,Z7800,(R (R Z190 u72 72) u100 100)⟩,⟨Z1081,(R Z5128 u100 100),Z1081,Z1081⟩,⟨(R u38 Z2044 38),(R (R Z6292 u58 58) u122 122),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3068,(R Z7246 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z500 76),(R Z4454 u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u26 Z1302 26),Z5295,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z6651 u58 58) u122 122),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3255 127),(R Z7401 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z716,(R Z4718 u112 112),Z716,Z716⟩,⟨(R u32 Z1502 32),Z5440,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2528 113),(R (R Z6817 u58 58) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3546,(R Z7548 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z966,(R (R Z4860 u72 72) u100 100),Z966,Z966⟩,⟨Z1819,(R Z5771 u100 100),Z1819,Z1819⟩,⟨(R u49 Z2719 49),Z7128,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3813,(R Z7685 u118 118),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3831,Z7690,(R u1 Z12 1)⟩,⟨Z972,(R (R Z4865 u72 72) u100 100),Z972,Z972⟩,⟨Z1828,(R Z5780 u100 100),Z1828,Z1828⟩,⟨(R u113 Z2745 113),(R Z7135 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4216 u100 100),(R (R Z7814 u58 58) u122 122),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1091,(R (R Z5153 u100 100) u112 112),Z1091,Z1091⟩,⟨Z2049,(R Z6342 u118 118),Z2049,Z2049⟩,⟨(R (R Z3095 u44 44) u58 58),Z7251,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z536 u12 12),Z4464,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1341,(R Z5303 u112 112),Z1341,Z1341⟩,⟨Z2318,(R (R Z6698 u58 58) u122 122),Z2318,Z2318⟩,⟨(R u127 Z3260 127),(R (R Z7409 u88 88) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4732,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1510,(R Z5450 u112 112),Z1510,Z1510⟩,⟨(R u113 Z2533 113),Z6823,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3578,(R Z7561 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R (R Z7722 u58 58) u122 122),Z35⟩,⟨Z988,(R Z4896 u72 72),Z988,Z988⟩,⟨Z1923,Z5867,Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R (R (R Z7172 u58 58) u118 118) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z4262,(R (R (R Z7851 u58 58) u118 118) u122 122),Z300⟩,⟨Z1168,Z5195,Z1168,Z1168⟩,⟨Z2113,Z6402,Z2113,Z2113⟩,⟨(R u63 Z3140 63),(R (R Z7277 u58 58) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4564 u100 100),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1389,(R Z5323 u112 112),Z1389,Z1389⟩,⟨Z2352,(R Z6746 u118 118),Z2352,Z2352⟩,⟨(R u127 Z3295 127),(R Z7459 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4777 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1550 u96 96),Z5491,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2577 113),(R Z6846 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3639,Z7602,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4004 u72 72),Z7750,(R u65 Z71 65)⟩,⟨(R Z1019 u88 88),Z5070,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2004,Z6006,Z2004,Z2004⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7200 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R Z376 u6 6),Z4318,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R u32 Z1196 32),(R Z5218 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2154,(R (R Z6530 u58 58) u122 122),Z2154,Z2154⟩,⟨(R Z3198 u58 58),(R (R Z7318 u88 88) u118 118),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z645 79),Z4638,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u76 Z1430 76),(R Z5374 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2380,Z6768,Z2380,Z2380⟩,⟨Z3397,(R Z7509 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4796 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5613 u100 100) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R (R Z6880 u58 58) u122 122),Z2645,Z2645⟩,⟨Z3708,(R (R Z7642 u58 58) u122 122),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z147,Z4128,Z7779,Z147⟩,⟨Z1064,Z5094,Z1064,Z1064⟩,⟨(R u38 Z2033 38),(R (R Z6166 u58 58) u122 122),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3035 63),Z7229,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z455,Z4361,Z455,Z455⟩,⟨(R Z1285 u90 90),(R Z5270 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2210 u44 44),(R (R Z6599 u58 58) u122 122),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3237 63),(R (R Z7361 u58 58) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 Z702 70),Z4688,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1481,(R Z5408 u112 112),Z1481,Z1481⟩,⟨Z2469,(R Z6797 u88 88),Z2469,Z2469⟩,⟨Z3501,(R (R Z7529 u88 88) u118 118),Z3501,Z3501⟩⟩,⟨⟨Z935,(R Z4831 u72 72),Z935,Z935⟩,⟨Z1786,Z5692,Z1786,Z1786⟩,⟨Z2691,(R Z7083 u88 88),Z2691,Z2691⟩,⟨Z3762,Z7664,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R (R Z7696 u58 58) u122 122),(R u65 Z21 65)⟩,⟨Z976,(R (R Z4879 u72 72) u112 112),Z976,Z976⟩,⟨Z1837,(R Z5786 u100 100),Z1837,Z1837⟩,⟨(R u38 Z2773 38),Z7145,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z233 65),Z4236,(R (R Z7822 u58 58) u122 122),(R u65 Z233 65)⟩,⟨Z1107,(R Z5174 u112 112),Z1107,Z1107⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z6350 u88 88),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z3106,(R (R Z7256 u58 58) u122 122),Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4484,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1362 u31 31),(R Z5307 u112 112),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2329,(R (R Z6706 u58 58) u122 122),Z2329,Z2329⟩,⟨(R u63 Z3265 63),(R Z7432 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4755 u72 72),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1514 32),(R Z5465 u100 100),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2537 113),Z6829,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3595,(R (R (R Z7565 u58 58) u88 88) u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R Z7730 u118 118),(R u1 Z43 1)⟩,⟨Z998,(R (R Z4900 u72 72) u112 112),Z998,Z998⟩,⟨(R u38 Z1929 38),Z5872,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2859,Z7178,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),(R Z4276 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z5201,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2122,(R (R Z6446 u58 58) u122 122),Z2122,Z2122⟩,⟨(R u127 Z3154 127),(R Z7288 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4575 u100 100) u112 112),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1394,(R Z5342 u100 100),Z1394,Z1394⟩,⟨(R u38 Z2357 38),(R Z6750 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3319,(R (R Z7485 u58 58) u122 122),Z3319,Z3319⟩⟩,⟨⟨Z758,(R Z4781 u72 72),Z758,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5496,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6853,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3649,(R (R Z7622 u58 58) u122 122),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4020 u72 72),Z7755,(R u1 Z104 1)⟩,⟨Z1023,Z5075,Z1023,Z1023⟩,⟨Z2010,(R (R Z6026 u58 58) u122 122),Z2010,Z2010⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7205 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4332 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1200 32),Z5235,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2164 108),Z6544,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3203 u58 58),Z7334,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z656 79),Z4652,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1452,(R Z5379 u100 100),Z1452,Z1452⟩,⟨(R (R Z2395 u102 102) u112 112),Z6775,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3455,(R Z7513 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z864,(R Z4801 u72 72),Z864,Z864⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5634 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,(R Z7039 u88 88),Z2664,Z2664⟩,⟨Z3719,Z7646,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4168,Z7791,(R Z162 u12 12)⟩,⟨Z1072,Z5100,Z1072,Z1072⟩,⟨Z2037,Z6208,Z2037,Z2037⟩,⟨(R u127 Z3050 127),(R Z7236 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z476 26),Z4366,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u26 Z1290 26),(R Z5274 u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2218 108),(R Z6624 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3248 127),(R Z7381 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u70 Z706 70),Z4700,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1494,(R Z5414 u112 112),Z1494,Z1494⟩,⟨Z2478,(R Z6802 u88 88),Z2478,Z2478⟩,⟨Z3519,(R Z7533 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z949,(R Z4836 u72 72),Z949,Z949⟩,⟨Z1791,(R Z5761 u100 100),Z1791,Z1791⟩,⟨(R Z2697 u100 100),(R Z7092 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3767,Z7670,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R Z7703 u118 118),(R u65 Z25 65)⟩,⟨Z980,(R Z4884 u72 72),Z980,Z980⟩,⟨(R u38 Z1879 38),(R Z5839 u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2815 63),Z7155,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z281 70),(R Z4240 u112 112),(R Z7830 u118 118),(R u70 Z281 70)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5183 u112 112),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2083,(R Z6376 u88 88),Z2083,Z2083⟩,⟨(R u108 Z3116 108),(R (R Z7264 u58 58) u122 122),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4498 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1369,Z5311,Z1369,Z1369⟩,⟨Z2343,(R (R (R Z6711 u58 58) u118 118) u122 122),Z2343,Z2343⟩,⟨(R u63 Z3269 63),Z7437,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4765 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u26 Z1519 26),(R Z5470 u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2542 49),Z6836,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3616,(R Z7576 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3984 u72 72),Z7737,(R u65 Z63 65)⟩,⟨Z1005,Z5057,Z1005,Z1005⟩,⟨(R u38 Z1936 38),Z5978,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2875,(R Z7186 u118 118),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z343 79),Z4301,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1184 32),Z5205,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2131,Z6454,Z2131,Z2131⟩,⟨(R u127 Z3165 127),(R (R (R Z7292 u58 58) u118 118) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4582 u100 100),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u32 Z1399 32),(R Z5348 u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2361,Z6755,Z2361,Z2361⟩,⟨Z3326,(R (R (R Z7500 u58 58) u88 88) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4786 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5503 u112 112),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2622 113),(R Z6861 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3668,(R (R (R Z7632 u58 58) u118 118) u122 122),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u72 72),(R (R Z7765 u58 58) u122 122),(R u65 Z118 65)⟩,⟨Z1048,Z5081,Z1048,Z1048⟩,⟨Z2024,Z6122,Z2024,Z2024⟩,⟨(R u113 Z2953 113),(R Z7212 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4350,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1235,Z5245,Z1235,Z1235⟩,⟨(R u108 Z2173 108),(R Z6564 u118 118),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7341 u118 118),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4660 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1465,(R Z5393 u112 112),Z1465,Z1465⟩,⟨(R (R Z2400 u102 102) u112 112),Z6782,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3465,(R (R Z7520 u88 88) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z906,(R Z4807 u72 72),Z906,Z906⟩,⟨Z1736,(R Z5648 u112 112),Z1736,Z1736⟩,⟨Z2670,Z7047,Z2670,Z2670⟩,⟨Z3735,(R (R Z7651 u58 58) u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4188,(R (R (R Z7796 u58 58) u118 118) u122 122),(R Z167 u12 12)⟩,⟨Z1077,(R Z5123 u112 112),Z1077,Z1077⟩,⟨(R u38 Z2041 38),(R (R Z6232 u58 58) u122 122),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3061 127),Z7240,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,(R Z4432 u100 100),Z492,Z492⟩,⟨(R u26 Z1296 26),Z5289,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2241,Z6640,Z2241,Z2241⟩,⟨(R u127 Z3252 127),(R (R (R Z7397 u58 58) u118 118) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4712 u112 112),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1499,(R Z5433 u100 100),Z1499,Z1499⟩,⟨(R u113 Z2525 113),Z6808,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3536,(R Z7539 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z960,(R (R Z4845 u72 72) u112 112),Z960,Z960⟩,⟨(R Z1814 u100 100),(R Z5766 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2705 49),(R Z7116 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3794,Z7682,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R (R Z7711 u58 58) u122 122),(R u65 Z29 65)⟩,⟨Z984,(R Z4888 u72 72),Z984,Z984⟩,⟨(R Z1918 u102 102),(R Z5849 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),(R Z7168 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z4248,(R (R Z7841 u58 58) u122 122),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R Z1150 u31 31),(R Z5189 u112 112),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2105,(R (R Z6394 u88 88) u118 118),Z2105,Z2105⟩,⟨(R u63 Z3125 63),(R (R Z7271 u58 58) u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4508,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1376,(R Z5317 u100 100),Z1376,Z1376⟩,⟨Z2348,Z6738,Z2348,Z2348⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7444,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4769 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1546,(R Z5484 u112 112),Z1546,Z1546⟩,⟨(R u49 Z2548 49),Z6840,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3620,(R (R Z7587 u58 58) u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3992 u72 72),Z7741,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1012,Z5065,Z1012,Z1012⟩,⟨Z1977,Z5994,Z1977,Z1977⟩,⟨Z2884,Z7192,Z2884,Z2884⟩⟩,⟨⟨Z359,Z4306,Z359,Z359⟩,⟨(R u32 Z1190 32),(R Z5212 u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2136,(R (R Z6490 u58 58) u122 122),Z2136,Z2136⟩,⟨Z3186,(R Z7311 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z619 15),Z4628,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u26 Z1409 26),Z5356,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u38 Z2365 38),(R Z6762 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3357,(R Z7504 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4792 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5507,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2633 113),(R Z6867 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3684,Z7636,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4040 u72 72),Z7769,(R u65 Z129 65)⟩,⟨Z1057,Z5085,Z1057,Z1057⟩,⟨Z2029,Z6140,Z2029,Z2029⟩,⟨(R Z2961 u122 122),(R Z7225 u118 118),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4355 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1277,(R Z5254 u112 112),Z1277,Z1277⟩,⟨(R Z2187 u122 122),Z6570,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3229 u118 118) u122 122),Z7350,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R Z692 u6 6),Z4676,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1471 u31 31),(R Z5399 u112 112),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6791 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3495,(R Z7524 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z914 u90 90),(R Z4811 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5669 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2682,Z7065,Z2682,Z2682⟩,⟨Z3758,(R Z7658 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z194,Z4196,(R Z7801 u118 118),Z194⟩,⟨Z1083,Z5131,Z1083,Z1083⟩,⟨(R u38 Z2045 38),(R Z6294 u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3071,(R (R Z7247 u58 58) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R Z510 u90 90),(R Z4456 u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1305 26),Z5296,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z6670 u58 58) u122 122),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3256 127),(R Z7402 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4720 u112 112),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u32 Z1503 32),Z5441,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2529 113),Z6819,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3547,(R Z7549 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z967,(R (R Z4861 u72 72) u100 100),Z967,Z967⟩,⟨Z1821,(R Z5773 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2738 113),Z7129,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3826,(R (R Z7686 u58 58) u122 122),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3832,Z7693,(R u1 Z18 1)⟩,⟨Z973,(R (R Z4866 u72 72) u100 100),Z973,Z973⟩,⟨Z1830,(R (R Z5783 u100 100) u112 112),Z1830,Z1830⟩,⟨(R Z2750 u118 118),(R (R Z7136 u58 58) u122 122),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4224,(R (R Z7816 u58 58) u122 122),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1094,(R Z5154 u100 100),Z1094,Z1094⟩,⟨Z2050,(R (R Z6346 u58 58) u122 122),Z2050,Z2050⟩,⟨(R Z3096 u44 44),Z7253,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4468,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1343,Z5304,Z1343,Z1343⟩,⟨Z2319,(R (R Z6699 u58 58) u122 122),Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R (R Z7422 u58 58) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4751 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5451,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2534 113),Z6826,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3589,(R (R Z7562 u88 88) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,Z7727,(R u1 Z37 1)⟩,⟨Z989,(R Z4897 u72 72),Z989,Z989⟩,⟨(R u38 Z1925 38),(R Z5869 u112 112),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2850 127),(R Z7174 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4264,(R (R (R Z7852 u58 58) u118 118) u122 122),(R u15 Z302 15)⟩,⟨Z1171,Z5196,Z1171,Z1171⟩,⟨Z2115,Z6406,Z2115,Z2115⟩,⟨(R u127 Z3151 127),Z7279,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4568 u100 100),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1390,Z5324,Z1390,Z1390⟩,⟨(R u38 Z2353 38),(R (R Z6747 u58 58) u122 122),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7470,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4778 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5492,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R (R Z2593 u118 118) u122 122),(R (R Z6847 u58 58) u122 122),(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩,⟨Z3641,(R (R Z7604 u58 58) u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4010 u72 72) u100 100),Z7751,Z88⟩,⟨Z1020,Z5071,Z1020,Z1020⟩,⟨Z2006,Z6014,Z2006,Z2006⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7201 u58 58) u122 122),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R Z377 u6 6),Z4320,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u32 Z1197 32),Z5219,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2157 u44 44) u58 58),(R (R Z6531 u58 58) u122 122),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R Z3200 u58 58),(R (R (R Z7319 u58 58) u88 88) u122 122),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z646 79),Z4640,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u76 Z1440 76),(R Z5375 u100 100),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2381,Z6769,Z2381,Z2381⟩,⟨Z3399,(R (R Z7510 u88 88) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4797 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5614 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R Z6881 u118 118),Z2647,Z2647⟩,⟨Z3710,Z7643,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z148,Z4144,(R Z7780 u118 118),Z148⟩,⟨Z1065,Z5095,Z1065,Z1065⟩,⟨(R u38 Z2034 38),(R (R Z6168 u58 58) u122 122),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3037 63),Z7230,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4362,Z459,Z459⟩,⟨(R Z1286 u90 90),(R Z5271 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2212 u44 44),(R (R Z6600 u58 58) u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3238 63),Z7363,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z703,Z4692,Z703,Z703⟩,⟨Z1482,Z5409,Z1482,Z1482⟩,⟨(R Z2475 u44 44),(R Z6798 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3505,(R (R (R Z7530 u58 58) u88 88) u122 122),Z3505,Z3505⟩⟩,⟨⟨Z940,(R Z4832 u72 72),Z940,Z940⟩,⟨Z1787,Z5701,Z1787,Z1787⟩,⟨(R Z2694 u100 100),(R Z7085 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3763,(R Z7665 u118 118),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,Z7698,(R u65 Z22 65)⟩,⟨Z977,(R Z4880 u72 72),Z977,Z977⟩,⟨(R Z1843 u44 44),(R Z5787 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2775,Z7148,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),(R Z4237 u112 112),Z7827,(R u65 Z237 65)⟩,⟨(R u70 Z1108 70),Z5175,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z6354 u88 88),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u108 Z3107 108),Z7258,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4488,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1363 u31 31),(R Z5308 u112 112),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2338,(R (R Z6707 u58 58) u122 122),Z2338,Z2338⟩,⟨(R u63 Z3266 63),(R (R Z7433 u58 58) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4758 u72 72) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1515 32),(R Z5466 u100 100),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2538 113),Z6830,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3613,(R (R (R (R Z7566 u58 58) u88 88) u118 118) u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3922,(R (R Z7731 u58 58) u122 122),(R u1 Z44 1)⟩,⟨Z999,(R Z4901 u72 72),Z999,Z999⟩,⟨(R u38 Z1930 38),Z5958,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2866,Z7181,Z2866,Z2866⟩⟩,⟨⟨(R u15 Z320 15),Z4288,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),Z5202,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2125,(R (R Z6448 u58 58) u122 122),Z2125,Z2125⟩,⟨(R u127 Z3162 127),(R (R Z7289 u58 58) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4576 u100 100) u112 112),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5344,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2358,Z6752,Z2358,Z2358⟩,⟨Z3320,(R Z7486 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z760 15),(R Z4782 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u32 Z1617 32),Z5497,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2609 49),(R Z6854 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3654,(R Z7628 u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4024 u72 72),(R Z7757 u118 118),(R u65 Z115 65)⟩,⟨Z1025,Z5076,Z1025,Z1025⟩,⟨Z2016,(R (R Z6027 u58 58) u122 122),Z2016,Z2016⟩,⟨Z2912,(R Z7206 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),Z4340,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1201,(R Z5237 u100 100),Z1201,Z1201⟩,⟨(R u108 Z2166 108),Z6556,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3213,Z7335,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z657 79),Z4656,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1453,(R Z5380 u100 100),Z1453,Z1453⟩,⟨(R (R Z2396 u102 102) u112 112),Z6776,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3456,(R Z7514 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z887,(R (R Z4803 u72 72) u100 100),Z887,Z887⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5635,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,Z7043,Z2665,Z2665⟩,⟨Z3721,Z7648,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z164,Z4172,(R (R Z7793 u58 58) u122 122),Z164⟩,⟨Z1074,Z5101,Z1074,Z1074⟩,⟨Z2038,Z6222,Z2038,Z2038⟩,⟨(R u127 Z3051 127),(R (R Z7237 u58 58) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4368,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1291 26),(R Z5275 u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2223 108),(R (R Z6626 u58 58) u122 122),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3249 127),(R (R Z7387 u58 58) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4704,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1495,Z5415,Z1495,Z1495⟩,⟨(R Z2479 u44 44),(R Z6803 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3521,(R Z7536 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z950,(R Z4837 u72 72),Z950,Z950⟩,⟨Z1809,(R Z5762 u100 100),Z1809,Z1809⟩,⟨(R Z2698 u100 100),(R (R (R Z7094 u58 58) u88 88) u122 122),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3773,(R Z7671 u118 118),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,Z7705,(R u65 Z26 65)⟩,⟨Z981,(R (R Z4885 u72 72) u112 112),Z981,Z981⟩,⟨Z1897,Z5840,Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z7156 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z290 70),Z4242,(R (R Z7831 u58 58) u122 122),(R u70 Z290 70)⟩,⟨Z1129,Z5186,Z1129,Z1129⟩,⟨Z2084,(R Z6378 u88 88),Z2084,Z2084⟩,⟨(R u108 Z3117 108),Z7265,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4500 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1370,Z5312,Z1370,Z1370⟩,⟨Z2344,(R (R (R Z6712 u58 58) u118 118) u122 122),Z2344,Z2344⟩,⟨(R u63 Z3270 63),Z7441,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4766 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1534,(R Z5471 u100 100),Z1534,Z1534⟩,⟨(R u49 Z2544 49),(R Z6837 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3617,(R (R Z7577 u58 58) u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3986 u72 72),Z7738,(R u65 Z64 65)⟩,⟨Z1006,Z5058,Z1006,Z1006⟩,⟨(R u38 Z1938 38),Z5986,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2878,(R (R Z7187 u58 58) u122 122),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z344 79),Z4302,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1185,Z5206,Z1185,Z1185⟩,⟨Z2133,Z6472,Z2133,Z2133⟩,⟨(R u127 Z3166 127),(R Z7308 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4584 u100 100),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u32 Z1401 32),Z5349,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u38 Z2362 38),Z6757,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3335,(R Z7501 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z767 15),(R Z4787 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5504 u112 112),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2623 113),(R (R Z6862 u58 58) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3677,Z7633,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4034 u72 72) u112 112),(R Z7766 u118 118),(R u65 Z126 65)⟩,⟨Z1051,Z5082,Z1051,Z1051⟩,⟨Z2025,Z6126,Z2025,Z2025⟩,⟨(R u113 Z2955 113),(R (R Z7213 u88 88) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4352,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1236 26),Z5246,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2175 108),(R (R Z6566 u58 58) u122 122),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3226 u122 122),(R (R Z7342 u58 58) u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z669,Z4664,Z669,Z669⟩,⟨(R Z1468 u31 31),Z5394,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6783,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3488,(R (R (R Z7521 u58 58) u88 88) u122 122),Z3488,Z3488⟩⟩,⟨⟨(R Z911 u90 90),(R Z4808 u72 72),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1758,Z5650,Z1758,Z1758⟩,⟨Z2671,Z7049,Z2671,Z2671⟩,⟨Z3738,Z7653,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4190,Z7797,(R u76 Z175 76)⟩,⟨Z1078,Z5124,Z1078,Z1078⟩,⟨(R u38 Z2042 38),(R (R Z6290 u58 58) u122 122),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z3062 127),Z7241,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4440,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u26 Z1299 26),Z5290,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u108 Z2271 108),Z6642,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3253 127),(R Z7399 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4714 u112 112),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1500,Z5437,Z1500,Z1500⟩,⟨(R u113 Z2526 113),Z6809,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3538,(R (R Z7544 u88 88) u118 118),Z3538,Z3538⟩⟩,⟨⟨Z964,(R Z4846 u72 72),Z964,Z964⟩,⟨(R Z1815 u100 100),(R Z5767 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),(R (R Z7117 u58 58) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3795,(R Z7683 u118 118),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3878,Z7715,(R u65 Z30 65)⟩,⟨Z985,(R (R Z4890 u72 72) u112 112),Z985,Z985⟩,⟨(R Z1919 u102 102),Z5850,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),(R (R Z7169 u58 58) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),Z4252,(R (R (R Z7842 u58 58) u118 118) u122 122),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨(R Z1153 u31 31),Z5191,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2108,(R (R (R Z6398 u58 58) u88 88) u122 122),Z2108,Z2108⟩,⟨(R u63 Z3127 63),Z7274,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4512,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1381,Z5319,Z1381,Z1381⟩,⟨Z2349,Z6739,Z2349,Z2349⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7450,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4772 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5486,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z6841,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3632,Z7588,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3998 u72 72),Z7742,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1016,Z5066,Z1016,Z1016⟩,⟨Z1978,Z5998,Z1978,Z1978⟩,⟨Z2891,Z7193,Z2891,Z2891⟩⟩,⟨⟨Z372,Z4308,Z372,Z372⟩,⟨(R u32 Z1191 32),Z5215,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2141,(R (R Z6491 u58 58) u122 122),Z2141,Z2141⟩,⟨Z3187,(R Z7313 u88 88),Z3187,Z3187⟩⟩,⟨⟨(R u15 Z621 15),Z4632,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1412 32),(R Z5359 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u38 Z2366 38),(R (R Z6763 u58 58) u122 122),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3359,(R Z7505 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4793 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1659,Z5508,Z1659,Z1659⟩,⟨(R u113 Z2634 113),(R (R Z6868 u58 58) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3686,Z7639,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4042 u72 72),(R (R Z7775 u58 58) u122 122),(R u65 Z130 65)⟩,⟨Z1058,Z5086,Z1058,Z1058⟩,⟨Z2030,Z6144,Z2030,Z2030⟩,⟨Z3018,(R (R Z7226 u58 58) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4356 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1280,Z5255,Z1280,Z1280⟩,⟨Z2189,Z6586,Z2189,Z2189⟩,⟨(R u63 Z3232 63),(R Z7351 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4680 u112 112),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1478,Z5400,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6794 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3496,(R Z7525 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z915 u90 90),(R Z4812 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1762 u100 100),(R Z5671 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2684,(R (R Z7067 u58 58) u122 122),Z2684,Z2684⟩,⟨Z3759,(R (R Z7659 u58 58) u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4204,(R (R Z7802 u58 58) u122 122),(R u1 Z212 1)⟩,⟨Z1085,(R Z5134 u112 112),Z1085,Z1085⟩,⟨(R u38 Z2046 38),Z6298,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z3092 u44 44) u58 58),Z7248,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z512,Z4458,Z512,Z512⟩,⟨(R (R u26 Z1310 26) u58 58),Z5297,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R Z6671 u58 58) u122 122),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3257 127),(R Z7404 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z720,Z4722,Z720,Z720⟩,⟨(R u32 Z1504 32),Z5442,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2530 113),Z6820,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3566,(R (R Z7550 u88 88) u118 118),Z3566,Z3566⟩⟩,⟨⟨Z969,(R (R Z4862 u72 72) u100 100),Z969,Z969⟩,⟨Z1822,(R (R Z5775 u100 100) u112 112),Z1822,Z1822⟩,⟨(R u113 Z2739 113),Z7130,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3827,(R (R (R Z7687 u58 58) u118 118) u122 122),Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34192 ok34192)
