import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s28646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 8707709977384637136946) (lf 57349)) (node (lf 127005875364007) (lf 8043699229632225706000) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 8043699249423435006004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 972868788104249352) (lf 16175194287) (lf 16175194287))) (node (node (lf 110510650499207) (lf 819744752848519196) (lf 8117513256112264724548) (lf 110510650499207)) (node (lf 100617462112403) (lf 131949449314328) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998018190) (lf 860278797419986952) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980599019) (lf 9002749779680795328532) (lf 16980599019) (lf 16980599019))) (node (node (lf 29138736029715) (lf 98966985769012) (lf 29138736029715) (lf 29138736029715)) (node (lf 135802102669479) (lf 102258474057768) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 909832139229970470) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658034801) (lf 7453250307880231714852) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 963883583041880142) (lf 270351) (lf 270351)) (node (lf 68723570860061) (lf 837765192095219756) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 990899682979577924) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 7231952430489609371686) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 102265520676922) (lf 8707709980683172020280) (lf 1204363)) (node (lf 32438747488267) (lf 100059182333976) (lf 32438747488267) (lf 32438747488267)) (node (lf 972888033719779464) (lf 918834384642506806) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7852679251) (lf 9002812823478508863496) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 10939105320) (lf 990910678834053194) (lf 13624369291)) (node (lf 64325524299827) (lf 918820090991181852) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361377491) (lf 860285395295158292) (lf 133605361377491) (lf 133605361377491)) (node (lf 114852675792889672658288700) (lf 9002812830075578630164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 1080971125167358006) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 900818886352863272) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369947) (lf 1004418177033715754) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 972878685588095012) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 79167521751056) (lf 1826959) (lf 1826959)) (node (lf 139100906021045) (lf 900822184887795756) (lf 139100906021045) (lf 139100906021045)) (node (lf 1966310) (lf 1099000918181838922) (lf 1966310) (lf 1966310)) (node (lf 3178821) (lf 972885282792177702) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1220741) (lf 1080971122617221136) (lf 9002956965054864048184) (lf 1220741)) (node (lf 59927477723179) (lf 95661806960664) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634058124478159274122) (lf 109959216431168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 7453367386077380771848) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 98966985670700) (lf 5301985295) (lf 5301985295)) (node (lf 101716973740181) (lf 6863008536317934354460) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852302357) (lf 1004423673115541524) (lf 7852302357) (lf 7852302357)) (node (lf 139104664395965) (lf 7748515297854340235284) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361547) (lf 102265521111098) (lf 10537361547) (lf 10537361547)) (node (lf 12416630964) (lf 109955995140136) (lf 12416630964) (lf 12416630964)) (node (lf 121510733389981) (lf 118760075051058) (lf 121510733389981) (lf 121510733389981)) (node (lf 3473695) (lf 8707745998485074772004) (lf 3473695) (lf 3473695))) (node (node (lf 319523) (lf 900799095143464976) (lf 319523) (lf 319523)) (node (lf 11806208975238779568160) (lf 1135017065582231596) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15772246187) (lf 1062972122370768988) (lf 15772246187) (lf 15772246187)) (node (lf 3244369) (lf 7231952432688632627242) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208417415) (lf 109964249595928) (lf 8707773033276978577468) (lf 11208417415)) (node (lf 131403384971431) (lf 131948912050200) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832738507) (lf 8855419050058031251528) (lf 14832738507) (lf 14832738507)) (node (lf 16577781975) (lf 1098997065461956616) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 13087211564) (lf 3422724115) (lf 3422724115)) (node (lf 6936804533563976614036) (lf 9298059818845317169180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 909832139095752740) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105567) (lf 6272640672762163413028) (lf 2105567) (lf 2105567))) (node (node (lf 10478164998020038606868) (lf 918844286085726280) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 138001394393259) (lf 112158239719464) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 945860937725395004) (lf 942183) (lf 942183)) (node (lf 3260715) (lf 8707854084876131860516) (lf 3260715) (lf 3260715))) (node (node (lf 11074289796) (lf 810727105817378832) (lf 11074289796) (lf 11074289796)) (node (lf 112163609419970) (lf 810743598491795502) (lf 112163609419970) (lf 112163609419970)) (node (lf 132507057873101) (lf 6125057697579801018376) (lf 132507057873101) (lf 132507057873101)) (node (lf 3514795) (lf 8117450191423830261802) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 90119) (lf 3187075) (lf 8707746006181656166450) (lf 90119)) (node (lf 1035927981061849222) (lf 8043708236831480463376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528713) (lf 8043708256622689763380) (lf 4899528713) (lf 4899528713)) (node (lf 16040911023) (lf 6789167505832317108232) (lf 16040911023) (lf 16040911023))) (node (node (lf 109960357789828) (lf 89620667170844) (lf 1062968272469459012) (lf 109960357789828)) (node (lf 6863008549520194945170) (lf 900805692213231644) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 925775) (lf 882810539452432392) (lf 925775) (lf 925775)) (node (lf 16846315707) (lf 7748380189865518874644) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626131) (lf 1135006070465912884) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418967) (lf 113254932512808) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855819) (lf 122610043371558) (lf 138003407855819) (lf 138003407855819)) (node (lf 8657969217) (lf 9002776810074652622884) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319063) (lf 113262784872526) (lf 1319063) (lf 1319063)) (node (lf 35738221912093) (lf 837768490630152236) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892455) (lf 1099000917779185732) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 8117396146029278461990) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 89619861667856) (lf 972885284000137272) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 113254932480024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 900819989085880374) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7718199347) (lf 7453313342881852227592) (lf 7718199347) (lf 7718199347))) (node (node (lf 13758603403) (lf 109964249595944) (lf 1062968273408983122) (lf 13758603403)) (node (lf 33538930286629) (lf 1080949679992438812) (lf 33538930286629) (lf 33538930286629)) (node (lf 1089988771729391762) (lf 860290892853379092) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139105067245757) (lf 7453313349478921994260) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429905047) (lf 102265520652346) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 1080962874132037672) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869853) (lf 1004423674591936554) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 7231970443788607258660) (lf 3293449) (lf 3293449))) (node (node (lf 4362346525) (lf 79169132363792) (lf 4362346525) (lf 4362346525)) (node (lf 138551150198964) (lf 102262634922028) (lf 138551150198964) (lf 138551150198964)) (node (lf 1925227) (lf 1004423677276291154) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 8707773021182350671910) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 1135014318145765392) (lf 8707854095871248138296) (lf 13221666949)) (node (lf 1351139265865949220) (lf 927840484519739416) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 7315497035) (lf 112158239719488) (lf 7315497035) (lf 7315497035)) (node (lf 139104664576181) (lf 8707745983091911983112) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222795) (lf 10939269164) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573477) (lf 7379535384781250838556) (lf 134702322573477) (lf 134702322573477)) (node (lf 1540295949585891350) (lf 860278799299035172) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9445872513900345000124) (lf 7748524305053594992660) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111123) (lf 112161125400640) (lf 14698111123) (lf 14698111123)) (node (lf 1515700) (lf 119852807749672) (lf 1515700) (lf 1515700)) (node (lf 121510666272924) (lf 1062954527366152242) (lf 121510666272924) (lf 121510666272924)) (node (lf 3195173) (lf 9002902910864219226148) (lf 3195173) (lf 3195173))) (node (node (lf 1368227) (lf 79172890591248) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705568800) (lf 1080976068271767596) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727060930637) (lf 1099008066416705644) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424599) (lf 8117396148228301717546) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 113262784528408) (lf 8707854098070271393852) (lf 1122313)) (node (lf 1425552) (lf 981894675969933336) (lf 1425552) (lf 1425552)) (node (lf 15906480325) (lf 8855365009061525962828) (lf 15906480325) (lf 15906480325)) (node (lf 70926621122617) (lf 6125057704176870785044) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5570453523) (lf 837765199141748782) (lf 5570453523) (lf 5570453523)) (node (lf 9002857884217955877012) (lf 8855355975473992138780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564376776) (lf 122610043355172) (lf 14564376776) (lf 14564376776)) (node (lf 2056415) (lf 7231871364596804927524) (lf 2056415) (lf 2056415))) (node (node (lf 14832345243) (lf 1135017068199903304) (lf 14832345243) (lf 14832345243)) (node (lf 138001260044443) (lf 1080977167783411752) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 990896933999181884) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 6789167522324991524902) (lf 3457325) (lf 3457325))) (node (node (lf 30239724216359) (lf 9297996761853464100880) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 9297996778346138517550) (lf 1630279) (lf 1630279)) (node (lf 138554573168874) (lf 7231862342004387381256) (lf 138554573168874) (lf 138554573168874)) (node (lf 3342691) (lf 8707755008982864412714) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 9002956961756329164850) (lf 1138821)) (node (lf 31338833174537) (lf 85764591550488) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 9298140896832749518900) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194349) (lf 7453250292487068925960) (lf 16175194349) (lf 16175194349))) (node (node (lf 2885902347) (lf 927848736091652124) (lf 8707773038774536716358) (lf 2885902347)) (node (lf 8929061901273685835922) (lf 85769960357916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 630801) (lf 1004423672310235144) (lf 630801) (lf 630801)) (node (lf 9298289549712696230074) (lf 6789167512429386874900) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98966516703378) (lf 107214598045750) (lf 98966516703378) (lf 98966516703378)) (node (lf 9076653869361651925142) (lf 8053424168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 1098983323579875366) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 972875387053162532) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 1135024766928781398) (lf 1269911) (lf 1269911)) (node (lf 68723570810925) (lf 98964099989548) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892551) (lf 1099000917913403462) (lf 1892551) (lf 1892551)) (node (lf 3350935) (lf 7305757421183091310630) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 89619861864464) (lf 972886383511781432) (lf 4630585349)) (node (lf 129205167022219) (lf 98959536521240) (lf 129205167022219) (lf 129205167022219)) (node (lf 129206509478091) (lf 102262634971194) (lf 129206509478091) (lf 129206509478091)) (node (lf 16443662515) (lf 8707691939896383438856) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758603397) (lf 119857706909736) (lf 1098999269853921372) (lf 13758603397)) (node (lf 64325255864357) (lf 6715398554930970476572) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852499027) (lf 1004411578487455764) (lf 7852499027) (lf 7852499027)) (node (lf 141304224719085) (lf 8707691946493453205524) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345598984) (lf 927843788759089210) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339638497305) (lf 900819985864507432) (lf 31339638497305) (lf 31339638497305)) (node (lf 761885) (lf 1004403883919212594) (lf 761885) (lf 761885)) (node (lf 3490073) (lf 8117414159328276348964) (lf 3490073) (lf 3490073))) (node (node (lf 270361) (lf 6862891436130552741904) (lf 270361) (lf 270361)) (node (lf 1564735) (lf 117653516058668) (lf 1564735) (lf 1564735)) (node (lf 16040960235) (lf 1099000918718709842) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 1062968270456193062) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 10939105304) (lf 7453367414664683094076) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 918834384642424856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241755205) (lf 131949449314368) (lf 6241755205) (lf 6241755205)) (node (lf 138554908754100) (lf 9002902895471056437256) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 13892968591) (lf 112161125400620) (lf 13892968591) (lf 13892968591)) (node (lf 134702859493557) (lf 918820090991345692) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 1004400584444756004) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056891) (lf 972892978165727252) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 117660831105088) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 927851479636181032) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 1004406083345154104) (lf 1827035) (lf 1827035)) (node (lf 3326245) (lf 9002920925262728740900) (lf 3326245) (lf 3326245))) (node (node (lf 29140078370853) (lf 900799095143497744) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 113257751363628) (lf 680003) (lf 680003)) (node (lf 68726792233005) (lf 7231790284410349322248) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391835) (lf 7305757423382114566186) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134926016521) (lf 13087211544) (lf 8117459212916736180292) (lf 40134926016521)) (node (lf 1966224) (lf 963882476215304216) (lf 1966224) (lf 1966224)) (node (lf 5302214727) (lf 9298140910026889052236) (lf 5302214727) (lf 5302214727)) (node (lf 1693423836756623416) (lf 6936714443421567451156) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14161191059) (lf 918829992434565166) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508531) (lf 8855364982673246896156) (lf 65424767508531) (lf 65424767508531)) (node (lf 1777864) (lf 1098983323445657636) (lf 1777864) (lf 1777864)) (node (lf 2023615) (lf 8117315080136474017828) (lf 2023615) (lf 2023615))) (node (node (lf 14832378013) (lf 981896882039767116) (lf 14832378013) (lf 14832378013)) (node (lf 9224227824150619963546) (lf 1080981565829988392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 1099000917242314812) (lf 1925315) (lf 1925315)) (node (lf 3522863) (lf 7453250308979743342630) (lf 3522863) (lf 3522863))) (node (node (lf 30239724199943) (lf 79172890787856) (lf 30239724199943) (lf 30239724199943)) (node (lf 118211393167559) (lf 9297978767246163886132) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 8117306057544056471560) (lf 1957999) (lf 1957999)) (node (lf 3342701) (lf 1062968270724628522) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 7231970454783723536440) (lf 1138823)) (node (lf 1400875) (lf 981870486713761816) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 7527109351664846848054) (lf 14564270277) (lf 14564270277)) (node (lf 1974509) (lf 8707628889501600137224) (lf 1974509) (lf 1974509))) (node (node (lf 1400971) (lf 1080971123422527516) (lf 8707854103567829532742) (lf 1400971)) (node (lf 31339638579221) (lf 819740897712635932) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396716463577138528272) (lf 860278798225293332) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 68727329366109) (lf 6936777493816350752788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 927841589735833654) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 918829986595848232) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 860290894329774122) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 6936804524210208047140) (lf 3252619) (lf 3252619))) (node (node (lf 1237135) (lf 131954482544752) (lf 1237135) (lf 1237135)) (node (lf 95509714830349899919687724) (lf 918834384642424876) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16577781927) (lf 1004423676739420234) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 8707709970787567370278) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122437) (lf 927848735286345744) (lf 8707773031077955321912) (lf 1122437)) (node (lf 1053944578863022218) (lf 113254932512792) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478226456770) (lf 918844280247222336) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315699) (lf 7453331357280361742344) (lf 16846315699) (lf 16846315699))) (node (node (lf 112160656195722) (lf 138549404860456) (lf 112160656195722) (lf 112160656195722)) (node (lf 64325524299797) (lf 7600869292068403839004) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852417045) (lf 1004418175557320724) (lf 7852417045) (lf 7852417045)) (node (lf 141304224653501) (lf 8707709960891962720276) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107144219) (lf 981886984287633466) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023593) (lf 102258876825640) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369933) (lf 1004411580500721714) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 7453367401470543560740) (lf 3490077) (lf 3490077))) (node (node (lf 10805813393) (lf 9297861653864642740240) (lf 10805813393) (lf 10805813393)) (node (lf 516143) (lf 138546787123244) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 129757339123820) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 6789203553321033809962) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 102265520603160) (lf 972886383780216892) (lf 11208302727)) (node (lf 16040452267) (lf 918836583665713176) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849541) (lf 8855355999663247949896) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 8117513223126915891208) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 119859854393388) (lf 10805715081) (lf 10805715081)) (node (lf 103915996881045) (lf 7527172387765978988572) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1004406082002976804) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093889000144529899582) (lf 1062968269248233492) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10478020867438799962132) (lf 131954482479168) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103916399648939) (lf 927853678659469352) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 122610043519032) (lf 843877) (lf 843877)) (node (lf 3506473) (lf 9002956954059747770404) (lf 3506473) (lf 3506473))) (node (node (lf 88255274414894044227608610) (lf 1080943082922672144) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1728707) (lf 131949449314348) (lf 1728707) (lf 1728707)) (node (lf 110016824881924623630434348) (lf 972858892499451912) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3375457) (lf 8707709972986590625834) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605864921497911300) (lf 89620667007004) (lf 8117477227315245695044) (lf 79791760605864921497911300)) (node (lf 92487031301390908245950482) (lf 1135019264605519896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 1135026961187274842) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615707) (lf 7748371182666264117268) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 1080971124630487086) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 1134992876326813724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191374874) (lf 860288695038050342) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8658067577) (lf 6789167521225479897124) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730837) (lf 112163273244748) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026781) (lf 131949449314344) (lf 35738222026781) (lf 35738222026781)) (node (lf 1597603) (lf 945863686705791044) (lf 1597603) (lf 1597603)) (node (lf 3309875) (lf 6936777503711955402790) (lf 3309875) (lf 3309875))) (node (node (lf 88859811084653856798556166) (lf 8043681215233716191248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093634) (lf 98964100087860) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449731119) (lf 6936723444023752441864) (lf 7449731119) (lf 7449731119)) (node (lf 3539313) (lf 8707691962986127622194) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 9002857882564526833714) (lf 90117)) (node (lf 819750800901554310) (lf 8855355968876922372112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 918833288083767348) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 8707610875103090622472) (lf 16040943823) (lf 16040943823))) (node (node (lf 79174032212100) (lf 878301993364799516) (lf 8707809066472044118084) (lf 79174032212100)) (node (lf 133602945179827) (lf 85764860084252) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092016033906830) (lf 860280996443275272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599003) (lf 6272640663966070390804) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946361877) (lf 927840490224205876) (lf 1946361877) (lf 1946361877)) (node (lf 135802102669463) (lf 4295327784) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439131) (lf 945860936248999974) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056889) (lf 972870989006585892) (lf 1056889) (lf 1056889))) (node (node (lf 221207) (lf 981897981551394894) (lf 221207) (lf 221207)) (node (lf 35738221977645) (lf 95661806960684) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852564549) (lf 1004423676336767044) (lf 7852564549) (lf 7852564549)) (node (lf 3506487) (lf 7305739406784581795878) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 10939293760) (lf 9002857885863061717048) (lf 1335435)) (node (lf 58827831894059) (lf 4295295000) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 927841584031465526) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 6936804508817045258248) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 102265520603176) (lf 1062968272872112202) (lf 13624500363)) (node (lf 29140480991253) (lf 927827290380140572) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953375891) (lf 1004400583371014164) (lf 120410953375891) (lf 120410953375891)) (node (lf 114852675792889672121417788) (lf 6936804515414115024916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642899) (lf 107214598504502) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023607) (lf 918833285130780712) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869853) (lf 118760074985514) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 8117396144929766834212) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627507527822) (lf 79167790186512) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139100906021021) (lf 918836583665713196) (lf 139100906021021) (lf 139100906021021)) (node (lf 16108011720) (lf 118761350226002) (lf 16108011720) (lf 16108011720)) (node (lf 3195205) (lf 8707745999584586399782) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1351813) (lf 89619862323216) (lf 990910677626093624) (lf 1351813)) (node (lf 59927477723173) (lf 918829986595848216) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679437) (lf 1135017065582231616) (lf 1679437) (lf 1679437)) (node (lf 8121131061) (lf 7748515291257270468616) (lf 8121131061) (lf 8121131061))) (node (node (lf 9731956871) (lf 100066497314860) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025331) (lf 7527091322972686172188) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 1062954525352886292) (lf 1761367) (lf 1761367)) (node (lf 139104127525053) (lf 972885281584218132) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550643867) (lf 107214866939962) (lf 12550643867) (lf 12550643867)) (node (lf 12416630964) (lf 112155286831144) (lf 12416630964) (lf 12416630964)) (node (lf 139103053766813) (lf 122610043469874) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490079) (lf 9002893903664964468772) (lf 3490079) (lf 3490079))) (node (node (lf 352291) (lf 918813493921382416) (lf 352291) (lf 352291)) (node (lf 11806492703664705601592) (lf 927853678659469356) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9224444023324234301610) (lf 1098999268176199772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293521) (lf 7305739408983605051434) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355901063) (lf 112161125400600) (lf 990910677894529084) (lf 13355901063)) (node (lf 131403384971407) (lf 8053587992) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480331) (lf 1080973869785677896) (lf 15906480331) (lf 15906480331)) (node (lf 16577781943) (lf 8707854069482969071624) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 138549404860460) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759972) (lf 7600977378459460927516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 945860936114782244) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105535) (lf 6567788577942053109796) (lf 2105535) (lf 2105535))) (node (node (lf 10478164998020239958036) (lf 927851487487967304) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 138001394393243) (lf 1135019264605519912) (lf 138001394393243) (lf 138001394393243)) (node (lf 942187) (lf 1004418178241675324) (lf 942187) (lf 942187)) (node (lf 3309867) (lf 9003001990056021557284) (lf 3309867) (lf 3309867))) (node (node (lf 98967120789636) (lf 819734301314039824) (lf 98967120789636) (lf 98967120789636)) (node (lf 918844288368394372) (lf 9297969756748374245422) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139104127639757) (lf 6272631650169745866760) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539297) (lf 8707746001783609655338) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 9002893911361545863218) (lf 155659)) (node (lf 8486322024707295297670) (lf 8855364976076177129488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 927840487338524724) (lf 4899512329) (lf 4899512329)) (node (lf 16040714415) (lf 6936741458422261956616) (lf 16040714415) (lf 16040714415))) (node (node (lf 109960827576454) (lf 107212853215260) (lf 1098997069488488516) (lf 109960827576454)) (node (lf 8929061901273753084066) (lf 918820090991149084) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 647185) (lf 945860934235734024) (lf 647185) (lf 647185)) (node (lf 16846250203) (lf 972868788909555732) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516339626117) (lf 837769597188259894) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 117653515894824) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 990896932522786854) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056833) (lf 6789203550022498926628) (lf 1056833) (lf 1056833))) (node (node (lf 1319055) (lf 1135020366734786638) (lf 1319055) (lf 1319055)) (node (lf 68723839311917) (lf 98960341893164) (lf 68723839311917) (lf 68723839311917)) (node (lf 6912794663) (lf 1004418178912763974) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 8707691956389057855526) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 819744752043212816) (lf 8117450199120411656248) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 117653515862040) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291233316286277107722) (lf 927841586850152502) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577896691) (lf 7748461248061741924360) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537279621) (lf 112161125400616) (lf 1098997070428012626) (lf 10537279621)) (node (lf 33538930286613) (lf 85769960390684) (lf 33538930286613) (lf 33538930286613)) (node (lf 1089990970752647314) (lf 882810540257738772) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139105067180253) (lf 7748461254658811691028) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 963870385950048390) (lf 107214866481210) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953542185) (lf 98964099989544) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605853) (lf 1062954526829281322) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326217) (lf 7305757420083579682852) (lf 3326217) (lf 3326217))) (node (node (lf 270365) (lf 918813493921251344) (lf 270365) (lf 270365)) (node (lf 1135011022429913244) (lf 109955995140140) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315742795) (lf 1062964973599031378) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 8707809049979369701414) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 89620666875928) (lf 9003002001051137835064) (lf 13221798021)) (node (lf 1433647) (lf 98964099989528) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 1135019264605519936) (lf 51132458688581) (lf 51132458688581)) (node (lf 16913441010) (lf 9002893888271801679880) (lf 16913441010) (lf 16913441010))) (node (node (lf 13892706443) (lf 4496818220) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 837755300651417628) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104419007622332438) (lf 765702100834664484) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445872513899808129212) (lf 9002902902068126203924) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550627467) (lf 112163272884288) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 131948912050216) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 1062972119552196658) (lf 138553297944732) (lf 138553297944732)) (node (lf 3227941) (lf 972888581192892452) (lf 3227941) (lf 3227941))) (node (node (lf 1400995) (lf 810727101253910544) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 112158239719468) (lf 565315) (lf 565315)) (node (lf 68727060930605) (lf 6051198663690790535176) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490135) (lf 8707691958588081111082) (lf 3490135) (lf 3490135)))) (node (node (node (lf 22541666164743) (lf 117658683621400) (lf 9003002003250161090620) (lf 22541666164743)) (node (lf 1966254) (lf 1080973869248479256) (lf 1966254) (lf 1966254)) (node (lf 15906611405) (lf 927853681478058060) (lf 15906611405) (lf 15906611405)) (node (lf 1693423836756623476) (lf 6272631656766815633428) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10134659219) (lf 95668450885678) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 918820093944234012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777878) (lf 990896932388569124) (lf 1777878) (lf 1777878)) (node (lf 2056383) (lf 7305658340891777351716) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730843) (lf 927853686511222860) (lf 121508719730843) (lf 121508719730843)) (node (lf 7010609527555859234970) (lf 113257751363624) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 1004423675799896124) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 6936741474914936373286) (lf 3359023) (lf 3359023))) (node (node (lf 25841275035655) (lf 900799095143661584) (lf 25841275035655) (lf 25841275035655)) (node (lf 98531217785703672605851654) (lf 6863008549512073887796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957302051020) (lf 7305649318299359805448) (lf 131957302051020) (lf 131957302051020)) (node (lf 3178861) (lf 972888581595545642) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1098997068280528946) (lf 1204357)) (node (lf 31338833158153) (lf 85764859985944) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270279) (lf 1080962874669400116) (lf 14564270279) (lf 14564270279)) (node (lf 16175194349) (lf 7748398197666958622728) (lf 16175194349) (lf 16175194349))) (node (node (lf 5033517067) (lf 963877533110681628) (lf 9002956972751445442630) (lf 5033517067)) (node (lf 1482805) (lf 1134992876326158364) (lf 1482805) (lf 1482805)) (node (lf 925769) (lf 1062954524547579912) (lf 925769) (lf 925769)) (node (lf 2072701) (lf 7231889370199221420052) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 900827140072210486) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651826838) (lf 138546786959400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 1099000915765919782) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3187075) (lf 8117369123332002562084) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 1080983770423492698) (lf 1269903) (lf 1269903)) (node (lf 68723570810909) (lf 1135006070465789996) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892519) (lf 1004418179181199434) (lf 1892519) (lf 1892519)) (node (lf 3375425) (lf 7453331373773036159014) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 107212047908880) (lf 8707755016679445807160) (lf 2483200005)) (node (lf 837765199679471754) (lf 4295327768) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129207314784459) (lf 1135009369000771642) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577880275) (lf 9002839845076273135624) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771571773572) (lf 131952334995496) (lf 1099008065946943596) (lf 85771571773572)) (node (lf 64325255864341) (lf 783712101364776988) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241804309) (lf 909832138022010900) (lf 6241804309) (lf 6241804309)) (node (lf 141304224719069) (lf 9002839851673342902292) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428900450345582600) (lf 927848738104918074) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279119913) (lf 918834384642424872) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369933) (lf 860290894866645042) (lf 8389369933) (lf 8389369933)) (node (lf 3277083) (lf 8707709969688055742500) (lf 3277083) (lf 3277083))) (node (node (lf 4362346513) (lf 702640711002193936) (lf 4362346513) (lf 4362346513)) (node (lf 532543) (lf 119852807749676) (lf 532543) (lf 532543)) (node (lf 16846266603) (lf 120960776134748) (lf 16846266603) (lf 16846266603)) (node (lf 3342663) (lf 1098997067475222566) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 13086588952) (lf 972885284268572732) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 927841584031383576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7315497029) (lf 1135039055815114816) (lf 7315497029) (lf 7315497029)) (node (lf 16913440948) (lf 972888579313844232) (lf 16913440948) (lf 16913440948))) (node (node (lf 7600842263877932630150) (lf 113260637044780) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 981870486714056732) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 860288694903832612) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056887) (lf 8117513229723985657876) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 119857706909760) (lf 1286173) (lf 1286173)) (node (lf 67623924949035) (lf 963880277192015912) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 882810542673657912) (lf 1827031) (lf 1827031)) (node (lf 3162407) (lf 972892979239469092) (lf 3162407) (lf 3162407))) (node (node (lf 24741763391493) (lf 918813493921415184) (lf 24741763391493) (lf 24741763391493)) (node (lf 1614019) (lf 1135020364117164076) (lf 1614019) (lf 1614019)) (node (lf 110016824881924623630630988) (lf 7305577260705321746440) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3440987) (lf 7453331375972059414570) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40134926082057) (lf 138549404860440) (lf 8707755023276515573828) (lf 40134926082057)) (node (lf 1466419) (lf 981896874993221656) (lf 1466419) (lf 1466419)) (node (lf 5302214671) (lf 1080976068808933452) (lf 5302214671) (lf 5302214671)) (node (lf 1693423836756607032) (lf 7231862348601457147924) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 12013723795) (lf 927837191689322542) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 8855419025868775440412) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1099000915631702052) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 8707610890496253411364) (lf 1958111) (lf 1958111))) (node (node (lf 121508719763613) (lf 1080976071694614604) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227823600260169882) (lf 117655797940264) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 891820491177246788) (lf 1925283) (lf 1925283)) (node (lf 3162419) (lf 972870989140803622) (lf 3162419) (lf 3162419))) (node (node (lf 56628540203047) (lf 1134986279256588304) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486189767) (lf 837768494790950964) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211023) (lf 8707601867903835865096) (lf 7584211023) (lf 7584211023)) (node (lf 3285391) (lf 8707854088174666743850) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 7453331383668640809016) (lf 1204359)) (node (lf 32438747504683) (lf 1134992876326060056) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502109321) (lf 837769594302578742) (lf 119310502109321) (lf 119310502109321)) (node (lf 17248952557) (lf 9002776794681489833992) (lf 17248952557) (lf 17248952557))) (node (node (lf 1663115) (lf 107212853674012) (lf 9003002008747719229510) (lf 1663115)) (node (lf 64325255864371) (lf 837755296490553372) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 1004393986301149204) (lf 1728595) (lf 1728595)) (node (lf 68727329366077) (lf 7231925398996240449556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691192343) (lf 927848737836482614) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813337) (lf 963865983540641832) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 882810541734133802) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 7231952429390097743908) (lf 3260675) (lf 3260675))) (node (node (lf 1564823) (lf 1135039060579942512) (lf 1564823) (lf 1564823)) (node (lf 95509714816837451367415836) (lf 1080963973643681836) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15503777959) (lf 1062960575552520266) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 7305793449980110340134) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 963859940119330832) (lf 9002920936257845018680) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 131948911886360) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043708269824413548682) (lf 927851479636181056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16309182643) (lf 972880882732335112) (lf 16309182643) (lf 16309182643))) (node (node (lf 112160656146564) (lf 138551552344104) (lf 112160656146564) (lf 112160656146564)) (node (lf 64324987297813) (lf 8855247889082935050268) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852499013) (lf 118760074805268) (lf 7852499013) (lf 7852499013)) (node (lf 141304224522429) (lf 9002857866071852417044) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107389979) (lf 981891933633462330) (lf 6107389979) (lf 6107389979)) (node (lf 66524816023577) (lf 900822184887795752) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241755165) (lf 1004413779524010034) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 7748515306650433257508) (lf 3522845) (lf 3522845))) (node (node (lf 10805805200) (lf 79167790317584) (lf 10805805200) (lf 10805805200)) (node (lf 1564859) (lf 918844280247222316) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 134154915668084) (lf 16040943787) (lf 16040943787)) (node (lf 3293515) (lf 7231925411090868355114) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 107214866432024) (lf 8707755018878469062716) (lf 13355786375)) (node (lf 11745419407) (lf 109955995140120) (lf 11745419407) (lf 11745419407)) (node (lf 130305886871749) (lf 9298077857433082495048) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986667575) (lf 8707809033486695284744) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187977) (lf 131952334995500) (lf 1187977) (lf 1187977)) (node (lf 134702859460773) (lf 7600959364060951412764) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116066455) (lf 882810541331480612) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105595) (lf 1098997066267262996) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875818004) (lf 13087211584) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 103916399648923) (lf 963882476215304232) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 990896933730746424) (lf 876645) (lf 876645)) (node (lf 3522857) (lf 990910676283916324) (lf 3522857) (lf 3522857))) (node (node (lf 88255274378863047984037892) (lf 79172890624016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 138546787581996) (lf 1613893) (lf 1613893)) (node (lf 110016824868412175078228012) (lf 8117233999950018412552) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3408225) (lf 7305793452179133595690) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760605869319544422404) (lf 85766403620892) (lf 8707773037675025088580) (lf 79791760605869319544422404)) (node (lf 92487031319405306755432466) (lf 1080977167783411736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071978770998051014) (lf 860268901815189512) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389615675) (lf 972867689397911572) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 95660598984744) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191309338) (lf 860290894061338662) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8658067569) (lf 6936741473815424745508) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832607389) (lf 1135019267223158860) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311931) (lf 1135039055815114792) (lf 68723839311931) (lf 68723839311931)) (node (lf 1089999768120737954) (lf 1004418178778546244) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3326259) (lf 8707664934791293583398) (lf 3326259) (lf 3326259))) (node (node (lf 88859811120682653817520134) (lf 8855337954478412857360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7896134315035445444742) (lf 1135006070465888308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194347) (lf 7231871349203642138632) (lf 16175194347) (lf 16175194347)) (node (lf 3277173) (lf 9002839868166017318962) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 7305793456577180106802) (lf 155653)) (node (lf 1035927981531652258) (lf 918813496874467344) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4899528773) (lf 9298077846437966217268) (lf 4899528773) (lf 4899528773)) (node (lf 16040943791) (lf 9002758780282980319240) (lf 16040943791) (lf 16040943791))) (node (node (lf 900799099506311300) (lf 837759151358033948) (lf 9002956971651933814852) (lf 900799099506311300)) (node (lf 102816485367955) (lf 810733698323644444) (lf 102816485367955) (lf 102816485367955)) (node (lf 647245) (lf 860288693024784392) (lf 647245) (lf 647245)) (node (lf 16980598971) (lf 6789149498030877360148) (lf 16980598971) (lf 16980598971))) (node (node (lf 3556974613) (lf 98966986227764) (lf 3556974613) (lf 3556974613)) (node (lf 100617327796375) (lf 109955994976296) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139083) (lf 1004418176765280294) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034753) (lf 8117333094534983532580) (lf 8658034753) (lf 8658034753))) (node (node (lf 10551816850932691550222) (lf 1080977173353726030) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 35738221977629) (lf 918829986595848236) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564517) (lf 1062957277017636932) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 7453313359374526644262) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 119857706909763) (lf 7453367412465659838520) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 109955994943512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50033081294923) (lf 1080963973643763766) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986896947) (lf 7231952413996934955016) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537279627) (lf 10939269160) (lf 9003002010946742485066) (lf 10537279627)) (node (lf 64324987412517) (lf 963856087935975452) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954113218) (lf 860288693830090772) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139105067245805) (lf 7231952420594004721684) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 1135007172595253302) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 927840484519739432) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241869901) (lf 122610043404330) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 8707691955289546227748) (lf 3211529) (lf 3211529))) (node (node (lf 2214830105) (lf 810727101253746704) (lf 2214830105) (lf 2214830105)) (node (lf 139100905971869) (lf 981886979388424236) (lf 139100905971869) (lf 139100905971869)) (node (lf 1884360) (lf 122610043732050) (lf 1884360) (lf 1884360)) (node (lf 3227973) (lf 9002893904764476096550) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 107212048367632) (lf 1062968271664152632) (lf 1613957)) (node (lf 1351112876580225060) (lf 98960341893144) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 5167996997) (lf 927853678659469376) (lf 5167996997) (lf 5167996997)) (node (lf 8389566517) (lf 972885280778911752) (lf 8389566517) (lf 8389566517))) (node (node (lf 11745239183) (lf 102265520603180) (lf 11745239183) (lf 11745239183)) (node (lf 103915996995733) (lf 819740902141902876) (lf 103915996995733) (lf 103915996995733)) (node (lf 1540295949585891398) (lf 1098983322371915796) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 9445872513900345131228) (lf 8117450179329202356244) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698127515) (lf 1135009371618508858) (lf 14698127515) (lf 14698127515)) (node (lf 12416630964) (lf 113254932676648) (lf 12416630964) (lf 12416630964)) (node (lf 139103053652125) (lf 990896933328093234) (lf 139103053652125) (lf 139103053652125)) (node (lf 3522847) (lf 972886382169604132) (lf 3522847) (lf 3522847))) (node (node (lf 417827) (lf 927820693310341136) (lf 417827) (lf 417827)) (node (lf 96718788228421268288241696) (lf 963882476215304236) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 1099000919389798492) (lf 1941613) (lf 1941613)) (node (lf 3342673) (lf 7748461266753439596586) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13356032135) (lf 112163272884248) (lf 1062968271932588092) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 918844280247222296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 9298239987019668127816) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577650871) (lf 9003001974662858768392) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 138551552344108) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 7896125283639350624284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 1004418176631062564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 6789149506826970382372) (lf 2056439) (lf 2056439))) (node (node (lf 10537361557) (lf 963880284506996808) (lf 10537361557) (lf 10537361557)) (node (lf 102816351084699) (lf 963883575726948392) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 118760075132988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375405) (lf 9003074047650059616292) (lf 3375405) (lf 3375405))) (node (node (lf 98967120789636) (lf 819734305072136208) (lf 98967120789636) (lf 98967120789636)) (node (lf 109964384813188) (lf 819750793988456494) (lf 109964384813188) (lf 109964384813188)) (node (lf 139104396091597) (lf 6789140484234552836104) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162467) (lf 9002893906963499352106) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 9002902918560800620594) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 927820696129224720) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125765) (lf 963869284357554228) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974385) (lf 7231889363602151653384) (lf 1974385) (lf 1974385))) (node (node (lf 109960827576452) (lf 918841536836894748) (lf 9003002007648207601732) (lf 109960827576452)) (node (lf 8929043885775664726162) (lf 927827290380107804) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 630857) (lf 118760074706952) (lf 630857) (lf 630857)) (node (lf 16846250171) (lf 8707610881700160389140) (lf 16846250171) (lf 16846250171))) (node (node (lf 810733704834072708) (lf 878304194132918326) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 119852807585832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855771) (lf 1004423674323501094) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050865) (lf 6936777502612443775012) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564833) (lf 1135020368882270286) (lf 1564833) (lf 1564833)) (node (lf 68723839311901) (lf 900818886352863276) (lf 68723839311901) (lf 68723839311901)) (node (lf 1958119) (lf 122610043633734) (lf 1958119) (lf 1958119)) (node (lf 3178813) (lf 9002839861568947552294) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1409359877) (lf 837759150552727568) (lf 8707746009480191049784) (lf 1409359877)) (node (lf 102816082649227) (lf 131948911853592) (lf 102816082649227) (lf 102816082649227)) (node (lf 99740291233317385788735498) (lf 900822184887844922) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846332147) (lf 972878683709046792) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758505093) (lf 113260637044776) (lf 9003002015344788996178) (lf 13758505093)) (node (lf 64325524332597) (lf 1134992876326191132) (lf 64325524332597) (lf 64325524332597)) (node (lf 8929206034056095482002) (lf 1004410478975811604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139105067180221) (lf 972878684514353172) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31337759285257) (lf 918836589504331834) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 837769590141796392) (lf 35737953542169) (lf 35737953542169)) (node (lf 761933) (lf 1098983323848310826) (lf 761933) (lf 761933)) (node (lf 3293461) (lf 7453331372673524531236) (lf 3293461) (lf 3293461))) (node (node (lf 2214797329) (lf 79172890460176) (lf 2214797329) (lf 2214797329)) (node (lf 138551150198940) (lf 112155286831148) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315742763) (lf 1062972121699680338) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 9002956955159259398182) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 107212852920344) (lf 9003074058645175894072) (lf 1105927)) (node (lf 25841409253391) (lf 837769590141796376) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 1080977167783411776) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554908754100) (lf 972886380290555912) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 11745222791) (lf 109962102112300) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447589) (lf 9297996768450533867548) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 860280998322323492) (lf 119311441748167) (lf 119311441748167)) (node (lf 9335178535360133824700) (lf 7748542319452104507412) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698111115) (lf 113260637044800) (lf 14698111115) (lf 14698111115)) (node (lf 33539064487979) (lf 8053588008) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763637916) (lf 1098983324385181746) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3260709) (lf 8117477209723059650596) (lf 3260709) (lf 3260709))) (node (node (lf 1466531) (lf 819734300642869264) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 1135019264605519916) (lf 581699) (lf 581699)) (node (lf 62129722466349) (lf 6272559592575707807752) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539287) (lf 9002839863767970807850) (lf 3539287) (lf 3539287)))) (node (node (node (lf 22541666230281) (lf 117660831105048) (lf 7748524331441874059332) (lf 22541666230281)) (node (lf 16107552912) (lf 109959216431128) (lf 16107552912) (lf 16107552912)) (node (lf 1062970472097464516) (lf 8855401037858544992332) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13872528070710259515448) (lf 6567779561946705330196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10403094675) (lf 107214061174830) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9298077833243826683932) (lf 1499191) (lf 1499191)) (node (lf 14564376776) (lf 1004423674189283364) (lf 14564376776) (lf 14564376776)) (node (lf 2023663) (lf 7453232293481722200100) (lf 2023663) (lf 2023663))) (node (node (lf 10805813397) (lf 963882481382768716) (lf 10805813397) (lf 10805813397)) (node (lf 9224227824150620029098) (lf 1135020364117164072) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 1062954528037240892) (lf 1892515) (lf 1892515)) (node (lf 3408175) (lf 7231889380094826070054) (lf 3408175) (lf 3408175))) (node (node (lf 56628003282983) (lf 918813493921579024) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 819754092523339828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 138554371817676) (lf 7453223270889304653832) (lf 138554371817676) (lf 138554371817676)) (node (lf 3244397) (lf 8707773023381373927466) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 9003001997752602951730) (lf 1335429)) (node (lf 1333096278779019300) (lf 85766202163224) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 119310502125705) (lf 1135006070466347060) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974511) (lf 972870987127537672) (lf 1974511) (lf 1974511))) (node (node (lf 1171595) (lf 981874339434151964) (lf 990910678565617734) (lf 1171595)) (node (lf 33538930286643) (lf 783712100156801052) (lf 33538930286643) (lf 33538930286643)) (node (lf 598033) (lf 860277698713649172) (lf 598033) (lf 598033)) (node (lf 68727732019261) (lf 9002776801278559600660) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 810733704834072708) (lf 918834390481076278) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 95661806960680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 860285396771553322) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 8707664933691781955620) (lf 3195139) (lf 3195139))) (node (node (lf 1564827) (lf 119859854639194) (lf 1564827) (lf 1564827)) (node (lf 68723570745373) (lf 837769590141796396) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911015) (lf 118760813355082) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 972880884745601062) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 900827137522073616) (lf 9002902921859335503928) (lf 4630683653)) (node (lf 1053944579064422562) (lf 109955994976280) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410282221707) (lf 9298059835337991585850) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577880243) (lf 7231970428395444469768) (lf 16577880243) (lf 16577880243))) (node (node (lf 918820095555354756) (lf 10939727912) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 33538661720085) (lf 6715425576528734748700) (lf 33538661720085) (lf 33538661720085)) (node (lf 7852417093) (lf 1004413777510744084) (lf 7852417093) (lf 7852417093)) (node (lf 141304224719037) (lf 7231970434992514236436) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269787) (lf 963872585778118714) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 963870381587218472) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241755165) (lf 1004406082942500914) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 9002857874867945439268) (lf 3375389) (lf 3375389))) (node (node (lf 270353) (lf 7379400270195359711248) (lf 270353) (lf 270353)) (node (lf 516155) (lf 131948912050220) (lf 516155) (lf 516155)) (node (lf 15906726091) (lf 122610312216668) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 8707854085975643488294) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597689991) (lf 100066497314840) (lf 8117450201319434911804) (lf 9597689991)) (node (lf 11745452199) (lf 1080963973643681816) (lf 11745452199) (lf 11745452199)) (node (lf 7315628109) (lf 7600977402648716738632) (lf 7315628109) (lf 7315628109)) (node (lf 2023543) (lf 8707773004689676255240) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 117658683621420) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 85769960554524) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 846766894127480868) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007735) (lf 9002956945263654748180) (lf 1007735) (lf 1007735))) (node (node (lf 33537319477269) (lf 119859854393408) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 109959216431144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 945860937456959544) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 8117513238520078680100) (lf 3211559) (lf 3211559))) (node (node (lf 55528357437477) (lf 927820693310373904) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630403) (lf 1080981565829988396) (lf 1630403) (lf 1630403)) (node (lf 110016824881924623630630956) (lf 7453151213295266594824) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3490139) (lf 972880885014036522) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79790579942186610048679940) (lf 138551552344088) (lf 9002902928456405270596) (lf 79790579942186610048679940)) (node (lf 92484965266054652776169490) (lf 1080976068271767576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7449731143) (lf 9298140911126400680014) (lf 7449731143) (lf 7449731143)) (node (lf 2056315) (lf 7305649324896429572116) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 927848737299611694) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 981870488727535644) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 860280998456541222) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 9002758795676143108132) (lf 1958079) (lf 1958079))) (node (node (lf 12684861589) (lf 1080976073842098252) (lf 12684861589) (lf 12684861589)) (node (lf 1548349) (lf 1080983764853276712) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 909834889686761540) (lf 1990851) (lf 1990851)) (node (lf 3227955) (lf 8707628905994274553894) (lf 3227955) (lf 3227955))) (node (node (lf 56628540137479) (lf 7527172381168909221904) (lf 56628540137479) (lf 56628540137479)) (node (lf 113812943986823) (lf 9297996781644673400884) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584210991) (lf 9002749773083725561864) (lf 7584210991) (lf 7584210991)) (node (lf 3457393) (lf 6936804531906789441586) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335431) (lf 89620667195420) (lf 972880885953560632) (lf 1335431)) (node (lf 25841543503883) (lf 2953117720) (lf 25841543503883) (lf 25841543503883)) (node (lf 13490495625) (lf 9297996782744185028662) (lf 13490495625) (lf 13490495625)) (node (lf 2105585) (lf 7231925392399170682888) (lf 2105585) (lf 2105585))) (node (node (lf 11476787339) (lf 1134996726765027356) (lf 8117513259410799607882) (lf 11476787339)) (node (lf 33538661834789) (lf 85766202294300) (lf 33538661834789) (lf 33538661834789)) (node (lf 6107619411) (lf 860280997248581652) (lf 6107619411) (lf 6107619411)) (node (lf 68727329235005) (lf 7748434233061047418900) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838675991) (lf 981884785264377910) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136309) (lf 837768490630152232) (lf 66524279136309) (lf 66524279136309)) (node (lf 761947) (lf 909832139498405930) (lf 761947) (lf 761947)) (node (lf 3285391) (lf 7305739405685070168100) (lf 3285391) (lf 3285391))) (node (node (lf 1826967) (lf 138551552344184) (lf 1826967) (lf 1826967)) (node (lf 95509714830349899516968988) (lf 100063611633708) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16175128777) (lf 1062972121162809418) (lf 16175128777) (lf 16175128777)) (node (lf 3522881) (lf 7453367402570055188518) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 963877532305375248) (lf 8117513249515194957880) (lf 11074084997)) (node (lf 33538124898341) (lf 8053424152) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634004080183119200394) (lf 981894675969933376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007157) (lf 8707709954294892953608) (lf 2007157) (lf 2007157))) (node (node (lf 112160656195716) (lf 95668450738220) (lf 112160656195716) (lf 112160656195716)) (node (lf 93091568025198314593337364) (lf 810733702887145500) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241689621) (lf 122610043224084) (lf 6241689621) (lf 6241689621)) (node (lf 139104664527069) (lf 7305793440084505690132) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85232590957988797898440714) (lf 1080966176089964602) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 66524279021593) (lf 918836583665713192) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369885) (lf 945860937054306354) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 972885282657959972) (lf 3359007) (lf 3359007))) (node (node (lf 1335331) (lf 810727101253877776) (lf 1335331) (lf 1335331)) (node (lf 1564855) (lf 927851479636181036) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 134155385634932) (lf 16846250187) (lf 16846250187)) (node (lf 3178833) (lf 9002812842170206535722) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208351879) (lf 10939269144) (lf 972888582803505212) (lf 11208351879)) (node (lf 16040452263) (lf 112155286831128) (lf 16040452263) (lf 16040452263)) (node (lf 13758980293) (lf 8043708267617806041160) (lf 13758980293) (lf 13758980293)) (node (lf 16577880279) (lf 9002956938666584981512) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319057) (lf 131954482479148) (lf 1319057) (lf 1319057)) (node (lf 134702859460757) (lf 8043681221830785957916) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571270) (lf 1004410480049553444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105591) (lf 9003001981259928535060) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 138549404860480) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393267) (lf 981896874993221672) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 1004423675531460664) (lf 942181) (lf 942181)) (node (lf 3162411) (lf 1062968270321975332) (lf 3162411) (lf 3162411))) (node (node (lf 88255274414891845003001860) (lf 1134986279256424464) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 6715425586424339398702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 110016824881924623227781164) (lf 8707529810309797806088) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3440993) (lf 7453367404769078444074) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760605869320014209030) (lf 783715955829489692) (lf 9002920942854914785348) (lf 79791760605869320014209030)) (node (lf 92487031319406406267060242) (lf 113257751363608) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 999912930287337614) (lf 860277697908342792) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255135803) (lf 8117306064141126238228) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 98959536521256) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696388194831515674) (lf 882810541465698342) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1056893) (lf 7231889378995314442276) (lf 1056893) (lf 1056893))) (node (node (lf 8117414157133615939732) (lf 1135019269370642508) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064438813) (lf 138546787581992) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 118760410701892) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 9002812839971183280166) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120685952352403462) (lf 9298059812248247402512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 900818889574252596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194343) (lf 7305658325498614562824) (lf 16175194343) (lf 16175194343)) (node (lf 3252619) (lf 7231970451485188653106) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 7453367409167124955186) (lf 286725)) (node (lf 1035923583015338118) (lf 9298077826646756917264) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 7896134304032744914996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 6567806576947399835656) (lf 16040911055) (lf 16040911055))) (node (node (lf 900799099506311300) (lf 878304192388087836) (lf 990910678431400004) (lf 900799099506311300)) (node (lf 102816619585683) (lf 85766202261532) (lf 102816619585683) (lf 102816619585683)) (node (lf 647241) (lf 860290892048072712) (lf 647241) (lf 647241)) (node (lf 16846315739) (lf 7231871355800711905300) (lf 16846315739) (lf 16846315739))) (node (node (lf 83417800140907063963435012) (lf 107214464286772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968418983) (lf 112155286667304) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 118760074952742) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056881) (lf 8707628904894762926116) (lf 1056881) (lf 1056881))) (node (node (lf 1319067) (lf 113260637388878) (lf 1319067) (lf 1319067)) (node (lf 68723839311925) (lf 819754091852234796) (lf 68723839311925) (lf 68723839311925)) (node (lf 6778560549) (lf 1098986074036666436) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 972878685722312742) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 107212047581200) (lf 7748515317645549535288) (lf 1335443)) (node (lf 90068884532267570048622626) (lf 112155286634520) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99740291233317385855918146) (lf 100063611715638) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255332403) (lf 7305739390291907379208) (lf 8255332403) (lf 8255332403))) (node (node (lf 13758505099) (lf 13086752808) (lf 990910679370924114) (lf 13758505099)) (node (lf 64324987412501) (lf 981870486713892892) (lf 64324987412501) (lf 64324987412501)) (node (lf 981902380672499858) (lf 1004403881905946644) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139105067245789) (lf 7305739396888977145876) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 1135014320695902262) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136297) (lf 963869282075574312) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369947) (lf 990896932791222314) (lf 8389369947) (lf 8389369947)) (node (lf 3227913) (lf 9002839860469435924516) (lf 3227913) (lf 3227913))) (node (node (lf 2214830097) (lf 819734300642705424) (lf 2214830097) (lf 2214830097)) (node (lf 103916332548252) (lf 1080966172666970156) (lf 103916332548252) (lf 103916332548252)) (node (lf 1966280) (lf 990907379560972370) (lf 1966280) (lf 1966280)) (node (lf 3293509) (lf 8707755006783841157158) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 1134996725959720976) (lf 1098997068683182136) (lf 11074183301)) (node (lf 1351139265865949226) (lf 918833285130780696) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 6241755211) (lf 1080976068271767616) (lf 6241755211) (lf 6241755211)) (node (lf 112434676557187077582389300) (lf 8117450172732132589576) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892722831) (lf 102259078152236) (lf 13892722831) (lf 13892722831)) (node (lf 134702859460787) (lf 837755296893321244) (lf 134702859460787) (lf 134702859460787)) (node (lf 1540278906820018198) (lf 1099000914557960212) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 9445872513900345131196) (lf 9002893894868871446548) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627475) (lf 1135014320964337722) (lf 12550627475) (lf 12550627475)) (node (lf 1515702) (lf 117653516058664) (lf 1515702) (lf 1515702)) (node (lf 138553297944780) (lf 1004423675128807474) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178789) (lf 8707755005684329529380) (lf 3178789) (lf 3178789))) (node (node (lf 1351843) (lf 963849490866176016) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601568) (lf 981896874993221676) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129722662957) (lf 1099008064269221996) (lf 62129722662957) (lf 62129722662957)) (node (lf 3408215) (lf 972878685990748202) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7305658333200028598407) (lf 113260637044760) (lf 1098997068951617596) (lf 7305658333200028598407)) (node (lf 16174669969) (lf 927851479636181016) (lf 16174669969) (lf 16174669969)) (node (lf 14832738501) (lf 7896134317226884448332) (lf 14832738501) (lf 14832738501)) (node (lf 1112522164304265398) (lf 9003074032256896827400) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3422773267) (lf 810743601377476654) (lf 3422773267) (lf 3422773267)) (node (lf 9002839869819446395028) (lf 8043699236229295472668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564376776) (lf 118760074936356) (lf 14564376776) (lf 14564376776)) (node (lf 2056431) (lf 6936723459416915230756) (lf 2056431) (lf 2056431))) (node (node (lf 12684861595) (lf 109964249989192) (lf 12684861595) (lf 12684861595)) (node (lf 138001260109995) (lf 981897974504865832) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 122610043551804) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 6567806593440074252326) (lf 3391789) (lf 3391789))) (node (node (lf 1368103) (lf 837748699823554576) (lf 1368103) (lf 1368103)) (node (lf 112163408068740) (lf 8043600166933097791534) (lf 112163408068740) (lf 112163408068740)) (node (lf 1135039063399416012) (lf 6936714436824497684488) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3309923) (lf 972886382572257322) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 9002920932959310135346) (lf 1106053)) (node (lf 22542605918217) (lf 9298140877041540218896) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 981883682867068980) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200723052) (lf 7305676339897124077576) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1138699) (lf 927831143905607708) (lf 9003074065242245660740) (lf 1138699)) (node (lf 8929061900174174208146) (lf 1080949679992406044) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 925773) (lf 122610043125768) (lf 925773) (lf 925773)) (node (lf 16846119099) (lf 9002758786880050085908) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 100066497396790) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 131948911886376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 1062954526560845862) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249042672) (lf 7231925407792333471780) (lf 17249042672) (lf 17249042672))) (node (node (lf 1826977) (lf 1080981571400237142) (lf 1826977) (lf 1826977)) (node (lf 33538661785629) (lf 1080962874132037676) (lf 33538661785629) (lf 33538661785629)) (node (lf 2023655) (lf 1004423676470984774) (lf 2023655) (lf 2023655)) (node (lf 3277117) (lf 7231970444888118886438) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483101701) (lf 878304191582781456) (lf 9002893914660080746552) (lf 2483101701)) (node (lf 129205167055019) (lf 8053391384) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416455883) (lf 918836583665762362) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662547) (lf 8117396129536604045320) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758603409) (lf 117658683621416) (lf 1062970472834891868) (lf 13758603409)) (node (lf 31339638464533) (lf 6641611578635998052380) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241804357) (lf 891817739512496148) (lf 6241804357) (lf 6241804357)) (node (lf 139105067049149) (lf 8117396136133673811988) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10330428900450345598996) (lf 918841538850160698) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524816023605) (lf 100059853537320) (lf 66524816023605) (lf 66524816023605)) (node (lf 1024093) (lf 860288695843356722) (lf 1024093) (lf 1024093)) (node (lf 3424537) (lf 972880884611383332) (lf 3424537) (lf 3424537))) (node (node (lf 4362346521) (lf 702640709660016656) (lf 4362346521) (lf 4362346521)) (node (lf 138551150149788) (lf 113254932676652) (lf 138551150149788) (lf 138551150149788)) (node (lf 7181262891) (lf 1098993770618060882) (lf 7181262891) (lf 7181262891)) (node (lf 3227975) (lf 990910676418134054) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 13086556184) (lf 7305793462074738245692) (lf 2617319431)) (node (lf 61026049810471) (lf 100059853537304) (lf 61026049810471) (lf 61026049810471)) (node (lf 59929625469003) (lf 113257751363648) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443654324) (lf 8707754990291166740488) (lf 16443654324) (lf 16443654324))) (node (node (lf 13892706439) (lf 109964249595948) (lf 13892706439) (lf 13892706439)) (node (lf 103916265447573) (lf 900805692213428252) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415315) (lf 860285396368900132) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445872510601273245884) (lf 9002920916466635718676) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14698373275) (lf 113262784528448) (lf 14698373275) (lf 14698373275)) (node (lf 33539064422427) (lf 138546787123240) (lf 33539064422427) (lf 33539064422427)) (node (lf 138553297830044) (lf 1099000916571226162) (lf 138553297830044) (lf 138553297830044)) (node (lf 3309861) (lf 8707773020082839044132) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 79169132527632) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 1080977167783411756) (lf 614467) (lf 614467)) (node (lf 68726792429613) (lf 6789068426640514777096) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359067) (lf 7231970447087142141994) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133852274697) (lf 119857706909720) (lf 972886384317087812) (lf 40133852274697)) (node (lf 16107552912) (lf 927853678659469336) (lf 16107552912) (lf 16107552912)) (node (lf 1695823) (lf 8855419052257054507084) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583224) (lf 6789140490831622602772) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12013707411) (lf 900827139535339566) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 8043708243428550230044) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564376776) (lf 1062954526426628132) (lf 14564376776) (lf 14564376776)) (node (lf 2023647) (lf 972868789983297572) (lf 2023647) (lf 2023647))) (node (node (lf 12684894365) (lf 963882483530252364) (lf 12684894365) (lf 12684894365)) (node (lf 9224227824150620029082) (lf 981902372551442472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 1098983325056270396) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 7305676356389798494246) (lf 3457327) (lf 3457327))) (node (node (lf 56628540153895) (lf 927820693310537744) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768159698950) (lf 819754096281436212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 138554573168844) (lf 972867688592605192) (lf 138554573168844) (lf 138554573168844)) (node (lf 3309933) (lf 990910676686569514) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 9003074055346641010738) (lf 1597573)) (node (lf 1333096278779019272) (lf 918820090991050776) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 13490512009) (lf 837769590544482358) (lf 13490512009) (lf 13490512009)) (node (lf 17248952557) (lf 8117333079141820743688) (lf 17248952557) (lf 17248952557))) (node (node (lf 1269899) (lf 981891931620196380) (lf 1062968272603676742) (lf 1269899)) (node (lf 31339638579237) (lf 810733698323677212) (lf 31339638579237) (lf 31339638579237)) (node (lf 925713) (lf 1004392886789505044) (lf 925713) (lf 925713)) (node (lf 70926889492541) (lf 6789203541226405904404) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 98966516703364) (lf 918841538581725238) (lf 98966516703364) (lf 98966516703364)) (node (lf 1515577) (lf 900815587817930792) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 1004400584847409194) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3219847) (lf 9002812838871671652388) (lf 3219847) (lf 3219847))) (node (node (lf 1826971) (lf 1135026965952036954) (lf 1826971) (lf 1826971)) (node (lf 95507501207548606221221916) (lf 100059853537324) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16577781959) (lf 122610043666506) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 8117414160427787976742) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 918841536031588368) (lf 972888582535069752) (lf 4630814725)) (node (lf 1053937981793255562) (lf 112155286667288) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129207314800843) (lf 9298077849736501100602) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 7305757404690416893960) (lf 16846315731) (lf 16846315731))) (node (node (lf 112159850840196) (lf 13087211560) (lf 112159850840196) (lf 112159850840196)) (node (lf 64325524299813) (lf 810733699129049116) (lf 64325524299813) (lf 64325524299813)) (node (lf 5570600981) (lf 945860935041040404) (lf 5570600981) (lf 5570600981)) (node (lf 141304224653533) (lf 972880883537641492) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959660571) (lf 963877535123947578) (lf 3959660571) (lf 3959660571)) (node (lf 35737953443865) (lf 100063611633704) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369885) (lf 882810542271004722) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 7305793448880598712356) (lf 3391773) (lf 3391773))) (node (node (lf 532513) (lf 7526974222785304559632) (lf 532513) (lf 532513)) (node (lf 516151) (lf 8053588012) (lf 516151) (lf 516151)) (node (lf 15906726059) (lf 129756869156972) (lf 15906726059) (lf 15906726059)) (node (lf 3195211) (lf 9003074048749571244070) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10134560903) (lf 107214597963800) (lf 8707746011679214305340) (lf 10134560903)) (node (lf 11745452175) (lf 100063611633688) (lf 11745452175) (lf 11745452175)) (node (lf 59929625468997) (lf 8043699260418551283784) (lf 59929625468997) (lf 59929625468997)) (node (lf 8121147479) (lf 9002920909869565952008) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187983) (lf 119857706909740) (lf 1187983) (lf 1187983)) (node (lf 134702591025301) (lf 1134992876326354972) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 860290893927120932) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 990910675210174484) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 131952334995520) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 1135017065582231592) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193522637176864) (lf 118760075100216) (lf 193522637176864) (lf 193522637176864)) (node (lf 3424553) (lf 8707809048879858073636) (lf 3424553) (lf 3424553))) (node (node (lf 88253503491431971867082756) (lf 963849490866208784) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 1135026961187029036) (lf 1663171) (lf 1663171)) (node (lf 110016382146554406048989228) (lf 7748299118475156291592) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3318163) (lf 8117414162626811232298) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760533807327459983364) (lf 89620666974236) (lf 7748542345840383574084) (lf 79791760533807327459983364)) (node (lf 92487031319406406334308386) (lf 112158239719448) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5302181903) (lf 1080977168320561230) (lf 5302181903) (lf 5302181903)) (node (lf 8389615731) (lf 7453223277486374420500) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 981880387217866798) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 9298140883638609985564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191374922) (lf 860285396503117862) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445859000902036996286) (lf 6567806592340562624548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14832345237) (lf 112161125761100) (lf 14832345237) (lf 14832345237)) (node (lf 35738222026797) (lf 119854821228584) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990819) (lf 1004413780731969604) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 9002776811174164250662) (lf 3277107) (lf 3277107))) (node (node (lf 88858040197222780681601030) (lf 7600959357463881646096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118210990497927) (lf 918833285130879028) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927727) (lf 6272640657369000624136) (lf 7449927727) (lf 7449927727)) (node (lf 3482023) (lf 972878686527619122) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 100066497421366) (lf 8117414170323392626744) (lf 1597575)) (node (lf 58827026571307) (lf 98959536488472) (lf 58827026571307) (lf 58827026571307)) (node (lf 14564270217) (lf 900819985864589366) (lf 14564270217) (lf 14564270217)) (node (lf 1990771) (lf 8707664918298619166728) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 1135014318951071772) (lf 9002956974950468698186) (lf 11476885643)) (node (lf 33538661834773) (lf 900805692213264412) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839151123) (lf 1004396185324437524) (lf 5839151123) (lf 5839151123)) (node (lf 68726792364093) (lf 972875385979420692) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 981891933365026870) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558569) (lf 98960341893160) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241869901) (lf 945860936517435434) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 7453313358275015016484) (lf 3293443) (lf 3293443))) (node (node (lf 1564815) (lf 702640708586242064) (lf 1564815) (lf 1564815)) (node (lf 103916399665309) (lf 102258876825644) (lf 103916399665309) (lf 103916399665309)) (node (lf 16108011720) (lf 1098989372571549770) (lf 16108011720) (lf 16108011720)) (node (lf 3547567) (lf 7748515307749944885286) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 981891930814890000) (lf 8707809059874974351416) (lf 13221568645)) (node (lf 59926403964965) (lf 138546786959384) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634058123378647646346) (lf 1080973869248479296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389599349) (lf 7305793433487435923464) (lf 8389599349) (lf 8389599349))) (node (node (lf 1171471) (lf 95662008287276) (lf 1171471) (lf 1171471)) (node (lf 103916265447603) (lf 9297969746852769595420) (lf 103916265447603) (lf 103916265447603)) (node (lf 7852498965) (lf 990896931314827284) (lf 7852498965) (lf 7852498965)) (node (lf 139104664527037) (lf 7453367392674450538516) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361555) (lf 1080971125435793466) (lf 10537361555) (lf 10537361555)) (node (lf 12416630964) (lf 963872580610506792) (lf 12416630964) (lf 12416630964)) (node (lf 139103053766861) (lf 1004418177570586674) (lf 139103053766861) (lf 139103053766861)) (node (lf 3408159) (lf 8117450188125295378468) (lf 3408159) (lf 3408159))) (node (node (lf 303139) (lf 79169132494864) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 1080973869248479276) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 1062970471157170268) (lf 16846250155) (lf 16846250155)) (node (lf 3211601) (lf 6936804527508742930474) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355835527) (lf 13086752792) (lf 8117477222917199183932) (lf 13355835527)) (node (lf 16040452239) (lf 113254932676632) (lf 16040452239) (lf 16040452239)) (node (lf 130306960629963) (lf 8855365006862502707272) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577880247) (lf 1062968268442927112) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 10939727916) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 8855337961075482624028) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 891817740586237988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105583) (lf 9003074038853966594068) (lf 2105583) (lf 2105583))) (node (node (lf 10478164998020239958042) (lf 138551552344128) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103916399583387) (lf 1080976068271767592) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 882810542942093372) (lf 876647) (lf 876647)) (node (lf 3244331) (lf 1098997067341004836) (lf 3244331) (lf 3244331))) (node (node (lf 88255274414894044026257412) (lf 810727102059282448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 6862999539014284247086) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104396091627) (lf 9002677715489687502856) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490145) (lf 972885283060613162) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605869320014209028) (lf 878297595318222876) (lf 972892981386952772) (lf 79791760605869320014209028)) (node (lf 102816619602099) (lf 1135026961187029016) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770998050958) (lf 1004392885984198664) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980599027) (lf 8707601874500905631764) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 878304193998700596) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 100059182366760) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 891817740720455718) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067521) (lf 7305676355290286866468) (lf 8658067521) (lf 8658067521))) (node (node (lf 270359) (lf 963883580894396494) (lf 270359) (lf 270359)) (node (lf 68723570860077) (lf 819750793317302316) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 122610043617348) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 6936804525309719674918) (lf 3359031) (lf 3359031))) (node (node (lf 100617059360903) (lf 7600977371862391160848) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 7600977391653600460852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194319) (lf 7453232278088559411208) (lf 16175194319) (lf 16175194319)) (node (lf 3375481) (lf 8117414167024857743410) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p28646 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43d20f1c1c703c513862a984e0a24f073489350fb877a43ea2ecc1c90bb1470e02490daa38304bc8dfc7dd0e5f200c3974fb38b260822103c59b040d1cfe39f81849d173a2c7d951bd8a5e46528ddc5a1237315a4326475790061d5a3e5c7e10f951e0640187809f5b0e2c5c84e899d123eb233fc0650b361002066c1cd0d0a19fc14840c9819a032401551b7802e07828dac70b0aad452e247914aa3571c2c29881031442451c8d551b386f246b28d8d1b1097212d476151b19da2130483f4f9f8d06150c36444a987b212a2745cfa109823a2a744d1b11d1213047cf51b1897212d474351af871246b62989194a35706a41bc813702b946a625c908082ff1c0c8d2849d0f9e1f4440b88110fb21f1c2ab817f0991469e3818531144206ac3f1815d0e771e7c39d5195836e46528d2c13b0cfa127427c51a38d0a0db28d0cf551e7639cc2598f3e87cb00fc1f245fd8b2616922fdc5fd0bf615ea8cfc13f005519ae38185570cd6293e3ee880190062002510c1ab0a62155a453c8a7149e288c1918a20949f0cec1948b2e914f0cf41938339149d213e8cf884f0676229a8cfc33d0672217a8cec5930b41466e01d8082a333097430a826aa32f1dcc3d04ba99dba423425b90ac94af1b7437286c4895318ec25443e787ce295a565cba915aa2b2c1bb8aaa9f5b3a3c7d684b71f4912a607d84a8916f22dc4ad833710e146563858557226e0f1a618c3d70b8215ea5d4cc31176e0de45d451938082177287ac56b003e082259bc04521e90dbe1dd836e87cf0f9c19b8321166d0f9e5a68325184d012e02583e694af295c517831f14c5464607884aaa31f005c00f8082a31b006c041518b8aa613aa8c4c0590411461e2a88553094946162cc85950ded09e60e2827898630df41c48c30a3070f6407884a8a3031a141b74f559eaa39e42578e7c9eab12f425b8f54a2571c34895517f87b212a2394c7d70e51022601d8088a2fb0f54209859107f945ee83a847120f945e60e4859304090dc61dd8370a2ef0eec3428370a2eb17040518238a2e71be432086a0a2e31824302857aa2df070c049822a8087071c02147a78fae1e9a0f1c04b03c51cb63eb872c83cb187430a86f68087010c0f2516d8d82194a8b5c04b03c1396672c8e65096a391a8b4c5670ad21a42864c59b2191459e37f83c4a2bb071c16f915ca2cb0f2c229857f07b9458e3ae8746a2c30f542aa85530801457e04982288ee720243b9515d808e078a7c0cf81042608447744f819f02083c78d508fa2ba16142c0908ea2bb3d042be8f42a2b703ec25642f7876e0bda03bc03107ba01dc8acc7250f4544c61d99130a2af00c41ee515587aa017c0688400840f0724032825d040d454e17d90c8a2a3026c21d514f828a050421d514d8aa6433c015813f0345452e24b848913fd45263c9876b902e1daa8a3c7db0e6f204439b40bd8d0219fc2bd40b98172004405e51458392081a8a1c09b087943260e490c8a28316f421e843900461a1c2bd513f8d06150c365513d827213ea23fc55501a211fa89dc09b087d44e62da85eaa26f1e6c3efc7e10fbd44d602181e0a2670edc18f9131836e0f22897c0411e0a00aa896c3bb0d1a44ae2fd86f6a25315441dd868f0ded449e31d80fb0519449619b83251841448e2c5805307d94486107911f83b6447603c911b8e921c964058724a233036c0415117856e090c0ef51159e42411c14982bb056e0a94756901d1fee444e077804102ea0432888c6850ded443e38686c48fdb43f43a547198e321fb42eb510d8e261e82885c6c3075944262d585d6a20f00e406d80b6a20b06fc15b823d03bd440e059816502da068a880c3dd0bb643fe3d290fd8ffa1fb206cc16f01b202ca87dc66502520c423dac7b510121e8287cc0190022021a87bc177021d43d623383e6a1e7161415d81de89c3199409484e0a1e3047432b81310ce2201639887e1100943be20f808aa1db0edc08d865905f219c43bf88170ffd045e34185148223045c00981108bbb0264059408d838e072c6f1408b811a003c04545d98b260bfc03082088ab717742ad85d8a1d73c1408650e987a610641f250e78132095411b50e5821a008478280dd01653c1607680eb034511fe305847e8d9f090478243e387a60f8a366c6cd0db61b3a871c063005543860e682cb2189437e2aa847e8f631f5c3d850dd84aa09b23d5c8090f691c4e38987aaa1b70f4c1f350d98b5a16ac780475d90121d7238bc7170f6d001e00380030b5a08a23d6c5ad0b563f723bbc46507cd1c7638e87768e2f1c5c3d650d787a60f923ddc7b510121faa3aac80b0ea91c8639087baa1ab39cc78d82cf1e511d4e404875283c3071c0f0475f8eea1ff43af50d3838e0792868c0f10229433e09181270055433609281210055432e34181450a2943260328208a18f1544217847e878f0ecc1e3431ba18e0c6c19a831d149d0c6e8638c270636298a863c32f06320cb452b50c581de18c414650c38282051421f50c1a0960adc79150bf897612bc8204ff585f60d0a0edc1bf03b53c367fd8ff51e1a3cd414b90029ff73fec156829505523c5a786c29b05623c327facff51ff73fec15082b71e153fee793829d1ff53fd678c8ff5054a408a85ec49713e942ee24889faa173017403081a2a16b011485a50b78082045285ac45d07cd) (q (ReplayFast.packedGroup 6 0x474c5fc91ed1f5a30542a18c0f091a12140db870b17fa302c06385ff21be120421183e907e2303424e85570fba1f643e487cf098a1b5427b5217818e17fc1f88480a3a7414c8e95215a0a612446014777808a1dda829d1ed1496151460a8fad9f5a2fe275bd0671d6e130482952138076439e8738082957b43cc2ab4a4b957a14c45fc870b149548461c49202a3db146c8f64b2b8e5e1e5c1e44a4b957a2fe40d485570fc61e748988a4b1655483e2e090de97df165c1ff4be197f2125c24a8c1317fa1c348e783bf077a16745f08bef06820814595831f03d233e2906cf99041e3cca099c1ab020604cc51051cfa2be241c4828495091612445fe8c0b180615542ff85e50b3a02f48e786c6a41715bc32751cd846e08cc2e091cca4130fd424052078c3217ba902c10302b5480e1e3815f0e721e6a862c1430d0a068c1b7817d014a02ac86286c8a29b02ac8a64141827e05040154a4b866e292a8dfc1a3060a09928bbc14322ed431686690c4826746fc09952018dba1b9436551ff8cba1bda31ac6350ded47f62fc82508e431c843a051e5871a47928fdc6ed04c947e609b867b06ad47de2db8234a3eb1bfc8f9c3c70d461fa43ca51ef8d0647760a291dc89f71d443d444258cfa109427d51e1a19a0c4a8efc68f0a3102d602080b4a39b053c28b473f8e6e1cfa409c73b1025457e8f091ef23be457c2a285e50e1a241c48280af13c209a424a848b0c022ff4605859d017a473436251dfa3c247bc1ba8c0323be0e8c5fc81b723121e543b38b9117e612444f0826717c2086c8ca8455048d477e6018abd0a6a477a8f8c13b09f547be60a852f23bd47b68ca8bf8a3d7164c02c9144a3d3164c8a251e7823a04c28f2c6ff078d478e0a28516a3c3474c8af80af04e1457e8af8abca3bf2fe41ba9194a3bb10bc28b51db8fda176a8ecc42f08fd475e0a7868f0a2d47560d491d0a3a7300c2478c12a3a31c241e351cf8dee18ac32751cd877e155423f86f7086218ac2bd51cb815e300a8e4c1b70e160f1c3ca91c78ece09128c4c70b078d459e8a3815ea2bf0dd48d68bf8a2af031c8c35141826e057a899c09b017544ae34185168ff31e743fc4163834a040c0b151218e621e6a882d0e7010d440e2fc8252a203164c8c450f38fd21f6a876c7450fb1439e02a8057034543960c287e49f6717fc24048b7807202cc453c0190105213e37e881b8a6e155a40cc0fb0c760a3a40bc04121c92056020910290230f2c880480f83923eca0bfc65702fd01de1e58076901700bc89048098e06155a401c32921d91ff6340912a8ff7213c45b43e7914e0f9a1d9c3b322cd1fde1e591568feb16bc8af47e1806643ca3ebc58522091f56385913281b300e406c479f87ae4502216c1cb21cd09d60e2827483af06fc0eb43c987660f22128c3b904a1089e0e182268457070c1154229838608a21f6c3cf08590ede1e683ec85f30edc17c41fb838207ea0fcc1c103f107de0e081f683fb07040fe42538772094a214c3cf085107760df81dc83b306fc0ec4225838608920efc1bf03bd09f60e2827c84f7071413d4277838a09da1e2c3b307890f0e1d983c287830ecc1e043dd87960f721f5c3cd07d50fbe1e683ee8e671e7c399479d8f3e1e723b8c79f0ee11d6e3cf875a830b1f840c247398fc21ce23c8c7e10fa91cc63f087308ea31e443a8472b8f221caa3bdc7910ef500363eb800c8f871f5c3e147f38fee1fd23b7c7f70edd1da63fb87688efb200c3be47c990061f223f4c811101d1f4640887d08f0f20443c3476790221d9a3a2c8170e891c7e40b871e8f9f205c3e74785902e1e123bfc8170efd04f63f9813c8fcf1fcc3fd478f8fe61e3a3e0c7fd0f811ee63fe87b88f7f202c3df456590121592388c8090e211b6640d86d88fcb206436c4745902a1b622b2c7e50ac91d0e3f485648e831f9c2b241858e86061239ec74103091cce3a281848e3f1cf40c2413d8e6604f2006c71f00191c6e38d800c8e2b1c5400647118e22003288bc1bf0afa445a1aac3b506a90d5e1da835688570f3c2154427879e109a3bbc3d30eed46d60db91b4a3470eec8d143e587a60f9208bc551022d46260e49188966f0f4c59b404b87a6012a618c1cb186146061dd9180a3230f648c851538b36454a8e2c70b226145be2d7916ea29f0f5c8a7515187ae45428adc63b22b544ee1eb913aa2870f5c8a15123879a448a865c543219509961df8264890715542414233839608ca11bc1cb046d08d60e58234a16b0f5c85a45118aa214421f0c3d307c111061eb844088770f5c21d443987ae10e2862c1cd218911f62aa847c88f7155423d44818aaa1202187c3bd061d0c4e1de8312862b0ef418a44a587b212921b9c3bb06e50db61dd836c86d70eec1b5420983920822102c1c90409082e0e4820a8473072c11c4289839a0a22146c1cd051912b61ec84ac894f0f6425342038392080a1ffc3d507fd13962a984e489c7154c271430d877a0c32188c3bd06210a460e6829085170734145428f839a0a3a11dc1cb047510061ea840087fb0f541fe43f987aa0fe21fdc3d507f510f61eb843c887f0f5c21f44ab87b212aa26ec55309b9137e2a984dea30f17fc86345198aa2146228ac5510a29144e2a885128a2f154428b50c387ae430a33fc3d50cfd45d61ec9186a1eb072c8ba45798af2) (ReplayFast.packedGroup 6 0x58414c829319ea00fc3a3874f0ee61cb40838d0f05a20b0c67d8cf706f20e3413d855d0c3e48ec3254d0f81fe44d414c8b3719fa12dc681866905c21b048be442b812616bc215445988b233e61de834688b303fc89a829919f204b46408d0707ca33f425e84b71a16340c22c866905c111663608458807f33d489a8cc9006606fc14c829303be1f842c385811a2233f4687923308ca00fa67ad13519920eec923924b19f633d411f8d0f24b71b0c92ac17b075948ce6409135199200cc14c8293077a495492d923304260d1c67c525d8832169a92dd13519921604687924719f61afc2349206a4ab44d466482990526077c0ee9247042633ec1688cf8a4a705ec1dd8be58d820eb2520c3bd077e2f941948a40873b11a486d4161a26a33241df8161249633d411f92511a1d058689a8cc9073a160468785851a22058492992550d7a1afc685815719f549560a9913519921604687858719fa495468584650a9d495689a8cc90b02343c2c38cfd0a7614f42348c4aa4a744d4664839d0b02343c2c38cfd24a62ee492a8d0b0a7211a45d65255a26a33241ce85851a22058422c9253a26a33241ce85811a1e1614688816101fe06340ca86bd0d7e05f454e439da26a33240b0803305320a4c0ef874d0f1e494c688925b24aa48ec1ce8cfb074a2a7291dd13519920a64149803303be1d2c87e925d19f6055c68586bd166e343c67e923b24bf114c2ed525d8d7e1b046878d0b247614ec2ed525b8d264956683816124a6495468852598832495e02290d6a2fb12dc68186f18c5e192a22cc19b0dea067c3788d070c9618bc68184b719fa10641f084ed21ae1164272800f21be45f292ac64b0ad218bc68184b719fa10642d2525382c2494c25f8d0aa4a70584914c4c1166e33f23afc0e301c2340c67b866987760ef41f1c0fb0c760a4201fc41d007e0f8a2fbc41907c10bc602290da82c332649298d0f24760a643af82c519ee0b746888623226a33241678cf906ea0a4c37583bb0dc60ec41de83bf02ea492c1d68cf50d8a08fc28d8b8311962e7c5cb8a9d06a60d4417881610e6a2edc2c281bf0cd20c9c3a281d90bee48a2929c3bf24a31864135475f8ebe33dc1dd83bd01de0a4431d8d0305320b2c68884b5249f341c67e9241809243a291dc5ad248233d23afccfb248e48ea002c46907c5000e001800504561d7c13d5247a26a3324121823d248d1dc63b886d88e7b1dbc39e523b87762e7c925923aa49b036c134524b87760efc91e5249808e0782923cd0f19ea47de1dd83bf23ed49160ba83a6a48718c4145524187760efc2d485ab0476028c680523f82ee42da8c1c62f0d7a19428aec051076d434e266918297bb1334209841b8b220ffa1f2c41b07c90a665ee8cf721a60a625eec04319920ef48ae8299877a0efc14c8bdd07762fac5c3821b19ea48f604c8232a4770d3467a433f883a0f9214cc3bd067e0a6467c923b063e0c94522523b943e0c8458f5239877a0cfa14cd0d319ee0ef414c8cc922bb0a5c91c4299a1a633dc1de82991a220a6c91c4299a1a633dc1de915d19320a6491cc33f19f1434e1dd83bd05160a246018631002632648698d110576332291bc3b50cf61d124fdc77f0f2527de4fd8497091227da4fdc9fb0916317a91ac4fb03b518d631c86348d4719ec35152338066075a918c557149e19ca88dc07b22360772871c1a301ea438a917c14f0d1e14525fcc6fd17f1196e09b867b06a90be63318314823f196c08f82f8a3f30e5410d91f8a45b14dc0af522b823a195c26452298ea21d0a913c48914714896866802b05020c42897c099039644ba911c1ab0272148c8b3d1670aad4886194811b0cb20be25ebd22117ae148c55652218a4214dc553521f8252139250dc521143504c60d88130a43b195c33640f581f203d40d1521ba43614cc29b8a16a43729e429a8a1a941b12442428a0ca4330eec0a181a2a413033c2ff9208a42b050c1b8520f828a10cc28b51d18e0e172c33c85210d45462611b8603241d1e1e30580d109011da6024811286af06dc10d83770cfa04ec8c483570f0e1e52128c0990b6e08da0c0c5f506ee086c12387650ed21dac3cc8251030247428f8d14904a145de1d19176a3df06dc8c451ed8cfa47c28e9c53f23dd473e2428491091a27da8e6c1432301472e318864ea33f10d40a791cd06e1457e01c80b2982b30540a48288a18b013c0fd4c15a24e305414550538b7e08e27d6c6790d45305631c8514982704841864c0d823a0612605c52f03622fe2601c0ef05112ff609484e297f3155c87986a097e70f641eb8512886b10d40a6851697c310bc36d4b918292068a36dc6db0dbe292e28b819321bd204e409815e93c3010405949078326145a3b1c00d0ec5241630f856489ef457c4838905149613dc6068bfd17c227840dc905317f2302c2aa80c717220e2c1bb8c1517e61c341dd90c497c32f8460a8fad17fb292c27b8c0d22be241c4828c130372414c6058555018e17fc24080af180612345fe83f507e20294055802b027e05f478284eb1ac9414e52584852395304e27b8c0d22be27842488c031826305438685e5239e1bac3654c1393c206d45fc91890f361f7c29791b4981f155424081a307ea467a606cc13092e30344f0408980b60222606ca4b091e472a27bca4b0a36414c601921513c2))) (q (q (ReplayFast.packedGroup 6 0x2c76317864e958b492c64e4a4d853a00fc1dd83bd077e2042520c79d100d20461a68bdf10222faa3c6c1f719b62904526878d2472334a408c1e916391e363c68c9519a60b5c678804121a11e361498cd7199e06340ca80ff05d22b140a9817d19ce1e349258ccd048233bc35e88108f1b1e34349881082c311840b04c1784f61dec3a148118c9618bc25b8ce28f1b03844088cef23ee1af4666864b069a187c1cd827b0ee61e32408c453102216a42d6910a902315fc01a8811096e100c60b8ce2958b335c25e8ac519d5305e27684cd080a337a5f6c7050cda201c3ce83c8970f1c141e44ac5807e0eec1de83bf249633341a68ac5159b2e54563cb8103d22c02562c241158a1af46774ac587762b14566838b158d2b161dd8389072a30ca526c1f719b629046698a4d19c6338416782d1192a13046784a4d896e3254167923887570b741d54a41949a29041dd8ac5192a12f49334ac5877605d41d64a4d9482333c01f82ef07760ef466b924b199a0d3460b8c1d07162e52520ca41199e00fc177831707760ef45268cd7170e0b8460c8ce31836309c257837919d605dc5624b87852a00fc17783bb077a2fac5f68377170d306666b8ccf07760ef417082e3183630641a691f7199929365268ce319ee0e9492a82dd1a15495618b82e722fb010487bc0f1021d33de5268ce319c30eec6708ceb02f60e9a670c4bd192a01046704a4d896a12bc67886c119d52906667803f05de293419d8a41077a0eec60b924b172e086c6664a4d9a16010467b8ccf007e0bbc5268cf121a312d425d8ce319d603c487b4a4d9832338c2578ceb02ee293432982dd19ae2b041a68ccd24c230862b7864a95830eec1de8c17183a0e345604a4d87760ef43608cd7249629346664ab587760ef45f58bed06f22ad260cc04119de1bac371819501e218bc2558c1919d6145c67a8ccd18421b2c16e8ce182ea4342610c3bb077a194c16e8cd70d3e0d3460e4c198c5e03c4255804119de05dc27f811519c20b742268cd7183214fc3254c1987760ef45618c2106f23062685c317192a12dc26084bd19c633c4675862f1a161b04170864ea21749846664d0b862e0eec329925505c133de6678cf72216342c64a510b862e333c1dd804122fa33c425a84bb19c633ac0bb90d122160b8a8bec03f05de45f467184af19d611ac931c6bd24c6192a8bed1f7199a0eec1de862f0c961afc66b8a4d869a293267bd1f7199a00fc17783bb077a0cec5208c1704362e5a0fbc66903ee44d466d8ce322fa49a467882cb19ed49a60fb8669226a336c25a8ce2a4cf4954675517d8cd20eec1de8c0319c633dc66d42c987760ef431882c90515340e3a981f899ef12dc64a4299882e0ffa0fbc66904e607dc2c385850b0235e467b8d871b0a0b2c3188cab0966340c6c041f783ee0a626d7c0131aab008405b4c8b8b5a175a59cc019016d1f9e1c68b3883ef1f9c0fb8669191632dc8be8669196e0eec1de863105160b1c65480d5007e12bc65f864b0d7a330c12180db18f6013c205880a991700fc6aa820d01aa1f9c01b8669055e07743a7872900ea12dc06d8c8a9aab1f9c0fb8daf0cd233e425b8d549b5f19a465b8ca51b5e45f625a8cc49b5f0eec1de863105860a2a58ad24b007e083c1df80db04d6320c30c823f19251f9e0fb86691af232ac14c84b901aa09cc3f38033007e33dc6c382c31aa608340ee874f0e5201d406d8c8880eb013c09680748fcf0a4c15d8cf68c8f0efc30c826e83ef19a401f83bb077a43848be8c030c3e15bc14982c1058a36bc6bc8d871aa6357c93083d1041a346c11e81d90e8e1d3c3a6874b0e521f9c87e87ed191200bc0fb8d5f047a361c1df826f0c1a18649338d8483ef00fc027875307760ef406a807503ee2c54190833b172a0dec3234b15807e07041dd83bd172e2e7c0f982230ac907de01f83bf03ee0c8458a52678d3616b42ea4daf877a03bc87086691b5d49962b485a4a4c715bc2f6526187760efc11a4daf808236bc02084b5097643dc6d34daf9b5e12bc87b8dc28113118c04447ed877e49323e6c7ed0bad1cce39987cd24551c5e38b8428a49f077427d83dca48f05d405d523b8f621d02919c32906762e5a2f3c5670bcd48a6325856f0bcd45f61dd83bd01de0a42869c11d243a3446402812e9a1f16d48a14d0b896e130425e8ce319e233ac683c62f1a071af43254d0189fe129267fc033025a084c88d4cfd8ade193267dc7a70fed33de1dd83bd1b0e490c69b4cf587760efc2e080a30475332622485d6807f116401f4c998b5e10a2640c585054a07724d3c0c103091d7e4d38323135111661de83bf22f102262da913a807f00fc64c8089249d0a661df8268811302246858451226a332401b85870112342c01f8c9905320a4c25784bb1a0e340c68882dd0c5e33ec869924719fe077c3a787a7080a0f72044c03f193244d46648299052633d43af8cfd0b0e00dc0ef874f0f4e02243af8cfd08b200fc64c84451a0201040bb91328ebf116401f91c31931116622c846719f911662218cf5007e326489a8cc905320a4c2c3803703be1d3c3d3808987ba100c202840b19fe0224640416189fe44ea01fc03f1a2212fc9148d0a807f1d7c89a8cc900660a641498459007e342c25e8cfd1a0e0f94919874f0e5a14c4083403f88b21d7c89a8cc90066) (ReplayFast.packedGroup 6 0x32ae3818ca98aae293c3384ca5823a06c437e91c10aad328619e90f08823154c2aa8410993b11a48e1441180b610441fd446588ca470a64ac24b01aa09a2644c5510aaa31ee05185c1088130ce318828e984f1b042a54c1d803202ca60dc5510aaa10ec00890da983312142448a7497d729bc2478a7a97cb154c2a88a1a974b03bc08947ed8fda148c29b8a7e970303048fe4b1d8e1644c4562c0c10bf247c2526c5530aa2293254dc62f22e9293607884a694370f648ad4a198aa2155421cc5b50871232e02d83fa918f1e5c400867086e31a3c0a78370917f1bfc33c91f290f714bc31f8809149e19b2408c3a123011fb650d8a188ec71c348884755869608e23a1c05303f10e5e2c983968e5b16441fe46978d061442323c5b70bd5189e330857a8c4b16d421e45d58b8210fa2aec255228913f62a381450a9d10560a2851887db0d64147439987460a3a1cbc2fb04110d0e332921e83df00dc0ef418581d20a7413d81ef03bd000e001855d03b21d1c3ae87730309000e13b80030e3a1d340eb423b8596472a115c041022a088e01080ba844307740fd87550e9107c631784ff2321061613b82750ac6002c11541558776496a09ec0af0bdd02463c681f70776024409e8d37195600cc15180e11afa05540c281f11b0e08843a381dd0b02361435f86190c8e0eb40579228844300fc0cf83bf0ea61dcc13c85610c3e18a40fd8d79009a013c0298c891ae600e406d8415099a09bc252917f07f6461c6aa41f18b0a188c0ee827903df1dcc3a34185807e083467c8d5282ab1e340fb8d37007e0ef41778d5302aa06141a18d86830b492c68d8623097e36040bd84bf1b02161401f81c107760efc1d686c31b0a08fc2d687e1117e1d1c2b281ef15f505560fb8d37007e0bbc6a9924b1a3603843c682a300660dd40e083bb03d207c41cb8d870b0a188c25f81dd1b021d1c3a5817b0ee643f41d6827b0d261b0c1a882210436088c6c287110baa21ec11d88ca827b02443c681f7077604f465084bd098235140aa8d4c827b161c01b803f030a04f425e84bb095e331465b862f0c9e192c14982d10d261afc6528cc3041a08fc2d6845723b6077209ec18506ea00fc1dd83bd027a12dc26083991b86369c317864f0c960b441d286bf1ab636fc177823f172a2e5c54c8b9d06a206a43829202873305ec9298cf907760b9c1d3413d807e32fc929813d198a0e6410787ed18f50e6665d84b5196e161c01b803f03ba0e643a3855f0b12162c3d58caf082613341fc83ff08de006c25384f309fe32cc04983ec8733161c01b83cb007e070431182a5096a077465b87470aca16a42d7816119650e5e1de834385a20d0a179c1a9240508ee0d487092405061692583bb193a12f42608d271a5a05560bd8be4827b0a941518cc481231e340fb80911abe04f49258d18827b32a42608d6f096e3584317813d1ada00dc2c38d3305462c543a590fd047e16b492f86930c9504f6654813d096e12f42608d611ad2460c6b7413d877a0d1c1704107889a16ac2ed40e7807e07041dd83bf03e607c43a187110b52023c11d40918f1a07dc09e809103ee34dc14e803f07760ef41df924b1022346a048ccab006634dc14e82e105d20e5c1cc8d850b02090c58a87470e9e1d343a5875d0ee61cb487e82250f1e0c5c070803f07620d342d6815504f609d4113822b0d2e1a5431282f303d2093c12680910fca041c0c281a501cd0e660708033007e07041dd83bd077e47dc68d823d069a1f9c4638b95170235d40f880930ec645ba1cbccab077606340ca8693072e36148fb86bd1a3636040be823d069a055c54d439780660a742c08243162a1d1c3a6874b0eba1dcc3c790fd02aa08969258d1a82ab038401f83b1069a16b4113822b04f60e641cd82750baa093c12680910c4a189c384815505e6439209ec0370b0e293414982e9162a1d2c87e813d1942089460c84b7097a34f46a2862f17d6192a112c23d163904f601b858705262c543a590fd0e9a1e3c3a387730eba1d4460d813d047a2b1209ecac5069a04f411382250ac6002c13d413d869a45bc65983cb072e330c2d6813d0456002c13a43978776118c3f38ba30d7a114465f413d807e07cc17a82f3049a093c1a681c1076216b411587430122189c09e85d507320e6c38481a921c904f601f81e9069a04f427e83968fcf118c2da85ec89fb1bfc01f81f305ea093c1a6916f196607041dd83b10b5a1a7c34a822b0e8632fc3f280910c521e4465b84fd09fe2e9209ec3bb0fcd039e1a6878f072e06bc37f83c90f361e4c0c2874501ce024433c813c983700dc2c38293162a1d1c3b9875d01c2306411e834d04ea09ec2b18c1b044d041e14983bb0fce041a60dc03f03d20eec5804c19897a12dc01b858705262c543a590fd1832492c25e84b70b0e347c693862f0c961a4c35e8d2b24be16a42d581611a393066121924b1a56347c6838d26962b0efc0ee81df162a09a2526c3bd149a30641a18d2e983332842608d4d097a351415a8587006e00fc10681dd0e9643f458e823d0ca62fae34986bd1a922f7e2d6925e963b492c68a4a4d853a293456284b7098212f45f58587006e0eec5ef8b1d048616ac22681df0e9643f42ed8b8906f62e2a5f5d1f71a5a347c8c18d26963b371c58e8daa97bf2f7c67a92612416367a5efcd2d1a3e)) (q (ReplayFast.packedGroup 6 0x1e0c3bf87df0e621ffc404812f097e19b298cc8cf119a15ea98bd17716014c562c685a2a627125496c43b381de48fa0aec103035e0e3429e83b30f2e1e6c397873902b9344608d86591a214c4619684f6a61f0c44187812522894c369868314a5fb1be40d592fc87a307141e8530d83220dca985c1b110f54c2603c87290ef14c1e0a1839f04fe0dba982c1c9039a0c3a981c5bb1a894c06527866ea5fb0e4c97e52ff834a155c3ee87db0e5e1cdc0aec15d025d4bf629b864122e745cc2ab52fb8b1a16828adc60722b54be600b802501754bde1c98a9ca5eb053c1d652f3820a190c68852f18082043a977c3d907aa1372976c1cd07b218ec2bd485390a2214c2bd52eb91be23842bd52e982d202ea22bc32308ad4b9e2708346a5cb0a9c78852e38362040c8e08a20a5c3018c18a4673a19e138a337c6730da619ba96fc14509554b7606981a2a5b714b42978bcca5b3275424389d0a2e71f743ed88010fd219b436a91728247138c09184dca5af027411b51f3823647ca96ac64509ed2af655e86a2a5a34b44246848717854b4e969833b065e28c2969ca33066a2e2a968cbbd090a2eea605c1b110f618fc36a8c0aa59f150c8f14d119a2219b2966c27f21f54b2e0948314822b124408a52c9890a274a963c497091227528a3d1470aad4b163818b78a5871bf42978556a58306e48ba52bf8a6e0e3489b4123824612aa95ec27f102145060c8831498ef06ac1be914098e731dc2428c72a5770d940d152b98cb20ca433852b78d3e1a6c82552b5898613ba959c12906254ac601b81dc810b006c04252af8c7e19ca956c3a30d9548d601b9234a55700bc01b8e0c8e87162c3a1528381ee4a0a91ad23524a5204e09c88131f594aa62428b5ea54f0d6417346d98db248b20aec18302b94a961ac83aca54705ec1d752a1867a298294fc06104114a2e04b928aa53b05ec236529b88da02da94cc5cb0b9a316a94bc53f0d893136623848518994a560a78372a52701948a25291890e3132944c06125114a3e027927293f71c140d789fa9417282c2428a02a51b06bc463c8c70789134e03184d307fd4a0e1ad828e983b1cbc3c0880105ee04bc153866c973b003c60e4319a5062e7418c8bb6a517059c059410d80820432944c2ff04114a1e04b8167017548866fa84071e9127ee91089fb07894a161af8238a5070c741978b96a50303bc146527f82f602e289bd1b5226e496a876c67d21d904360ba810d24fb0084059527b81ea12b293cd2711e45115e32c8670889f115c79f844f1e71115e22684571e9949ce0189272a4ef105c02d872ca4eb122c5e7527380f245668ac87f6a4e311848a1526f8c820cbc811526d813202da115c177045549ae1258d44a4d3188c070827aa4cf2d3c1ca8a86a4c303846e34d1596262a0c1c68b0287a30f4468a41858c52061203ac21100e921ee37c887a99ff0abc67f522d835648b2605c6fd1815467e347919e90db06ac436510b8a46442a91cc0db22bd1d8e1dd8762934f0b5c91c41078afe041a212c3b9134d04ee09d8424a4bf1c0c40152538b0e494a8eac38923a9196e1c0865aa41f150490751e5835247928eec54123b91fd60e187f48fc306fc3f0525b8e160f0a92ac0c71f65432e2a890caa4a700dc1ee5229a452494c4a283791139494e1bd838d110948a6494895d0702222216cc04508ba44ca08ac48b16b1011e023817905b2045290fc51d23692ff63328bfca423107c2fe51f18b1a163c37b4c5d8c620b0c327455d8b26157217bc65905ed282650489f9091631724fbd1f113ed480e0a28514941312542438a08a3fb0abc1598df4a3e701cc192813087f7018c1fd506fa3e6102c204906ea3e739342028e44a3e3125424984871415472e02f81a293ff123424a848713fd460e24a8493091a280a8c0c1b90186068a802d075054a40128bac555018e068a8b0c1af025d21b6291855690d721ac436857aa2b7180c2bd513183561c2c9085121813208e288dc6df0dce1b125c8c5511721442e09c910aa22306ac0ae510b8356057a868c79d2389371e31182789b870aec1538cd09b57148453c4d97a2a2365a63fc3dd0fee00dc63f4da789122ef26cfc6310c99356e16e8d5a85b70b6c0214d7d89122a326bcc2d1069134d66bc8cd1056a34d26bcc2a3053e33626bac2550465306e2a98551094e004c86b445b88b6306a6b9c4b31b4935be1d186c89adb1afc2f44d6982ea27826b0c40321ad00f601e81e08eab1dcc0e2856504f616a43aa4d5b82ea04426aac7a521fa174a5d2c2c1174935463a987229a9303bc02081129a8b026411b4d3d8b6e10b2678c17519e134c66988297055234d2698cd51053a34c263ac52f18e934ce027911a9a5f0164696c039223134ae17d828a800b01140024d2784aa09a268fc5510aaa11748a84d1d8b8a11b268cc32d025e44841e24d1581d218a460b4d0b80420044087473b89162f4a36cc73b0db1202e027880a9a0f0a4c0884cf988e232da67bc77304ed309e0bc8551184d33c616783ae99d72c0c671c1b70e160f2489b91b499c31d4c0fd4cdf8aa61554684867f1b19333e35f8d6a999b16dc2f44cc38c6203bc165828e83df161c0f743ed8c620fb250cc45f143132fe2309150996f014c2c583ea873b01141ce4cb38aa615442539175003615a48b04caf8362) (ReplayFast.packedGroup 6 0x355c0d153b98e1606dc1e493b78f2e20049d94b2b8e1606d4595812ea76b16dc89053b38cae19c28b0c7972389430e08e86570e0a0f243cb872f0f9220048b0922b097219b27d0c26f01a2182c9d3847e982f0fc43c34c0f867647123e5c023087d01fe03f80c70bfe437c92a80af0156303c0f085550bfe4ecc386861907c21f2a607c5970b4901fe063925507aa17fc86f85550e1a06e41f883f30c32105c207841304ce46fc05780a5015644d48c491770f964ecc03f856f0ae6199c8668c0e80ff195489a83e9218644ec0d190cb0232126c3198c1700fe199c18192a926c63e842298c48a7671c343fe86f70d0644ea3e5c6eb012205dc0ba86ca80ff228445288a306ee01fa265c1d1049101fe45288af23de1f2c265407d89b2018c1ff400180fe000403e53b188064ebe92b906ea75b16d422053ab8c8613dc3228b7ca753072413253a7a1ea09928fdd1fb06291dc61dc85f90ee2094a9d2c1b313cd4e8e1eb83d30ae217a423648cf8c5e1292466c8cd119e00aa9d0c5670bd1016e043805500b612029cfc05b010d4dde19c89e6a69b167405e52cf958a47ba959c5670b41314e38386fd18a52b4e298851d15a52bce298851d15e501d6016807482ff14740bf517d82ee45f2949c5c52699483e34192cea39b199495951bf8b364a4a871c68b241d30a61d191cc982f0f5487141c5838a305a60fc3bf237d2cc630585ff04d50c9e5988c29064e0ce460f4c2998520c7c6204fa19f42083479e4c49a6ee4e849cf8c48a7430ce419e8a5ca04b1124812539f866e29da899c46122654e76859908909823b629cdcbc309122f229ccc98f093a264a976d2ed09c14e5e249848d090e31a29c3c3f117f90286050850b02a1493e2c38037249d4e169c38b0ea6d34e149b48e80a70b12d42608e7896d32da42479384984b026c23180ba8ff31fe49a24a61984a0c9453053959f2a38ec1078f2ea7273dfc711820f1e312cc65a08b5506462cc2512cb4116aa0cec512539184fe468a9c7c34309d5369e6d38bbea71b0b0c18a4b33944e2d0c1908b32a7172c0c50e833b16214e2674684c11f6d4aa69c48f25255237ca9c4d3892552083470153899c62083c7c552a9842608447794b69a5522da29c3c48916114e162448b588ff31fe4307538396f22d2c19d8a2c94d7299c5355337a66e316264cc09319314e06722937f9cc213046ec537d897e40ba7c6c213041e3e329bdc4bb1c494de61088ef4a6e34dc41a346f3a5f61bd437386f30dda07929bbca2716c20cec5a15375809e01447754eab9d4a3acc25a8eaa89f707bc27d9252a6830bac9a082e2a6e70bac9b8c2fb05d14dbe22284531ca94db62228fa88b2b16548a250419ce63d0c25f8f3e9cbb397426084b72081397681784b9204d390e7c5823f1ed1375e7218dd11bae12d46ef4e439c86130425b8e5c9c87392c25c8e42a6d733e473b5369896e3d6288ec20f22394d9e229926ea6cb139427542238026088a3dac7b508513cee79d8e7309723d0a9adc20f26b54c5637a86e70de61bb40f29314a6c738b4790820f1f0d25ce246849312e54d8661c833714c94d7e1a382bf2595180e301913b26614d762428c5e94a70c8c529511d809e44729adc04f26b109861309324a6b3160488e412d9cf604b4790511d805e44740ee5357847a41929aac051009e3e9a4fac63b13e94d4e0198dd0a6a316040ee534f85c21b04173534d8afe423a9a5ce09047e3792623cfc1047e3c6a564cac9159e2eac1be8c2c9743311c247849318712b26564838906f22e82564ca9f06ee2b22611c329184534461948d1093cf1c144f383c8a69303d425352918cae231a491c015004602ea398c73112453b1676984b51d8930ee9488c3b187d4a462499290a68f12244ac496388e2258a9a2c70907914d0e2c39234a66f122462a4731a66e0cec398534181de043a61dc4891875311e623848d187d183e384860ea67f10bc23e505f814e02b48665055a0aa11442239050a0ab417c2229054a67b0f541e98420a65f4cbc6394923924621c24f9c9b113e52fe631f852f17f129062458c3a93cf290433749b380a607ea40dc6f9103526c64d889b30702279a4d8c37b071a26c2918c63d0a3648c299dc16f037527d607d84aa93cb473c4ff89f493c7196419188c68ebf27943af833b0652278a4f2c9f1135a0c844f253398d3e0e6a99bc7310646215a491c95b0642248a533c49314cd2af629b8abc878b1c141e2533586f62b22999c63105194cc6063847ca65f123c2448c6a918f1c14463532d8186019a995c57f08a64a3a88fc02f223d4a36382928c942b06dc0d581b114294bbe061812500cd19ce9778672989b3134244848f188949be2bf9272938b0e1c93749c3812e02540d14115822a270c4e25329808a02ca4e1c48513854c9e24389c4851303dc1ad828880bf017c1fe53258b7608da991c09f03454c860b280baa63f003c00c80baa63b1744857531b890a253a976c12925da0c5297fc19306e5469e19491a682bb0cec0ae50eda1da21b28b9c6410e0645ca916c3d9245e265a8a3c537228e48b23e5c7cb0f354bce08e8657066a4bca8d3c6f9034a040c31f8d1094cf12245334c1da5c6060c08191a68fff0ca40d887030f060e0c3cb925a8f07046c32c8c1c8eff14c497f473190be0ca448842f785ee)))) (q (q (q (ReplayFast.packedGroup 6 0x188601f83bb0822357c0fb81751a6e0e9c17782cf1aa5176e89a8091077a0eec5ca84111abe44d466d803f0bb60b3c6a9820d1659176e1de83bb172a10442c4d2451abd104689a8cdb048608f46c291f71a35101e314809087cb3b6484484b7215104063cb880106761c0c9d940e38b5a176a043c08719da04046c180e300850406043916b19d9038e0438ced0202371416f8a9b198212dc6d44087810e101c6c1855507ca363c0718c91083a036c4fb43e58aa6155420793da81c7101c6c18d1f1b3211c420480870aaa038c2088c5e81c7101c6c1840907ca021c0718497101634342c985a3082310646da43e5880e360c2c0839d1b81021e043858107c9021e30684071b06347c6cc80e3010e1044648802f03b61d2c87e86191b8216ac6644411880e360c04385891a3e36642aa8411083a363c2388b508b13101c62a8d82810f101c6c180451ac218642038d830c1a347c6cc804501c6370422485ab0bae1fac3f787130f8616246488411083a036c6c7808708e2016465b8d0c8b13101c6c18d1f1b32038c2a98555041e343433f8d8f08e212640368a38880f038c2c385891922101c3e8860d0c421fdc91a87a5041e43f468686191b82322c2eb8d290b5210b23e8c6210b123244203858701c648d4107919d1a1918862a88555088611148a88d988b1318842aa8587006e038c2a885891b3232248a880891a52110c6e083dd0f421e9438990fd191612242aa92771b1e32dc6978d0c8b1318842aa92771ab6363a1f6c01927a50f9630c8dc083f343f46454101898212d474e8cc081c7038c67f8c91020207e46e08589048635ac3e88d9907ca360c22685530aaa11b41f681d1041e084c6868d5d0cfe0b446c7847117fd1626026804f0aba34321f6c3e51b061f446cc81f91b82113463f924f052633fc64882431ad60404071926f01aa04346d78cc105460fb46a341f98202094412587d11b3233fc6488c7f07ca360c2c382551a1a083c02784450fee1e843a981f90b121f9e30c85a082031f446cc8cff192231fc1f28d830b0e00dc1e581bf0aa61554694823f047a024c2d78dc11ad611143da87f708e21e843d48d8f0e5619fc6868d75009e4044939807b0e220a4c06a8101021a33023e8c0e3191234a411f87d10fce370267fc55519fe49dc6c74cff98fe0f946c1855119fe37040448d991ab7111423892530f421c4c3d58cb71a1a164c02c9145193209546944cff80720f942e2823f1a52322404c80db253531fe1f286211b05101e20185530aaa101c9ed8d8e8c431554202840b1b1e49dc64843e598aa01141f28d8f081e435a1f2c0e3073a37041218d6b07ca347c6cc858108e218846ad8cc0980f0b7408846219922014454d8da919fe35741688c0718ba0a8c6a343e587ca36d2071cdc501c634a411f823d1b8235ac310829305760a9466091131a8d18866948551011236642d780931b8a154c2aa86211a1a19fc6c7847118fe00e406d8059010e100c3da841d1b051ed622287b524a531fe2a880891b3211c42c281cf192210241ce8d83088a1ed463f46219a5215440448d990b5e0f3c6e286210b0a06fc6ba90111b06001420e8c91005e07743a385650b12459a808c5530aaa11149278403080a102c6c788cb192135d61078c911a9318643aac0db04e1038e6e28d490576038c6448d99079e18842c28099202248e46a393eb0ee61d5413d858922ce0d2c6ba8d0ca7d7161415d80330e8e07749f58d0d1b6a4fb620c85fca7d7083c19f8c90a4732f9425c8da8a2cf154c2aa858b1b1e103c1fc50119b8a35242608d829d3b29346d44d499b8a16146a48cc11d3a16dc30c85eb088616dc04c8175085a11a491c89e11a1a360c64880d5009e083c20592729d3b35246608c89013201040ba80bb08da49046da4d498dd21b846b586c9048637042db8ccf8c3217a23e8c23f047a333c6e040e381c603843e846218c4618843e8cd4717ca36a23e3c7c71d4212d474e47c7898212dc80846d39852050c6a4817c8da31b4c368849d099213e43e887c68c130efc30486f6847706ac8b3414d847643ea0a4c14d0291480e343857b086e145a316c62d0c5e480a9f4c14f0d1e0dba9f3c5770c9505260a4802aa7cb10cc29f85e308d91f2e3e5857aa7c711ec23e86ed033213929f0c6830a31241e23d847d0dce241a8efc0af13ed1a2e0a791de8d0f1a1c345857aa7bf17fc86f53dd818e1202024c04921ad4f6e2c883f8a7b309548df53d78f821eba313c65d0c4d1ede3df87b6a7ab006c08753d38022020a314c0410c514f4604d80b6a79f05dc4f053cd81b643ba9e4c0590ab933de04a809b21bd1f1603c872b0f8931562019256984b11a405c462982ea30920ebc62904f1000e10682ef03ae000c3a3856319ed27964f291cf091631523adc75b100d32860d6806d1941175605185d487fb01941fe50b9802a008c05b420ba172082a74dd3c905760a9474d43fd8b360ff29e5c66109c5414e1b09052a79339cc1538f0ea78f159c2d253c58c6a0a2a96ac63f25a94f0e31b86330ded4f0632e86f70c6e139273ec4bb098239f29dfc2cd00854ef63e087a48c5718b431586f6a7770b448b6415f834e0e540af51038d0a0dca1e3c38b078d3566084810b019106ce0d98377078d30260609102980f154c2a88555180e12746044d579ab2) (ReplayFast.packedGroup 6 0xa8c15a900281cf3aec14e8ea0808f0a4c9d540338a56204a001c1551b6606146db810719ce000c6b2924b1a4608fc2c0804703360eec0cf818d032a0ef422a80e702ea32ec01983a90d26038c3f8875103be0c641a08d5681cf011c1dd8003074e3592001c00301ca06340ca837503c632ec0fa80e702ae07ca0facb3702f9039e02380e7156a00fc1df8aaf03d22a120f8c4891571039e07381e319760ad414f8ce705923502073c1e31976011c1dd83bd077e36ec15c810719ce00cc2c281f1162a1d1c3a881851b6e1a6c25c8bf512122fc45f18da30cd235040708623069a039a0f8c3750006039437586e30d921ddc36341e3808e000c07281f103c6339a0f8c00301ca07c40f9cb371b6507c600180e503e20eec02383bd1806350414e86eb032a146c0fa81f30d3e32746db41f5800603941ba86eb0dc6327436541f38a361944317851d0a2a30420f8c3bb008e0ef46018d41053a0dd437586e31b7607c46d986c90d3a2fd45fd8377172507c60f88da301e2011c91f40e781ce348a0f8cdbb0776011c1de8c031a820a741ba800301ca1bac37184b11b6611946db86c70d36090c5c94047808e35043348da302aa36cc0f98cbb059607c20f9c1551b66011c6a086690966368a0f8c4b11b750616001839d01c905560018b3701c9011e0238cda820f000c8b580e4808f041c0238d6502aa00fc1dd83bd077e0d345664155848608f413a8db6808f00fc0cd819f031a06540238ce702aa0b3c6ab82ef041a06146db8277047e041a0c2c04719ce055416e8dbb0b0a0a4c00180e5007e05d40028c250806035406d911d1919055600180e51976011c6738033052606140f882d11b761f842c2874702aa492c691800301ca011401f84bf0b5a36cc0bd8467226602ec6ca808f079e07d20f8cce7007e066c0cf818d032a0ef46ab82ef0c5106169258d23008e339c00180e5047e0552023c19b033e06340ca83bd059a011a0aac39d1b6d011e1f38d56800744d41ed81550006024416e81f280070b4c67381f11a82359414e80471b6e055401b858707b600fc0cd819f031a06541df809104a2348c1a6823d030a000c6d18d570c5e0b5c32842d399ce07c46a08d65053a055401b8587008e36dc1ed803f0336067c0c68195077e1a4c0488251162a348c3a6834d047a1e3c0c280030736368c6ab815301e20b5c85b415582aa36ea13ad1f71a45055667380471b6e09d46b28155097636ca13ac0471b6e0efc1288d2303e2350401b823d0fae0d343a3875d22de3654664808883e70eec92241f18cd2368c0f884b51b7507c63348da30776330c0f940478776011c6dd81f11a8219a46618da303e712dc65d41f1808e36ec9258d2303e21d8438e81f319ce09d4150c293008509d616d8d65069a00fc0cd819f031a065402182df05aa32ec6ab80e105de09d20f9c1f10eba1d1c9258d230afe00dc11f81f303bd07c666d924b1a4615fc1ed81cf006e08fc04881f303be1d343c781f102a605d40bb8d651b660d3499c41f1a496348c11f857f006e07cc0ef874b21fa0f6c0e78091008e36ec5ef823f0d260a846b2834d0d3e06148b78db31b4607c46ca42a187760eaa0f9c3db039e02440238dbb0336067c0c68195052e269c6ab4047808e041e9258d22808f041c6b2804719ce00dc2608cbb097636cc25a8da301e219a46a082a10c4615fc1e5803f038216b411f81df0e8e1d743b9856503e6371c005822903da09de1de8afe83e700fc0cd819f031a06541778d57059e48fa083c04719ce00dc2608cbb097636cc25a8da301e219a46a082a10c4618f42bf85c5079600fc0e086eb07761b8c1df83750d36090c88b86c70e8e1d2c3b990fd020e365467a8d230b5a0d3413b856503e62fa2023c4b51b4619a46a084c1197603c425d8db30c7a171401f819b0dd6067c371818d032a011c3638d65249648fc0bb8d2305a60d346ab82ef15810a8615282a119da339a0fac7730382188c07085650e2207d46e34ced808e359266dd13519cd332625a84bb1b4613fc6d94cc18aa647fa648c6350521322612d914498ff136c2004c5f86b60a4260cc1b902f92fae60c8bea98ab06441b74c518dfe04e429582f2986f197c189831505060d225ffd3a10b412f9e64b8dc319e52e8e31e86c8813b08cc04e9322972b0ce48e242778c460d3413b4b7f8a021292598ce5d1d552cb60f48802958f27d41a14ab18ad21682540c94b129200aa432c86510c600aa0ebc66509d903a607481d690172cc49ee47d1835e430a3dac5730bd91cd639a8bcd06f62e8a39ac38b06ee30da310c1cf1d36402c1518ec68bb70ce4950459f95020cdc628458988e21ed2208c56b0b41101e2b685a08763159c2cf435183964ea2112cbfd237e47320fbc281061907662c8840f0b4903960ec80e50bb644d41dd81f70122492c69b8d1b069a16220ecc5db226a336c3758195077a0efc2088d5f012205d492586211a3608fc10d8d851562101c0aa8d810a2e148c5f340e58526176c89a8cdb007e0ec41de83bf03ee34dc1128b7f172e024492580ff1a360d341a8824d1abe0b3c16e81751aa6361c54c820d0b0a188c0d481d902b21d1c39a87730e3e039413c4629841a2bfa112c1f71a6e44d401f82ef1aa608946af82cf012108962ed834d0449176e89a80910bb600fc1dd83bf158e)) (q (ReplayFast.packedGroup 6 0x20cc09d87f1026a1a5c28d8845047619e2422c13b0fe2064c1ec90cb12b222341ea83d7090a11f444848418922121441c45f3835e4d1211dc70506f20bca09dc8330be604ec46c870307a60f5c42089710bca27144c1848b107e02bc23688970a3604dc11d48419082124441f484187aa49542428982827717cc42086790a3a46d43ec87cf10e204ec4e2884490e3147441983d507b205fc4b7834312ca245a422c83302fe259a420c5f30bca0f4c1eb88410a8a11b2420c51d106605fc38189c50cfa0ed41ea83d91136204c44888930686220c4b2810710fe17e43a287d9101206c442645f390660f541eb83d9125621142f9899302fe14744c7834312422104438810711f217e49f1898490e30c8c89b837711b921061ea83d902fe263c1a189210cb219f428e83b521da1d1444c87d9101206d405788408be721142f984891306252c47045f39066125c438894b128617cc2fa88f502fe14740838967923625961918ce2928724ac24b88710912252c1da883302fe246c32c90ed015e2242438c83307aa0f5c1ec817f107a12249f18838908b21c44228975092e20da422c83307aa0f5c1ec8485108a123c4c9817f27c6263a470c497107d226e8d9867890e3252c4228485091225d2422c985091e25aa419c845106625e41ea887124aa12144c44845908a20cc2488978906720cc438c999092e2114244894b131120ce1eb83d910661a2c4ac8943133a1bf44388541113606ac1c08137228d21c64198959133a1bf41ec83d70d16250c1e9874d113606ac1c08d1d157920ce33c8833133a21c44ca851d07a60f5c4708d1d12cd20ce4198871932a25942a288711135258e238896290e3147443891b50cf121c609c81ab0a3a1f6c39b887102b525962a580af12c9259e37e838b236a43cc7d64965938a2624245884492c70f4c1ea8ecb096a3af2438c10310e1253e1ea83d707b23b342388ec890d713040bb8ecc90af0f541ec8657129d15ae2ba85710ad60f541ec86570cb221ac1a1885692bf0cc419e84f692b727144c64955a1a2201a48dc3d507b2246c1a1898092a30f541ec811d02361b424a7c6590da1204e1ea83d90cae19644094913981e19e2488c38d18a123be39b879523dd23b60cb86f6919b0a4c327477787a60f644668777096612f483f48cd87a60f647618ed1095e3b5a454c5872561222e0a1836a84a309448144861805e16043e681da889b16ac22685d68af30f4c1ea906f0af120d613f830f061a1b9462a4579a67a23b44898579226a4cf42b585a30c32222c4548029003e00942b8801710c201b441a8267119a23bc11b81e91ee63bbc11f8fb091db23b4445c3d71ca60f54726933d0ad6222a476d33d07aa0f641a18965236e23b433c88610fa2259a476c8a90ad60f541eb82131e963d14445c5a3138a258a42fc58703b501ee8ac807a8fcb13d421547e18b1626ca39fc3d307b21c7e8d8908b1db612dc85546d1924e0d0c4c846798fc2041c47683b90052007c01280171296253c98d80c1150228d433c80af111606ac36889510fca1cfc42f46d18cf21c7c3ec86d08cf319e44af801f002e00a401287e112964c6c540895912aa148c4ad46d190be047400f8017005200943f0894b26362a0451a867912be25644aa86d10aad1c7e00f8017005200943f0894b26362a0451a810711da253c06083b912221c7a51ac67912be25644aa87e10272256e057888a92b314fc34b494b87aa0f5c9984911823a217a419c5e512211fc61eb83d927c11f864198497091625644e2894e8cf3252c3f089590cf2222c4e2894f09161fc24a5c94b0fc225644e2931a8fc3256c1ea83d709121f824adc497106524461e983d708d91fc605788328fcb0f541ec83431222046c42f4679946a256c37c87f1020e23b41dc83d707b206ac29b85570fb21f7c3f292370cf128d608388ed07aa0f5c2f885f908f6253a4e2c3d507ae1baa3f0d331129d041e241894f0fc2099c9a340e7820e039a4d3c30104111cfe39f92048d47172c351492b8e061c1c4cc4909931a12144be48bb91760f4c1ec918f10ea01b472c481391060d0c449469787ae0f6434b47f187aa0f6432c865712220d0c4a847e18906253c24588328faf009400b80b28f1f15043a644838c16120a33cc92b0cf21a2c4aa448387aa0f5c06884828ec306440c4817c8d9f1d843678f608eef0f4c1ec90a7210e12dc76b4761847a090c7f9474d828a2fca292c5390a4a265a375c5ff08f51b8e408868505961b2208bcc33103203dc08b413f827e04240be4669a54e0baa328cb0316262c444e28afc8c530dec5fc46218dee14240aa45b38d6e1aac37b45b1a77a1262282d2bf1511119654592bf16c510fe13f834884770df411d41e39d36078a1e7c5b10b661bda098c11b065204c21d5c9c325b90cd619a8b1e87531994976439b9db639ec1528e9e868b0c1495d431985ae0d2216fd27513b10b5622984491e710b4e0f980fb09c10b3631784aa859319941a2429f9db213048594277846e08cc2df836e84eb118c687425188a641120fac62304f501c606393de80df07d403789bb00e6268a037c07100de28720facb0513a201b451a41f38cca4b2a0f1c6211e85067e27f89f483370fc49ee418d8b7a141421f41858146170411b4155a78612aa083c2a5056e0aec74c40e781ce) (ReplayFast.packedGroup 6 0xf5e00b80ab02810f56635848918e50f4e2c3840b22390ca61b7836b0b7e351217bc25504d502d60bb809b016908ee24b848f13a508de0e681cb0d1e0dca0d3c4f117f905fe78e84711e3d04ee7909045047e3f1a089c51b19c5041e9a58e30817f1c842134029871646f2012c6bd0bd9007e37e8556802f20cc00f81a707b20f5c083868b004a007c0d888330e06005c409813b1951005e08380bf185209cc34283d907ae1a2c00f81b1106605fc00b9307046e247c3cd851d0fbe202200bc5750052005c1ea83d90c9e044c146938f0e7d08de00f8913106505fe0d887030cb2046c17b4107804a007c0d888330e0602fc11d810707aa0f64497888702fe25642a2893b0a3a20243ee872f10021fec09780ff020a1ddc47f84eb074a130c3b0852509ca196436e86e5174619b20d3c33b0cf105fe00f81070236047429240259066007c33c833b10661c0c00f83d507b228843ee880125c604cc08c80690af213ac27286550ce1007e4198703004a007c05f80af109a28843ee88010356256409d8029002e043c2b583d307aa0f643358671236213ac1a18730804b041c42d80bf0fae00942b89177046e120c413848b10d104ee28e8531112d01ee018807a803f08ec014801f004a005c43240bf89ea069c25b80bf02fe04ec20885750c96041c014801707aa0f5c1ec854b0d161b244998471021e3b2a0d3c0bf02fe04ec20885750c96041c1ea83d707b2424c238854b0d1624cc4e293310d2d02fe09d88330c7e227c1ec83d7020e251c3458997027213d426084b50052005c05f810f129d02fe44f83d507ae19f44c6899109064cc423e88fd109202fc1dc81a710ea2544399417f827613d42ba864b00520f4c00b83d906521324257817e899300a400b83d9215a12f40878ed4865300a400b83d9097612d4260810f1da504ee11d83290a4e13243a684110aea192c41983d507ae0f64297909b215a11c409d89c526624f8c9cc8497274620da09dc13b093a260a293c97d015e21249d1848b12b513261948107106618fc29e8946865313d4419851b0a4e18fc25a84c110ea215c1ea83d90362254440487dd0e5e1f2409784c906521b42293c4110aea192c41983d507ae0f6429390ab212611c427584c327c604ea293c53b09ea10442ba864b106612dc2a48629093a149a2a4c3d508e205dc765453b8476041c1eb83d90a9113d611d810707ae0f6429d84f50a9213d4208883307a60f541ec86d30c7e265c2fa906d08e226344a589c51092125c4cd45f58c7e146c25c85f48da715d432583d307b242141eb83d522f618a424e88330a4f149c4e2813a8a4f20cc293813b931a246c09d88688a4f0f541eb83d912964f8c293883c8c530f541eb83d91306252c4e293e3107e149e24b939889eb14ec20885750c9608ec1e983d507ae0f643a685270a7a42348bd908509ea25c44c189c5274514f62ba864b047620cc31f897d245a02bc424851d117514ee20885750c9620cc1e983d507ae0f6431486d30a4e14f431f889f245a14a48409071093a11c429d89908a7b0f4c1ec908d210a13d444b853d2459149e2ba864b020e20cc1e98947127618fc293908c8da715d4325810710660f4c1ea83d707b21a2c4838947126618fc8bd46298aea192c419802907a6005c1ec8629210a18fc44f810f10ea040c76046298aea192c08383d307aa0f5c1ec862922f6152c34589330d93252c4e28697905e125c49f467d87aa0f5c1ec84c327c6246c4c68891234e21a2314c4110aea192c08388330052005c1ea83d707b218fc25c89470d16265c24e899127c626340878962882315d4325810710660f4c1eb83d9082241dc83e863f096212e44a3868b132e17d624e899107aa0f641a1892710ea1a5c0d88951065247022a4c5410d1624ba208c5750c960f5c208854907b2427c25786290be904ee32c813a882315242ba864b097610442fa45498052005c1eb83d90a9212d4260810f1d9915262ba864b0052005c1eb83d9213e12dc0878ece88230f5c1ec84b510d508ee2a4823b0aea192c20889c50886041c41983d307ae0f64364868b0a8e24242fa863f088a42322a4c411138a110c08383d707b219f4364868b0a9245dc42080250ae2099c11b46c9890a24ca33ec4110e1a2714221810709221214499883925f20e8c0a181b90da61b8c60c4629896e05dc76745f587a60f5c1ec9079213a12d485243b58cb20c8c336423b888608ec29c83b5113d14961ea83d9126e0d0c48644158dca1b220bfc10f175104ee194930a820f20cc08386790cf606dc3144107913604ec41983d507b2227c0838343132210544be817f0f1e265a20ac13b07aa0f6408383431322226c44f8833076a10544cb91a5093a1f4c3e4922b10e9105609d8414876b146c3a68524820f17d409d889b113e19f44198857076a0f541eb87030fe2265c28e86970fb21d142f8810708f62632083c5f911fa041c1bb88e48fe304ec44d87f1113d17d609d889b113e17d43f8c74d0a8225f420ac415090a263220ac13b1136227c1eb83d9082a1b9c1ea847a8beb04ec4cb89271136227c33e883310ae0ed4381851d0d2e1f643f187450bea1e74083832324b517d62fa88fc8d2f20240d888748cfb0f5c1ec86750cfa10544cb45f58bf217d44c689c5133514ee9f1898c847714ec29e897c8277))) (q (q (ReplayFast.packedGroup 6 0x92424a8491038e3bec0a98407026e15dc00a85450bca1b347ea90e91f9e2334927424d88ba103c23d4083880e07340e5815323462314126882d0492007400a88a3010621640368604849b04dc05781cd0396054c8d1824d127a24b41248573118a17ac2e68678849b07340e5815323460ee409b4249826e07340e58153234615ac17a80af04920ddc12683b980fe0d4a124c56b026e02bc0a98249129201fc1bec48512990d4e498848512590bd61a982f511a10d4e09b81530ad6123c24288db00fe234a17ac56b053302bc09b4253818e437a126c93d091e24b2124c957091e25220afd1ef2292094a09bc249026e07340e58153234615244644137849221e40d581cd0396054c8d188c5026e057c0e4856b049a3de41a98879018a23248f7879b0f261e443b58c0911a6031c203807108460a6446b918712450a66291913c849b232445091ef049a1e6a124c15f0046005414c8249047e02cc0e681cb02a6468c20386190cf1092614c81cd0396054c8d180c504362214491824923de24a2124c1cd0396054c8d1879b0f2a1ce43b3910b049224e42e286830a7e1b2c3868be1127a12244984299839a072c0a991a3018a086c44283891251057e0af81cd0396054c8d180c50496072446488a104d209ac2a48f6b23de17d40f487931c16230c3b581f317020a6492a88d282bf07340e581532346057c49485490772072c0e681532346093c451415f82be0df41dc80c5049609ac12788a523de0d5c3c988b10ed62e0445691571245093e0e586a282bf0ee40628697039a072c0a991a3018a15b4444854923de1e4c3b58877170217d44478e0b24aa105c2d241538cf614bc127867b02a60314125815f05ea120c2e885251259120e0af853b039a071c01181c9002a120c3da8f3320023e6483481772172441c75c80d51c7a0a8c1e990db20ad120e12782f51252057c29d867b0ae6120c66790688907150449c81b7117d0bd60af853b02a603142b981cb04360bd46678fd885eb0314125826902a614ec062821b0cf6174406d80af0af217d4455415f849e14ec33d8153018a008c00a815f110a086c05980db0af217d443b415f849e14ec33d8153018a072c3358929043604dc8fc8fd70f161e243c287390ede20340af84831062255c32c82f48cd714ec8ca4659802a44cc03842f597022532127c53b0cf607340e5823706d619ac0a1824f05ea2474628888085eb07340e5836b028608dc33d86590a6e0bd232cc1cd03960dac0a18153018a093c33d86ff026a0db433a853b038e0724179865910ee07a433e4659a3ea06bc42543b98046005405942f58a422252127c1cb0cd6243c29d8153038e07241278659018a07a4452424f839a072c1b581431246222433d823712a614ac335890f026a0db433a853b018a0ee40e4846b1ffe3f5c7cb82f5049e1bf436c453b8cf6054c0e681cb07160e5429d888b111119ee0a981cd0396257433d837707122514445889c8cf719ec4238153018a072c45c86a103d22494335894504361a8e2fa80db1c151a860a981c70ae607240e58ee71ed608fc6678f988cf73254062465b836e06c442e456b818a092c134415382a615ac062824b0aee07342b981c90ada232447188a110f2231437f837b23de1e5c3c9872f0ed6101c13486a11812234c92a865b03e60fc4461931923e6214a32dc01d039215b41ff8299015e37e43da88d1081e19ec32d4299803a15b414c46a18ed603140e6801d039215b40e581e9118607cc35085f51702382c469829924a91a860e681c9018a07a446181f311aa15dc2b9856d049e48dc32b92ea8cb7071c0e4920c82a715ac0a992290cb6238a33dc4531f1d196e0e681c71192231437f91e50cf604dc29b879b0f261e5439c87850fd2444432d86a101fe0a9c31e82e91181093606283b9039a07240f4824d118607cc46a8c0d10a11a5e125826a8ad7238c0e681cb06d6050c43c856b071a23222b5c1cd03960dac0a182370ad6232233ecf6b047e3b9a33cc0c5038e07240e58f991e663f6406d821b1c7a083c451466b839a07240e5836d06d61b948a046599ed63b9c11f8f988c7f07a492f4629810618160e381cb1c16379c11f86191c7917d60e381c903963dac1078efa8bdb15dc2b9856d10a515e606281cb06fe086c705441184223bba080c1f309d5031620880c50af2040424588288af3132413388ad091222ca22bc0d504e1040626488ac818b1044062810104ce20c44218339238a1e5c400870b039a07249d9883b08ae07cc41541018392072c20880c50c0209940cc84c9020115d688183a68203122c4a681cd039215d40f9830d12fe0c5c8e289870202219a2bac94d1232219c3ea87970e5e01b40988986818b03141384351815e0eb2062c411018a1bcc1a845718a62147444a456b90f2314446b45498a9221e41bc88c48a930ddc1c488848a7b07cc276453b919225741bf89288a4f15b42d144f58ada1692264c0d10c160d42208c26b002e13d44788411117a23ac2bb85730ada248c85c81b7090a23cc038807f0f9623ec11b85d10a66132447444f5882223ac477852510fa104427a88bc8a4b02bc13444f5a21623dc11b88e90a6231da208c8bd11d60ddc1c5838311d223ec20888e6899319ec8fa44838df61a8a11bc14f046d10460e681cb0742468a1ecc60504c9) (ReplayFast.packedGroup 6 0xb2e05789c682332dcc5158319168e06dc38580ff0c7a344459a833b0cd619b432a86750e5e1df40978119062209cc1658b27057a0e0c5854675a2c22d1a335c955168d196e18086668cb3033c015463783fe47ea313c54516b61244242848f138e18165b2807f16e117ee2988ce28bdb0cb489b45cfa37e11fc1fe457da4760faa2bdc02d114915b62b685930b22019c015457188720542295c0972641117e91792710d15005e00b92028873005c34343d1802e189a0a4c01702910c9600b914c8283005c0a0427b802e3562122c01723c108de00b934c83db005c82f41eb802e456a0e9c0172449071e00b912e837b005c8b841a9802e17ea05ec0170179069600b90cc826f005c867402b802e00aa08fc0170af501ae22f8438805b03141258269005a00342bb85730ada01ac1928852811b10bc129406b801a009c016808306ea0314125856d04d6232409b88790de606a41e087970f261e043b5811f18122354469819b0b4900b600681c9039a230c0f988d5018a092c2f688df080e09a4006833d026e21e446481a52185009e00681cd018a07a4461824b0ada2144013930f0caa020c00688df06ea0ee44644027801a07240e680c503d2230c0f988d510a2020c1ba83171192237c0d79290801b15ac0068349018a092c04181cd039609ac09b8619074e0ebc11b808d220618dc09a8605123a220400ac523226100360418375018a092c0e681c7004615b40e580150526003413582690c1a04dc06a806b059e0b440e981e90176009c12284431dee39ac784876501c21dac6e385a517021de420187c30931009e062821b03a607ac0f481ed010601ac16882cf062e092c1358269026e00341ba81cd039200b40de81f30cb6009c11b8929126a4a444a040278046005405d8577004e071c25684eb0ae23d6c7af8467236106f6041890b07422492016c023002a02ec062824b04d2036c10e808305a20b3c33c82930d260eb411b827b07a207340e381bd1e2a3d9473f80e11b8e1c746f9802d0e350f46062821b043e020c16782930aee073401381c70b9e19642958e6d07a215f473c465981060b441498577039a009c0e38f1707a23d642bec675095914ae0e681c70d320714789846709823c3a0e2c0e10c46071213dc81d1046244441241d3810601ac16882cf062e0314125826904d604dc306800d0cf20a4c0e681c7004607240e58015042a3b847718ef31cd23bd43ac821f04360384311857d0fbe09ec05d8775088643f42e984bf142a007a035c00d0cf203140e381c9039601ac7728ee1043619ac31b8605066e2152035c0c5049609a413581370cf2020c0f4806b074208dc046863711022494488891c811b031412581cd039215b40e5865880d703140f4824b001a19e40418375039a15b4035930f0caa074c046821b10b224a41dc8940811b071c0e58ef9042202320e9c0c504964932035c0c5038e072c31b890b10aa086c19b8ef8801b0314125826903aa19e414980c50496020c0e680230392072c00a80db0cf60b3c168826b026e02ec00681d31c3e399c7018e191bba01ac31181ed03d2087c10d80e103e6207c0e241d3839608fc6e68e1b098212fc70684671c2d01ae0628577039a009c0e481cb1c3e399c7018e191bba188c0f6821f043603840e283d11042396c11b84ac801b110c04182d1059e07540e98293018a07340de81c90ada083c33e821b043a08fc2958fb71ef63a3403580730c4603847d8827b0ef216943d3800d082610643fb83cd1f3519f622181cd039215b40e58e831eee3d9c0708f730b4a0d1c201841905da3db46e38cfb0ef119ee0e381c903964aa411f867b041e084c721467b8392072c704820d1bed19e6062824b24a119d60e481cd0c0514ae041837510b2212c42e83a1046e06a4439886f0a5622fa335c0c5049607340e4856d03960c3498781910dca0dcc4a0833d10b11966186930f03221b941b94605818a071c0e481cb03d20c7c3024637818a071c0e481cb121e21740f483250c0918a63df84988c0b390c772460383e60d1a0cac19511d904de09b84f48beb27fc4f245cd806e217a2cbc59718fd15e631b8b7e8a9303dc62f41f7824207da2a0c70b18a514ee1d093908a4b026482940c9802e092c06280c8863b0c743c144838c064f721dcc33b25190df6201931286a71c0c60e42f58df24aba14cc1a51035093e19089fa849308fc70a41538dca0c5209bc153026e020c1ba824f049247bc3cb8801015e1ed417a808306ea465414c845108aa4954207908885eb06dc385808306ea07340e489771892278c9d9891503e625b2124c249015e2522124c08308861ed40bd8249263a2572127c41324aa093c057837d1291093e0418375232a02bc1278299890a14cc4c5424f8a5e25ea124c95d0a6625220a9c8c9026e020c1ba91ef0f361f7c0db92c311c504de06281370ad601fc0a9821b11a6121405788d082a715ac0e68c2900fe02bc1a94137818a092c134808306ea031403f813711924b3c4694137810601fc1d2813703a201fc0418375018a054c4a68b81238e1db20a9c08306ea472209bc08306ea031448092cf1205020e062801d002a0924041840705ea086c09b824f0bea18a209bc3b9026e0a644144137877222ac2428829080e04dc0a9807f11590ee624888ab018a020c17a821b0396)) (q (ReplayFast.packedGroup 6 0x19ac0bcc6f91536364a035c7ab0e2615541d992770da2012c04385530aa209cc50d85291b1601ac313867919f205e49e48d048d17130414a46798aa615443138c990cf211c43454009885200241f5417982f2348237cc04b010e15442aa8dc900d63682377cdbd15363692374c33b27711b4614a83b30aa6155420184051196462c6c6467d941a31ac2458a04852b0a5433e46bd8072036c34bc8a7016d1a1e2b485a28cfb462c6bf466b8096021c2a88555197d0ece8c583b2893706c432b8caa8767126c1d982951afd0ece1d98c8f226a33a407f83db08420fa466f820f0d0e493a24dd13519d2323c02580870aaa19ac3a7867d13ee126c07f88a903de083c68486191b7208fc6938d248cfb44d46748c8f01fe012c04380d5054235fc1e9867c8d0f15442aa8443088a365a335d13519d2323c1d987290cd6083c33ec5fd1a1119ae33e8d8d00a200bc07f804b010e155403c80d5239e493c24dc2a11afd0ece201867d0d2e3632188c4210b221682150c46707c10a7600c93ce853700bc1078d32852b012c59b80868343467418a419d8ad2193a0bccbe51a2d03fe0bc819d277e462c07f82930096021c6a181a1076632f20d0c1a11b7a0aec674419d833a06860bc80ff18ba462c6a1419d854203fc149804b010e06746798d4f1ae20ad41d98cc6833b154c0ce84eb1acd06760ce82a1056e1ba415b82b9192e03fc66880ef05261da20cec2a1033a33946d882b71ac5067624d8a9b149a19aa0cbcbe51a9d063e010823882f30a540cb81a1033a063c14d40ff852603fc14e918b008633a207fc273052605e407f80431a6903fe14a81a1033a063c0cb80ff0537462c6ab40ff82f24efc07f827300960c44043417984e60a540258087053605e465393bf06234eec34341798096021c0bc8d068537462c6b3429585420a548c586bc852b0a6c18b82930096021c0ce86ef052a0ecc188429b8df20a6c0778293009648fc043429b85361b446a746f98df233cc1598c968df30abc1588cc68dd312d466e46e388d61b0c9034295862e012c04390e1184e34c4668829519b11b863b980e88db318645ff46d3a26a325a368c2b119a10a6e14d829719e51b262c884008d7b33a41578cbc8d2f1024647468b9436362a33ec5530aaa4f6a335c5510aa61a1c50d868b1971189e2a985511a76286c6c945298aa615446a58a1b1b59129e3138ae088b713ac210404b88b61af4335851b0dd21b842a984a70d96012c25985290cfa139e20c84e68cfb301c65e46799a7611c469c45298cf2012e37486bd0dc2146c25386cb08b62a6c335804b1af612f4294404b88b62a6c35e866b00961ba4370851b094e1b2c294cc071971012e22d866b0a522a6c0258d7308ba01146c990d708e210346c544a78d7a012c2f2866b0a5215442448af288b71af428d86e90dc2154c2a885550d8a1a5c9d6845b0042129c33e8db1095e362233ec4b10cf91af6335851d0aa214c42978af68d2f19ac34b852908e21b2428e85310aa2121c56e45298d7a14a436846979b4212c434b46d18aa215542988aee8d931b2425884af1b2236f42068d888d2f364c52686968d931b2425d8697149a36946c5840d1af51b266d88cb31b211af62a885550a3a2bba34bc4bf0d9232f2335c66b0d2e2a6c8c58d7319791a5e34b866b0d9212fc25984bd1b621af46c446c9998e12c425d8cb9195a1af620c8c1a8d2f19ac6de84bf197919ae0ba866a8cfb12ec6bd4319835e0c62335c66b009602bc28e85510aaa19f42458c748cfb14bc507466b832e146c025818f02fa1ba437086cb08d219ac33cd18b0d9119ae526855309d63692025c67d0a36063c0cb804b0da61af433c404b8aa219ac36c86970dc6012c02186d10aa615445268be5119e2f9a025c51b0dd21b84025839d0d8a2a6c8e18ce50966325a371c51d178e07445ae46d98a3a3002369c66b0aa21a5a368cce5095e3372364c4af1afd1af652691c3231635fc2578da48d47147463746978a5e1a5a350cdab14e51a5e28e8c708d1736c415d8ce48d0f1a1c6638c97054a328a343cdc31a9e0a8c679467d8cd6154433dc5310a3a2b9a336c56f0bd519ae33584470cda11446bb466d873a19b233cc3a502f919d60078b388cdb11542238d9c8cd715442aa91508c4f4cd456746058072439a1d4c3a90bdb46fc5fe442b82de1772146c291051a0afc1b8442388c249fa1bbc2bb1d2d0d5e34192968633047468c42cb805a22aa071c0e30f7610aa143c02d114106ce03191ca82a74c1c13f81a502a5046608c8b65036612145ad41b38596181408cc31916de2d1c5858627023222bc1bb8b5b015e271c0d98b3f185245dc0a183a302fa02c4054818b145612545a991890f0e0fd40158287050a2dcc59a87ff164d06ce4e38b470e162c2c1ab81b316361e6c3c8847f084614748f64377892217b44e343198632271c0578b5b06ee17b603f85ec86330c64302c48b16c90c6634191dd063117b62478b7086ef12145b2431989222d6a08ccb0b09d604645a3817706320e0c1bb8b27167e30a40a192bd05820f9c8214319823228ac5a385ed20c60e9459341198a3618145a98119115e19b45b28319138e125c248866a8cdb22bc24284890cd72d6c5b885e50e1a08dc362431980fe0c645b84605892a271c24984870c090c66247849716b6) (ReplayFast.packedGroup 6 0x383411f8de8915f392420490729157102c2028e4f1bd608fc70748a7a78e099c6a248a5877a047c4168627261d22862678b30913f1994275489d88e2204a437cb4316b22c7458c486b8b3a072c30e86150aba0c0400c83b304650ea61de866507520ff62df81a286df397c1098f5c8463288c8d78a10813b072c1b08349013a09fc1d986e5105a0dbc118876886c302741de836106be21ba1b4c3bd025219940cb8369034508d60f983fd17f902761de8235013a16fc4354735943e288c1978a2e8ccf163c333437f8e6a30bc1bf8c4a91371c34363438f87060e3c1c88ad68b13024c2d785889133342c6b4409f813e4a1244bc655195d22561ac828b0ade4482449c82d0629224635a8842911f170c08f488d87660eb2445c1b9075922260dc8167015619e440a4887a24e1a3a442c66b0b41220e2c9873110292206380867090ff160c2c392931ec9210e315864e8d130dcc344884290fb18ac326452b808214aa43cc27f07591dde3bb81a2861b0c3418781a50dca20b404d85c29047161c9394775904638c21d9c3bb03460ecc3ba48778b860f4243ac6e510e917a61e785e8864b029419243618b7e0d8243ac5c310591a3e347929490e700e4945860490e31b4c05d45e38bc620b2142c0a7015e00ac1d68147050921be0cb886b8606068a434c04b08010d861b0823489b71b448bf447989b611e40cb486780960ffa41ec6af10791ab63568865905a068a42fc05d041121767938f0b054e39ba42dc0ab102921660cc885786260c5415f834890ab15a48bf4505968214145ab48538a520822428c3010345213625e872090971c842608ba8850b0a141b947758d12047a330ccc10cc2047a1cdc39b0eea4b947af484989163112423c1b11351211626a819690871a3408f48418da220fe07a917e907b1aec0d1483b82e606ea41cc78718f520de1af8167075920ce41984bd26f920ce81584c1209520c625d8eae905f130425f9086905b198c32f811e8a2f10e40a485169053452c414482b8b7a068a414c4911415209e0d183730c4e199a35cc6ad0d72068a31cc6390d2120964128e37080a38d2412c4090816413a411c40b20592086711840b2031136e03184da84ef026413b481f81061c3411b86c6903b16644d3481b99ee19fa21ec09b087a02ec2b3914f0415205e04b92e88417079c01f8197034a082a40ac209028206940cb48138afe114c408c5b10fed062e24389ee82fb064c0c5817c901b05c40b481968ab300c40278558900b02642e090f508be11023ffd37106911ff6933838907162a4a2acc07924e61c8c2ac8d028ff74f5c24c47f1a0460aec75146298f4611c431447e58d6218aa3ebcf2d08e23caa3e7c563263d0ace1598f348f931b4c05b44f981de00aa263c0dd01ae065a262c7dd0fb21f243e784c5098e1b540c184f88fab02f436247d388721e221bec37d25b11f2e0a485148a2310e4288415782ae1a7c55f47c5989e0c84615437d86fa122c5de47c38b4a0d241a3858f27191eee2c085851dbd1ed609b84de8f23029c015478f8a6e121c551478b8cd616923c4c5bd0881143628681948a1f143c22047839382122c5a84781948227aa3bfc4390a2d1dde21c81788eeb0e6c15d82a320251dbe15182af1fed1db611f8f1c8297052c3b4c14700551d9624a932689b7136c5f747638cf24c7a3acc12101f91d361b889f48ce70f443394745820a0cb438583850efd1cfe06482648e6709540c2473180c201740cb408180ae020402a85528e5305940cb444b88961f92390c7210e523b5425d8ec08e5312bc2588ec68e433b1476e45d181a23eca098c7032572201409845c98ba22efc5dd85c91781174694c8c590ba23192096c12d1bdd06ce5b3852116d9012e02581b28e3b012c87346058096181238dc04b27890eae02583aa879f012c1e74621809618820aac04b02a916ce02585b2868b012c1a2409d8096027237cc04b1921182602586088def012c9a446ef80964f02369c04b13851b4602593c28c57012c315420b8096082a345c04b220919e602591808cd7012c8f841e58096079231ac04b0ec5189e02586348ac7012c90c41c78096071a07ac04b01e9158602592128aab012c60f4553809620522a8c04b0ff914a602591848767012c896429d809643aa14ac04b1e0909e602588168347012c37b41978096068a0bcc04b278649ea070c40901c103fe23f918881c311c402887c50931021e32788110c9501ae2af8428809701ac14a83b30aaa19ac93b804b196a32c4222840508e2021c92987a10e261eac67c8c9919364f2464f408780d61b4a025c3b30072012c04380db053a4462035c295096e1a2c2aa83b324ee1b4414a803500d645943d087130cd6038454d8d8b1b2633e468292110ddd03863358295006a1b4403591650f421a2c2948da11b6203840cb406b8d16012c043806b0df205e454d8a191b5901ae34585290da20a541d9806b1b622f946a780e10f42494c01e8cf281c303843458555076649dc6c884710da203fc38987730f5633e40048d130aa209e2035c68b0a5215541d992770da22a6c6c584710c4e1e8438987ab001201ac2a98d3e8013158c2b080088c4f2a6c34585290da20a54929913519c9154e0708555076649dc6c586d101fe1c4c3b98cf904f234142a8c2ed220114a614a8453088a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ce91350c1a18a42638167075a1a4c2e985a9023e18ac11a4629813618a405580af034a31241a381068c5308fc1218e0b0b020eb41d386930526174c9a885a9041a450c2d8810688e7036c6fb409d84ce44d40c2862905aa18a406d80010b3a100c89a88c9013a104c79e80010826492c133923d030a01c46a285bf0b52100c89a860d01aa15fc40987f70f4a43f42e986fd03ca195443e835f028611cc027936700ee0844797869f07160e546578ad488e73bb477384730d2a0e2c1ca8771156502761338185226a183406a80d70c3a037404e8f371dd21e2c79c409da6ea099c6a285bf0b520614981923d0c1a03542bf88130fee4d9c3d290fd0ba6232c108817f068e0d241b092ef260e1f5c04e838b072a02b456848cb9dd611c477648c984ce061420191350c1a03546f08ded0f1637ac3fdc4131bdd1e2e67c84710ff518a604c8267247a061406d800108060354121862908861154229844920f239047ce905102f64d6c1ac80bb200e01041518ebe8c53090c9258267247a061406d80711a8a16fc10c800108060354314878b0826079443e835f028e0d947ca850f26b6083c7fe8293054622ac75a923f08d91e2e01782430b02099c6a285bf0ade16a491e924b0806183406a84210c3a07943c5850f26b6083c027829300f21c8c39387130ea643f446285d3209e1a4c1ac8cfd20091e2e06e80d7005e0614981913501aa23244658f9d1f1e03843c58f80919701440c2881308e24d9c7c982130f163e12464c0dd01ae35142b79303247a492c0e58f9106be131c26a866706c207b46248f828c53090c2c0924b04ce48f40c280db00e235142df85a90002100c306862903ca21f4464835f24a638d2464c4130f4a43f42e98693106e38ea43ec0dd10f918a612182671a8a16fc2b781852606492c201860d01aa108431480d70c3a03740f288c9119a014c46548cd8f421ef4929849908e23902465c58b030a1c4c3a98cf9076e231471c84c3041a199c1b08e289193037406b8d450ade4c0c91e924b039638dc1af84c709aa199c1b081ed1892389a314cdfb1bfa37fc01b862922c923162c583b70fc2130c176866691572d0c5b0832f10dd229e06e81e510fb131c02585968f170d841a34717805e3dd47f48fed041e0382388c8bb1c06393c2d78e548003495c00045b183da0d1a191cdeb1bc637842d88dec800317f400041d7867a0cdc620400189a6075c89a80011e82036c6f980310c3a3bcc4538f070f1a099c45593c701aa49547a3858b06461c5c7a79143013649c42208711015e467c5648f328e2f11142d7c5af0b610c8e7798df3009e4aa47928b55168201e419184f599c21c8a000c4d303ae22ac45384f5226a3bf41208f290b5a3ba406d88b10c3a1e3406a92551e6e162c00087111e7211242d84711a78e450c04d8441015e0c9c1ab86a90f150c9e1d783ad057e1a3a000cee9009e3c6c7c0832716aa2d04176833b03f6354400044f5a26a1e34269857f08a6187430a80db09ea4f1c89a860d01aa495438888130fee4dd49b380770f421e94389877321fa1c5c1a3834910fa23242d682410ba623146bc87c30fae07b48a148c5918a1f5c79a869924e23cc2464ceff1e064ad489148c585260bb415f82cf03e613bc7af8e7b24c23c4243ec8bf1dde0afc29e47178afe114c3fb87a10e264f1c89a871710fa22fc1088ef904823c6245fcee104823b9a43ec5a50cd6163c354887d05ba0b1c096830f09de0c9c2618ee522463c7238bc71704223c9c0bf84bb24f11c5e2298ef51dd63b9425d847126c23bc42308eec8e23114c9e391351bd6378c6f085ad048216c46f38ded2286026c9388441015e37c425d8df50b4a163c33591290d520eb22d8c09308e21c5c67c41d78bfa075a146c28d047a3fa47f684450b1311c42d89252851b3f6482d858920c108867e5823d2041075e26980d5226a22ac45381d7044200bc0df8267278e499492a9355117e23148398fe31f460f341078b1700f22d4410e821b0e4611c43888b3b0ea641ec06f87e101361104176828d0d1d23169e385871182230c10783d3168249cc1c18443088a450c83048c39eea08f47cc48c19af20d2414982cf07a64e2245fd355005e01a49548b5500f22d04391872b0e4a1d4c3d48749117e41cc7d1902d06461f8245fc5870fee22a42218445065e450c81c42218bfa075c06d8e491156229c45d823d1c7a134c2c38037226a393c11088bd9af20d2473382cf09823772110ce030b16014c71892a9064e2d545a082ed065e088245dc0db1c31075e2fe81d69173084c1589358915f079c01f8889115e4a1a0ebc4d3047e090c30693c709ea22ac453826701b64aac0eb80d524aa035c06e88b91eda4d6c1078b5516822c5c5a88705065e2b141e148b9847e0354409850f007e3dbc45984711ee2450c04d8441068e02b40f68b9125de00aa287c04f0a1d22ce11f8f6f1c86014410993668a1f083c9b341d7914e22ac30680d51c1a382c8b284530f421e8c38987bf093211bc2fe81d6846b49c4220850f221e4bd20ebd135116616441fc88b907f2075c1a48347057e08d245cd34b239a0c9a459cdf71c1e448c26184ef1c2922be1b1846d107a0eb2455d257226a229c06d88ab09a716442d241d789a60d1c0eb8856915722ac45788b108123cdc11f8fda9163) (ReplayFast.packedGroup 6 0x99c8f4806103ce00fc263861d0c2a017400d8019001e16748bc91eb0392100c89a860d01aa21d40ca83b3046e10e44578151015e0dfc1424157831a009c0f3803f039200042ce9135013209840af80450832035c133861d01ba10b42ae81c322f248f4105856f003602bc233886b07660d141af920125e2192c73d82e11eb63cbc7868156850b379c79487d71025063692a802703ce00fc0e4823f04860634221823504ce47a4007806100ba1d8c06e843d250e11247e942358886070e06b826701ba157491e80610f9d0636121823f004e079c01f81c9000216740c6826722f247a400c801b00c2070c20c86150c3a131c11a82d910ea06541d98570846b059c7ea41c3804e063413391e900ba018400d8019009a003c8bc82ed000216748f58243047e49540f3803f0392100c89a860d01aa185430e80dd098e070c21e87d303ca0c04183882d0cbe199421984ad046a0a147e08fbb04260a5c9ac4285847e494c9b387a103a2084c3b98fb901d23f1211ac23f11624d2c7038e1303fb494c14b919701d1070e0e480d510ea06544578e0b1f9e3f4444e8fd2831b090c01381c90002167420180d5013209840af8045083a106406b82670c3a0374216855d22f248f4105856f009a018443583b30ac60d7c05d84672402192c833901d117238ea0afc0270132098400080db0842035c133861d01ba45e491e836909d5009e0138045031a009c85a8001080616740138045083a07640af812d083244d430680d503863bbc7a285af1e95070e1978ee082bf009c022815f031b110c86d415f804e42d40008027083a10640ec823f0b3a011409684030c1a03547f58fe70f163dca096c61d0c2a099c0e5924b0132351491e856f07660304263932d0ed1030609b850e804f000489a82350f1a0c8c03480270886115422984491e7e3ce403a84131e7901d604d818d03ca4954210809d098e13542754027a26a08d40008027082601d479e409d81361184283843a80eb0004013841301aa183489a809d046a0c8c30e86150f1a1674201857f10261fdc23787a521fa01d404d812d0b5a09042e980c10d2611cc3e981951e5e026c0b383ad075e053c1ad8147088245442b780ad08c20a141fb8667095a0c346788f54825b104c89a8f0280eb0354306800108060c8c4098027082644d404e82351e06090406080751e5d0306062857b001a03042fc932b02bd01d606a91350002100c2ce809d046a0c8c30686150c3a009c209857f0fee1e9487e90d90ba61a4c409846f00d21e34777804f26ce01dc10880750766008c1d680ab02ea059c09684c702ff06941a34075a26a21d41a38f20804f44d4000809d046a100c92a817f1dfa3ba479b85af1e72026c013823502fe44d404e8efd1dd200042018f370b5e3ce404d82411e52162c191806908424dd492a80d50c1a187430a878d0b3a1f4c0f283730d2a1a7c1d386930386423c16382dd05a23c3c7398f811e360bbc27a807483870a4c1208f291dd2162c1e685ad0386174c3f587130ea61594891861f0986199c46282ed1f0208440fe8d79057e435410d8f43038a3c3a0bfc001064601a42108235226a4dd492a80d50c1a027430e86150f1a167420183cb0afe204c3fb936700ee1e843d2800d0e261d4c87e81b102fe026c3e981e50caa18a40e185ad0482174c34986fd06e61a7c45f8cd51e5608442c5847708ea448c78c8565023a0d1c33b830321ca1c9e09a84c68d3f1a541d6437381360dca314d37519963b8477f82110b1611dc8918ef9023a0d1c176830303fa131c5c081350e7905fe306937526ce204c465821102fe0d241a3832f04821f5c15f8100865f3c043c58efe864708d489a832f08a60c8a197c0db1bd10c8e89a8235013a000419180db0ff60cba239c09b0b3a1f4c453432fa26a036c6f182411bce16b404d832f0f1a16742019255084237ac23980278ae6073406280270882086c34788a288e7495430e861501b6026c30687d303ca1a5423983738c52131c26a83728d2b026c05580af02ce450c263856f09aa143e0d2866688e715fc1d686930ba61fac3899123098613aa191d135046a0274000840321b2036c3fd83228047037400c8023014a1b4c1d68597046e0792197c0db1bc108d604e80010806035411f8243046a115422984491fc23db47e78fdd02f6036c8998e0d00824d6c749829305760ebc3608fe4846b090c2c0823f013a099c00084030c1a035411a8f6d1f9e036c9558e0d26b6083c027829300f21c8c39387530f8243f424c846f115602bc05383a7075e1a4c2e9855f0b521eb4862927108820bb4443922e846b08fc04e80010b3a100c30680d524a61e8c3df8499046a143c239809b065e090c11f850f1ed600fc30692530f461efc24c846f0f421dcc7b788b300a24d9c00681d10fa60d1c6bc834903ca0bb417e8f77059e3d9c9308e8288e708fc7b884711ede0cbe2098f72846b000411f809d046a105c2098e14846b027411f847301aa0004201860d24a61e8c3df849908de1e9487e87a90ea21e8438980370b3a036c6418e0f0c2a18743c591231c22130c04d832f0fa608d40f283730c5306440a3814f265a00ac056915086e7131c1b98309104d0cbe92987a90ea200dc0e680270af622d4703924f19020cbc0db89e6846b026c11f861d0c2a090c7058c830b02)) (q (ReplayFast.packedGroup 6 0xa4c00780ab00820e9c20083e509ae0eca048c445032901d6038800903b2013430e86150886099c0008413004e16740e5923d076621f42958143263e100426b83e4809b0004004841703b2009c20180d5009a00fc072800b1925013606a80010806009c00481d900e2003403a846d0a360274048823d009a46542bd404d8002009c00481d9001a01c403a809d015a029c209908901aa00042018027001244d420b800b017601340c640bb80020024209859d080200ac169834707ce390a04ec0ad014e03540008403004e00240ec80dd0c3a185406b8267082616740e58d45247a15bc1d9887d028e053c1b2802b009a0fdc0bc866705da42242c39253001649cc3d08f7b1f560744370407581aa00042018027001207640068071082601d404e8c492112002c4608f8a813b024411e88c30016415a011c0dd0b3a4a1c434861d0c2a1674943887d098e0ecc011813681233f8c0058f7480eb187430a8267000200242098417004e167489a81cb043248f41d9887d02864c7c624840110de0ea41a392a8801b00040138009082e104c72f400b8b0e083c9474009804e00042ce8403226a183406a925501b6035c13386150c3a037403a8cef1be63d1c028800d039245e48f4800f00321cc40048f4f038610f43e9809d1e8207947b08665105a10cc0bc84af1ead00260048443088e205c7b0400988e20bb467784990f7a1c4c3b987ab07d6002464c855f1e0e10a491e834500160d2c13e8f14801b009c89a807519de4954000859d001a110c05d8f4f01361e7c8a1843b03ca15bc2b98091008a01047a08e7f08a23d8427f84b71ead02ee221844505e23d02006c027226a01d4000800d08323d72006d13500ea009c13380d50c1a00042018f471de61e2c7a781851e0e026c06d8df319de187430a8f41017602b423080e1001a4aa42d884c7265a00ac07c80ed2341038601881c100a20f3467780790ab249cc3918725043a160c38987151eca448c06f849f0c56130c8bf8f568177009c06d913500ea37cc7a080010842099c06a860d08063d1c779878b1e9e0614783809b19de187430a92550b3a1e7c8a1843b03ca15bc2b983730122003c009804101764aa407085070a164682070c4c709aa0c0c09540bb8ab2086c59e4091817603040a284c680eb037413380d724aa009c000913501c2110c03a81c903ce08d48f4803f001e1cc421e9287102e024420c8156832b3fb411e906082af4d5c7f84091a0aa08f436784511fc501d6070844305e2038422181bf0c3a185413380db24aa009c000859d080644d406a8157030a1e7c0fd802f26aa07f410780790e4601d407290731fc606540f24075804e07ec06a81fd226a0384221845107a60a4c03a8091045636fa03ac0010806009c0fd9355005e03540fe820f00f20384221925501b6055c8a1856f0b3a1e7c22887230ea61c4c0f288c500ea42620fec0d50002100c01380db01c2055c221803f1f46114403a8fb483f703540008403004e036c070815708863924649845100ea398a0abc0e9005e4d54096820f00f21c8c389875302ae33e43f0907b05da0f4c18d8293068240e20abd073088a4242096d36d1f4503a69b78e4881c3037413380d701b6495401380010806183406a80e9008a106409691790386397c0179097214611c4070849904261ef482287ab10d632647f8412d81d242d4000859d01b603a4022812d004e100c30680d50e221c5c0fd820f02ad07ee7d38fa903ab11c424c87b71931055e06a860d0002100c01380db0b3a03a4022812d0e221c5c017841902ae425c20185af2145055e7d380e11f5103a606e861d0c2a099c06b80db24aa009c000859d080603540ab81c903ce45e48f4803f05da003c026801903aa10f43e981e506020c1c332882d086605e40fe802f03f640b4804908304260a5c98480e883fb39247188e1f03fa396a0eac0dd02ae079c01f826723d21cc4030801b0032013400791790392187430a80d701b6009c000859d0806183406a81d5041621d40f283b3115e08dc21c8151015e0dfc1469056841700bc17681e7007e187430a84030c1a48f41b4886b068a053c0bc81fb20e641ec816821301c107ee2c3925324e61e840e882130ee63fe4074903e83ab393c72485891ca9065607287530e260754462862b211d055e013819526aa00bc13380d50c1a000420180db226a055c0c2818d1f4641cc2c5820f00f21c8c3a990c505da0f9c1a3902c832b035430680010806009c06d913502ae099c0c288bb1c06393c724823d0b16014c9298e3d0f421d4c0ca41d58ea61c4c1e680530b161d0c462821f1209065670188bd255238c40fd82ed07cd06362c392732552083c46088c282af055c0179355031a01e439587a924a641cc83d878b1f4506360ea820f1f463e9c7d484711021055e7018e4f0f163952013c02702ae057e13391be82af009c0f3803f0392000489a9255031a055c133917923d2003c00c801b00c201740af84190c2a187406e84c7038606542218817089211547a641c38392117421e41958b3a44d443a8195076608dc21c8151015e059c1bf8f2e82bf009c13391e900ba0184007818d24aa079c01f81c9226a0374263815f088610f440b844e82bf009c0ab826723d2079c01f8001031a47ac210801922f2167492a81c902be1f4c44f81e482bf) (ReplayFast.packedGroup 6 0x28740d7832d07821e5c3c9876b032a2c44382831d031a0cca0cac00104ce0d6c57d418d8e0a0cb40d793b7078102ee05d8023049e036c30a8619000202bc1d783a70c6a195418d804304220d8428d889114ad02ee000831b0046093c02180db0422187430a861904ce02ec13e91e90b26003c0c6928703720ebc1d386350d0a197c3328307010e065213ec0010636186495491cd26c617dc13e832e8177000418d80db049e010c30c802304ce45e405d83e108324d8a1a2c575075d084601f83450422083463e424f80460004127835f943a00045888b030e0a099c57d833b07861e5c3c988010ed64ecc58592b915fe47341adc1e7237e302492a8b0886672c2c8e68afe849f000418d824e8647102479b424f81b6093c01184f10bfa44d49b1427d88a609f45e58657178902ee8bc80ba849f187430a86190526008c000828704ce18342ce824f22d60cfc20c832308860c6c79090451c5a4d8c017858122f2077c452874b0b521c62191c24f08320cfc8b5859d00460004133831b068a0d6c9b1424f8046036c12783330886167400082870c2a099c30e88a50b520ef4201831b06be46fc2108323113e1542191c32309d50d7e30c80010c1a44d4954832f0afe175c1a8c7ef0f4e1fdc9298de48667167400082870c2a008c133861d049e22941de80db0c320c6c1a885510caa09f406e9135031a0cca1a8c24f077a1674011826706a24734966888b03190d46000824f077a036c2ce86190046099c1a8835b81ba06321a8c31b226a4aa41978453175a2f2c51b87d11789093e1a8826722f2036c2ce861900460004143860d01aa0c6c1af83a5046e0d6c12781e5226a0d12127c65507a24f941b0824f15a50d861869195195e28ca1afc00106360d44133917901b6167430e86150c32008c143835f03360d842098261226e146c2368185015e029c89a83ad0fa60d141b983b286c3099c8bc913500020c6c9b1435f80020c6c13391790b3a186430680d506b713ac210902926c6411471680e103c211bc007840086a3099c8bc80db0c32008c00080ba868b00fc642820f19a502ee18d80bb226a0cce9548453065f3e047124323a59a0d42177c33b05dd0c6e18d8bb7066e28f218dc339067a28ca186d195176d0bbe5818b11143a1f4458540278282009a05dcb85175a2f2c5cc80bb146d0b4e109820d1c010a7e2428bac849f06dc8d68aab13c62a62096c03f0a51008e0118001050e0d1c09683bd049e35e414f866503ca08dc278429f89da1c3418b8001050e08dc0ca41fb87f607ea127c0230e1a0c5c000828704ce0d241a38d79057e04b412781950dca08dc14f925525a20d1c0f685fd10ad0a7e8df859125c20ffa0cac6c50a36338c11a40c3874a0d22038c167098d008e01184f100e20d1c0ca83af057e008c18b8267049e030a0fdd1bf05f20fe2061c00103f6030c2438bd722ae1e3c5e941fb978246f45d54195815e01c6011819509e20d1c1a482bf04ce000412792d104ce01c492a8185064e44ec98f856707fd06561a3802300024b440dc83bd00020a1c13380c700e249548df819502ce11e40fd428d946601cc5814285979a46f45d640238002008c18b8261050e185430e859d015e0eb450a83b3078219543cd88c70fbe4b0c5ed424f8bda07ca011c347077a008c00082870c2a18742ce81d9049e0eb41d9830301ba0114438427d946e2eb41dc8bca849f0d1c1de827d00020a1c13381b9031a4bbc1eb80d7049e0c0c263427d867e008a130cbb71466302c5dc40c3a26e030c51981031539030e89b8bb1146632945dc40238692186406d859d0046104c061417988720792061c61d0c2a00041438267068e0ef406e80d706c2030c00c8125265a0c04444888c8187035c1de92550c3a1854000828704ce47a412786e510ea0dcc34f402384ce036c21091bf0b3a187430a82d1057e0b3c0008287068e0ef40f98179001e030c1fa80dd00460d8405783270dee1c7a0bcc001068e0ef413391bf050e1004063807101ba093c416843702f21c7a127c0dd00020a1c1d981fb075908d65d88bb7093628ca10fc2f9068d075e0eb8a5b067229b210ed14500321f4a0a4c1490a25086e1c78ab707162afa0fdc0a5015607ea105c2e903fb12a438f41fb877a0694015819701ee0c520f4c34705220b820eac5310a5e2a4a0e1c52d0cf506fe298852d151506560079287009506368a2800f250e1cc20afc62b0c95052e4af814b06560ccc531414b89ee0cf419c8a44825b0ef430d86130bbe1ab2095c4651685000630c800081d3147457b40e59f7e3c6411f902081c3102c40940bb83d2093a04ec313087e0c52048c1a709dd01e622481d480eb0a54978404d94522dac19d8b44804f052c1d6400d8ad2192a004d35f069100060008009004e44d400684131eb90036004815f0002002420981d9004e422403a80d50002100c01380090826161c006845104ce01340c284431f62447414990af04560a7c8b6815680eb03540008403004e00240ec84170826397c844800b1f61013600481d9004e013403a80e5088a366a03ac0270002002420b81d9009a03a4096820f00e201d424288ac80eb01d401380010012105c0ec804d01d204b4107802f0806035402780790e4a1d242099089004e000400481d900e2187430a84430826167404888a90046))) (q (q (ReplayFast.packedGroup 6 0x7ac129457b8e6247a226fc4e12192137426f8599253d080e10192650c9d08967909045047e090c7e385252039080e2bd814b0b461622093c225040646fc10281272795168e02185fd26c5162682380431e4215cc0868ead057616222cfc5910b4516264de8495164110462088dee8af7010c0a585730af616242d345978fe23c62039ca3115fa01cc5c645899e42407412186192089160e198828e8af701bc71640e98a6214bc0744387870e09ae1df826984d609a22bad0f508fd15ce00085a6870f0e1c2b8c0db011515966718c38870f0e1c1a4455f807234bc39f438781b60d1c3aa841d0c32167430e86151a5a0154697856b04d20e1c9d3855984fe0ecc372882d045e4bfc1ec453b892212144f74529a6d23cea287d2b3013d14362448c6684d70004135450b8baa11fa0b9c48b175d05ae0b9816b032d121e2438bce870f0fb48af8507070e11b2283c0390d2d14160b78167032d13d61de8331182512b6376887486d32b1c275434f890a2f3a198c0f3069d0a6614c8721097e0da2195c32b0661127e286828c8663291c19b8bf686570cc41958a5c89370fec92944998b7220aa23cca6b14ce121c53d447783d64f7223ad14b1406122c6344473a72e4cda19acb2509122ca20a5c14b0e6a0cd419d9310866b0cd45a64465872a0e245fd444f9356125c53a43b1876217aa223c3bd10c910fe37985b2887b0e84387443ba56617aa219d3830bb6167a214c6630cca20b42188400884b0bac43c82e6847708ec5e443fba21a32da1c6c38d18590cce1998b3287f307ac24043d795d2122457141d783ae289204ec6e501390f4641682448797004c8c6438f8bc61bcc35c40818032020205dc38f01750ed638283b487831c0c51043a98586367a05ac4610169018e0318596825b079c09641d3a60a074a1c9c84913d90e1e0b881690c090e167f790951f5e16bc850437f867a27c215bc2b5056e3aca18dc31b27150dee229844520710d96843908b097e3b0a1aac36506a90dce79c8ee91e6e16bc77e42ef800215ac1774333a24a0cca1b4c4b3109a42121b2c45108aa40b21b0c8250a090d6e19c833714f90916982824486ab4124229902a869f03dc0cb433394ba0c7c528432986f230d2177c1a9111d0a7e0d88a5c85332ea442591a90e41099e2968266851b03d40aa42678a5e14c4576424fa5a628f49888bb6846b06a40d142118cc2068a03ccb9300f22e2a05dc0bb25ee2ee20d3ca33147e4afc50941438e1a1b2a099c041248d0476398914480ff0294055802a80471124720401f8262083c92f40018266000400f8b03004628740a18b130e1a01fc5418379070a2c0457e853b257a1bcc0c3819306d20bbc588407f8002007c581807f181e2c4203fc01f0002050c58986f30e1a2c0c0d78133077a1e6c3c987df0ed601fc08e8b0b0cca068c341921f1619050e0998001003e2c0c133802306ea0e1c1c6837b15fa2a0c580814304fe0ca2099c01f00022bfc50e811b16060c840d7870b238a1e6c3c9876b026601fc9718a8280ff0004133801f15f6008c03f8b091702109410c834f262d04ce00f80011606008c589838d15062bfc50e83210531044e38186432602288203cc38d152d007e30e861900460dd4000828700f228cc00f8bb9034e2eac146831b176e1c0c08981331539044e0008079003e2ee403f8112834f28cc0d8823706362edc365889b0e0648c200fc00100f228cc30e861500460a1c00f8a9d0a6e0e045cf81a717560d6c1a382350cca04a410841a79466167418d8bb7112e0eca00fc0010636000403c824f17560a340dc86fd146606c41338b83176e007c59690f1172e2ec41de81290cf245d439681a6849f000403c8333242e044e5d780af053d01e630e86190046000403c831b049e2854089835486bf1a1444d435586ea1b2c36686850c7a279c565424f80f201fc127800106a9093e30e861900460dd40008287063601e411b81130d9501e603c80010636093a1adc1b104ce00040118375109e0e4c1c084870fba2e2c5cf8baf0e5e49548f991bf106a2e5a1aac0af25a108d6000831b04690cce0008a3303622edc18d8bb10cae21ea03cc001063647143cd87df036e1c2c000807885330004127cce3043b02bc96d401f836205145d98521003e1f7440082f48423099c0008b8314662edc011829907021f645cf876b013a079c8df8c0924aa2eba085c109021600aa0cac7050dfe2f6a05dc387070a2ab203cca2125862ab2011c00100460d7c011831700022c0c588831d0f261dac0ca87850f2e2004382834727660ef45858671025219940f986d5013a09cc580872706a9008e06d80790046099c000860d0636388c30c9021017645ac78c820f1efe17f420c901c8177388c4109019006215fc22991650f4a43f464591091f7e061480d407980f217f403c80db004644d4278939480f3093c05d8001050e099c92a859d03ce00fc8bc830103ca087421c886b0bb21864201807904ce47a400d81e7007e187430a815526c901e6011860d01aa41648328fd500f2417205dd1350046036c05d824f0b3a00041438347042219940f9834303ca10e44fa421189d6084218ec705078509f63728876849f44d42098267237e084606d8023272906360228467102d02ee01f8c87041e335a011c001049e02ec57e8b030046) (ReplayFast.packedGroup 6 0x4aa4197855b0afe0d420f5cef91ed2083c704414d83fe09a200fc59110cd000e00f8271003e16842c892fb233a169c00193dd084245ac0a69384803f186400f41278c3209c200fc01f0b4e000c00f800100de0c6c71640b78206376200fd135003d023e9138a3a803f049c2c985a1003e049c1c880030526183400081eb063609a471690451e423f1c125802f0b02077c2d687470e961d7487e80450452175c0478443016d06f60de89da83d7100c18d8f212052094427d4127824e000c0a68b11143a2c2c3748b0282631e1c13441278006007c1498131072207ac0934249893e065a0f5c24b08060c6c71690451e423f1c017858103be1d1c3a7875d0f4e1fd48b29037216a40a2098c4030006007c149814d239a2c4450e8aff0e0648cc4018131208a3c849ad849703d62c3a120c481019e47a2112c0ad0f2107de335811e82f34a9418c414d85a64d8a070c1750171000e07085a7029a03840bc800308d210ea001c0e102f24bec8ce84072566007c0228003049e02641e883e682f3038418885a68277182c1874003a566000c7909045044a04ec2d08243224219ac21e901c81c344d40bc85fd01c105e6070826904b618041c880010ad6000c30e86190b3a04ec1f381f702ae4cec0bc804503b24a2c2e88197061606940f283b3046e0eb4054811482f3000400f80e1072218640ab933b04d204ec1f381ff0c3a096c3008003084205e414483a50a0a0c140af82e682af09040ab8243047e3f520bcc1f7003e03841c886190276100c0008293037602e422182e102f2493c124908885c309049278157049308fc7ef42418b623d720fbc01f01c20e4430c813b07ce167430e826904b61804000856b00060dbc1248f0304823cbc99d8179008a4a2c0cb830b034a07941d9809b046e0eb47a580a9089231220bcc26907ce07fc2ce861d04b61804000856b0006108479e82891cf612dc7a986d101ea047c0bc82e081c3135c00f826903ee0382187c0d104c907de02280050c0200042b5861d278e499408f858f0c1208941f381f707a20c4c18780c9012e02640c4855483af26844e4833b137d0386134860109ae0004001801f05264f1c2ac81d707ce038483791cd09ee4cec2c88265013e219a2acc61904a21562070c1d707ce41bc41a84f701c115667168f2126c640a4205924e89ef47340cc91550cc60c4a26bc01f0526135c000861509ee07642b5804504d20f9c0fb80c904ca026401581a500cd13de2ce86190c2a187400f829309ae00042b58003084209a41f391cd0ab2455413290f508fe10040078b9d24da11b40b881690095135e7168f211f0e4d8c01784030c3241149a887470e9e1c4c3d391652052076485a903119f240da0bcc6150c3a00042b5815509ae05e2271c0010ad615bc32e83b304710b862b580650cfe46fc67b80d108fe12642148307061602e42a9850505c10e4612a8268866b11b404d8788863b47341f3431985ce043c17142c58a9611b405c42bd802649f215ac00f27a90a260e482c500820a5487d881b005509e63c3826c84e709041218ef8849f09a413880d704c909361358231a5e2342c07680eb098e2782110c2211e49080e135810e83f30cc4148410f82ea010444c810f01ae037414a414da2d60c4208cd29f09c503868908264808f084c7a0401f8406011c306814d049e38b408c802f039e08c49b186150c3241142c0801f00da122c2488a39146e09340fc401f849e04640e78619208a16049b18e2d005e000430689db1346272c381801f0362273407089d52592110c0fc840f17fa4bcc4eb41f9880640a421083dd27b21e940fc8fc681c31674306846f241203848a29029081e1e1a118c14d049e0464023820303d700044dd8403091612445848b07268618541269028837b122c5e8414d829607ac021814d008e0004101811926c606f430c89a5208a08fc2458fc7149248242ae41eb829a011c50f814b037b000408c861d0c2a18648228243203a04340de414d8296000c0218047000238b408c861d0c2a186482282250486068c80e8655021a06f40a684f700da0ee44ef414d829a0ee458f41bd9d5a000c15d876f208e189c327414d9d5a041427b40478086011c12781bd029a2c3a0dec047049e05342d092fb0b224e1424b93dd1375011e021814b008e05368ce93628233010c79040f381ae09e2023c14b040609a402384f7143e2c7c3748335182e2c9a023c27100863c840238b79145a2d2c1c8870307060c740798797222a1df4400863d037a0c6415e8b7104e643ea023c271008e123c51380af0461011e13882690b721c1c021804701e6445431e81bd1d5a053408c41bd84d2092c06280431e42000c15a876f203a18c435a86a9037a068c223866303d504660d887071d5a434c08c811081e706c479091150c7a03cc7568d1121c22cbc2d9838302ea4072079c003056a1dbc80e9333051203cc26345b98e0e2d348e2848f09121e6c5b08b6b0fbe02bc8ec8a9110da2dda023c0472376411a18cc319057648721c8cb7903622dec1c892fd0c8245cc54790470a361484326862d16e916ce3b781111d5907ae134824b018a09c40218f210d7e411411f8fc7186208bc0f583a7015e2da212cc2592649092610982488b633c0c1208f2e882328c403689ca85a70b4c20845a39c6616267c68f2683d7)) (q (ReplayFast.packedGroup 6 0x1752129c5d71542094c2178aa7050a2aa43838497135e4f740cd8a1307d22a940d88557093a1312129c2530bb726bc24b8aa9050b00044d784950bae284c0008285153e176c00082850bfe2a7c5508a83082611ec2178aa715560cf428e8ce31539176e54185db154a305c9c38aab152a18fc54c45db950600044d78aab0e0632822ebc48f09222aa42eac001135d174e6718c3e8b731c1c962423182ee08c2224c001069d0cb6829844886570cac5a18a27065a2c8a14fc1b7053d16ce04580028b63068c17e871a854f0a9c93445af977e125c4e84597860208120fdd1bf03f5165605782308afb487c56e45598ab22a7a2bac49315d115662498aa88aa711a423386cc87ef0fdc2a94555808a205c2634553826e4cb2047c001011d1346268883e88032ac432742f983e60be420045498d761c3a29ecb311d120834294431d8aea0c7229dcac721f514de298852f1559148603b82288a3321fc847450d9f923c8c11f90488a171aec895441b84ba214205dcadf091e2b6203cc0bb00f1086e20d906e80f3086c03c44f9884a0eba27bc24b0189138e1358870869f4e6c247834e836b06dc0da44998c3a126226fcce313d9008e0118e4889af028423644658e76277210dc465043506d60da884689730e2c8fa40fd8ad600ac07e80b2812b025406943f9801e006c06543f394a6297a1e4c6010b290c3e00686f1061d0ae6364842085530f2415c82ad05523d8a0a0c3f307f103f60a080fc896f1d8c33a43f587ea1f121c6d39707190f1e37f83c684c716ec13144a7839a13e224fc1b910b512060e4888288eb072440a4473879a15f213ec6ed04f9071615381c484b3102c9b3418f84b2063a21ec43d15f2148457a43f58676308a065c3f501950b7e96382de8147028c404444984b2068a21ec5370a4631e2211d0bf205d10566d780b922ee0a420c7c18f03450ff6285813a847708ec248848f13b10f464fa84a5095607cc12d80f4814706c4051426384c64b5a137c25f04dd0eee28f8a7e85733cc4158906a85670ae41dd83d1056639c21e8c2ad05563a0215cc597056f0adc79382b91cdd0f26860901e87770abc15482b11d750ee67198e25096a38aa1bcc9f3136227a41bc89b8819f11fc8df80ce86f7460c1bd43959dae42c425c90a6810b004c042424989a2133c12440cb819612021b6c5430111027613f809d06d907ee0f981fa86f70dec24790ba8727129438f4035806200d46e5438d88e6123c9ae40cf88fa11ec0678594870320a423a4329894e0ca41c6834b0702129a1bfc4df0cb5032e065865886f7460c85e8c5886df143463643678dba10521adc20f1c190ce629e8346862b069418a43298652310a0d0c82d03410406080834686473d0c725820f1f49028607c80a0863b1e1c864813a86331d341f1430586b6313c19e83048227044c2eb418f8b7e0d9c0c786f8861f10e428c430d89162b6a17ac2f5064637a217ac405081637aa0ebc30f03ad0bbe267862085bb10146e942c5a56e413434e9048850b26bc2458aa284e7101472842618b5a0ce2110c8331d4a20c47594211a4960ff489041958bfe33da003c00709e2000a0bcc7650f05044e87f83dc821f2a341ca8b6c81df2f0c24589d2814706d40d5899e800f001c001831d09d5001e89a826b0c32000c209859d0c3a185420180010ad61834077837504d2174427580070d2608dc0f282110caa16a405182c50c32001c30a800309d61874000856b04d608440f284cf09aa33048e6810f0d8a20ec089842305dd044e134826b04ae08bc0cb816b0a920c641d3410f8c1a1a4c2d480a300021b04421835505260b7408a846d0b8208a49278f5481474aa4197845306de00c401b8de4800f186400184eb06ea09ac30e861502be043c13081b7032a0f243cd87df000e4b0c589400786ea09840ca81b707921e5c400800309d609a4125860d25520cbc110857f08a60a1405181eb19161fac3f7875d0f4e001c1ee40a386ea09ac000856b014611b428d82f50619043e134826b0c32000c30e8615000215ac089817904ca043c0cc86ef023e09cc08a846d11421262139c00124fe11840bd827282f309ac2b580a3022a11b4951817b02f1044e30c800125520cbc22981130002095c99d8525106e21140f240a38b82028c3e98210858b2c4458183b91439044e08381eb0b1208fc0894273800215ac17784390589044e08981e88453311c81641e99e3a3be477285af1e3d044e21184bb1e4503be00184eb0c32167430e8403000215ac30691cd03d203bc34982370d8e088431e8b1116064e944dd40efa39a07a413586190c3a1854306815f01de09cc32840ef84d6057c13480010ad60bac17180ef0c4e0a4408f868d045e485408941e984d209ac30c80030c3a1854000856b01ca026412b84e3023e08bc2df81e509aa133c2a982290d961b1c42181e9002636bc2a285dc8453192c5984221a5520cbc2298228822709ac306864b0442044c139d2a9065e114c139411396222bf40898a8284e708a496a85a28443192c11882ea81cb088413980e486df4aa4197857f1aaa45921a8c1910326019a19cc5810f9a077a15dce330576373a187c30f066e0dfa187c9a9067226b2182c35b14bd0b8629d839282332ff408c42d386f640948164289800215ac1dd83b30dca0bbc313836c8453) (ReplayFast.packedGroup 6 0x191c09685a70aa60c420e5c12d0c8e47dc0e58003199a0e3c1a3412da76a09a411680db077e16dc0ee85eb0b4202b409641dd8b6e072c2758137015a17aa0d9c129068d03ce2db8ccf23ee1a94358866b0fcd039e3aa80028127124c243408b8e061c2c620406b86f21254194400b847e3f32002cedb0116001476f81dd1d8e024c03591650f421c4c0738ecf036644d4740823f1d2a03cc2098ecb19f2002c74780d521b903ce0d985a680d70774763803100d5022e0028edf03ba3b1c22980930116377c89a80f31d01039e0d980e703b3104c2cf40e79d96089c0458ddf000a3b7c0ee8ec708a6024c2bf80e7268608fc0ec8e9505da1ccc74740f3a686039e107821301cd002e0028edf03ba3b1c22980930116377c02891351d02002c07980e79d1e039c7594005a26a022c0ee8ec701263a046ef82fb1d66084c002836d24a6493c3d0829305660a5c3d5804903ba3b1c0d986e31dba0e642318ecf0762475c1ac8e95089627d476a43b183ba3b1c9da88191d2a112c76a43998bde19b46d7839901710db60ee8ec70366110c22284510bde3b3c76e836d017100166ef83b101aa00121d8c0d51d020bec7598ddf03ba3b1c04981b30006104c765805107d603ca17dc2fb1bbd00160d9800507610bee0d981dd1d8e024c2c380e71d1e10ec027820f0886115c93941dd873a3b7c17d81dd0116377c92b840f1d96014420181b322d63a043dd81d908ae447a1a6c41900050bee92b84190116000a0eec08b24ae1064001808b1bbe45ac740820f01ce3a3a0ecc23f03ba3a520d9c2270116377c0d98ec70062186476f809322ca1ea43a884530afe0bec0ed83fb08f906ce0d9916b1d0106ce000834d1d2a011493684670c32026476f844305f6117476785ab0116377c306886104863aec829910f0166478c76e81d91d9608ac23881b2869b0bec30c8edf0b5a022c6ef80010c1a45ac740823f10c212444dd42fb8116377c17d8eb30426089a17dc08b1bbe039c747820f044f44d474040e78116377c0e4859304d2095412e919d1d2a187430c8edf226a3a04017834d01ce0ecc180834683bf164c3f340e784aa3a5412d825d0bb2164c1258cc505f644d474081df1d760ba407384c483bf022c6ef91351d0200bc66285050fce0e9c76f87bb052616b411f81df22c6089a1a6c23f0b5a1764662834b04d2097412d82fb00920d3475d84990a0a110c22a845301723b742aa8ec685f70bec1cb801b0df218748ce44998b02331475d8505074e0eb4149869323b6077a23dc49925650776017839104d23a3c125820f0e861d4c3a3847b03b911f66ef83db1d1e001c107924f08f70a4c1a443fb847e0e4474a4093881601ae0458dde800b0014763840b08c63b3c22191351d02494c00587a11d1e34f42e78e951d96024c035408b811600f4740408b867e3b1c06d808b0886111423d8ece8117036c045847d08de0cfc7638587006e3b2c3c3840523d60f741fd8e8e88fb0cfc7638587006e49dc765840508fa3b3c222847107ba1e8438987ab19f2326474793c91d2911f619f8ec7096a026c23e44b5870e352476f833f1d8e49dc765840505da34bc74742ed9d6600dc2c383dd0f421d4c0e7820d2686493c3f0823f05260acc14b82ed1d2a2254024447d8886114c3128ede88f700e49e843eb8886111489c8ece80d71eac389805108e201ac1f5442388f6108c825447b88f640f425a902a88f742fc258902687771a8429983ba87a705dc366435b84e209a43008264858b0b14811901f0d32408213ac6f50dbe1bb430885e884c713cc4fa40ef81de124424289d4845711ec131847c828f123c219412d81ae131c0a3856c824f0d6c7b6410d89120c12044c269011208b413f86ed0dce4c32079c213104502d637286dd025a165a044c021002208b439f407b8b4e17f400340498092035403d808901e5012605a80492019022689a8f170bf23df40448e210816161c027820f00f60f4c9398293088611441159014816b01ec05a80f3a016490480940b58112388420485f91efa44d478b820f00f6353405a924f24a64d0c14987a10e2603cc65b8cf9200611bc807824304ea405a024c5f91efa022471091351e2e083c03d8d4d0092402c20580b5249e4d0c14980f32006090c0939016809301ec2078048820b036c20b939e816b11442229015016a403a03dc07b1c42022606d90ef202501ee75085f91efa44d478b820f009e022422181052016102c03d4105a4b2404a044c105201e0224086900a811317e47be804f226a3c5c1078ea108161f1c25e807b202a114c27f8089202d04162fc8f7d009e44d478b820f1d420434805840b088a01ee2c3807b020a493a086c10d07c1022e20b808a8bf317e46978e208bf3467413485930fce405c89a8f17005e09547de85ad047e18342f6900b0b4a043620c901281e705d4079810c8bdb15fc229840b0225178e01c928b21f2036434545df83ee192a240c25b0901176e35986a7110907de35986a70c5607da1c9c12307250fbe1f7805100a637ea2ebcdd70a52083c74445d59f861db481945678d0a4ab22acc56724161f52268c4d1032d131611e8b88893b1c3435285df0c221f940fb43e9a24e48bc60a42858002022a129c5db050a000455486f30bae12245508aa304a6031c28e90c7154d0a1654f8559092a)))) (q (q (q (ReplayFast.packedGroup 6 0x1994100853a848b0c5c0e1c4eb000506c60018419000d049618b83e7024a052c2a283a5016204fc00c80a903a504960928c490922075a09fd2010c4e0d9a092c14b07ce0c5c1d281250c4e06c409f843f060e0b9492482e2827f0e9404181b9027e0d9c00c807e8363000409286f3076104961d2808307ce0c5c092814d82d202ac05281a5098d04961d28083037204fc90081250626053403f41258106049403f4019801e00640a68244835b1c347cf8627227d046e57581b1038600044db8a17035a046c5728a8b00da479c3978797170e2b420e1cae903622bac08d8ae50cae2204403879d15a206c42f98a1683630abc575411b82362b6424a8575000226da08dcaeb036226dc5688a170676125c671848b15d22b8c1f886eb0386046c56141c387e217fc33283430386099c284870d0345046e0d889b715a22bac50b8c0f0f2e200419d8ce302360ed425f8b2a836300040d886df0336072a0d8ca8b0002072c0cd86e70be22bac50b81b115d21c0419e82fb1012146c56882b126ee18f43fc85c50d890bee50b8aeb0fc61e746078ad0858f172c25c42b1835e0cec9a2879b0fbe099c2ab42af942e0cf4545403d807a000a151c2bf0c050a2e73d84c11ebd09be3818670805f00bc9a9425fa0ea10247254233855e0ac200bc4390a2a128400b42018872068a0e6c2a30ca5072e0e583d6822f18c4163864e81a70c344da40cd8c62073406686a9074a1ad436083a3022e0a3c1458021003604841008daf0a0a1174069860f0b620c1c12f8fa10465097e6968006846715642204201819a18c41d283a3051e0a2c00d80210d6a1aa41008d2b05fa16c4196835b01a7097c069826e840318c406683a507460a2c14781210402183c8cc8312840303341d18631074a0a3c010828b024214140d481cd095906a612b823281a717fc06940cd84e21c340d492010286159c661876102fa080492183e3019a0b0c010818f07960d6c00190c926c908060d482710e1a159c66187610c62073490082fb0c9e0b0c1008312835318c40e6827103521c343538171166e317432781a306ee0c2414083070c1216040038055007200aa1bbc17102d215143868377000e00e4936841483bb035c0ee46278c4e18a635286b10c21189e35f808309391896000856b0351188606d80028c3f1514883461b8d4a1ac424e86108c1f1ad435481a28b5f1a146b743f587ea12542d743d382ea0f4a281ca6300da2d321dbc41b068d0d961b283b708963b5a27ac4ef0b6512d61be80011b4d12c62b0811e83b700bc10781da894715542d2443b8a0612d219bd3c724ca020c325931503ed0cce06381dc863f036c01681b9062e035c05580a5000610ec18f81a5239a13d40158067082613ba18fc0af063e123c199431f800229840008337063e2952226d2211e85100615286528483104c20c8241083e001a1dec6d70c1d0e5601584a30f950cc60dc810b015608ac198802a86ef16dc2e7417382e6273a152c40105471c34226404990ba0a9400282a300910a96152837686530ef41ca800509623b42135c26b06510bee13582fa83f309ac0fc461384d64b0223dc26b08f507de13581f68bbf09ac2ef449d84d612722edc26b0bb5120613584808b2b09ac2ca432d84d60cb22d8c26b0b6101d61358074883709ac20d411d84d604720c7c26b031d092613582488c2309ac442421384d6084a304c26b1019181613587c889b709ac26d458384d6160a00fc26b003d0cc6135833082d709ac0b541dd84d607722fcc26b107d14161358504887f09ac21f428d84d60a320afc26b02bd01c613580708beb09ac41e45eb84d6219a2f4c26b10e5178e1358776852f09ac14b45cf84d6214a2dbc26b0e6112de13584b688eb09ac23a44c784d6131a025c26b0095167e135871c8b3309ac30243ab84d60eaa0aac26b02a9165e13586f68b0309ac369457b84d61b422b0c26b0c551556135866a83cb09ac0f240f584d603d22a8c26b0ac113461358550853b09ac14e429584d60a520d1c26b0345065e1358196898b09ac42040158272005225ac26b09a112ce135870d0d0619aa0c5c4b303161e02259c4950f01127e1358165021605b40254499901e001a243d2650c95112e25e844a85630ac40024201840209a2242ca5d00da2d0a1c6c38d000217d21e2c33b078911f6324811e85d309ac2f1422ba26a0ba20c2c787030a08aa120c5ff0f0e0902239c45d27a11166034800288af08fc645444d84d6210a225c4bb000910ee2c980010b410fd62d7849313b10fce1fa83f314f90a6e2c0829a87f711642bd405980b20fae06d919a87a339cc74393cd041e37421e7ce3b1cc21a6c72f43bf8af21c7a1dec395097e12cc85543b786ca20bc25e90b085bb102c16e43b181e6093a1ccd19d049d0e3e1db837f898634021bcd0f5030a4fa441c436d88e216ac239434f8c3a2ac2194c0a502ca06942634325877a19942a842fb823e02f41e786ca85df119c93f4235869e0004077423184d608c2065c57f0899007600e80ca810309ac04041c784d6071a02ec05d191103ce00080f2807f00042b581e7007e1c3411a42ed808202cc0b6826b0e510a5e0e4849e845b0ef41e842278b320dfa109c2ef09b5044e2bf811283bb06e419240cb801e032a0e5c48f090a2bc2096c27101e7036c0798ccd0396) (ReplayFast.packedGroup 6 0x74611d8a7500ef1224537404380ee291c51b8a2703a2297419583830692010c78c407780860dd411d8a7514ba1c2419583c30f2a1d9c3cb875704e203545238a37144e074406d84cb0b8e0d2431085f71bca3c6c2058077009e0852128cc29000203341af423d871628da11dc00113561254532823b091629ba11dca5d144e00044d58a77172a1e5c4008c4910c6167430c823d274a338c11d863d0a361f5211eca770e1a08ee52e886304de338c32b851b24360eec5388145002d08ce0ef83e0845b09e41c0421f81324ca2101c02101321cfa0f7c6f30c1d038693680e102ad065627082b881c7167408f40cb8c2a12c2018c003019600c423480e31c1208f471186bf0db1032e7198003006211ac234937b1c5d00c62fb8e25019638bc0188195097a373a0cac67501c201047118195047a3822018c00101e617bc704823d1c461afc01840cb81961b8c2f78e23000e08f469e8e088227186471880011c4a001c0f78e0908a6185430682bd226a3794083803704c20a4c08990b7046507be5ce855c83930fd460b82de8387172427483e4832b020c8c9809902ca05b4253802b04ee095c14a4189899a104c5ee801b24ca45fa089c2930801041620185a480bf04ec02f40d989e200f2065c6190d6e1aac3084005855a0aac002403d88b238b401e833f205100f622c8e2d01b609c430a861d0c1a1164716803d1e4200dc0c490450afe0f6c12880db00720414818840522ca1e9487e84571f8e02640c280cb0486407406c85e8819745943d290fd0c1a116471680db0ad6044c06584b50b5240dc2ce91211862201431983b2831311646a48e2c81df03bc0ca823a80b3164c2d2859300c24674104830b03ca18740e18129031217648f4860100b200940cc81c9046e10642f1815f1cb9070e8ce80010bb206240c88599000501660308593041204a402c85d90385077e19f834c806b00dc01a41dba2d215520e7c0f925bd06a672b84711ca1067e038816f0c0904b63fe8d148243048492b8419166e0bc405390b5083a103c0228595025a000400184070b4246740bf82bf043d05267c490491e464d6c717412182920e7417890b5024215ac92b8419081e01145fe819f2652026413e84dd1a160c64115419f815219cc3da856f21c627d48c8822a829304841788b37216a495c20e8419081e01140a480a9000615ac134817f025a09ec1764149a26a0484178855308862cdc85a856b24ae107420c840f080601149a0819f029203a412685dd173a08ac1cb8384833f43dc0cf41498352144c0a4859306a106a628b8511056a067e254822a825b08ac19480fb13ea18ec25491d717fa0a42090c56b24ae107420c804505de4a2c09085dd184a09c42ce861d00061f5415f868907590486090856b24ae107420c804504d2032428282710b3a000c944817f01320d6a090c121008a4a2c177856b24ae107420c8021057a35a40b7826904e200842ce800309020d1c3bf82bf02fe30dc1168758824301142394069857a177439f40318406112a012c0251d4a0cfc92c8002804b44d473781211d6235246e780690c1a0f6c01280311d4608f40968e908243114c0908dcf081601a4306819f226a39ba0cfc57f1b9e1fdc3d4875107b600c4751824303b64674742412180d218343aa4069835201a47589135004901a60348e910352114c89a8e6f006e04846e7840b0bda4d0c2d4820f085a3a12090c0691d2244d4737803708a606a401c81051d4e10140cf84fb0f4a0a4c09090fd0ab61a4c32941a980d23a4404c83db03523ac489a8e6f04863a8c0188dcf0072036c06c928b0b3d06a66a483db00d23a44071cd3d000e04b2034c3db226a39bc034823f047a3ac47518d490062373a034d1351cde00dc0128eb108a616b40348112804b39bc6a48dcf081600949a1820f03be3a12012c3db088611142288ea91d5e16d40b08025166101a6201840509a63a9a018c27300d23a4413181cf1d4a00c40d48eb1033e08fc3d4875103de114c07141a984c61b64361822080d301a413181cf1d4a00c41c88e85041e09cc0d48eb10c8e110c9da924f00930d64024427388163a920d4c1cf1d4a067c3d4875108a606a2034cea50b0e00c4034860d0c32001c758840b22ca114c3d290fd08ae09ca131cea5006201a4131860d00021864003861d0c2a15ac75885930962102c22985a9022608fc139c3911d21098e55892fb2566101c2ef8eaf00d2000c75282db1cde161c018807b0806104c22883dd1d4e1e843d487a50ea61d4487e82631d2209cc2c9919d0fce183422b8eb084e73a942c380691d0a001c0ed92b3047e35b4758426380d20e447428007041e4acc935874284bf079455841a99cde3a942e6924f047e0484748419f8afe0f74221819f07c21064756419f88a63a92071ce6f047e00142c2804916620884071819f1d51038e3228b3104c6038a090c2b300920a4c1ac9121013222542b781a9051e4a0c2c180130242131c215423384be08cc15d425f9bca47f46e54093812612d2122c25f081609ca100c59b00ca11d20ebc48b07e5013618b83e70402473402693cd09ce001a026c31704020f9c8e6800103ae09a427a8003082e1e1c026848b06090136245804c84030c5c000820109e216ca100c3e704d207fc69685930c3a0c5c1f38615000215ac0018413048a)) (q (ReplayFast.packedGroup 6 0x104c116406d81e600040368419233a055c0898001028e0d52036cc49082618f4036800125f64f7408b83d480db042c20f80310c7a010c14f81eb00da12144f3807683d728144f389ec83733084065419b847e07aa08bc29f13ce3132085c10b233a044e62e81008217104c31e810b0a36000418b81310cfa137c9d282e08217074430a859d05961874258920b05a2057c082d20109a100c6001810502164964018410b800218f4119807b000e09040f381150cfa085c3ad866e820b2ac432581050006497401885a10b1e076497d8e310c1e388c1348787226a379413882430891041630c809f8c521b62018c03108c2027a018d1351bca042c01882870209042e23681570c2a044c30e854502bd041630d86d8813f38bc71284631c62027c25784bd1c56009431786f12322165403d93e5085e15ac07182de813f44d46f285c5020e090c39985c121ea388c03d81b1013e045c5588086807300e42c9810480bf042c6f4405b809a016201cc0390806016c30a805e81231864000856b278e1c3406581f709a6128c259846d0f0e1e2202fc619278e0d240cd912100be02441a3419b8742066a011d36f0045016e01c93cd0806016a01cc6150071016e92b80068073016c01c8619080606e415084d320dd017e2c8800104d2017c1ad41b98e1a00043628a570d9a1494001835b10b20d1a02dc03908064f1c000856b019616449d740398c321c3420193c7000215ac87c833f0072016c0dc80cb03ee128c259878908da441a0dcc00121f2186417481b90d9908069e683e1000d075e26082dc83a71b0419b40b583460edc05a41d18c3203cc13840cb8c3a032a07bc193030e0a5407b822a807f00fc8ce41c982ae317400341b38c12457a0d0c50103c9002e005904c832f09f42568666824b01bc8c9402984e22d2c01481a1151d00a60cb812516f600a458741a1a35e2c3a0cbc197238a1e6c3ef8b5f0a5a46d20cbc0af0bf62a3a0adc4fd02b6151a0abc5db01e102068908156807715c401d841d083e4e7201dc03b01024462085cdcb098237d2084c151098d03ce37980f300020e62078c00d0b4103be5ec8bb501de2f543748a3a81df28ec07781c904d903be5da8bd901de0cec67180af0a5a2f22077c25301de2ed45c785fb23560c5c1908ba7259a2e6a077c2530e8a2ed2070cff507220d141d3827106c6187420d834081934764134407fa5660682037c34902ea020c0b28041021201bc05780a500fe05fc25b406f84e20d24000816502da154406482d701e218641e98001226a05d4041804101c201bc077849e80df00049d8806e81e3042416b816502da01045d28175010605dc054810b093e16dc078406f80de0484210406f978201bc1e740f18c3204842368379038609a2064c4eb036605940b681970082074407880c904d107460b2816d032e05d404181d104f609a20e8c1d1059213920e8c41309e1070e300873e803300640e941b98c3e457a0cdc19b000202e4342814311361c34000856b08c215540fb8269045e0a220d5c0db116d001600282b680230044101419b87460942066c627019900be01b802e830706bc1e2401d803600720c0c00f07ed056e9f3830e8283029414b411f8ad20502075c2490989033e0eb875e8093012415940bb875e0eb41ae82e680fb10bc0674017823e00040ad838d0a3602ec0a281b900fa06049ee801701d625cc4b4853912c103ae0dc804b07c2184c0638001066613a41ff85f90bce01fc07580db0436070a00bc5690aee005c2f5418183020e3203ec145071a184c0dc80c7219603d403e93dd0303181c2d2407d89b2215403e40bb823e00040c08535091a02ea0c0c5310235047e0ad838d0a3615ac1bd85ff03021a0c3868a4b086e060c2b084b3023d060e38686190d8906060c08495092214bc62d4181830214cc24689fc830314bc503415b830200040ad848d09261a8a0c0c15b091a125428e8a0082b7056c28e8c5682b71244247851f13f200046304077962201dc548853102b616e45bc8077152206ac0c087e30aad06063ce91d51699056e00089c902b612445b0415b800227240ad848b16d5056e03b8a9116222d34134801523b22dda03bc8b502b62de400089c9092212542458b6116aa2dac904818116fa15142f2870d04d2159c11b807703c906060ad8b79000227242488b6103022d320adc60d02b609c20c0c52f030246f20adc00116f2123c0578b60825f1f743ed872f0e6e04bc0c1815a830306045be838b162106068ca83750bca1c3400089c9116a12545aa82370d9615145488389162101de18e85d1085211fa021c23b14ea010c53c8a5d053e01dc08d921b23ca1e643f98a370b960ef41634077808629e452e823d00ee086452e804314f208ec53a91ef0f2a1d9c51b85cb048d01de11d8a75008629e40e8823b14ea01dc14f8a5d008629e411d8a7510c6066c5218497135606e405580a5018e28dc1c58181078e29643ca85630fd206948e88a7306e21a3c1cf817b07d1066e068860b0276066c0dc80ab014a08049ee41d18b9628da021c04314ca08ec2498a74808708ec53a8043092e26aa021ca77146e08ec53a8a5d0086046c8ea879b0fbe0f020cdc23b089d010e021863d024a29dc11d86f314ba0a7c5f68beb0cae066c538404390c6010c1d286f303a2031c1fc80a50661) (ReplayFast.packedGroup 6 0x175c01783231c92062425f8e3f1c8e162c02980230b4e2ac4201804f0986133c89187b30ea2445c0048e34809f12a46808e1d02263902011c20f031238fc2c583cd1c92070430a861d0af6013c25484a51a0238742798e410046188c2d58471017d013e10786150c3a15ec0c48e3f00a6162c0e081e70986133c0f2850113ea3874311804f0696017c0ed86910b4a16f4201836d1c81017e01c86af224638d43d98751222d013e1e681c5054e16b42d58779024e39043d88c7b08de0fba01dc03703ce2cc401e822101ce032c07e832f0c2a1874042810a806f00d410781e7006e100c01d857126fd00ee9e685d70312075c1224037806a00ec0e880370896083c0f3805f019a4f342d385d71562104c02740cd8eaa4dfa02fc20f0c2a187402f838726fd017e0e880370896083c0f393cd0bae15ec0c4804f809e13046ee8ddb1ba6114c8b2858b00a6126c3d084710e260e3c6ea404f806e39447338e650b16014c229916509361e840d48713071d00ee01a81e7004a2cc401e80e7019613040c480070c2a187430c80cd007640d404284530426126c238903a806b14a408293cd00be037c201804f279a00d40e880fb22ca1e84389818901c503ee73f84c11ec9038e07180fb09824dac73a40fb9e9233e47a840e3889603ec7b180e31e9103ee2608e7d1cea038e27f858b22ba130c25285790c66097a027c0df080604149e6805f009e074428c852903823d0c8208f41031200b479b858b01c64acc5588117098645743d787b902c23ce416a85ab08e20db4213862309e627d478740e39e6e162c0e88f41080607040f386150c3a15ec07180fb099e045e2548d011e1e3ce4089c62306d903ee0e88f4103ca11ec2df82d506e5037e08293cd00be013c0e885190a52070407d8f4320823d040c485a71e6e499417a83cd0b1613b426184cf22ba07943d987b10a021dec4fa84ab03c63c3c06f81f50c460d2c3a0836d0b5a3ce487a8efc81f704149e6805f03a214a4225803501f63d947b18189089a3d2493291650b161e843898cf922ba0dfc7a840fb820a4f3401a805f009e074428c85290382130473e8e7f0312169c73a811324ca0bd42c580fb22ca39b43d086230e260db48ae837f1ced044e225811702263d8a08bce7d0227185430e810b89b6055426781a0820b0a2c79e40f1841a3812073c53d0b4e2ac407380f107ce03f601e841f065d03c629e80e707ce009426080cc81cf47342548c1322fd033601e8589083e38ca065c02501b60cbc26085a2816f10ec25540b5a71e0d1a051c03f02420d2204fc001027902469bc8588810f104457e40818b820f6203fcf8920920a6c79140558842169a01fc07f001a01b400086190c3a18542b585610102038c01f8003010e01542e083cb0abe09a202bc3051689015600083ed08da34b402b80550365021e036800d00060004283403f807e0206000800d00da16ca03fc06d001a039a01fc1df001b003400092fb25662ac48ce8c5d1af2020c1a3807f03220004127808722410036036831703a200fc6bc800d069209c42ce80830196024416b83870a3618f4671808115aa298c4f88503016d02462b781050c9502063378a4f014500362d2800d24ae15c42d2859100da41bc03d91350b1a163c6bc84b5278e074404086350b4d01ee2d285910261018e2148420807f0d24168803f066e00fc2fe82d705a21d843e1403f85ae0b0c168806d007e1d541888b3700f500fe2ce8001007e0b4404181d100da032c2b78091020a06b426882f10d7a19d46d7816902e20b341138421013e454403181970c12095c1d5409f87fa09a2048c59d05a2020c0dc407b81061d8403f8346807f00fc168808300f602bc168808303a219242a2813f08da11ec05a403f85a2020c16b82c300da103c1ef833f015e119c85a80a90ec205f403d8649027e483c09188cf01fa006c033856d017a00fa03dc00d1842032c2d0406d819a15ac0369259013e1bc430d807b08da151429f82bd059901ee92c809100f603342b5809f0c5e170405ac0e304e1027e03d841324b2024403680b502ae027c2368185100902d603d80cd0ad601b42ce80b50c3609d430b85e1096102d603d859d019a15ac05a856f019502d603d859d24b202449e6806d186211b41c881b10392040203dd3cd24b201ec2d2806d01224f1c2d380cd0ad6163493285df03a202d48dc82d10752134c1bc846c816b16342c786352241024604880cd016a1684078858f021502d604880b50c2a18740af80cd0ad6167406584d1039a186434085c302260c942754113a79a001c066806d0b9e044c1d28b9c8227118490040b58c2a18740af80cd0ad61674065868118ba02d4080409180da121c0e881d308da026c03685a7262a0244134410b8ad609c411b81e4819b00040ec80db00da497420381570b422ac48ce92b301e611dc23680ad014e110400680cd0d0613ac9968394819b13ac26a813703de020a036c06d0b4e01b42d2819d0b2603341618338819b01b42d28593040101b620981310216044c0ab810b02b601b493180b90d4e1acc2aa856b019a05dc89a861501960a942e1934f07220402089d151022601b405c41138216055c2ce806d0ad6150c0dc410b821603c42ce810b00da15ac0dc410b80da042c2b5849d046e050c2ce80b9074a482c065410b80da))) (q (q (ReplayFast.packedGroup 6 0x1200bc3490009005600283170002005423c8c3b035e1c249a2879b0fbe12241c680af14422b6a00ac005062e123c00a80af002d00563838001002a2e84567801b0a46006461e401b800a296c5678a15062e155c081812e802b123c0028317002e001418b80150bf6094a00ac01500331bcc0464015800a0c5c8e2879b0fbe15f40028317238a1e6c39c8389002a29a429881628017029406d818103b9001689a857301b6000c209813100160334002400b80ae0016000800b16d2011c00282f7001600045b48047000a2fac06e80f30032035c02180b703950016079857303be0b4c002801a808f00049599142800b036c2b981df000601b404c80cb0ae6100c079800501b6000c03680d5046204cc15481488017037407980d70ae6100c00280db088602bc056800b008e012414e823105260e4403f8e2e8093037406b857303be036c001806d00022ac404540478032036c001806d01e615cc0ef85190826100c06a81070baa0144290400b81ae02bc06e80b701b6035c05780dd0ae6000c03a81df00da002c2b7808a8017036c079801901ae02bc06e8573000601d401281df00da011c00584c10451006e00c80db000615cc20981df080603cc00d81e903360212023c0012242012433481f11575006e06d800300da03cc2b981df0a324aa402e40198636006412980dd01ae011c05b808e803302bc06d80030ae6104c4058234800b03cc00c80db000601b41ba851b0d9a011c002801b019a000401493850912043a00dc001015e0c7c5b4400580320dd4041851b01b6000c0368001226a001492e92b3156203cc36682c500c201e407280d70132448406e801b0156158c38780c1009d01e600080ef09122f4a00dc0db000601b400c83750a3603cc366826701b6000c036801906ea146c366801b08d9018606d80030002169c20980f3226a00641ba818501ca018200dc0a7015a44d400c837501b6000c036844108be43dc00d4065a24216ec108404f814a02bc2d7809f058a0d546028bcd05c609fc0c780e4800b44d41ba808301b6000c0368001052600147fd8041009e2ac494040198032018411a80af04a6023c0009385019a035c06e80b680c3036c001806108264f74079851b00da446c10e853680c3036c00180010a4e02cc049401981e6035c00c8047000200a45b480af1afa02fc06e8057016d011e06d80030ae6104c4054019803215ca021c59301ae44d40a0831f015e02ac030819f01c9002e0058f26803344d40ef80470a36036c021846d00ca00649c9873301c90066032851b03be44d40238043015e036c001806d00f2006408882208033000428d81df014e036c001806d14ae2ac405680af01ba44d406b83a1003207e417390f701c501e60008ab12566146c0ef846d014e02b4057802d226a036c06f8441075a1c3c070919900f212ec19740e38a36108a070d129029e030426340df815e036c001841301ae4cfc07440658a36077c89a8047008602bc06d80030826035c03680cd267e4f7488d8064819b00040868432808f146c06d845508a20d540238e48808700b406e80011892010c06f932f014a02ac06d800308260004558829f189a231c32a8657019a04dc27281cf098d037e06d8003082644d40368483030a1e1c0a280e5020e0fec0ba858901a712fc01240439892010c06e80d7016e046a066c00106dd030e6be8389168902fe0008029091228a205bc10300ea009202bc001005201dc2448057145102ce000868703b211da048c001039617ec6264017802e1592042c0db010a4d2c02885d4811700f41108b3101ea02da02bc33b00ad021606d80d5188e0964083405d81b61dd402e4079807e01e471980f11be901e67c68090807747342774039810a01e4000803b017214fc230851b007209a423f837d0316034c50483890272022c17940858076000403c80b90a7e119c15e8b9d0356021420980b3068e1262059c4eb0e1a00042b5834302520c941b481550792224a042c0790356000401d856b046e02e42338461173a000c1a3826903ca11fc33282b880f31c3401d817b0c3244fc2a28269007e207c1c693c7227611fa01dc619007601e400080b9018600d403c80010172000c13485f7000e096c02d850480f301e492b8619007e1b341348079221e14943868357066a1e1c09d859b0b4901e630c80010ad608dc01f910e80cb1fb419e843c80bf0c5c61f91c5036e1e6c3ef805f15be318c961880918ca147400b8c6123a6477a02fc3170a62174a02ed02d01b60354718928f1f150156081815880a7010413581a509c5013e1358110807700fc366403782e606f42328b870f361f7c9614035850a107c011c04d00790086037824c80370bac03c401389d600f2004c38700123a2c009802122f2203c12e801b00461b7437283b68047164c38f811900460d3c8bf402186ca0c045fe83bf03ca0152009c105270207449ce871f06ca01942cd91bf22a6432440e92890736081c02e8035000218740f2850102aa004c0108eb70486021a010c16b01c1004e010801306ca00049b9816b016500d68648365006a0d242a49372806b166c02e82072512019440e90c90e3e0d940d1850106924dcc017c5f502d6152a011c71f06ca15ec0d185010725002601a820f006e00ec00483871c8900260e88519041e07040f393cd07a2) (ReplayFast.packedGroup 6 0x260008003068e18640178005000e167400e80390c2a187402483ad057219940194005800a000c0008007003a186405480b1005e0d1c013842100124a740b3816f0a0a012c030801500a5002600183470692001405880a900de0034011822b005a187413482fd050201940e14005800600340008007003a44d418b8619000a01bc0178009009d001600280030022003400080070b3a007430c8223263e00bc1a392f1057208ac27086650105001e0518002800313c42fe800100f60142000c001000b0d240014001800644d4006800102420b3c023400180060d241a3800d000a022413f822b0082000400b809c800b000c006834902420d1c01c800b0456001c020806f0002061c0c88193012e03b40a881c3000a138c8c381fb00cd002e9e3800d05fa0b040f2863903fa13842808364800f00341a48121068e44d418b81f3045601bc005805f003e4e541b04003801e09a400180070036095412d80128037106401d40138c02000c9f68264800f004c0078269226a000c30c800704aa096c01f805d009a016c012850526e60acc0728076801f0f9c01c800e802700a401880390026006c00e802080530124038855d000d006e01c9135049a0124018861901ca00dc01f80bb0932006c02b8029086a03a42864037807e13e2009c26900620094024824d226a00e430c8013000e095401f880f09f2109407282b300e500c6126913500720f9c0a5803f0849004e1348601000601149f68068801f036400780128053119c00d4025804a38940148031248200f2018c0311c66034c7174031804a2cdc712402587b600c47128e330772130425d802522fa38ba014c00d0061008e89a87fe8043018c03c806b034e0574129400f803a18642ce80230832107c003802900b2008442f82050412003c02a825503c200dc072850500910086209859d004100a601184130b3a007403a80218a76199403f401d80da008403e800d069244d41a39387010a00741b2817b0415007603e800d010a01b41a3801d00420d942a580c90a9d00762ce85ff003a1c340148043034609a440e847f01a20202042c0a300fb01b42ff801d1a5a000a036c619005e0902010c5ff00ba00741f58021000500be036859d00ba01f41a484eb005e133c115808393ea01fe01581e4805f004413484130ba218541a38349057e01f420c859d09d60404267812903ca00ac0f2825b005e0cd203ec4130169017601084f10b3a4f349208007049a016c020816d02ca1604240811c80a7066412d8856802300641348349057e0d1c6bc80530d7a006c30e81210022066412d80d105460e3417c845a8023006413486010a0a0bfc181805d00220cb2000c001024900de000803680f300040de40638002119200ac01500c501de000808680eb000406740718002087a035c00102e501a6000806880c3000404a405f800201aa02ec00106b5015e000932880ab00040da4053800219d2028c00102f1013e0008114809300045ce4043802a111a019c015076500b600a81528057005421c4029802a02f2013c0150349006e00080b880330004138400b800206ea002c015005500062b9800b0002001405580a500e2005e0bf801589ee09a2005c083000200140379135002e006c1a387ff0456053400584a909d60ca2000c005062e036c000801506920d1c89a8019010600342d38121004e07b413484c701ee08940ff92ef08260934004402780024acc0028349068e006406e80d7001a4c7c013912104d244d418b80290ffe04ec0484029800a0d1c00c80dd04d2020c18b8053013611fc048402784fe08ac29581c706d50066002834706920afc00c8029004e09a2014c019014e02b4002834905a20afc1a3801503a209a401681ed098e00a40c68a57062a07fc11280f9000a0b44167832909e210349c74029802a00141a48347003200b40f684c704d2035c06e83a10de60b4416782bf00521aec357853f08360a34080871e8053074426b8298803300141a4801907421bcc1a3800104d200a401984c705fe0c0c1278011065a43d42854033803200141a486f3074200a4341826905a20b3c1ba8347142a000409a9287008a00cc180841b0bea0a6405086db189a072c5f5932f03061e6c39c805480671bcc000850f049d00a606e822300521604084402984d200141a3800105fe093c00892b304710066002834905a200a42a68121003100a61d680010e1e0014021834680330004387800506920b4416782bf01ba035c14c8365020246640754015802a06fc0008029091e0054002831719c62d0a00ac001005200549c28019017e35f4002831706a601da00cc48901850056019801904d211fc230843104d211fc16c80dd000200a412680150992031c002811f182e165c14c847d069100ce50a80330002001418b8b4f0a8247143cd87df03aa155a019c69303aa1a4c00080290092123c019804e809300040148005062e172c6754033800200a40248a150d2604b424480990df601445438b450066035c07f842f16910146002831719c50056249801480930124134404f800a0c5c09540498d2604b40008029091e122437d8693000a0c5c0958ce3150e2d14911813b00fa2d22023c317001100560028001002a017a013c24b018a035c05681ed098e009c41b863680870c9c0a78099065a0c0c263401b801a)) (q (ReplayFast.packedGroup 1 0xbc1a38009008243dc15a8194801300040018349068e0034004822b0506189414082fd0c3200bc00280070b3a007430e81e50056055497380490571) (ReplayFast.packedGroup 0 0xc8001006a0e1c000c00500060004003801d0c32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28646 : (runProg 6 (evenMask 217) (s28646,get4 s28646 0) p28646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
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
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6173 := (m.poolC false [17, 20] [30] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h40 h42 h44 h48 h70 h76 h84 h86 h88 h96 h104 h106 h114 h116 h124
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,Z7586,(R u1 Z3 1)⟩,⟨Z961,Z4871,Z961,Z961⟩,⟨Z1817,Z5554,Z1817,Z1817⟩,⟨(R u127 Z2841 127),(R Z6774 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z174,Z4138,Z7755,Z174⟩,⟨Z1264,(R (R Z5054 u76 76) u124 124),Z1264,Z1264⟩,⟨(R Z2028 u104 104),Z5966,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3152 127),Z7052,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z462,(R Z4378 u96 96),Z462,Z462⟩,⟨Z1376,(R (R Z5196 u84 84) u86 86),Z1376,Z1376⟩,⟨Z2327,Z6262,Z2327,Z2327⟩,⟨(R u63 Z3269 63),Z7194,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4628,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1510,(R Z5315 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2548 49),Z6554,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3575,Z7333,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3927,Z7641,(R u65 Z28 65)⟩,⟨Z1037,(R (R Z4924 u76 76) u84 84),Z1037,Z1037⟩,⟨(R Z1866 u104 104),(R Z5599 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2920 49),Z6817,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4190 u84 84) u86 86),(R Z7808 u44 44),(R u65 Z238 65)⟩,⟨Z1295,(R Z5079 u86 86),Z1295,Z1295⟩,⟨Z2121,Z6118,Z2121,Z2121⟩,⟨Z3200,Z7106,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),Z4460,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1400,(R Z5225 u84 84),Z1400,Z1400⟩,⟨(R u48 Z2351 48),Z6328,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3326,(R Z7233 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4734 u76 76) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1533,(R Z5353 u86 86),Z1533,Z1533⟩,⟨(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u124 124),Z6628,(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u124 124),(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u124 124)⟩,⟨Z3632,(R Z7357 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4040,Z7677,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1085,(R (R Z4955 u76 76) u96 96),Z1085,Z1085⟩,⟨Z1923,(R (R Z5715 u96 96) u124 124),Z1923,Z1923⟩,⟨Z2978,Z6840,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z320 15),(R Z4258 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1317,Z5115,Z1317,Z1317⟩,⟨(R u42 Z2156 42),Z6156,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3222,Z7131,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z646 79),(R Z4506 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5258 u84 84) u96 96),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2383,(R Z6430 u44 44),Z2383,Z2383⟩,⟨Z3464,Z7255,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4774 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1627 u24 24),(R Z5381 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2745 113),Z6696,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3691,Z7424,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4084 u76 76),Z7710,(R u65 Z128 65)⟩,⟨Z1168,(R (R Z5009 u76 76) u96 96),Z1168,Z1168⟩,⟨(R u70 Z1959 70),Z5780,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u127 Z3061 127),(R Z6877 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4308 u86 86) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1335,Z5156,Z1335,Z1335⟩,⟨Z2238,Z6202,Z2238,Z2238⟩,⟨(R u127 Z3251 127),Z7173,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z696 u6 6),Z4554,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1482,(R (R Z5283 u84 84) u124 124),Z1482,Z1482⟩,⟨(R u49 Z2515 49),Z6510,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3522,Z7288,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z4824 u124 124),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5429 u124 124),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2782,Z6748,Z2782,Z2782⟩,⟨Z3763,Z7449,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3866,Z7595,(R u1 Z8 1)⟩,⟨(R Z967 u84 84),Z4878,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1825 40),Z5561,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2850 127),Z6781,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4146 u96 96),(R Z7761 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨Z1282,(R Z5063 u84 84),Z1282,Z1282⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5990,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z3163 127),Z7062,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z491,Z4419,Z491,Z491⟩,⟨Z1383,(R (R Z5200 u84 84) u86 86),Z1383,Z1383⟩,⟨Z2338,(R Z6276 u44 44),Z2338,Z2338⟩,⟨(R u63 Z3273 63),Z7201,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4644 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1514,(R Z5328 u86 86),Z1514,Z1514⟩,⟨Z2594,Z6568,Z2594,Z2594⟩,⟨Z3594,Z7339,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u84 84),(R Z7647 u44 44),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z4929 u76 76) u84 84),Z1046,Z1046⟩,⟨Z1894,(R Z5615 u124 124),Z1894,Z1894⟩,⟨(R u49 Z2932 49),Z6821,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z282 70),(R Z4216 u84 84),(R Z7835 u44 44),(R u70 Z282 70)⟩,⟨Z1299,(R Z5085 u86 86),Z1299,Z1299⟩,⟨(R Z2133 u106 106),Z6126,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3210,Z7110,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z557 79),(R Z4470 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,(R Z5232 u84 84),Z1404,Z1404⟩,⟨(R u42 Z2355 42),Z6336,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3357,Z7238,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4740 u76 76) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5361 u86 86) u124 124),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2700,Z6660,Z2700,Z2700⟩,⟨Z3641,Z7375,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,Z7683,(R u65 Z70 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z4971 u76 76),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R u40 Z1927 40),(R (R Z5723 u96 96) u124 124),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2998,Z6846,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4270 u86 86) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1323,Z5128,Z1323,Z1323⟩,⟨(R (R Z2212 u44 44) u47 47),Z6170,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3226,Z7139,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z657 79),(R Z4518 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R Z5263 u84 84) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6442,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3489,Z7264,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4782 u84 84) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1631 u24 24),(R Z5387 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2767,Z6712,Z2767,Z2767⟩,⟨Z3719,Z7430,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R Z4092 u76 76),Z7728,Z141⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5016 u76 76),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u70 Z1969 70),Z5793,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z3084,Z7037,Z3084,Z3084⟩⟩,⟨⟨(R u1 Z426 1),Z4322,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1339,Z5162,Z1339,Z1339⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6216 u44 44),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3255 127),Z7178,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u70 Z706 70),Z4586,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1493,(R Z5289 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z6518,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3531,Z7295,Z3531,Z3531⟩⟩,⟨⟨Z922,Z4848,Z922,Z922⟩,⟨Z1765,Z5453,Z1765,Z1765⟩,⟨(R (R Z2801 u86 86) u114 114),Z6754,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3774,Z7459,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,Z7622,(R u65 Z20 65)⟩,⟨Z978,(R (R Z4904 u76 76) u84 84),Z978,Z978⟩,⟨Z1848,Z5580,Z1848,Z1848⟩,⟨(R u116 Z2886 116),Z6785,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u1 Z211 1),Z4160,Z7774,(R u1 Z211 1)⟩,⟨Z1287,(R (R Z5071 u84 84) u124 124),Z1287,Z1287⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6016,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z3175,Z7070,Z3175,Z3175⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4428 u96 96),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1390,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1390,Z1390⟩,⟨Z2342,Z6290,Z2342,Z2342⟩,⟨Z3317,(R Z7222 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),Z4692,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1518,(R (R Z5338 u86 86) u124 124),Z1518,Z1518⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6600,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3613,Z7344,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4006 u96 96),(R Z7655 u44 44),(R u1 Z39 1)⟩,⟨Z1069,(R (R Z4938 u76 76) u86 86),Z1069,Z1069⟩,⟨Z1900,(R (R Z5661 u96 96) u124 124),Z1900,Z1900⟩,⟨(R u113 Z2947 113),Z6827,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 Z291 70),(R Z4234 u84 84),(R Z7845 u44 44),(R u70 Z291 70)⟩,⟨Z1303,Z5089,Z1303,Z1303⟩,⟨(R u42 Z2142 42),Z6136,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3214,Z7116,Z3214,Z3214⟩⟩,⟨⟨(R Z590 u44 44),Z4482,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1408,(R Z5237 u84 84),Z1408,Z1408⟩,⟨(R u48 (R u42 Z2361 42) 48),Z6404,(R u48 (R u42 Z2361 42) 48),(R u48 (R u42 Z2361 42) 48)⟩,⟨Z3437,Z7244,Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4756,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1553,(R (R Z5367 u86 86) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2727 113),Z6672,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3649,(R Z7390 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4058 u76 76) u86 86),Z7689,(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R Z4982 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1935 40),(R (R Z5750 u96 96) u124 124),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z3016 u106 106) u114 114),Z6855,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4278 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1327,(R Z5139 u96 96),Z1327,Z1327⟩,⟨Z2219,Z6184,Z2219,Z2219⟩,⟨(R u63 Z3232 63),(R Z7158 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,(R Z4532 u96 96),Z669,Z669⟩,⟨Z1464,(R Z5269 u84 84),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6452,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3496,Z7271,Z3496,Z3496⟩⟩,⟨⟨Z875,(R Z4789 u86 86),Z875,Z875⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5395 u86 86) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2773,Z6738,Z2773,Z2773⟩,⟨Z3735,Z7435,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4116 u76 76) u124 124),Z7737,Z160⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5023 u76 76),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u40 Z1978 40),Z5810,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z3096 u44 44) u52 52),Z7042,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z441 65),Z4334,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,Z5169,Z1345,Z1345⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),Z6230,(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u127 Z3259 127),Z7184,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u70 Z712 70),Z4604,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1497,(R Z5300 u84 84),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z6532,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3543,Z7299,Z3543,Z3543⟩⟩,⟨⟨Z934,(R (R Z4857 u96 96) u124 124),Z934,Z934⟩,⟨Z1796,Z5520,Z1796,Z1796⟩,⟨Z2806,Z6760,Z2806,Z2806⟩,⟨Z3817,(R Z7481 u44 44),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,Z7633,(R u65 Z24 65)⟩,⟨Z1023,(R Z4916 u76 76),Z1023,Z1023⟩,⟨(R u116 Z1858 116),Z5589,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6791,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4180,Z7792,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1291,(R Z5075 u86 86),Z1291,Z1291⟩,⟨(R u40 Z2053 40),Z6106,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3194,Z7096,Z3194,Z3194⟩⟩,⟨⟨Z512,Z4438,Z512,Z512⟩,⟨Z1395,(R Z5213 u84 84),Z1395,Z1395⟩,⟨Z2347,Z6306,Z2347,Z2347⟩,⟨Z3322,Z7227,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z751 79),(R Z4724 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1522,(R Z5343 u86 86),Z1522,Z1522⟩,⟨(R u113 Z2635 113),Z6616,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3617,Z7351,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4020,Z7665,(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1074 u86 86),(R (R Z4944 u76 76) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1918,(R Z5708 u96 96),Z1918,Z1918⟩,⟨(R u113 Z2956 113),Z6831,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R Z4250 u84 84),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1307,Z5107,Z1307,Z1307⟩,⟨(R u42 Z2146 42),Z6148,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3218,Z7126,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z622 15),Z4494,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1412,(R (R Z5247 u84 84) u96 96),Z1412,Z1412⟩,⟨(R u42 Z2365 42),Z6416,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3456,Z7249,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z786 79),Z4767,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5372 u86 86) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6684 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,Z7411,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4074 u76 76),(R Z7700 u44 44),(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),(R Z4993 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1955,Z5758,Z1955,Z1955⟩,⟨(R u63 Z3025 63),Z6870,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4296 u86 86),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1331,Z5148,Z1331,Z1331⟩,⟨Z2230,Z6192,Z2230,Z2230⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7165 u44 44),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4544 u96 96),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1478,(R Z5277 u84 84),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R Z6476 u44 44),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3514,Z7282,Z3514,Z3514⟩⟩,⟨⟨Z886,(R Z4796 u86 86),Z886,Z886⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5415 u86 86) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2777,(R Z6743 u44 44),Z2777,Z2777⟩,⟨Z3758,Z7442,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z164,(R Z4126 u86 86),Z7744,Z164⟩,⟨Z1259,(R Z5028 u76 76),Z1259,Z1259⟩,⟨Z2016,(R Z5868 u124 124),Z2016,Z2016⟩,⟨(R u63 Z3127 63),Z7047,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4360,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,(R Z5192 u124 124),Z1366,Z1366⟩,⟨(R Z2318 u47 47),Z6246,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3265 63),Z7190,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z716,(R Z4616 u124 124),Z716,Z716⟩,⟨Z1503,(R (R Z5310 u84 84) u124 124),Z1503,Z1503⟩,⟨(R u113 Z2539 113),Z6546,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3560,Z7321,Z3560,Z3560⟩⟩,⟨⟨Z940,Z4863,Z940,Z940⟩,⟨Z1812,(R (R Z5540 u96 96) u124 124),Z1812,Z1812⟩,⟨(R u63 Z2826 63),Z6768,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3832,Z7576,Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z7587,(R u1 Z4 1)⟩,⟨(R Z964 u84 84),Z4873,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1818,(R Z5557 u124 124),Z1818,Z1818⟩,⟨(R u127 Z2846 127),Z6777,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4140,Z7757,(R (R Z188 u76 76) u84 84)⟩,⟨Z1265,(R (R Z5057 u84 84) u86 86),Z1265,Z1265⟩,⟨Z2029,Z5970,Z2029,Z2029⟩,⟨(R u127 Z3153 127),Z7053,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4390,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1377,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1377,Z1377⟩,⟨Z2328,Z6270,Z2328,Z2328⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7197 u44 44),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4632,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1511,(R (R Z5316 u86 86) u96 96),Z1511,Z1511⟩,⟨(R u49 Z2549 49),Z6556,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3578,Z7334,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3931 u96 96),Z7642,(R u65 Z29 65)⟩,⟨Z1038,(R (R (R Z4926 u76 76) u84 84) u96 96),Z1038,Z1038⟩,⟨Z1871,(R Z5600 u96 96),Z1871,Z1871⟩,⟨(R u49 Z2921 49),Z6818,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4206 u84 84),(R Z7810 u44 44),(R u65 Z239 65)⟩,⟨Z1296,(R Z5080 u86 86),Z1296,Z1296⟩,⟨Z2122,Z6120,Z2122,Z2122⟩,⟨Z3201,Z7107,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z551 79),(R Z4464 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1401,(R Z5226 u84 84),Z1401,Z1401⟩,⟨(R u48 Z2352 48),(R Z6330 u44 44),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3351,Z7234,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4735 u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1536,(R Z5354 u86 86),Z1536,Z1536⟩,⟨(R u116 (R (R Z2696 u84 84) u114 114) 116),(R Z6654 u44 44),(R u116 (R (R Z2696 u84 84) u114 114) 116),(R u116 (R (R Z2696 u84 84) u114 114) 116)⟩,⟨Z3633,Z7360,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4042 u124 124),(R Z7678 u44 44),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1094,(R Z4957 u76 76),Z1094,Z1094⟩,⟨Z1924,(R Z5716 u96 96),Z1924,Z1924⟩,⟨(R u42 Z2981 42),Z6842,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4262 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1318,Z5118,Z1318,Z1318⟩,⟨Z2189,Z6162,Z2189,Z2189⟩,⟨Z3223,(R Z7132 u44 44),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z647 79),(R Z4508 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z5259 u84 84) u96 96),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2384,(R Z6432 u44 44),Z2384,Z2384⟩,⟨Z3465,Z7256,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4775 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1628 u24 24),(R Z5382 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2750,Z6698,Z2750,Z2750⟩,⟨Z3694,Z7425,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4086 u76 76),(R Z7723 u44 44),(R u65 Z129 65)⟩,⟨Z1171,(R (R (R Z5010 u76 76) u96 96) u124 124),Z1171,Z1171⟩,⟨(R u70 Z1960 70),(R Z5786 u124 124),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u127 Z3062 127),Z6879,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4310 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1336,Z5157,Z1336,Z1336⟩,⟨Z2240,Z6210,Z2240,Z2240⟩,⟨(R u127 Z3252 127),Z7175,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z697 u6 6),Z4560,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1483,(R Z5284 u84 84),Z1483,Z1483⟩,⟨(R u49 Z2518 49),Z6512,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3524,Z7289,Z3524,Z3524⟩⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z4827 u96 96),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R Z1760 u106 106),Z5430,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2787,Z6749,Z2787,Z2787⟩,⟨Z3764,Z7451,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,Z7596,(R u1 Z12 1)⟩,⟨Z969,Z4880,Z969,Z969⟩,⟨(R u40 Z1831 40),(R Z5564 u124 124),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u127 Z2852 127),Z6782,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4148 u96 96),(R Z7762 u44 44),(R (R Z192 u76 76) u84 84)⟩,⟨Z1283,(R Z5064 u84 84),Z1283,Z1283⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6006,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z3164 127),(R Z7063 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z502,Z4422,Z502,Z502⟩,⟨Z1387,(R (R Z5202 u84 84) u86 86),Z1387,Z1387⟩,⟨Z2339,Z6278,Z2339,Z2339⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7215,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4646,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1515,(R (R Z5329 u86 86) u96 96),Z1515,Z1515⟩,⟨(R u49 Z2610 49),Z6580,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,Z7341,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3998,Z7648,(R u65 Z34 65)⟩,⟨Z1048,(R (R Z4931 u76 76) u84 84),Z1048,Z1048⟩,⟨Z1896,(R Z5630 u124 124),Z1896,Z1896⟩,⟨(R u113 Z2940 113),Z6823,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4218 u84 84),(R Z7836 u44 44),(R u70 Z284 70)⟩,⟨Z1300,(R (R Z5086 u86 86) u124 124),Z1300,Z1300⟩,⟨(R Z2134 u106 106),Z6130,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3211,Z7112,Z3211,Z3211⟩⟩,⟨⟨(R Z562 u76 76),(R Z4472 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1405,(R (R Z5233 u84 84) u124 124),Z1405,Z1405⟩,⟨Z2358,Z6342,Z2358,Z2358⟩,⟨Z3359,Z7239,Z3359,Z3359⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4742 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1549 u96 96),(R (R Z5363 u86 86) u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2706 49),Z6666,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,Z7386,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4050 u76 76),Z7684,(R u65 Z71 65)⟩,⟨Z1129,(R (R Z4977 u76 76) u124 124),Z1129,Z1129⟩,⟨Z1929,(R Z5724 u96 96),Z1929,Z1929⟩,⟨(R (R (R Z3012 u106 106) u114 114) u124 124),Z6847,(R (R (R Z3012 u106 106) u114 114) u124 124),(R (R (R Z3012 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4271 u86 86) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1324,(R Z5136 u124 124),Z1324,Z1324⟩,⟨(R Z2215 u47 47),Z6173,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3227,Z7144,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z658 79),(R Z4520 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1447,(R (R Z5265 u84 84) u96 96),Z1447,Z1447⟩,⟨(R (R Z2397 u106 106) u112 112),Z6444,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3491,(R Z7267 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4785 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5388 u86 86) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2768,Z6731,Z2768,Z2768⟩,⟨Z3722,Z7432,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z149,(R Z4098 u76 76),Z7729,Z149⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5018 u76 76),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u70 Z1970 70),(R Z5794 u124 124),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R (R Z3092 u44 44) u52 52),Z7038,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4326 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1340,(R Z5163 u124 124),Z1340,Z1340⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),Z6218,(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u127 Z3256 127),Z7179,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z707,Z4592,Z707,Z707⟩,⟨Z1494,(R (R Z5290 u84 84) u124 124),Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z6520,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3536,Z7296,Z3536,Z3536⟩⟩,⟨⟨Z923,(R Z4849 u96 96),Z923,Z923⟩,⟨Z1788,Z5509,Z1788,Z1788⟩,⟨(R (R Z2802 u86 86) u114 114),Z6755,(R (R Z2802 u86 86) u114 114),(R (R Z2802 u86 86) u114 114)⟩,⟨Z3810,(R Z7463 u44 44),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R Z7626 u44 44),(R u65 Z21 65)⟩,⟨Z984,(R (R Z4905 u76 76) u86 86),Z984,Z984⟩,⟨(R u116 Z1852 116),(R Z5584 u124 124),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u88 Z2889 88),Z6787,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z213 1),Z4168,Z7786,(R u1 Z213 1)⟩,⟨Z1288,(R Z5072 u84 84),Z1288,Z1288⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6022,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z3177,Z7072,Z3177,Z3177⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4432,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1392,(R (R Z5207 u84 84) u86 86),Z1392,Z1392⟩,⟨Z2343,Z6292,Z2343,Z2343⟩,⟨Z3318,Z7223,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),Z4700,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1519,(R Z5339 u86 86),Z1519,Z1519⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6608,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3614,Z7345,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4008 u96 96),Z7658,(R u1 Z43 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z4941 u76 76) u86 86) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1905,(R Z5662 u96 96),Z1905,Z1905⟩,⟨(R u113 Z2952 113),Z6828,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4242 u84 84),(R Z7848 u44 44),(R (R u70 Z294 70) u86 86)⟩,⟨Z1304,(R Z5091 u96 96),Z1304,Z1304⟩,⟨(R u42 Z2143 42),Z6138,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3215,Z7117,Z3215,Z3215⟩⟩,⟨⟨(R Z591 u44 44),Z4484,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1409,(R Z5238 u84 84),Z1409,Z1409⟩,⟨(R u48 Z2362 48),Z6406,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3446,Z7246,Z3446,Z3446⟩⟩,⟨⟨(R u15 Z766 15),(R Z4757 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5368 u86 86) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2731 113),(R Z6674 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3651,(R Z7391 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4060 u76 76) u86 86),(R Z7692 u44 44),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z4983 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1936 40),(R Z5751 u96 96),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R (R Z3017 u106 106) u114 114) u124 124),(R Z6858 u44 44),(R (R (R Z3017 u106 106) u114 114) u124 124),(R (R (R Z3017 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z349,(R Z4282 u86 86),Z349,Z349⟩,⟨Z1328,(R Z5143 u96 96),Z1328,Z1328⟩,⟨Z2224,Z6186,Z2224,Z2224⟩,⟨(R u63 Z3233 63),Z7159,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,(R Z4534 u96 96),Z671,Z671⟩,⟨Z1465,(R Z5271 u84 84),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6454,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3498,(R Z7278 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z876,(R Z4790 u86 86),Z876,Z876⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5396 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2774,Z6739,Z2774,Z2774⟩,⟨Z3737,Z7436,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z161,(R Z4118 u76 76),Z7739,Z161⟩,⟨Z1235,(R Z5024 u76 76),Z1235,Z1235⟩,⟨(R u40 Z1981 40),(R Z5814 u124 124),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R (R Z3097 u44 44) u52 52),Z7043,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z446 65),Z4338,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5184,Z1355,Z1355⟩,⟨Z2295,Z6232,Z2295,Z2295⟩,⟨(R u127 Z3260 127),Z7186,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z713,Z4610,Z713,Z713⟩,⟨Z1499,(R (R Z5301 u84 84) u124 124),Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z6534,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3553,(R Z7302 u44 44),Z3553,Z3553⟩⟩,⟨⟨Z935,(R Z4858 u96 96),Z935,Z935⟩,⟨Z1797,(R Z5530 u124 124),Z1797,Z1797⟩,⟨(R u63 Z2814 63),Z6762,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3823,Z7484,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,Z7635,(R u65 Z25 65)⟩,⟨Z1025,(R Z4920 u76 76),Z1025,Z1025⟩,⟨Z1859,(R Z5596 u124 124),Z1859,Z1859⟩,⟨(R u88 Z2900 88),Z6792,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4184 u124 124),Z7793,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1292,(R Z5076 u86 86),Z1292,Z1292⟩,⟨Z2083,Z6108,Z2083,Z2083⟩,⟨Z3195,Z7097,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z518 15),Z4440,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1397,(R Z5216 u84 84),Z1397,Z1397⟩,⟨Z2348,Z6310,Z2348,Z2348⟩,⟨Z3323,Z7228,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z752 79),Z4728,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1525,(R Z5349 u86 86),Z1525,Z1525⟩,⟨(R u113 Z2636 113),Z6622,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,Z7353,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4026,Z7666,(R u65 Z63 65)⟩,⟨Z1075,(R (R Z4949 u76 76) u86 86),Z1075,Z1075⟩,⟨Z1919,(R Z5709 u96 96),Z1919,Z1919⟩,⟨(R u113 Z2958 113),(R Z6834 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4252 u84 84),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1308,Z5112,Z1308,Z1308⟩,⟨(R u42 Z2153 42),(R Z6150 u44 44),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3219,Z7127,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z634 15),Z4496,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1413,(R Z5248 u84 84),Z1413,Z1413⟩,⟨(R u42 Z2366 42),Z6420,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3458,Z7251,Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4768 u84 84) u86 86),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5373 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),(R Z6686 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3668,Z7413,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4076 u76 76),Z7703,(R u65 Z118 65)⟩,⟨(R u88 Z1161 88),(R (R Z5002 u76 76) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1956,Z5760,Z1956,Z1956⟩,⟨(R u63 Z3037 63),Z6872,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4302 u86 86),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1332,Z5149,Z1332,Z1332⟩,⟨Z2235,Z6194,Z2235,Z2235⟩,⟨(R u127 Z3248 127),(R Z7166 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4548 u96 96) u124 124),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1479,(R Z5279 u84 84),Z1479,Z1479⟩,⟨(R u49 Z2510 49),Z6478,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3515,(R Z7283 u44 44),Z3515,Z3515⟩⟩,⟨⟨Z887,(R (R Z4797 u86 86) u124 124),Z887,Z887⟩,⟨Z1712,(R (R Z5417 u86 86) u124 124),Z1712,Z1712⟩,⟨Z2778,Z6744,Z2778,Z2778⟩,⟨Z3759,Z7444,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z165,(R Z4127 u86 86),Z7746,Z165⟩,⟨Z1260,(R Z5033 u76 76),Z1260,Z1260⟩,⟨(R Z2024 u104 104),Z5958,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3128 63),(R Z7048 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R (R Z5193 u84 84) u86 86),Z1369,Z1369⟩,⟨(R Z2319 u47 47),Z6250,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3266 63),Z7191,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u70 Z717 70),Z4618,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1504,(R Z5311 u84 84),Z1504,Z1504⟩,⟨(R (R u113 Z2540 113) u114 114),Z6548,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3561,Z7330,Z3561,Z3561⟩⟩,⟨⟨Z941,Z4865,Z941,Z941⟩,⟨Z1813,(R Z5541 u96 96),Z1813,Z1813⟩,⟨(R u127 Z2834 127),Z6769,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3847,Z7577,Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,Z7588,(R u1 Z5 1)⟩,⟨(R Z965 u84 84),(R Z4874 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1819 40),Z5558,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2847 127),Z6778,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z189 u76 76),Z4142,Z7758,(R Z189 u76 76)⟩,⟨Z1267,(R Z5059 u84 84),Z1267,Z1267⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5982,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u127 Z3154 127),Z7056,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4414 u124 124),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1381,(R (R Z5198 u84 84) u86 86),Z1381,Z1381⟩,⟨Z2329,Z6272,Z2329,Z2329⟩,⟨(R u63 Z3271 63),Z7198,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4640,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1512,(R Z5318 u86 86),Z1512,Z1512⟩,⟨(R u49 Z2550 49),Z6562,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3589,Z7335,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3955,Z7644,(R u65 Z30 65)⟩,⟨Z1044,(R (R Z4927 u76 76) u84 84),Z1044,Z1044⟩,⟨Z1873,(R Z5605 u96 96),Z1873,Z1873⟩,⟨(R u49 Z2927 49),Z6819,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z4210 u84 84) u96 96),Z7814,(R u70 Z275 70)⟩,⟨Z1297,(R Z5082 u86 86),Z1297,Z1297⟩,⟨(R Z2130 u106 106),Z6122,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3208,Z7108,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),Z4466,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1402,(R Z5227 u84 84),Z1402,Z1402⟩,⟨(R u42 Z2353 42),(R Z6332 u44 44),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3352,Z7236,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z759 15),(R Z4737 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1545,(R Z5358 u86 86),Z1545,Z1545⟩,⟨(R (R u116 (R (R Z2697 u84 84) u114 114) 116) u124 124),(R Z6656 u44 44),(R (R u116 (R (R Z2697 u84 84) u114 114) 116) u124 124),(R (R u116 (R (R Z2697 u84 84) u114 114) 116) u124 124)⟩,⟨Z3635,Z7361,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4044 u124 124),(R Z7680 u44 44),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z4968 u76 76) u96 96),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R u40 Z1925 40),(R Z5717 u96 96),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u42 Z2984 42),(R Z6843 u44 44),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4266 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1320,(R Z5125 u124 124),Z1320,Z1320⟩,⟨(R (R Z2210 u44 44) u47 47),Z6166,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3224,Z7133,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z648 79),Z4510,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5260 u84 84) u96 96),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2394,Z6434,Z2394,Z2394⟩,⟨Z3467,(R Z7260 u44 44),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4776 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1629,(R Z5384 u86 86),Z1629,Z1629⟩,⟨Z2753,Z6700,Z2753,Z2753⟩,⟨Z3696,Z7428,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4088 u76 76),(R Z7725 u44 44),(R u65 Z130 65)⟩,⟨Z1181,(R Z5012 u76 76),Z1181,Z1181⟩,⟨Z1967,Z5787,Z1967,Z1967⟩,⟨(R u127 Z3063 127),Z6880,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4312 u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1337,Z5159,Z1337,Z1337⟩,⟨Z2241,Z6212,Z2241,Z2241⟩,⟨(R u127 Z3253 127),Z7176,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u70 Z702 70),Z4568,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1490,(R Z5286 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R Z6514 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3527,Z7292,Z3527,Z3527⟩⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R Z4836 u124 124),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5432 u96 96),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2793,Z6752,Z2793,Z2793⟩,⟨Z3765,Z7452,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,Z7604,(R u1 Z18 1)⟩,⟨Z972,(R Z4881 u124 124),Z972,Z972⟩,⟨Z1846,(R Z5575 u124 124),Z1846,Z1846⟩,⟨Z2859,Z6783,Z2859,Z2859⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4156,Z7765,(R (R Z193 u76 76) u84 84)⟩,⟨Z1285,(R Z5065 u84 84),Z1285,Z1285⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6010 u44 44),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z3165 127),Z7066,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4424,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1388,(R (R Z5203 u84 84) u86 86),Z1388,Z1388⟩,⟨Z2340,Z6280,Z2340,Z2340⟩,⟨(R u127 Z3292 127),Z7216,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4648,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1516,(R Z5330 u86 86),Z1516,Z1516⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6584 u44 44),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3598,Z7342,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4002,Z7650,(R u1 Z37 1)⟩,⟨Z1063,(R (R Z4934 u76 76) u84 84),Z1063,Z1063⟩,⟨Z1897,(R Z5653 u96 96),Z1897,Z1897⟩,⟨(R u113 Z2943 113),(R Z6824 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 Z286 70),(R Z4222 u84 84),Z7839,(R u70 Z286 70)⟩,⟨Z1301,(R Z5087 u86 86),Z1301,Z1301⟩,⟨Z2135,Z6132,Z2135,Z2135⟩,⟨Z3212,(R Z7113 u44 44),Z3212,Z3212⟩⟩,⟨⟨Z579,Z4478,Z579,Z579⟩,⟨Z1406,(R Z5235 u84 84),Z1406,Z1406⟩,⟨(R u48 (R u42 Z2359 42) 48),Z6346,(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨Z3418,Z7240,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4749 u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5364 u86 86) u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2707 49),Z6668,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,Z7387,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,(R Z4052 u76 76),Z7687,Z88⟩,⟨Z1141,(R Z4979 u76 76),Z1141,Z1141⟩,⟨Z1930,(R Z5729 u96 96),Z1930,Z1930⟩,⟨(R (R Z3013 u114 114) u124 124),(R Z6851 u44 44),(R (R Z3013 u114 114) u124 124),(R (R Z3013 u114 114) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4274 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1325,Z5137,Z1325,Z1325⟩,⟨Z2217,Z6174,Z2217,Z2217⟩,⟨Z3228,Z7146,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z659 79),(R Z4522 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1452,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1452,Z1452⟩,⟨(R Z2398 u112 112),Z6446,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3493,Z7268,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4786 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5389 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2769,Z6733,Z2769,Z2769⟩,⟨Z3724,Z7433,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z158,(R Z4100 u76 76),Z7735,Z158⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5019 u76 76) u124 124),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z1971 u104 104),Z5804,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z3094 u44 44),Z7040,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4328 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z5164,Z1341,Z1341⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6220,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3257 127),Z7180,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4598,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1495,(R Z5291 u84 84),Z1495,Z1495⟩,⟨(R u113 Z2533 113),Z6526,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3538,Z7297,Z3538,Z3538⟩⟩,⟨⟨Z924,(R Z4850 u96 96),Z924,Z924⟩,⟨Z1789,(R Z5510 u96 96),Z1789,Z1789⟩,⟨(R (R Z2804 u86 86) u114 114),Z6756,(R (R Z2804 u86 86) u114 114),(R (R Z2804 u86 86) u114 114)⟩,⟨Z3813,Z7466,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,Z7629,(R u65 Z22 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R Z4910 u76 76) u96 96),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1853,(R Z5586 u124 124),Z1853,Z1853⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6788 u44 44),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4170,(R Z7787 u44 44),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1289,(R Z5073 u86 86),Z1289,Z1289⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6102,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3186,Z7081,Z3186,Z3186⟩⟩,⟨⟨(R Z510 u106 106),Z4434,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1393,(R (R Z5211 u84 84) u96 96),Z1393,Z1393⟩,⟨Z2344,Z6298,Z2344,Z2344⟩,⟨Z3319,Z7225,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z749 79),(R Z4704 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1520,(R Z5340 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2633 113),(R Z6610 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,(R Z7348 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4012,Z7659,(R u1 Z44 1)⟩,⟨(R Z1071 u86 86),(R (R Z4942 u76 76) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1906,Z5671,Z1906,Z1906⟩,⟨(R u113 Z2953 113),Z6829,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z295 70),(R (R Z4246 u84 84) u124 124),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1305,Z5102,Z1305,Z1305⟩,⟨(R u42 Z2144 42),Z6140,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3216,Z7118,Z3216,Z3216⟩⟩,⟨⟨Z618,Z4490,Z618,Z618⟩,⟨Z1410,(R Z5241 u84 84),Z1410,Z1410⟩,⟨(R u48 Z2363 48),Z6408,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3451,Z7247,Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4758,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5370 u86 86) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2732 113),(R Z6676 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3661,Z7393,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4070 u76 76),Z7693,(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),(R Z4988 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z1938 40),Z5753,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z3018,Z6861,Z3018,Z3018⟩⟩,⟨⟨Z353,(R Z4290 u86 86),Z353,Z353⟩,⟨Z1329,(R (R Z5146 u96 96) u124 124),Z1329,Z1329⟩,⟨Z2225,Z6189,Z2225,Z2225⟩,⟨(R u63 Z3237 63),Z7162,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z683,(R Z4536 u96 96),Z683,Z683⟩,⟨Z1470,(R (R Z5275 u84 84) u124 124),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6470,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3500,Z7279,Z3500,Z3500⟩⟩,⟨⟨Z877,(R Z4791 u86 86),Z877,Z877⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5405 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2775,Z6740,Z2775,Z2775⟩,⟨Z3739,(R Z7439 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z162,(R Z4120 u76 76),Z7740,Z162⟩,⟨Z1256,(R Z5026 u76 76),Z1256,Z1256⟩,⟨(R u40 Z1983 40),Z5831,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z3124,Z7044,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4340,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5185 u124 124),Z1356,Z1356⟩,⟨Z2300,Z6234,Z2300,Z2300⟩,⟨(R u127 Z3261 127),Z7187,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u70 Z714 70),Z4612,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1500,(R Z5304 u84 84),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6538,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3557,Z7305,Z3557,Z3557⟩⟩,⟨⟨Z937,Z4859,Z937,Z937⟩,⟨Z1798,Z5531,Z1798,Z1798⟩,⟨(R u63 Z2815 63),Z6763,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3829,Z7567,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3903,(R Z7638 u44 44),(R u65 Z26 65)⟩,⟨Z1026,(R (R (R Z4921 u76 76) u84 84) u86 86),Z1026,Z1026⟩,⟨(R u116 Z1860 116),Z5597,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6808,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u65 Z232 65),Z4186,Z7804,(R u65 Z232 65)⟩,⟨Z1293,(R (R Z5077 u86 86) u96 96),Z1293,Z1293⟩,⟨(R u42 Z2084 42),Z6110,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3196,Z7101,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z519 15),Z4450,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1398,(R Z5223 u84 84),Z1398,Z1398⟩,⟨(R u48 (R u42 Z2349 42) 48),Z6318,(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨Z3324,Z7229,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z753 79),(R Z4732 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1526,(R (R Z5350 u86 86) u124 124),Z1526,Z1526⟩,⟨(R u116 Z2679 116),Z6624,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3619,Z7354,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4028,Z7674,(R u65 Z64 65)⟩,⟨Z1081,(R (R (R Z4950 u76 76) u86 86) u124 124),Z1081,Z1081⟩,⟨Z1920,(R Z5712 u96 96),Z1920,Z1920⟩,⟨Z2965,Z6837,Z2965,Z2965⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R Z4254 u86 86),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1311,(R Z5113 u124 124),Z1311,Z1311⟩,⟨(R u42 Z2154 42),(R Z6152 u44 44),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3220,Z7128,Z3220,Z3220⟩⟩,⟨⟨Z643,Z4502,Z643,Z643⟩,⟨Z1414,(R Z5249 u84 84),Z1414,Z1414⟩,⟨(R u42 Z2367 42),Z6426,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3460,(R Z7252 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z811,(R Z4770 u84 84),Z811,Z811⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5374 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R Z6688 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3689,Z7422,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4078 u76 76) u96 96),(R Z7707 u44 44),(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),(R (R Z5003 u76 76) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u70 Z1957 70),Z5763,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u127 Z3056 127),Z6873,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4304 u86 86),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1333,Z5152,Z1333,Z1333⟩,⟨Z2236,Z6196,Z2236,Z2236⟩,⟨(R u127 Z3249 127),Z7169,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,(R Z4550 u96 96),Z694,Z694⟩,⟨Z1480,(R Z5280 u84 84),Z1480,Z1480⟩,⟨(R u49 Z2511 49),Z6480,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3517,(R Z7285 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z888,(R Z4798 u86 86),Z888,Z888⟩,⟨Z1735,Z5418,Z1735,Z1735⟩,⟨Z2779,Z6746,Z2779,Z2779⟩,⟨Z3760,Z7445,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z166,Z4130,Z7747,Z166⟩,⟨Z1261,(R (R Z5034 u76 76) u124 124),Z1261,Z1261⟩,⟨(R Z2025 u104 104),Z5962,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3140 63),Z7049,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,Z4368,Z455,Z455⟩,⟨Z1371,(R (R Z5194 u84 84) u86 86),Z1371,Z1371⟩,⟨(R Z2321 u47 47),Z6254,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7192,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z720,Z4620,Z720,Z720⟩,⟨Z1508,(R (R Z5312 u84 84) u124 124),Z1508,Z1508⟩,⟨(R u49 Z2546 49),(R Z6550 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3566,Z7331,Z3566,Z3566⟩⟩,⟨⟨Z943,Z4867,Z943,Z943⟩,⟨Z1814,(R Z5549 u124 124),Z1814,Z1814⟩,⟨(R u127 Z2837 127),Z6770,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3854,Z7578,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z7589,(R u1 Z6 1)⟩,⟨(R Z966 u84 84),Z4875,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,Z5560,Z1822,Z1822⟩,⟨(R u127 Z2849 127),Z6780,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z190 u84 84),Z4144,(R Z7759 u44 44),(R Z190 u84 84)⟩,⟨Z1273,(R (R Z5062 u84 84) u96 96),Z1273,Z1273⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5986,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u127 Z3162 127),Z7058,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z480,(R Z4416 u124 124),Z480,Z480⟩,⟨Z1382,(R (R Z5199 u84 84) u86 86),Z1382,Z1382⟩,⟨Z2330,(R Z6274 u44 44),Z2330,Z2330⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7200,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4642 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1513,(R Z5327 u86 86),Z1513,Z1513⟩,⟨(R u49 Z2551 49),Z6566,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3591,(R Z7338 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3976 u76 76),Z7646,(R u65 Z31 65)⟩,⟨Z1045,(R (R Z4928 u76 76) u84 84),Z1045,Z1045⟩,⟨Z1892,(R (R Z5606 u96 96) u124 124),Z1892,Z1892⟩,⟨(R u49 Z2930 49),Z6820,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z4212 u84 84) u96 96),(R Z7833 u44 44),(R u70 Z277 70)⟩,⟨Z1298,(R Z5083 u86 86),Z1298,Z1298⟩,⟨(R Z2131 u106 106),Z6124,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3209,Z7109,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),Z4468,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1403,(R Z5229 u84 84),Z1403,Z1403⟩,⟨(R u42 Z2354 42),Z6334,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3353,Z7237,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z760 15),(R Z4738 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5360 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u124 124),Z6658,(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u124 124),(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u124 124)⟩,⟨Z3639,Z7368,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R Z7681 u44 44),(R u65 Z69 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4970 u76 76),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u40 Z1926 40),(R Z5722 u96 96),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2987,Z6844,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z335 79),(R Z4267 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1321,(R Z5127 u96 96),Z1321,Z1321⟩,⟨(R (R Z2211 u44 44) u47 47),Z6168,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3225,Z7136,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z656 79),Z4512,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R Z5262 u84 84) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6436,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3488,Z7263,Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4778 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1630 u24 24),(R Z5385 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2766,Z6710,Z2766,Z2766⟩,⟨Z3718,(R Z7429 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z139,(R Z4090 u76 76),(R Z7726 u44 44),Z139⟩,⟨(R u88 Z1218 88),(R Z5013 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u70 Z1968 70),Z5790,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R Z3068 u124 124),Z6883,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z423 1),Z4314,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1338,Z5160,Z1338,Z1338⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6214 u44 44),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R u127 Z3254 127),Z7177,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4584 u124 124),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1491,(R Z5287 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R Z6516 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3528,Z7294,Z3528,Z3528⟩⟩,⟨⟨Z917,(R Z4838 u96 96),Z917,Z917⟩,⟨(R (R Z1763 u106 106) u114 114),Z5438,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R Z2800 u114 114),Z6753,(R Z2800 u114 114),(R Z2800 u114 114)⟩,⟨Z3773,(R Z7456 u44 44),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,Z7611,(R u65 Z19 65)⟩,⟨Z973,Z4897,Z973,Z973⟩,⟨(R u116 Z1847 116),(R Z5579 u124 124),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6784,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z194,Z4158,Z7768,Z194⟩,⟨Z1286,(R Z5070 u84 84),Z1286,Z1286⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6012 u44 44),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u127 Z3166 127),Z7067,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4426 u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1389,(R (R Z5205 u84 84) u86 86),Z1389,Z1389⟩,⟨Z2341,Z6286,Z2341,Z2341⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7217,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z746 79),Z4684,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1517,(R Z5337 u86 86),Z1517,Z1517⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6588,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3602,Z7343,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4004,Z7651,(R u1 Z38 1)⟩,⟨Z1064,(R (R (R Z4935 u76 76) u84 84) u124 124),Z1064,Z1064⟩,⟨Z1899,(R Z5654 u96 96),Z1899,Z1899⟩,⟨(R u113 Z2946 113),Z6825,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 Z288 70),(R Z4230 u84 84),(R Z7844 u44 44),(R u70 Z288 70)⟩,⟨Z1302,Z5088,Z1302,Z1302⟩,⟨(R u42 Z2141 42),Z6134,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3213,Z7114,Z3213,Z3213⟩⟩,⟨⟨(R Z588 u44 44),Z4480,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1407,(R (R Z5236 u84 84) u96 96),Z1407,Z1407⟩,⟨(R u48 (R u42 Z2360 42) 48),Z6402,(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨Z3434,(R Z7243 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z764 15),(R Z4752 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5365 u86 86) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2719 49),Z6670,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3645,(R Z7388 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4056 u76 76) u84 84),Z7688,(R u1 Z91 1)⟩,⟨Z1142,(R (R Z4980 u76 76) u96 96),Z1142,Z1142⟩,⟨Z1932,(R (R Z5730 u96 96) u124 124),Z1932,Z1932⟩,⟨(R (R (R Z3015 u106 106) u114 114) u124 124),Z6854,(R (R (R Z3015 u106 106) u114 114) u124 124),(R (R (R Z3015 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4276 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1326,(R Z5138 u96 96),Z1326,Z1326⟩,⟨Z2218,Z6182,Z2218,Z2218⟩,⟨Z3229,Z7151,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z660 79),(R Z4524 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1455,(R (R Z5267 u84 84) u96 96),Z1455,Z1455⟩,⟨(R (R Z2400 u106 106) u112 112),Z6448,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3495,Z7270,Z3495,Z3495⟩⟩,⟨⟨Z864,(R (R Z4788 u86 86) u96 96),Z864,Z864⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5394 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2771,Z6736,Z2771,Z2771⟩,⟨Z3733,Z7434,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z159,(R Z4102 u76 76),(R Z7736 u44 44),Z159⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5021 u76 76),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z1977,Z5808,Z1977,Z1977⟩,⟨(R (R Z3095 u44 44) u52 52),Z7041,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z440 65),Z4332,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5167,Z1343,Z1343⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6226,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R u127 Z3258 127),(R Z7183 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4600,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1496,(R Z5298 u84 84),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6530,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3540,Z7298,Z3540,Z3540⟩⟩,⟨⟨Z926,(R Z4851 u96 96),Z926,Z926⟩,⟨Z1791,(R Z5519 u124 124),Z1791,Z1791⟩,⟨(R (R Z2805 u86 86) u114 114),(R Z6759 u44 44),(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,⟨Z3816,(R Z7479 u44 44),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,Z7632,(R u65 Z23 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4912 u76 76),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u116 Z1854 116),(R Z5587 u96 96),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2896 116),Z6789,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4172,(R Z7789 u44 44),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1290,(R Z5074 u86 86),Z1290,Z1290⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6104,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3192,Z7095,Z3192,Z3192⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4436,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1394,(R Z5212 u84 84),Z1394,Z1394⟩,⟨Z2345,Z6300,Z2345,Z2345⟩,⟨Z3320,Z7226,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z750 79),Z4708,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1521,(R (R Z5341 u86 86) u96 96),Z1521,Z1521⟩,⟨(R u113 Z2634 113),(R Z6612 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,Z7349,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R Z7662 u44 44),(R u1 Z45 1)⟩,⟨(R Z1072 u86 86),(R (R Z4943 u76 76) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1911,Z5679,Z1911,Z1911⟩,⟨(R u113 Z2955 113),Z6830,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R Z4248 u84 84) u124 124),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1306,(R Z5104 u96 96),Z1306,Z1306⟩,⟨(R u42 Z2145 42),Z6146,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3217,(R Z7123 u44 44),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z621 15),Z4492,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1411,(R (R Z5245 u84 84) u124 124),Z1411,Z1411⟩,⟨(R u48 Z2364 48),Z6410,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3452,Z7248,Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4759,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5371 u86 86) u96 96) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2733 113),(R Z6682 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3663,Z7397,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4072 u76 76),Z7695,(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),(R (R Z4989 u76 76) u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1941,Z5756,Z1941,Z1941⟩,⟨(R u63 Z3024 63),Z6862,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4294 u86 86),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1330,(R Z5147 u96 96),Z1330,Z1330⟩,⟨Z2229,Z6190,Z2229,Z2229⟩,⟨(R u63 Z3238 63),(R Z7163 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,(R Z4542 u96 96),Z690,Z690⟩,⟨Z1471,(R Z5276 u84 84),Z1471,Z1471⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z6474 u44 44),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3510,Z7281,Z3510,Z3510⟩⟩,⟨⟨Z885,(R Z4793 u86 86),Z885,Z885⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5411 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2776,Z6742,Z2776,Z2776⟩,⟨Z3756,Z7440,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z163,(R Z4122 u84 84),Z7742,Z163⟩,⟨Z1257,(R (R Z5027 u76 76) u124 124),Z1257,Z1257⟩,⟨(R u40 Z1984 40),(R Z5835 u124 124),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z3125 63),Z7045,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4350,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,Z5186,Z1364,Z1364⟩,⟨(R Z2316 u47 47),Z6242,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3263 127),Z7189,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4614 u124 124),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1502,(R (R Z5305 u84 84) u124 124),Z1502,Z1502⟩,⟨(R u113 Z2538 113),Z6540,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3559,Z7306,Z3559,Z3559⟩⟩,⟨⟨Z938,Z4860,Z938,Z938⟩,⟨Z1800,(R Z5533 u96 96),Z1800,Z1800⟩,⟨(R u63 Z2824 63),Z6764,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3830,(R Z7573 u44 44),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3923,Z7639,(R u65 Z27 65)⟩,⟨Z1027,(R (R Z4923 u76 76) u84 84),Z1027,Z1027⟩,⟨(R u116 Z1864 116),(R Z5598 u96 96),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2912,Z6816,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z4188,Z7807,(R u65 Z237 65)⟩,⟨Z1294,(R Z5078 u86 86),Z1294,Z1294⟩,⟨(R u42 Z2087 42),Z6112,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z3197,(R Z7102 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),Z4452,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1399,(R (R Z5224 u84 84) u96 96),Z1399,Z1399⟩,⟨(R u48 Z2350 48),Z6326,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3325,Z7230,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z754 79),(R Z4733 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1532,(R (R Z5352 u86 86) u96 96),Z1532,Z1532⟩,⟨(R (R u116 (R Z2694 u114 114) 116) u124 124),Z6626,(R (R u116 (R Z2694 u114 114) 116) u124 124),(R (R u116 (R Z2694 u114 114) 116) u124 124)⟩,⟨Z3620,Z7356,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,Z7676,(R u65 Z65 65)⟩,⟨Z1083,(R (R Z4951 u76 76) u86 86),Z1083,Z1083⟩,⟨Z1922,(R Z5714 u96 96),Z1922,Z1922⟩,⟨(R u42 Z2977 42),Z6839,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z300,(R Z4255 u86 86),Z300,Z300⟩,⟨Z1315,Z5114,Z1315,Z1315⟩,⟨(R u42 Z2155 42),Z6154,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3221,Z7129,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z645 79),Z4504,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5252 u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2382,Z6428,Z2382,Z2382⟩,⟨Z3462,Z7253,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4773 u84 84) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5379 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),Z6694,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3690,Z7423,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4080 u76 76) u96 96),Z7708,(R u65 Z127 65)⟩,⟨(R u88 Z1165 88),(R (R Z5004 u76 76) u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1958,Z5765,Z1958,Z1958⟩,⟨(R u127 Z3057 127),(R Z6876 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R (R Z4306 u86 86) u124 124),Z406,Z406⟩,⟨Z1334,Z5154,Z1334,Z1334⟩,⟨Z2237,Z6198,Z2237,Z2237⟩,⟨(R u127 Z3250 127),Z7172,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4552 u96 96),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1481,(R Z5282 u84 84),Z1481,Z1481⟩,⟨(R u49 Z2514 49),Z6494,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3521,(R Z7286 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z889,(R Z4815 u96 96),Z889,Z889⟩,⟨Z1751,Z5419,Z1751,Z1751⟩,⟨Z2781,Z6747,Z2781,Z2781⟩,⟨Z3762,(R Z7448 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z167,Z4132,(R Z7754 u44 44),Z167⟩,⟨Z1262,(R Z5050 u76 76),Z1262,Z1262⟩,⟨(R Z2027 u104 104),Z5964,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3151 127),Z7051,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,Z4376,Z459,Z459⟩,⟨Z1375,(R (R Z5195 u84 84) u86 86),Z1375,Z1375⟩,⟨Z2326,Z6258,Z2326,Z2326⟩,⟨(R u63 Z3268 63),Z7193,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4626,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1509,(R Z5314 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2547 49),(R Z6552 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,Z7332,Z3572,Z3572⟩⟩,⟨⟨Z960,Z4868,Z960,Z960⟩,⟨Z1815,Z5551,Z1815,Z1815⟩,⟨(R u127 Z2840 127),Z6771,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3858,Z7584,Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28646 ok28646)
