import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s34975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 8560181039900245147660) (lf 57349)) (node (lf 103914386186389) (lf 1116992774085738550) (lf 9002920942854914785348) (lf 103914386186389)) (node (lf 56630687948871) (lf 837769590141796404) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772246187) (lf 105015978311722) (lf 15772246187) (lf 15772246187))) (node (node (lf 9740205138888510980100) (lf 3440975) (lf 7748515297854340235284) (lf 9740205138888510980100)) (node (lf 352291) (lf 1080983770423492698) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 900822185156345914) (lf 13893198023) (lf 13893198023)) (node (lf 7718199347) (lf 1004411581708681284) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 3416479) (lf 1098987168514752548) (lf 11745239183)) (node (lf 1974417) (lf 702645108243398680) (lf 1974417) (lf 1974417)) (node (lf 16711753881) (lf 860280996443275272) (lf 16711753881) (lf 16711753881)) (node (lf 2056315) (lf 666607514057605128) (lf 2056315) (lf 2056315))) (node (node (lf 83572884127876) (lf 107212853313564) (lf 990900781618610226) (lf 83572884127876)) (node (lf 11585104751532957843482) (lf 8043744270026546003992) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315726437) (lf 1004411578487455764) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 666609714423037964) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3359023) (lf 9003074034455920082956) (lf 1335435)) (node (lf 8117288054694580748428) (lf 105558217064483) (lf 8707809069770579001418) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 927847081589604404) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399416036) (lf 105015978377266) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7379382255801213173892) (lf 3490135) (lf 1062970468271489044) (lf 7379382255801213173892)) (node (lf 15503646887) (lf 8855121781696298680336) (lf 15503646887) (lf 15503646887)) (node (lf 16107815056) (lf 9150512907644345892928) (lf 16107815056) (lf 16107815056)) (node (lf 68727329169461) (lf 1004418178912763974) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956877) (lf 89619861766160) (lf 882796790993584166) (lf 9731956877)) (node (lf 1089971177395601554) (lf 9150368770466037219352) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733373595) (lf 1044957718224109576) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 120955406155784) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 864786796906020910) (lf 134153036005432) (lf 12282159239)) (node (lf 139100906021021) (lf 1134992876326256668) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099008067021611204) (lf 105014769303588) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050873) (lf 891789696731217932) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 990883187419037716) (lf 9463472261)) (node (lf 1319055) (lf 109956263641123) (lf 9003074085033454960744) (lf 1319055)) (node (lf 1908937) (lf 1135020364117164084) (lf 1908937) (lf 1908937)) (node (lf 16040943823) (lf 12819333176) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3162467) (lf 1044928579017981988) (lf 13624369291)) (node (lf 1053937981793255562) (lf 837748699420852240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020455122562727954) (lf 1135017065582329928) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 1099000918181838922) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 981874338628845584) (lf 882798990016839722) (lf 5570453523)) (node (lf 31339772796951) (lf 8855256894083166552088) (lf 31339772796951) (lf 31339772796951)) (node (lf 16913244316) (lf 105015978065932) (lf 16913244316) (lf 16913244316)) (node (lf 141304224719085) (lf 891787497708126216) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893321) (lf 1135014320159031342) (lf 1044950569250865208) (lf 10268893321)) (node (lf 1564847) (lf 927827290783072284) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 14765514788) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 990885385905455116) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 8707664924895688933396) (lf 10134560903)) (node (lf 270365) (lf 963883583041880142) (lf 270365) (lf 270365)) (node (lf 129207314800843) (lf 864791189650931766) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 107764958855236) (lf 16175194345) (lf 16175194345))) (node (node (lf 702640716170477700) (lf 3506545) (lf 134148203675684) (lf 702640716170477700)) (node (lf 11745452199) (lf 7600923328666862616592) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 9298276019115222040654) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1099005865245966440) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 1080947480969109528) (lf 8707809052178392956970) (lf 29139004497941)) (node (lf 66524279136309) (lf 900803493458673688) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892581) (lf 1099000914021089292) (lf 1892581) (lf 1892581)) (node (lf 1056891) (lf 8707754990291166740488) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 117660831105076) (lf 1062960575351193674) (lf 12550627475)) (node (lf 1728707) (lf 7379562416274619760686) (lf 1728707) (lf 1728707)) (node (lf 16712016101) (lf 882810541465698342) (lf 16712016101) (lf 16712016101)) (node (lf 3277077) (lf 1044912086343680012) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 990902978091761676) (lf 286739)) (node (lf 121508719730843) (lf 900827140340645946) (lf 1044956072983199812) (lf 121508719730843)) (node (lf 98531217821732469624815622) (lf 100061195714612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792478797) (lf 1004411579963850794) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84122371432583) (lf 3162451) (lf 9002893894868871446548) (lf 84122371432583)) (node (lf 1466531) (lf 1135039058432458864) (lf 1466531) (lf 1466531)) (node (lf 13893165199) (lf 900825484228100160) (lf 13893165199) (lf 13893165199)) (node (lf 16443662515) (lf 1004418178778546244) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222791) (lf 3359103) (lf 1098989367538040868) (lf 11745222791)) (node (lf 32439284441139) (lf 702645109854011416) (lf 32439284441139) (lf 32439284441139)) (node (lf 136353804779672) (lf 122608164077576) (lf 136353804779672) (lf 136353804779672)) (node (lf 8389615675) (lf 7231790284410349322248) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910035) (lf 963877533110681628) (lf 8560235103986494619698) (lf 1677910035)) (node (lf 103916399583387) (lf 783712100559470620) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852630117) (lf 1004418175557320724) (lf 7852630117) (lf 7852630117)) (node (lf 1958079) (lf 7453151215494289850380) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 81367618846740) (lf 7158066364012550996100)) (node (lf 8117414157133615890572) (lf 927847087293972544) (lf 1098999268914397258) (lf 8117414157133615890572)) (node (lf 13490512069) (lf 1080969471201902644) (lf 13490512069) (lf 13490512069)) (node (lf 138554573168868) (lf 1004411580500721714) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 2885804043) (lf 3440987) (lf 9003074038853966594068) (lf 2885804043)) (node (lf 1908903) (lf 702640710196887568) (lf 1908903) (lf 1908903)) (node (lf 50033618231379) (lf 1080969471202066496) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676543674628493180980) (lf 1044957722384859206) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731940489) (lf 837759150552727568) (lf 9002893904764476096550) (lf 9731940489)) (node (lf 31339638579221) (lf 864774695634239512) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407790235) (lf 1099000913752653832) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227619436) (lf 6272640657369000624136) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1253401) (lf 927848737299611694) (lf 120959432949816) (lf 1253401)) (node (lf 1135012671898730652) (lf 9150404801462079504412) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274567) (lf 12818251812) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 1062926485121433612) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 765693304271880212) (lf 13221601413)) (node (lf 1269903) (lf 1135017070347386952) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 981902372551442484) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 108864469516344) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140957195) (lf 3309923) (lf 882803388063301668) (lf 1140957195)) (node (lf 7315218469) (lf 79170474770448) (lf 7315218469) (lf 7315218469)) (node (lf 981902380672499858) (lf 9298276015816687157320) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798647) (lf 1062964973599031378) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 1116999919636250640) (lf 882808892466692138) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 837753098675372056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2883712) (lf 891817738975625228) (lf 2883712) (lf 2883712)) (node (lf 141304224653501) (lf 1062924286098341896) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805780617) (lf 107214866432052) (lf 134155183489080) (lf 10805780617)) (node (lf 1441222253865320480) (lf 864786790262145070) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66527500755017) (lf 129749620351012) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211529) (lf 846774595876175884) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 945837291111645204) (lf 13355835527)) (node (lf 4362346513) (lf 1117005970372755534) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173196812426) (lf 9150449851752004452406) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952557) (lf 122609104027722) (lf 17248952557) (lf 17248952557))) (node (node (lf 85771571798148) (lf 3309941) (lf 127555966140452) (lf 85771571798148)) (node (lf 16040452263) (lf 9150449830861283524624) (lf 16040452263) (lf 16040452263)) (node (lf 14430134471) (lf 122605479125012) (lf 14430134471) (lf 14430134471)) (node (lf 66528306077753) (lf 5460866824533992112136) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46731190509573) (lf 1135014318682636312) (lf 8707908131370195288106) (lf 46731190509573)) (node (lf 35737953542169) (lf 981868287690899480) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876131) (lf 1004393986301149204) (lf 1876131) (lf 1876131)) (node (lf 1007679) (lf 8707809033486695284744) (lf 1007679) (lf 1007679))) (node (node (lf 14698373275) (lf 131954482479156) (lf 127558114312296) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 9150449847353957941294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 1004413778718703654) (lf 1925227) (lf 1925227)) (node (lf 3408153) (lf 909830488217698316) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 8560235083095773691916) (lf 1204357)) (node (lf 103914654638221) (lf 107214866645050) (lf 9003056050843736145988) (lf 103914654638221)) (node (lf 118211393151111) (lf 1135007169977434164) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584194637) (lf 1044940128319766570) (lf 7584194637) (lf 7584194637))) (node (node (lf 84122371432581) (lf 3293523) (lf 7748542319452104507412) (lf 84122371432581)) (node (lf 56628540203047) (lf 6420151563962208682000) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 927847081589702720) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1044957722250641476) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 3539327) (lf 129757136912420) (lf 1187857)) (node (lf 92484965266054652776169490) (lf 8855139800492854706200) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 67626072694859) (lf 1004411577682149384) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599027) (lf 9002677715489687502856) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659603) (lf 1116999920441557020) (lf 8707908135768241799218) (lf 5838659603)) (node (lf 138001260044443) (lf 819740897712701468) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564517) (lf 1044957719029415956) (lf 7852564517) (lf 7852564517)) (node (lf 1056893) (lf 8707529812508821061644) (lf 1056893) (lf 1056893)))) (node (node (node (lf 2483101701) (lf 3326259) (lf 909808493555646484) (lf 2483101701)) (node (lf 221207) (lf 963877535526600768) (lf 1062970472432238674) (lf 221207)) (node (lf 13490512009) (lf 109956800512052) (lf 13490512009) (lf 13490512009)) (node (lf 7584211023) (lf 120959098306610) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3318163) (lf 1098969576328445988) (lf 5033517067)) (node (lf 3959808043) (lf 702640711807500304) (lf 3959808043) (lf 3959808043)) (node (lf 50033483997203) (lf 9298122889031309770816) (lf 50033483997203) (lf 50033483997203)) (node (lf 1135043461982863588) (lf 1099000917913403462) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187981) (lf 900827137522073616) (lf 801734195918815274) (lf 1187981)) (node (lf 64324987412501) (lf 963853888912785432) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029609626) (lf 122604942032908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1711436586065756268) (lf 7305676339897124077576) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 31338296188949) (lf 963877534318641198) (lf 945864778902454328) (lf 31338296188949)) (node (lf 1564735) (lf 864776895999770652) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 107764957872164) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 846767998806310924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 9002776801278559600660) (lf 1543577607)) (node (lf 1564823) (lf 117660831105100) (lf 1564823) (lf 1564823)) (node (lf 58829979623499) (lf 1117024657037197364) (lf 58829979623499) (lf 58829979623499)) (node (lf 70926084186217) (lf 14765514808) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1946296333) (lf 3309929) (lf 1044932977064558628) (lf 1946296333)) (node (lf 164933992267788) (lf 1134986279256490000) (lf 164933992267788) (lf 164933992267788)) (node (lf 64327135158341) (lf 119852807913548) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 127558114336872) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 878287699444989976) (lf 1098981674580869162) (lf 14161240211)) (node (lf 135801968320663) (lf 864774696439644184) (lf 135801968320663) (lf 135801968320663)) (node (lf 23623368736) (lf 1004418175020449804) (lf 23623368736) (lf 23623368736)) (node (lf 139104664395965) (lf 1044938476770623496) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107144219) (lf 107215269134388) (lf 909834889485434948) (lf 6107144219)) (node (lf 1597507) (lf 1116988373152989230) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 134155384815652) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375377) (lf 8707664920497642422284) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 882808890990297108) (lf 7305658333200028598407)) (node (lf 10805813393) (lf 119859854393428) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710733) (lf 1116992771199696950) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974505) (lf 14967079100) (lf 1974505) (lf 1974505))) (node (node (lf 3154255887) (lf 3424633) (lf 909834881834975268) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 79170474967056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430036119) (lf 127558314950719) (lf 14430036119) (lf 14430036119)) (node (lf 136905775554793) (lf 846753704886501384) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 83418980840614172431630340) (lf 107212853116956) (lf 1098976173398360114) (lf 83418980840614172431630340)) (node (lf 11511056563710617616408) (lf 927825091759816728) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1892515) (lf 1004400583371014164) (lf 1892515) (lf 1892515)) (node (lf 2105591) (lf 1098999264485212168) (lf 2105591) (lf 2105591))) (node (node (lf 18143888187405) (lf 864791194952532022) (lf 1099005865044639848) (lf 18143888187405)) (node (lf 109964384813188) (lf 95663149383726) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040960235) (lf 122610311807014) (lf 16040960235) (lf 16040960235)) (node (lf 3522841) (lf 1062952875548573708) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1062970467734618124) (lf 1204359)) (node (lf 121506572181645) (lf 1116999922454822970) (lf 1098999268645961798) (lf 121506572181645)) (node (lf 8486466154191170060422) (lf 1116994970222805044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016824881924623630630988) (lf 1098983323848310826) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10268844169) (lf 3490133) (lf 990907376675209236) (lf 10268844169)) (node (lf 12282355879) (lf 7084234350616960499728) (lf 12282355879) (lf 12282355879)) (node (lf 16174882961) (lf 1080969471202000960) (lf 16174882961) (lf 16174882961)) (node (lf 68727329415221) (lf 1099000917779185732) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1224996691971784716) (lf 734172510832263184) (lf 1099008059235991588) (lf 1224996691971784716)) (node (lf 102816619585683) (lf 7084333434206809341976) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 1004418174752014344) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 103363220111368) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282175639) (lf 819750800632234030) (lf 111063291478072) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 85767544537116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638241477) (lf 1098983322371915796) (lf 15638241477) (lf 15638241477)) (node (lf 8658034753) (lf 801717702841630732) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 1098959680723779604) (lf 4630618117)) (node (lf 516111) (lf 1080971125838446656) (lf 9003074072938827055186) (lf 516111)) (node (lf 15638012101) (lf 131948912148532) (lf 15638012101) (lf 15638012101)) (node (lf 16175194347) (lf 1062954527366152242) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 3473761) (lf 882798990016725028) (lf 13624254603)) (node (lf 102816082649227) (lf 7084333429808762830864) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026183699) (lf 9298276011418640646208) (lf 63228026183699) (lf 63228026183699)) (node (lf 138554908754148) (lf 1044946177043005514) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1204243) (lf 927848735286345744) (lf 990889785965297706) (lf 1204243)) (node (lf 64324987297813) (lf 7379517368183718068248) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832844956) (lf 860285394758287372) (lf 14832844956) (lf 14832844956)) (node (lf 139105067245757) (lf 7748434226463977652232) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330428900450345598996) (lf 1080971124630487086) (lf 1098987168514752568) (lf 10330428900450345598996)) (node (lf 516143) (lf 8855337961075482624028) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 111063492804644) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 765688906225369100) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 7305712375291212873748) (lf 4764852231)) (node (lf 1318945) (lf 136352529055820) (lf 1318945) (lf 1318945)) (node (lf 58829174300683) (lf 837769591886659638) (lf 58829174300683) (lf 58829174300683)) (node (lf 1657395039200706664) (lf 129755190755384) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 81000833945388945089052676) (lf 3375473) (lf 107756703383588) (lf 81000833945388945089052676)) (node (lf 11142112669538808283150) (lf 7084387473004291375120) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1531287650685304900) (lf 1135043453861691468) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16577781975) (lf 134155184103540) (lf 16577781975) (lf 16577781975))) (node (node (lf 46730922074131) (lf 878304192119652376) (lf 8707746001783609655338) (lf 46730922074131)) (node (lf 1107989974220062870) (lf 8043645190834743672856) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 843843) (lf 1044957718492545036) (lf 843843) (lf 843843)) (node (lf 9445872513900345000124) (lf 990899679288393736) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537361555) (lf 113262784528436) (lf 1044943977818423366) (lf 10537361555)) (node (lf 680003) (lf 819750795330633774) (lf 680003) (lf 680003)) (node (lf 13282196226605860028488) (lf 105014500982822) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3490065) (lf 891789696731381772) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271621) (lf 3342667) (lf 1044938477575929876) (lf 13745036271621)) (node (lf 12953329809) (lf 138551552344148) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 9298276005921082507318) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 129757338894444) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723143) (lf 3187075) (lf 1098986069003108388) (lf 5301723143)) (node (lf 12953444497) (lf 1116971880478834704) (lf 12953444497) (lf 12953444497)) (node (lf 9076798001593970114710) (lf 105012487553032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 990868892962357256) (lf 17249018101) (lf 17249018101))) (node (node (lf 86321931657349) (lf 864780749122306076) (lf 8707746006181656166450) (lf 86321931657349)) (node (lf 1531963) (lf 963853888913047576) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 122608164175892) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 666609713080860684) (lf 2056439) (lf 2056439))) (node (node (lf 1279039888305635340) (lf 927848737836482614) (lf 8707755023276515573828) (lf 1279039888305635340)) (node (lf 1630279) (lf 1080959575597416494) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 1099000915765919782) (lf 16040943819) (lf 16040943819)) (node (lf 3473693) (lf 990899679556829196) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155655) (lf 3473695) (lf 8707754992490189996044) (lf 155655)) (node (lf 121506572230805) (lf 1135014320695902262) (lf 990907379896434756) (lf 121506572230805)) (node (lf 47834057990151) (lf 864791188308672564) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224444023324234301610) (lf 882810541734133802) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205143286557491204) (lf 3457359) (lf 990899680093700116) (lf 9740205143286557491204)) (node (lf 417827) (lf 1117012567442522202) (lf 417827) (lf 417827)) (node (lf 16040714443) (lf 8855337977568157040698) (lf 16040714443) (lf 16040714443)) (node (lf 16577896691) (lf 909834889686761540) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 3441021) (lf 120959835652132) (lf 13892722831)) (node (lf 16174817425) (lf 6715317487938654404632) (lf 16174817425) (lf 16174817425)) (node (lf 16644751560) (lf 1004396184519131144) (lf 16644751560) (lf 16644751560)) (node (lf 8389615731) (lf 6567707497755597504520) (lf 8389615731) (lf 8389615731))) (node (node (lf 85771907383428) (lf 927831143905607708) (lf 9002902918560800620594) (lf 85771907383428)) (node (lf 103916399648939) (lf 9298140881439586730008) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852597349) (lf 909832138022010900) (lf 7852597349) (lf 7852597349)) (node (lf 2023647) (lf 846758103201513484) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597579) (lf 3408175) (lf 747678904554389524) (lf 1597579)) (node (lf 8117414157133615939732) (lf 105564055633984) (lf 9002956974950468698186) (lf 8117414157133615939732)) (node (lf 57729259986953) (lf 105558753935412) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957302051044) (lf 122608164421682) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1138699) (lf 3539287) (lf 1098999265290518548) (lf 1138699)) (node (lf 15503515783) (lf 9150269686876188377104) (lf 15503515783) (lf 15503515783)) (node (lf 131955221397648) (lf 9298086860234290741312) (lf 131955221397648) (lf 131955221397648)) (node (lf 112434676557187077582389332) (lf 120959568175174) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956873) (lf 107212047810576) (lf 1062940778772758566) (lf 9731956873)) (node (lf 1089973376418857106) (lf 9297942723055982067736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855819) (lf 1062954524547579912) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 1044909887320260616) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 878307492130979886) (lf 891820483057057848) (lf 14429642887)) (node (lf 139101174472861) (lf 7084369465202851627036) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 122606955348004) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 909804095509135372) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 8707610881700160389140) (lf 10000343173)) (node (lf 1564833) (lf 109956800512035) (lf 1564833) (lf 1564833)) (node (lf 1646729) (lf 119852807913524) (lf 1646729) (lf 1646729)) (node (lf 16040943791) (lf 14966816824) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 3195235) (lf 1098971775351734308) (lf 13624500363)) (node (lf 1053944578863022218) (lf 864770297587728400) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020456222074355730) (lf 8855401035659521736776) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 120960373481554) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 981891930814890000) (lf 120957688021034) (lf 10134659219)) (node (lf 65424633258023) (lf 9150404799263056248856) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 122608164110348) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 945830694041878536) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88520954912905) (lf 100066497314868) (lf 1098993765584617528) (lf 88520954912905)) (node (lf 1581121) (lf 981870486714220572) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 14967078948) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 8560054939110678544396) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 9002812830075578630164) (lf 11208302727)) (node (lf 2214797329) (lf 981897981551394894) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173398212802) (lf 7896071254737473241142) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974511) (lf 122608701374532) (lf 1974511) (lf 1974511))) (node (node (lf 79174300680324) (lf 3539313) (lf 107764756545572) (lf 79174300680324)) (node (lf 11745452175) (lf 864770298930003984) (lf 11745452175) (lf 11745452175)) (node (lf 1540295949585891350) (lf 981902372551442516) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 66528440393833) (lf 1099005867393450088) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190542357) (lf 1080947480969371672) (lf 1044956071238369322) (lf 46731190542357)) (node (lf 35737953558553) (lf 8855337958876459368472) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 105013292859412) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 9002902895471056437256) (lf 1056879) (lf 1056879))) (node (node (lf 14698111123) (lf 119852807651363) (lf 120960373456978) (lf 14698111123)) (node (lf 1613893) (lf 864786791067549742) (lf 1613893) (lf 1613893)) (node (lf 16712081641) (lf 1004410480183771174) (lf 16712081641) (lf 16712081641)) (node (lf 3293461) (lf 1062926485121597452) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 8560199054298754662412) (lf 77978150488493595035746308)) (node (lf 88521223348365) (lf 102265520750650) (lf 1062970471492714564) (lf 88521223348365)) (node (lf 118211393167559) (lf 963870381587218484) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501035) (lf 945860936517435434) (lf 8389501035) (lf 8389501035))) (node (node (lf 9731907719) (lf 3195219) (lf 990900779605344276) (lf 9731907719)) (node (lf 10773348927598900822020) (lf 1135039060579942512) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040714383) (lf 8855337980866691924032) (lf 16040714383) (lf 16040714383)) (node (lf 16577880275) (lf 120959433957444) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 3383707) (lf 120960372588580) (lf 13892706439)) (node (lf 63225610018867) (lf 7600761203478323494936) (lf 63225610018867) (lf 63225610018867)) (node (lf 136353804779672) (lf 882810539452432392) (lf 136353804779672) (lf 136353804779672)) (node (lf 8255332443) (lf 7748299118475156291592) (lf 8255332443) (lf 8255332443))) (node (node (lf 1677910023) (lf 981891931620196380) (lf 9002956961756329164850) (lf 1677910023)) (node (lf 138001394393259) (lf 7084333436405832597532) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693637) (lf 120959098060820) (lf 7315693637) (lf 7315693637)) (node (lf 9445859000902036996286) (lf 7748299120674179547148) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1089541) (lf 3195187) (lf 103364025417748) (lf 1089541)) (node (lf 270363) (lf 927848738507571264) (lf 8707908148962381332554) (lf 270363)) (node (lf 128106595147973) (lf 1116998268757737524) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 909832140035276850) (lf 1957999) (lf 1957999))) (node (node (lf 5033287691) (lf 3473755) (lf 765703198936973348) (lf 5033287691)) (node (lf 1908873) (lf 6862891436130552741904) (lf 1908873) (lf 1908873)) (node (lf 63227757764691) (lf 1116998268757901376) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434676557187076642734132) (lf 1062958376529264710) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731940489) (lf 878304191582781456) (lf 8707755006783841157158) (lf 9731940489)) (node (lf 64325255864371) (lf 900803493190074392) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029675210) (lf 860268902083624972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619436) (lf 6567806576947399835656) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13745439023113) (lf 95668451049518) (lf 1044942872669356088) (lf 13745439023113)) (node (lf 1135012671898730652) (lf 837755298235498524) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 14965735460) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 1098955282677268492) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 846770198366470164) (lf 13221666949)) (node (lf 1564827) (lf 113262784528460) (lf 1564827) (lf 1564827)) (node (lf 50033081294923) (lf 1117010363385823284) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855513644349823500462) (lf 122608834625592) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42332338626571) (lf 3342691) (lf 891810587452260388) (lf 42332338626571)) (node (lf 7315218445) (lf 963849490866274320) (lf 7315218445) (lf 7315218445)) (node (lf 1089988771729391762) (lf 113255335444556) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 1062972121699680338) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1134996725959720976) (lf 120958896914474) (lf 12013723795)) (node (lf 100617327796375) (lf 837753099212242968) (lf 100617327796375) (lf 100617327796375)) (node (lf 2883616) (lf 1004411577950584844) (lf 2883616) (lf 2883616)) (node (lf 141304224522429) (lf 1098953083654176776) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 720660063086346376) (lf 105557411659811) (lf 1062977062656868408) (lf 720660063086346376)) (node (lf 12953559201) (lf 95662612316206) (lf 12953559201) (lf 12953559201)) (node (lf 66528037642341) (lf 129755190755364) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293449) (lf 7231925394598193938444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 120956211626004) (lf 11208417415)) (node (lf 270353) (lf 1135020368882270286) (lf 270353) (lf 270353)) (node (lf 8634058124478159274122) (lf 9298023804341949300790) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952557) (lf 115461540249682) (lf 17248952557) (lf 17248952557))) (node (node (lf 1171471) (lf 3342709) (lf 129754989428772) (lf 1171471)) (node (lf 96218744414351) (lf 9298023783451228373008) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577650899) (lf 122606687084582) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710259515496) (lf 630578717038575624) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 46732801187861) (lf 783715955829489692) (lf 9003074050948594499626) (lf 46732801187861)) (node (lf 66524816023605) (lf 1080947480969445400) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925351) (lf 860280997248581652) (lf 1925351) (lf 1925351)) (node (lf 974959) (lf 9002956938666584981512) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 138549404860468) (lf 129757137567852) (lf 8043618171440365453450)) (node (lf 97926681115943859833552900) (lf 9298023799943902789678) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315742795) (lf 945860936248999974) (lf 7315742795) (lf 7315742795)) (node (lf 3424537) (lf 945859285236727820) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 8707809035685718540300) (lf 1335429)) (node (lf 121506840682637) (lf 981891933633462330) (lf 9003074065242245660740) (lf 121506840682637)) (node (lf 8486466157489772093634) (lf 864793387331960884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792429645) (lf 1044957720505810986) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9731907717) (lf 3342675) (lf 990902978628632596) (lf 9731907717)) (node (lf 10847144912193109418018) (lf 684626311687372816) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16174932169) (lf 105558754033728) (lf 16174932169) (lf 16174932169)) (node (lf 16309182643) (lf 1062957277017636932) (lf 16309182643) (lf 16309182643))) (node (node (lf 9346855575561) (lf 89619861889040) (lf 134155183489060) (lf 9346855575561)) (node (lf 92487031319406406334308386) (lf 9150287705672744402968) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 50033349713947) (lf 909832137216704520) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599019) (lf 765686706262540296) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 9003056040948131495986) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 837755296490618908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6778560549) (lf 1062930883168165908) (lf 6778560549) (lf 6778560549)) (node (lf 8658067521) (lf 9002677717688710758412) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 120956211462164) (lf 4630585349)) (node (lf 221199) (lf 981890282822516800) (lf 1098999269451268178) (lf 221199)) (node (lf 15638012103) (lf 1080973869248479284) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 122610311905330) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3375457) (lf 801734195516096548) (lf 9597722763)) (node (lf 32438747488267) (lf 702640712344371216) (lf 32438747488267) (lf 32438747488267)) (node (lf 63227623530515) (lf 8855419045659984740416) (lf 63227623530515) (lf 63227623530515)) (node (lf 1135043461982863588) (lf 1004418179181199434) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10805715081) (lf 89619861962768) (lf 846774597889441834) (lf 10805715081)) (node (lf 31339638464533) (lf 1080947480969248792) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 1004393985764278284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1711438235534524524) (lf 8560054936911655288840) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 31337759285257) (lf 981880387217866798) (lf 120959567183928) (lf 31337759285257)) (node (lf 532543) (lf 8855301932278463594524) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 122608700391460) (lf 16577798375) (lf 16577798375)) (node (lf 3195139) (lf 7305658327697637818380) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 801722101290909716) (lf 2617319431)) (node (lf 1826967) (lf 119859854393420) (lf 1826967) (lf 1826967)) (node (lf 50032947060747) (lf 1135039055815114804) (lf 50032947060747) (lf 50032947060747)) (node (lf 1657386792662171752) (lf 14967078968) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 42333143965709) (lf 3342697) (lf 1062947375842476068) (lf 42333143965709)) (node (lf 164933992218636) (lf 7084369458605781860368) (lf 164933992218636) (lf 164933992218636)) (node (lf 46734814781461) (lf 131948912214092) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 127558315901032) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 783715955561054232) (lf 7305793452179133595690) (lf 14161436819)) (node (lf 855784546461073558) (lf 7600923333064909127704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 843877) (lf 120959097995276) (lf 843877) (lf 843877)) (node (lf 139104127525053) (lf 1062952875280138248) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3959644179) (lf 109964249595956) (lf 120959433932868) (lf 3959644179)) (node (lf 565315) (lf 1135002771930906670) (lf 565315) (lf 565315)) (node (lf 13282160193960349040712) (lf 1004396186532397094) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408145) (lf 9002812825677532119052) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122313) (lf 3244363) (lf 891816090245054484) (lf 1122313)) (node (lf 12953329821) (lf 131952334995540) (lf 12953329821) (lf 12953329821)) (node (lf 59928551661581) (lf 9150512902146787754038) (lf 59928551661581) (lf 59928551661581)) (node (lf 2105585) (lf 127556168155240) (lf 2105585) (lf 2105585))) (node (node (lf 5301739535) (lf 3449251) (lf 120959432949796) (lf 5301739535)) (node (lf 1581231) (lf 1080943082922934288) (lf 1581231) (lf 1581231)) (node (lf 16577650839) (lf 860264503768612872) (lf 16577650839) (lf 16577650839)) (node (lf 16712130805) (lf 7231754255613330292744) (lf 16712130805) (lf 16712130805))) (node (node (lf 83418980840616371454885892) (lf 878301993364799516) (lf 120958896980018) (lf 83418980840616371454885892)) (node (lf 11511308769138242404404) (lf 7896134288639582126104) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1990891) (lf 105013293023252) (lf 1990891) (lf 1990891)) (node (lf 2105583) (lf 8707908112678497615880) (lf 2105583) (lf 2105583))) (node (node (lf 10477894764999764770828) (lf 900819991971561526) (lf 1099008064067895404) (lf 10477894764999764770828)) (node (lf 1026930679425286276) (lf 1116988373153185838) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846266603) (lf 1044940128051331110) (lf 16846266603) (lf 16846266603)) (node (lf 3375389) (lf 1098981672567603212) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 1098999264753647628) (lf 1335431)) (node (lf 121508719730837) (lf 1135014320964337722) (lf 8707908146763358076998) (lf 121508719730837)) (node (lf 8486466157489704943750) (lf 1135009369000722484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 1099000916034355242) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 110511187435657) (lf 3359063) (lf 8560235087493820203028) (lf 110511187435657)) (node (lf 11745419399) (lf 684626313297985552) (lf 11745419399) (lf 11745419399)) (node (lf 16107815112) (lf 1116998268757835840) (lf 16107815112) (lf 16107815112)) (node (lf 68727597867093) (lf 909835989198389318) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1224996691971784712) (lf 878287698908119056) (lf 7231889380094826070054) (lf 1224996691971784712)) (node (lf 133603213631667) (lf 783709903146827800) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 120959097962504) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 882780298319003656) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429659287) (lf 878301994572759086) (lf 14765490232) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 963856087936040988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 1099000914557960212) (lf 16443613413) (lf 16443613413)) (node (lf 1056881) (lf 76969572335628) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 846767999343181844) (lf 2483200005)) (node (lf 10551816850932691550222) (lf 1116998271643877440) (lf 1062977070173093992) (lf 10551816850932691550222)) (node (lf 13490495625) (lf 136347495530548) (lf 13490495625) (lf 13490495625)) (node (lf 16175194343) (lf 1062972119552196658) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3490145) (lf 891806189405683748) (lf 11476787339)) (node (lf 129204361715851) (lf 783705505100316688) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222141603906) (lf 109956800544840) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138555110105316) (lf 1044957722653294666) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1812111379) (lf 89619862028304) (lf 8707664936990316838954) (lf 1812111379)) (node (lf 11363716797751741415444) (lf 819738700165857304) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 138553297944732) (lf 1004400582834143244) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067180253) (lf 990889783683596296) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330428900450345598984) (lf 1116988376039227438) (lf 120959835652152) (lf 10330428900450345598984)) (node (lf 1581247) (lf 85767544733724) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 122609103093796) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 846770197829599244) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 7748434233061047418900) (lf 4764917767)) (node (lf 2214830105) (lf 138551552344140) (lf 2214830105) (lf 2214830105)) (node (lf 99740291179273090748661770) (lf 7379562420672666271798) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192107241) (lf 129757338239032) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321394720907) (lf 3408241) (lf 14764408868) (lf 86321394720907)) (node (lf 11142328850567594852390) (lf 837748701165731856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1531270608053633044) (lf 963883575726997582) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 134155385667700) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465171) (lf 864780748853870616) (lf 8560181056392919564330) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 8855301930079440338968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843811) (lf 1062954524816015372) (lf 843811) (lf 843811)) (node (lf 9445872513899808129212) (lf 8707745983091911983112) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537361547) (lf 5637570595) (lf 1062958376327938118) (lf 10537361547)) (node (lf 1614019) (lf 9150404811357684154414) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 122606687027238) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522833) (lf 909804095509299212) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 1062952876085444628) (lf 40133852274697)) (node (lf 864779649611399312) (lf 981902379597906006) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 43435743043599) (lf 864793388137316410) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896947) (lf 134153237921908) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 3219847) (lf 120959567183908) (lf 5301985295)) (node (lf 16174669969) (lf 1134986279256752144) (lf 16174669969) (lf 16174669969)) (node (lf 16711868617) (lf 122604673597448) (lf 16711868617) (lf 16711868617)) (node (lf 16712114409) (lf 8559919828922833928200) (lf 16712114409) (lf 16712114409))) (node (node (lf 702645114753925252) (lf 878307490923020316) (lf 9002893911361545863218) (lf 702645114753925252)) (node (lf 32439015923739) (lf 981868287690965016) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 882810540257738772) (lf 1990819) (lf 1990819)) (node (lf 2056431) (lf 6124985642184786214924) (lf 2056431) (lf 2056431))) (node (node (lf 1279038238836817932) (lf 107214598209590) (lf 9002902928456405270596) (lf 1279038238836817932)) (node (lf 47834058006599) (lf 1116988373153251374) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943787) (lf 860285396771553322) (lf 16040943787) (lf 16040943787)) (node (lf 3490077) (lf 8560172032700990390284) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286727) (lf 3490079) (lf 9002902897670079692812) (lf 286727)) (node (lf 103914386186381) (lf 864793393975787578) (lf 8560235113882099269700) (lf 103914386186381)) (node (lf 56630687883271) (lf 900819985864507444) (lf 56630687883271) (lf 56630687883271)) (node (lf 1941613) (lf 1004410480452206634) (lf 1941613) (lf 1941613))) (node (node (lf 9740205143287027277830) (lf 3490127) (lf 8560172037099036901396) (lf 9740205143287027277830)) (node (lf 1368227) (lf 1135026965952036954) (lf 1368227) (lf 1368227)) (node (lf 13893197967) (lf 1135009369000935482) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 1004413780731969604) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 3506557) (lf 1044946171204288548) (lf 11745222795)) (node (lf 131954281660560) (lf 7084252369413516525592) (lf 131954281660560) (lf 131954281660560)) (node (lf 14362935448) (lf 105012487716872) (lf 14362935448) (lf 14362935448)) (node (lf 8389615723) (lf 666607515399782408) (lf 8389615723) (lf 8389615723))) (node (node (lf 85772108734596) (lf 927848736091652124) (lf 7748542335944778924082) (lf 85772108734596)) (node (lf 103916399648923) (lf 9150666008041444212760) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 1004413777510744084) (lf 7047258181) (lf 7047258181)) (node (lf 2023615) (lf 7231790286609372577804) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3506479) (lf 765693303332306964) (lf 1335443)) (node (lf 8117414157133615939724) (lf 105558217089088) (lf 1044956073385853002) (lf 8117414157133615939724)) (node (lf 57729259970569) (lf 963875879145439284) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554573168874) (lf 882810542271004722) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 2885787659) (lf 3359067) (lf 8707908119275567382548) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 9297843639466133225488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16107765904) (lf 963875879145603136) (lf 16107765904) (lf 16107765904)) (node (lf 112434676557187077582389300) (lf 122610312069190) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187983) (lf 819744752043212816) (lf 7305793449980110340134) (lf 1187983)) (node (lf 8929061901273685835922) (lf 819738698689445912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 1062972116733624328) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 1062924286098178056) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 900827139535339566) (lf 909834881834975288) (lf 14429905047)) (node (lf 105565801365660) (lf 819740899189112860) (lf 105565801365660) (lf 105565801365660)) (node (lf 7449944167) (lf 105015306240036) (lf 7449944167) (lf 7449944167)) (node (lf 17249050817) (lf 120955674591244) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 9002758786880050085908) (lf 13221568645)) (node (lf 1826977) (lf 1080973874818842696) (lf 1826977) (lf 1826977)) (node (lf 15638012041) (lf 131948912214068) (lf 15638012041) (lf 15638012041)) (node (lf 16040911055) (lf 107764957872184) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 97860293378084) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 79169937899536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 9150666034429723279432) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896983) (lf 122610312167506) (lf 7986896983) (lf 7986896983))) (node (node (lf 10403094675) (lf 1080953530431176720) (lf 1062942977796014122) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 9297978751853001097240) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827031) (lf 882810539720867852) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 120955406319624) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805780629) (lf 107214597963828) (lf 127558113624120) (lf 10805780629)) (node (lf 1441187619047669792) (lf 1080949679992766492) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1908841) (lf 127556167467044) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 9002776796880513089548) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 103364025581588) (lf 13355786375)) (node (lf 4362346521) (lf 1080977171206242382) (lf 4362346521) (lf 4362346521)) (node (lf 981897982089117834) (lf 8043645207327418089526) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177961) (lf 108864470483014) (lf 16175177961) (lf 16175177961))) (node (node (lf 85771571798154) (lf 3178869) (lf 115461338054692) (lf 85771571798154)) (node (lf 16040452267) (lf 7896071233846752313360) (lf 16040452267) (lf 16040452267)) (node (lf 1540295949585793046) (lf 1135039055815114836) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 66528440295481) (lf 1099008064269221996) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46732801155093) (lf 1080971123154092056) (lf 1062970469747884074) (lf 46732801155093)) (node (lf 66524816023607) (lf 83568521478168) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 122605478903828) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 8707773004689676255240) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 119859854393396) (lf 1044950574888190034) (lf 12550627467)) (node (lf 46734412161093) (lf 7600923345159537033262) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016073) (lf 891817740720455718) (lf 16712016073) (lf 16712016073)) (node (lf 3326229) (lf 1098955282677432332) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 9002920912068589207564) (lf 1106053)) (node (lf 103914654638229) (lf 107214866579514) (lf 1098999268511744068) (lf 103914654638229)) (node (lf 127007486189767) (lf 1080963973643681844) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930637) (lf 120959098241066) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268778631) (lf 3227987) (lf 8707754996888236507156) (lf 10268778631)) (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 9150485886046581620800) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 122610312052804) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 3408255) (lf 1062964968028782628) (lf 13892968591)) (node (lf 63225878470707) (lf 702645110390882328) (lf 63225878470707) (lf 63225878470707)) (node (lf 16644636824) (lf 1004410478170505224) (lf 16644636824) (lf 16644636824)) (node (lf 8255332411) (lf 990873291008933896) (lf 8255332411) (lf 8255332411))) (node (node (lf 3691192343) (lf 1080953531236483100) (lf 1044956071775240242) (lf 3691192343)) (node (lf 102816351084699) (lf 783712102170083356) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693605) (lf 122610311659540) (lf 7315693605) (lf 7315693605)) (node (lf 8658067577) (lf 990873291277369356) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3277107) (lf 882786895388770324) (lf 872488965)) (node (lf 270359) (lf 105564055699520) (lf 9003074068540780544074) (lf 270359)) (node (lf 110514274869385) (lf 1135012667535654964) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211051) (lf 1004413779524010034) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885902347) (lf 3490139) (lf 801731996492808228) (lf 2885902347)) (node (lf 15570616456) (lf 7084252365015470014480) (lf 15570616456) (lf 15570616456)) (node (lf 47834460741651) (lf 1135012667535818816) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104933028083) (lf 1062972120894373958) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805715085) (lf 864780748316999696) (lf 8707809049979369701414) (lf 10805715085)) (node (lf 29140480991253) (lf 83567984410648) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191345281055680184474) (lf 1004384090159480844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1711438235534573684) (lf 846770197561163784) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 31337759301653) (lf 107214061338670) (lf 1062957271447273528) (lf 31337759301653)) (node (lf 138551150198940) (lf 7379562406379015110684) (lf 138551150198940) (lf 138551150198940)) (node (lf 7986798663) (lf 12819333156) (lf 7986798663) (lf 7986798663)) (node (lf 1157563659344281792) (lf 6272640659568023879692) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 882786900221427845) (lf 3375425) (lf 8560054943508725055508) (lf 882786900221427845)) (node (lf 1826971) (lf 5637767203) (lf 1826971) (lf 1826971)) (node (lf 58829174317131) (lf 1135024762163740724) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974385) (lf 115461539381304) (lf 1974385) (lf 1974385))) (node (node (lf 42333143932939) (lf 3178857) (lf 909824986230177828) (lf 42333143932939)) (node (lf 7315169293) (lf 1080943082922737680) (lf 7315169293) (lf 7315169293)) (node (lf 1089990970752647314) (lf 1117005965339246668) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130803) (lf 1098993770618060882) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 1044938479052324906) (lf 14161207443)) (node (lf 135801968418983) (lf 8855274908481676066840) (lf 135801968418983) (lf 135801968418983)) (node (lf 23623368736) (lf 909832137485139980) (lf 23623368736) (lf 23623368736)) (node (lf 139104664527069) (lf 882808890184990728) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269787) (lf 105564055535668) (lf 1099008059235991608) (lf 1269787)) (node (lf 17248559293) (lf 95663149187118) (lf 17248559293) (lf 17248559293)) (node (lf 66528037642313) (lf 129757338239012) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326217) (lf 990889783952031756) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 1062930883168108564) (lf 13355901063)) (node (lf 532513) (lf 117660831105108) (lf 532513) (lf 532513)) (node (lf 59928551710789) (lf 8855337975369133785142) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974509) (lf 122609640898642) (lf 1974509) (lf 1974509))) (node (node (lf 1140973579) (lf 3252619) (lf 134153036005412) (lf 1140973579)) (node (lf 131403384971431) (lf 900799095412162576) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134423) (lf 122608834625599) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515448) (lf 6272523563778688778248) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 83417800140907063963435012) (lf 878297595318222876) (lf 103366038847538) (lf 83417800140907063963435012)) (node (lf 66524279119897) (lf 1116976278525280280) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990887) (lf 1004396185324437524) (lf 1990887) (lf 1990887)) (node (lf 14093889000144529899582) (lf 1044956068956667912) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1286173) (lf 138551552344116) (lf 134155184078964) (lf 1286173)) (node (lf 125907571875973) (lf 900815588086579246) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742763) (lf 1004418176765280294) (lf 7315742763) (lf 7315742763)) (node (lf 3473689) (lf 120958896668684) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 9002956940865608237068) (lf 1597573)) (node (lf 121508719763613) (lf 1080966176089964602) (lf 990907380030652486) (lf 121508719763613)) (node (lf 7896134315035445444742) (lf 102260219002932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 1062954526829281322) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268778629) (lf 3391829) (lf 8707773011286746021908) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 6715299469142098378768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893181585) (lf 963875879145537600) (lf 13893181585) (lf 13893181585)) (node (lf 2007157) (lf 1062972120760156228) (lf 2007157) (lf 2007157))) (node (node (lf 10035172900632860393480) (lf 107212852977692) (lf 1062977062656868388) (lf 10035172900632860393480)) (node (lf 92487031301390908245950482) (lf 9297861658262689251352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1558312547387064346) (lf 1004413776705437704) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 16980599003) (lf 801715503818375176) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 95668450787374) (lf 9003074055346641010738) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 864776894657495068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906709733) (lf 1062954525352886292) (lf 15906709733) (lf 15906709733)) (node (lf 8658034801) (lf 747674506507878412) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1044916484390027284) (lf 1409392645)) (node (lf 188431) (lf 981891934036115520) (lf 8707908153360427843666) (lf 188431)) (node (lf 13490512009) (lf 1135017065582231604) (lf 13490512009) (lf 13490512009)) (node (lf 7449960527) (lf 1044940128856637490) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403029131) (lf 3408225) (lf 93462246801444) (lf 10403029131)) (node (lf 58827831894059) (lf 9150287701274697891856) (lf 58827831894059) (lf 58827831894059)) (node (lf 63228026216531) (lf 9150666030031676768320) (lf 63228026216531) (lf 63228026216531)) (node (lf 138555110105330) (lf 120959836610634) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1187977) (lf 107212048007184) (lf 7231925411090868355114) (lf 1187977)) (node (lf 64325255864357) (lf 1116976278525083672) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103053766813) (lf 860280996711710732) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245805) (lf 8707628889501600137224) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31338296188937) (lf 981891932828155950) (lf 1044943972181000248) (lf 31338296188937)) (node (lf 516155) (lf 9150449837458353291292) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 108864469516324) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 8707610877302113878028) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 846774596413046804) (lf 4764803079)) (node (lf 1564815) (lf 131952334995532) (lf 1564815) (lf 1564815)) (node (lf 58829979639883) (lf 1135043453861691444) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200723052) (lf 127556167467064) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5167521805) (lf 3244397) (lf 1098976173398310948) (lf 5167521805)) (node (lf 1433647) (lf 819734302656217104) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 136347495596108) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 129757137592428) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 878297595049787416) (lf 990899681570095146) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 864774696976515096) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 876647) (lf 122610311593996) (lf 876647) (lf 876647)) (node (lf 9445872513900345131228) (lf 7453367386077380771848) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107127819) (lf 10939367476) (lf 1044942878306795588) (lf 6107127819)) (node (lf 581699) (lf 7084369475098456277038) (lf 581699) (lf 581699)) (node (lf 13282196222757368004680) (lf 860285396503117862) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440913) (lf 103363488710668) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13745036271623) (lf 3260747) (lf 909830488754569236) (lf 13745036271623)) (node (lf 10805780625) (lf 131954482479188) (lf 10805780625) (lf 10805780625)) (node (lf 1495254455082893324) (lf 1116992771199762486) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1990771) (lf 127558315638888) (lf 1990771) (lf 1990771))) (node (node (lf 3154239499) (lf 3506553) (lf 1044942872669356068) (lf 3154239499)) (node (lf 1433745) (lf 1116971880478769168) (lf 1433745) (lf 1433745)) (node (lf 135804116164759) (lf 1004379691844468744) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130793) (lf 7305541231908302716936) (lf 16712130793) (lf 16712130793))) (node (node (lf 83418980840616371656237060) (lf 837759151358033948) (lf 1098981675117740082) (lf 83418980840616371656237060)) (node (lf 11511308765289750364184) (lf 9150512885654113337368) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1925315) (lf 122605479067668) (lf 1925315) (lf 1925315)) (node (lf 2105567) (lf 9003056017858387312648) (lf 2105567) (lf 2105567))) (node (node (lf 10477894764999764770828) (lf 900827140072210486) (lf 7453376426261984362564) (lf 10477894764999764770828)) (node (lf 1026930679425286276) (lf 7896134300734210031662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726091) (lf 1062972118746890278) (lf 15906726091) (lf 15906726091)) (node (lf 3391773) (lf 7305793435686459179020) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 8707908114877520871436) (lf 1597575)) (node (lf 121508719730829) (lf 900825489529700416) (lf 9003056051943247773766) (lf 121508719730829)) (node (lf 1646665) (lf 900825483422728244) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 105015306289202) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13490069641) (lf 3408215) (lf 8707809040083765051412) (lf 13490069641)) (node (lf 15503581351) (lf 684626313834856464) (lf 15503581351) (lf 15503581351)) (node (lf 13826064528) (lf 1135012667535753280) (lf 13826064528) (lf 13826064528)) (node (lf 68727597867061) (lf 1004413780866187334) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1224996691971768328) (lf 783715955024183312) (lf 7305676356389798494246) (lf 1224996691971768328)) (node (lf 837769598262853778) (lf 783709903683698712) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439131) (lf 122610311561224) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 891787497707962376) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 837765199141748782) (lf 127555966140472) (lf 12282159251)) (node (lf 106115557187741) (lf 1080949679992504348) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676933) (lf 105014500835364) (lf 15906676933) (lf 15906676933)) (node (lf 8657969217) (lf 103363488546828) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 7231871355800711905300) (lf 4630683653)) (node (lf 1319067) (lf 1135012670153392192) (lf 1099005867192123496) (lf 1319067)) (node (lf 15638012101) (lf 138546787221556) (lf 15638012101) (lf 15638012101)) (node (lf 16175194319) (lf 1098983324385181746) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 3514795) (lf 945849385739436068) (lf 13624270987)) (node (lf 837765199679471754) (lf 783705505637187600) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102157552558725185994768402) (lf 1080973869248512072) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 1062960575552520266) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 107212048072720) (lf 9002812842170206535722) (lf 3422724115)) (node (lf 1499191) (lf 7600878297068635340824) (lf 1499191) (lf 1499191)) (node (lf 138553297944732) (lf 105012756152332) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067180221) (lf 9002812823478508863496) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84122774184073) (lf 1116999921649516590) (lf 1062960569982206008) (lf 84122774184073)) (node (lf 1564859) (lf 1080949679992700956) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 115461539381284) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 7231889365801174908940) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 990889784488902676) (lf 4765048839)) (node (lf 2214830097) (lf 113255335444515) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233316286277107722) (lf 864791189114060854) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194349) (lf 134153237332024) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321394720901) (lf 3457393) (lf 127550328602660) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 7379562399781945344016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1531287650685304852) (lf 981897974504915022) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16577650871) (lf 1062977068226936936) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190509587) (lf 89620398833688) (lf 8707755008982864412714) (lf 46731190509587)) (node (lf 35737953558581) (lf 9150449835259330035736) (lf 35737953558581) (lf 35737953558581)) (node (lf 942187) (lf 1062972117002059788) (lf 942187) (lf 942187)) (node (lf 9335178535360133824700) (lf 9002893888271801679880) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12550643867) (lf 10939433012) (lf 120959836586058) (lf 12550643867)) (node (lf 1630403) (lf 7600896323561772761134) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 105015978278950) (lf 16712016103) (lf 16712016103)) (node (lf 3178773) (lf 945832893065134092) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9739988966106397196292) (lf 3359055) (lf 1098981673104474132) (lf 9739988966106397196292)) (node (lf 303139) (lf 1080981571400237142) (lf 303139) (lf 303139)) (node (lf 1504262753983479822) (lf 7600923351756606799930) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 8255332435) (lf 134155385405556) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956875) (lf 3375485) (lf 1044943972181000228) (lf 9731956875)) (node (lf 1581201) (lf 9298275985030361579536) (lf 1581201) (lf 1581201)) (node (lf 14430052505) (lf 860278797419986952) (lf 14430052505) (lf 14430052505)) (node (lf 17249018089) (lf 8707493781512778776584) (lf 17249018089) (lf 17249018089))) (node (node (lf 702645114753925252) (lf 900827138327379996) (lf 7453376416366379712562) (lf 702645114753925252)) (node (lf 11584834533905444192282) (lf 1080947480969510936) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8929278100447367282850) (lf 1004410478975811604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 6272559594774731063308) (lf 2056415) (lf 2056415))) (node (node (lf 1279039888305586188) (lf 981891933365026870) (lf 7748542345840383574084) (lf 1279039888305586188)) (node (lf 56630687899719) (lf 1135002771931168814) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846250187) (lf 105014769418282) (lf 16846250187) (lf 16846250187)) (node (lf 3522845) (lf 8707745985290935238668) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155659) (lf 3522847) (lf 7748542315054057996300) (lf 155659)) (node (lf 121506572230797) (lf 878307492936286266) (lf 8707809066472044118084) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 100060658843700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194667) (lf 891817740988891178) (lf 7584194667) (lf 7584194667))) (node (node (lf 9740205143287027277828) (lf 3539279) (lf 8707745989688981749780) (lf 9740205143287027277828)) (node (lf 1400995) (lf 1117024662070427760) (lf 1400995) (lf 1400995)) (node (lf 16040714439) (lf 900825483691229248) (lf 16040714439) (lf 16040714439)) (node (lf 16443662547) (lf 945863686705791044) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706443) (lf 3539325) (lf 1062960569982205988) (lf 13892706443)) (node (lf 1466419) (lf 7379400274593406222360) (lf 1466419) (lf 1466419)) (node (lf 16644751512) (lf 122604673761288) (lf 16644751512) (lf 16644751512)) (node (lf 8389615707) (lf 846758102933078024) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 107212853379100) (lf 8560199075189475590194) (lf 1237015)) (node (lf 138001394393267) (lf 9298239960631389061144) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258149) (lf 945860935041040404) (lf 7047258149) (lf 7047258149)) (node (lf 1958111) (lf 7305577262904345001996) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597587) (lf 3522863) (lf 801722100888141844) (lf 1597587)) (node (lf 8117414155484147122316) (lf 107215269232704) (lf 1062970471895367754) (lf 8117414155484147122316)) (node (lf 13490512069) (lf 981890277923356724) (lf 13490512069) (lf 13490512069)) (node (lf 138554371817700) (lf 1004410480989077554) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5033271307) (lf 3391835) (lf 9003056024455457079316) (lf 5033271307)) (node (lf 1368201) (lf 6420169578360718196752) (lf 1368201) (lf 1368201)) (node (lf 1728595) (lf 981890277923520576) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 1044943978019749958) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88520417976457) (lf 878301992559493136) (lf 7748515307749944885286) (lf 88520417976457)) (node (lf 31339638579237) (lf 837753097467363352) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003407855771) (lf 1098983321566609416) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 1098953083654012936) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7896026202252887867526) (lf 107214061273134) (lf 945863679390810168) (lf 7896026202252887867526)) (node (lf 138551351550138) (lf 819740899725983772) (lf 138551351550138) (lf 138551351550138)) (node (lf 7986815079) (lf 122607492284452) (lf 7986815079) (lf 7986815079)) (node (lf 17249018097) (lf 1044912086343516172) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 6567806583544469602324) (lf 10000375941)) (node (lf 1269911) (lf 1117002671837872200) (lf 1269911) (lf 1269911)) (node (lf 15638012041) (lf 138546787287092) (lf 15638012041) (lf 15638012041)) (node (lf 16040911023) (lf 122608700391480) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 3260771) (lf 103366038798372) (lf 1155085)) (node (lf 2885984269) (lf 927820693310439440) (lf 2885984269) (lf 2885984269)) (node (lf 1089990970954113218) (lf 9298239987019668127816) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986798679) (lf 1044957723190165586) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 1098971775351849002) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 7084387477402337886232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 1004410478438940684) (lf 1827023) (lf 1827023)) (node (lf 141304224653533) (lf 1044909887320424456) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10268876937) (lf 102265520603188) (lf 129757136912440) (lf 10268876937)) (node (lf 11806492703664705568800) (lf 819750793317351470) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642343) (lf 127558314950692) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178761) (lf 801717703244398604) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 882786895388934164) (lf 11208351879)) (node (lf 270361) (lf 1080977173353726030) (lf 270361) (lf 270361)) (node (lf 1053955576127045770) (lf 8855301946572114755638) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177961) (lf 122608835592262) (lf 16175177961) (lf 16175177961))) (node (node (lf 85771370446980) (lf 3277173) (lf 14765490212) (lf 85771370446980)) (node (lf 11745419407) (lf 8043645186436697161744) (lf 11745419407) (lf 11745419407)) (node (lf 12618104419007622332438) (lf 1135043453861691476) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926621122665) (lf 1099008066416705644) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 29139004465157) (lf 1116982327987077144) (lf 1098999266766913578) (lf 29139004465157)) (node (lf 66524279136281) (lf 963853888912982040) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 860278798225293332) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 990907375869902856) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 131952334995508) (lf 1098993770416734290) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 864786791604420654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150666052579048063176) (lf 1004411579695415334) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375385) (lf 882808890453426188) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 990907376138338316) (lf 1138821)) (node (lf 121506840682645) (lf 927848738104918074) (lf 8707908145663846449220) (lf 121506840682645)) (node (lf 127008023109831) (lf 1116992771199516724) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 122610311839786) (lf 8389533805) (lf 8389533805))) (node (node (lf 13490004103) (lf 3277139) (lf 9002902902068126203924) (lf 13490004103)) (node (lf 30239724199943) (lf 5756068777307456864272) (lf 30239724199943) (lf 30239724199943)) (node (lf 113813078204559) (lf 9298059838636526469184) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 1044942878508122180) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 127558113624100) (lf 7600842263877932630150)) (node (lf 63225878437907) (lf 7895909108658213191704) (lf 63225878437907) (lf 63225878437907)) (node (lf 1794139) (lf 891817738707189768) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 8707529810309797806088) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 1080971123422527516) (lf 1098999267303784498) (lf 5838675991)) (node (lf 138001260109995) (lf 783712102706954268) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 1044940126843371540) (lf 7852564549) (lf 7852564549)) (node (lf 8658067569) (lf 8559955859918876213260) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 891794094777729044) (lf 1409359877)) (node (lf 270351) (lf 107215269298240) (lf 1044956073922723922) (lf 270351)) (node (lf 1646791) (lf 109956263641140) (lf 1646791) (lf 1646791)) (node (lf 7584211047) (lf 1004418177570586674) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033385995) (lf 3539291) (lf 1062940778772611108) (lf 5033385995)) (node (lf 1400875) (lf 7379400270195359711248) (lf 1400875) (lf 1400875)) (node (lf 63228026200147) (lf 8855401031261475225664) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104933028069) (lf 1098987173548294214) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805715085) (lf 878307490117713936) (lf 9002956955159259398182) (lf 10805715085)) (node (lf 64324987412517) (lf 83568521281560) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675162) (lf 105012755988492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1711438235534573676) (lf 7231889363602151653384) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 31337759301641) (lf 963865988708352046) (lf 1098986069003108408) (lf 31337759301641)) (node (lf 138551351550108) (lf 864776895462899740) (lf 138551351550108) (lf 138551351550108)) (node (lf 6912794663) (lf 14966816804) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 747674507715854348) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3408193) (lf 8707628896098669903892) (lf 1105927)) (node (lf 1237135) (lf 13086916684) (lf 1237135) (lf 1237135)) (node (lf 43435877294091) (lf 1135026961187029044) (lf 43435877294091) (lf 43435877294091)) (node (lf 62129856946281) (lf 122609640030264) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42332338626565) (lf 3211625) (lf 120958224842788) (lf 42332338626565)) (node (lf 1351139264657915916) (lf 1116971880478572560) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 8929206034056095482002) (lf 117653516222540) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 1099000918718709842) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 702645107102547992) (lf 1062952877561839658) (lf 12013756563)) (node (lf 135801968418967) (lf 7379562404179991855128) (lf 135801968418967) (lf 135801968418967)) (node (lf 23623368736) (lf 945860934504169484) (lf 23623368736) (lf 23623368736)) (node (lf 139104664527037) (lf 891816089439748104) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3959660571) (lf 105557613084724) (lf 891820490975920196) (lf 3959660571)) (node (lf 1153027620231151776) (lf 1080959575597154350) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 108807751488355205487820872) (lf 134153237332004) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326221) (lf 8560090967907697573900) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 1098959680723943444) (lf 13356032135)) (node (lf 10805813401) (lf 119852807913507) (lf 10805813401) (lf 10805813401)) (node (lf 42336231399437) (lf 9150485880549023481910) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952553) (lf 14765514940) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973575) (lf 3375481) (lf 891820483057057828) (lf 1140973575)) (node (lf 131403384971407) (lf 8855337954478412857360) (lf 131403384971407) (lf 131403384971407)) (node (lf 16577650887) (lf 14967078975) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259417144) (lf 630578718380752904) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 83418980732527781374738436) (lf 89620667072540) (lf 1062947375842525234) (lf 83418980732527781374738436)) (node (lf 66524816023577) (lf 1134990677303197720) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 860285395295158292) (lf 1892547) (lf 1892547)) (node (lf 2105595) (lf 1062970467466182664) (lf 2105595) (lf 2105595))) (node (node (lf 15944730714125) (lf 878304194132918326) (lf 1062977068025610344) (lf 15944730714125)) (node (lf 125357748953282) (lf 8855337970971087274030) (lf 125357748953282) (lf 125357748953282)) (node (lf 7181262891) (lf 120959098208294) (lf 7181262891) (lf 7181262891)) (node (lf 3490073) (lf 1044938477039058956) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 1044956069225103372) (lf 1138823)) (node (lf 103914386137229) (lf 1080971125435793466) (lf 1044956073117417542) (lf 103914386137229)) (node (lf 8486430125394151096454) (lf 1080966172666970164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501005) (lf 1062972119015325738) (lf 8389501005) (lf 8389501005))) (node (node (lf 13490004101) (lf 3424597) (lf 9002920916466635718676) (lf 13490004101)) (node (lf 10847144912192639614982) (lf 6862873421732043227152) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16174932113) (lf 981890277923455040) (lf 16174932113) (lf 16174932113)) (node (lf 66528306159669) (lf 1098986074036666436) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1224988445433233416) (lf 878285499884830736) (lf 1099005860212703268) (lf 1224988445433233416)) (node (lf 92487031319405306755432466) (lf 783709901536215064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1558312547386998810) (lf 945860934235734024) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 16980598971) (lf 74770549080072) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893319) (lf 107214061076526) (lf 107764756545592) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 85767007666204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443580645) (lf 1062972117538930708) (lf 16443580645) (lf 16443580645)) (node (lf 1056889) (lf 765688905285795852) (lf 1056889) (lf 1056889)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 1062930883167944724) (lf 2483134469)) (node (lf 516119) (lf 1080969474624847936) (lf 9003056058540317540434) (lf 516119)) (node (lf 1646789) (lf 5637767220) (lf 1646789) (lf 1646789)) (node (lf 7449731119) (lf 1044957721042681906) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 3440993) (lf 103365501861924) (lf 11476770955)) (node (lf 90068884532267569981440010) (lf 783705503489703952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033618214931) (lf 9298239982621621616704) (lf 50033618214931) (lf 50033618214931)) (node (lf 136355885498596) (lf 122610312101962) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1319057) (lf 927831143100301328) (lf 7305712387385840779306) (lf 1319057)) (node (lf 64325255864341) (lf 7084369463003828371480) (lf 64325255864341) (lf 64325255864341)) (node (lf 16913244378) (lf 1004396184787566604) (lf 16913244378) (lf 16913244378)) (node (lf 139105067245789) (lf 7453286321284087955464) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330320810210796666888) (lf 1080959579020197934) (lf 1062958370958917688) (lf 10330320810210796666888)) (node (lf 516151) (lf 900805692481929244) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 122608834625572) (lf 15638257831) (lf 15638257831)) (node (lf 3227907) (lf 6567806579146423091212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 7231925398996240449556) (lf 2617368583)) (node (lf 8191210140627507527822) (lf 131954482479180) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 7084387493895012302902) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723048) (lf 127558314950712) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5167620109) (lf 3285391) (lf 12616925220) (lf 5167620109)) (node (lf 61026049810471) (lf 9150404794865009737744) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 138546787287116) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 129757339156588) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 819744752580083736) (lf 8560172049193664806954) (lf 1220629)) (node (lf 1107989974220161174) (lf 7896071238244798824472) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942183) (lf 1044940126306500620) (lf 942183) (lf 942183)) (node (lf 9445872513900345131196) (lf 7748515291257270468616) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6107389979) (lf 13086851124) (lf 1062957276816310340) (lf 6107389979)) (node (lf 614467) (lf 7600878309163263246382) (lf 614467) (lf 614467)) (node (lf 13282196226605860044872) (lf 1004400584578973734) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3457297) (lf 882782497342423052) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852209159) (lf 3293515) (lf 120958896734228) (lf 40133852209159)) (node (lf 12953329817) (lf 136352529055828) (lf 12953329817) (lf 12953329817)) (node (lf 1495254455082844172) (lf 9150666024534118629430) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7852679251) (lf 129755191410796) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723147) (lf 3539321) (lf 1062957271447273508) (lf 5301723147)) (node (lf 1974447) (lf 1080943082922999824) (lf 1974447) (lf 1974447)) (node (lf 135804116066455) (lf 1004384089891045384) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283625) (lf 7453115184498247565320) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86321931657363) (lf 878304192388087836) (lf 990899682106966066) (lf 86321931657363)) (node (lf 11511308769138242387992) (lf 9298086838244058185752) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1925283) (lf 105015978131476) (lf 1925283) (lf 1925283)) (node (lf 2105535) (lf 9003074032256896827400) (lf 2105535) (lf 2105535))) (node (node (lf 1279039888305635348) (lf 107214598144054) (lf 990900782826569796) (lf 1279039888305635348)) (node (lf 125357547602052) (lf 8043708253324154880046) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726059) (lf 1098983323579875366) (lf 15906726059) (lf 15906726059)) (node (lf 3440925) (lf 7748515293456293724172) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 9003056020057410568204) (lf 1204363)) (node (lf 6936696433977169445004) (lf 900827140743299136) (lf 990907380299087946) (lf 6936696433977169445004)) (node (lf 57729259987013) (lf 105558217064500) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135039063399416036) (lf 122607492333618) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13490135177) (lf 3424599) (lf 1044956069761974292) (lf 13490135177)) (node (lf 12282290311) (lf 8043465042451602014224) (lf 12282290311) (lf 12282290311)) (node (lf 131955221397648) (lf 927847081992372288) (lf 131955221397648) (lf 131955221397648)) (node (lf 66528305913909) (lf 945864786217418822) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 79724190736521) (lf 878297594512916496) (lf 8707628905994274553894) (lf 79724190736521)) (node (lf 1089973376620322978) (lf 8855220865286147522584) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139083) (lf 1044940126038065160) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 909801896485879816) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 878304193596047406) (lf 129754989428792) (lf 14429642899)) (node (lf 139101174472891) (lf 1116978477548339228) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547845) (lf 122606686879780) (lf 16443547845) (lf 16443547845)) (node (lf 1056833) (lf 882782497342259212) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 7748380189865518874644) (lf 4630814725)) (node (lf 1319063) (lf 1135014321366990912) (lf 1099008066215379052) (lf 1319063)) (node (lf 13490495625) (lf 113255335444532) (lf 13490495625) (lf 13490495625)) (node (lf 16175194287) (lf 1099000916571226162) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 3539297) (lf 120957687906340) (lf 11476885643)) (node (lf 1053944579064422562) (lf 819734300642934800) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438002440724053245970) (lf 1117002666804412488) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147507) (lf 1098989372571549770) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570207763) (lf 963877532305375248) (lf 103365501976618) (lf 5570207763)) (node (lf 31339772796967) (lf 819738700702728216) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553297944732) (lf 122604942196748) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067049149) (lf 882780298319167496) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10268893333) (lf 1135002774548742190) (lf 120960372588600) (lf 10268893333)) (node (lf 1564855) (lf 1116978477548535836) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 122609640030244) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 7305676342096147333132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 8560090972305744085012) (lf 9597689991)) (node (lf 4362346525) (lf 113262784577614) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 7600923349557583544374) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 134155384815672) (lf 16175194349) (lf 16175194349))) (node (node (lf 702640716170477700) (lf 3482023) (lf 129749620293668) (lf 702640716170477700)) (node (lf 11142328850567594819598) (lf 864770298393133072) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1531287650685190164) (lf 1080977167783460942) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 9150697582724241866934) (lf 1062977070374420584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801122323) (lf 107212584878104) (lf 990907378151604266) (lf 46732801122323)) (node (lf 31339772813337) (lf 9298023787849274884120) (lf 31339772813337) (lf 31339772813337)) (node (lf 106994141370981130044981282) (lf 1098983321835044876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872510601273245884) (lf 990900778800037896) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14698127515) (lf 13086916660) (lf 1044946176841678922) (lf 14698127515)) (node (lf 1663171) (lf 837765193840148526) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 122608164323366) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195157) (lf 120955674755084) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760533807327459983364) (lf 3408207) (lf 7453367392674450538516) (lf 79791760533807327459983364)) (node (lf 319523) (lf 1135024766928781398) (lf 319523) (lf 319523)) (node (lf 1504262753983447054) (lf 864793388674187322) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 8255332403) (lf 891820491177246788) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956871) (lf 3391869) (lf 1062958370958917668) (lf 9731956871)) (node (lf 1974465) (lf 6420169582758764707864) (lf 1974465) (lf 1974465)) (node (lf 16711868569) (lf 1004393985495842824) (lf 16711868569) (lf 16711868569)) (node (lf 1153058410315284712) (lf 9002641686692668473352) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85772108734610) (lf 89620667269148) (lf 7748524321546269409330) (lf 85772108734610)) (node (lf 11585104751532957909018) (lf 1134990677303263256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 891817739512496148) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 6567707499954620760076) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 1080971125167358006) (lf 990902981849858116) (lf 86322065875085)) (node (lf 47833655336967) (lf 9298276001523035996206) (lf 47833655336967) (lf 47833655336967)) (node (lf 16846250155) (lf 122606955462698) (lf 16846250155) (lf 16846250155)) (node (lf 3359007) (lf 9002893890470824935436) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p34975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x228645e88a0907323cc41c537f80ce095a9bec6a726f70fa43f188e8a25304f4897503da07a44a29bcc2e301760b029bbc66f11d14dd62df85b70dfd4dce30d861d0af94dc60f38184a6df01bc2e0841aa6db04240828028a6d74b849a543e987a60fa2893c3bf0da606641ab503f8f3e1532265c3e1099540f681e903f09ae449a81ec4d509a240f29b4c4d52405481626b84d524094d9e0f380fd04ad08b63cb935f09522294453890b120222cc44e854d045a138a9b2c79726c74d2c13088bf03ee1ff642c87fca6c309b49a2535f83ae1c3c2548514a6bb026c9adc27503954d6638b8394a6af034496d81f4a6574cac87943f5808a0fd29aac5450a054d4e31d86390af94d461df819906a54d3e3cb854d0dd64d3645b88f191e623c29a5c2610a994d2617082bea68f11b4239900ca467428c90684d324654c1e3b887790ea944be1e9803d02e24c1c1f444cb8d26132a894d045225e134c8944ecf9b363b3c2698e988997054c26553458f3e153496787c4a687011c9464397877a0e5a9a0c23d048e072a99fc4fd098d206e425881aa67b091412981caa6774cc4137824704454ce60a484cca66f151428353358a86151426353338b7e16ec3c5431585060c52998c26f03954cbe1f081490995478e26991e2a65b1c5c1cb532ba066134c88552cb8f464b2a994c7a5079d4c9e1f084caa64b16a402a85d501064c8e46887cb91621f2a438c3dd086616d420b482190e22082990c0f105bd0e661de8398a63f0ef438b8398a63b0774112531b8c02030c16153198f1a1a7439653178b0a175298ac6470c8615f2989caed01a22eda804d0091ff211b480c5311884a16141f44c0f890611aa59acb43166a4c44601836f181d4c461b1836718552cd65a18b35164a0d94594530f8f1e1cb2986c46f2415218e2c583ea8fc722c4431466f91621f8a330c66f0cc21e2a985c59b0e9e1aca984c7510d694c1e43287e590961f92982cf671ee213447ac47238ad615b4391530382d607da980c633077203c416e52ff8f1e1c1c306872f0caa236e47f890111b50f263c883b304da0f2297ec6330c1e195297dc793078d153e3cd854ea5f34b7c3d0878aa5ef0f742a38545083520a647c8828a5eb4bd42c8858d24254bd687b858921f14bce2be86ad0c3d4bc60a984ce868f0edc1a3407f80660f9c03f92ef8f922172921c3b324854bb601983e6a5d702e423252e983be076c23252e7909a4b964858820a5c7153c0fa92e1916a1fd648087f4a5bf1c4c388857c81d317e432540e581ca003c07452dd8172119a96dc23302314b6638a85350eb54b5e0e88516a5ab02e423452d38b2a17d431152d18a9e4b3e42a88bb917a22ea966c70f03ae0dfa965c6390f154b262a183bd0e421e2a1f9c04b07e54b1e3498153064108a6341857d0d9e1ada113c227047a08a2962c33109ae04f40b952c38b0e0a2a960c5af00ba102295fc081257b202c3e4c8fb0f914aee09580e0a573051c95bc047042e060a95ac055256706a4041453f83da14fa958c13101c54abe38b878aa55b1e8c3aa52ab8ea61892953c041254d4aa606f81ff0416095a46ac8ed11a94a9e09480e2a54b1b740d28356838702d400b800f016604ac05081c3037a095a951c58f007a135c1f543f78af215941fb52a18d221c84191529f89aa04fc0b9529d84c24a6e11d854d0ffe242c459529987b219dc09f84c0a52f20343f0c8d70fc14a5628b823b114e240440046f78de21bdc3c5529380920fca948c18f0d8206ec377928f8fde22f447a41858e2a14ba0bfc185002205fa946c0b701bd4a2e22085e725131bd437e878aa50f0f7c30080c308cd4a0605b82e1058149ee0a2814304ad204e9408812a4f3044493d9279250d1d7e2a3864909211d763ae876f0ebd496e144925aa50f00cc018802f205a00ac074821721c54a1640c886d916221b21f8c3db07e121c648588d890cf23e443847b18f62219a941c867250323e4466527f803e060a93ec59d07ed49ee016803100663e7c93cc3db00560fc621b83f0911f066c12b47bb8f76223a467c5a9080d1ed63da88ce905b1eec41648698f6a21a293bc3db07e149d61ed83f4a4e70f6c1fb481591f62052938c59907b610e41f9526f87b6167c1fb4877828e060a3dfc7bf10ed49b67cf85991f4d49ae47c8812a4d316ac2ea52678292060a932c11d0faf22e4314c8df0fad068e13880dd0441067e0cf81a30051189631485630c49498e0d0819d005149860cb81950051497e38a81df0a5d31a6078811a847308e4119870907021cbc5aec843121623f23e2c3b307911f0e319879b01e209ac2a788b311721f143e188a50fae237428b811908e2195235dc0bb05c60b12049c1470641022e045809300511ad635d85650d692d0e5a18b5d06da0d8459b4b5d968631a41af8b5c96870dac1ae83691685497614282eb0579496e0a386890641496611f8247044946f68d4846f2375469692c91bd08e6469292cc47108de46b292bc47323a149563bb87750406083c12b5253a3d611cc7f6524d850a15b418d82a4a497492c92690ed064e45d2928c4a914a1493e3bb876f03ba0e5a926c32b066a431a925d0d722da0cbc8d0524980ce01ac12b5247808e060a922d245248e00b40188f78a48f491478080371dd14916017803500763baa921c26d078d) (ReplayFast.packedGroup 6 0xac41c0465991fa0bfc32c53e5913e13929d4c07b02351966628879b275219641d18c2b04da4b449db465998aa314461d865911fb4d8461546598c1a1e6c9d4839d18321c249e393e50e5e08ac56788fd108619641c0539ba73619529fdc551270606ea9f2c79b26ce4e429e9c63327a54ea65cf82612752314417f830105ee30ac5678bd101a21e7c9eb53a98f362e7c9f293a918754fe606893f0a7ef012493b53d38f3a4f4a3eac7eb0fa94fd614593f390222192932c07b24c94fc607882b102324c049f7d2e50fa14fb612781caa7d71c3c2258516a7d3498c1ac53e781f611fa9f2cb9f18aa0ebc17e82f305fe2b3c5e88c5127c7097406880f10c661e3c3079310a7c3097c9a253df8e4214ca9eec26101a24ec69c893b1117208cc3148118a7b71b2c0c984e4a7b306641ab53ad8c624eb29ebc0f1103d4f5602380e0903f1f1440f8118a7a74eec9d08654a7a307a429848018fea2002483c72f0ffb1ff448353cf83ae1c3c1c053cd83f21fe408c53cb83320d629e4c7fb10754f1e3c8861726f94f162ce83eea7871e4c3e253c183be14c29dfc63108f94ed62e08418a76309849d8539d8f1e4ed49c848d98e12242431982b111b24b94421939d05b94ef60f487210a614ee63f888ae8cb30ac49dc46538cb21d8c32953bb84be4eda9d4c2610a9a4d1445a8c2b0fea4ea29dcc2f917a14ed645a88b911ce23749da53b78f3a1f129dac72f0ece195240fc7d910a90b4e3e282d3103e214a9d9c79f0f894ec69c892e103f14ebe45d8824a75b03cc23e53ab8c52046a9d4c39f1832035c9d3c1cf03f14e960fc92e10a994e8e38a8530a743215c471539f8f5e216a3f4c7f50fd11fbe3f78854a73b08cc1c0539b8a9a4e6645d88e0a72f21f43e853958c6e0b7a3fcc6290ff14df62a693678e5e4d5e47388b4a693231c459533f84d60354932d2650a994c963de8804a64349949c85311823219543ed88e2a61b163c9be52fd81e6046a97dc7910a994bce78084d51e4d4bb645d854ca5c7212445f52cb82a61a4c19152c5801a00640c152c384ba4d5a954c0472551303e1ef8c0ea5030f8499f49118b364bca116c6c10459243e2119324921b0984971407f87a601fa485c7970a9924263c792fc9203150c9b348ff88e24c3247dc033262123e638992ca91e70a149a448ed87724c8246fc3b325f5218e1e98862919f0f4c97648bd87aa233a458c27d258522b601e92c490b30a1c940431185060c4216ec3b905b90ade14082b688bf0f5c22f440987aa10221a4c3b706910a5e13f8296852709fc149429584fe0a5216fc3b905bd0b661dc82d888b70f5c22d4345876e0d1216dc3b905b50a2e13e828a862f0a0c18b431385060c4a1e3c3b3078d0f161d983c487cf0f4c1f343eb87a60faa25fc3d9097d101e1ea840689770f6425d44c387b2130a25ec3d909791ffe42c87fe90af216442b484990b2212241ec8591079209e42c88268fe321643f847db90b21f6a11dc8bd0475226645e88988ff722f43fd4885917a2212425c8bd11591f6645e87d88fdf22f43f7400b9096002a408c84b10211f3e42587ce8f9b212c3e64831909620c23dec8b10f792246458889091bb237c46e488391be220a40fc8df103d225e4798896906723cc419489f91e6227a473c90111fd229e48088a6912b240444a487b920221ea422c90110892076480881c918f242c46347c192161f02452c90b1149226e485889a90fb242c43e48439216210a41ac90b1069235e46b88e69083235c420487391da21ca41fc8fb107d230647c88c08f5f23e43d7488991f222223b6c9110ed9232e486876c9193243c3b648c792121db22afc8c70abd2316462855e9187230c2af48c19182157a403c8cb0abd2016464855e8477201411d4803900608ea3ffc80704751f063ff823a80171f0400547bd8f7a002a3dcc7b900151ede3db800a8f671ecc00547af8f5e002a9c9c04b24e50df61da837c86ff0ed41bf4381876a0e0222ec3d708b913061ec84c0a6f30a1c9bc527d87b649f29b8c54326e140fe136903ea6b30ef49ac43f587b60fd20c2c54303094ca61dd9328a65b0ef4996533987c24ce29c8c26b0a9d4e3e3cf9242a5d30f7c97452eb87be4baa978c69325e14b561ef92d4a5470f4c95152a185124a82966c3b525994b761ef92dca5830f5496043f780920fda1f9c3db07e54a4e1ed9292a71b0124939525f8a6a497a9c5c04b07e10bc61e082f08923151c24842bd850e0af2160c28705810afe14382be8a57150c29543ef87b60fba235c3df08d511961ef846488c70f7c23140938512024a1aac3bf06a90d661df835886b70efc1ad44c787c2131a1cdc3bd07350e561de839487270ef41c942a5850a0a92161c2870585497605d925c8d770a1c35d431d85120c72190c2890641133e1f084ce89930f84264441987ba106227cc54509f10d4e1df835286af0efc1ab432585120c9218fc289063d0c8e1448322858b0a1c162441b87ba106a20bc3dd082d104e1ee8412882b0f7420a446787be119a234c3df08d113361f084cc879f0eec1e745338a8614ca297c5430a5d14b62a1852c8a63150c298536f87ba4dba99ac3e126694c6e143931aa58f0a2496352a5877e4a929c4c04b24dd4e1e10d817ea70b06e49c1c8b70fd723cc3f54801900208ea9c0c20104ad)) (q (ReplayFast.packedGroup 6 0x16a467ec0550811200e6ec880319fa37846ee82f9299e37cc15686e9013e37dc2cf83f4a99f10f46f254c1807605c4a40d297051537766ee85e51bcb16641288243299d37763bb87850dfe359e59382ac99fb200c0d482510486164c01f828b101e202c33787b519fa359c0e594d3013e0264046817109ae37dc6ee86e109fe1bec6f98de50c9a12926f7c41f0b524c5a6f2c5d90ba2107c2d184191bc9377667e8d67007e164c145880f0cde200c0d494d302e2135c6ee8df69bd70f041dd830499fb200ca408cfd1bee1bec6eecdef2612377267ec80329aa37542c9803f0516202440787e3038e33f4a4087cb105206a46ec94c1083a10846f286710b6a37ac27f8419009e01f408884a49bd716d417c85e70aca19e41dd94df1bd60504268831506ca308aa6fc4e9265d530601f859307d25304268804f00aa37ac6f294dd89d210cca6cc5b50831200e6ec83bf07762cd4a6c86fb077e0eec6ec8b3529b2537437094d51baa37cc156858711622024407880b105219bc3da94df1006359a593c59f164b10fc1fa4803a9a601cc1df83bb166a1b841de83b1078204d4a718b29164a2c9c58b8a9302da0d0407882690236073c40154e3877a0ec41df83c1035a06c4a71836318022f1c18a8abf0aae1c3433d80f1023617443e886330f3a231aa71c3bd07620f041dd8bc918262b0c078811b0fa24b943e0837b05b12cae6028b2b06c63072a6fc04303020064a6d8de129be538609a80a0a9bf107421a93170b523792a6dc04329b553760158031007e33f46f094db8b3e10fc93a54d9877e0eec6ec8b350eee1e1437f94d9005600fc9388de0a9b337646fb83bf07762cd4a6a8dd50cf21644370828b101a235c3528725077a0eec1d38ddca9ab0ef41df83bb063e0c7496394590d1204e46f58d671bee135419c803b0b220a2c407880d0cde235c0b894d503521b8459a8dd8a9af1d3c1d354d5877a0efc18f86750d121a9c6fb54d3877a0efc09c813d063a3752a67d275299e534602581caa99f16641fa54cd8d0e4ce2a65c7d7284953261da8709118d531e3ce881f84d2207aa62c26d04d62b82346c6910d19530e384872ea83703eca0d54578e0e1e441309456a98300c42c88335297f020ca5ed2bd051552ee13394b983721fac45b8550a96f07a4390852ea96b1e44a2b409181fa03fc014408983b607640488089005152ce3cf942498a309ac62854b18d96064c1a454af831e1b0427154ad908a232aa55c59307d152a61b3818d0d860d22a53c60f0e6552960d284f8a44f1c1c9be50098d821bb247fd00911fe47fc2399226829b05440a68256a947124424d54a1887650f2a4fc79727f7099c9fd549d877a077412b549b83ba0e62625c07b18952e7e9268b9ea9330a6417853b384da21349d95451832651429e7c2b1279d525e2f382aca92b083493d5493a8b2492aa48c845109d523e05b948d8bee0b02a45d2e705b9509e1d09426a91309b49d9548783ba4cb2a42c35d15ad520e34486b6a903071c156547f84924de41cc547d81e60974a3dd2fb28f31f5c08c4c2b8f3609ac615547790060462a3ac04101bd4a6e0c7929aa8cf519c0f1831ca8e7014c14b547180f606eaa33d2c728ce0c7aa37c5ff058551b60b0825b03ed51ae13092faa8d31c1c39752a186464a84349852ea8cf1a4429754658ef24a841ab546380860282a30c8831171517e18492cca8bb0c241bf545b84ce515aa2cc1470639515e2a69455a6ae1cb2a29c83d0ed94df63c8937ca8a31b2c1a347e9803205ea0f9c7e903e5513e3c7825d0c1e4f96068931091034f94440544d8ffe221aa25c1e304ad1ff63fe81f8920f073c384890703f14e76307939ca8931ed44615411a8221172a23c1d306fd51162ea94438f6a2172a20c04924f950fe9ab854ca87b011493b543b8fd621441e354398b7a1062a1bc1c702fd50d62b185730d6d4f4616082bd0c024f42a19c3010c4950c644f88b6a72f4e5c23e542f85fe1892a16c5970d6d07d60b181f4a8571f5ca045429914e22d2a05c7c503f21fec42a4c5181e6046261dd3f307d130ae31880f3262123f6306940c8cb3226c459855085f3196417c830311f9022e0ec81db01150be632c82f904da0bf461548219042195217ccc3b05f231429ffc1d903b600a217cd40b0f360be432c4bd18c224e6a17cc54d1172237417c8bd10c6631563088654989706340dd4c198d0e4cba5cfc34b0641200e3148802959f229c43f47d58faa046a32ccb9f159e312c61d80d527fe09ac32c80f102321f4431492e5117215343b1879105ba315415782b11832509e0ee931ea84b09ac2a84c4b89421294a12810d0c9230ec6288611159e03543cd826b272222dc45a88b9113e21ec31488dd08ea046432a8449046a1dac24883f908161394625542598a21e6c567826b17a2508e2a894178c6603c445988b925ca18a446e9301282e04623e1c1d70e1e1f0aa10c7710ef21d6aa0fc6d50f155076225941b8c6e11f2346c68d0f15506631b82dca82f0b2c32a54158baa504e3da880aa8231efc402540f8bfe0b12a06c0f10c664c429cbd39702312e7e5678b9f187609749d88c5105fe502e9a28c2aa763034c12e93b0a81303c408c5407839e1c241c054058bee0afa447c545111d500e13480d5103d50060bc817700514ffe17b8bd0a7fb) (q (ReplayFast.packedGroup 6 0x18c40155438ad6187a947c425262d3b862cd95529d7315842b586229d5f04ac753c043038e110c0504e73a51e06e272ac64d0ba539262fa92dc9c8b15cc3134df78b361d34358467b91ae1a9a031c67b00c637dc7228e490dc2547c1538db51b62371420f85a919f200cc02a8def119a23443d887cb080e020423c81110cda1282724c6b50e9e36b2722cdc51b9e546417c86e91b51018e33d8df72a3e1ddc3c280631c8a3a9c75786ff2a3e0be43748e489c8b3ae47228e731dc238d4a8c8e55035200fc145880f0cde1f2c3f195430842347c0e38d8f09ae04f40b8554383520fa426b8d8f038e3a5c68f4e55877e0eec59a8e54aa331ddc3c286fea253135c8944e9b807e550c1454e9780aa020a739c41f0b5200fc3bb87850dfe0be41538e7300aa0a2c404880f0f621f2c204808309c239fe0d485069ce7349c3748d049c8b1ddc3c28e8f1d2e3914732c6ff1a271ba417c4d0f807606cca5f40638cf637dc73f80631a1e344caa88e729a27108402a803f077e0eecaaa828b0e9a203c40587cb0f6a020c6f781a90dc22cd47284d0faa3e55447324063aa3e343c0318e9a9a1f0a9c68f40639cfe107c687803f07a6166c13e877f04960efc1e0828b1012203c40587b10fc61ed41f38def0dc21ad435b874d0ada19d42b98687054a2304297804f002e018c2038469089a344a73fd51f1cfe3a3ca8c85a9077e0eec018842300aa0a2c407880b0f961ed404185d503521b8459a8e44aaab16a42cd84230516202c3da85d30baa193437095538c3e39062b986b29bef39046d68df70ea63702aa8c74f1bed3906aa89553064e3974aaa8df71c81555e0068019030155563a78e40aaa73ae471e83bd0776535c71055519d720cbc19a8e1caa9f504c2e8554390161ed46f7552398760a2a33dc67b2a45549602a81b30105548e1de83c11d72369471c95250ad60b24a915525877a0efc1e082a5002e0b24a924eb9877a0efc1e0831f063a15b4712c0190549381e1de83bf1d2e3754712467b8cf63a3c6e28edd054e347ca8f8ea7084200fc7038eb908da233c432881105160c9c72a5541816e0b12703d54705923842450c56b0b464b7423c84068cf719ec70388a0aa330a9c6854e079c0e0a9c6914e079c0e54641538d12aa33551c15382c91a01381e2248e069a1f547c1df83c10b4616a415280631a1d381e3bf83bd0f120efc1e08e070ad6180c152801705793a6e1538d0e9c0f0ef41e082c9057e0a9c68048a18cf60a9c67c467baa3e0ef41dd867b1cfe36d4755803f084a228474d846d07ce219440888b1065a0b346bf8e651bb23522450d51f2a8e0b24703467b8762550c6d88dcb114219ec6dc48a1806616a4211805507aa0a0c23685eb07ce216c432885d0f6223043e695408cf700cc2d4842300aa0f5414183b12a8e36842f6951911a220142e985d50cea1a0433f867b0f2a193c6de88c91142553c1f3885b10ca1ec43e68409295e020aaa7c3bf078211cc6e08d2f0a3202e42668469003255262b582a4aa33551c6d085ed006616a4211805507aa0a0c43687cb117a1024041847909c206a4a8c8dc10a3236f428386810dc223044668deea72f00cc211880f0fc6233c239846d272d550e2d4842300aa547c3c482550062550c74995490592203c4058e030f961ed4aa380810ba61244aa5c1110c9a1282aa4c3bd077622c41968d7b1cc20e9416682171a89550eaa484232a86233aaa4c0310b52108c02a83c10776219442e87cd0f6a02042e981110c9a0c12aa1c031077a0eecaa1954908e611b49cb88b1065a0b246b58e011bb234d29cbc5a908460154404880f10161ec43e587b5117a020c04085d304c603cc3279396aa9300c42d4842300aa3854aa487b108121384aa5880f10161f2c3da80830baa06a4aa6c6e10a0d552e1de83bb11620b1c1968d5b1b2a376473b5549806216a421180550f8e20244668083116217541b68e58aa87550caa38ebd08de53946ad5547877a0f04aa2c60101860b12aa1c47308da550c05b80c31a99550e1de83c1057955063da88bd08121a0433f867b0106174c2ea8631295e1e5445088c8aa7710dca9d553f85165486a9084beaa7b00c419788b0aa77200ca8183c1077e1584152800d24ed54e6a2485d4aa6f003493a553596da54aea958c70aa67004493955318f5e54be404828aaa5b15ac233483ba5da20eaa95c36306ce326aa0ac587282a22c2a94c8690f65549e54a83651531549615e8dfaaa470afc6fd4de1827a0cb46f055219122203aa8fc3bf078254762e0806f0549546e01d833303663782a8cc3bf0782118c23295178ad6005c15255158bea4b52a89c0a12a23005c070550f87820eec336950d82620c12a85c81105155426370850caa0f19c424d55058a324b52a81c43707dd540627494ff80ca1062a7ec753043a0eaaa7dc6670c4953e610e83bd077653de3a883aaa9eb167c9c654f3887a0fbaa78c43d29df16641f754ed877a0efca75c1530d260c92a74c5f50c3d49c60259270a9cf32d41b38c66904f0f041dd867106091db6413876ca9cb0ef41e08df2a9c70ef41e09404a9ab05c49bb86a69bb3085c1d24dd58d120c7a6cec3bd07760e92401cd9d29aa375440183271bb1534e10c9246a99f1a1c3a686b89bef0ef41dd83a69be702dc15e4de182e24a5c4584ddd8846) (ReplayFast.packedGroup 6 0x7b420e8d0b1a010d0ea728dfb1c2237f409e832d0b2600fc145880f0cde0aac0b881b31a010a461a1829106f638d41e083bb0ce254321bdcd6f1c7a0ce43bb87850b8a399470e43438522164c01f83d300c609fc7158d73027a0d0c2d58de1051606a4404880f101a20a433787e311ae05cc1f488fb03da096c20e837b0cf21aa435388c1062e1e342f6890686f7349ca87951286870a446b98e2b06860a440318c59067e39721a1c593007e018c1458679027a2024407880d105219bc46b8315062e22b40b886a90d4e0cfc1a1837b04b61e340fc86ef11e21fda6b9ce2b1b3219e46b98d8f1c82360c1648d950cce4b4a147c2b3051d35ce2c98d729c83164c01f83bd077639041f5846d1b2a53f46c54e418b2600fc9fa4e2b865e0cb46cc4291877a0eec1488e2b05920e9c3a78d949c5702c403183c1059238ac196813d18b22f34147c593007e0f4c13f828f2a6131661de83bf078231641588bd89c570ef41dd94d71c710a461488e2b1b060cb409e8e4105923af2720c593007e0ef41dd874f1cdd0a461648e411b2a38e42c9803f065a0a2c1e982909cdf0eac0f68e6ba90205ca720c74f1c990a4614888089c430874a7b4d77909605d47308d411aee53947004d779aee0b2473b4d77807e164c7108d77065a0a2c40483d32aee380414884d309ae39ac7378e411cf50c362cd86b88523018c13f83bd077e0f046048c15179a0c341484e4d8b3617d43134e418b36533a703c85711ed201e18b8831100d015e13f80a900ae002a68bc5631c81342e095951282eb05d4425cd2f1b5a0ef41dd83a5043a370215ac1ed253d06ee0d98425225d05d618381750b2616447034175856a342c94881751d1e342c15a81bb252205d469594ed1a9e134c09f803f067219dc145884b101e203433788d72afd05d6aaa94ed02ea134c26b8d7b1d9905d601f94ed2ac60ce4145880f0cde1f8c1f4841d01ca07b494f81751c9a06a40d98d1700820284ac1c01701c5558e01f95632b060a2c407866f02e607b407255138082544aac3c0112b0b007c0705583877a0efc199831f0d123972aaad5551aed560600f801101c55556072821d1b154a4615a9291026234aa948c06325220444685803f037653b4199828b101e203433787cb11ae5604aaa95832b0a134c0948d16ab0b018c01f811106660a2c40787cb2b0219bcac255638272558aac2c333007e04a4a7683bd077e345c693813f0d1205cc19281ed2af5560ea7684d70252345c09f86772aff05c435383bf07760d9c1b78c60aaab018c01f811106660a2c40787cb2b02355c1558cf2a523342c01f82b5037653b40988d4f1a56212c747cd7b1abd212e19c884a9d0f1654aaa4d7b877a0efc6ea4d0b856a06eca7683071d1e3a1c6bd803b2afe209cac18d0b10970a2c33b84d5027e0f64031827f07622024407880d111219bc46b84bf09824a7c0b886a70d521b040c7870703a2096c3c686ef252223d4029884b04761ebc05585169a17044401d8d451a16018aac1c3071c0d342e145880f0f9656040948d0aab03014c0d9807caaff0ce470342b5877a0efca2c429185220ad44605567aa1623aa722c5651c895386031828d05594ee633885e6a577014c04141bb877a0efca2c81ba9d0713443534e0b89a2380e37486a68377380ca7683bd077e06ec6c38e0b09a23a0a75fc0630b8a0a3474fc0730559382e1de83bf1c163a0e6ea8d989c1753b46c386772ace35ce01f88b1101a235c35386e91ae506ee701803f07a6018c2d594ed04fe0ef41df8ebf11622024407880d0cde1f8c46b8e0b09ae4a8c47d83e9083a107c74181bb1a2e3a7c020812b00ca02840d481711c9a04e437483250cea1a9a0ddc889027e19dc94f8171118212fc26086a70d52096c0c784510e0e4b5c37493b903753a0e444806304fe353c6798d49027e19dc03288c1097e13042708451082a12046a64e0b807e22c440787e30cde0f4ca7683bd077e382c6a78d5f027e134c34488fb07d205c41928cf3083a06a4008801929c1382e01f88b1101e1f8c3378e8329ca0f4ca7683bd077e382c70c813f09a61a240b988fb064a07b46808011003e4aea741c03f116253b41de83bf1d063754766557d88861292741c80f0cde018c2d583bd077e04fc269817303da3a0c192957b8022007cabcc13101c1543e0958d269d0719d43448e829d7f0ef41df83c106720c7418f801f0ae61a241628d5f1c320b24a878ee49d070f4c031827f1012222446084c10bda17bc2878ee52a2a3afa701c307077a0efc70194591c0e0ce46bd4e03a9da3a1c1ec8d4500c616ac183827f077a0efc1e0831d28b20c7c7038139003e35ec33a85730076135416288b11c06202444488c1098217b42f7850f1d2654547415577877a0f042fb9540aaeb2044458557388463a5aab8cd45058e380aab7c0a708b555b6ab68033005a3512ab6cd0b007233caaa3cd352a8e3532ab5c5a90ba555a63439326aacf0cd419c8d7290070a2c9f983e680c7200c1548062aacb1bec2f35563827e0ef41df94ed064a1a247665561827a04fc6d294ed1b79557e97783e8aabb0864070555b866a0a2aaacc03307d24bbc04055558cca179aaa9c86d100955462b58626aa770ef41df83c12a2f0afca8b82bc80c754ec03195510b0e16146d855519d1e164c6e24063aa76)))) (q (q (ReplayFast.packedGroup 6 0x19ea066cf0f1e020b3477440778aca158c2bf856100560044007800d027e12f433b8077019a3c947758f1901ea224c44487e511ca07bc1988f1506460e0c1658f1283df19dc94f86a903da1c942a08f2081eb0f6425f84c109c2143c20c84691e3a3c7c2d480a70bd611c465d8a4d07fe4c92066c677027e0f6413e8339019a3bf407a84bf09821384287841908d23bd477b85a90bd6157c77c88d70fc21aa494f87250a7d03d619c80f4819b0ce406680f5aaea224a066c2cd067209f433b813f07b212fc26084e10a1e10642348f611eca16a40538d6f1ede0ffc65d84510abe1f8415a853880ef19dc09f857f0ac21f7c03b8d0b0cee04fc2bf856107b207c40f78283066203d43378891253e07b44ed842300aa32ec06687bc83df158c2b081ef111622344348873047211c48668467090211e486586e38b52108c02a84068473158465d84232196105c4838479219a029c2f5845a83df12fc26084e10a1e106423490cb1b3a433207ac8e90cee1a9c37080f50fba222462c40f591d219dc35386e30dd21b840f886a90e4e1c9409f83d9253e05c40f681ef035206ac11c87bb01ea150486740f5905e0a0c18a80f5062d08e625f84e10a1103d61db878d103208e42d58053052a1ee407a929c84730d2441b884505960e020f8c677027e0f646e490d30662346c18a83171aee23a435486a70f1a1c2437086e318b2224c3f2929f02e207c40f781ab0e5e240c4828839047608e402b86e9069135de33b813f0cde22440b88d77097d346e33b882f1052224447286a70dc2316203bc57f1a36159403b83371bf60c8a6fec2cb217537ee86f90d705960e0c85a49db897e1304270850f083214e487d4077827e0f644ed88e911d619bc03b49db8afe19dc09f83d90d4e1b8462c88930fca01de94f81711bf601dc61b89db019a002a6fdc0d71975316633b813f18b212fa6cec471084632ea68dc677027e342e19c8d1a8fbf19dc09f8d0b0fbd346e1458809101e2034444866f11ae346a6c7c7170ead361e2d594729a170ce419b8f9a8fbf342c0b887dd0fbe1f8444487c9101a12fc45884e1083255cc7d04d0b835219dc09f8d0b11122394a8486a6897b04fc2b2857f0ac200ac008800d097a3eac77f8d871fa61a041968de1051606a4404880b11121ed425f84e10832142480286e11b1716a421185d49b0f3eac81083231fe60e0c6c1c2c91f8912f609f84bd22323ddca8d91cc9aff20543d94d0b897e138428244bd897a0b3479344bd827e15942b1856100560044007800d07b20b346858471221211a423389070a1e11e488085a9084601542038a4310de21ac3f2800b0f76033425e816f1aef13846b9c1a90a09342e09f8cbb0846440420b8419090211e42709109014e17ac22d88750f7612fc34090d5064643b41c182cb218519ee238845a87fb34041fe8453a482445c166901e87fb158c2bf856100560044007800d07fa44547b9901d067235cc33b813f0056003c00684bf09821384287841908d2486c9158055014e35ba1fec677027e15942b1857f0ac20f64685926d1df609f419c8d771ade35fc25f84c109c2143c20c84692002402c2298cbb07fa140c37085eb0cf6157a6bfc3391ae535de09f805520021064270953e9ae7542c4494d6f867209f433b813f07b21ebc00587dd11ca224c68dc1710d4e12fc0d48d1a9a170b34685833121a243a419183831ad70b2c8604d0b859a3c8c33b813f1a1612fc44988890fca239494f86a903da1c942a0910e9a170b3433b813f07b2138420c90fd00aa35ac65d8a4d07fa342c260850f08d2441405385eb2649342e44988890fca23940b886a70352342a6b5c13f08e24414234850f0a0a13040d48d2b9126349e3f281709a371384685c6e10a1134068529035059a3e3a62cc4e10a05305636e94a4920f158c2b08481082e005c233455d806e00c4779431186220a2a2aacd411aa60ef41dd821b29ed0a3e2c9803f051502c66bb80b1051d0d0e2c8867905160c54188c82910110a3e6a285551d1502c66bb884b02ea018c01f8593016234e4695832d027a0a3c69a8d3d067e0a2c404926b10520c542ab86750d020a5c6a7804f00a601746798d49077a0f0421a84e908324c9c2b5801f05890a462368d5a851f04f41968291051d0ace3e0884c851f018c1de83bf0782302460a828f17990a4609e832d0b2600fc26984d71a9e354c6af86871a7a018c19f828b101249ac4148867062a0c442ae855705260a5c159804f00a601746798d49086a13a420a84c708f2143c28c845f1a9902c61de83bb052202c46b784d71c62388471e40b185220d0c48380b109a6135c2aa8ed91da23b0c2cb86870df61ada2aac21d1b3902c66c78d8b29f238ac6cc84d11b0e164c01f80630516316440485550b4616bc4338d7f086613a4209841908f20064264850f0a32360c058845e920f018c2d589071b163164a7c8d9898b3164c01f83d300c609fc33c832f09a20a2c6c38809118217a42f795051b05241e2c9803f065a04f41458809101e49ac3378d9d03da08740b681a900c616ac7288ebf067e346c14b8041009e01747518129086a02823fbc25f28150dee09880e4868753941de83bb1ad6135c7068e211c310a46a728593007e0f4c1488dfb1ad60cb409e83431bc20a2c0d4880f0cde1f8c0b983e911f6) (ReplayFast.packedGroup 6 0x63445488af107221243ff94a900ae501a7bbc54319a12d9e5b38ed29e3f0e0c73a4ee980ca4bda71ec4d709a238f46c84b678a8614e429b8ee916ce3a447088ebb08da39d410d83a31b22340478ad36119253c3e3be87750a8614dc29c821d0ead2d9e5b387750f061bfc7874b678b3e2d9c592938926793c3e21b9354885b15142a3842c9e071584aa84ef98672371a751c3310a86510475185370a723a4439281ed0b1e1aa49bb88ac9dd33b7c769888d1ce910b6032842d08293b663a68b689da316749c94ecd88de0faa761c0c71d7f091412685430a72223410f4ea38a8a150c26b84d51d223b1c93e801109913a3e0a48d909d1715142a1854708ca118c00f8573099d349e69388649cf7086c29c4e6f8a86151c061860108d539960a38e5d8d120c8a728c7510a7539062a185389c7b05247634b6796ce2dde3928ed316d3150c29b4b6796ee3b4c5b385450a8638f45b48b6509523b1c99a84cb02921a1c71b8d911dc60cc45964e3d8a8614dc29c8edf0efa1dd45c18e911c6a3aec2388d59043a53d43ab4e358a86151c2328463001e158c9394b839a3611b475d40f781ee03e43d74b778a86151c4498ebb1c6a2e0c5bb844b16dd38d676987531ce938c637093369c5715142a18a409c430e0c1d24e1da6ee1aa270cc6890d7138462a1854725d64a1c4498d591c260b2c76f4d9d81f650625b3cb671da52de621a888a96cf2de46ce8b669bf71df43ba939304364e242ce87569b3b38447488d9d0a8614e410d8e7496f315145bc8dfb1d223846a50938b267937ee6fd8ebb0a8a346c6674dfb8a861514671854719b6112c6674dc984c232ec2a64d9d9a0236426c9c03f1b8d35de07d8637291535be09f86772649352e10c80e49a37150c2a392eb112635642398ede9a174d342a44d0189ae134c7718c591d8d32ee9cc865697031c3ca56945e96e71e749214b678a8e15145b9854317022d9c6808cbb0896356476f8ebb05964a1c7094cbb8a8e15145b985431702224c65d4d018a8e15145b9854317024bac65dcb6708963aea462c8c51a8505262a285430291316634393349487087c29c414982921322520c3e125e1276e3a98903843614ea474c339051523966a5936f1a6523164468d549127150c2a388918bea118a446c5430ea614da445c065082921d63c8873290d71c840f483988cff19fc3848316906f01bc9da482f8d36242c3efd34d0dd91f763d192ae8f77510c2e947b9829a4c9a397c37905851c9e02e82948dcf0b1c79a467b8cf60cbc1988f008cf73c0c19c8f148bdf0c8c2b982c28b932244417455f8e2a14aa29fc5f70c4d130e2fb862289770b84a4644538cda188a1f6c5f508cd0c46300846880130124022804b00560044007800d07c6167c2ce83ed0b3201dc00484d504723ddc97982cd1dfd08e6006800f002200ac00484d50622408426a857f1f56158c09f82c91f8a3fcc1618379070608e47e94311801a003c008802b00121354229813f0ac60f6418891190596430c87682c305820de41c182d505c2435485882830d0216ac02982951032205c3e587bd105a032418b816500f90c46006800f002200ac00484d50ac615fc166813f0056003c16391f322d60b0c1bc8383232a08e6340832d03e30c4418b400980123402066c50d056a1e9c3c54009819a15942b1857f0ac207c400484bb047112f616690388977158c166903108ce11e425d8479119a1ec43718481205d12ee2bf8907205e108c02a86e31b1621bc37087cd256614321ffc53703be15021fec5370a820d260ef8532856b14343688504847342a481b90950472119c40484790f621b8c240908c80130f640538009215240dc33b827d0472202441482b50bde413c1a49061065e050418b87af06f2014c16282e120850d26191838320f50ad611c880d11ae20244338829214209f433b8d93014e0f6446085a70b4a16a42d5908d082e11e422f850f096214443d780510a6e1c9415a906103de41ea15ac32f062a1a9437486e728a60d2211cc2b52a7a4182004c3d90bd611c416690390cee40cc11c88750f7e21cc3dd83fd205e106427085eb07b2002440285ab20460b2c81282e10581002600482830986409c28781ef20550ff62d484231482231211cc4710bd6029c1ec80f508ba11e425484b1082e40bc2d4842300aa1024520952883e3158c7c88f791f2608e4404926b097901de2b285630afe15840158011001e00341ec83fd00ee03340f88f911ef23e4c13e8677047220243d888891f0614fc7c485eb118216a47c3841909c20ffc25d8f7f0a1e07bc7c6453f88d2119c287847909761b8c27084191f0d12f61648f7d05820b541708f7b08a316ac029829484731594a9e8f831efe0b2411c8f7c83e315942b1857f0ac20f640f890a9206e19dc13e8451211a108c02a8cbb097a1f1c06a8080897b16a43d888c10dc6113423c84672129114620c84e107fe0ad483043ff8cee0504a90953c856b0b1c83d904f04730e0c19141f18ac615fc2b083d9059a40e433b81f1205e105c20c890708f2138481885eb08e203d465d8a4d10ea1efc46b87bb100a12ec2e4850f0d4640cc392853683e319dc1ec85a90846290c65d8471206211a4233850f08f21b8c435886911ae1eec46184bb0c12138435186e10a0507be29b853907420c8a07ac0a70bd6)) (q (ReplayFast.packedGroup 6 0x390270bc26b2641384e0e393369c230da4a1d81b89ab34e246a348938cda1892054c0a9112635626c9cc591b1135666c98d59015239bc6d1c2cb1b45382e1658e1a9b8f510c98b4d939ab2373206cc5450a8e16ac2d480d89b23007c0bd464f8c9e107c6c04d598152356473782cd058e385a6acc893015133c60a3817a8803100442e46bf884a233a06ccead26de37d2054c6bf015203646788ce91cf1348610d85431ca133c606c8cf10151340636188c699e30b342a189da99d3150c73d49db9cf636ba35fc0d901523b4435f803719d11afe2a189db1b5e3b6435f4cdb8b56174a35fcd0100ae3b4467881490a861afc66d89db1cf9336e43088d700ae3b4467881491a3639b466d8e429a37150c4ed4d019da2150c4ed8e6299e3161c2c28db299d300e46d947cf8bee0b0a35fc0570d7e1f3c75984d11d811f3e3ba87830dfe1f3a35fc5471d9a0fa435f841d19c704d424e4cdf8b5616a466ecd9f26de36da66dc677066a382a3e7c46f07ce10749aa46bf9d663a1468a8ec107b2134447d40f984da1e7c1e392cf207d03660548d8501f21afc6be803900ae1614237841f07ce217c46a88650f9e029c06385430a8e14e429b8ebf03da1c946cb80d90bd6552c30c46bf818e015c35f8cdb08e23afc6cb4cdb886e336a02cc54300b21d4429b4cdb8a8e126c24e830319a34d8464346bf8846528467b40f99b0203e46be86bf1b2e167421385450a8e1c2ea9b84148d7f0b346b244b98f5e12e446040f98152361466885470a8a36049b78d6904fe0f5c02b8ccf0b0a00e4237864f07ce1f8c7618d970bd6201433a93351b1212bc0548d8519a2151c2a28d8126de35a413f8057199e11bc01c858507d61f8c1eb88050e1603e4327c5450a8e1074212841500ca33da07cc5470a8a36049b78d6904fe333c23780390b0a0fac3f183d7100a216c43380a708b621743da85d30a8e15146c0936f1ad2333c674864f0ca221743da885b24d6175435f88c9110a11fc07c80fb052933466c08245049a031c720821f0a8e15149b78d6904fe029c1eb8057199e150c4548d890a6e22343a88d971b3616042f584710cee5042054c0a91b19333e2a285470b5616a46b4936f1b01332e3d988690dc52d9e3ba878314df1bfc9aa4a5d8a8a151c2d585a91bd24dbc74e4a4d8dc237ba481d44d08f9221e2a2854716f112de2a285470b5616a46f1936f1d0107562a285471bf24dbc75840a981520752216c1350945100e68e842d1d4907560ea80371b85075676d81491d8a19dc02b85831d6e029c20188871da23a34268846f0a8a150c2a38ccf19a2332c1f584b708aa075442d4403814e0f5c76d80571dae11c40a48ec50b0615142a1938b0cfa3a3468e84d1084a233c6678cd1149a100c42d488784fa370a3f3c5450a8e16ac2d48df126de3a92351c74f1ce1100e25b87af08063a9402a867d1a39100e02785450a8e4dbc20a8df10862014c68e41d590ce0f5c22d87af1182013c20181d48153370c16682c71dae383c0548e708cfb15140e384430a0914fe3a7853e8b9f17dc31044b58f364e6a23dd3990ca9113e17082a4880b2c9c99e884888031ed42e741d58b464bdc75240ad828e0c8a054c5f70b361d3c33686208147150c2a392ea80b7150c3a6853c80b353d4122824d0a864e2452140579eee015c2a180591a0236447698e750ea2240a02cc05b1b26016202dc5931b8d016602b8c591d8e2d9c0d48059027204fc0a08d911c6e1a241918181008e35646e382c71e3e384a02ccd1b07d2216c2008ea900ae151462c8ec707b2150c2a3805919ba29bc67180f708061ebc02d80ad015e1a8a02dc5430a8a338c5b3818f0a8e33741338cf10ffe221c94d876308fa113c66840599a360fa442d84011d52015c62c8ec700b2016c2898e111d75016e5b38e8f04ce395c678805b08f6152c22188b31a4206bc3e0405b96ce099c44487b100ae316476383d919e23aec7378e13050203dc05184bf0aae102433e805b2529028e1ec84b5014501667478b671cae01646c881b30886348202cc05718b23b1c2a3854519b612d45b3818f14ba346c1f4885b08023aa413383d919e2150c0ab80a900b2015420281b711821f9c2f487c10a26118c75d40a982ae2d9c2a3854519b6063c52e8d1b07d2216c133805718b23b1c1ec8cf10f5e075466f81b70fce1f0405580a90d471a8c75d4cdf8a8e151466d8b6704ce346c678955901da4a6c3cd879f19be0bfc64f4e9180ba16bc2034401885e3a3a051c5430a8e100c20087af1182028c22b85e908d63aea747cb67035238f62a285049a372d9c0d48b838a8a107428240578a8a150c77180571d1e3a4468d858f17063aec76f846f1da6356471e85390a6e07b410c87251b2200f477c8f7b1d8e0f8497893351c6e19d47514f7b8cee387494f405780ae3dde7488e8f96ce06a44244b77809249f478748af8a8e10dc098849c9093151442448a98a8a150c2649335003215b497b4873893a1ede180849a81eb1edc43980f4909310dc28240579dc638f46c980568d4739bc709467fa69a1bba02bcb67035238c477180570cee163c1f5886111ae2ddc35140579eee3b8c2c783eb10c2235c42d882910ca2d9c67885450a863b1c1f092f11c6e3a3c33c87e50b1e0f4c19888ad027a1aa4353825b03a219fc18b83150a2a) (q (ReplayFast.packedGroup 6 0x594145880b0f6a38c42ea48a382ae228c20288af9db6135476248a38a8a150c443d53309911f8601795248e5f1dd42a28783267a39b20b8c1710a8a151c66e470b87421d62159c5e90bd639ec6f4417182e2171405488e5052615142a388c50e164dbc75682b30592085c704813126851c2e2e28171052602a447280471bea0b246e982b3099f04c410b928c87ef085c43b41718a8a151c0b883f70362135426981d5099e4dbc6f184290b3e1c2a267ce8100b23a921fbc5450a863164264933503aa004400c856d09ae4bdc74083f724fa23941668eac82e31cbc09f813d099e06c434981708e5f1cbc688951b1cad0ace2a2854705651cbe4438de6899f15142a18139027e133c0d8466f8e9e18822d3c21727a9156e01d88e8850720a414188c1062e17a43974559a8260a2a1bbc21702fd03662d185ab0b520ddc6888ee901b21f8472b40d98b5616a406c8cdf0666395a0b8c5450a8e05c21bbc5a90b56036412985450f06151c2e28e570cde07541bb829319be0c9c3f0936f06b212de92d8dd686ef16a42d58e5700e6055c99e81b30b5216ac33781d50b4e12dc212803306ee154c2ac855b0a86151c62c933703621b84269813f07d22dc45bd885b10ca217407b87e50f9a1ed40b780830bb20744028879b2539169e2d485ab0b46169c72b866f03aa1f843f3c15708091f8606c85a90b561714054829311ca337c1938e292572399a337c0d9066a337a2d3c5450a8e10a420943778a8a151c676936f19d50ace733936f1bbd06ee10c853882e338a49b78dd681b316ac2d48e570aa60acc71581711a2203640ab933d036206ec42484b6837704fc26981ba836315142a38ded26de3a8206cc0d90b5616a472b81711a220acc2a9877d0eea1714054829311ca337c3f3814724b6011c01881a9067a060c14582170432203442083750dc21ad4462875a81b316ac2d48e5702e234441598e2b0aa6168c2e281d5036202a414988e519be1f9c01881a916ce0a2c52e880f101a03643e588d7288239d453784b709a23a820d8c7750f06171437f8171035b15140ab933d0a0d05c60b882b30b5219bc66785ab1cae171421f84b71c5616a44438ea1115e0ddc09f8ced0b4e154c2ab85590ab638f420e83e9225e216c43281b1035a22243f284c1097e05cc27281d111461ffc07b8547187d05c61598e2b0b52221c750866f199e22bc1bb813f0aa6151c2e281a902e21f84430843f096e0fa420e8099093929be2a985571c0510fe21f87750f062c9c53748af8b5216ac26984d5096e2c9c0ea466f838e1f9a159c8af199e0acc1bbc03b19bd0ace66f88af199e16ac2d48e570aa6168c2a285470516203c3e582b326de221c67f81b31ce90ace2d585a91cae154c145880b0f6a2034420880f0f9619bc4048829115e378466785570a8a33b4714813d062e0c541a08e8f1a2206cc0b693370a0a073c370841d0bb20ddc0438d0f0f3a097c07782b30f893a3e2d585a91bcf0a9c6f34de1999e1e0c2d487750b8a06a499e88871c52027c66f8de126aa1bfc62c8b271d42134c25b48af84a61e0c1ab85ab0b52154c2d185c502ae02a466f88e50fce06a40e38d1100620a2c40787cb1cea379c7478e9d084a22ba74ec5470106021c0278111054a0bdc2514e8f8b5616a42d185c502ae337c0d481c71a2200c473a80a911ca107404381111cce3a1610b80e49ceb15142a3841325ee107402780829a2315142a38d1126de33fa3f3c5ab0b5217140ab8cdf015223942a28e750a0a10743f380d914ba00fc01884b70852536c6884a5d883a154c145880f0fc62974457c8af096d29762a985430a8e0f9c23692eb14b939d62e287750a8a1e0c736c6ff0a0d395e2a285471c964dbc6ed48e58a8a151c4724e41a4d61f1a71bc1471b27011c0c04d89807e548a66fc5450a8e337a6b8c0b7058135b62fb88589ab3052472783271c5e4ae473648c58152193c462488b8a8a151c4454d2d9c860c9c711482b8f9a21ba3f3c29301521f9c3278d588fcf20ac3708057007e161c145880b0f6a175476c87e6905715144158d2d111b10bc281482b911a0a4c02b93890b0e05241298783096e3a246f183591c8e496c713868102820cfc18a882b105a2054406829700020a2a6b4c03100a652fa446c5470a8a4dbc6968293015235a44468d469ad34e247408057266e071c6868031096e161c2a3828b101e202c3e587b50ba61934250812b266e4ad46864d2d80ae161c149803f0516203c3e58ed91d4a4cdc0d481c71d2e3472446d3890525193e2a3866d1c6d0c2e2ce929285270a4c6cb8d8d111a35e2149c0a91a5a395c02b80a91a5a0a4c32788af1af90a4e6b2827d1cea0a4c6cd8d8900ae333c2c383d7100a1f8c1858d7d007e11b41f3430b815222bc6964293815234b402b82930c9e39042cf8d7c852739d402b8d650b0e09f466780a91a5a364c2b1859f1afa0f4c01f8e7b1b0a11b41f3885b10ca49ac4608811059235b46bc88591ad20a2c05b82c305820b541c18d7106160a4a73dc5430a8e02e42354e758bd617b46c28e6f1ad9390620e864f252635f26c9cd931aca02a469680571c824e346be4e419c82395e0518d849c8309f42c38ccf07b200fc23683e710b6230433a885d0f6a4c5c37086b69c6f04c42504d898a8a150c33b86791b1229046b84e1b8432) (ReplayFast.packedGroup 6 0x33b60ef852e99d70ccc19b8f2699bf091c11f822099bb17c42ca857c999f16e420b4c4980d2095a61dc29f06b12dee0c0822096ef2ddc197832d211d2dde82c833923052dc65b891930672417a5b8c32f065a429a592c68d064529be2a3810304ad297613281b8949b0a141ee85c125bd278e8e9846d23b9239647288f5184605845aa48f582d6058c59448e5960a2e540b28bb0918b12a484c48af8c02030c29a8468914719042be489981e251e49c848878c1e1e3c32a487781e618c423f48078182148423447e7816e0b0a3f2c7730ef61d523bec54328951ace13983ce8cfb07442674659a6be50a42a541f784c207da267c26103f105ce3cb900882df19e418a41398f2e099c32c94ae80b704fca6040058b8a001402d816f1d2a231402d800502de3a546d9858718b23a2409c813f1cc61d3c0b982b30666391a21fc6890d650ace01d8e6a82e7150c0f6853b1d1905be002805b1b66161c62c8e89056605c41ea80d902de04fc13e82cd0592351c7028e63016e0b8442c82bd0bd20de41c18e270d020cb4403416f8b8a02a41498d4702620b247028e63042e4d0a02dc7e70b3e17149c98292800b016c21f80050b8a05bc0548d4282df05c420f8585027200f41f48865102210b46d7405b887e00142e2877d02e619f421f805b02e2107c2c280d9027200f409f83e910ca21743f288110f6a10b42ea84cf02dd19f633e82928efb05c42c285c500661df40548293118a34c46ae939705160c9c1648d3b1a6e0e0c732477d806605c420f85850272557ca92417382e2107c2c285c519ea33ec0548035085a04e461d416f82de0db40b944cf8a8607b47288dc2887f00140b8841f0b0a03642e28dab007e34fc054813907d2217472187b5059a0b1c2e98e5b1bfe1934204c59b0bee19ba02dc00518b2354472785c5015200d40b8841f0b0a04e41f48865102200d421f400582e2107c2c28c59000a016c09c803d07d221944088409087f36fc216c333051510260028c591c9d016e2c285450b8a0a4c46281491d9636fc01f8d5905163a6c9cb86e11a32071c283400582e21714002805b052623146e68e5b08120c9c71d92b91cf1016e002803d02e2107c2c2813907d221743da886510221f9406c85d50ba61b84326843f00b610b46d784b78666390a21fc171083e161401e813907d221944088dcd05160ccc72d442d8b364c2c3a785730c41016e09f8173051607b402d8dc28813107c2c285450b8a0a4c4628dcd007e0a2c74d880f0dc21f2c28381a9038e3a5c69241bb9c460cb46d7400582e2107c2c282b30a8e171400281bb052600f41f488650f9a20442048dab02621274221952519f510261458333065a0b2470f8dff1c860e0c05b83f785c20af20ddc41f0b0a06ec6c483f7006619f467d43f7883e161406c83e910ca21743e687b50baa1b8499b867d03523a5c67d41bb8812011c302841f0b0a03643be8775007e10b41f4886510ba1f343da85d505921b8499b86b50352071c3ad8e97099e340a002c1710b8a04e4149804703760014204842d1ca60c9c71983f71ce110b60238d21043221dc69644099b8634846d741bb806600fc67d8dc3038e08640bf4005883e16141ea80d90a8610b40dd87b1087e230400284090952278a21fc5450a8612ac2578c488377150c404828b0376370a216c5850bd217ac73d8dbb1d360a2c37093971c263452159c17107aa036412987830b8a221c05482931a66367c0a4827d0b0e37b425b843f11320d6492d8dd70d02228c6f1842d118a0a2c6fa880905662302451c5c5110e0a4c0548d33029237b421f8d67113337e426888a31bc510fe44c843e91472ddc6f848998b8a221c1498d9f096e161c0b888991bc6107c2169522913317146b3443f8b8a221c1498d9f096e161c0b88df91bb61ba474d8de3087e0ab225bc4b71bf20cd46ed44b784a61e0c6ed8359064e12da443c1710272221c44c8de30b0a107c451912f1b3e0ccc6ed48a3827205c444c8de3083e10b42c283e910ba1ed40d48a4d266d0eb61c183ac9133055c20287750a8a1e0c2e284370dfe140a443c5450a8604fc09e8ded1482375a216c03f1b3d057ea7a8b768273057c4518139085a0ccc7238c590ba3134c727442d8272228c0af8171085a174444c8e8c8ba3316401d858709a6221a216c8a30076161c145842d0dc222ba216c80b0f6a161c06c85470baa174420e864d085922be2a284598a0e027c28141399146057c09c8e9906723a643ba87830b8a1bfc6898e468273228c01d858702be055c0b880d90a8a150c2a384d71d9e0f8497884c9266a38fc09c801f0cea15cc196846b1d823a6c37085070a06116404f8d2888b3161c13e83d500aa0a2c40487b10f5e230422c86e29147057c4518db309ae3742451c8a318b236fa443ce4f02ae346499e88869147057c2698db2913322642c08ed91d292266686802f02ae4cf47238887a66e06cc370890e82bf05c44438565266a167c457859d1e1e52840af4887964a05c42a2854311464e34443815f82ae057c68c84d5080a34a20afc157248a38d41f1815f1b7e13542028dd082bf015421183d501b209f42c388e51d2e243c3e387cd0f921b843d888d310161b8c20485d305161b043ca83390666057c37687af11ea226426c84ab1182116476093091cd123962c380d90352))))) (q (q (q (ReplayFast.packedGroup 6 0xf1e3ce83c6aa231adc3aa441b8b72106aa87c46f210d54366128c13184e4d7c611550b8d120c8207fc0ff00e1539e5a0836516b531de63b94e6aa1301aca5354fd84da09841338b049eff3dfc61454f98b72104aa7bc56129ed31be1b58c6ea8331654a0c54f78ac6192aa6dc58b1cad529e3c4877b0f0e1dcca535217a42e108490454d7816a02cc12b54cf8092037aa60c00d001e043aa5fc14f070a0c72a5ec069082d52b62fd82c0a8a30c24a2854a9817e095aa53d333054952960238d9101cd522e143828914663c3c5024dd78e12375aa40c017082d39b6736934aa53b074494e54618bf60afaa1fc16102ca2e9a971c60f0c2230f21bec261039e153c971837ca70b0ebc1cb5365a70a08c40b19364a55f1e44a1f4e9d8b723a721fdc3fb28c215428f0c16304c601ec2a591e1116a08c49575461a8c24f9aa39c86b0a7151a61b580f89c0f097c46f8e072705516e2b685730c9539ce0c686c31ce5514e1b482f8a89b520c1ab4de9872a37a41cb544b83ca0b02a24c42f09f14c663c682612631510e0e79302a87f099c0b294b8905f099c417543b850a0a241aa541d8bf635c298cc69d26321532a0cc5b10bcd504e2f886229147191445153838f1a1a6c37651e182c6152c0dbd383036d388e8f08e2323ad504600a802301cd502e14d8070a80f0d7407c4fa39f4623ba9f5c04702f94f5e14483e10d2615f29c2c26702c64e149a553c1831e04e480484d5297143f687e842121e94ed634386b6a74f0034152539b83be13329cbc7910a914e4e0ef8220a6ef043c12b534984c22ab23efc7970d3e1f7a990c0d721994c6645b88b511e2239c37687652631133e267854aa5ef129c29952f387421d5a978c0bb05814bbea308d9e99934c9c2994cc19992330434f8c34a5d7336434f8c3ca573099c26b91dc959f359c5678d9ea56b05940b18b88a567099c0c691dca55f1fd40fb447f81f6064c23f529ba5362fec94fc6a105f14a6e34e869b17991cae47888e70d3a1caa23fc3fb0d9611fa480c1a512011f7e3ef85488e671e3434d8732a52b0f9423b50bb81ae42ea948c16303f54a36a24956aa4fb14d49e04e739ce61bb2936c383057d49963cb86170d3a1cca92fc01f0032043a915d2e10a9547769c2854aa32706941ad4875a87e21d28c1cb7103e6108c0fe51098326138a868d10921a22e72884c16102c63112868c16517892e061db8b8096ef2e440b18c0896e32dc45bb90d1222d133e97084ce9dd301546ee882b905602020fec1fd1dd11cae39587650dd94346198833921a1441e1cf832291033a84393447f910211fa63bc36f06c631da880c27114dd2dee00f81db16f543ee06b90f08f671f243d950f184c24e9a52ec5310a56078c993483b8f2e20ea0dcc16103711fbe3f78a5ca06b1b04272483b84ce20ea7bbc79b0a912dde5b8903483e72ddc7bb41b984b607cc0dc50cd84c24e9241dc83b2951432e212842321dd42ee0b081fa80fb52f403e43eb807e0faa858c38d04ad42b60a782569fb746947f18fd708da3f6a846c1e903c21332821c1a506b140c600c80a0a05f00c401b8efca047407477e842320053fa67b9920f0842486a08ac5510fae0452393c5af0e4d3cf6915901d08de483a768c14f1da11ff60a684cc8cf707443fe946883fb19ec788832d1e7907ee0fd822b03f93ea6569836115853e8e41a94b09f0f3e1c17c8c0d06ce2cca7c3cf8706da0d845a04f8798ee0d7c5c24f7f96b60db465a4f7ba22a3c9421290f69eef4404817833121953dd687b8fa908de441a7b1ccd30c1e335a793c7970cfd3c7e3078c9c9e1f07a41cd4e639cc6444277cd2ef010d204e0298e568ba716ac22888130ba53ba633d8f269dc703e46544edf8d8620ba76ccf631eea107c7ae4ed380da13c420c4ed1870a0c8a767c2670d8606343cb8551116e1fac41c88f11a0606e419886ec9d9b1f1c0404ec78c22035c7c84ec382ca2b8a19dc1650d3e0cea760c78d0d3a1bb275fc7971d77099c2a84ead801a5442754c33121593a8e23688ce9cd7011c7354ea1903221b49604e9d890e01bc20b4e09801e382274dc0552ab13a5621190fe9d1f05940dc4e7b843a039273cc423084a47e273ad323010139b638793489cd7085cac2817a8cff19fc2a84e6985320d62733c2992795398e879846d2205395e01980811c834bbc4674e3ba69a154271ac2ed0c9538c67f4846d1fcd38a671490f108e23e7a714c47308da3e8a711c46f1fe1384e05b80e29c13005c0504e05a42648b423790209c07052c1904df98066109402984511c8202026fac271043d37b624192dc8f771eec1f34de9817e0b026f3c2ed057d05560ec81548f7331643dc4de384ce4a6a6f0c26324c9303e2fc8c0e86870cbc1a1482f8f1a20ba6efc5851d35343e1998d0e973f01ac5cf4ddb8f1e529a6ebc79128b5312e1318c4a9ba709a49eb4cdd8b62337244cc26b113110b601d842c8cdf166c3374dbb80723b323eec3bd0fb9367e07d941c9acf075c9f54d5d84d250226a8c26b268930ee2c98d508343068461d455d807e157247dc3d311f535662a1925e9aa300fc1f34d43874e0ebc0ee839a8d7f161435f4d3b8a3211a269bc21b030534ce93d81829a4b010c0e381809a2316c42d9878a9a071b0c1a34cff8a9a518423f412f803e0044097821301c1) (ReplayFast.packedGroup 6 0x237c428872b109d21d63c8887491df23bc83184d120b523be26b84d3231520d61b083090d861c2441a88ef1d8120d641a88432ab10f1e9c892cf078d38dea4381dd263a38dc1115603873e4cb244ec8a7113957d62da841283cf079cafa55e38082578ab00c4292bf157fe2cd861eabfb1c642be84610a61381e1b28e06abf709dc1e755f98b3e0fbaafbc42b07dd57d60f18028abe7093c27c55f1849214caaf7c7150a654f7e0f493de8e331c6438e857c9b23003c6c855ed86020392af5c65f0f15540621a9500abd3010c0e380a0abcf02e407155e5867256ca34bc6971181578e05c8028862b1a0418a55e180320a7c18e445d8bd61172aefc02d010157762138906aad71ec446686112ad550c62a7943109c9576e35686af114549261df86d30f150c460618310a2af01bcaed45df8bbe176c2be51538da21bfa87ec0130042038a865d249054933066608339065e415a797d15322ae108c7974fcd9f4a0cbc7e64f1d9e3a432c87e55db8b82105a78ecf231e36107c78e546f871651ba660d02d0662432265fc68d063d30c6660929f18621a7465f49df93be29e4546869f13d9277e94f8a770d3a277a94fc69b253d335e347868b0f153356268910a85670ce41594b5d99ae30dc34e8cd487032d741c055d98d0a1a0c3c555d784ba03440fc55d58e2e0e6a9f2c25d27c951563c886a10e1251542a4539581f64e52ae9c85511765092ae8c76b0ddd573e2ca85e6ab9b1b3c366857ca8e318cc47653738f4e4dcc36686ad0dfd399e3698e66a06b063c81a4e1d84c651c2043c7a10ea902161388df50ea60882000c08700020212456c58f115a19e470e55cb8b7a1e2aa99cd110bcd46e6a9991b89833356438a8c190ea9572632494f8ab8f05e40bb83c126da095c0ed9400a8170a1417853b7a6360bc2504c269276d1056046940a80d301a420a476d84d21f1232bc7950cad0b7e1dc86370eda0b7a4d2c9a51412236452452978332072a0b6c03b05164a5c0b655c58556072aa4bc2850ae215a4a4b55c38b2e179c2b6942ca46f48dc90855c18c624edaa63c0f3298d550e2b09542ab7f012c93b44638bfa118a3fec7950ff956f615381caab77177c2ed92deab733674a0d888510490016002805680b7164c269805a9b931e6c6e455b789a6403aab2c5b12ac956d63cd8791196d2e7e0a58b9e9c6b17ec71a4f5d8b263d72ac9c6052b25506632d9418a7cf18dc9f34de78bf6379aad9c031116149f638a927ca0871b748214ded8bf237b2a43c3a1290d12e61ec84b8ab633f847ec841f1fad5646ac8854e999f121c66755af859a42d20dbc267036d3fc685b8ff0a17356bc16682cb217156be7de82c91f3d56b653e8a81095229d2ad5c5f908c545a688a9169203942de85b8f9d05923eea85bc2cd216d56a60328cceab4f43a47f782c722990fd62ce83f49007164c01f88029fef13547fb5237a46e134c85346ab8b1e00f426b937b0d5545168a28fe288f71e6c23d8f76a15b42b41e3559b982a141a71ac5bb1c69451685a82cb1f353f8e86f8fe3058e451285bc2cb216d3c4eacd82cb059a3c4aa7bc5b9090e192a8eec26723b94ede85693b6a74353dca094ef59dea107c77d521d884a108490e50ada74242b285ed0c32172134485e5371a6e20fb2ad2c1a50a0d568e2ce9412ab43017499251c3a4c24d6a88bc58f222d46be833906f09a241a2897c13f09a644ba7b5c4d126193d762c58585222916362c3858d0b26483a7abc03326193c2e78584d709a6470a785d1af09aa469a784cf571e123c2c2688f109eaf3d5c26b84d31ed53d5e7ae84d51ead567e33b86a8899f0984267559d8a1a140c0cd84f8ab373bb41648eea967b0d9459e5169858e45a2373cefd0dce3c92accc0532b310bb617694acab33163495fc031257e0a2a246c48d01d13be646780331df1565e01e84d7261954de3499536ab2b163414555938b164bd28a0d14105924362ac8c79b1975563e1309522ab1b110415655258396066c2814c5f86ce317a86ed1cb059a4372739c3671ce52ea6a928ba897a31e6c5e8514f9fde0b348744ff19fe2453c16390ea89930534264552586de5492ac5c2b11b391ff62a785cd1975195e2e686568f0f1e243c387fcab134264268908283ef07440fb48138b26204a59dc36506de2ceaac2cf7727334e64329557f88424002abbc285055907d612d81f4a8974d64a25932ca15b1e7432a41e18ef60784856839a97532ea41b18b12aaeb11d443d88b4a96b1a84a5a52f7839a4bda71dc7971c7605caab9c48b021d558e123824f018a4982aafc5f90906118aaaccd0304620dfa9d2c26b2749555634d94b4a74b034c9d25551a5963052aa5c05d052d54fe20584f8a333465c8cf846d233131ae616836118d554f6832916d065a435aa84c8e70e514dfe3c487872a124dfc152467f8f2e1b0433f553782a61332a99cf4b084246baa42d4852a662ba41b68a98aa670da41b58aa2a90b0be4561836f15252f1e1b58365178d2f6e1ae8bda9f5352147d48ae8a90b52141b58365157d5216a4282f8a97b52f427c552783325422a1fc04101412b5e56b952706de0d9c5694ad795d22a8c1b18ad699ff1e4467f4b77a87e2ddaa98c41f2ad5549658283651605548e0e784ceaa43107c0f950ad8f121e1c0a590acaa37472c7f084732355)) (q (ReplayFast.packedGroup 6 0x1d7aa05d5d30ed94fe64fd8c1514d94fd652f875f13594e7e17b82c0a7333974965814f03094e4e34784c6a703183425a4f7584de5272714ce291ee94dee1379392a6ef166c31152ed8df21eb2975c78b0a463b5a967c7470e761e2a2dec19906b216f436e94fea35f188c47f5193839e4c828c6c47308de3af28c4c26126f9461e2de86d129fd116e23c845a9d6b11bc75a4cc18c7a56a22f4ccc10bd146162f885f30f1545fea6b9376a1ef1a8443a50b1869642c27aed0d1162205ac5994c0d981a45fc1b1835f185116362c68f5d21ee160487a51818d5a1abc2be517f96660d745ad4d8f8f4a363a606cc0d16820da4633517d85820af42ff83968d534dec3545159807a0f9a07ec10301fa119a5aac5850b561eea47ec8fd16a936262c98d88a22f49dc00483eea19317dc3f34f3984d6242a6e3c6dd232521a62128dc70d7d17a62f490f88bdb09dc94b44ad829a14642648ea509da15cc79c43d980aa16a41ec802d0b020a0405285ed1186201443487bd095a3772074c48301d142e62e092a50549416e09981c91c113b06379850280ef01dc2398ec09e73201c12b4f378bfa147c2344f0b8902455a76dc0c30c020b0276bccd709993b1605e848508c93b0616690c89d47147c231407780ee10dcadf82cd204d08e6483848124ea0034007952d082d01de03b801107e101de7628ea300e6055c23884730c0a031c11c94f11dae10dc1f795f924ee01dc760918484733b1475184711dae3a8c0ab84710c0a031ca7882392a063b062b184372bba49dc007800908ce46248bf847908463b0211cc073230a10dc1f795f9047249da76bd32709d23b5c76d8ea529e2461a76dd4f123193b5e76b842323023a948be4ed78b024c9c2708ed71d4a3b6a76bc5811dae45f276dd1811daf55ac6ee4ec58aca540a760c58122fe55ac3714eb788f21b8a751c471086e3a8a752c51909993a8e1f7943d24ee158c79d8f37001e002469d8f389d270cbc19c90549d1b41f419691749ce31b4c9e54e6f84ba034ca064e6b86c642b2730c7a92bf5394eaa892a49c9b158c2b986b89c671514a0f48ab8d1a0c9230fc5650c3d1fde06b87f69107112c38781d71ace145c455822f110611f2707c1a50dba0a641ad4df18cee04fca6a4dd9a4f606040c181bf27012dfe1c28324823b31dc5c24117822e08bc08e47ff876e06343ff48958a9a137c44a88b48a2f1534a14851691fb2dfc17e8a9d11fa2c3406882f311322c726e1c42f092136ee2b0856d0d7136c69cc939091fb0bcc47e4b7f85fe2df247ecb65163a35545bf82fd05fe2a745be80d50f1e09ac47e4d8d8f521aca6bfc79b25d935561d182732651351615e80bb295134763198cbb8f3632ec9c84cef8f36508a5bcc25d27f12d7683684d32359257e78591ae92bb2d7494f92ea919f54dc60a488b944e288c014486392be25740144315862a514c5b6431586d60dbc596414182820c52428c5f508d1213e5a88c5d06be307a351c5dd0bc215f2327c5770ad2189a2f4ccc122f60cb4844453f8b1616142c7924088ff161488b44458c22185c672442b8aee15a430f44138aea159c30f44058ad6158c2f34403850e502a1fbc6d306ad0c5e9ff821e852b42e48ac90f7058e3ff2141cd7f052907c614181f101610a0e1de83bb03e239846ec8d4483e336c406382cd2ae2538c74941ab8c6e11fa02ec05d1b8502be13f95a081574e24202405d84fa07c418b8e8d07a600fc2c983f700ba34741418eb70156355420180a9014e11bc42788cf08264e7a055c2831d6e017468e83f7062e3a342c9803f07a607c413e8cef018e193c76b8ea308da39c442d88650f9a104c098808329b606a41318e6b1b1a213c0d587af015e02aca3b441380a600141548df0850707c47378e0f05921a8c7268ed680bb151c02e8ea50a8a2de202ec28303e2104c002805d00ae03641fb83171d1a164c2158c3b1006216c42e926b0f6a0a5c2ea83611ca510ae7378eb708de355405b92a6882711142a384031aaa04ac33884a2880707c42cb82cd058e3b5c7078e710e9e19942e743f7862e3a3420e83f71a3a222c752841f0556015a1fbc41d0a8a151c212842100ae57d4752431783e2167c18b8d55059a0b1c76b8e0f0a7e39c218bd4f503e307c4141ce0f05920b1c76041f19db616447378eb71ce23b1401d833903e2355416680a71dae0a0c74684d727ea36ea141c5f7067200ec42788510b2209f4a978e6f1d6e0f5c41487af050623cc6f8805d00a6100a141c37907060c5c71941f19db63b1419c884f1ce239bc75b83d710a2164405b81f1085638cc2f4882905060c5c2d1841306f20fdc6f845e9867200ec2c8952e885702dc19c803b1cde3adc1eb88510b2209f41c182c3057a17a42b582e11be2104c460952e882715142a380d90b5e015c752842b082507c605b8edb1d8a0ce401d8e711cde3adc2c88e8d09ae07c471983830f9e218a0f8cec51db6135c19c803b109e39bc75b88510b2207c4431ced708da4fd443141f1867200ec2c887cf06f207c2762ce7120b6015c76285950bee199c311518b8b22559cacf4ec59ce2363476b82cd1d89416e6c685c501523b166aa80b7042e04c49ea4ec19aaa193c76b48df8b2a199c31046a385921a8c76b484f827e04f442748518cf219dc427ce331c563b12395c79306d6) (q (ReplayFast.packedGroup 6 0x54b4ad083b5045e0f741ef8549117e22ec3e188c90c5618cc24889ad123e1294075822d04d655744d887ff09fa25523e1c6c10d8655743e1893e87b30ed411783db07ba0f7c1f08a71136a28ac4a1854901e23474319826b113222cc45c84b525ca231c314847108e60b74386811b23ea0f648fe4a1988f21282441c2fb0caa2864aac8883148f18c431b89b8910756844418a811eee22e446e8c5494570f741f086c10d8629ea50cd5a1076a08bc1ee83e1149e295c5178a53045a1c3c5288f77132330544598d0113ed1956ad083b5045e297c5338a63045a1c3c4fc85490d8622ec46486332ab226a217dc3dd07c21254a0f87812b3908be1178655143108be17d83df07c24f7c1178537241508be1f083df27be2a0c52c82fb150e3ddc459887d145626444a48a6908964efc1178bd0929354b4453465594b20bec5438f771166229451595a11322252491883dd07be0f8432a8a8d24fa2a0c6b3870f14d2231c24a86bd2b39195652c82fb150e3ddc45c88dd1456568432a42fb929212641ee899107c20bec54183df06921de4ace42fb94b2252424b8a690606039c81f88b310fa367c17d49919292296453b961f0a722a0c4c8849714d23d7c24c8a4693232644b0f8a8303a2587453b95a1121a05ac17c561f87be0f849ef8a192c3a563c4c8561d9322035c52c49bd9ff2403c268901a9293252452c826b0a9622e431480d5281226f4a968c5114d1586e1ef83e10a660ffc2955619a506362a918c3b92ab226f2905c5790ace1ac452c8a8714ee0f6c1f08a8d082618347b6d2312416134491f4f5f87b60f7c22583e523fd3d667ac8f5f083e3db217dc2fb137907de0b081f693eb27d403d8926925f0f741ef83e10ef21dec4975617931e33bc4b65615873e4ca2a0fc3dd07be507ab09c7972695261607980f1130a54b44b65611a56223fa4bdc3dd07c21b044bd560ba04a411c197905094ff0e7453f5139a2720cbc8b34cef84d633baaf9c36b271d57be1ef83e10e121c1c4e493df13c9502e3c8940aa5a309b43c892d1079129861ef83e1118e5324383899f27be26d21fdc63707f527e61ee83e113f23054530493f87ba0f8449f497b8d8625eaaaec3dd07c2266c60a89b0aaa30f741f086c10d86567a53dca7b182a27f2a84d5091169552e88393289aff35fc470552f87ba0f7c24d84a5283f040c24853f581d64fd2910c39f1cc1401e80384730cda488296bc1d126c54a5606988989f7b18cc5334e93a1c2451c1638fe49d070ee4aac899691d709343c548318b1e19e40a0883111d63a0a720c6d306a934deaac89ac94ff07741c94a4b801621e422f4a4381e203ec491849513b128fe01180152ab928e601380151a6d28d610b80de946313446c44a2f8c6618c44d3952d149528ae319863114d254b44de4a279c82020a503c5af2a95274637f89a38ef21d5a4bdca03182a29fa43fc2ff01cd07be17e80e793a225ec43f95591346008c2ba83db002a0f7c1f082c103de28d49ef8a07145e289c07382b107ca035c7de41efaab2268c0f78a2b13a225ec1308027003a008c00a854b116621f4b0541ef93a225ec13081ef2ab2268c24b8a39144e287e3198bd093a307bcaac89a313a228ac24b8a39144e18cc308847a93a3554451f955913a2229c50349d1aab2268c1ef9551147e49f451a8027003a008c00a8acf1115229e01185750582509a43fc1ef004e00740118015143e12544459551147e0f7c1f0887f146a4f7c6ac8a0712f628bc130854b116a1fd4a2189d090ff28acaa88a3f2ab2268c2258d9f159e21fc43e8a07114e22cc518897b284e0abcadc4a31a5ae1d849a5492fabe612420f7d559060a009c00e8023002a222caa88a3f125e507c749952f14564c1424982490482093c50f84db03de28ba26dc3df07c257ba0f7d551147e09ac2a588b7112e0f9452188b510f60f741f08a350a7207bc10f929502ae1de426d84f9095228c20f7c5390af2009c1ed821b03de17a44e85295aaa228fc3d187570c0a035494a4a4387be0f8434a87370ea2137c2998157148554be497826b2ab2268c1ef83e101aa50249f787d1056221f45038d9f2a5d3a4ea0f866d1d25583e1358118ac17367c4455551aaa2185c51355518f225544517960b0e521a844e8560d8bc61bfab05c791120a22ec2a4547984d651e42a656098c6612d2aa8c3df07c21c24aa856078cda104aaacc2f52ab13a4e1ed83df11fe289a746ce931d19581613584b4abf757ec6aa8990abf715e401395fb12a225cc7309107224d57ee1d18d8c8cf727b44f2878f0c1e19ea3fcc7f90cf9577652887ff182a27da49fc927182a24faae9c7970a9156a66aa80deab431e5c3cd8a86ab3f25cc60a8988aae3444c867832b21b53f367e6901aaad718c425a55678c523142aacc2f72a5a128232ac60d0ca954b6324952caaa3281c383952fa7be28d2a96c3dd07be043424854f5848e08fc11154d5a45e134c84f530587ba0f7c31e8490a433107428685790ace1ac41f083db2432277c91952198af2159c35883db07ba0f840e3930513be4864210920ca95347ac8a582c921cd51de15893eea3ef108c8fb542987b60f7c47f8a4ea35f159c2ba83db07be46bc52753ef98a24fbc6ce541f8046005407153f587ba0f7c07880f327e94fe61ee83e1031a063c9fc475f821a) (ReplayFast.packedGroup 6 0x286c3bc87010d361ca4ace8471092612645078c511255075e17d81d7092e08ac29b8567004615d41ed801507be189c07188fe84570bec982824909260f74a968579004e008c2ba83e1045a1c5c160839b04560c82116c2fb092e54b4065822f1256220c4cf422b982a140a0ebc2fb019615e42b381d7141e298c11685390a6e1adc3d18717074208aa116c22f0f2e06442bc856707b608b43588a6b0d361c1c417920c845b032c50782fb032208bc2bc80270ace0f6c00a83e10e2e1e8c35b89d90eb21a7c1d0822c83af08bc17d8191019615e42b3844b142613644fe81d70a26262c28887170f46104c35b8758882728ac1cf84128a2308bc51582fb03222a1470380e706061442289c0cb142606442bc85670aea144c3588a850c4e185c3cc45138af2009c49741d78196284c29c81d70a6d136622584d90a2308bc3cb8549117218a41da89428827104c07344d987ba0f8460a82fb0932140a209c8a713c90ed606a8c5085f7032c11783dd07be0f841da8a1727be2a04ad084132b5a30544ff83b70d86152445988bf05f61444289844b118e299c315952f283e124427e894701d6259413587fe85f708bc0c883b52b420f841ef80cb142e4f7c20995ad0a9222dc47884d907ba305417d8579004e0f6c8ff8537125f0c84a434413876a0f842098a7d2b420bec0c883df0196285c9ef8a81045e0f6c2a488b711e2136490191fd0a6e112c4a48a6689b30f741f08c1513fe1b0c1f28a4509fa25940c6836725721bb2209c3b52b420bec0c8822f0d82104c2a48139116e259444f889709c6136426e818707ca055c99884431489104e34f89e885f70ed41f083df0196285c9ef8a81131e07440c8822f00460f6c00a8797269614e4459887d2ab226e46cf8a6705f603844a3892f01a63fe4269890c876b032c4c88413076a14e4308897a876b18442098985094211ec17a83b4930b11eca9683df019615d41ee862b0c6612444cf9379284d25ee1ee83df07c24f7c26d824908f618ac3188491141d104e4c88191045e15e42b383db07be0f84358841312f61a6c3068349242648e426990a912fb04c451f497b9322032c1ef83e114364f7c29b4939a37a3f7a497c3db07be0f8490f920308de403a453c36b0fbd20d63bc87588f330f6c1f08f6c832308bc3cc8a750f2a064453c80cb142220d469b8549116621f41f083df27be29c46cf894914bd20d63cc83e107be032c50893df0a7250448d74799845e20d43cc819114f20f841ef80cb14224f7c53880230aea1fdc4c3939f284d1fde0e887f6906b064453c87a30196284438b85670aea5564073839f2896520c115c66d0ead075eaac88a68323032c508872507c20f7c9ef85370af2159c39286b113be08aa065c191045e075c3c685790ace032c35889df10692456a619357207d20d61ed88350c2e581c90948358e1220bc30b83df2c0e48b2417c46d070354249cb422b8ace15d41ed83df04550d267029347240211c47ff422ba45248342368627247d06461a48191045e075c4c3869b0f1a1c2441795550e5a08ac1c0482f83225564158896c87b323bc8bd43498692075c2bc856701961ac41bc822f004615d4527869b2ab20b144d382b122cd0d260eb80cb045e0f741ef83e1149e14dc1a48779106a30541ec882e906b0f7c1f080cb0a6e0d2401388350a0e0664a324835845e075c4fb883513ad20be013801d004600541ee83e1182a13e44fb819b10c60f461b3882e876b291c7de89a883af032c0c8899307a208bc4bd8a79076a1e5c48a95d31166231c315892f14d6507c52d853703ae48642498a48922b08bc3cb80cb0322264c1e8897b076a245453585491166231c497c6372ab2270248ac0cb0322264c117879707be0f841a483d112f60ed4a96892f138215244598503118e124c3198a8a8e1f0d949c743d187be0f84380870f06922a12116c1832465064606581910e1208b20c8c0cb03da0f441da822f004600544bd8a5b150a1c3c3cb96131cda22cc31588a51ace29aca0f81d701c219b40c843d18196586c38083d09193278c8f543d1819608b60f68567004615d400a822d01c2189c0c8c0cb03da150411783db07be0644a14422d9272032c0f68541045e0f6c1ef8413282246bc0c8c8ff04c2555452d40cb8196033e17e88c8819708b426d81cd07c235641da822f136a261c48d879704d6153445f8985019e27e4065841d0949033e1ee83e11bc61ffcacf40cb936a0f841168d5912fa246c4c2826b045e1e5c2a688b90c5222cc4c0891509b607341da83d112a213f44c487c10236046402880cb019e06443d9c7b3010527e6aa889710fbe0dac43f49b5845e26d44fc879704c24d2c45a87f52886275a50cc3dd07c2378caee49f9845e464c3cc887f2b4126d611684db039a08bc527893d0f2e4e924d8c7951cdd26462b380230aea0f6c00a83df0c46584249fc4f30dbd24e618188c9a6c2039a116c22d11334d8443f488384d63ce406a942a895312a488447c38c6218cc49c952d123d1956318863313f254b4aae422dab420ed411783dd07c2220c0eb8a4f14ae28bc5298935045a1c3c9c8899114a10f6636189f683af08bc1ee83e114321954a9683d914ea2a044dc8947045a075c078826b14fa3ce460a88bf13fe12943ff84fd12c90f6650c86552a5a56841ec81d70e1e)))) (q (q (ReplayFast.packedGroup 6 0xf7c2808a450a2256b433dd3df0645144600e83db07ba0f848d891a708423d0a254c6cb095100769b0807f0af2009caac80e705fa0074730867b0a22247c375894d220e449c49386e712451bae3e1860f08f51b9e1cf8d551256246c1bec2b106120df233dc01d01ce556417e887f0adf251c53a826b137201fc73087a90a262a2c97d88b90c525024068898f03f227a4a2a8a168a2709ac1cf8d55142e585c06895228a2321fc00e807f01ce3984aac8cef04d64e4445a87f5135a4e744e0839f1aaa267c4cb94432c2d007643f801d12ca039c17e89172ab22554288895916f223644a88d5512d1144643f801d12ca039c03f82fd122e55644aa80f10c661ea411681f912d2513c4a844db9aa224c20f7c74d0c4d007600e851103dd0dce3d3960c845f454c28240cb89f601fa00ec22f088601fc11785e5019600742b7955902fb0a9415640cb80fe08bc2f285790ace1b4c28880e70f521bfc35c807f045e179436980e70f521bfc17f833d09f6032c0d486e10af2009c01183db002a0f7c1f08d5502fa037c19183f7048e08fc26d83cf0e9e1d442c688ff235e4cac1b98a53118a2942288c265268908beaac822e89b3009c1914499865620c224bcf130dcd0dce199842d06e620fc40543038ef61d6212dc42522b508be1ee83e1045e30546b9422f8046032c2ba82c5003a00540d480a10af2009c1ed856f07ba0c94152822f01ce096c24b892b1262247c158830309320cfc88d8421223912661ed83dd226e108489a4497819608bc073825b06be265c065822f01ce096c1af801d0ade0a940138579064a00540d480a1092e01ec4e94497804615d4162830305622722181cf2b067e3ca212dc01d004615d41628015035202844f789f5124e266c12d897301be0ac40688eec84b7159c2ba8d5514060bfc31089ff0562183c79a422f86c60da44e240cb81960d8c1b489c5045e032c1b4826507660f841ef93df07ba305412d892313ca27840c78303092e507c3cf89e90c56275c94e938112e225244f6430392460bd44ec83e107be4f7c4f28265132e1e7c2a892ef13ad096e6a880ca845f032c1b48363035208bca96825b01e6276212dc1a901960d8c1b4822f05ea248a117c3e107ba271460a899714861412115c6d306b1032e073807f0f5207e4065898707c20f7c9ef955901ce08b403f87a903f2032c1178015004606a4013817b0606058417e80df0456008c2ba82c10ace250c0688f791efa0bfc16486211f2108ae12d81d128da1fcc9fc822b127a4fd43e0430384b60f841ef93df07ba3054073955913ca265c74189e103a2063c17d82fd12450bee07888012bad08be11789fb04b60d7c17e82ff124627a4068867a845f25c41af897283f30e7435940cb835208b403f80e70f520f842bc856707ba1ae40658c150da61bfc03f81918bca1412065c579045a159c35c8027035200540be9559003a0f6c2b783e106420a9481e80cb06be0cfc4b888ef02c6415a065c579004e0c8411685670d7206a400a817d140625cc4e286a102c6418c193903880ff08bc03f80cb03220dbc17d4191860601fc133822f0f2e06444c39551121622dc47886ed0d3e25c20c8c0cb03f2521c03f81a90af2009c1ee83e12b360c82065c19101962832181c19101962834013807f035200540f6817d04ce08bc3cb819107b60f741ef83e127be293c29c81632132420c28384d1182a39cc4fb42fb83f208b6073839f0f4a556438b80230aea0f3c11e82c10731026e0198a2680ff08b40c880cb004e0074011801507be0f84506886327be13f417d807f126a026c4c0853901c20344807407f845a007400a8191004e008c43184fd05f601fc04dc191019628340fc83a1045e293c2bc856707c21adc4eb869f23cd01fe116801d002a0644013802310c6026c088822f09fa294436082fb0f2e0f841ef80cb141a4f7c20e83db07ba260429c9613242a480c7b388b700aa01fc478858f0b0a1baa116c191019608bc013801d0ace008c2ba801507ba0f7c1f0822d09322834431898127be584c29c88bf0a06215c60a819b13ee13e43b884d90c460c0c38780e689b307e438b85790ace544224cc22d04e207e40c880cb004e00740118575002a283443183bd284e07741608101111e140a116c22d03f2064406580230aea2834a1382c12a5a1272116c19113020644065822f00460f6c00a83df07c22834527822d126a03849ef879703a214e40688ff92b6e2432225c39f06090bee0c88a4f24a208b20fcc1f9045e0becae988b511ce277c3cb95ef0e59104e382870311850f463618361270507e60fc822f05f6574c45f88572be6039caac88b911ba22d447388b313be1e5c39687650ece1da43838a6105fe242454042fb8322296a116c19101960f7c1f08a0d27be294a115c3b91a6d07e60c880cb07be0f849ef8a0c83af1b0c1e8419183ae06442bc856707b60f7c1f086b703f208ac8fe920109aa41fc51c91d08457064417d81d70ace15e435b81f907be0f84115922309ae42444be900684570f6c1ef84d109a6425c4be866d069107e61ed83df07c247fc90f84d12451075e0eb822b07c20f7c9ef80cb1ab225dc13084db039a08bc3cb8549116a1fd41f083df27be25dc06b81f8845708bc06583e107be075c9ef87970a9222e431488b511ce0bec0c883dd2c36) (ReplayFast.packedGroup 6 0xf0c1898ff08c9f0a1c32786e79fe204c487e467b8e021c1c384948a8cdf0a241428e408cc309b4133895a8c6b23644e345df85120a141aa83530ee208fc1e745af92ea0344494440384ee4ca20bdc17b05ea100a2d3c0d5144515e681b832921a5100e0bd840305ee12822bac8b3272115beaea83a48acf1e4c3b6451384d25702226c43711fd100e086864908050e4e44e935e82f705ec9b089a0862719b418241d3a3da439c1979172837313bc20c417b932a06e40bd8513133106e60bd8999089a254c0dc89bb06ce074c4ce8289132a0c248b641b982f626641448021050a004c3d482fd123a06e4359896b01be03447d88fd5067e3f220dcc17b133211344a981b906be26520dcc2fd05fe05ec4cc81d3133a0a244ca8309072643120bdc44d12a60a241428dc7135e063c0e9899d004a0a1c0098e4113760c4c4df8d5512d605ec4ca81cf02c20db481481b9058e4122189c9bb0626074c4ce870905fe26dc987844d12a6241445d8ebe889b0a24142844d26a22662226c995089a3984289c1d3133a0c241898289004215dc143801305fe0bf44db839321aa42cc33790d30c1e0b2c4df95a91f310e4e4db8313051215a40108577050e004c1c983330ace144c310866f1aaa44f406f82c71fa5159e1448021050e0b2430782cd208e26fc7db8d5527a9144e1448021050e418489d82c70b4e3f421c9c2890aee0a1c8b891310cde0e4a226c31303a626742bd8289050e26ec4ca830906c245c48b69131218a4c2c1c9c2c922dd0c4e4ca8313137e1a744dd81d3133a0a242b48577050a39044cc830905fe26dc310860f22de0cd48694313862635544b54313932a0e4c4a98313137607b4012801306da05840bd83958512414c197902887270c4c4dd81ed03a626741448021050a0a1c009899526a226641b08309218a44c41638fc705fa037a189c289132a0c4c19c8331066e4312189c99503da074c4ce8289004a0a140098183062639c44cc8309204e0cd4829431383a626740f680250026254c0bd8289050a39044cc899506be0c240b0905283a70a2414381d307260e5411e876f079d074e4ca8289050e29fc4b580cb136607440128013073e26fc38381d312a605eca3681610ff624144df89950af60a242b4828713561ae4350960b20720b2439841d3873e26fc4ca8289050e29fc4b5857b004a15a400989ab0d72060c0b586a10512418c142904526a2266419f906e819707a406541b58c860bc20d7c0152b7619820b7c679084216bc2c7803307a6014c13f832b067e281c40c8817102a21b43e587e3105a230c7488e9701020f9c0b783130c6a113407981b5035e074c481451189d220da1f0c39707260f6e2ff8d7084bf1bcc37c878a83873abc09581c300c2017c954422d89a646fa08ac5ab0b0e1752073c6cf0b85033e00a871b0e3e177a065c289050e1c841cd407f84be0974496402784c2034c08a40238a6614b438a8540803b00747a6842323a90076210841f1ea1005606780151246556400a80cb19de265a00ad5590ade22e446e80cb0a26005453c8909135900562bc807f0a22159c28986b90aea032c32686210a0219ec0738e610f52008caac82c1002a007401383db07c2257c692818303f2085c4d2822d052919ee2b788bf10ae032c00e8b728a2715bc45f88570a220054065864d003a01fc01380230aea0f6c1f0851303da4eec0c1955901ce0b04730867b02d6257c8149069209219bc1648b5c8cf701fc2888579004e032c2b788bf10ae144c9dd80e71cc2441c89382772c2a22dc41c84ff003a29b4508945113f515be2b780cb0cab09842a7456f819615bc3c785488adf144c065801d01f24e4407382fd1299144e289856f2ab225b22b7c01d1aaa15ba289c01d0a2615be07c80e68a27008c2ba82d5058214440d4801d00fe1b842bc80271cc257ec1d1839f220e25dc158830922611446288801d01f2039c065955912aa33bc17e89168a23032c33d955901ce099c2a788bf0f36144411a8231046e06340c7865517a22862288c0cb04ce153c00e94b902ca0bf4065893d282e26b21eec26b28190bee21191a2819719ec43f82fb13fe0f74065801d019e251c131807b18961fb43148c69137254b497e8a6689b717a4a908b7087bb19ec07382fd2ab20bfc2b789648197032c52282ff01ce0c0426d422d803a0f6c1ee91b909a21442065c07f0a02032c17d801d0af2009c00a8321030222644ff8a7d14ea25944f4819302ca144c9578a8b045a414c1848a168cf7007407c4513803a29d40b287ef271d0bee9b082fa89b33d0420f8f4687bf108421291b485f7556403f80e70f521b4c2bc856705fa0f7c37f82fb06ae08fc17f83cf128e144c35c43df8cf60f741f08c15003a01fc2f185e512ca29f44dc8947148a063c13180f11c3a01ec3ea42fb81ce01fc17e95590f5219ec1ee83e1182a0f7c17f896514fa26e44a3818f0772098c26c93df03f22a044c781d105f513662bc84d88cf719ec03f86d306e6399c28091271ce2008c2ba82a706020b04373929704824c1424e46e78af2009c2b3801503063994a1386b88cf71b9c33d809f148919ee37383dd07c2305433d801d00fe0f6c1ee83e1038e29d4ad6895f2362469c37d841f238119ee03f91270af2009c1ef83e10cf51b9e03f912707ba0f8460a8579004e)) (q (ReplayFast.packedGroup 6 0xf9448c892d00fe0f1442a87fb260624ea1f2c15b05fe05ec1f2897904d20f1442a87d90e0a35721f2c0d104ba05ec07882d702b60bfc1d783a5050e0a24aea81cd27990e567cd8fe5065e3f1a0adc615015e0b5c14486eb07ca0e8c1ca917121c221fc19685ad02b50e5630a82890a2e16b41ca83310672431228bc5690aee188442943e585ae185405780210026037c1f2839f10fe21142d785171f3521fe1438e9287cb008400980df015e18541f285690aee188443f91cd05963f9243fc5690aee1884010801301be214e30a884d8a2e21fa422c97b07c9208e19c9052903f256c1ae89568ff328041ae8a3a8c2b05ec16a82d70ad215dc18287f90746188487e86148ff315a401085770026037c311861585120a1c30a833506563e6434cd0b30596434a30ac0af0c2a1a64163872d8596446234cc0af05123f4c0578329064e40e42d68faa8c2b0a24143913d064e430a305c26b1c7516b616b8021002628d228bc0af07ca0b5c144802100260b1c19783391f8e28d41ca43e585120a1c89890b5065e451a057c51705fe02bc336849321fa004c2b49275004a006c010828726c22874445829507ca28b228bc5690af61adc25285e5050a074622182ac82b70a2481c9063064e41ba057c15b015e33bc0bd415b83a20b5c0bd89371296056c49683a3073e246440f892882b7074449b817b015e522442692e51b3a056c158892883a302bc28b936102f624b40e8891928d622e446e89088a2f02bc0bd863304d6115e30784b4889705ec31989eb139a27543068a0883a30b5c0bd839d12e9056e32682d702f60b54225894a815f02bc396897712fe056c9b0897882b709ac0bd815b01a2502431488b910a651aca448a3d140a1c5ca4541678fea575a0adc26b02f603443fc9408815f1cb44bb82d702f60ee448c8937122624a413080fb0c6e032c4a081d112fa0e7c4a5892128d61e44913870719fe515c459851726c6185430588c70d32231422b816702b616b4057472d8e5a25dc0bd8919126e207e13081cf056236744128823117621149fe87610a991cb60bd80f112ee1cb417f8981130628a43cf881e930305ec15893ef1b3a034497293b312f125de4bb897f85fe1cb24bbc97712fb4d84496497792ee4d8416b817b145228f41d08a05056256e46ce8449104649f442293cf146525ee158817a92ef4d84135817b145225dc50280cb14664bec91388b311724b943148d9d059631424bbc79104d615340bd88b325ca562a396c977131a05ec53282d712f62a243c89361146e0e7450a89e70e120ac46ce882311ce1cb4539497b85ae05ec1d183a1146e2854a4482b11aed25de4a28a6512ee2a244bd9361146d25ee16b817b073e2854068947692ef51f40698a5492eb236449449738b2e1ae24b8c06d1891207e068881e92db24f4110496baa2a11a42fe875a92d309bc9a0821e92cb43b419890c68217042c014495984d655522dbc0dd1be915c606d80dd11d5145e0e882610a2d101eaa98406898304fc26040718ae216dc2da80710051255638a875683572f2460e8c21180606ac61249539ca6455c821495184c22f424a6c707118e22cc97d45d98f021dcc37f45d79d42281a2a9c5d90aa6175a4a4c5b92b951c9e942872687270e4c2544015802a4602351c0150d45251e00a95e292870054afe4719802a1c620f3c01503cd0c5e00a8316927b00549ff4935802a56ea498c01526e524be00a95cc92570054ae34927802a4fa2492c0152bb5248e00a91c2923f0054ab1408b802a022a451c0151145247600a8cdc811300540444091802a024248dc0152801245e00a9314922b00549a94911802a4be2482c015122108a600a82289207005496f48ef802a498a475c01524c1067e00a819e80530054014457d802a15f2462c289050a0ce475448c3804a004c0c045df85120a142ef89f08e5b1a8439648a785920b347d6489d9f2a0b2c8554899a23e0b1c7da487f850e4512436c24b11d5218e3c98914907f0984a21441580de42e21e3c26d078d042608484149063165cab2482f84ce152a416c14f16fd2086221905a88ff164c23f48178b0e10b22ccc5992bed20562ce94f290031e7cada4239884e08e23f7c01505aa05ec9b647ed84ce4f023eac3c317511f0e3cb93648f73108c774433b86da0cea3ccc6870f711e3e2dd937e8dcf0db4767464f82f60ac44e342d7850e0b5c33686e685af0a1c16b85690aee188c0988ff085af193c16b8d550dd51da63cf8dd280ef45e403b8fca8ecb15a42bb84528e630354308931087bb1e6c1ee470f86de03e2381ca3b0cde27c22efd35112b50b5e2ef8289050e193c9ac817b00420a1400982b112ea1c0c16382c90e1e037c4948ff11f6203c416b866d142a1e6c9f2470f86020a24143864f26b225d414482870c9e4d64387817b05120a1c327935927a62852381c17b0562008400995790e051c3e17e8a048e070a24143864f26b225d47ce80d714151bae0bd82d50609177e14482870c9e4d642ef86eb26c22812375c289050e193c9ac817b0042004c17e80df125242dc38182ff1429177e2ef8131050e0c042b485770c463fc22efc0210026037c37585df12320a1c7dd870581aa25fa381c6330f36208498045df85120a1c8998fbb01a224b42ef892506122482375c0130042037c143817b05aa) (q (ReplayFast.packedGroup 6 0x1402e85430a6e14e40ad94f11bf61cba0adc005035a00c40dd815b051e203c3e5816d02e206a474b81d482e31dd43c1817082db06ec0d68d890a86017429b8725000a1dd43c1805909ae05b40d48171a66e064437f416d83760a3c40787cb0b2600c46b48e97036205244548d8082b7150c02e85370e4a001425b81ad006206ec2a28e990b4e1644145880f101a1f2c46b86a50dc21ba4283805703521da474b8e808157000c0b640598cee056a002c1ad000a02ac0ab88ad0cf6015c05481711a8d001602e8253048a072c5c180590009028e1228253039606b40dd8447266e015c14986e101b21b2a002c05d18b212dc0d681bb048a09342a180050b26200c29b85390e9a1d440f6821f014621fc0d987d902d900160d684b71afa111c0d98004835b33ec25b8253048a06b42e881570366072c42486e1037636cc42280570ed21bec6db8dd1084219e4acb45d1835a1b8467d81bb1aca174447d80570ed21bec9388db71ba236cc33c84d108423d5a0d6c7831226015c3b481ad1aca0524220959c9227094c2a2824511f6072c28348fb8b8a055c05488ad1a61231602e85430a72087468448ad9c360172422c1bb1b661614212912f1b7e31647158dd1108a369a0b8c593037605c421292bf0222164c0dd854701b256cc40587b51caa1282426ccfb1a1a19ae01f884c8ba336fc0a48d6483ab06ec0ea8e990b2635a225bc253048a12dc0ab81cb1706091412984b702ae072c71e824504a612dc0ab81cb037615142a184371c8e17442238e5f266e1b8433545d182ae015c2e8872e896f36ac68380310a8a35d445685030a0e10740d488fb1c8e231472f80050ed2392c74b81bb0f92202c14740058376015c00284b72b6523ee6ba805d24e2057c0548d3e918b0524727841d037628c2456cd750292393c01881bb0dc222b437d876924e2397c7258e470cee10847b548ad806206ec02e80570152036469f941502be109472348458b1e21120c8c5450321222e6948d1909a23432335d5970cea19dc2638e4e8ba3091412981cb01b231642a2803d0b0a174468c84d30a0a141c20e866a8ba300f41228253039603642a28171084a141c370931711a21f2c3f1808311f606cc2e847d9827a04fc3ec846d1d9521fe6be8d8508da365a429c56d0d6d21360dd8d0d261a34a225bd2bd096d19ae370944507d112de01892ba837719ac721866b109a37fc0dd8e1f096e397c6d583391aea051c02e8d1b29a6396c1658d3e909b19ac25b8e5f1b560ce46ba81bb1c3e094c3c1838328b202b41ac857311e512de33581bb1c3e017412987830d122134002828d06b2496c18f84b71b561d441c18dff1c32166c1648e5a909b165c33581bb1c3e1beca4141bb860e21340dd884d0cd60cc472f805d0ea22da2426c66b109a35d443f88528fd300343f4487f865e0174690866b1cbd214e3358daa909b19ac72147f99a523a642108eb08cd701742a1866b0ff2276c33587f9066a39f4674805c8cd719ac1298783000a165c37d8447289a2132335c78304a60a341ac866b096e01743fc87510a864c2437d853b0526087419983291a62369c344830d063e37341c18da28ff31fe46e883371ac91fe619983351b3519ae02e878304a60a341ac884d0ff2214c6d3814728b236bca6983831a3619ac69848538f06094c146835900ba0cd471f8e7d028e516468d94d307063b9c7058d60909b017492d8d211a5a36ba422c33122512096018918a896f36bc25b8d78903f0c9c0a047f986560c9c6e847698a8a151c21995f48cf319dc33c87691b7d1f662a285431c5a290475947699c56369a382c33111591c0e951803d1a4d0fae147859327e60faa375cb270b3e094c2a2824524ea534428246cb80765052223c253048a1bec99b9355088e072a354c6750cee19e499a8e2e8cf71bec22093548cd7368c6e6464f85fe0e9a18ac31519362d441b68c1e8c6b055c054461584ce38422f1c18f2975177e2b985650c4516be2ce950282e3014c02a81708b5b0034ac145a78cee19e47448e2b1c4d145e93b83ef001a158420b44bf8d9644221f2c66b2bd50e5e81082c722d50d4eb0c8ddc86830cdc0d98df0847704fc26984be82b7164c01f84d10d5101fe0f4872110d60e5c76d8021a58e4f7a00dc07f1242006c03f817b07720b5c1448021050a0a1c00980f113d60f944e6839f0746193c4e3896f01be073c12e80d102b63edc11d8fb9030e0d041a989c287cb1e7c0bd80f1280627520adc17b05622094423802585ba1d9c9fe401b804a006c010801302b60f9417f851726c2222a28bd3610cf6112e30b826b26f90f961f2807f13cd0f96392807f02f60f9428b863505ae0e74225451780fe25ba1f2d3e302f5056e0bd893307ca251431992ff1282032c4ba40af81a251ea03fc15b015e0a24142807f05fe145c2d385ad0bbe0dac4b39351140116b619e83610ff1169e28b82890ad20a1400985e30cde0dcc156881f013e461c0e381f316e249d42f4841f143a0d744f9451786da0d7c1b4870280ff056c17f851700fe0b5c2b485770b4e0e8487e8627015e21347f245a782f6145c2d382b112521da450245a78a2e02bc87e8289050e3edc7e2832f1f2d145e0ad82ff0a2e4d842d3451782b60f9617f897c878b14d43aa407f82b60b5c144828705fe0e941d795d5039a) (ReplayFast.packedGroup 6 0x1aa451b838900b928ee16689e694734a9459a4a37857e0af42b59480946b1e8c3ab4a338c36187448189f094631b440d34a2f96a2326c81a8c94945b03e46434a2baa6a23e459d8b5091f323e4a95470389ae1c0a514c6030af9289e12182510395288e05f82c28c4316543104a1d8b2a188a377c7950ddd286e95a8aff02d62c5a50cc58f0b26564c88c471f8b2e1ce4223471b87361c6c38f41fd83e617a40fe8e9b142f07cc2f4842103f9016e0d9805a9423164c72b49bb8ef22842093d1ad1e9210848db4089823e049c020808901b626ea4d7c9af0a8928564b38e088c4319ec3104a13a6ea1bfc36982a4871717fc1c54a118c061b6a507c7211e1d28360d280a294170814149868d001a038a1c5c38b057d28261459326940b43447ae8b7c940703445ce46eb8f521baa500c83729450016002841893ff007c08749fd84ae1adc2b086de93f709c411044638e7e1c5423188fe93f305b4129446788ce23fa4fbce250641270e39f89c293e754ec12089f293eb297426349f3a5e215ac12949f18db602a24f7c779070e0d5a4f6d0e1218a0cc481449e793ce3bd4212957e93d7082447f4981a1be260483649e98f4209324f3cff51ff6108c77949e58ed2135c91946d99c661b642be49e395862a4c1b18abe845f08bc28649e184ce43da4efc2671531276e00a85d886a7160c37483528e3f1c7c2be49d98b524a324ebc5050f42454a4eacfff0dd23fea269c4d309ae40524e9c28b139b053499349c99f0a3e4c2688f8a93871d2c05448f991f2270a4e3d50f212927167c28f9108da3e224e1c36718b927068d484d7239126fe35484168db71b6c36b857c937723ac05149b99ee63ccc1648f22936f15cc19249b58bfa02a20dbc1b71d752606196916e835b06b41068201130126ce1c480bf0f9d26be1c480a2935b13cc0d349ab8e7a1d240544997ab9e05242f989969353316c1b08c8c925b24b405149a79dde3f5c2108fd889ef01b427b49a58176043a4d0c26f043d267e01c87ba933b3fa473c8f5b083e3d8212dcf2f133a096c798499d883e108479946278c4e1c442be47f98ff2467a4cdc92f0dfd266606b80d5155d25f60df81c50145007600e897d239d0f8605b83e10579265e4ba86208ff31fe48f7499589d2264e011853893231e843ab498f84920904111498d8ef21dbc37f498b8426081c051498989e616fc1a881a7130f140436f498583764b2429b49838092384a4c0c1a7014525fe2cd81ee856704fc159497da3b210947a7497b84de223a4bcd1a1067241924bbc5a90f7525d6497815e92e31d0412b496f892212823ddc5850f75259e0e081c90145259619b90ec92b70a4c071495782da0a924a5cfa70dd23eaa4a4c93d014525160a38028825b04b409080a2928325044a28a9302d62a3a4a2c16302ca2aa24a0ca9d15920584559493b92061d5249bc36505f124ce1258243044124b60a581a6823b31dca73811c925732841b18c728ab716442ad4929984a2cc41b18c0a924306c419049139226248480182c722b9248616482cd1f7d149e293886c92330e4416140cf877a033c05449139f4237f487f4911a17e3e94165911089ef13dca1c48fb818211a247cc36306de31c2462c24127d922b61df8199014522ae138819091533a344b2902a9117118438e95f1092121fe3f782f0909b0b8476d484980d6019c0514845884a36223fcd07b1ea6476c04187c91016205c875408380aa108c04147dd8b0649a2041c1b3005e020a3ecc38d01451e2e00f81808f0709143bac1ff01451da6ac490a28e5f1c5c1cf87588def02fc05146eb8da61bfa297c27303ba0e7410f446788ce11942fe852e8d97166c1868e4d0d061a141f28620800b00144b846a9800a25221f2c00507c9070e00281c2835f00140d7425f800a097a352c005197d1a36002917e8cf700148c24679800a4baa33ac0051dad19ae0028f748c6b001496745d1800a42c22d3c0051bb1151e00292888a8b00146a24543800a22aa256c0050959132600284c8896f00145924447800a54ca21ec00512550a4e00294d68517001466b4257800a5762129c005219509360029248848b001469941d5800a34420ddc0050fb9033600280cc8363001434641ad800a52520c8c00529390536002814c82e3001447c416d800a4cca0afc0051221056e00286f68293001494540d9800a49ea054c0050f15028e002825680bb00144b8841680af3b6c9de4005800a110c002854719c50016002816d000a015c68680a302b606b40dd88031b1211bc4458e8b1a29015e02b800500ba15140af8503266e33d421e86352679028e0ad80050146055c33d80a880af056c002805d00ae028c6908d0880af015c370815b000a06ec3ba87831a521bfc21e8d0d01b205247158cf70d52565a06cc0051a52056c68c888b0cee213202bc5450a0a1b840ad8005035a4cf40a48d1900ae1bec9388d291a1a222c33b866a80af1b840ad8005035a06ec3ba878300ae1bfc06c86eb282a00fc686415b800a151420e815b1706140c99e86fb02ae02a6054816d918a33d20adc41d0a8e541c5b3400582b6107400284b7035a00c40dd87750a8a1e0c28185050dc21bfc0d4933d0ed249c43fc85910516203446b884106ea0cf40d68591267a06ec02e85430a6e14e439281770d4a19d419086a882b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x393e5e68b99188a4a545644e4ba75e4e522fec5fd25b9391e873833320ed390e5e48be906da2c62720c20b12b51a3610982070d1938fe10093409c7b48dc902909b09a2421271bced9243a47ec2119210923302fc48c45338e3214ca719c21b260d31d67198e2b06d60d7463a49c998d632e2269c4d3139138ce7158c6106c232aa269c4d31fee3ffa718c56d199138be0bb817904061fbc4be4e2d857e3b6c15e8573003e33222e9c2d50ba502be13580ae9c570be461183651811389e05d897c80bb122402e4c0592061d5a36dc6db279526a64d48c049c4b02ec37b4c0585f230141b28c1c98b74bc44d74999837e0a4c9ea44d9941e3b6c9ef43df93324c4a1a0c6e90b060d0217dc2fb07be13625a7c4eb0cf126fe28289bf09f12cc64ce825b05923c72595cb2b16622d3c1af8c5a9c3f4b545934e1b8c7206ea70cc48501453846993895e8c771ce412f46398602006c31c863b13b5382e6838540881b103420785049ae71b3c6b94a5994b23d4a703c9b525a9381613592fa9c03410c28247278e4e3a426ffc9c120d5293ea728a4f0fcd37f606887d58faa2e8c582836717690bee8d582fb1e7d37ee33882ac94fb093c53e4df1817a028a6f1d1a91fbe11cc8e34dd981aa035c9b08aac9ba34d845f182b118f5373638b83a49b7f086c3f24d9d9b3a4ebc75f4db7a4a6474a6d9d0430a0d36be3b48f149b571f5c2a54b27a38e2c9c8d44da784d609845474da38c2e1c245454d9ba28246b2496cedb1259038614980e086733d2c19c8f049b2f0a2c2634d85801a10626c0c74d0c49351600c8d4497772eec06b80d515652eee5dd80d115e135fe86e8fe089eb13d44e64d7d826239ea6bccb25064127f639c89fd01511eae13b87ab079d13de27b84909aef0b1c89c4d758ea215022b8c21705ae15c26b9c7790d9a28a26b5c7a12a8500162da800485770aec1784d698c921d7c08693b69acf149c0514d6583aa15f26b0c4c328260bc26aec649021a0bc26a3c0a90d521b7a6a2c01703d62122396cfab0e5a430a6a1c131094934fe2fd85ff02b529065208fd4828b4fac6c88145028604b49ea4d379e3e3262699c3cd07960e2ca8b946124ba02a41a889ae9a63355435a4d2d8b36177c35b4d2985ca52b2693cd7f0ca5347668e88869a43183c3294d1d8ece4c3a33ec0d10cf925e64bc90d69a372c941914d199faa435c166919e9a2b453c8f74d11a1e6483419791769a1b05ac0b28b089a131f3c17842d181ae0b424c4c2471311341e10a8209014534061088205014526ee3c089ba99ff233c2834cfb8646516c25b419f833e10d427c4b2582962c9267bcc4b0c4933d621a8c1499d303640c049c79c520ccc4e2c9c5138e11c4239907e99c703e460e4cdd96763052546cd3b0ae63a92293c5271519335ea85868914cf053c0a58a67063d32fe4da846898ef1e8437f453b802a14ea540c7a5150126d62fc89b498e703e46114c719c9a57fa637c36f28a53166357815e98ab0efc369867a806f00fc01b4ba78f42266a586c7a10eb127c61df89f094d32e9c5d88b0d178a2e0c5c7403b807229a201bc03700763e12628c1dd0589312e2cd8741189319ec311461f8ae6187a200c58508020fa260cd10321e611bc7d24989847e087a035c06b1311033e3d380ce904b0cd4412434189aa0d020e1c4430385302e1338e8e970709945c1431785ae0c5a21ec26f087927ce17589f28e0b135c382488b8c82222a397c7a50e5d10ee01f94aa8213065c08443f588760fd2603c5190ac611a400f85650999023e04b808f013a006c014416d851a05b2525c3d714950a0e13f8282975313546f84b838c6639aa5bfc3a11c6d1fb63cb87ec8ba30efc2e84b738a6a306234dcc9b193a1a6c6494a298602006c5144b69839e51b25b3c7970f2232e25aec357287623ba59dc693211a4b2a493d43b124d2ce65e48c13184e2b3c61049a993520d7463749379672301c49b8c1e96732ce4638940719352ce61b5836118b92cc6595835d06d22ce2593c46d23752c960a780a281230b5c04849558eba255429c4abf96524acc6014a29922a28a2557c26716a128d649a8a3493cb279477b846d1df92796239846f1ec90b1605f82c48ed348cc4f293690ed12a360a6867495171e449b3939682671e44a84854c824704cc09180a28db31b640544a898f461d6a543c0c108c92a1606d80dd005122ae1d788ab074d2a0e38b8a3495031c540544a7f8ef61d6a2b7c56f075d05b6031816c93d70814096452da5d227aa28fc51f0a6d079e0f3852c94fb091c06288ee94f7538c5384a799faa435c163913e94ef452c7f682c721cd15562aa80b094eb1c846644a739fce3fcc7f580591f3929c66d68d41058e38021f6c01f07d90b7e07d82de94db553c458492d8642350a416c82d125929ae12b86b094d300f47bc4a67877a028a532c2d7002a1d5a531d0e90592453203ec03100f9298689f90d70592467a44cc899215d297e01f8b5494b70b241668fc294b33c641648f2c868300bc1a04a578bfe0afa52ac2cb059a3682529c0f9183d294636e8506949f17fc0544a47948e38c2524cd6b1f4d291e2389256948b4d846474a43a3ae3d4c21291ee9483467c165913e947f4d8460f47d9877e06943ec92a4947b3f8c51e82cb2b5d28f67cd82c91f7128de1c58a37077a) (ReplayFast.packedGroup 6 0x3e45614df18c921282087c0b3021d2d4e3a980e2967b2cf45a94da79e423dc41978f3a9b1f05b41524027804e08cc48649a59dce0be2175c2eb134936260bf876894fb2a0455f924b077a06c2115ca7d0455359e73390709ac33b84aff86f90de619ea519c17f258a4f64a5349ff877e28ca495c9ff12552a06a498978928f3ab44a342bb87762a02082c105057534261cf8d8e93e709244f942ef8bf60bba4a2c2891289317e12e93cc880f0f542034a338f4628ca296c2050a591c7e3a2871e88c71cf42314783808e1e0a4b5c0b912d529963d08a6494eb07a453a4c438c5a18bc4604b99993e55ac6544b3ba2a20b1c8764abf92f2024c92549ff86de317a4e0c9b10aa1250e49e82248fef0a741784691888656322f6cd2901510c960a380930d220c72169ca7d06ad09662fb944b2809088eac080e5284e0c92071c62504b2100c2ef822305a6024c2f682f90f2e096404f80e301ca3ae4312860509fa110455f86df055a0c1417082e907824d6431a83030e2a29742248a791f5209ac4ff42d384b2027c16945ed8446177c3128259013e100c925809305a711043fb42598446038c0bf42238446189420185ed0446027c5139341118a038c4bc84fd083a2afc17c87970bbe3ae436f86250c0a006c18289c1055a0b84174931f0c6a0c0c38a818507da250c2ce825905a527062ca82a91ac1096630282ad05c20ba498f863506061da49d189cd089209644e04abf926e3aa24e0c9ff138241924ffcfa901aa25ba2f6c223013e23142f6830505320ab42ca8d6091eb17dca0292f11af2512a263c4c70ed1088e4bc86250446038c30282f905e64ca472782590f2e27fc47a960917122adc50d80d1141b243411994789363099c6d348fb86420c7c0a7931e91eb2b344418bce844710dc11147f7855a1f3e14c83048447038c4bc822285a703945cc8ac9188a308c5dd825d0f3a0b4c6c48fe686b72e646228c371846310c3ce87f684470be4302827b1d120d6c59a88f512be0f0428384ed09d21284086875f01461494111435b85f23a2413d85df0c4a0efc3e788350ed20c1414c88fb1c1e0d6c12789cc91f70efc43584cb16760b8c50647cf8f9e4a9428347cf8c4a1f3c6d9485181aa2aa23e7c3bf29fa18141a682990c6a26c43158d6685df0bbc978422391f637c442840e38bbe18943e78223008e579c709927d284e2afc27e8d5503fe082c02380e3016622b47768302957f1f3c11180472b020602111c7cf2b02177c312822304de355404f84fd12f24a5c1909487264e3564181c30326c20e4a181ce2b18e5088e3128d550f9e51043e78abf11520c1417c8625290e4324ac085df0c0a3a241818d09099a14d40ef82229a13141c7078b3512bd0c0e17c8e890f2e031c12c824104260c0c3b482f1099a0a6493e8b35089225bc7544abf8f9e56042ef86250646509c2618e131ada165404b82ac92df55d42a847cf92de1f3c0bb817904de177c312801b1aaa0c143f78abf290e38bc92c8303044a10f40ed829b1a1138be4b787cf078238ba55fc0ad0126066433547cf9d3225bc4c4866b1342076c3e7826f0c4a3554ade8e6b060925be3128d55060a25bc0ab85df0c4a3c1492c88351cd2024c59a924b157d3c164b786250a6a1e2c42885070942102c3af4ef78532410a4b7cef70c4a089c74c8d5512f20be459a83051d1225bc6b0859503a125be1e085df0c4a0a7417486350dbe3c142ce86230bea25ba782c4eb12bd3bde3128d55060a3bd614c8db28fbb1ba43ee4eed84de006c9258979015a051c049817903ba22b408584a09dd33ba417c4eb181f23ac45e4497992f225967768965205539563b88e549ddf09ac5614e6f886e3f5a67fc42f19fd2e0e135934893630c54737948491eb2cd44d88b8301f223d455f4eed86660cd483e4ed9a74e0ab2737c2f91db21e547738e6f1dd3390c1b78b169dcf2e541b78b009db330a41b78b329daf2c9418e4e81a93651ca4b7c96f0949359e25a8e9297ef3b4411043939826309c6018393184925be213896e97eb0044818447f9d0211fc87c858321e92f7627684eb1acd2e461de831c97072e0c5ce49478036561c4a34b8397122e545808b8317212f5e5eb8bdd17ee0e4c5fa402180420c7a223c7350e82111a767c76709693b2e25a876726f93ace5c8883b160127fe61c960917951bb63cb86ec83074b1412289ff03050b16112931d05893ac6b048c289d5f083c3f44ea998722b141e38c1e96732ce460f4ea5897e300a750d1e323a53a6e081849a9b87370c2504e998492090410f4e8d9d1a02a2085c10702150c0e3b983029c332c942a148358ee220d2448d37111210fb6263932707da2972403c8071c313a4e07c8c28841f083c10180a29d1f3c2471e8d8720791e2e007878a9d1b05b432545b38b6618d2567cca717ce31fc5678c9e9d17353c2688d5e9d132cbc3878c2293630be45cc8ac9179a31144d88c368d231a44a4d4abf81f22afa289cbc517622acc2898bc09d071c549c94e8188fe16442c392109cfb0c74352831f164a122ca2d428b85164cba66ad11319aa43ca73cd23d241213449174e6d966e2d1c5ac839316ad39ae6ae84a09c9f393c61b486baa6e21ac9654e679f0611bc83a4e5f863e516c3524e5ba50a281a72ac7790f021e1436c48fb8bea23ea533ca670641)) (q (ReplayFast.packedGroup 6 0x271426b80768d531aa420c41fd83fa2772482c9e51c5d1bbe9a686ee8c8b1be4379867b120a3584322873504bd21b619b8ba889330cfc24c43d98906030606083d910d91176053845c898b131401140138132004a467c8cf254924de21b93f6802704c4009491f83d24c6a47dc7430e6e21b2438ca1925e9214e69592988fbb450c86d82c9238d1f663cd90cc8e7b443c164916287e7167c1f94391a6c230720e9c7490a51004e0e9801306020e44264c5f714390e46092801303a6110426485b104ea0bd41c883bd057a003c93f46f79d920b346de4391837e25f42a280bf072234a42a345b18602101417a82bf05820ef405f897c8993074c2208013050e049413a8301252e072c9a08a272a4a06540cd80050df61bf4a77849b009a248c06182fd0ebe1244a3085b129de171414384c90bc2150460289b70dee38a47ed8349066a3c8438fc6112b091bde6689361142e307a264d3bd11fe13246d7422da35208b4835438da6c2322a0e9c01305ea3b6c092827506020ab4a9d81d309fe140441b849b0922549c37b8d2883a7049400982fd05ea0ab41808275071a074c156953b04ea1f741568275048a16220e9cedb06020cc40e9438d89763ae400b80bf115a0a92198c4ff0a02176450041d3aa763b6c13a873d086e1f642a088ff0e3e055c0df897d0a8a26bc0e6838d03a60cc238fd2970e3e0e2c78747d989fa54ec76d88530a721c543ec81cb268216240ca8e3090a754ec76d88ff0eba26bc1c58f15048e06640df82530a621da42b692808fbb06fc4be8545135e0e341c894351bd11f660df897d03d2151239ed53b2a4a140c0df897d0a8a26bc1c687d9072237a496295488e3f4a5c0e593412a2e2e7c9c24589851a018c94b934104a514a614680630cf60e12232c7551b9a1d721ecc52908d10e163a4873d13560ba474641e5892e0a542128a4880b3410c73885028027049417e8059002610dc22081e50d220a34031897d0a02125420e81a9022234b42c68ff126120e940f48a8711fe125c77c829483cb004c02c827508820bd45139341252e14040f282458ac2214a009c05905ea0c04009824505ae0e142cd8c71258a1d0439a83d90df60ab40b686f3051a0054031867a87b3140ca4186b7254a3a221c2c3010b3609d451395250df21bcc62442458e9e31c20f2c2530559004e09282fd05ea01647f882750602126c1d783a5077a07940df824500260e1438f8da6870b249431d41e5a52e4d0466b856e80b30bd417e81250b12079402c83010c4a1c9475c85df09fa14042208437083a09d40888385265e1a44146806301b229dc39d8e810646492c17c8a7314f2569c3748b3a870b06a494b9341144e23ec12989cd070a31d44548c7280b30c0431287250bbe13f424a8437083a4aac39e889114ba0fb41ec8691051a018c4be83011da2119466a89bd058e459c8aa913900b2457a232c35b1b923f321ecc275252e4d0453341e58b120bd417e812503c90e1681e895f1e1238f400087c70f9a49ac4698e8f0fba0cfc1ec41e59fe20e941de83af0a02110424a8437083a06a408886910b1a21c40df897d070a07940f484650a724c1c47f8d1114a60d5c49b4871874a4d749a08b9f0add1626092891f0b1221c467184ff06024b14a6c8ee78b2a126c969941309213a7616b89031619372678a80d726c22ec2671c871055a162448f82f5258a284c3d0943290e316241808871175b3ae4ae74871923e06fc0928275055a0a3403180a30b12140c9e282f505fa0c049628871175a3b9c66e8e8913522afc6714cdd99ba4a925d6c28d00c60c0474e84ef0c4a18d453b4871851a018c1d783a5070a1d2439e92a512ad162648f82fd0b1221c42ee84ff06023fc493885c5258a0ebc1d284190e2e0ef478285470c564d845d68dc9191521c62c4891f05ea0bf496282ad14261e841d78ff08b13247c17a82fd0a063c8c1549043060210149388503258a3fc42c483a5077a0ebc180887109de53dc24089c31de53c8e48f82f505fa04940df82751fe2369e28183a5077a169c051804b070a0ab4952951d0b1135ae2a094b6923f09d40e581972a4a289c9a0929705ea0c0448f8d6b0b2a1bd437e8c489ad70ab45098d6b04a5299e13a83011b4e15ba48fc2752a4a0bd417e812506023fc4513934103964a5c2b783af0512299c3d08565036235e4a818483009a247a696c3011a593c869b08c289cab395427c4e2d9c5a3fc278fce77059a36b26d3c5df14cd35e65928d788b1328f478289a88a7f14fc6d392110b12483a6d3c5810b06484a688cda71df23442789c2590b9d35e66bc945b12413c3e68c8ff1126e3b6c47f4f05892e0a5421089129a270cdc6894ef391fe3bb649b8a3c9dcf3c7412d82c713cd3ab617d8f1d066a38da290c521150d388e41b82f11aba53e2523ca471c45312e77085df18953aa652484970846244a744c56d0aca179c0be4e6b906e0ab24dbc383136e49b26bbc5870b06160488c4a639f9a35dc4884a5b94c647ba524d16914b62922734c59d09850b4630b82d094b7296c8b449df8efe1d5a3c6c26d13bd0cc617c8c3d172e1e349b14077866201da733c0f915bd393e16491489c8311b48494e2f9eb63d542388ef291230fb44484c4b9d721b7c6254b9181aa51e24efc26b13bd24865c889209c5703940238e409c1f) (q (ReplayFast.packedGroup 6 0xbe460883651859176e2be84db85421b6a223c59b12e2111a265c7890ee61e0432d8620893b001424f4401a922517a083d36115c501de002830480430014280801b004205dc0ee83bd12fa05e4085849c804309bc1de81dd0a0213fc00284a510e6136c3d381f90c7a1b842008967021a041c24292a7134208844c286cf0d9a1bd436983bd074226143bc83fd1412132c76081dd000a006c010871b0cd601da010c5630aca0b04a1385370042283a200c501000a12946fd8501000a129413784010f4e176c36793751c3636ea26dc8370912259c6fd44d985c20ab2200c2f70b1101de1c1821b043a09bc32683bd000a14dc17b84d91db628244e6801101d649dc5c881f309b62dc42f485a919a200ec03b840097232e449b08c2c97234d845618c1f0f222e426c2c307224d35965fe8ce519de2bea4d7c247049626ba13cc7a504f1358609f952884f309e41e743ad875a25e26a6d36b107d34b64b28ee120f5240648088ce92ff1d4463b49558f422552351c6a3131905164cc81448c4f1d344bf8e451e0617c46fb859b0c4e097a346c5ad0d1a0392313c5f30c4d105620a883680b70ccc02d4703866e1c0a695c5910062556a688c66d0949338e6718fd322ea04c473d918e99c74354166919522ea19b4955918e933307144cc4c718da631da4ccc0051331316609a8ea680bb084402e8d008db31b6435442298152097ca1a8228989710bc4674c49885e1432621cdc309492c867748e4306d60da45904c05826a12924efc75d041e49544ef4bf785ae1e842ee85e1180905560bb8154975b1ab435149a38ee2268a5d4cc131dde309c32c8c249677006c00880192b0225b2557ca7f2b020c8a53fcbf7044d29ce1f792770ac23612533cac31d862a6249dc56b0ac650d449d4a31a14239048414a2785360c1250cc305142f0b9c15644c18eaa13044444a01922e0c124fec10b12f9032e5b080cb190d230616182bd0ad617ec1e0815e911326343aa44c18e261c44351447d8d22142222acd55060903de09f802f0b521ec44448c4311821b8c260845501ee11f227bc24f09ed279607184a493bb09ac63449718f46165c39a861b0cb625c46b249bda58e52dca33492d800a1292142c28d00c60a1462c49238cca2872412c24d14611f5e32483048f6f0aa46fd4799917208d49d5478393fa1ad239ec5f526ed17b6a3785ec8e3f3df47c882c91ef100ee01b803a8dfb09b45574291a31a0a446a6466b803e523230ac77314fd16e6a6c8e6a8b631f5c08b459982f205dc1438029127a389a036c4f100d915ee3368dea823f34dc30b811e8ae31434a2485068197032c65e408181024c8c6c5450b892a142a24dc00502fd12362ff82c0888b1dac79343318ac215944fb42c58b72123213ac73d247501b603681a683fb11147b1411f8c2232da04cc2f50602026474940ff84ce09b459440cb8f3a1852062c9890a8a26240c84099800a03e45948bc904ce5822048c0050a19015e02b8a0e811310dc286407d8c6a14e42758022802739d42ea4005818a0014180844100e1001604882d70132004c0448177000a018c14682510efe0ef43bb83bf03520c0408880c50196031ca7294d3150a1d6402780ff0c4a1664438884b150201f452c40cb8122001453d80c5000a0ef404880cb09fe09d4009824b044a1dfc3bb83c10eae38b429b40cb800a0244031828d0d22095404483010b622eb47f840c5813253840024091800a0264031828d06020ab43488071000a02243bb877f0026086c12a821704a20eec455809900c60a3434882ad1bca1c94180875529c607c412a8ee70bbe4b4ca6f80911272306475a8cf31a9e357c745882481230ef41e083bb1ba23832044c099000a09449ad4005802609d400280dd0122004c00280db01ba031416b8089124503160028013040a031408f8966818b004c002821d040a0cc406294ef01b6037413a8301022223149988923111e065c2bb82890af6525ca6c8a1d139a1bec3b4887103f900161988301018a0014038c6fb2b850016002833100e217842ee80cb002609d417a9259263a3a742a294331fe1001600281250936004a038c0cb018a001419881250026026417a849b00260c0420282d702ee05e413a894324b20b1400b80711d0e3fc224dc1bf041d032e13a8013024a00140bc85a6818b110419840058662026413a95c500264d044fd94f112d20c0495584410336140c37d86fd0dea013400288c505fa0bd42e2849b0ae219ac1d3853701964b244918641090603149368a171e424b8cac2466b8742270ca308f048ae30e3438f8cd089370cc422087b686630264198409182ee0242198c131066206fc00981790ae209d418087830936040c33585a704ea0bd42a28a768f070c0474d820e8663004c4b482fd066102ae055807c866309d417a8013268227ec94b88c50f0613fc19887990ea214dc66b84d9074d0cc63c1898d04ea0bd40e58197032a4a5c4628301055a162450983310ada1e8449647838ae209d4a9245bf8ee61dec3ab45718a0216fa048c5710f064adc04845bf84ea13f400983010262049417e82f50b7e0ab414281790b4e06fc4be866b03be24f42a2829f2bc20c0c4de924a8b7f0bd417e813104ea004c1809341252e25a44fd86910b121e3c2df89c30f5a14dc96483a6937b312c7f840778692) (ReplayFast.packedGroup 6 0x264c1e083bf04860ef43bf83fd0e9a1d445328dd50c0653948be878b043d104621d84e9085e21cc24384ef11f6264c20884892c020014252897b0efe547c1fe87511bf60014af489a1018e02c247dc8fb07fd265e39b874302d9260e2cd891504bd235e3748d8a90c3260c8eb46a78ae611a22abc3e910ba1ed443088d70d4e155c98b4853827e214a4cac79b28f1114e2fa84528103108c02a8080818b3a6406249839c9e438a4b6cfdb120a06cc4e249579db6151452b946109ee02a2496c301063a52fc72f814b14dd0a5e17e83a480070d0c00182968fc315f4481867b0eb51f2e6039273001e004454647bb806210dc88b83ef2022301c80b4427909a2922018c6050f7611b4238892d129a3fec524938b1f1e528477d80311fc20cccaca880f0f96109c93b83ef001e158c26c82c0884f107421387e1200125363dd846d126e25343dd847108da482449b9016925b443c49687bb08da11c47fd894d9afa47524a1c5352a6d24b63dd8471126e3e9a3ddd1050f760b3480549018cc612923ddc13101ca489410e91de8a4f092c29347b7849226ba3bac18113311d96280892c8e931614a9844f5830238aa11fc23f09e9070e0c081c2832b12349e84155832a055236cc2ab0f6d13de3c084f680770f8c01d42eb80ce0baa321c5f726f104163218104810b0c0404240df808e037c10581810ee919a613694fd000a2e0a328c2b5137d0b4ea1d82d28ba32d3c5044527847a149a2e7c791129913d612784f48a53396c748450b8e9e1d3483b44c984ce4bea204ce25058109663cc949e82fb0b5c1378942810b0bd40424091896a3032042c625026a17dc042825901222874a0284090e2e2c342fb82c1002e538c264409184b217dc16080170122110475c817c89931c5c3a489570559096620484c9000a31c45288409280a17dc16080bf099231c415692f104b204dc2e84259800a4cb495287490a1614a2042c5f70b9e0b043a98259017e501418d801f1db60efc0428651026e240453a85388ca31cec29c89951991173e2fb82c1003e1d4c12c85df0641021600285f70c4a0bd4a478c5105821e2c04244bd8bee538c62d44098812166c2fb8287097a237ca7187350e8207542be868905ea096225ec2f50812166c2e784bd29063c4a25ec2870f4217dc39a801502da04d415644bb9b022d4a237cbed16f232f2185c26f12d9053685282c9209904be02081292bcd0386a8285190ae63b14266812f02990146185908900a242a407084731a7510ee2178439890221ca070c0e120710fd602980330b161afc21285ab10b62d5472b809b10d249ac32882631ce6361a070c3f51e220c2c84480512152162c070841d088210bc61d90a7211e21742d480550f6a200c947906f06da026a070c0e1087204c47c940e181c2129221cc0510f750fd622180e11809032e481814880a340e421c81311f260c2c84481351e2212ec853842507ea158c0708eb90c4a41bc6ae843b026e014423784bd212e0ba40744051800a0444508880305fa014406544bd800a0c2c8448d9908de425c851875310e618d4403827906a22caa25dc43b01c236642ca87651d72504c4cb443b8882038421c85df0c4a12540988f93026a3c4409b8125207236648538d5d058e414483e89b3097638d44d580a3003e01aa21cc0e1087210ec7c9837b0c4a12946aa8441060a286415682e91886545429a90a2887740e421d859507e910ee81c84391e22429c6ae80e10c4a10ec16383f520a241f42b1839f11e510ee07084391e2240e46ae830505c20b1c828443981c255f2185c30b087253bc185c30b29423c42185c30b0b5e42a21fac0e1058e130c828430b861612f47c9430b80e60ab421b830b21524a4c2b1903910b20b2482840e18cda42a481c86d9087603843db90a71e2240e48379089084a0bdc33690a907ea414476d8df3212e11b44018979064e0e0c671443b887619a47c9443b87ea4144180898287eb40e433682c9215103860708065211e10ec1fa903921521b640708947860216b2070cdaf01c2423c21d83f5215240e49fb86d9859a3e4a070c9471f2610c407086d927ee42224a3c4312072038436c908907ea1eee16690a88db30c046cc86691f26010436c841d287e07240e0830112b51b6681c82ab214e19346e44669897a251a070d43d21120c046cc83e30876423c0328cc10cd23e4c020943f214621cc0e481c10912262c07046698602006c23990a90cd21b6221dd039211200fc15590a70b0e0c04326841f0b5254c43dd88cd11a2234c93587e3102210ec4588daf054e0bfc822906f12f2281c193833d06ba338c56e92c701aa370c3b449478cda42a2483c0b9003601044a389cd11d6262a36ccd9908de428c84b89070bea120475186d89b93297c15390449b8739ec7c94daf854e1a426d3c0412bcd35762e28e9e9a773e4c098907d1cf6428a33ac5f50a3234ecaaf801f099a19d42b287470cd253a2608c0552a5237725c8c63d0199284e274900e8bcf2b449b082fd185916ce2ca94190bce16ccaa149cda87e544c02f8061131501a641b8d5d00d2388a4b8c0f328f11c6e3d38a128e1b47248df84d123511b6e10c875c8cd74a7c2f44621a84218540af41d184320dea0c0c131104e018c14681d100c60a3402382ad038e04a45fa8180861f1c3418794468bd3)))) (q (q (ReplayFast.packedGroup 6 0x6c2808837061a3934161827512ce08e43fc9587216d029605280cf8522398412840a5a24e0c6c35c80a5054e39c2052c003019e165c2cf85630ac202941488e61004239c489386d3000a006c3e787a70a02093496484ff071e14ec41b801d14c23fc41c881451c8d033e1488e611ce2001433187ce814b449c18d8e71000a006c06785bb014a17c42cd857c819f449c18d80cf07660a447308e71000a0ec412643b3861a26321d8c7a70f9d033e1488e611ce21b4c002801b0996033c3e742918332449c00283b10d12140437c8291076627bc480824c876709dc0cc8e71224e02b4ade4291a24e1a2400282910df639c4369800500420ebc70d87ce85230e9c1d28323015a1d4414843b1867e31c43758343875e00841d3433f855239c2148c26f167509fe13795bc84eb0904ade42559ce200143e742518da639c400283730f9d092e001817702f2080c4fe42438ffa1734222423b85e62f2a0f8c16302fe07c211cc00304de25220b1c1ed02c62d946868b2c82c705840b18c3684471b9c62e4053a056014c83d8223059a3e0a111c115126e41c208ac1151e0e07c4029907b20560b347c180411c260b248254115a056088c83c8239084a200c029907b0592412c1668f83016e34a408a903b05c2216424680030ae6158c4bc825f0d6d045635f885d0f6a216c212827d0b160f4c52f85ab07ea045430386968473014c83d82c92096088c83c84250b1611b43089075109a3b6c2e9903a844707c43388441094907c60988f8300a641ec166902a80a7088c02981f11e0d088e02984431e0d07c63368c048347166c2614053a0ca014c83c81a31f0601cc33681310c4a03942ef84a51aaa40ac15684a10f9e35b423c822320aa0c9cad988090f621b8c2179072834740ac2d790770cda014c83c90711b020b1c82580851a2210bc071897920e61b846ef4053902a199c2ca845305560aa40298131094a18942f2850b01c5014e838902b1f06359c0298085058e412a029d03b00a610746884053800640ac2c98f0700a6181416b8c3b1006026c42d926b0cce41944bc835f0df6281c69690730866111a0bac3df000a2c1c06b8b60827f3fcc87682cd23e504f6001840881eb02340e540a787660ee45f340a5923a1762031c94d222901160018275016e17b48f4402b8c7e37c2001c23b005605d493b80028057068c05283b1014a068c001804b008a0124015864d03e2000c031827f0cda356c76e8d231b2a3b946bb80530ab6202440587b519b6108c75582391d7a0f5c05387af027a04fc71c94ed1d9102960f8800300960114024802b02ea018c13f83bd078221cc23c82431a5e33e46b18dc52ac2014c07a8db92a8a08e46d08db5014a0f5466542438006012400783bd07820b3416482bd1a69068e6f5800f077a0f0415e83bf0f121ddc0088921000601240ba824b07764f141f791170aca068c2b78ff083470044001804b0092094412a824b0776068c2db88ab0a6a133437b8d4e847705d4afc800283e3000c0ba94ee81eb0f5c05380f4830324ac59e8b7482eb10dc001416f8d861bb2058c1c70979001e04680950051000e003800302de02c40c08d5682df000c00384991a3e1044001800706863712001c0030842000c6d4816f059a39620b7c0030932116a001c4050822000c1488005080a027c0f8816f1bd5000e0588181000505be00281a9077a0f040b7817508e64634aa282c71c2905d601c864d00c62d5420f81c7059a3654755833307d6135c77281ef1da905be01c864d00c60ef41e08dcb08e62d5420f82431b6a358cab087031b9e35ec6d2833f065205d4a7f856b0a65000e0b7884b00060cd46af417589c213a46de81410d02172411d400380c616ac0f8817502de212c058803f116206044048d5f1a7249ac19f80028523001c031828d05220ab225ed5571d4d0a4600383bf07762cd4a8c816f018e0a4425e955718b112f61de83bf0f0a0eec1d28b35074e25fc4994499800e01cca7043b18cda372a1a1c2cd1db90a461a194e307620a4222dc4111a09108605881811a79104609a857a880b001ca7043b1818e29c2009c053006616142d5842500250d0e78f8291816206046a04243883e36d40328ea682df10442aa400782de001c6d6416f800e1c746a080070e3a0b3453d8e76800f1c740f882ab104e1b6408880071a5e33e46d4816f255637020b7c06300a60ef41df83c11b9611cc52a94db057a0afc20e8421002e007c2028db5136e1b8437d94dd1b4a373c24c86f6800f209c08886d905561c740f88063077a0efc1e084bd000e0b341638d231cb23854aa282bd057e0a4400b801f102626dc20e84211c72101475583270df653741f58ee509a23b22003d56d03e2018c3bb83b104860f042aa8d5f1a7a05d46ad8cf31a720cd4695959905920cfc0b78809083a34d4aa383431a92219c23685eb000e116c51b44bd8e3a1b641288243078212f49558d53058e383238ec0c70823060405841efac0210bc21d8873090e12242088ec10a06141441b88fb0df21d946fd898529fe071c4b385610ad607bc0f883c101624634299c2bf07820eec52a8dd11c29104621788730912121c21d84e909e213bc20788fb1326104428686f90efe028c683898b2202097c16b84a50e6e261429b85330e3a166c7f882c311e620846fd477f8a1a) (ReplayFast.packedGroup 6 0x1ab435787a1055a1bc40d78305175a245c38984ad0c0502ce29986ad0d5e041416b80150252355495380b3175a039c1974105825215ac38992a71b4e041451484548a6737cc3f382e1016e14cc95382ac8e17092474c875104411b6e99d94f50fed1b663a2873901511aee4c4875119bd19fe4a28b5c8aab09bc1108cdf04921f82284c7170e1513063d084c0893b1c5c97944179c66268a1f9c06128c5050e0bc82388247066411c40a1842e1b6a021c17f0086364c105804703fe050c09685548087555c0bf8ff10402083402183f3092d010eaab80431a4a02840a1812287e73fc41f9849d199e164c6dd84171da61224051449d852a00cc03980711492244c782849d1d2e06a428686e11bde23343d88eb710e501c636c8070893b1f3446987c70f6216146ee86e31b161d2427084790dc2193424e8508897f05fc227cd551472141a218c2f70e350ede0c983b7116e22cc44f87c125ee12fa0e1c58d10c2456442e87b50aa6296a073c4310e6e1ce4180801b0d5e240c3568915089e070c22186bb28ea53d44c787d3054e212c073444f8602006c3578431120619b43d386ad122a4e3438b8779149e1c542bd85a30e6e1ce4370886114b223244348a5a88631abc35687a70602006c48a80a90d9e0934336843114520c046d385ad0cfe37ea218c6cf060202dc2d692a7089e37ea095c7350e390176102805c80831aec095801b109610c402088eb28ea1e24439484b88620194a1f46a988861aa2424c12b105b110c415d2a70d7702cc05a86ba8c4f006c31343bd8da21be41de84f8904f19cc0544409881205e408540b1826a02c232ec65d0151208e2b7837a8d5304ac354848510e5197632e9412829319942ca89231d72504c2f981488aaf163c2ab48218cda350a40ac625093231da409d0d908e6437a403c0050602564460647fda4960c0a3fbc98f0fa51f863e993408cd719ac63a47d3800a006c04a808d04711e26002801b0912019411c467f85ee0a9233bc2bb119d0d8e5f8936117ce0d8c5c786771aaa2ff233bd36117ce03dc55e82ff273a2fe21b1cbcd01ee2af4069936117ce0d8c58e826302c219dc08c8233121a0bfc3cd8bf88cef0d8c58e87d30fea42ea1b1c67f01ee0c1407b8abd0cfe2fe41b186771cc20e8c9ee8b8e8cff19fc5ec82ff17ce03e41ae8bcc8cef2ff41b180f7157a09ac3c4867717f11e2617f92d117cd19fe05283628cef4f745c7802117be1c249e38bf086c70d8c33b80f7060919de5fc80f7157a4e4445c88dd116a239c33b8b8f1aaa2ff494d8d1c8cef03dc9ee8abc86c70bfc5fd8be701f20dac5e642ed86c62cfc1ae8b2e83c30bb40f0440593b610121b1c36906c6302207bd36105fa0bd45f3402f84ce063c36087950a9e50c49fd88b711660154478887d031e1b04133943102721e54804867f0bc64fec33b85cb005e03dc76645c38dc601544154003a842170c001478585d20c123c1c327066a338a3bfcdfd15ad191e38f82cb059a4092197c64706090cb64f6832f00a20cb4671432f865e208a323c6470fed0dfe966837f039e2f0a3bec16100a51dde1358dab13b9000e00187e08e3b000c4c147038006255a070c00301c11bde001892c8ceb000c33a46ed80064402365c00317211afe0018ce88d77000c50a46a98006241a310c0030c41032e00180ca8b67000c2d941458006051202ec00300b91a36001868c8d4b000c71246978006282a340c0030f0508a600182288247000c09146278006189a33dc0031a6517b600185ec818b000c062467980061aa22ccc0030b3101f6001807c870b000c1c2464580061912328c0031af118fe0018ed68c77000c47a463580062f72145c0030515176e0018eae8ba7000c705420f8006083a0c1c003030517460018e188b93000c73e45b7800617422d3c003100d164e001863a8afb000c6cb457b8006381a2b7c0031315156e00186508aab000c4ad423f800608fa2a3c0031a8d15160018a088a87000c68d453b80063512299c0031a7d142e0018cbe8997000c59244c38006341a25ec00319f512de0018d00895b000c4da4499800633da22dc0031355114e0018a6a888f000c4164445800627aa219c003138506b600181ac8847000c4be44218006259a208c00313f11026001897a880b000c4ba43eb80062122096c00302590f9600186ca87a7000c1f241af800606ba12fc00304bd0f0600186a4877f000c33d43bd800619e21ddc0030c690ece00185a68763000c2a34391800615121c7c0030a850cfe00184ac8637000c25b429380060a4a12bc00304ad094e0018252861b000c537429180061df2142c003111d075600181d4819b000c06641b1800606c20b8c00302e1057e001815e82b7000c0ad41498006052206cc00301b102a600180a88147000c05142758006274a12ac3270666417c82b841f20b1094619a8050829f093ca5e40cf81a22ee203bc263275101a663b80030d5e1e84002801b0a0213fc03b814f0152057c31d87170e26039c730830500d20b0c51186bb142a0ab203bc501000a006c0678003050a18ec730829d00ed053e28080050036033e49284a2814b0a44730825500060294369833f18ee1abc8938689000a006c0b885da814b449c067868912e6000c0679127014a3974008814f0032007c7328689052213fc0cc8e71000a)) (q (ReplayFast.packedGroup 6 0x21cc24186410262248c0a082ab000a53c49c3896c828353bc47f410f800a0c04022c6fd2b224d8464c40438b623ce2020c3010ce20bdc4a3882d008202946fd833106160a92020c045060220b4072894705ee19c43d3866305fe0d3c3bc804300821c046688a450c2e2a2a020c66d05ee1e9c3388947060220b43318041126e0d3c1ed8b30808b0c040208937105a1e9c33686712b0203944a382f70dc2193420e849309f6043c33182ff0a8a0d3c3bc85fd07b6050410b821d096e069c19e82ad0696070c78a932b008a0dd42a9814c86eb233446888290fc630ec8409057103e419a022c0450aa6234446987e3102230ec40b8d9a838716345188e63164e0ccc216880d101621043da83750aa60fd20a0c30101ca1e9c33882f7069e1de40a080438cda010c1b941418f4e19c433682f7069e17f43bc84fb2952074433682f70602193437086710f4e1074ac0854529521a341b982ad01ce0d2c029814103850fd60d9894d1ee50d3e1268d8f0559050602983012b0219b417b86710dc21934464868d034e0cf43fc91990062154c46688d31052204440b90c721ca0ca40a04331860216b4218882d1bf50a4e033810e81cf36ec1524041928e1e9c21782930ce219b43d38301085e01046fd86ff01ce20dc2e0851103de3934278814f01ca216425b94a88617039c6dd42938ef21b4433c428980be12420d5d3610355053e27c8489029d0946199825084570a6c21e40df837e0714149801b0eea037c033891a845321cc4458538830b04dc18640198032001411486891da21d443a7869505fa04d41858131026e049472e80a3074206941a5834f02fe55a436c8185045610dc220955f11fe3c5451f8d0d1e1a4284841909f07ea4102115c1a5000a14120dac4230842013200cc019036a08a43a287390456093436c86dd069a11f2115c663060a1f3c3248691093d006634491070032007c0088751073e4e640da874f054608a414483cb09963b1415c822b069a0b9cab986d8845708ac6d941b58e9e06d4151819f04521a243a8819906620e7c88382771cca4e6400f84cb252e3b1415c95c508860a9c17f82f311fe16f414a8a491226107c6408aed08de2eda198c229014a1d3c0cf8e21074a0c64a41859706621b6436e834d07ee11646fd43f7860a21fc04a82ac86631e043318785279508a6344832104520c2e09b8125099508a63448ed10e9e0a8c3a88321003e4b1c0da8dd50452119c1c1925b0e720a5401d833104be0c2a198c66309410c2e3a7942d14921adc2bf87450e721b64340830b09c2244c20f85a907ce216c3d88cfd092e110c439430b89de151a114c6890642007c6ea839f07061d444de81b505460a243a887450e7208a447f830b0c7a1f5a185c73904be3bb2114c4692abe158c11442f196262c141b58b00836b1a240da82f1064506d60da82f1802249ba0dac39f0b3e1a2414482f114020bc43448321073e0e0c2cf8ed10ea21d1439c8289049a1b644f893b5069a26ec0c28ec5036a0c12178c6890642167c3a887450e720a2448a824d127627c2151c0e5033f1a240cf83a1064656040cf83a105461a24191801f0ea24e643a2808d05120bc449d846a85e3067c1d183a11cca1a243a88a7f04824e64191801f0546303c98d831f0db20d34178830500220064144830b011a124c5fa94830b2e0ab2151c689033e0e84191958105450ae617182bc8547067c1d08e650d121d44191801100320a241858745074602343448323003e0044144893b24de0b0c47f83151479067e34482a30ac6067c191801f058656047f8419f83ba1c5ca1382a30b2e158c0468689051235541fb947f06620a9c29682b91b66380c19092c7166a00445fa8507033e50842b78d188a5b355438b9427060a0b04544801f1c12250c1908cf50a0d0cc66aa84d9055a0c1419887a3069a106e33180a887ef09bc9bc88ad19ad0a8e0469482835f1d0439a859b0cba04a6341859b0d6e023635780430e6a1d3c16b808d0c3624bc1e9408d8f42010c39a808d0e9e0b5c3578228811b010c357941281170c0400d89148087023439c83a10d5a1abc3d086f30df6097c31c804f08aa010c13880dd01b6048409482050a860ab45ae8410809f0b540bd8916808702341d0873904be02cc37986fb0c7201a422a804f11862494aab81110df61b849c4858d14920a54021809d09f6125c20d80330102244a027c6fb011a1ce412f863908aa013c09a9576809f1bec046873904be18e422a82710e161ab43a889fb03be1e1c35d8a7f07ee1bcc0348105074202cc1d187a1124a013c006855b086e14b478a817d0459013e3a889fb0116076435d8111074600a4156804f00de13e4282841d086e14b478a8497052a28449954105801e2dea059c2e528c1023635686af0f420b5c0468717284e008437986fb0452386c48b8d29283a11543c58271018902363d086af0d5a3554059808d0d76089c39b81051d324b6416b86f30452249448b89152b56518418282710a860d5c4398437148e29040bed361109d041674c87d312d1023605982d70d5a1abc3d086f3020a00140bc808d0e6e02a448b891508a9023616b862102fa02342ee82a30559041637980b305ae1abc3c588c11fe102ce05981311aaa0b5c35787a10552039c1828785053a240c11440b38a66355416b80b30262) (q (ReplayFast.packedGroup 6 0x83c3a68753056a19b43a381d502ea454c1ef82790936021439d8e81000a53f430293a1077613ac36e84f3061a264c2fa80fd026e028a186c23d049217444548eb0841f1d343a381d502ea454c063866d0bbe1d4c6aa8535085a0014042822f284e0bd41868125092a083c9d084f307750c366fa8437092a05444af830c885b19b43a9874d13c905d60ba81d50e9a10b463885d90a6a35543a987470e9a29f45298c7301aa383c0429427072703e41c9417583aa1d342168c710bb219b415a87530e8e1c940ba8a7d02fe03a437080c7088a39a453c4175835214040ba4445a3421aac8cb442d8cda10b21efc0e307bd10b63a9874d0a06141c00280e2885321440a0441f82fe239407441d588821d1c39d81d50b2a107c9dc42b58cda107425280050a1a107415a841d0e76107e1d88045808a240215ac75305ae1d3463b812b0eca0ad21fbc7a5073e1c0a1fac70d0f0633521dfc201041a028a1d5c94d21490e1e868817f00a50e1666f933086eb191c38f9037058e413a19cc3b1277105460a8939a866328ac5e8811c864b02a41c3831a864710a49fb8325064610a49e29117221a404c19882c722c10cc6214960106460c94a7894a124ee003c88b93c507de158cadf909d247248d47b4910d2bca202493582c105aa0b84228912c864b10a42748a7286470c8c21491170a2e0fbc2b09277001a106427484ef1da60cc42448487064a442a198c42927ee445c28b83ef0ac249dc006841909de3b4c2448487064a0b3450943258866174a191c42927ee445c1f7856124ee003420c84e921ca0b347f5430d9e2a03e456742878976189211fc38707550826453889881d303a47c0813120d639ec8324207883e2d52074d029059a03a4836404981720124958419d8e8202a20bdc4fd130d04a6002801b0ac215ac26d40e9858e02fc824403f87060cb201cc039006600fc77540dd81ba094419c40dd9e2e33ac78040c581d219c4062808d01d204a4180801b0f4231c463b812b0d9e037417b8209042a08bc12984431bf504a6180801b025231dc09589a282530c0400d8667146903a609480c5015635543c6808d01d231dc36687a122a631c4606879b02f6153445b889f26c22afc4948c03184612a4613417b9aaa031404680e918e2303409480ab0f1a1e848a983a10a9e4d8445988a52a1a05ec1af8c5718c6318432c8c6482f739b447e41299aaa02ac3c680c5011a03a463b86cd0f42454c63885351ab2142425394eb265e30342a79361116e227c09482512ae104a675289288157031404680e918ee1b34055898d0f42454c04e9577025214d46ac927d03be130411f86ed112104a606287a1011a03a46388c770d9a09c417a817b0156454c6aa8495025105ee1d094270c761272094cc0d02524d84308884e825311ec319863117ae03da074c0ab0bca0312055c4a5033a03142ee85e101561b4c337804502bd02ae25282f5050e081c0ce80c50bba0aac2e28111011a355460681290e7e02ac07483b0825313040bd8661025102ae6aa80c5011a07b410e821b26c253bc055884e850f081c0ce85c5074203143d08d550c0a4b4c50e927d18aa0efc60686bd0f36194c47088e31176215c75d948916322d6459b8b29168e18cc5c0419d833a0312103c0c5011a1e840ce85e10dea2fdc1df8622833b02344eb41298c66201a06ec01b0981036ea108129106903166aa8315018a521406a878d050e152c45c862928123bd459040c5850e09c417a80dd035e50d40ce82d7040e036c7f882c10f160312103c1af16fe0afca54419d8032113a06ecd55062a0a1c06e819d0a6a14346258506833b29441d08271287606840ce8105040e080433f801100965694180835706b20c34965832308ce15cc1c2420799be0d5c965857081bb09c41808287040e1d7441a8b7f0bbe068406e898f29ea150c1ab40dd810a1e2c33f80dd14ed081e16b82870a6a036c52882070a1a33fc25f420785ea09c44c480c506ae21ac2b840db840e037406d88ef02590c2e39b874301510676222819d15090a1e6aa8b34838703540dad42b0a9500960e782b10049069e5f98cd9272a4b9c2b341a381a2399a0a0c1b505fe2ef40a080051612068c38782fd175d068e0d18b0904ce06d40e18bbd0f360bf41798ab128462e320d1cbbf014a069c0d18bae834f2e940d381c3177a00141e38ab083870bfc0dad361175d04ae498861b0c3a15b40958ba6834f0d745cb41a385fe2ef40028141956233bc0a0414d910e236c6ed414185e62e32026c04d036a05fa05fc14d0cda1894a4680bf010a19b418285f7057e1e94b01866d010a0504182814d85c202143488d1082830e0c38b85f70cda190c042828702821d6425289231d722d4c4ed8c4305e63b6a0a0c66d034501861fc875e80bf071c02f80610bb5043e3b98781077e2872022c87306020bf431585c5000a011417e810f0602190450e81310556120c418800502220504a7e81ed29de02ae4388e291fb624144e2896d04a202aa087c13109061904938830105fa18ac2e28a1d034e05340a0810e834f00149c3862b11fe043a0a6c2fd000a0c0441882a929fa03fc4bc924b0f1634a47008324828305340a0887309061904180883102620bf44919361185225e49388a46829b18ac2e29590828318ac2e2959126c20bf4180800516b6) (ReplayFast.packedGroup 6 0x1cb204dc605200a407c77f80550b0210dc7ff83490135000635a843d02ae00140d4819706ba102494f82eb200a407c77f8fc504da53141ea85a90b0200041408ae915721f24372841305bd10265648af906d62b8a1aec6b502ae09ac175835d0a9a22fc42b876d19560f4e34e8c2286bb406c10d8ff285d74a7c802901f1dfe403444a80550b0211b404d42458302050c09480051f5209ac10192fb116622e49728629037e042422280f12c1e00147d480f1051a0b2c16c42038bd227241ae836b18f106060e381808287071c21e888d09fa050a0cfc1c7087a10740cf8143855a20dc0cd8142833f1074adf81c7087a107409486b502ee001400d82fb1c6e3ab4281866b19ba1024439414382ee05e4002801b00de455c08581428253071c002801b040606640c0829f0252050a0c0c43d055904a6002801b02ee05e408587ef0406091427e841d025210f406f829f26de0bac182891b284e19343d18181017a0f4c0cf83bb0b3e00b423188ff1492244c4bb829488c7086c7f843d382ee105c9ec831b1b7e16fa122c17702f2001400d80590a060a7c49e85990812509c4a94203887a09141568503037e08aca8e8463040608040ef80db2b3a53341e9875c88c754740df826f000a006c21183eb04a6246c2b0856b0ada02f472a927d2671091613784fd087a05dc00281bf055a037c11583050cda0c143d1864d083a11bc2498b7307220c7412287fd043608043aa8253086e168c231830302560a544cf8a48848b091412982011fe108ae002801b045510f622085168213001400d81090879147608584a28a2f001433884a487a700140a8868f0d160f4c25241978f3e2d9a022c4410089037e00280de81eb065c07a45098b06235a27cc2e10cf5030625680c089db0924293446f874211ba15cc0bb057113a60d7819e81570c04055410f8cb6043a11ec23d0f6d136ea508ea08673110419c421184221a5a268c781146513161ea8c108983209405441e383c61312013c0d3004d12fe3d0888887b312b41ec44bb8c6a09d201fc03f12f1126e3b480f6891f24841a68324890f0cac19b902688fb01446718329065910c6a6a9208872b53fc41b8dfa82570e543c1812b1f550de60688ac485cb035c21442c381aa035c55a416789aa214a057c0af28d608cc0b388b4852f43ec970865482c70b94161871301510226044816316de10c45b582fd273a2a6a0f8c2610c1e115c3b3918882c7022417e8a9b04d610c45b5816316da1e5417994231635058e0b1837903e22d220b1c29708fa05040bf816300a605040b1817f0ea22a6c0a080e501a23e3223ec1f1169211f41cf808888fb10c454d81f116920de40a0871716d6255458686052c0a36c431985c501a22c6c70b8e8100e613621bcc717018a0e84046899100fa2c320f8c1f108620a5c22a82f301110a5e17e808883e305041bc843116d64f7454d829703e20502237d4870602067c54140ad815a2aba218c2ff01134d845a84035886200d4044446b99362d446488d9d17c510c621b95bf006a0c8c17b94a124ee0fbc2818dfb118a00340088561054a3054331867310e616dc2484035886e00d206ec497147a06cc1ba4035a9de5284afc89372b7e00d419183ef24ee15fc2b2800d0022037421887a90f4e1d94282846b12f228fa235ca3f23060c847688873094a06940c24431845e1d940f9c4311bf503764c685d90dc230bc06e846b049a08bc49081a916e2243c0f9446b8f523342233cef11e320b347a941158666045222cc337066a40da228cf7f18de2ccc1b58b84889f4d4436b80ac888b11145e38bdb05f111165ea8bc906c22fa21f9cba918450b1e5898369176906f680c82c722c9060e056878282570cac7cc4039a982060a016c0390aba3c6c0168f9e816302c401a403b837a0fca01bc01b0256115201ad2450076528401b8f9f006a40b2012d2e510860092216c66d1c9204bc96986250bbe2084098837b055a37b42429581096e01ac22d43e18da6249a1efc3e107be10b41639142885b436c1f0ca3d00fa224a1efca3d0cda189403e8fde85c71f1c42d95df01aa0f9a080c6f7020218fa16bc1cf28b90a469438311091e0a420ffd2870c02169a014c2d7268602dc0ff820b128a00a41f082e301b10eee4dd82d28663014ca9e83330652431a186c0050f561292144c06505110ad63748556841f15dc2b4862283ab0bf4250419d8e6a06720c0c65f13fd05d62f28c7081230014180807d01561d4c13c80850e761d3430294fd085e110424a8e8102ea31c460682f5012218c4319936117c905d6002830100fa02ac3a9827929fa141c729811d823a0cc43188180825b05fc9b080fd91ca014a03ec66d03aa1d1c3a680fd025a01f43a981311fa904b609685351aaa01f433685df03aa1d4c3a3874d01c6176463891530afa083cac094411a9638440ba420f81c617647f28fdd14fa31cc2688e6e825b1d4c03e8fd50cda177c072957b041e4c9c266851d09da04b2107c7530e9a0394002957b27d609e4a20895f01ca0014abd93eb02eb25e463940fd81fa129203ec07d0ea61d3415a866d0e8e07540ba9153041e0f7c07ec005045d01f63a9874d056a19b43a381d502ea454c10783df04f20014302853929fa126c074849501fa0b5407b843712be19d428e807d0c56107c8568a0481fb))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc48c409d8e5a0b346c140919db652b414440858882027400283010222021421b8495085e36043128499035e1d3c13c86f329fa141c27086dd023a067a042c3010c4a02442ef84410c0a06f43d085d922a6263409b85f5092a27d417e8085037e040410041bf860218943d08441013a00143f481e68203024421b8768810b0c0431285df026e0bf422081bd131a02443d091530bea27d437f883518e202740428005015609c4a138101037e26342ec800501ee31cc16a81432aae0d3a100c301000a53f49b08b9883cf0bd41a7413786023ae42208625041e06f4202859d01221e844c691530bbe125444883ed026e00140558d55026224e43868f14826f11041808625041e06f43d09153012226342ef8495112229741f68eb9080a167463880050c0a05fc3b4849b05aa0bf40928131026e29a478a835b0ca2035c09541bd800a021417e81e729fa001418082f5026206f41ef41e7860218940428005015604c41ef419fa38a3d148d9819f235106fe21b870c837b0c542288a1f164106ae002830116b62ecc0b08c28833f00cc3dc41978f7640720c0c75700fa1d620bcc42905ca0de20bbcc4519de2b220a8c3cb0609050e196847d066a121a09ec2f306c504a65508aa5152e2364548412394360d8a090c6c90505042648e83b081bf00042aa40bd8082141a053c20b0002011c35f824f024213d204dc78302561cb41958698806f24440de82c9059a3f02000c00105e6071c21e82ad0136029c000826f079e1dc40df8d55006e1ad417f800501be547405e8093249e0e447f8954301c6094c0a8959c817b026c00080df037e355417f826f0ae6187c09e8ff0814f09bc00083cf0ede1dc46aa8179000a006c9e581a127b2037c49e891b0b32048c4358225017a0ff204dc1bf00020e7404d80a7089e0d62053c09b000a006c0bb817904de0ecc0858001037e0e741c88201042e355401b843d07d6246c05e80a705fe001435a801b079a12f41dd92a50b4210dc28140a780023554a17409b8002001400d817702f209bc1d9810b05fe128c27e817904de0ecc000839d0402086c0e38d55087a001400d82ad079a094c1f5878f0822246c1458723017a079a01bc00105fe05dc0bc826f000a006c7308501006d00060538000806f14741d94001837e071c002843d000200dc04d802104de02941d3839115020ab41f280df1fe1026e0008021087a001404d80a70a0213fc0848037811a31dc01b8416821305dc0bc80050036311c6168c1b17a630d4626879f04da0fec32c8c41189e042c0ef8422814f10f40e381bf014d026e21e81c7037e026c053c22b0559026e002809b26c22b0c5e48cef1851026e04d800109fe071c3928021087a05dc137800500361e9c18d9127014e15842b58dbb1335029e6fd825326c2077c1f9409b800213fc28081bf0e4a008421e81770bb239347328dbb2ad2449c053809b0c7a06aa053d5c90211026e3bd80050036192c9b0824b184633b45d440018286060400081bf0212026c0538129000a065c6118eef033d065e07c826d0f2e0a340bb8179000a006c1b281970216080c0cf84088407080c1b1835d187d080e136819fa53e21d20cbc1bf02f209bc002801b0472064414f8863180104a6053812901361e5c0a181bf02120604146817702f2001400d8c2d07aa042c07c8239053e080a053c12901361e5c0a181bf02120604000828d033e05dc0bc80050036091427e80a7032e32b45758beb19621a7c3058c6b053e048c085835d1945065ea34809a814f026c34e80050252067c0c0828d0002050c0df8109048a13f43cb8197014e0bac57286c106262b4c7d48fa307a10c4e0028ab9077205dc0bc801b053e048c49e891b0b32042c05e8ae10c6e0c4c39488e711950c4e38087070e122b9c1898ad885d7000404d869d04d621d2053c09b0f2e050c0df81090302067c0bb8179000a006c17580a706c632945718c750d8209ac14f8123127a246c2cc810b017a327c79c86371166231c2e794c90e02329c63f831399924934507424598620914a348c8e848b065c56e8be11c0a09ac459813325ca1d9c476419784da1caa04dc19f01364d84646409b828606fc08480050626060404d82f9030206fc09486b504de09140338196848b060406f85991fe1026e06f817904de001400d821b04020ecc1f5891b017a10dc47f93611935000604d8001033e04a435a824501f20bae0028ae3184632ac644826b0d3a13f471d8ca4848b4a7c8e4821b2341026e000819f0252001404d8245191e32b46168aeb09fa1a7c1358e3b1961091600080f8832f064414f8a808137000409480f9197100060c0828d0286067c0e381290d6a10f40bb8179000a006c0d4824505320a7c06f891b0246042c05e800107a6065c17583d501362bf465c8dd317fd026e1b5869f0136323a175c001000a006c0bb8179048a060414f812302160a641468129032e0bac6708afd06ba2ffa175c0050252060414682450532006c0bb8179053e048c0858001032e0f541e9859901be1ad434f82ea87ab3104568835d17a50f4e6238ce706d632b2000c00500360604122829f123605e409180bd02ee042c0e3859901be0a641468143033e04a435a800107a60bac94f936119550f4e9b083d5253e0f4a1eac29f0b32037c175435d9c965092175c605059a) (ReplayFast.packedGroup 6 0x21e275854481033b3c099402f8752014a009d361000a004c0448013000a0bf41808b5b0c2206f423d401385fa05240028301002630a40178b9502fe23940988ec7183d00be17e801301fe00140558a5306020bf461486110131004e13380ff0292040c00280b3005e1e8436980d9002609c4055808d024a02042a788b70fd6021c60581870146130c2df84ed02ee257a043c1e70c2203da040c149010e004e06c80b3005e1b4c13380ff05fa0014040871513d205fc472862b00a656442e2897f0025020613380d9016600bc36980ff05fa0014009817f010203f4219862b2b22171463b40fd85fa001407e40819ca203f2009c6d301fe1e8437082fd0292040c09a800502221194038817f11ca427c84190a12876014c78680130b1600cc00c86d920820204952892526de422a06cc26705fa0c0406c8cb3020a2ecc91581f6820b03fc0178149000a0c04055808d024a04140da816523ba061c0bb84c300a504160a4808781fe00bc3d0808d093a0494098800504e202cc36980870eba1c442a181050bda298a06cc0ff005e1e840a4871501b202341e240d98602099c17e8bb30a9622d43fa90bb193100be05980ff05fa0014180802f08a232d475f88b7113e0364659812717661f0c0da412785fa0c041388d5903be049425380a3295e069465740d985fa0c040178cb51d7e22dc478800508a202cc06c8caf0fda06d206cc2fd060232d43cb80d9024a09c40028451029206940c883631931036617e8301176606ac96b402f81b2099c2a788b50fea22cc43e92e5116e20cc059833d01fe0bf40028111024e053424a8163193628945108c912ad60bd42358be305924e549f3833b005e175a0b1c2fd0c22083a0a6c2fd190e287c10d40d984ce153c45a87f501fe0bf400281270486326c50f80d8824f031418a90bb058d036617a8be88167099c17e8005060202cc5a1812701b2153c45c88dd0292040c09a81110c22287c7a491ad0ca637e4098824b021221341ef4127996a1b9c63340d98446326a059c26701fe0bf400283010166031416a8c0d0a9e22d43fa90bb02f902ce07f87a105fa0524002841f04e2023424e8131024a18fc1ef8143011a1e8424e80b301b205dc3c59557082e13040b1940e81ff03fc09382fd060205340028089183e047c4f08c92841f0bd41a7414d85fa3272093c14d01fe083c1b48c3d041e09949e1885511760bf40938eba841f03fc0028088829b03fc17e800506021bf407c811f193a3b2c64c40ff8602053417e800501fe083c62982f5143e2f4a107c14d05ea0bf400280ff06024d846148bc90c66115a0a6c14d26c2001417e8301023e32dc5af8267096a0c0465b863306b505360a6861704ce278407b414d85fa0014180936116b605340dec63305ea2c620a6c14d0d4223f20a4d433029206f404283010f4221cc1078085000a0c04322822e86c7040c098824b26360f7a10dc2f504350d763088d2686b70bd45f540f7860206d4b0480f686b344447d2847321e50d3eb04956b17c9040e21b8005020614120c2cea91226125c2e18a4882070bd4081813529e20d3a081d5f9064621cc08194f1000a4a940d28c1502a61a4c28684cd0bb212442928184808b53c4022434f87de49dc2b08ed8867300c479e42099132082444e432d87be0e2498d41b780f606da195c001018904f617e813c824f0c0440041099f5e448c2399120808b0c6c20e8109134e16d421c80451fb601f42ca88df0be60ce2084c31b065611cc093807d083a199446f85b30c3e10ac2f98108824f10748d28439024d0cae18d832b235a0b34409432b80fa53ea18dcde3017e0f7a18bc1352afa19b46f143138af2437a178c333064e4182175c6730f590b561b4835f17450b1e4d282f106da0b1a14fc8131f3509e6358826d8ae61a143448de884bb24940af424b82623f6a115c0010ee906fe0728466833f50840b84071888201c20c1c18304a105de1df89de82b70c0400d893502b504f60cf81bf02ee26c40da879b284a505c09e41bf827a067c0da8ab304ba079a0cfc19f036a1ea417981f91aaa0d8c56d88d915f5067e0df81b482ef05dc6aa8021036a067c642939d15b5067e0bb8d5505e606d41b188d91ac905de0bb82f31566067c0da4177845606d417983630496488405281b502ee33bc56d837d15a90976319895084974f7457d422b83e206d6136824b178a08ac57b80d104ba0bcc0da83628497092c13640eb81d651e2136d361195106de1358ebb0f3206da125c22b15ee079c06a82f306c603c41258ce504d651ea125c455045700145be82fd195208ac17e8ee2848b05fc50280e884730004998422b86d231120d7c625035e039210dc0f917c10856032867884171c4c38886a28407000413780f512d2025418b415582aa1292100c7a117ee27420aac08d0ce219b40aa84be80db01b40514155811a1e84336849d0082006c17b8155042a264452b8ff082ab1e8417b88730cc60234336849d0e0614d402081550d961cfc7f841558ce202343d084ff0002029407a898d0afa0d3c1e0809503821f4c0aa810a83cf4d8464981e705fe334a0f3d36119260bf457881bf85e6067e6778362818719c43698e1a817702ec0618490826f12944808826800f07243528006823b1a846eb405f80be57a2066c0cd0a0a14341de898c8203)) (q (ReplayFast.packedGroup 6 0xe5a066d5ab0a3215c205ed5ed004602f4020821904260c04066952501b5033601180bd1bf60c04ac0866d08de1e8c17b8df3043a010417f92d90432084c249868d019a033c27e85892a4e0e3c4cb88a90605033633680c514c102f6180866d017a03940cf8a890e2e0bdcaa08023019a298205ec9370ce20c040728023055a19b423795811d0a0bfc3d182f7017a4ab498387e50b421c542bd8325149a050c07084930922016446280c505f503869b08b38817b19c418080e500460ab42d6866d0f460bdc15187391b1e033c95280bc81bf096475f40cf8332008c11c405986020bfc02c936115ba321c13581c2814b0354a3d405985ee0bfc9b08be0800b0e34084800515de06d40708bb900b2331c70288b50fea03fc6194059821203845dc805909fe330c0028aef01be488464180a5019e30cc63690f127925142084c0df16c60e3412280590f5206d46aa81f91866047466340df871a037c0848bb916c604c46638137190630cc0e781b51a9a2da43b087f305e6210c9fe8bee826f2d8c1cf838682632d8c08484c9116a1fd45dc8b63036a4a4417e80cf15dd04265b18059036a031466381090f5207e4619811d823a320a084cb6319160da461940df81be03860da8059000a0554663802119061c24577826b296a30ca06fc38d186606d45dc816b00b22ee40028aef04d60bcc0678bef03f603c43f987f5004a22d464192fb2442331a02cc38d01be331402c80e116c50166619800515de06d466280591772584c45a87f501ff05ac06781fa81bf01645dc8cc5036a037c6639613116a14343fa8403073e30cc41f8c8281bf331402c8bb9263230ca02cccc5036a14340028aef04d603fc06f8d5500b2331c76f8c6c81ff04246638d5501fe26a2084c1b5198a14340028aef021225649b0870919160e7464141098a1a03fc18689a881ff143402cc26f00020664ade805881c30db461940df81f2322a06dc1550a190336062832b267502fea4383a109d21d7202fc0710559016e17688fd18c20d7c611403d8a3e097a00ec0010db500268ce80bf229e016c8f4805f00a643a4199800923aa212401e880323e207bc00e405b817e00248ea805f00a611cc0188fef23d243a407086a923ca016c7a840bfa3de19b400491d500be014c0098091083a189439291e90c4e0a1c8f886e1066e1aaa032c0130949002600485af23dd002621b801323d249dca8184a5001200d48f287cb0061017e032801300be19b44108d4b010a189202fc05f14b500f695188651022163c01e88e921d10216336808501ca06bc06d8c7701c502460098d1080cb345405f95a680bf02fc8f7914f00260572014c0470051008e011809f000d008e221805e800f19c40118065000e0c0403982ff05ee0242058c30110e613dc09b40959f1e0b3485240919f521ddc2224065854e016402f4007860220ac02f81c910e618f4032805f0602006c33680070ce20bfc04a80910176528447580b1090a3f6c0a08a2d034656c2058c49101460f7c48f8310800f017c0e3806500be024400383950ad602c4123824f084102c6352939e800f21cc02f8301003619b40cd840f000e50f4a8082911fb6078c0f385390459019602f809501620194439805f0602006c49e8489084102c602f826f000221cc01d81c1012218f405882271d3207fc24840b1a94218f405d866d0162043424282bd1fb60e742378a3f0d6a00fa058c0a3065a1242048c66d1479017e286803b8ce2008ea508873007602440e081c9016214e401184610b4d008e18087a7120200ec04880b10a72150438a825f0cda02a44d186cd0222072427f81c700be21cc248875f0492168466480231ae6054c1fb817681630104180803b012205541ff81c713420084327409180be00ec0208301120219b40e381c109fe07240f382f7006e1a94160848d032a15cc12f84c680bf0bfc01d81a90f4e0104180890110e619b437081c7038213fc0e4805f090a108404884bb07b20c5c379853f01be37647c68ff92036403c01e886c812321cc2428481067e169c114815507fd017e02086e10cda193419c8fdb016238a44e380ff0b4616ac2d48395054e04c489584731f6500ee3d38041060219b405882ff05ee0a9c704890100be00ec0668a49012204444c681ef006d0336246824d02f90246336864d052a244c10382088077017c439830105fe0bdc1538bf51c12240403980912bd200ec03280cd0511024670083010f4e2404336810904be1234379878d008221cc59589210122271c2408f3704aa0d62048c66d0602278c048862911724beca598c2d0db23fc2084c78d0dfe1b4c490814313c636ac048c0d5022d017e3d38041060219b405882a717ea382448086e10c9a0244a8d810906360a7c7ed85ab00be3cdc07f825f049a24840a1409186020bfc33682f71c120104480887307be346415e848d01220e0c12f8ea702ef050c51f41699bfe55a4116416389b6014a0aec0a72685053682181a5000209fa0a4c16902ba03b407787b2826b00041c2413380024dea098c5a90b564492093cf59242e10948fb41258ada0a840494111886a02a42778214820b39e466a85590aa5040e17b951c81ff161c53640fd94062b3207bc1d5060903661958555018902ce28094f1000a52841f895f9001a07cc25240ab8312062c3de40998ee2) (q (ReplayFast.packedGroup 6 0x9fc0bb41f78e6e097a0f9c1f304be084435686af011606d40fb93dd020d07de10886ad0d5e022c0da827f011a07dc5d88bc105ea09a43ce87c5298e215444293ad08e2079a0f9c21103e6308c6a8824a83e70844046820d108e1fec38a821503e6329c33e8bb0842b083442193b2841b0834108c2ff0279083604682110d5e09c438a87170e721c043bc817f00a6091c1bf820d042a2ddc59f4247969605845d54215860e0a841aa42118e2a1c5c380808d26c231fc653820d259a3614630420d85ae517c5e14039848200e20d6c0010359006e357801a83c71e4499f40e389aa038a0f0c1550a05029e053924683a700044b441cd80024cea04cc7810131069e006849c8143003405041a38cda4ab20cac0011341060e00692d88027003400941818cda11ba0bdc00d07461e9496c414f834e078a096c03305c5043e1d68142820b06a41c340f78f420f3a071c59105650366127814e803f007c0f040cb84220dea048c37509ae0272043c27506c61512042c673083501fe3068b5a80fb07141e5820d04c9016e0a98086809b0d34208400d8cda019422188930cda3ae4006804d0b2a032a026c893009a1d3c336805b04824ca419d405b809a19b4006873d064901364498091001a01343bc87710cda3ae42d780d90a0231c402d8267062a04f403e80e30eb214e42d7800d010a19b42ef817f00fe0c7c454817909a619d419240e38cda1d4c0a884bb1b1101f663882490482094c156405b85e6224c06c8c71012213ec28085af001a0134042866d06760ab414d807d025a00344498091009a1dc406c8501010a16bc27d8c7100fa099425d866d0bbe1d4c22380db00b6024420e80850b5e0364370847f005a181466a83f51cf2505408285a508f5036e18d870d03cd01f63bc8771018a01f418d818103ce06b46ff40d991260244042866d050e036c6aa80d904ce13641ef40db812219b4449800d009a021475c85df055a03dc06d82f309b2285c14c817b0dbe099427980a3039a0f7c26787d481b70244336828711260214133872f280a0f7c44980910cda038c13380f7010a003402682ad02a20a1c397810f02560be4217828d0b5e1de43b88eb90bbe27544a5828f101a210406d841102f607341698eb281b70f0c19e80db1cfe0dc2087c771069a172207bc66d01220a1c0718893001a01343b880851d72177c08780f702a205e4449866d04ce1cbca0285af001a02142ef860507be060c0d1814101a209840ca9609041d068e60c80d501ae12140d18215056212ec85e82c6821f0ab417984d9053205ec1ad83de809b19b440a849908b6038a006c8930122043c33685f10f02126475c82c101c60df414395a30ef602142ef82ad051a0d6417481d30e5e0f2c47984830916150c02685310abe07341238357054a00349338589028605e417c8eb307be0b4e3ec8f86809b122c3c0853b06160d5c169824700990df63368d5506f90216449866d06f63554042810f06fb0d6415640858122224c1bd837d05520e142fa842d25aa14d404243858cda224c1bd8d5504ce0df4173832486fb1a4404842c38586050406881e286171924a534015802a15043798441061600be144863902ed00561be850102fe1bcc37c8437088610bc22086e1005e10741bc80150cda205200ac6e12116420c786909f214201542d485850baa21a44668a3108e61ec42568f8d11420052017c17f0d720de43438257005e35ac84590831e1a427c2d4886907ca557c518437d8a0205fc357850106f20ebc0294379a6c223921b2d32b282a10c205fc53725aa02fc29c4115822a439c199919a822b420c819811501d1000e30a8002865f0cbc1af837a865f521c1bd40bf811a50d2009c013017d00a6009802884bb004c19740f7802603da07ec01301f906fe00981be8037006c12e420b8036082a0aac01302a904a6009812882a3004c0a84039802600e2161c01305850b9600982e486c7004c92f4179802605e2143c013050d0a4e009829286bf004c274435b80261dfa1acc0130f09000e00d80028057004c015434f80261f3a083c013020d0cfe00994ce8197006c06542118026084219dc01314310cb60098a66864b004c62143178026289a18ac01308a902b600980ac8627004c3c6430d802613d2182c0131c1d0c060098eee85fb004c4e040e38026038a17ac0130a25042e00d810a85e3004c4d842ed8026376216ac0130b590b1e0098bba8583006c4ed42a38026250200ac01b00290a7e00d87188523004cac042898036249213fc01b114509ee00994c482bf006c0af42718036240a133c01306090996009827a84b3004c54e425580262a82125c013159109160098ac08487004c561422980262b2a113c0131525088e0098ad88437004c54b421580262a9a109c013156d083e0098aba8413004c55c420780262b820ffc013154907de0098ab283e7004c57141e380262bd20eac013158d07260098acc838f004c54841c380262b120e0c013155106f60098a94835f004c55141ab80262ab20d1c0131555067e0098a8e832b004c579419180262a620c5c01315d105de00984a082bb004c56f413780262baa098c013153d04760098ae68037004c00d4109873a493c0fc40ff8c22079a072c98105e20c4a070c013093d001602c800481b71b7433b403b892600ea04ec72d013a) (ReplayFast.packedGroup 6 0x28bc64a88bd1ac204e2079cc990f3605741358551012e22fa061c15d028203440448c990f360bf44ca88b504661fd40ae814101a207d40f340b380e632643cd815d00be10745108a25035202cc64d80c3193a034c0a080d103ce2654070c1491419034e02f815d09fa09bc0008c95252e4e443608c5d116e064c44f84e3094e356464b84a903cd030e0598c9b00e6057402f841d04d6288430780af028213f41378001192a4a5c9c886c12ad612d462e88b7117218b43178193113e237427284e31a4201542e581e70956101a059c50100bf0194643815d00be00bc64e80b3015e0502059c05f02ba321c020802f004602cc03d808900420e9c0e940b380be0bdc5f1815d190e00bc64e879104d6532c634405f80ca05746438c9b1e7222e4314826b00be01cc17b8be301e20464063867111664b9400680351bf60a3416c82af03c9017e0ae8c9b1e7222e4314826b023603c402f8be281570574052c26b0a95025e0bb8065083a02240528c95031e1b840ae826b1932153c45b889f1442289404b83f909ca1dac36286c72b2212d42c086072a71025e0278be30c92043423c85e50156526414c80bb07c2025c26c40ab883a029464a815d04d632642a788b7113e20f40278c5d27b61c9c0be94b0814b13ec03240918ffe1f046c380ab1031013e64c8cef02b9009e013804f011b11e40bb404f808a04541218027273a30a2022c045004e0192022c2f9008a30840278b2906ce2cd420e80271852090c75f88b7116622d444f92e510f60244612903507f214a4046875f183e112406a861108e902360138c29011a090a048c0271852090c8218ef7051a0236a388bc8808b308402282f9009e2ca475f88b711e2090c131802718521e5461187ed184a099c20580271852090c3af8c1f08920354308896e80ef32ec2a7876b0ddd013e0708b95004e02cc614404585f2009c6148243183a013c0228b28809f17343ca804f11c623dcae88656809f1f6c3f88077046a3872022cc1f01c20be460e8027185217340228b950486034c1bd8fe0808b0aac1bd8044804f02440138c210926030a013c243004e02346164027809e009c0488b2905f23afc45992e5014a30b40c082f71826562c5e440a5848602360798c1f0486024459482630149009e0488b290486023417c879701ee307403d8027183d03de04682f9172a024459482430926308475f8c1f1172034cab3408d809e2e54048808c8187030c60e409181c22e540488c1d024e04ca048cc1f0122090c069947901e203da099c0e1172a090c2498c1f1842034c4b841278f2e1e4417c8115809e30b2088c535026503860708c1d0a020be43cb83010aa222d447388b7113e13f461286c11846000413789cb139e307c04f81cb252e061c60184e309ca12a425384ab184e3564616929f0e664d3c30686130c122762070c301048610740488551117218a407080c72812019407bc2f717910386070826f000201cc0e5819b083a074c0f083430a05038604883010486307c2a888b90c52045c06a8242818702441218b29284a22e43148c1f00ee02441218b2900f6009ca1288b70fd608d470e80c503c630b2013c243172a239401340b3a7ba090a048c2430f2e1e4417c802f185902365948243185a03449ee879128fa30a46f08c2109263072045c17f002a0e9400182f706e6030c36786d10d9a141434889f7028500be20e9361005e06a4045804f00061e840708671045d00be048808d009e19c400187a111fa13fc1058639016600bc0038eac8123022c0aa86690122013a070d1e102c206dc3cd81b4811b022c0aa8669009e02340da809182d6152c45a88b90fea18a4961408da7ba022e0aa808b05da0502045c1550cd24d840d5854b117218a4a048b8b00bf0bdc032404f80360554027805f26c22e5202fc1550cd2152c9b088b9048618a406892db099d013e00d8155002a0bfc1cf82f300be013c12281792b1d017e0e08b9d19de2e22027c0d127ba563c60b403b81220a52017c1111cd5006e2f287a10006006c37f86bd05fe04f400a83a30a020bcc106850109f60bc42a588b511721fd4314803b005e2c049618226807722e431488b50fea08a49618b9a805f1404178854b116e227c0bf8003031e138c253837b02f210dc269401b8a02000c00d817506f20c4c2a59361116a090c5948b9518061fd495981fb01a605f200dc50109f6000c3d081a7018a00340ba802f0eaa1c5400d402f8a6a006e1c98c72802b000c0068200800701c400a8065009e00ec37987a10d5e000c01785931cc2057c045840d03ee03dc12082bb092215ec92285a304be07cc370841d09f610dc741811506c9000e00a8177001a00ec0fb86ad0d5e1e84144859304be1c5c00d805f000602ec170940e80bf293402f401b80760054379801b00d30cec12e404f811a05fc00a804f0ef201a2027c03b011a05fc02f81f7001a4b1435686af0f421d6c00c91271b1e013c12f408b82ee005635686af0116097c01d815b011a0bfc00a83ef1bf629342c980bd0cda07dc0938db719a100ee04680e105fe00ec00a887281c30234a1b821104be164c0fb81f301c213fc741816281c3038410886af0de6057c2c9819d00e207dc35687a1081a0a9c00142118d5a1abc13f808b01c3110c070420d85463d746778a1a83ef1ab435781f70116)))) (q (q (ReplayFast.packedGroup 6 0x4c845c5404181aa2fac078826b1b56583a01cc0bd008204dc5f58883197100d605e82f70ce6000413780cf03a604d46fd80f50e7e363a019c1e506463aa2010c2ff0065006e17f801b00161e4c010831301124f0c42a88bb1d75008600d802105fe002c249805905ee37ec0318103019e4f840a040218926001a00dc021126e0084191849300b2185c00386710cda006c8114021892601640028021084a185c00386710cda2674244803500723ff400dc0d5003500e61bd82d5096e13c42dc40358ce2124c02c80070cda290a010c6170926001c02c867105ee19b4010899d087212244828f6f1afa208c52c83db0161008630b8493000e19b400d80d5126e3bf200dc6170926001c02c80050ce219b400d8f7b1e4a0c8c74a401ba72e22fc42b83c9116a239c23c82ff00361b84932804480370bfc24980070c2e368c9cb88bf10ae0f2411182f7041222d440e88b325ca016433884790cda062c020902f00360abc16881ab004237ec189828d05b61d9c9e3401b830a0c8c0f24019a4564d840fd802702d6041a004c03300120e941d782f70e2e068c00c805706f6124c336801b2baa2a1c226401b80120dec249866d250e1132004c443075e1d443d182f7074a1c5c2498dfb02da002401c801b0099002601982650a02071421b837b000a19b401a8edb001101361d787a3009a00ca01cc5890a7200e40f48422809b015413283af0ea20e941bd8493086e110c9c3871705ee00143368dfb006a14841cd804d173e03340544055875e1d441bd8493000a19b49438437270e00d61a489c51a263f6a019d361001500c613c813e802335dc51e809d092e244c374890e801328f404e8d1306e90016338866d0c9a008c6fd8035000a004400491cb1ee6407405e8937241e2674019806f0b8210642888ed309de036491a923b0ade07bc0e8853d2482429428781b3066e059a004c0110c9a00d400280231bf60024338803100ba3c2c02a89e680bb004400486710cda01240cb40118ce2008c336805d001200d43268005018e48ec02f80350ce219b41f79277222e15940089235099a026428d808480bf0ce421d899c80bb19c40048031004637ec33680c7084d00d621b8035001210bc02a403589260024338866d06724a1c338866d1491006e2a0801b05fe022a004c02300121074439867105fe002c17b8009006a017c044805d05f60da451f405d811210746fd80350cda040c03785c10832122436e81a5010a01ac039830d00ba0f6c0298a61036626e2039cd1507162922035c26506f6028c08081e480bf0bdc004805f00c718f433880350cda267478e80630002231424882c91db6096a031c37b1475017e33882f705fe002420e8dfb020601bc2e08419082a053436e95ed010a18f402f81bb0e2a0e9429c91e880bf19b411f8d148013018c6fd80350ce219b417b86730cc635fc039805f1f4e3fec4018009064e0ccc5248095071601ac7e740738cc619cc338866d241e44544018009064e0ccc524809507164644035c147010a0d34490405f85fe002c17b80631bf600d4338805f059a43d202fc02d0cda19c42c6828d0c9a0b341f3885b10be0b2c43388d521823b6c88285eb00be55bc30c87071a2a1e4c1c580850d7a0b7ca05820e80c737ec17b82ff017a002c16a837b00b2124c14680410ce6198c03580f90016124c01a867100c60dbc067808880d7053c6664063854a28ac2b084fd000209bc0438c7508a638f202ac64d00aa001401182f70ce219b449b899d00623b6c59840558ce2008c15682f70cda107449b8063006201547b9406389260a442fe92dd010a15cc03580cb001101562c6803100c6486c8e580551a1e48ec0e883aa80bf11c422e400b80be05740058493192209ac05588b90c524bf403988b325ca0bdc5f1804fa72a0a346fd400b809e002c02f850102ba32641358c9d0d3634dc040404f8016017c2808c9b013e32640ae80d3028202cc0688042801732643cd815d04d6154445f800b012e326a005d54d02ba017c64c826b009e2f8c06180f31936002cab584b5192218ac086840b0ebe01d414c9499182a371c6b4831102a616dc28c80130f5901d602f804f19320574135879b0aa222dc0f380f31936002cab58c91086e102c06181ed09c223c441c8089083a003462e88f91076063468181d702de52ec440870523f1002e044815d04d6030c08f80c501be0574044807900ea32643cd804f00be09ac51280c50016032408980770f42000c0d381750aa231ec0138c5d116e22fc184818d0ffe20e41a28347297604ec090407782ba002c06480c5011201e403a8c990f3609ac5108a2519363afc03b88b70b8e172c478808d192a04e40b985e31ade03dc303956a811b02342708c991936057402f826b018a01dc2e580891d7e22fc459800b0226032403c8075009e2f8c3cd841d14422894648840b022a52ec1188237031a06240488c5d0f5e131414c8437025a449208ac05f1922102c270815d0192022403c8075083a2884512843703ce05940ac87bd0f5e1314407812d2b6643ba005c0c502ba022403c8075009e2f8c64c879b00be10741358a21144a03cc64d899512e201dc11a80ed1922171c2e594bb01ee1384205843703ce05640058283098a219441d915918ba0a6489240f78112017c64d8ebf116e227c20e8a21144a) (ReplayFast.packedGroup 6 0x57cc050802f00160202050c1df04e614bc05180c701d501a6034805116be09cc0518cef021a2c8a04fc69f010e015445b88f1004a4a94026408f8d3e021c02a88b711e20094467804c810f07fcae988b511ce4994044405f8dc21e5c34f804f009a0d84685816e80ab09ac9c892fb003501360de804d273a2d12020c04100aa07fc34f879700ca152445a88b911ce237468e40558d3e09ac48588b711e2009402f80550099017e9ce805e80ab225c26e84a70dc2015202fc69f04d6242c45b889709ba129c47880250dc2010402a8b4480a30dac1e340418f2e1a7c3708549116e225c47884dd004a129c020805102fe0cac07c805500b7355459b40418dc21a7c01387970a9222dc44b84df09ba129c1f188f1004a010202ac507009f312460a4041801a0224004804102fe2c0c04784812b3501060628d5901d20224a1a800d0f1611a47ed8219164d009e0b594692c2622d43fa88b90c52010402782f3004d013e96181c70c6625440444041a5860192013d2c3032100961b0816e804302fc013805505e6016c01282f911060082012c027004a39843d4804f0d66021a013c09f014233bc01380c3162d009e012805f002a33bc17c80410c221c3c11d80268143009402f93610806009a04fc0410c22070a02fd2e30083017c9c8826b0f36505c020823b147d017e0e180418082009402f85e7013e031c172847b0c66084c17980b30609027e02f847b1eee18ac3188633116a0754109887b021a11d422480788003000493e405f8f3609ac9c896051b62035499f88b3116a505c3b386310c5e18b4a3c8843114a207443d823301da03bc93c847508ee0f5c2128585012e018c28a845f149621e43df805f061e2012031c3d700c6117c52588670f7e216c40284b307d1025e13e8281059d018e25c885b07d212c4257932480bf206c40882b72b660b3a020d39d0c1e4e5c23d88bf0c66215c10983c901410096031802503e201049ee85e6808301040e180bf073e01041228025052e018a020c06327ba009603180bf05e6016c02a80f103da025c13080af281201043e8839f004a017a031c09f00aa02fc0318d5500820e7402f87090896008204fc0bf0182027c0e08d550bcd027e060879b013e02fc05e8d5505e62f4c31980f10e6230f205ec0bf01822e841cf8b93013e05e49f880bc81834e7406040c385e602fa060c09f0c1e02fc0e0839d048a1c249be409f817e09ac02a81c11aaa0e742f3809f05e6084a05ec2f3171102861798026813f2364122406f85d201ba047c37b138900fe0b48b2703cd005e0a1803f0bdd000606480bd00d600040978ded00121214a4c80170a0213f4047809f0032030a04fc7450d01023e0008ded017a01ac0648009090a52641489427063a028200bc0c9017a00040048ded00d61214a4c829105aa509c00b84b7063a26b436c80a0802f0314064800d14c1000606480c1000207640ed808f1c7e032a000c017018202f40649427019a027c28084fd02220004137929704421d443a58ec5060617440a140cd8192032e06283de8183032400680b3148102f605e8019019502f61d1817b0f4a09cc00689a30b7e02f4060850b043e06543c540cb801a0e8ca10861502f61e94139896b01820892064c8af00264c6a061c003039a141a050c0a1017a050c05fd361004d02f600683a30f4a05ec4d1857a8167080c06240b1a14a445492080e3246902ae12b86de814b183c032409981fe0242034c01b02ca0242002c00500d1025e00280fc812b00149764091800a06d2046c0050251022e0028150810f00140824085800a0d6203fc005069d01ee002833a80f300141924077800a0c5a03ac00503f901ce00282c480df0014325406b800a099a032c00504a9018e0028b9c80bf001460b405d800a2d3202dc005179d01660028b1e80af00145c24055800a0722027c005166501360028b40808b00145884041800a314a01cc00512c100d60028962805f00145ad4023800a0192010c0051871006e0028b868033001403286910e861d4400c818306f61d443a6884d1fe100663a8874d017e0c447f84017800a120c0bb400b800a01fc5af4009800a05da003c25108b24462002c005000e22fc42b9488800f40fc002c005000e0bfc00b8ca305ee2f9410380f100160354b0787d125ca00240c08c7d05620b743b1947880130bfc0058007000a081c06a82f717ca03c44398017194651e43cb80091941005e17f800705ee00145f2820701e2002c06a827b28f5001600c87d105fe002c003887300360014189809f002d006e31488b90149006617f800b000e21cc1da80050626008c2808017031622ccae9400585fe001404f8017116615443cb85010315005e17b82ff04124b94027400585fe064417b82ff041203ec31b86630ce6001475f88b325ca21f4ac582dd1b3e506c11182af023a112496493df00b6283a002c2f705fe082407d841d000a19342a988cd0f6249ac41788b325ca21f4ac593951b3e4f9ca0d8223023a4b0450384490e420eda004c0090029001e9b080210036124c02c867105ee198c17f866d000e00e4019802f026e005c0c086690356035c00c401789260afc15e856b02e2005c0dc80ba805f09ac249805905fe0bdc00d802126c2001c020802f01aa152c45c86292812045c08c8be900f608cc3cb8b19006a)) (q (ReplayFast.packedGroup 6 0x4de40858563009600c4523895c8023125c48983df1492005c371802b0139001e0028de705721242001c0070022000c27c800d06f635f400987dc802301ac1738010800f001c00c8015003a000c72e957b1b1a34c200ec33100410066035800700e20a9c50b8011810a001403c4007800e002c00a806b05c205140058219001a52a2003c2a70552001400c806b010a01ec14e82e106f607b410b821d096e00440a580270ede24dc00680110c0616849eb876903ce02645938e631ede02c400e80071089006617980190526122c00a8291005100769038f5b241e421c1a092128033005400883cb079a000c179801901460d2c3c785d0803335f4102801500220f2c2658003016a07ac15483cd067e001400c877b259614aa00cc0150022132c00181b10ba2552c150834d01520a7c44985a08023050c01040058012004400682a7109a00141bd8a3d08f2005c2408912802f01c40068033092e29242d486e310de1ec43e688cd01060dd49c4858d005a00842ea836d1d2d001600285f90b76120c037400580320a9c0088071000a01ec17380671aaa0f3400b87791b1e1b4c35a4017803a0014120801100320a9c038807b079a095c1ce80ad05ce019c6aa824f06ae039a002c019054e00444268025017212dc00b807f000a1de43b787390a161c841d3400580e20014017874504be0baa017c25701521bcc49f40178032009425b82d505e60f3400b877906a2363a00bc019079a02e400e850b0152148c0088d55002d009600e800d109a00da00ec01900221d4401e930880330a9c0088071001a213452c8ff114c202e4958837b008e014c0d980010472231400e826f26820a140cc802500323cdc04a8085000a097c05580a8804b00347f88a6100260dea00bc00d05220dec024801500063974010801301ca08b403a4011802e2134006802f054e125c1548a3d00d6285c03f8077010a027452480111fe2008404d8147297e009401a89130072108c59a40398f420d0c03e806c806b00847f8835309c206b421183af0f422d0a017c00d109a0aa45248011147a02747f883cd054e0bcc24b80210136051c24781250bf201bc039847912261b8c015d2830a11009651e8ff10042123c04d401185520a9c006884d149202741ba8a3d066e491406e802506460042012d245109a109c04e8033052a00ec15a401781720a449588ded002e0094023802900fe00840a18321137a1a9a014c3cd004f00842478142804b02e495880470015005e05c92b1008e35f40054013802e004c10e8021002a000c1488e5d0037006c1948333219d006e82e83272065005e009821d1aaa008449b80150006050c9658769002e224c03a8006802f24dc009821d002a000c010814325961da41028d5504e60a4444980ad03ce4a842b98e1e8027355400a8d8d00250056010822b06ee52946c68d55014e051c35a924a8007000c1ce837a80070dec17981dd03f21dbc1cc8d710ee204246c68003002a02dc0d083190042345c0148965002d00561bd81dd03f21dbc1cc82f31ae215cc084809306f60bcc0ee81f90ede0e646b88d8d0006345c00540138d6a002e4bc802080071e941cf8717001a0cbc3ab40018112000c012801b00160114011841d0002004c00a40018002024406a800b008a00e401a80570f2e010c07094788017024406280f9005e0e8c00a800b00ad004e001800126c200bc012801b01aa0e7c02e81cf0026317a012c001000609ac06a936128f600bc009c0f105e60162001c00101aa000430883dd0026000c03580251aaa2c8a012d39d0001004e00486110026008c205875f08920004aba93908027004c9b082f316ad004e00080230026226c2ba4013800210743088c2b04d61e6c9c8835d267e51e4b0288b5046a03b407792790ed618bc316881d10f6025c23b84750b0a018c224806109cd000e30880028017002c01040038002035400093b10046002400083dd15fe253c20e847904d61e6c9c8835d267e5814a3c88b7116a1dac317862d046a03b40779279113e21ec23b84750b0a1124031875f07f2102c2738b0e80030034000819f00ca0a8c0bf808906f63b1a000c01305e6009c00987a9004a000c00081f90119000e013802500ca1e6c0108131005607fc0628003002a1e840d383a3043606440ba9243080206f2015c0a50262008401586a104b100ae38380650f360e02013c02700410096010802503fe0554013c1af00160962012c02511c222ec7bb8064804b004c032890905e6071a009d3610321002e3708507004e1a7c37080130016067c0229391116e22cc478887d004a2c0c36e81a5182a0fe428688772a7e2c2a005c0130dc200ac02092a50016031407c804d0d86016a026c0c50fbd0106027831f063a1b540a585708057002c0628013001a1b84a43835f01f2342402787df0d862cda009c00b005601040098943290d0106005802b018a010434f92cb1aaa013402880f9065901460289391116e23c401292a5166d013606280f9005d00ae0058041004e1a7c0cf80452722014445b88e511e2009458186dd00564b2c952402b8f4a1c5c0548cef0056048a005c0270d3e021c02a88b51172239c46e800b162a3474022400b80121b8434f804100be021c02a88b711e20094026850d013e4b2c0d288bf10ae09ac0ab87970816023c0ef808900d2) (q (ReplayFast.packedGroup 3 0xb1a005c003001a002423c80050ebe0aa41538011000e008c0008383011601ac1e6823d071610449528021073e004c005878105de34a400f93d91b2235d421b801b007d002e248824d1a2e4de2000c0050ebe01ac0058001092202ec124824126f245f499483cf0ac61ea421f4001800a1d7c003800b04da000c68c82a7002606fc035877304fe0f3c2cf8277000206cc010817f138a1df40a0400b800600143af8d1905523454009800700d6002c09f86e9002a12443b9877b0bf634a41e78de9001e09dc678401593e61bac01082c3066a3e72009c007000a1d7c03580031aaa14bc084839d03f2051c6c687730922) (ReplayFast.packedGroup 2 0x461a44000842f004500060068003000a002423c875f00d60aa41538011000e004c000808b079a0e2c11e839f0706104401092a50016043c00792a5004610dc2a084d10516036a007c021000604ac0118783086e1504268828b19aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34975 : (runProg 6 (evenMask 217) (s34975,get4 s34975 0) p34975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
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
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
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
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h44 h46 h48 h82 h84 h86 h88 h90 h92 h102 h104 h106 h108 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,Z7006,(R u1 Z3 1)⟩,⟨Z703,Z4462,Z7747,Z703⟩,⟨Z1782,(R Z5509 u90 90),Z1782,Z1782⟩,⟨(R u113 Z2745 113),(R Z6306 u30 30),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3683,Z7131,(R Z164 u20 20)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4700,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),(R Z5663 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2932 49),Z6536,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3875,(R Z7264 u82 82),(R u79 Z334 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4907 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 Z2288 108),Z5970,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3124,(R Z6731 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4156 u102 102),(R Z7601 u46 46),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1471 u30 30),Z5042,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2542 49),Z6136,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),(R Z6889 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,Z7036,(R u65 Z29 65)⟩,⟨Z719,(R Z4517 u102 102),Z7806,Z719⟩,⟨Z1822,(R Z5534 u90 90),Z1822,Z1822⟩,⟨(R Z2801 u86 86),(R Z6406 u30 30),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z189,Z3722,(R Z7168 u46 46),Z189⟩,⟨(R u84 Z952 84),Z4748,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5730,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2984,Z6580,Z2984,Z2984⟩⟩,⟨⟨(R u88 Z382 88),(R Z3994 u90 90),(R Z7333 u92 92),(R u88 Z382 88)⟩,⟨(R Z1285 u90 90),Z4964,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2330,Z6020,Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R (R Z6760 u46 46) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4326,(R (R Z7642 u30 30) u92 92),(R u79 Z555 79)⟩,⟨Z1536,(R Z5114 u90 90),Z1536,Z1536⟩,⟨(R Z2593 u82 82),(R Z6174 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3291 127),(R Z6908 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,(R Z7064 u46 46),(R u65 Z62 65)⟩,⟨(R u79 Z744 79),(R Z4553 u102 102),Z7852,(R u79 Z744 79)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5565 u90 90),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u127 Z2846 127),(R (R Z6450 u30 30) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,(R Z7199 u82 82),(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),(R Z4814 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2108,(R Z5773 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3024 63),Z6628,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4030,(R Z7424 u92 92),(R u1 Z426 1)⟩,⟨Z1344,Z4988,Z1344,Z1344⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6058 u30 30),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3214,(R Z6820 u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u108 Z600 108),Z4368,(R Z7675 u92 92),(R u108 Z600 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5165 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z6218 u46 46) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,(R Z6942 u46 46),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,Z7105,(R u65 Z116 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4628,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1911,(R Z5601 u106 106),Z1911,Z1911⟩,⟨(R u88 Z2892 88),(R Z6494 u30 30),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z295 u102 102),Z3831,(R (R Z7237 u82 82) u92 92),(R Z295 u102 102)⟩,⟨(R u88 Z1156 88),Z4851,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2189,Z5837,Z2189,Z2189⟩,⟨Z3071,Z6706,Z3071,Z3071⟩⟩,⟨⟨Z471,Z4109,Z7477,Z471⟩,⟨Z1398,(R Z5012 u102 102),Z1398,Z1398⟩,⟨(R u113 Z2525 113),Z6100,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3232 63),Z6854,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4400 u90 90),(R Z7710 u30 30),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5454,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2688 84),Z6254,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3417,(R Z6979 u92 92),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R Z7012 u46 46),(R u1 Z15 1)⟩,⟨Z707,Z4476,(R Z7763 u46 46),Z707⟩,⟨Z1789,(R (R Z5514 u90 90) u106 106),Z1789,Z1789⟩,⟨Z2761,Z6316,Z2761,Z2761⟩⟩,⟨⟨Z172,Z3697,Z7136,Z172⟩,⟨(R u113 (R u65 Z857 65) 113),Z4726,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2010 104),(R Z5710 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2947 113),Z6548,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R Z7271 u82 82),(R u79 Z343 79)⟩,⟨Z1236,(R Z4912 u102 102),Z1236,Z1236⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z5988 u30 30),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R u63 Z3128 63),Z6738,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4168,Z7620,(R u15 Z513 15)⟩,⟨Z1481,(R Z5088 u90 90),Z1481,Z1481⟩,⟨(R u49 Z2546 49),Z6148,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3261 127),Z6893,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R (R Z7041 u82 82) u92 92),(R u65 Z34 65)⟩,⟨Z723,Z4522,(R Z7814 u46 46),Z723⟩,⟨(R u108 Z1846 108),(R Z5539 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6416,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z206 1),Z3737,Z7172,(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4754 u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2084,(R Z5735 u106 106),Z2084,Z2084⟩,⟨Z2990,Z6592,Z2990,Z2990⟩⟩,⟨⟨(R u88 Z391 88),Z4002,Z7361,(R u88 Z391 88)⟩,⟨Z1291,(R Z4968 u90 90),Z1291,Z1291⟩,⟨Z2341,Z6028,Z2341,Z2341⟩,⟨(R Z3198 u46 46),Z6764,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z565,Z4340,(R (R Z7648 u46 46) u92 92),Z565⟩,⟨(R Z1549 u90 90),Z5125,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2597 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),(R Z6915 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R Z7070 u92 92),(R u65 Z68 65)⟩,⟨(R u79 Z748 79),Z4588,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z5572 u90 90),Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z6458 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u22 Z250 22),Z3773,(R Z7217 u82 82),(R u22 Z250 22)⟩,⟨(R u22 Z1083 22),(R (R Z4819 u90 90) u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2131 u106 106),Z5788,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3036 63),Z6666,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4044,(R Z7434 u30 30),(R u65 Z441 65)⟩,⟨Z1366,(R Z4993 u102 102),Z1366,Z1366⟩,⟨(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48),Z6066,(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48),(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48)⟩,⟨Z3218,(R Z6827 u92 92),Z3218,Z3218⟩⟩,⟨⟨(R u108 Z609 108),(R Z4376 u90 90),(R (R Z7684 u46 46) u92 92),(R u108 Z609 108)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5420 u90 90),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2655,(R Z6225 u82 82),Z2655,Z2655⟩,⟨Z3352,(R Z6960 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R Z7112 u92 92),(R u65 Z127 65)⟩,⟨(R u15 Z766 15),Z4644,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1922 u102 102),Z5606,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 Z2899 104),(R Z6504 u30 30),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3848,(R (R Z7245 u30 30) u82 82),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1162 88),Z4857,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2217 108),Z5882,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3086,Z6713,Z3086,Z3086⟩⟩,⟨⟨Z477,Z4120,Z7486,Z477⟩,⟨Z1406,(R Z5024 u102 102),Z1406,Z1406⟩,⟨(R u113 Z2529 113),Z6108,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3240 63),Z6872,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4412 u90 90),(R (R Z7727 u30 30) u46 46),(R u79 Z660 79)⟩,⟨Z1736,Z5462,Z1736,Z1736⟩,⟨Z2700,Z6264,Z2700,Z2700⟩,⟨Z3433,(R Z6984 u30 30),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z7024,(R u65 Z21 65)⟩,⟨Z711,(R Z4488 u106 106),Z7767,Z711⟩,⟨Z1809,(R Z5520 u90 90),Z1809,Z1809⟩,⟨(R u22 Z2769 22),Z6338,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z178,Z3704,Z7146,Z178⟩,⟨Z935,Z4736,Z935,Z935⟩,⟨Z2029,(R Z5717 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z6560,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,Z3886,(R (R Z7288 u46 46) u82 82),Z353⟩,⟨Z1256,Z4918,Z1256,Z1256⟩,⟨Z2312,Z5996,Z2312,Z2312⟩,⟨(R u127 Z3151 127),Z6747,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4184,Z7630,(R u15 Z525 15)⟩,⟨Z1493,(R Z5102 u90 90),Z1493,Z1493⟩,⟨(R u49 Z2550 49),Z6160,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6899,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3561,(R Z7045 u82 82),(R u1 Z38 1)⟩,⟨(R u15 Z731 15),Z4532,(R Z7838 u46 46),(R u15 Z731 15)⟩,⟨(R u104 Z1851 104),(R (R Z5544 u90 90) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2814 63),(R Z6434 u46 46),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R Z7187 u82 82),(R u1 Z213 1)⟩,⟨(R u22 Z1025 22),(R Z4759 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2090,Z5742,Z2090,Z2090⟩,⟨(R Z3012 u106 106),Z6600,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4012,(R Z7411 u92 92),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1298,(R Z4973 u90 90),Z1298,Z1298⟩,⟨Z2345,(R Z6036 u82 82),Z2345,Z2345⟩,⟨(R (R Z3202 u30 30) u46 46),Z6784,(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨Z577,Z4348,(R Z7654 u92 92),Z577⟩,⟨Z1553,(R Z5141 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2621 113),(R Z6194 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3318,(R Z6921 u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,Z7081,(R u1 Z90 1)⟩,⟨(R u79 Z752 79),(R Z4600 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1879,(R Z5584 u90 90),Z1879,Z1879⟩,⟨Z2870,(R (R Z6478 u46 46) u92 92),Z2870,Z2870⟩⟩,⟨⟨(R u22 Z261 22),Z3799,(R Z7224 u82 82),(R u22 Z261 22)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z4825 u90 90),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2144,(R (R Z5797 u102 102) u106 106),Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R Z6690 u46 46),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4052,(R Z7443 u30 30),(R u65 Z450 65)⟩,⟨Z1387,(R Z5003 u102 102),Z1387,Z1387⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6080,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨Z3222,(R Z6836 u30 30),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z622 15),(R Z4380 u90 90),(R Z7689 u30 30),(R u15 Z622 15)⟩,⟨Z1659,(R Z5429 u90 90),Z1659,Z1659⟩,⟨(R Z2669 u20 20),(R Z6232 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3392,Z6969,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z139,Z3661,(R Z7118 u30 30),Z139⟩,⟨(R u79 Z786 79),(R Z4656 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1934,(R Z5623 u102 102),Z1934,Z1934⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6520 u30 30) u46 46),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R Z7249 u82 82),(R u15 Z308 15)⟩,⟨Z1181,(R (R Z4869 u102 102) u106 106),Z1181,Z1181⟩,⟨(R u108 Z2224 108),Z5942,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3099,(R Z6720 u30 30),Z3099,Z3099⟩⟩,⟨⟨Z483,(R Z4136 u90 90),(R Z7577 u92 92),Z483⟩,⟨(R Z1415 u20 20),(R Z5029 u106 106),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2533 113),Z6120,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3249 127),(R Z6880 u46 46),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z682,Z4426,(R Z7731 u30 30),Z682⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5474 u102 102) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2727 113),(R Z6280 u46 46),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3439,(R Z6990 u30 30),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R Z7032 u46 46),(R u65 Z25 65)⟩,⟨Z715,Z4508,(R Z7793 u46 46),Z715⟩,⟨Z1815,(R Z5530 u90 90),Z1815,Z1815⟩,⟨Z2774,Z6346,Z2774,Z2774⟩⟩,⟨⟨(R u84 Z184 84),Z3713,(R Z7159 u46 46),(R u84 Z184 84)⟩,⟨(R u84 Z948 84),Z4740,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2075 104),(R Z5722 u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2972,Z6568,Z2972,Z2972⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3978,(R Z7292 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1273,Z4955,Z1273,Z1273⟩,⟨Z2326,Z6008,Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R (R Z6753 u30 30) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4318,(R (R Z7635 u30 30) u92 92),(R u79 Z544 79)⟩,⟨Z1497,(R (R Z5108 u90 90) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2570 113),Z6166,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3271 63),(R Z6904 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z7052 u82 82),(R u1 Z42 1)⟩,⟨(R u15 Z738 15),Z4544,Z7842,(R u15 Z738 15)⟩,⟨(R u104 Z1856 104),(R (R Z5556 u90 90) u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2834 127),Z6442,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R Z7192 u82 82),(R u65 Z227 65)⟩,⟨Z1063,Z4802,Z1063,Z1063⟩,⟨Z2102,Z5752,Z2102,Z2102⟩,⟨(R (R Z3016 u90 90) u106 106),Z6618,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z406,Z4020,(R Z7419 u46 46),Z406⟩,⟨Z1308,Z4981,Z1308,Z1308⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6050,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3210,Z6812,Z3210,Z3210⟩⟩,⟨⟨(R Z588 u44 44),Z4360,(R Z7659 u92 92),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5154,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6202 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,(R Z6934 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,Z7098,(R u1 Z101 1)⟩,⟨Z758,(R Z4616 u102 102),Z758,Z758⟩,⟨Z1887,(R Z5591 u106 106),Z1887,Z1887⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6486 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z269,Z3826,(R (R Z7228 u82 82) u92 92),Z269⟩,⟨(R Z1150 u24 24),Z4838,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5816 u102 102),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u127 Z3061 127),(R Z6698 u46 46),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z463,Z4076,Z7451,Z463⟩,⟨(R Z1392 u92 92),Z5007,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2516 49),Z6092,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3226,(R Z6844 u46 46),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z645 79),(R Z4392 u90 90),(R Z7702 u30 30),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u20 20),(R Z6246 u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3397,(R Z6973 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z152,Z3670,(R Z7125 u30 30),Z152⟩,⟨(R u79 Z792 79),(R Z4672 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z5652,Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R Z6528 u30 30),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3866,(R Z7256 u82 82),(R u15 Z318 15)⟩,⟨(R u88 Z1216 88),(R Z4887 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2241,(R Z5962 u82 82),Z2241,Z2241⟩,⟨(R u108 Z3109 108),(R Z6727 u46 46),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z496,Z4146,Z7595,Z496⟩,⟨Z1447,(R Z5036 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R Z6128 u30 30),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),(R Z6884 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4440,Z7739,(R (R Z695 u30 30) u46 46)⟩,⟨Z1765,(R Z5491 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z6292,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3455,(R Z6997 u46 46),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3464,Z7007,(R u1 Z9 1)⟩,⟨Z704,Z4468,(R Z7755 u46 46),Z704⟩,⟨Z1783,(R Z5510 u90 90),Z1783,Z1783⟩,⟨Z2750,Z6310,Z2750,Z2750⟩⟩,⟨⟨(R Z165 u20 20),Z3684,(R Z7133 u46 46),(R Z165 u20 20)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4704,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2006 104),Z5669,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2940 113),Z6538,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3876,(R (R Z7268 u46 46) u82 82),(R u79 Z335 79)⟩,⟨(R u88 Z1228 88),Z4908,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),Z5972,(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨(R u63 Z3125 63),Z6735,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4158,Z7604,(R (R Z510 u90 90) u106 106)⟩,⟨Z1478,Z5050,Z1478,Z1478⟩,⟨(R u49 Z2543 49),Z6138,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3258 127),(R Z6890 u30 30),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R Z7037 u82 82),(R u65 Z30 65)⟩,⟨Z720,(R Z4518 u102 102),Z7807,Z720⟩,⟨Z1828,(R (R Z5535 u90 90) u106 106),Z1828,Z1828⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6408 u30 30),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z194,Z3724,(R Z7169 u46 46),Z194⟩,⟨(R u84 Z953 84),Z4749,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R u104 Z2081 104) u112 112),Z5731,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z2986,(R Z6586 u46 46),Z2986,Z2986⟩⟩,⟨⟨(R u104 Z386 104),(R Z3996 u90 90),(R Z7341 u92 92),(R u104 Z386 104)⟩,⟨(R Z1286 u90 90),Z4965,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2338,Z6022,Z2338,Z2338⟩,⟨Z3175,(R Z6761 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),Z4328,(R Z7643 u92 92),(R u79 Z556 79)⟩,⟨Z1542,Z5116,Z1542,Z1542⟩,⟨Z2594,(R Z6176 u82 82),Z2594,Z2594⟩,⟨(R u127 Z3292 127),(R Z6909 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7066,(R u65 Z63 65)⟩,⟨(R u79 Z745 79),(R Z4561 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z5567 u90 90) u106 106),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u127 Z2847 127),(R (R Z6452 u30 30) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R Z7201 u82 82),(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),(R Z4815 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2109,Z5776,Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R Z6658 u46 46),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4032,(R (R Z7430 u46 46) u92 92),(R u65 Z434 65)⟩,⟨Z1356,Z4989,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6060 u30 30),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,(R Z6823 u92 92),Z3215,Z3215⟩⟩,⟨⟨Z602,(R Z4370 u90 90),(R Z7677 u92 92),Z602⟩,⟨Z1606,(R Z5173 u106 106),Z1606,Z1606⟩,⟨Z2645,(R (R Z6220 u46 46) u82 82),Z2645,Z2645⟩,⟨Z3335,Z6943,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z7106,(R u65 Z117 65)⟩,⟨(R u15 Z763 15),Z4632,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1918 u102 102),Z5602,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6496 u30 30),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3832,(R (R Z7238 u30 30) u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1158 88),(R Z4852 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5838 u106 106),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3073,Z6708,Z3073,Z3073⟩⟩,⟨⟨Z472,Z4111,(R Z7483 u46 46),Z472⟩,⟨Z1400,Z5018,Z1400,Z1400⟩,⟨(R u113 Z2526 113),(R Z6102 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),Z6855,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4401 u90 90),(R (R Z7719 u30 30) u46 46),(R u79 Z657 79)⟩,⟨Z1712,(R Z5455 u102 102),Z1712,Z1712⟩,⟨(R u84 Z2691 84),Z6256,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3418,(R Z6980 u92 92),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7013,(R u1 Z18 1)⟩,⟨Z708,(R Z4478 u102 102),(R Z7764 u46 46),Z708⟩,⟨Z1796,(R Z5515 u90 90),Z1796,Z1796⟩,⟨(R u22 Z2762 22),Z6326,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u84 Z173 84),Z3699,(R Z7141 u46 46),(R u84 Z173 84)⟩,⟨(R Z888 u20 20),Z4728,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z2013 104),Z5714,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2952 113),(R Z6554 u46 46),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R (R Z7279 u46 46) u82 82),(R u79 Z344 79)⟩,⟨Z1239,Z4913,Z1239,Z1239⟩,⟨(R (R u108 Z2293 108) u112 112),Z5990,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R u63 Z3136 63),Z6742,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4172,Z7622,(R u15 Z517 15)⟩,⟨Z1482,Z5091,Z1482,Z1482⟩,⟨(R u49 Z2547 49),(R Z6154 u46 46),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3263 127),Z6895,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z35,Z3555,(R (R Z7042 u30 30) u82 82),Z35⟩,⟨(R u15 Z726 15),Z4524,Z7815,(R u15 Z726 15)⟩,⟨Z1847,(R Z5540 u90 90),Z1847,Z1847⟩,⟨Z2806,Z6418,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z207 1),Z3738,(R Z7173 u82 82),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4756,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2086,(R Z5736 u106 106),Z2086,Z2086⟩,⟨Z2991,Z6594,Z2991,Z2991⟩⟩,⟨⟨(R u104 Z392 104),Z4004,Z7368,(R u104 Z392 104)⟩,⟨Z1292,(R Z4969 u90 90),Z1292,Z1292⟩,⟨Z2342,Z6030,Z2342,Z2342⟩,⟨(R Z3199 u30 30),Z6780,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z567,(R Z4342 u106 106),(R Z7649 u92 92),Z567⟩,⟨(R Z1550 u86 86),(R Z5131 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2598 49),(R (R Z6188 u82 82) u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),(R Z6916 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R Z7071 u30 30),(R u65 Z70 65)⟩,⟨(R u79 Z749 79),(R Z4592 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1873,(R Z5575 u90 90),Z1873,Z1873⟩,⟨Z2855,(R Z6460 u92 92),Z2855,Z2855⟩⟩,⟨⟨Z251,Z3774,(R Z7218 u82 82),Z251⟩,⟨(R u22 Z1086 22),(R Z4820 u90 90),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2133 u106 106),(R (R Z5789 u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),Z6668,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4046,(R (R Z7440 u30 30) u46 46),(R u65 Z446 65)⟩,⟨Z1381,(R Z4995 u106 106),Z1381,Z1381⟩,⟨(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48),Z6068,(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48),(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48)⟩,⟨Z3219,(R Z6828 u92 92),Z3219,Z3219⟩⟩,⟨⟨(R Z612 u92 92),(R Z4377 u90 90),(R Z7685 u92 92),(R Z612 u92 92)⟩,⟨(R u88 Z1646 88),(R (R Z5422 u90 90) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2658,(R Z6226 u82 82),Z2658,Z2658⟩,⟨Z3357,Z6961,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R (R Z7114 u46 46) u92 92),(R u65 Z128 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4648,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1923,Z5607,Z1923,Z1923⟩,⟨(R u88 Z2900 88),(R Z6510 u30 30),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z300,Z3849,(R (R Z7246 u30 30) u82 82),Z300⟩,⟨Z1167,Z4858,Z1167,Z1167⟩,⟨(R u108 Z2218 108),Z5890,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3092 u44 44),(R Z6714 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z478,Z4130,Z7488,Z478⟩,⟨Z1407,(R Z5026 u102 102),Z1407,Z1407⟩,⟨(R u113 Z2530 113),Z6110,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3241 63),Z6873,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,(R Z4418 u90 90),(R (R Z7728 u30 30) u46 46),Z669⟩,⟨Z1737,Z5463,Z1737,Z1737⟩,⟨(R u49 Z2706 49),Z6270,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3434,(R Z6986 u30 30),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7025,(R u65 Z22 65)⟩,⟨Z712,Z4496,Z7768,Z712⟩,⟨Z1812,(R Z5521 u90 90),Z1812,Z1812⟩,⟨Z2770,Z6340,Z2770,Z2770⟩⟩,⟨⟨(R u84 Z179 84),Z3706,(R Z7148 u46 46),(R u84 Z179 84)⟩,⟨(R Z939 u20 20),(R Z4737 u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z2062 104),(R (R Z5718 u102 102) u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2958 113),Z6562,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z354,Z3895,(R (R Z7289 u46 46) u82 82),Z354⟩,⟨Z1257,Z4919,Z1257,Z1257⟩,⟨Z2313,Z5998,Z2313,Z2313⟩,⟨(R u127 Z3152 127),(R Z6749 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4188,Z7631,(R u15 Z531 15)⟩,⟨Z1494,(R Z5103 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2551 49),Z6161,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3268 63),Z6900,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R (R Z7049 u46 46) u82 82),(R u1 Z39 1)⟩,⟨(R u15 Z732 15),Z4534,(R Z7839 u46 46),(R u15 Z732 15)⟩,⟨(R u108 Z1852 108),(R Z5548 u90 90),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 Z2815 63),(R Z6436 u46 46),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R Z7189 u82 82),(R u65 Z221 65)⟩,⟨Z1037,(R Z4761 u106 106),Z1037,Z1037⟩,⟨Z2093,Z5744,Z2093,Z2093⟩,⟨(R Z3013 u90 90),Z6608,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4014 u102 102),(R Z7412 u30 30),(R u104 Z397 104)⟩,⟨Z1302,(R Z4976 u90 90),Z1302,Z1302⟩,⟨Z2347,Z6040,Z2347,Z2347⟩,⟨(R (R Z3203 u30 30) u46 46),Z6790,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z579,Z4350,(R (R Z7656 u46 46) u92 92),Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5145,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6196 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3319,Z6923,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R Z7095 u92 92),(R u1 Z91 1)⟩,⟨(R u79 Z753 79),(R Z4604 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1880,(R Z5585 u90 90),Z1880,Z1880⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6480 u46 46) u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3800,(R Z7225 u82 82),Z262⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z4827,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2145,(R (R Z5799 u102 102) u106 106),Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R Z6692 u46 46),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4062,Z7444,(R u65 Z452 65)⟩,⟨(R Z1388 u92 92),Z5004,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2509 49),(R Z6086 u46 46),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3223,(R Z6837 u30 30),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z630 15),(R Z4384 u90 90),(R (R Z7693 u30 30) u46 46),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5430 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u20 20),Z6236,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3393,Z6970,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z141,Z3665,(R Z7119 u30 30),Z141⟩,⟨(R u79 Z787 79),(R Z4662 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1943,Z5630,Z1943,Z1943⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6522 u30 30),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R (R Z7253 u46 46) u82 82),(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4873 u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u108 Z2225 108),Z5954,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3100 108),Z6721,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z484,Z4140,(R (R Z7584 u30 30) u46 46),Z484⟩,⟨(R Z1416 u20 20),Z5030,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2534 113),(R Z6122 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3250 127),Z6881,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4430,(R Z7732 u30 30),(R Z692 u30 30)⟩,⟨(R Z1761 u102 102),(R Z5479 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2731 113),Z6282,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3451,(R Z6991 u30 30),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,(R Z7033 u46 46),(R u65 Z26 65)⟩,⟨Z716,Z4512,Z7794,Z716⟩,⟨Z1817,(R Z5531 u90 90),Z1817,Z1817⟩,⟨Z2781,Z6348,Z2781,Z2781⟩⟩,⟨⟨Z185,Z3716,Z7160,Z185⟩,⟨(R u84 Z949 84),(R Z4742 u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5723 u102 102),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z2977,Z6570,Z2977,Z2977⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3980,Z7297,(R (R Z378 u24 24) u40 40)⟩,⟨Z1274,(R Z4957 u102 102),Z1274,Z1274⟩,⟨Z2327,(R Z6014 u46 46),Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R Z6754 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4320,(R (R (R Z7639 u30 30) u46 46) u92 92),(R u79 Z545 79)⟩,⟨Z1499,(R Z5109 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2572 113),Z6168,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z6905 u82 82) u92 92),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R Z7057 u30 30),(R u1 Z43 1)⟩,⟨(R (R u15 Z741 15) u47 47),Z4546,(R Z7849 u46 46),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 Z1857 104),(R (R Z5557 u90 90) u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2837 127),Z6444,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R Z7193 u82 82),(R u65 Z232 65)⟩,⟨Z1065,(R Z4804 u102 102),Z1065,Z1065⟩,⟨Z2104,(R (R Z5754 u102 102) u106 106),Z2104,Z2104⟩,⟨(R (R Z3017 u90 90) u106 106),Z6620,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4022 u106 106),Z7421,(R u1 Z411 1)⟩,⟨(R Z1314 u30 30),(R Z4982 u102 102),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6052,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3211,(R Z6814 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R Z590 u44 44),Z4362,(R (R Z7663 u46 46) u92 92),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5158 u102 102) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6204 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,(R Z6935 u30 30),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,Z7101,(R u1 Z103 1)⟩,⟨(R u15 Z759 15),(R Z4620 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1894,Z5598,Z1894,Z1894⟩,⟨Z2886,(R Z6488 u92 92),Z2886,Z2886⟩⟩,⟨⟨Z275,Z3827,(R (R (R Z7234 u46 46) u82 82) u92 92),Z275⟩,⟨(R Z1151 u24 24),(R Z4842 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5817 u106 106),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u127 Z3062 127),(R Z6700 u46 46),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z465,Z4078,Z7458,Z465⟩,⟨Z1393,Z5009,Z1393,Z1393⟩,⟨(R u49 Z2517 49),Z6094,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3227,Z6846,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4393 u90 90) u106 106),(R Z7703 u30 30),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5441,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,(R Z6248 u92 92),Z2678,Z2678⟩,⟨Z3399,(R Z6974 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,Z3672,(R Z7126 u30 30),Z159⟩,⟨(R Z810 u112 112),Z4676,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1990,(R Z5654 u102 102),Z1990,Z1990⟩,⟨(R u49 Z2927 49),(R Z6530 u30 30),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3868,(R (R Z7261 u46 46) u82 82),(R u15 Z320 15)⟩,⟨(R u88 Z1218 88),(R Z4888 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2276 108),(R Z5964 u82 82),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u108 Z3111 108),Z6728,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z506 u90 90),Z4148,Z7596,(R Z506 u90 90)⟩,⟨Z1464,(R Z5037 u106 106),Z1464,Z1464⟩,⟨(R u113 Z2538 113),Z6130,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3254 127),Z6885,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4444 u106 106),Z7740,(R (R Z696 u30 30) u46 46)⟩,⟨Z1770,(R Z5492 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2739 113),Z6298,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3456,Z6998,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3465,Z7008,(R u1 Z10 1)⟩,⟨Z705,Z4470,Z7756,Z705⟩,⟨Z1785,(R Z5511 u90 90),Z1785,Z1785⟩,⟨Z2753,Z6312,Z2753,Z2753⟩⟩,⟨⟨(R Z166 u20 20),Z3686,Z7134,(R Z166 u20 20)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4708,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2007 104),(R Z5692 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2943 113),Z6540,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R Z7269 u82 82),(R u79 Z340 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4910,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u108 (R Z2290 u106 106) 108) u112 112),(R Z5982 u92 92),(R (R u108 (R Z2290 u106 106) 108) u112 112),(R (R u108 (R Z2290 u106 106) 108) u112 112)⟩,⟨(R u63 Z3126 63),(R Z6736 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4160,Z7606,(R (R Z511 u90 90) u106 106)⟩,⟨Z1479,Z5054,Z1479,Z1479⟩,⟨(R u49 Z2544 49),Z6140,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3259 127),Z6891,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,(R Z7038 u82 82),(R u65 Z31 65)⟩,⟨Z721,(R Z4519 u102 102),(R Z7812 u46 46),Z721⟩,⟨Z1834,(R Z5536 u90 90),Z1834,Z1834⟩,⟨(R (R Z2803 u86 86) u102 102),Z6410,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,Z7170,(R u1 Z200 1)⟩,⟨Z969,Z4750,Z969,Z969⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z5732 u106 106),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨Z2987,(R Z6588 u46 46),Z2987,Z2987⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3998,Z7353,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1287,(R Z4966 u90 90),Z1287,Z1287⟩,⟨Z2339,Z6024,Z2339,Z2339⟩,⟨Z3177,(R Z6762 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),Z4332,(R Z7644 u92 92),(R u79 Z557 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5118 u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2595 49),(R Z6182 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3294 127),(R (R Z6913 u46 46) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,Z7067,(R u65 Z65 65)⟩,⟨(R u79 Z746 79),Z4580,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1863 104),(R (R Z5569 u90 90) u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2849 127),(R Z6454 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,Z3769,(R (R Z7215 u82 82) u92 92),Z244⟩,⟨Z1075,(R (R Z4817 u90 90) u102 102),Z1075,Z1075⟩,⟨Z2122,Z5786,Z2122,Z2122⟩,⟨(R u63 Z3030 63),(R Z6660 u46 46),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4038,(R Z7432 u92 92),(R u65 Z437 65)⟩,⟨Z1362,Z4990,Z1362,Z1362⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6062,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3216,(R (R Z6825 u46 46) u92 92),Z3216,Z3216⟩⟩,⟨⟨(R u108 Z604 108),(R Z4372 u90 90),(R (R Z7682 u46 46) u92 92),(R u108 Z604 108)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5175 u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2647,(R Z6222 u82 82),Z2647,Z2647⟩,⟨Z3341,Z6945,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R (R Z7107 u30 30) u92 92),(R u65 Z118 65)⟩,⟨(R u15 Z764 15),Z4638,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1919 u102 102),Z5603,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2897 104),(R Z6498 u30 30),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3842,(R (R Z7242 u30 30) u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1159 88),Z4853,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z5851 u106 106),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3080,Z6710,Z3080,Z3080⟩⟩,⟨⟨Z475,Z4112,(R Z7484 u46 46),Z475⟩,⟨Z1401,(R (R Z5022 u102 102) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2527 113),(R Z6104 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),Z6861,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4404 u90 90),(R Z7720 u30 30),(R u79 Z658 79)⟩,⟨Z1723,Z5456,Z1723,Z1723⟩,⟨(R u84 Z2693 84),Z6258,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3420,(R Z6981 u92 92),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z7015,(R u65 Z19 65)⟩,⟨Z709,(R Z4480 u102 102),(R Z7765 u46 46),Z709⟩,⟨Z1797,(R Z5518 u90 90),Z1797,Z1797⟩,⟨Z2767,(R Z6334 u46 46),Z2767,Z2767⟩⟩,⟨⟨(R u84 Z175 84),Z3701,Z7143,(R u84 Z175 84)⟩,⟨Z917,Z4732,Z917,Z917⟩,⟨Z2015,Z5715,Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R Z6556 u46 46),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R Z7281 u82 82),(R u79 Z346 79)⟩,⟨Z1248,(R Z4914 u106 106),Z1248,Z1248⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u112 112),Z5992,(R (R u108 (R Z2294 u106 106) 108) u112 112),(R (R u108 (R Z2294 u106 106) 108) u112 112)⟩,⟨(R u63 Z3137 63),(R Z6744 u46 46),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4178,(R Z7627 u46 46),(R u15 Z518 15)⟩,⟨Z1490,(R Z5093 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2548 49),(R Z6156 u46 46),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3265 63),(R Z6897 u46 46),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R Z7043 u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z727 15),(R Z4526 u106 106),Z7817,(R u15 Z727 15)⟩,⟨Z1848,(R Z5541 u90 90),Z1848,Z1848⟩,⟨(R u63 Z2808 63),Z6420,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3739,(R Z7175 u82 82),(R u1 Z211 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4757,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2087,(R Z5737 u106 106),Z2087,Z2087⟩,⟨Z2992,Z6596,Z2992,Z2992⟩⟩,⟨⟨(R u88 Z393 88),Z4006,Z7386,(R u88 Z393 88)⟩,⟨Z1296,(R (R Z4970 u90 90) u102 102),Z1296,Z1296⟩,⟨Z2343,Z6032,Z2343,Z2343⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z6782 u30 30),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨Z568,(R Z4344 u106 106),(R Z7650 u92 92),Z568⟩,⟨(R (R Z1551 u86 86) u90 90),Z5138,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2608 49),(R (R Z6190 u30 30) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R Z3316 u112 112),Z6917,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3614,Z7079,(R Z87 u82 82)⟩,⟨(R u79 Z750 79),(R (R Z4593 u102 102) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1874,(R Z5576 u90 90),Z1874,Z1874⟩,⟨Z2859,(R Z6470 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z256,Z3793,(R Z7219 u82 82),Z256⟩,⟨(R u22 Z1095 22),(R Z4823 u90 90),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2134 u106 106),(R Z5794 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3045 127),Z6670,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4048,(R Z7441 u30 30),(R u65 Z447 65)⟩,⟨Z1382,Z4999,Z1382,Z1382⟩,⟨(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48),Z6070,(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48),(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48)⟩,⟨Z3220,(R Z6829 u30 30),Z3220,Z3220⟩⟩,⟨⟨Z618,(R Z4378 u90 90),(R Z7687 u92 92),Z618⟩,⟨(R u88 Z1647 88),(R (R Z5424 u90 90) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2664,(R Z6228 u82 82),Z2664,Z2664⟩,⟨Z3359,(R Z6967 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R Z7116 u92 92),(R u65 Z129 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4652 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1930,Z5614,Z1930,Z1930⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6512 u30 30),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z302 15),Z3854,(R (R Z7247 u30 30) u82 82),(R u15 Z302 15)⟩,⟨Z1168,(R Z4859 u102 102),Z1168,Z1168⟩,⟨(R u108 Z2219 108),Z5918,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3094 u44 44),Z6716,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z480,Z4132,(R (R Z7567 u30 30) u92 92),Z480⟩,⟨Z1410,(R Z5027 u102 102),Z1410,Z1410⟩,⟨(R u113 Z2531 113),Z6112,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6878 u46 46),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z671,(R Z4420 u90 90),(R (R Z7729 u30 30) u46 46),Z671⟩,⟨Z1754,(R Z5464 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2707 49),Z6272,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3436,(R (R Z6988 u30 30) u46 46),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z7026,(R u65 Z23 65)⟩,⟨Z713,Z4502,(R Z7783 u46 46),Z713⟩,⟨Z1813,(R (R Z5525 u90 90) u106 106),Z1813,Z1813⟩,⟨(R u22 Z2771 22),Z6342,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u84 Z181 84),Z3708,Z7150,(R u84 Z181 84)⟩,⟨(R Z940 u20 20),Z4738,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2063 104),(R Z5719 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2965,Z6564,Z2965,Z2965⟩⟩,⟨⟨(R Z375 u40 40),Z3902,(R Z7290 u82 82),(R Z375 u40 40)⟩,⟨Z1259,Z4920,Z1259,Z1259⟩,⟨(R (R Z2318 u46 46) u47 47),Z6000,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u127 Z3153 127),(R Z6751 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4314 u90 90),Z7632,(R u79 Z539 79)⟩,⟨Z1495,(R Z5104 u90 90),Z1495,Z1495⟩,⟨(R u113 Z2568 113),Z6162,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3269 63),(R Z6901 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z7050 u82 82),(R u1 Z40 1)⟩,⟨(R u15 Z735 15),Z4536,Z7840,(R u15 Z735 15)⟩,⟨(R u108 Z1853 108),(R Z5550 u90 90),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u63 Z2820 63),Z6438,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,(R (R Z7190 u82 82) u92 92),(R u65 Z225 65)⟩,⟨Z1038,Z4766,Z1038,Z1038⟩,⟨Z2095,Z5750,Z2095,Z2095⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6614 u46 46),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4016 u102 102),Z7413,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1303,(R Z4977 u90 90),Z1303,Z1303⟩,⟨Z2384,Z6042,Z2384,Z2384⟩,⟨Z3208,Z6791,Z3208,Z3208⟩⟩,⟨⟨Z582,Z4352,(R Z7657 u92 92),Z582⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5146,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6198 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3320,Z6930,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R Z7096 u30 30),(R u1 Z92 1)⟩,⟨(R u79 Z754 79),(R Z4610 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1885,(R Z5586 u90 90),Z1885,Z1885⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6482 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u22 Z263 22),Z3813,(R Z7226 u82 82),(R u22 Z263 22)⟩,⟨Z1129,(R Z4831 u106 106),Z1129,Z1129⟩,⟨Z2146,(R (R Z5800 u102 102) u106 106),Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R Z6694 u46 46),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,Z4064,(R Z7449 u46 46),Z455⟩,⟨(R Z1389 u92 92),(R Z5005 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2514 49),(R Z6088 u46 46),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3224,Z6840,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4386 u90 90) u102 102),(R Z7694 u30 30),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u20 20),Z6242,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3394,(R (R Z6971 u30 30) u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z146,Z3666,(R Z7120 u30 30),Z146⟩,⟨(R u79 Z789 79),(R Z4664 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5636 u106 106),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2912,(R Z6524 u30 30),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z314 15),Z3863,(R Z7254 u82 82),(R u15 Z314 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4874 u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2231,Z5956,Z2231,Z2231⟩,⟨(R u108 Z3105 108),Z6722,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z485,Z4142,(R Z7587 u30 30),Z485⟩,⟨(R Z1418 u20 20),Z5034,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2535 113),(R Z6124 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3251 127),Z6882,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4432,Z7733,(R Z693 u46 46)⟩,⟨(R Z1762 u106 106),Z5482,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2732 113),Z6288,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3452,Z6992,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,Z7034,(R u65 Z27 65)⟩,⟨Z717,Z4514,Z7795,Z717⟩,⟨Z1818,(R Z5532 u90 90),Z1818,Z1818⟩,⟨Z2790,(R Z6402 u92 92),Z2790,Z2790⟩⟩,⟨⟨(R u84 Z186 84),Z3718,Z7161,(R u84 Z186 84)⟩,⟨(R u84 Z950 84),(R Z4744 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z5724 u102 102),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z2978,Z6572,Z2978,Z2978⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3990,Z7298,(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1282 u90 90),(R Z4959 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2328,(R Z6016 u46 46),Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R Z6755 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4322,(R (R Z7640 u30 30) u92 92),(R u79 Z550 79)⟩,⟨Z1529,(R Z5112 u90 90),Z1529,Z1529⟩,⟨(R u113 Z2573 113),(R Z6170 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3273 63),(R (R Z6906 u30 30) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,Z7058,(R u1 Z44 1)⟩,⟨(R u79 Z742 79),Z4550,(R Z7850 u46 46),(R u79 Z742 79)⟩,⟨(R u108 Z1858 108),(R (R Z5558 u90 90) u102 102),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u127 Z2840 127),Z6446,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R Z7196 u82 82),(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),(R Z4806 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2105,(R Z5758 u102 102),Z2105,Z2105⟩,⟨Z3018,Z6622,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),(R Z4024 u106 106),Z7422,(R u1 Z414 1)⟩,⟨Z1341,Z4983,Z1341,Z1341⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6054 u92 92),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3212,Z6817,Z3212,Z3212⟩⟩,⟨⟨Z593,Z4364,(R Z7665 u92 92),Z593⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5162 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6210 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,Z6936,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R Z7103 u46 46),(R u1 Z104 1)⟩,⟨(R u15 Z760 15),(R Z4621 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1896,(R Z5599 u102 102),Z1896,Z1896⟩,⟨(R u104 Z2888 104),(R Z6490 u92 92),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z284,Z3829,(R (R Z7235 u82 82) u92 92),Z284⟩,⟨(R Z1153 u24 24),Z4849,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5818 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 Z3063 127),Z6702,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z466,(R Z4086 u102 102),Z7459,Z466⟩,⟨Z1395,Z5010,Z1395,Z1395⟩,⟨(R u49 Z2518 49),Z6096,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3228,Z6847,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4394 u90 90) u106 106),(R (R Z7708 u30 30) u46 46),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5446,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2682 84),(R Z6250 u30 30),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3412,(R Z6976 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3680,(R Z7127 u30 30),(R Z162 u20 20)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4684,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5655,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u49 Z2929 49),(R Z6532 u30 30),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3873,(R Z7262 u82 82),(R u79 Z328 79)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4903,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u108 Z2277 108),Z5966,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u108 Z3114 108),Z6729,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z507 u106 106),Z4152,Z7597,(R Z507 u106 106)⟩,⟨(R Z1468 u30 30),(R Z5039 u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2540 113),Z6132,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),Z6886,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4452,Z7742,(R (R Z697 u30 30) u46 46)⟩,⟨Z1773,(R Z5493 u106 106),Z1773,Z1773⟩,⟨(R u113 Z2743 113),(R Z6302 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3458,Z6999,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3467,Z7010,(R u1 Z12 1)⟩,⟨Z706,Z4472,Z7757,Z706⟩,⟨Z1788,(R (R Z5512 u90 90) u102 102),Z1788,Z1788⟩,⟨(R u22 Z2757 22),Z6314,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R Z167 u20 20),Z3688,Z7135,(R Z167 u20 20)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4724,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2009 104),(R Z5708 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2946 113),Z6546,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R Z7270 u82 82),(R u79 Z341 79)⟩,⟨Z1235,Z4911,Z1235,Z1235⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),(R Z5984 u92 92),(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R u63 Z3127 63),(R Z6737 u30 30),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,(R Z4164 u106 106),Z7609,Z512⟩,⟨Z1480,Z5055,Z1480,Z1480⟩,⟨(R u49 Z2545 49),Z6146,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3260 127),Z6892,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R Z7040 u82 82),(R u65 Z32 65)⟩,⟨Z722,(R Z4520 u102 102),(R Z7813 u46 46),Z722⟩,⟨(R u104 Z1845 104),(R Z5537 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6412,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3735,Z7171,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4753,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2083,(R Z5733 u106 106),Z2083,Z2083⟩,⟨Z2989,Z6590,Z2989,Z2989⟩⟩,⟨⟨Z390,Z4000,Z7356,Z390⟩,⟨Z1290,(R Z4967 u90 90),Z1290,Z1290⟩,⟨Z2340,Z6026,Z2340,Z2340⟩,⟨Z3182,(R Z6763 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z562,(R Z4336 u102 102),(R Z7646 u92 92),Z562⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5120 u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2596 49),(R Z6184 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3295 127),(R Z6914 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,Z7069,(R u65 Z66 65)⟩,⟨(R u79 Z747 79),Z4584,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 Z1864 108),(R (R Z5571 u90 90) u106 106),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 Z2850 127),(R Z6456 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z3771,(R (R Z7216 u30 30) u82 82),Z247⟩,⟨(R u22 Z1082 22),(R Z4818 u90 90),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2130 u106 106),Z5787,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3035 63),Z6664,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4040,(R Z7433 u92 92),(R u65 Z440 65)⟩,⟨Z1364,Z4991,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6064,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3217,(R Z6826 u92 92),Z3217,Z3217⟩⟩,⟨⟨(R u108 Z606 108),(R Z4374 u90 90),(R (R Z7683 u46 46) u92 92),(R u108 Z606 108)⟩,⟨(R Z1629 u30 30),(R Z5418 u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2652,(R Z6224 u82 82),Z2652,Z2652⟩,⟨Z3351,(R Z6959 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R Z7108 u92 92),(R u65 Z126 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4640,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1920 u102 102),Z5605,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2898 88),(R Z6500 u30 30),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3847,(R (R (R Z7244 u30 30) u46 46) u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1161 88),Z4854,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2215 u47 47),(R Z5852 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3082,Z6712,Z3082,Z3082⟩⟩,⟨⟨Z476,Z4114,(R Z7485 u46 46),Z476⟩,⟨Z1404,(R Z5023 u102 102),Z1404,Z1404⟩,⟨(R u113 Z2528 113),Z6106,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),(R Z6870 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4410 u90 90),(R Z7722 u30 30),(R u79 Z659 79)⟩,⟨Z1735,(R Z5457 u106 106),Z1735,Z1735⟩,⟨Z2694,Z6260,Z2694,Z2694⟩,⟨Z3432,(R Z6982 u30 30),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7023 u46 46),(R u65 Z20 65)⟩,⟨Z710,Z4484,Z7766,Z710⟩,⟨Z1808,(R Z5519 u90 90),Z1808,Z1808⟩,⟨(R u22 Z2768 22),(R Z6336 u46 46),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u84 Z177 84),Z3703,Z7144,(R u84 Z177 84)⟩,⟨Z934,Z4733,Z934,Z934⟩,⟨Z2016,Z5716,Z2016,Z2016⟩,⟨(R u113 Z2955 113),Z6558,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,Z3885,(R (R Z7287 u46 46) u82 82),Z349⟩,⟨Z1254,Z4915,Z1254,Z1254⟩,⟨Z2295,Z5994,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z6746,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4180,(R Z7629 u46 46),(R u15 Z519 15)⟩,⟨Z1491,(R Z5095 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2549 49),Z6158,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3266 63),Z6898,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R Z7044 u82 82),(R u1 Z37 1)⟩,⟨(R u15 Z728 15),(R Z4528 u106 106),(R Z7837 u46 46),(R u15 Z728 15)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5542 u90 90) u102 102),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u63 Z2811 63),Z6428,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3741,(R Z7186 u82 82),(R u1 Z212 1)⟩,⟨Z1023,Z4758,Z1023,Z1023⟩,⟨Z2089,Z5740,Z2089,Z2089⟩,⟨Z3002,Z6598,Z3002,Z3002⟩⟩,⟨⟨(R u104 Z394 104),Z4008,Z7387,(R u104 Z394 104)⟩,⟨Z1297,(R (R Z4972 u90 90) u106 106),Z1297,Z1297⟩,⟨Z2344,(R Z6034 u82 82),Z2344,Z2344⟩,⟨(R (R Z3201 u30 30) u46 46),Z6783,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨Z573,Z4346,(R Z7651 u92 92),Z573⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5139 u102 102),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2610 49),(R (R Z6192 u30 30) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3317,(R Z6920 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z7080,Z88⟩,⟨(R u79 Z751 79),(R (R Z4596 u102 102) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1875,(R Z5580 u90 90),Z1875,Z1875⟩,⟨Z2860,(R Z6472 u92 92),Z2860,Z2860⟩⟩,⟨⟨Z260,Z3794,(R (R Z7223 u46 46) u82 82),Z260⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z4824 u90 90),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2135,(R (R Z5796 u102 102) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z6672,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4049,(R Z7442 u30 30),(R u65 Z449 65)⟩,⟨Z1383,Z5002,Z1383,Z1383⟩,⟨(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),Z6078,(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48)⟩,⟨Z3221,(R Z6830 u30 30),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z621 15),(R Z4379 u90 90),(R Z7688 u30 30),(R u15 Z621 15)⟩,⟨(R Z1655 u92 92),(R Z5428 u90 90),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2668,(R Z6230 u82 82),Z2668,Z2668⟩,⟨Z3380,Z6968,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R Z7117 u92 92),(R u65 Z130 65)⟩,⟨(R u79 Z785 79),(R Z4653 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1931,Z5615,Z1931,Z1931⟩,⟨(R u88 Z2903 88),(R (R Z6518 u30 30) u46 46),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3858,(R Z7248 u82 82),(R u15 Z305 15)⟩,⟨Z1171,Z4865,Z1171,Z1171⟩,⟨(R u108 Z2223 108),(R Z5938 u46 46),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3096 u44 44),(R Z6719 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z481,(R Z4134 u90 90),(R Z7576 u92 92),Z481⟩,⟨Z1413,(R Z5028 u102 102),Z1413,Z1413⟩,⟨(R u113 Z2532 113),Z6118,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3248 127),(R Z6879 u46 46),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z676,Z4424,(R Z7730 u30 30),Z676⟩,⟨(R (R Z1759 u102 102) u106 106),Z5470,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2719 49),(R Z6278 u46 46),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3437,(R Z6989 u30 30),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R Z7031 u46 46),(R u65 Z24 65)⟩,⟨Z714,Z4504,(R Z7791 u46 46),Z714⟩,⟨Z1814,(R Z5529 u90 90),Z1814,Z1814⟩,⟨(R u22 Z2773 22),Z6344,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u84 Z183 84),Z3710,Z7151,(R u84 Z183 84)⟩,⟨(R Z941 u20 20),Z4739,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2066 104),(R Z5720 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2969,Z6566,Z2969,Z2969⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3976,(R Z7291 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1260,(R Z4952 u90 90),Z1260,Z1260⟩,⟨(R (R Z2319 u46 46) u47 47),Z6006,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u127 Z3154 127),(R (R Z6752 u82 82) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4316 u90 90),(R (R Z7633 u30 30) u92 92),(R u79 Z543 79)⟩,⟨Z1496,(R (R Z5106 u90 90) u102 102),Z1496,Z1496⟩,⟨(R u113 Z2569 113),Z6164,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6902 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R Z7051 u82 82),(R u1 Z41 1)⟩,⟨(R u15 Z736 15),Z4542,Z7841,(R u15 Z736 15)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R (R Z5552 u90 90) u102 102) u106 106),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u63 Z2826 63),Z6440,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R (R Z7191 u30 30) u82 82),(R u65 Z226 65)⟩,⟨Z1049,(R Z4799 u90 90),Z1049,Z1049⟩,⟨Z2096,Z5751,Z2096,Z2096⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6616 u46 46),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4018,Z7414,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1304,Z4980,Z1304,Z1304⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6044,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3209,Z6810,Z3209,Z3209⟩⟩,⟨⟨(R Z587 u44 44),Z4358,(R Z7658 u92 92),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5148 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6200 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3321,Z6933,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,Z7097,(R u1 Z100 1)⟩,⟨(R u79 Z757 79),(R Z4612 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1886,Z5587,Z1886,Z1886⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6484 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u22 Z267 22),Z3823,(R (R (R Z7227 u30 30) u82 82) u92 92),(R u22 Z267 22)⟩,⟨Z1142,Z4836,Z1142,Z1142⟩,⟨Z2156,(R (R Z5801 u102 102) u106 106),Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R Z6696 u46 46),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,Z4070,Z7450,Z459⟩,⟨(R Z1390 u92 92),Z5006,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2515 49),Z6090,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3225,Z6842,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4388 u90 90) u102 102),(R Z7695 u30 30),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5435,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u20 20),Z6244,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3395,(R Z6972 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z150,Z3668,(R (R Z7124 u30 30) u46 46),Z150⟩,⟨(R u79 Z790 79),(R Z4668 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5650,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u49 Z2920 49),(R Z6526 u30 30),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3864,(R Z7255 u82 82),(R u15 Z315 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4886 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2235,Z5960,Z2235,Z2235⟩,⟨Z3108,Z6723,Z3108,Z3108⟩⟩,⟨⟨Z486,Z4144,(R Z7593 u46 46),Z486⟩,⟨(R Z1420 u20 20),Z5035,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2536 113),(R Z6126 u30 30),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3252 127),Z6883,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4436 u102 102),(R Z7737 u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5483,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2733 113),Z6290,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3454,Z6995,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,Z7035,(R u65 Z28 65)⟩,⟨Z718,Z4516,(R Z7804 u46 46),Z718⟩,⟨Z1821,(R (R Z5533 u90 90) u102 102),Z1821,Z1821⟩,⟨(R Z2800 u102 102),(R Z6404 u92 92),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u84 Z187 84),Z3719,(R Z7167 u46 46),(R u84 Z187 84)⟩,⟨(R u84 Z951 84),Z4746,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5725 u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2981,Z6578,Z2981,Z2981⟩⟩,⟨⟨Z380,Z3992,Z7305,Z380⟩,⟨(R Z1283 u90 90),Z4963,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2329,Z6018,Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R Z6756 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4324,(R (R Z7641 u30 30) u92 92),(R u79 Z551 79)⟩,⟨Z1530,(R Z5113 u90 90),Z1530,Z1530⟩,⟨(R u113 Z2575 113),(R Z6172 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6907 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,Z7062,(R u1 Z45 1)⟩,⟨(R u79 Z743 79),Z4552,(R Z7851 u46 46),(R u79 Z743 79)⟩,⟨(R u108 Z1859 108),(R (R Z5559 u90 90) u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u127 Z2841 127),Z6448,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,(R (R Z7198 u46 46) u82 82),(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),(R Z4813 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2107,(R Z5772 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3019 63),Z6626,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4028,(R (R Z7423 u30 30) u92 92),(R u1 Z415 1)⟩,⟨Z1343,(R Z4984 u106 106),Z1343,Z1343⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6056 u92 92),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3213,(R Z6819 u92 92),Z3213,Z3213⟩⟩,⟨⟨(R u108 Z595 108),Z4366,(R (R Z7674 u46 46) u92 92),(R u108 Z595 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5163 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6212 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,Z6937,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,Z7104,(R u65 Z115 65)⟩,⟨(R u15 Z761 15),(R Z4624 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1897,Z5600,Z1897,Z1897⟩,⟨(R u88 Z2889 88),(R Z6492 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z294 u86 86),Z3830,(R (R Z7236 u82 82) u92 92),(R Z294 u86 86)⟩,⟨(R Z1154 u24 24),(R Z4850 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5820 u106 106),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3068,Z6704,Z3068,Z3068⟩⟩,⟨⟨Z469,(R Z4088 u102 102),(R Z7475 u46 46),Z469⟩,⟨Z1397,Z5011,Z1397,Z1397⟩,⟨(R u49 Z2524 49),Z6098,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3229,(R Z6852 u46 46),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4396 u90 90) u106 106),(R Z7709 u30 30),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5447 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,(R Z6252 u30 30),Z2684,Z2684⟩,⟨Z3413,(R (R Z6978 u46 46) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z163,Z3682,Z7129,Z163⟩,⟨(R u49 (R u1 Z827 1) 49),Z4692,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5656 u106 106),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u49 Z2930 49),Z6534,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3874,(R Z7263 u82 82),(R u79 Z331 79)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4906,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u108 Z2278 108),Z5968,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3119 u92 92),Z6730,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4154 u102 102),Z7599,(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1470 u30 30),(R Z5041 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2541,Z6134,Z2541,Z2541⟩,⟨(R u127 Z3256 127),Z6888,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,Z4460,(R Z7744 u46 46),Z702⟩,⟨Z1774,Z5508,Z1774,Z1774⟩,⟨(R u113 Z2744 113),(R Z6304 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3460,Z7000,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34975 ok34975)
