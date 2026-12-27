import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s21439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067235512366) (lf 57349) (lf 57349)) (node (lf 33538661720085) (lf 105014500835364) (lf 33538661720085) (lf 33538661720085)) (node (lf 942183) (lf 127550328487972) (lf 942183) (lf 942183)) (lf 3326217)) (node (node (lf 13624270987) (lf 1134992876326158364) (lf 13624270987) (lf 13624270987)) (node (lf 35738221977629) (lf 1044940128856637490) (lf 35738221977629) (lf 35738221977629)) (node (lf 1117024664621465828) (lf 828760193877082162) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195219)) (node (node (lf 10537361547) (lf 7600959373956556062766) (lf 10537361547) (lf 10537361547)) (node (lf 981897982089117834) (lf 14966161496) (lf 981897982089117834) (lf 981897982089117834)) (lf 136905641320629) (lf 123156241842192)) (node (node (lf 100617059360903) (lf 105012487553032) (lf 100617059360903) (lf 100617059360903)) (node (lf 1549291054346977352) (lf 74774038937608) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 16846119099) (lf 1008926176385433690))) (node (node (node (lf 1597575) (lf 109963377180726) (lf 1597575) (lf 1597575)) (node (lf 31339772796967) (lf 122609640030244) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876069) (lf 101162317971492) (lf 1876069) (lf 1876069)) (lf 3473695)) (node (node (lf 13892706439) (lf 981870486714056732) (lf 13892706439) (lf 13892706439)) (node (lf 11806492703664705568800) (lf 12818513980) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211051) (lf 101160975827000) (lf 7584211051) (lf 7584211051)) (lf 3440993)) (node (node (lf 121506572230805) (lf 9298059832039456702516) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893165199) (lf 6567707497755597504520) (lf 13893165199) (lf 13893165199)) (lf 8121147479) (lf 13422362659)) (node (node (lf 57727112224777) (lf 891817738707189768) (lf 57727112224777) (lf 57727112224777)) (node (lf 9224371956933029675210) (lf 828743699055018004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105000128732) (lf 15033171984))) (node (node (node (lf 1105927) (lf 16107044928) (lf 1105927) (lf 1105927)) (node (lf 9076653868811560468630) (lf 860288695038050342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986798631) (lf 115454627168292) (lf 7986798631) (lf 7986798631)) (lf 3227955)) (node (node (lf 14161207443) (lf 900815587817930792) (lf 14161207443) (lf 14161207443)) (node (lf 118210990497927) (lf 122608834936902) (lf 118210990497927) (lf 118210990497927)) (node (lf 1657395039200723052) (lf 990893080339775544) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3285391)) (node (node (lf 1269911) (lf 1117002666804314176) (lf 1269911) (lf 1269911)) (node (lf 1522279352254488594) (lf 74774038741000) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 66528305946681) (lf 1135014318951071772)) (node (node (lf 1466419) (lf 1098983321566609416) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861148) (lf 828743699323617300) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2023663) (lf 109955995140112))) (node (node (node (lf 22541129293831) (lf 138552827412566) (lf 22541129293831) (lf 22541129293831)) (node (lf 16644513974) (lf 108864469516330) (lf 16644513974) (lf 16644513974)) (node (lf 62129453998121) (lf 8560118003799113007142) (lf 62129453998121) (lf 62129453998121)) (lf 3195205)) (node (node (lf 12147925125) (lf 113254932676648) (lf 12147925125) (lf 12147925125)) (node (lf 57729259986953) (lf 115461539430482) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443662515) (lf 1098999263142838332) (lf 16443662515) (lf 16443662515)) (lf 3219847)) (node (node (lf 15100813469) (lf 9298167929425630068808) (lf 15100813469) (lf 15100813469)) (node (lf 48934106587207) (lf 9002812823478508863496) (lf 48934106587207) (lf 48934106587207)) (lf 1153058410315284664) (lf 1008908582051905594)) (node (node (lf 33538930286643) (lf 1004411578487455764) (lf 33538930286643) (lf 33538930286643)) (node (lf 778319) (lf 990873289130475540) (lf 778319) (lf 778319)) (lf 17249050865) (lf 117658213859356)))) (node (node (node (node (lf 90119) (lf 136351119769646) (lf 90119) (lf 90119)) (node (lf 93091568025198314593337364) (lf 122607492284452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990885) (lf 97862440861732) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 1171471) (lf 810733699129049116) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 122607895019576) (lf 1564735) (lf 1564735)) (node (lf 1117024664621449416) (lf 990889780730888242) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3408215)) (node (node (lf 14698111123) (lf 819754092523339828) (lf 14698111123) (lf 14698111123)) (node (lf 893003) (lf 120953527591004) (lf 893003) (lf 893003)) (lf 139104933028069) (lf 1335336)) (node (node (lf 1035927981531652258) (lf 747672311309844488) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1794139) (lf 891787500258377736) (lf 1794139) (lf 1794139)) (lf 68727329235005) (lf 1135030264486920288))) (node (node (node (lf 1597587) (lf 138550679928886) (lf 1597587) (lf 1597587)) (node (lf 101717107957911) (lf 120959097602084) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047258149) (lf 115454224334884) (lf 7047258149) (lf 7047258149)) (lf 3227941)) (node (node (lf 149535729000462) (lf 1134992876326354972) (lf 149535729000462) (lf 149535729000462)) (node (lf 178127595175940) (lf 7248535612) (lf 178127595175940) (lf 178127595175940)) (node (lf 7449731119) (lf 1098979471933276216) (lf 7449731119) (lf 7449731119)) (lf 3539297)) (node (node (lf 14832378013) (lf 9298140896832749518900) (lf 14832378013) (lf 14832378013)) (node (lf 16175079631) (lf 9002677715489687502856) (lf 16175079631) (lf 16175079631)) (lf 16712130791) (lf 14362894422)) (node (node (lf 10920940896786378424328) (lf 909801897895477256) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 9224371956382669815962) (lf 1044916484390027284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1007679) (lf 837755296490422288))) (node (node (node (lf 4765048839) (lf 117661166649416) (lf 4765048839) (lf 4765048839)) (node (lf 66524279136309) (lf 1004413778718703654) (lf 66524279136309) (lf 66524279136309)) (node (lf 15638257863) (lf 7248478244) (lf 15638257863) (lf 15638257863)) (lf 3408183)) (node (node (lf 7748434236364146507923) (lf 837768490630152232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127007486173319) (lf 111063492919370) (lf 127007486173319) (lf 127007486173319)) (node (lf 1974511) (lf 1044943972181000252) (lf 1974511) (lf 1974511)) (lf 3506545)) (node (node (lf 1237135) (lf 1117005965339246656) (lf 1237135) (lf 1237135)) (node (lf 16309248211) (lf 747672308961034248) (lf 16309248211) (lf 16309248211)) (lf 113643749955258445950943288) (lf 119857706909736)) (node (node (lf 92487031319405306755432466) (lf 81370236092436) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980353243) (lf 8117396136133673811988) (lf 16980353243) (lf 16980353243)) (lf 9445859000902036996286) (lf 131948912050192))) (node (node (node (lf 9740205152082650513412) (lf 131956428636256) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 67623924949035) (lf 860288695843356722) (lf 67623924949035) (lf 67623924949035)) (node (lf 108807456308923179341512744) (lf 91266713354278) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162439)) (node (node (lf 12282159251) (lf 136347495432232) (lf 12282159251) (lf 12282159251)) (node (lf 57730333745161) (lf 1044950575089516626) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846315699) (lf 108858899628102) (lf 16846315699) (lf 16846315699)) (lf 3473789)) (node (node (lf 352291) (lf 8265123247394833252438) (lf 352291) (lf 352291)) (node (lf 135804116164807) (lf 7748461248061741924360) (lf 135804116164807) (lf 135804116164807)) (lf 2056315) (lf 113260637044800)) (node (node (lf 33538661834789) (lf 945837291984273428) (lf 33538661834789) (lf 33538661834789)) (node (lf 1827023) (lf 801731996492808228) (lf 1827023) (lf 1827023)) (lf 17248952545) (lf 11677319208)))) (node (node (node (node (lf 1106053) (lf 109963242962996) (lf 1106053) (lf 1106053)) (node (lf 134702591025301) (lf 14965768228) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990887) (lf 1098976173398310948) (lf 1990887) (lf 1990887)) (lf 3277077)) (node (node (lf 5301739535) (lf 8855247889082935050268) (lf 5301739535) (lf 5301739535)) (node (lf 516143) (lf 105015709204536) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 9002920932959310135346) (lf 16040943819) (lf 16040943819)) (lf 3342681)) (node (node (lf 8043618171440365453450) (lf 8264979113515059462196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1695823) (lf 127556167499880) (lf 1695823) (lf 1695823)) (lf 136905641205941) (lf 13087703092)) (node (node (lf 31338833174565) (lf 860285394489851912) (lf 31338833174565) (lf 31338833174565)) (node (lf 104576584825608357357895706) (lf 74774039166984) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672658288700) (lf 12080021520))) (node (node (node (lf 2483101701) (lf 123157785346106) (lf 2483101701) (lf 2483101701)) (node (lf 100617327796375) (lf 127550328922148) (lf 100617327796375) (lf 100617327796375)) (node (lf 958565) (lf 7248248868) (lf 958565) (lf 958565)) (lf 3162407)) (node (node (lf 3422724115) (lf 8265123215508996046876) (lf 3422724115) (lf 3422724115)) (node (lf 12027664488512367419398) (lf 1004413780866187334) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16040943791) (lf 8117477220718175928376) (lf 16040943791) (lf 16040943791)) (lf 3309923)) (node (node (lf 270351) (lf 1008908577555349562) (lf 270351) (lf 270351)) (node (lf 16107815112) (lf 828737101985251336) (lf 16107815112) (lf 16107815112)) (lf 16577880247) (lf 16107724912)) (node (node (lf 1433647) (lf 74773166751752) (lf 1433647) (lf 1433647)) (node (lf 53332555816989) (lf 747678906030800916) (lf 53332555816989) (lf 53332555816989)) (lf 2105591) (lf 98959536488464))) (node (node (node (lf 13355786375) (lf 136352864600136) (lf 13355786375) (lf 13355786375)) (node (lf 35737953542185) (lf 990896932522786854) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577781959) (lf 127550597431332) (lf 16577781959) (lf 16577781959)) (lf 3350935)) (node (node (lf 1243022085866012676) (lf 981883680853491752) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8486466154191170060422) (lf 1004423676739420234) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105585) (lf 111057922768956) (lf 2105585) (lf 2105585)) (lf 3277173)) (node (node (lf 1826959) (lf 1080987063388209216) (lf 1826959) (lf 1826959)) (node (lf 14832787605) (lf 8560036922513145774088) (lf 14832787605) (lf 14832787605)) (lf 136905775554745) (lf 819754099167117364)) (node (node (lf 133603213615283) (lf 860285395295158292) (lf 133603213615283) (lf 133603213615283)) (node (lf 15101304989) (lf 891794094777925652) (lf 15101304989) (lf 15101304989)) (lf 8658067521) (lf 1117012562409111568))) (node (node (node (lf 109960357789828) (lf 138554572243056) (lf 109960357789828) (lf 109960357789828)) (node (lf 1126004372998078618) (lf 891817741525762098) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136905372803303) (lf 1044926379995103270) (lf 136905372803303) (lf 136905372803303)) (lf 3342663)) (node (node (lf 14429905047) (lf 1117002666804314152) (lf 14429905047) (lf 14429905047)) (node (lf 127556839325832) (lf 1099000918718709842) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727597867061) (lf 111057922883658) (lf 68727597867061) (lf 68727597867061)) (lf 1335312)) (node (node (lf 10773348927599102173218) (lf 9150666047623862812768) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1108007568553951382) (lf 828737105475076104) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599027) (lf 138549404860480)) (node (node (lf 64324987412517) (lf 990873288258060308) (lf 64324987412517) (lf 64324987412517)) (node (lf 106390194929471084095537184) (lf 945847186716147748) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3219847) (lf 524328)))) (node (node (node (node (lf 1597573) (lf 131953475846196) (lf 1597573) (lf 1597573)) (node (lf 1098979476296319124) (lf 111063492804644) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1925315) (lf 945857082320945188) (lf 1925315) (lf 1925315)) (lf 3473693)) (node (node (lf 5301985295) (lf 8264979100320919928860) (lf 5301985295) (lf 5301985295)) (node (lf 11806208975238779568160) (lf 1098983324787834936) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68727060930661) (lf 1098976173398786098) (lf 68727060930661) (lf 68727060930661)) (lf 3342685)) (node (node (lf 51131384569877) (lf 1008905279020466228) (lf 51131384569877) (lf 51131384569877)) (node (lf 13893198023) (lf 134153237332076) (lf 13893198023) (lf 13893198023)) (lf 16980549813) (lf 13087752250)) (node (node (lf 57728185999399) (lf 828737104602660872) (lf 57728185999399) (lf 57728185999399)) (node (lf 138003542139083) (lf 1044909887589253128) (lf 138003542139083) (lf 138003542139083)) (lf 1153060609606975708) (lf 13422362640))) (node (node (node (lf 303109) (lf 13825065024) (lf 303109) (lf 303109)) (node (lf 7010591510958326464662) (lf 134148203995172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16376463589) (lf 111056580591652) (lf 16376463589) (lf 16376463589)) (lf 3309867)) (node (node (lf 10403094675) (lf 9298239962830412316700) (lf 10403094675) (lf 10403094675)) (node (lf 118211393167559) (lf 990900776048754758) (lf 118211393167559) (lf 118211393167559)) (node (lf 8855513644349823500462) (lf 1044936275599753272) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342697)) (node (node (lf 1319063) (lf 9298167921729048674362) (lf 1319063) (lf 1319063)) (node (lf 63228026183699) (lf 945830694041714696) (lf 63228026183699) (lf 63228026183699)) (lf 9150697582724241866934) (lf 16913031292)) (node (node (lf 16040452239) (lf 1044940126038065160) (lf 16040452239) (lf 16040452239)) (node (lf 8389402717) (lf 801722101559345172) (lf 8389402717) (lf 8389402717)) (lf 2056439) (lf 98960341893136))) (node (node (node (lf 13355901063) (lf 119861129461846) (lf 13355901063) (lf 13355901063)) (node (lf 136901614297269) (lf 122606687453222) (lf 136901614297269) (lf 136901614297269)) (node (lf 1908841) (lf 9002812839971183280166) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 10537312403) (lf 102258876825640) (lf 10537312403) (lf 10537312403)) (node (lf 7047028807) (lf 111057922941002) (lf 7047028807) (lf 7047028807)) (node (lf 7718199347) (lf 7248478268) (lf 7718199347) (lf 7718199347)) (lf 3424633)) (node (node (lf 6509830173) (lf 1135039055815114816) (lf 6509830173) (lf 6509830173)) (node (lf 14765670548) (lf 1044909887320309768) (lf 14765670548) (lf 14765670548)) (lf 136905641238713) (lf 1008906383028650038)) (node (node (lf 8929043885775664726162) (lf 105013293056020) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826911) (lf 8117477200926966628372) (lf 1826911) (lf 1826911)) (lf 8657969249) (lf 100066027552796))) (node (node (node (lf 5033517067) (lf 85766202261532) (lf 5033517067) (lf 5033517067)) (node (lf 68723839311931) (lf 105015306551346) (lf 68723839311931) (lf 68723839311931)) (node (lf 132506789388489) (lf 9003056034351061729318) (lf 132506789388489) (lf 132506789388489)) (lf 3359055)) (node (node (lf 3959660571) (lf 6862999539014284247086) (lf 3959660571) (lf 3959660571)) (node (lf 50033081278475) (lf 127556167467096) (lf 50033081278475) (lf 50033081278475)) (node (lf 13724936101522781798452) (lf 1044956067077619804) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 107214061027344)) (node (node (lf 1368103) (lf 134153237332063) (lf 1368103) (lf 1368103)) (node (lf 66526963769431) (lf 945830694041911304) (lf 66526963769431) (lf 66526963769431)) (lf 16846315739) (lf 1080977171206242382)) (node (node (lf 64325524332597) (lf 81371108990996) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101304993) (lf 91266713174052) (lf 15101304993) (lf 15101304993)) (lf 3178761) (lf 15033172008))))) (node (node (node (node (node (lf 90117) (lf 11677466670) (lf 90117) (lf 90117)) (node (lf 64325524299813) (lf 122606686879780) (lf 64325524299813) (lf 64325524299813)) (node (lf 13060808272824844976162) (lf 7248101412) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3375377)) (node (node (lf 1286283) (lf 8264925057125391384604) (lf 1286283) (lf 1286283)) (node (lf 68723839311925) (lf 1098983324385181746) (lf 68723839311925) (lf 68723839311925)) (node (lf 1080992019110461640) (lf 8560118010396182773810) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3277139)) (node (node (lf 12550643867) (lf 8265069182209072152622) (lf 12550643867) (lf 12550643867)) (node (lf 1053955576127045770) (lf 134153237332056) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16980549875) (lf 131952334995472)) (node (node (lf 127005875364007) (lf 74773166325768) (lf 127005875364007) (lf 127005875364007)) (node (lf 1549304248956297302) (lf 1098953083654209544) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 9298289549712696230074) (lf 1135026963804553306))) (node (node (node (lf 1204363) (lf 123157516910646) (lf 1204363) (lf 1204363)) (node (lf 30239992635415) (lf 12818513956) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315726437) (lf 1098979471933243428) (lf 7315726437) (lf 7315726437)) (lf 3522847)) (node (node (lf 13892968591) (lf 1008892084880932892) (lf 13892968591) (lf 13892968591)) (node (lf 1630403) (lf 14965997628) (lf 1630403) (lf 1630403)) (node (lf 7584211047) (lf 990893079265771576) (lf 7584211047) (lf 7584211047)) (lf 3473761)) (node (node (lf 14832345243) (lf 7896134304032744914996) (lf 14832345243) (lf 14832345243)) (node (lf 8781650092016033906830) (lf 6789068426640514777096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121147447) (lf 13423370312)) (node (node (lf 57728185999369) (lf 891787499385962504) (lf 57728185999369) (lf 57728185999369)) (node (lf 8191345281055680184474) (lf 81367887282196) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 140754468896988) (lf 16107044880))) (node (node (node (lf 2617319431) (lf 16643981376) (lf 2617319431) (lf 2617319431)) (node (lf 1515577) (lf 105014501015590) (lf 1515577) (lf 1515577)) (node (lf 6912794663) (lf 115455969345572) (lf 6912794663) (lf 6912794663)) (lf 3309875)) (node (node (lf 12013756563) (lf 1008901980485435432) (lf 12013756563) (lf 12013756563)) (node (lf 127007083520135) (lf 1098987173548294214) (lf 127007083520135) (lf 127007083520135)) (node (lf 1657395039200723048) (lf 1044936275868319800) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375473)) (node (node (lf 1269903) (lf 1135017065582231616) (lf 1269903) (lf 1269903)) (node (lf 14698602707) (lf 1098953083654012936) (lf 14698602707) (lf 14698602707)) (lf 70926621024345) (lf 102265520603176)) (node (node (lf 32439284441139) (lf 1098953083654496264) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101305051) (lf 7305739396888977145876) (lf 15101305051) (lf 15101305051)) (lf 2023647) (lf 113254932676624))) (node (node (node (lf 22541129293829) (lf 123159932829786) (lf 22541129293829) (lf 22541129293829)) (node (lf 16644513972) (lf 12818513962) (lf 16644513972) (lf 16644513972)) (node (lf 66527500509225) (lf 828753598149492774) (lf 66527500509225) (lf 66527500509225)) (lf 3260741)) (node (node (lf 810733704834072708) (lf 117653516058664) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7047159881) (lf 115455096979538) (lf 7047159881) (lf 7047159881)) (node (lf 16577880275) (lf 127550597431356) (lf 16577880275) (lf 16577880275)) (lf 3391869)) (node (node (lf 15033704604) (lf 8043744299713359953998) (lf 15033704604) (lf 15033704604)) (node (lf 48934106488855) (lf 828737102253850632) (lf 48934106488855) (lf 48934106488855)) (lf 1121531563521933496) (lf 1008913531397734458)) (node (node (lf 31339638579237) (lf 909808494965243924) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843423) (lf 9003056024455457079316) (lf 1843423) (lf 1843423)) (lf 17249050849) (lf 123155772080156)))) (node (node (node (node (lf 155655) (lf 100067638165556) (lf 155655) (lf 155655)) (node (lf 101716973740181) (lf 105015708942372) (lf 101716973740181) (lf 101716973740181)) (node (lf 1876163) (lf 990889780730806308) (lf 1876163) (lf 1876163)) (lf 3490065)) (node (node (lf 1140973579) (lf 7379508363183486566428) (lf 1140973579) (lf 1140973579)) (node (lf 532543) (lf 1004411580903374904) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 1044932977064640562) (lf 1925227) (lf 1925227)) (lf 3178841)) (node (node (lf 12550627467) (lf 9297978767246163886132) (lf 12550627467) (lf 12550627467)) (node (lf 7315628107) (lf 122610311331932) (lf 7315628107) (lf 7315628107)) (lf 16980582645) (lf 1597480)) (node (node (lf 1035923583015338118) (lf 1004393985495842824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51133398278219) (lf 909801897425715208) (lf 51133398278219) (lf 51133398278219)) (lf 68726792364093) (lf 1135039058432458864))) (node (node (node (lf 7158066364012550996100) (lf 12482773050) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 135802102669491) (lf 120952655151140) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852630117) (lf 5906071588) (lf 7852630117) (lf 7852630117)) (lf 3260709)) (node (node (lf 1224996691971784712) (lf 7600959364060951412764) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1630279) (lf 134153237332028) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 891813887195267128) (lf 16175194347) (lf 16175194347)) (lf 3162467)) (node (node (lf 14832345237) (lf 9298167918430513791028) (lf 14832345237) (lf 14832345237)) (node (lf 16175079625) (lf 747672307484622856) (lf 16175079625) (lf 16175079625)) (lf 16712130775) (lf 14631329882)) (node (node (lf 10994736881380318601250) (lf 945860934235734024) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1810525) (lf 81371108507668) (lf 1810525) (lf 1810525)) (lf 974959) (lf 85766202163216))) (node (node (node (lf 9597689991) (lf 119860189937736) (lf 9597689991) (lf 9597689991)) (node (lf 35737953558569) (lf 945860936248999974) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638257831) (lf 1044956066809085988) (lf 15638257831) (lf 15638257831)) (lf 3424567)) (node (node (lf 1220629) (lf 98960341893160) (lf 1220629) (lf 1220629)) (node (lf 8486466157489772093634) (lf 111057050468426) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17248952553) (lf 111056580591676) (lf 17248952553) (lf 17248952553)) (lf 3539313)) (node (node (lf 1564823) (lf 1008926169741606976) (lf 1564823) (lf 1564823)) (node (lf 14698569875) (lf 7453232278088559411208) (lf 14698569875) (lf 14698569875)) (lf 113643749955258445950812216) (lf 123156241842216)) (node (node (lf 102816619602099) (lf 122605478903828) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832853149) (lf 8560117993903508357140) (lf 14832853149) (lf 14832853149)) (lf 8658067577) (lf 136347495432208))) (node (node (node (lf 9195012228) (lf 136354475212896) (lf 9195012228) (lf 9195012228)) (node (lf 94905178124558541550665754) (lf 1004403883919212594) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108807751456828358694338600) (lf 1098969576328626214) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211591)) (node (node (lf 14429642899) (lf 138546787123240) (lf 14429642899) (lf 14429642899)) (node (lf 15638012103) (lf 1044950569250971730) (lf 15638012103) (lf 15638012103)) (node (lf 16309182643) (lf 8560280150977884684358) (lf 16309182643) (lf 16309182643)) (lf 3506557)) (node (node (lf 417827) (lf 9150566962934502342742) (lf 417827) (lf 417827)) (node (lf 135804116066455) (lf 828737104132898824) (lf 135804116066455) (lf 135804116066455)) (lf 8389615707) (lf 119857706909760)) (node (node (lf 33538661834773) (lf 1004418175557320724) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843297) (lf 828753594659684388) (lf 1843297) (lf 1843297)) (lf 1157563659344281824) (lf 12080021544)))) (node (node (node (node (lf 1138821) (lf 113261777895476) (lf 1138821) (lf 1138821)) (node (lf 101167217918100) (lf 108864469516324) (lf 101167217918100) (lf 101167217918100)) (node (lf 1892547) (lf 101159096746020) (lf 1892547) (lf 1892547)) (lf 3293461)) (node (node (lf 3154239499) (lf 9297969746852769595420) (lf 3154239499) (lf 3154239499)) (node (lf 1564859) (lf 122607895248952) (lf 1564859) (lf 1564859)) (node (lf 16846250187) (lf 1098976173398622258) (lf 16846250187) (lf 16846250187)) (lf 3359067)) (node (node (lf 1286173) (lf 9297996781644673400884) (lf 1286173) (lf 1286173)) (node (lf 43435743043599) (lf 127550597431391) (lf 43435743043599) (lf 43435743043599)) (lf 16712114357) (lf 12215148598)) (node (node (lf 22542605918217) (lf 801715506838388744) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510733439179) (lf 1098953083654438920) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672121417788) (lf 12214255632))) (node (node (node (lf 73733) (lf 136351925076026) (lf 73733) (lf 73733)) (node (lf 135801968418983) (lf 12818677796) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564517) (lf 134148203708452) (lf 7852564517) (lf 7852564517)) (lf 3424553)) (node (node (lf 5570207763) (lf 9298140883638609985564) (lf 5570207763) (lf 5570207763)) (node (lf 12027736546106405347334) (lf 945864779774967878) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040911055) (lf 909828287046959160) (lf 16040911055) (lf 16040911055)) (lf 3342691)) (node (node (lf 221199) (lf 1080966172667019322) (lf 221199) (lf 221199)) (node (lf 16107962574) (lf 74770817515528) (lf 16107962574) (lf 16107962574)) (lf 16577781975) (lf 16644333688)) (node (node (lf 11142328850567594819598) (lf 122604674023432) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8389369947) (lf 8560036929110215540756) (lf 8389369947) (lf 8389369947)) (lf 2105583) (lf 4295294992))) (node (node (node (lf 11208351879) (lf 138551887888456) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023605) (lf 990883183862710310) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577781927) (lf 1099005860212703268) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 10182836931262867980292) (lf 1008905279020367912) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8486466157489704943750) (lf 1044946177043005514) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990771) (lf 1044950569250865212) (lf 1990771) (lf 1990771)) (lf 3309941)) (node (node (lf 8191210140627507527822) (lf 1117015860944044096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16443400341) (lf 747672312182259720) (lf 16443400341) (lf 16443400341)) (lf 136905775456441) (lf 981883685752750132)) (node (node (lf 102816619585683) (lf 1004400583371014164) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103322218653) (lf 81369766526996) (lf 139103322218653) (lf 139103322218653)) (lf 8658034801) (lf 1135026961187029008))) (node (node (node (lf 13422895238) (lf 138555109113976) (lf 13422895238) (lf 13422895238)) (node (lf 137451705688218) (lf 1004413779524010034) (lf 137451705688218) (lf 137451705688218)) (node (lf 132506789404873) (lf 91266713583654) (lf 132506789404873) (lf 132506789404873)) (lf 3260747)) (node (node (lf 963870385950048390) (lf 1135017065582231592) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1663051) (lf 120959097602136) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250681444) (lf 8560280153176907939914) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1597456)) (node (node (lf 10773348921001831055364) (lf 9298276037806919712880) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1108007568553853078) (lf 9002839845076273135624) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980599019) (lf 1135017068199903304)) (node (node (lf 64324987412501) (lf 1044940126843371540) (lf 64324987412501) (lf 64324987412501)) (node (lf 12987084341976450695200) (lf 91265370996772) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3285391) (lf 13422362664)))) (node (node (node (node (lf 1138823) (lf 136351522422836) (lf 1138823) (lf 1138823)) (node (lf 134152566751380) (lf 122609103093796) (lf 134152566751380) (lf 134152566751380)) (node (lf 1925283) (lf 101160975794212) (lf 1925283) (lf 1925283)) (lf 3490077)) (node (node (lf 11745222795) (lf 8855274910680699322396) (lf 11745222795) (lf 11745222795)) (node (lf 11806492703664705601592) (lf 1098979471933562936) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8389533805) (lf 891813885987225656) (lf 8389533805) (lf 8389533805)) (lf 3318163)) (node (node (lf 10478164982626875818004) (lf 1135006070465888308) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16040714443) (lf 134148204101727) (lf 16040714443) (lf 16040714443)) (lf 16443547829) (lf 524323)) (node (node (lf 57727112241161) (lf 1004403881100640264) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510733373595) (lf 9003056017858387312648) (lf 121510733373595) (lf 121510733373595)) (lf 140754468946164) (lf 13825064976))) (node (node (node (lf 1122437) (lf 14362001472) (lf 1122437) (lf 1122437)) (node (lf 9076653869361651925158) (lf 134155384815652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892455) (lf 990902974870536228) (lf 1892455) (lf 1892455)) (lf 3359023)) (node (node (lf 12013707411) (lf 810743593928343592) (lf 12013707411) (lf 12013707411)) (node (lf 127007486189767) (lf 1044943978019749958) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974385) (lf 101162318233656) (lf 1974385) (lf 1974385)) (lf 3178861)) (node (node (lf 1319055) (lf 9298239979323086733370) (lf 1319055) (lf 1319055)) (node (lf 1522279352254513235) (lf 74772696563720) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 2039929) (lf 89620667170844)) (node (node (lf 1071961176664227982) (lf 1044909887320743944) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510321693) (lf 801722103438393364) (lf 6510321693) (lf 6510321693)) (lf 2056431) (lf 1008905279020367888))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (node (lf 12416630964) (lf 1098983323579875366) (lf 12416630964) (lf 12416630964)) (node (lf 62129454227497) (lf 828753594928267302) (lf 62129454227497) (lf 62129454227497)) (lf 3522881)) (node (node (lf 12147925139) (lf 1008908577555300392) (lf 12147925139) (lf 12147925139)) (node (lf 4899528713) (lf 122609103372362) (lf 4899528713) (lf 4899528713)) (node (lf 16577896691) (lf 134148203937852) (lf 16577896691) (lf 16577896691)) (lf 3449251)) (node (node (lf 4362346513) (lf 1135043453861691456) (lf 4362346513) (lf 4362346513)) (node (lf 16376283284) (lf 6789203534629336137736) (lf 16376283284) (lf 16376283284)) (lf 141303956185273) (lf 1116992774085738550)) (node (node (lf 8929061900174174208146) (lf 122605479100436) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 794719) (lf 8560199058696801173524) (lf 794719) (lf 794719)) (lf 8657969217) (lf 102265050841116))) (node (node (node (lf 1171595) (lf 900805692213231644) (lf 1171595) (lf 1171595)) (node (lf 33539064504349) (lf 97862910935090) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904835899593) (lf 1098976173398310954) (lf 136904835899593) (lf 136904835899593)) (lf 3408207)) (node (node (lf 6107144219) (lf 8264952088618760306734) (lf 6107144219) (lf 6107144219)) (node (lf 12175328519692063694858) (lf 127550328922200) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 13724936103172250566708) (lf 1098999263142969436) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 102265520603152)) (node (node (lf 30239724216359) (lf 860268901815189512) (lf 30239724216359) (lf 30239724216359)) (node (lf 66526426882121) (lf 74772696760328) (lf 66526426882121) (lf 66526426882121)) (lf 16846315707) (lf 1135020366734786638)) (node (node (lf 31339638464533) (lf 122605479493652) (lf 31339638464533) (lf 31339638464533)) (node (lf 1153045214564941984) (lf 1098969576328445988) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211529) (lf 16107044904))))) (node (node (node (node (node (lf 155653) (lf 117659421818926) (lf 155653) (lf 155653)) (node (lf 64325524299797) (lf 12818137124) (lf 64325524299797) (lf 64325524299797)) (node (lf 1892581) (lf 828760191729549348) (lf 1892581) (lf 1892581)) (lf 3408145)) (node (node (lf 1286277) (lf 6715425576528734748700) (lf 1286277) (lf 1286277)) (node (lf 68723839311901) (lf 1099000916571226162) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117020816129425608) (lf 9002839868166017318962) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3293523)) (node (node (lf 14698127515) (lf 9298167915131978907694) (lf 14698127515) (lf 14698127515)) (node (lf 1053962173196812426) (lf 134148203995224) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 139104664576181) (lf 138549404860432)) (node (node (lf 127005875298439) (lf 122604673597448) (lf 127005875298439) (lf 127005875298439)) (node (lf 1549304248486510664) (lf 891787498916200456) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 68727329366109) (lf 1135026965952036954))) (node (node (node (lf 1335435) (lf 131953610063926) (lf 1335435) (lf 1335435)) (node (lf 93696104730989123407855638) (lf 6376063012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852597349) (lf 108856349261860) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 927837190347636870) (lf 1080949679992602652) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1663171) (lf 120952655151164) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 1044936275599523896) (lf 7584211023) (lf 7584211023)) (lf 3490145)) (node (node (lf 10805813397) (lf 8855364995867386429492) (lf 10805813397) (lf 10805813397)) (node (lf 15101190345) (lf 666607515668217864) (lf 15101190345) (lf 15101190345)) (lf 7986667575) (lf 13826023502)) (node (node (lf 10920724715757726105608) (lf 1004411577682149384) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 9224371956933029675162) (lf 81369766330388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056879) (lf 16643981328))) (node (node (node (lf 4764803079) (lf 16912449600) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558581) (lf 891817740720455718) (lf 35737953558581) (lf 35737953558581)) (node (lf 16040927463) (lf 120952453791780) (lf 16040927463) (lf 16040927463)) (lf 3326259)) (node (node (lf 14161240211) (lf 1135002771930857512) (lf 14161240211) (lf 14161240211)) (node (lf 127008023109831) (lf 1099000917913403462) (lf 127008023109831) (lf 127008023109831)) (node (lf 1657395039200706664) (lf 1098979471933669432) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3457393)) (node (node (lf 1564827) (lf 963883575726948416) (lf 1564827) (lf 1564827)) (node (lf 16309215443) (lf 747672307753074696) (lf 16309215443) (lf 16309215443)) (lf 66527500640313) (lf 10939269160)) (node (node (lf 92484965266054652776169490) (lf 1099000913752653832) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 139103322218715) (lf 7453313349478921994260) (lf 139103322218715) (lf 139103322218715)) (lf 2023615) (lf 119852807749648))) (node (node (node (lf 40134926016521) (lf 136354072559706) (lf 40134926016521) (lf 40134926016521)) (node (lf 1531963) (lf 127556167467050) (lf 1531963) (lf 1531963)) (node (lf 108807751488355205487820872) (lf 9002839861568947552294) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293509)) (node (node (lf 1237015) (lf 123151745286184) (lf 1237015) (lf 1237015)) (node (lf 5973286921) (lf 122609640079442) (lf 5973286921) (lf 5973286921)) (node (lf 16577880243) (lf 1099005860212703292) (lf 16577880243) (lf 16577880243)) (lf 3416479)) (node (node (lf 303139) (lf 8265105228598277226574) (lf 303139) (lf 303139)) (node (lf 47834326425623) (lf 7305739390291907379208) (lf 47834326425623) (lf 47834326425623)) (lf 1153058410315186360) (lf 1080966176089964602)) (node (node (lf 31339638579221) (lf 1004413777510744084) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827035) (lf 1098959680724369428) (lf 1827035) (lf 1827035)) (lf 17249018097) (lf 136349911810076)))) (node (node (node (node (lf 155659) (lf 102266661453876) (lf 155659) (lf 155659)) (node (lf 134702591025331) (lf 122607894986788) (lf 134702591025331) (lf 134702591025331)) (node (lf 1876131) (lf 1044932977064558628) (lf 1876131) (lf 1876131)) (lf 3522833)) (node (node (lf 1140973575) (lf 8043591149838238384156) (lf 1140973575) (lf 1140973575)) (node (lf 516155) (lf 1004413779926663224) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 1098976173398392882) (lf 7315742763) (lf 7315742763)) (lf 3211609)) (node (node (lf 14698111115) (lf 837768491032854580) (lf 14698111115) (lf 14698111115)) (node (lf 893021) (lf 1098999268176199772) (lf 893021) (lf 893021)) (lf 139104933028021) (lf 11678277678)) (node (node (lf 1035927981061849222) (lf 105012487602184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 104575551798932480008470554) (lf 8560199052099731406856) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 114852675792889672658419804) (lf 10469212176))) (node (node (node (lf 1089541) (lf 109963645616186) (lf 1089541) (lf 1089541)) (node (lf 101717107859607) (lf 122610311200804) (lf 101717107859607) (lf 101717107859607)) (node (lf 893029) (lf 120952453562404) (lf 893029) (lf 893029)) (lf 3309861)) (node (node (lf 149535729000456) (lf 8265042150715703230492) (lf 149535729000456) (lf 149535729000456)) (node (lf 47834057990151) (lf 134148203995196) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194343) (lf 8560181064089500958776) (lf 16175194343) (lf 16175194343)) (lf 3195235)) (node (node (lf 990879889489084564) (lf 9298239976024551850036) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 131956429406408) (lf 74769609555976) (lf 131956429406408) (lf 131956429406408)) (lf 16712130743) (lf 15033720928)) (node (node (lf 10994736874783047434250) (lf 945830694914506760) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510321755) (lf 1098959680723779604) (lf 6510321755) (lf 6510321755)) (lf 115457138689183988937637950) (lf 1008892084880637968))) (node (node (node (lf 10134560903) (lf 123158724870216) (lf 10134560903) (lf 10134560903)) (node (lf 66524816023607) (lf 105014501244966) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040911047) (lf 120953527566372) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 1243008891726479364) (lf 900818886352863272) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7896134315035445444742) (lf 122609103208522) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17248952553) (lf 990902974870536252) (lf 17248952553) (lf 17248952553)) (lf 3178869)) (node (node (lf 1826967) (lf 1117012562409111616) (lf 1826967) (lf 1826967)) (node (lf 8929206034056095482002) (lf 747672310840082440) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 113643749955258445145505848) (lf 138549404860456)) (node (node (lf 100617462112403) (lf 860278798225293332) (lf 100617462112403) (lf 100617462112403)) (node (lf 139103053766813) (lf 828743702544842772) (lf 139103053766813) (lf 139103053766813)) (lf 8658067569) (lf 138546787123216))) (node (node (node (lf 109960357789828) (lf 138553498501216) (lf 109960357789828) (lf 109960357789828)) (node (lf 104466155454618) (lf 105015306321970) (lf 104466155454618) (lf 104466155454618)) (node (lf 108807751488355205487591464) (lf 891803991590617126) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260743)) (node (node (lf 12282159239) (lf 981894675969933352) (lf 12282159239) (lf 12282159239)) (node (lf 13490512009) (lf 1098993770618060882) (lf 13490512009) (lf 13490512009)) (node (lf 9224480056519836713138) (lf 990902974870650954) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3359103)) (node (node (lf 1368227) (lf 9150593984532266614870) (lf 1368227) (lf 1368227)) (node (lf 1108007568553951430) (lf 8117396129536604045320) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389615675) (lf 123156241842240)) (node (node (lf 64325524299827) (lf 105013293285396) (lf 64325524299827) (lf 64325524299827)) (node (lf 12987084341976450695256) (lf 91263491948580) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3162371) (lf 12214255656)))) (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (node (lf 134152768102578) (lf 108858027065380) (lf 134152768102578) (lf 134152768102578)) (node (lf 1892515) (lf 891813885987192868) (lf 1892515) (lf 1892515)) (lf 3326229)) (node (node (lf 5301723147) (lf 837755296893321244) (lf 5301723147) (lf 5301723147)) (node (lf 1564855) (lf 1044940129259290680) (lf 1564855) (lf 1564855)) (node (lf 137454927306954) (lf 9003001997752602951730) (lf 137454927306954) (lf 137454927306954)) (lf 3391835)) (node (node (lf 33537051025429) (lf 900818886352961588) (lf 33537051025429) (lf 33537051025429)) (node (lf 12322920488879339945998) (lf 127558314983528) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16980549861) (lf 13087719478)) (node (node (lf 57727112241189) (lf 1004400582565707784) (lf 57727112241189) (lf 57727112241189)) (node (lf 138003542139091) (lf 8560280116893024223240) (lf 138003542139091) (lf 138003542139091)) (lf 139105067245789) (lf 12482723856))) (node (node (node (lf 2483200005) (lf 138550948364346) (lf 2483200005) (lf 2483200005)) (node (lf 135801968418967) (lf 7248535588) (lf 135801968418967) (lf 135801968418967)) (node (lf 827429) (lf 1044943972181000228) (lf 827429) (lf 827429)) (lf 3162411)) (node (node (lf 5570453523) (lf 9150593952646429409308) (lf 5570453523) (lf 5570453523)) (node (lf 12027736550504451858438) (lf 108864469663814) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911023) (lf 945857082723811384) (lf 16040911023) (lf 16040911023)) (lf 3178857)) (node (node (lf 86441664369572614215221262) (lf 9298059835337991585850) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16107962568) (lf 891787497707962376) (lf 16107962568) (lf 16107962568)) (lf 16577781943) (lf 16644595832)) (node (node (lf 11745419407) (lf 990896930509520904) (lf 11745419407) (lf 11745419407)) (node (lf 6241869853) (lf 9002758786880050085908) (lf 6241869853) (lf 6241869853)) (lf 2105567) (lf 109955994943504))) (node (node (node (lf 13355835527) (lf 117661569302606) (lf 13355835527) (lf 13355835527)) (node (lf 66524279119913) (lf 1044940128051331110) (lf 66524279119913) (lf 66524279119913)) (node (lf 15503777959) (lf 134148204101668) (lf 15503777959) (lf 15503777959)) (lf 3440961)) (node (node (lf 1243022086335799300) (lf 1080962874132037672) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1646665) (lf 1044946171204460618) (lf 1646665) (lf 1646665)) (node (lf 7852679251) (lf 120952453791804) (lf 7852679251) (lf 7852679251)) (lf 3342709)) (node (node (lf 2214830097) (lf 1135030259721961536) (lf 2214830097) (lf 2214830097)) (node (lf 16443482261) (lf 9002758780282980319240) (lf 16443482261) (lf 16443482261)) (lf 141303956283625) (lf 878304194132918326)) (node (node (lf 6863008549520194945170) (lf 860288693830090772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16980353181) (lf 1044916484390223892) (lf 16980353181) (lf 16980353181)) (lf 8658034785) (lf 10469310492))) (node (node (node (lf 13422895236) (lf 810733698323644444) (lf 13422895236) (lf 13422895236)) (node (lf 35738222026805) (lf 945860937054306354) (lf 35738222026805) (lf 35738222026805)) (node (lf 136904835915977) (lf 8560280133385698639910) (lf 136904835915977) (lf 136904835915977)) (lf 3342667)) (node (node (lf 1269787) (lf 1008919572671741992) (lf 1269787) (lf 1269787)) (node (lf 6107553867) (lf 120952655151192) (lf 6107553867) (lf 6107553867)) (node (lf 13724936103172250681396) (lf 120953527566424) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 10939072528)) (node (node (lf 88255274414891845003001860) (lf 122609640030271) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9076798001593970114710) (lf 891787497708158984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599003) (lf 1008919577168183374)) (node (node (lf 33538930286629) (lf 1044916484390510612) (lf 33538930286629) (lf 33538930286629)) (node (lf 12987084341976450662432) (lf 990883183660941348) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3318163) (lf 14362001448)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (node (lf 134152768102548) (lf 115461539381284) (lf 134152768102548) (lf 134152768102548)) (node (lf 1990851) (lf 990893079265738788) (lf 1990851) (lf 1990851)) (lf 3359007)) (node (node (lf 13892706443) (lf 9297996768450533867548) (lf 13892706443) (lf 13892706443)) (node (lf 96718788228421268288241696) (lf 1099000916973879352) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788193594314408036) (lf 909828284765143096) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375457)) (node (node (lf 10478164998020239958042) (lf 7896107282434980642868) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 13893197967) (lf 666607514057605128) (lf 13893197967) (lf 13893197967)) (lf 9298276040563618513076) (lf 1335360)) (node (node (lf 31338833158153) (lf 105012487749640) (lf 31338833158153) (lf 31338833158153)) (node (lf 138003542139035) (lf 747678904554389524) (lf 138003542139035) (lf 138003542139035)) (lf 1153060609606975708) (lf 14362001424))) (node (node (node (lf 10000343173) (lf 14630469696) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925142) (lf 105014500868134) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274567) (lf 1044946171204288548) (lf 7047274567) (lf 7047274567)) (lf 3506479)) (node (node (lf 14161191059) (lf 837765192095219752) (lf 14161191059) (lf 14161191059)) (node (lf 113812943986823) (lf 1044943972181205062) (lf 113812943986823) (lf 113812943986823)) (node (lf 13577380161132323242088) (lf 1098979471933505592) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3244397)) (node (node (lf 1564833) (lf 927851479636181056) (lf 1564833) (lf 1564833)) (node (lf 1522266157846519826) (lf 990866690986508296) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 66528306077785) (lf 981891931620196380)) (node (node (lf 1974447) (lf 105012488142856) (lf 1974447) (lf 1974447)) (node (lf 68725987057693) (lf 8560090972305744085012) (lf 68725987057693) (lf 68725987057693)) (lf 2056415) (lf 102258876825616))) (node (node (node (lf 7305658333200028598407) (lf 131955757547606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 136351858475188) (lf 1098969576328912934) (lf 136351858475188) (lf 136351858475188)) (node (lf 66528037642313) (lf 828753596807315494) (lf 66528037642313) (lf 66528037642313)) (lf 3547567)) (node (node (lf 10537312389) (lf 1135009369000722472) (lf 10537312389) (lf 10537312389)) (node (lf 57730333745223) (lf 1098989367538212938) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846332147) (lf 1044956066809086012) (lf 16846332147) (lf 16846332147)) (lf 3539321)) (node (node (lf 6509830161) (lf 8043744296414825070664) (lf 6509830161) (lf 6509830161)) (node (lf 16376365204) (lf 801715504489578504) (lf 16376365204) (lf 16376365204)) (lf 1153058410315284712) (lf 102265520652346)) (node (node (lf 8929061901273685835922) (lf 891817739512496148) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778331) (lf 909808495837659156) (lf 778331) (lf 778331)) (lf 8657838145) (lf 10469507100))) (node (node (node (lf 1269899) (lf 981870486713860124) (lf 1269899) (lf 1269899)) (node (lf 68723570860085) (lf 122607492595762) (lf 68723570860085) (lf 68723570860085)) (node (lf 136905372803273) (lf 101160975794218) (lf 136905372803273) (lf 136905372803273)) (lf 3490127)) (node (node (lf 6107389979) (lf 900815587818078254) (lf 6107389979) (lf 6107389979)) (node (lf 129207314800843) (lf 12818677848) (lf 129207314800843) (lf 129207314800843)) (lf 139104933028083) (lf 10939269136)) (node (node (lf 30239724199943) (lf 666607518017028104) (lf 30239724199943) (lf 30239724199943)) (node (lf 66526963769417) (lf 990866690986704904) (lf 66526963769417) (lf 66526963769417)) (lf 16846250203) (lf 981902377450422358)) (node (node (lf 64325255864357) (lf 1098983322371915796) (lf 64325255864357) (lf 64325255864357)) (node (lf 843877) (lf 101158828195876) (lf 843877) (lf 843877)) (lf 3260681) (lf 16643981352))))) (node (node (node (node (node (lf 286725) (lf 123156980039726) (lf 286725) (lf 286725)) (node (lf 64324987297813) (lf 105015306240036) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925349) (lf 97860561813540) (lf 1925349) (lf 1925349)) (lf 3440913)) (node (node (lf 10470113412) (lf 6862999529118679597084) (lf 10470113412) (lf 10470113412)) (node (lf 68723570810909) (lf 105015708975160) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117024664621465800) (lf 97862440943666) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3342675)) (node (node (lf 12550627475) (lf 6863008549512073887796) (lf 12550627475) (lf 12550627475)) (node (lf 761931) (lf 1044956066809110620) (lf 761931) (lf 761931)) (lf 16443662517) (lf 13087506460)) (node (node (lf 819750800901554310) (lf 860278797419986952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1549304248956297288) (lf 8560181037701221892104) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 68727329366077) (lf 1135030262339436640))) (node (node (node (lf 1597579) (lf 136351656640566) (lf 1597579) (lf 1597579)) (node (lf 101717107957927) (lf 14965997604) (lf 101717107957927) (lf 101717107957927)) (node (lf 860261) (lf 111055640952868) (lf 860261) (lf 860261)) (lf 3195173)) (node (node (lf 149534722342920) (lf 1116978477548437532) (lf 149534722342920) (lf 149534722342920)) (node (lf 1728707) (lf 127556167467068) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 101162318004280) (lf 7584210991) (lf 7584210991)) (lf 3514795)) (node (node (lf 121506840682645) (lf 8265123228703135580212) (lf 121506840682645) (lf 121506840682645)) (node (lf 16174932169) (lf 8559955857719852957704) (lf 16174932169) (lf 16174932169)) (lf 16712130803) (lf 14362632278)) (node (node (lf 10920940896786378440740) (lf 909832137216704520) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 9224371956933029609626) (lf 990873288056274964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1007727) (lf 16912449552))) (node (node (node (lf 4764852231) (lf 113263120072776) (lf 4764852231) (lf 4764852231)) (node (lf 31339772813353) (lf 1004411579695415334) (lf 31339772813353) (lf 31339772813353)) (node (lf 16577798375) (lf 127550328864804) (lf 16577798375) (lf 16577798375)) (lf 3391797)) (node (node (lf 14161436819) (lf 819754091852234792) (lf 14161436819) (lf 14161436819)) (node (lf 118211393151111) (lf 1004418179181199434) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194345) (lf 108857557303356) (lf 16175194345) (lf 16175194345)) (lf 3482023)) (node (node (lf 1826971) (lf 1080977167783411776) (lf 1826971) (lf 1826971)) (node (lf 14430134419) (lf 6789149491433807593480) (lf 14430134419) (lf 14430134419)) (lf 113643749955258445950943320) (lf 113260637044776)) (node (node (lf 92487031301390908245950482) (lf 105013292859412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709890977949) (lf 828743701202665492) (lf 123709890977949) (lf 123709890977949)) (lf 1958079) (lf 123151745286160))) (node (node (node (lf 9740205138888510980100) (lf 138553095848026) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33539064487979) (lf 134153237332010) (lf 33539064487979) (lf 33539064487979)) (node (lf 108807751488355205487820840) (lf 1044926379994873894) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342661)) (node (node (lf 5838921751) (lf 131948912050216) (lf 5838921751) (lf 5838921751)) (node (lf 7047028745) (lf 990907373118521426) (lf 7047028745) (lf 7047028745)) (node (lf 16846315731) (lf 1044943972181147718) (lf 16846315731) (lf 16846315731)) (lf 3441021)) (node (node (lf 319523) (lf 9298167932724164952142) (lf 319523) (lf 319523)) (node (lf 103367511432038939215052822) (lf 7453313342881852227592) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1153058410180968632) (lf 1116999922454822970)) (node (node (lf 64325255864371) (lf 945860935041040404) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827031) (lf 91262283989028) (lf 1827031) (lf 1827031)) (lf 17249018081) (lf 138548935098396)))) (node (node (node (node (lf 9518673074317735018500) (lf 12080119860) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 134702322573461) (lf 12818284580) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925351) (lf 97863783039012) (lf 1925351) (lf 1925351)) (lf 3178773)) (node (node (lf 3154255887) (lf 8264952078723155656732) (lf 3154255887) (lf 3154255887)) (node (lf 516151) (lf 1004418177973239864) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 9002902918560800620594) (lf 7181262891) (lf 7181262891)) (lf 3277145)) (node (node (lf 14698373275) (lf 7379535397975390371892) (lf 14698373275) (lf 14698373275)) (node (lf 182526178721866) (lf 1098999263142862940) (lf 182526178721866) (lf 182526178721866)) (lf 16712114405) (lf 13087653934)) (node (node (lf 8486322024707295297670) (lf 74773166374920) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 104576584825608357357961242) (lf 1044909887320686600) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672658419772) (lf 327696))) (node (node (node (lf 1409359877) (lf 117660227125306) (lf 1409359877) (lf 1409359877)) (node (lf 135802102669479) (lf 127556167467044) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315693605) (lf 127550328635428) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 1204243) (lf 9298059818845317169180) (lf 1204243) (lf 1204243)) (node (lf 12027736550504854519879) (lf 134155384815676) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16040943823) (lf 909828285704781880) (lf 16040943823) (lf 16040943823)) (lf 3260771)) (node (node (lf 270363) (lf 900822184887844922) (lf 270363) (lf 270363)) (node (lf 15034073288) (lf 801715503818375176) (lf 15034073288) (lf 15034073288)) (lf 16577880279) (lf 15033983072)) (node (node (lf 10994736881380117200906) (lf 1004418174752014344) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 68725987057755) (lf 6789149498030877360148) (lf 68725987057755) (lf 68725987057755)) (lf 2105595) (lf 1134992876326060048))) (node (node (node (lf 11208302727) (lf 131954818023496) (lf 11208302727) (lf 11208302727)) (node (lf 66524279136297) (lf 91265841168422) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040911015) (lf 1098999263142838308) (lf 16040911015) (lf 16040911015)) (lf 3440955)) (node (node (lf 1243022086335799314) (lf 927840484519739432) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 8486430125394151096454) (lf 990902975072010314) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974505) (lf 1044946171204288572) (lf 1974505) (lf 1974505)) (lf 3228021)) (node (node (lf 1564815) (lf 1135026961187029056) (lf 1564815) (lf 1564815)) (node (lf 16443482323) (lf 8117315064743311228936) (lf 16443482323) (lf 16443482323)) (lf 136905775554793) (lf 1008913530592428078)) (node (node (lf 133602945179827) (lf 105013292908564) (lf 133602945179827) (lf 133602945179827)) (node (lf 16980386013) (lf 9002839851673342902292) (lf 16980386013) (lf 16980386013)) (lf 8658067553) (lf 1008926169741606928))) (node (node (node (lf 109960357789828) (lf 136355548954736) (lf 109960357789828) (lf 109960357789828)) (node (lf 137451705688242) (lf 122607492366386) (lf 137451705688242) (lf 137451705688242)) (node (lf 108807751488355205353373736) (lf 891803992932794406) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3293511)) (node (node (lf 14429642887) (lf 1008916274136809512) (lf 14429642887) (lf 14429642887)) (node (lf 15638012041) (lf 1098993765584724050) (lf 15638012041) (lf 15638012041)) (node (lf 2007157) (lf 1044946171204403274) (lf 2007157) (lf 2007157)) (lf 3383707)) (node (node (lf 1466531) (lf 9298167939321234718810) (lf 1466531) (lf 1466531)) (node (lf 999917328870719638) (lf 8560117987306438590472) (lf 999917328870719638) (lf 999917328870719638)) (lf 8255135803) (lf 131952334995520)) (node (node (lf 29140480991253) (lf 81370236518420) (lf 29140480991253) (lf 29140480991253)) (node (lf 12986944728738600517664) (lf 909818389160312868) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3187075) (lf 12482723880)))) (node (node (node (node (lf 1335429) (lf 123157382692916) (lf 1335429) (lf 1335429)) (node (lf 1098979476296319124) (lf 122608834625572) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1990891) (lf 909828284765110308) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 5301723143) (lf 7379535384781250838556) (lf 5301723143) (lf 5301723143)) (node (lf 1564847) (lf 122607895412792) (lf 1564847) (lf 1564847)) (node (lf 7584194667) (lf 9003056040948131495986) (lf 7584194667) (lf 7584194667)) (lf 3490139)) (node (node (lf 33537319477269) (lf 963869282075672628) (lf 33537319477269) (lf 33537319477269)) (node (lf 12322920488879339913230) (lf 1099005865245966440) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 139104664461493) (lf 12483584058)) (node (node (lf 31338833174537) (lf 860288693024784392) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510733439131) (lf 990866692060708872) (lf 121510733439131) (lf 121510733439131)) (lf 141304224719069) (lf 524304))) (node (node (node (lf 172037) (lf 13422362688) (lf 172037) (lf 172037)) (node (lf 135801968320663) (lf 134153237332004) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443580645) (lf 108858899480612) (lf 16443580645) (lf 16443580645)) (lf 3244331)) (node (node (lf 10134659219) (lf 9298167905236374257692) (lf 10134659219) (lf 10134659219)) (node (lf 12027736550504854511622) (lf 108858027212870) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040714415) (lf 990893079266000952) (lf 16040714415) (lf 16040714415)) (lf 3211625)) (node (node (lf 1319067) (lf 9298086856935755857978) (lf 1319067) (lf 1319067)) (node (lf 1728595) (lf 909801896485879816) (lf 1728595) (lf 1728595)) (lf 16577650871) (lf 16912769148)) (node (node (lf 16040452263) (lf 990866691188293640) (lf 16040452263) (lf 16040452263)) (node (lf 68725718605853) (lf 1098959680723828756) (lf 68725718605853) (lf 68725718605853)) (lf 2105535) (lf 123151745089552))) (node (node (node (lf 11208417415) (lf 136353267253326) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023593) (lf 105014501408806) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076870068535266164902) (lf 1044926379994726438) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473729)) (node (node (lf 99516339626131) (lf 1135006070465789992) (lf 99516339626131) (lf 99516339626131)) (node (lf 5973286983) (lf 1044957722653294666) (lf 5973286983) (lf 5973286983)) (node (lf 7852679219) (lf 127550328864828) (lf 7852679219) (lf 7852679219)) (lf 3252619)) (node (node (lf 4362346525) (lf 1117024657037197376) (lf 4362346525) (lf 4362346525)) (node (lf 16376365266) (lf 74770817564680) (lf 16376365266) (lf 16376365266)) (lf 141303956283577) (lf 900819991971561526)) (node (node (lf 8929061901273753084066) (lf 1004403881905946644) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1135030266232520860) (lf 1098959680723976212) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658034753) (lf 98966515908636))) (node (node (node (lf 1138699) (lf 837755296490520604) (lf 1138699) (lf 1138699)) (node (lf 35738222026781) (lf 1004418177570586674) (lf 35738222026781) (lf 35738222026781)) (node (lf 136905372803301) (lf 1044926380263669798) (lf 136905372803301) (lf 136905372803301)) (lf 3391821)) (node (node (lf 1946378259) (lf 1117015860944044072) (lf 1946378259) (lf 1946378259)) (node (lf 6107521035) (lf 122610311200856) (lf 6107521035) (lf 6107521035)) (node (lf 13724918087124272316468) (lf 127550597431384) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 13086556176)) (node (node (lf 10773348927598900822020) (lf 14965997631) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 53332287348809) (lf 909801896486076424) (lf 53332287348809) (lf 53332287348809)) (lf 16980598971) (lf 1008919579315667022)) (node (node (lf 33538930286613) (lf 105013293449236) (lf 33538930286613) (lf 33538930286613)) (node (lf 17248821469) (lf 1044926379994693668) (lf 17248821469) (lf 17248821469)) (lf 3326211) (lf 14630469672)))) (node (node (node (node (lf 1335431) (lf 12214337590) (lf 1335431) (lf 1335431)) (node (lf 1499191) (lf 115455096930340) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 1044936275599491108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408159)) (node (node (lf 11745222791) (lf 900805692213428252) (lf 11745222791) (lf 11745222791)) (node (lf 11806492703664705601568) (lf 122609640030268) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1957999) (lf 945857082320977976) (lf 1957999) (lf 1957999)) (lf 3408225)) (node (node (lf 10537361557) (lf 8855337974269622157364) (lf 10537361557) (lf 10537361557)) (node (lf 16040714439) (lf 6124985639985762959368) (lf 16040714439) (lf 16040714439)) (lf 2023543) (lf 1597504)) (node (node (lf 57728185999397) (lf 122604673794056) (lf 57728185999397) (lf 57728185999397)) (node (lf 138003407855819) (lf 801722100888141844) (lf 138003407855819) (lf 138003407855819)) (lf 140754468946140) (lf 14630469648))) (node (node (node (lf 1220741) (lf 15033172032) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651826838) (lf 860285396503117862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274535) (lf 111057922768932) (lf 7047274535) (lf 7047274535)) (lf 3162419)) (node (node (lf 12013723795) (lf 95661806960680) (lf 12013723795) (lf 12013723795)) (node (lf 127008023060679) (lf 108864469827654) (lf 127008023060679) (lf 127008023060679)) (node (lf 1657386792662171752) (lf 8560280143281303289912) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3309933)) (node (node (lf 1826977) (lf 1080973869248479296) (lf 1826977) (lf 1826977)) (node (lf 1522279351986053138) (lf 1044909887320260616) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 66528306077753) (lf 1008913529384468508)) (node (node (lf 1966254) (lf 74774039224328) (lf 1966254) (lf 1966254)) (node (lf 8389369885) (lf 9002812830075578630164) (lf 8389369885) (lf 8389369885)) (lf 2056383) (lf 1135009369000722448))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (node (lf 136351858475188) (lf 1099000915765919782) (lf 136351858475188) (lf 136351858475188)) (node (lf 66528037642281) (lf 8117396146029278461990) (lf 66528037642281) (lf 66528037642281)) (lf 3178821)) (node (node (lf 12147990677) (lf 109955995140136) (lf 12147990677) (lf 12147990677)) (node (lf 48933166964745) (lf 1099000918181838922) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443662547) (lf 120953527566396) (lf 16443662547) (lf 16443662547)) (lf 3187075)) (node (node (lf 6510092321) (lf 8265105225299742343240) (lf 6510092321) (lf 6510092321)) (node (lf 1761367) (lf 8560090965708674318344) (lf 1761367) (lf 1761367)) (lf 9445854497302812360888) (lf 900822190994817082)) (node (node (lf 1482805) (lf 891794096455729172) (lf 1482805) (lf 1482805)) (node (lf 778327) (lf 1098959680724205588) (lf 778327) (lf 778327)) (lf 17249050873) (lf 109961632350236))) (node (node (node (lf 1663115) (lf 1008892084880736284) (lf 1663115) (lf 1663115)) (node (lf 68723570860061) (lf 990896933328093234) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150666052579048063176) (lf 828760191998033970) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162451)) (node (node (lf 10537361555) (lf 1008901980485582894) (lf 10537361555) (lf 10537361555)) (node (lf 1053962173398212802) (lf 7248535640) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16712114419) (lf 119857706909712)) (node (node (lf 88859811120682653817520134) (lf 1004384089891045384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12691900407449987498056) (lf 1044909887320457224) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 16846250171) (lf 1008926174237950042)) (node (node (lf 64325255864341) (lf 1099000914557960212) (lf 64325255864341) (lf 64325255864341)) (node (lf 942181) (lf 5905924132) (lf 942181) (lf 942181)) (lf 3293449) (lf 16912449576))))))
set_option maxRecDepth 524288 in
private def p21439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x354e1468d529ad30a946b44d5b87ca356a686c3cd1a1906ee14b81ba86470fa419143a187ca0e82180c2a506010bfe15282fe84770a5411d423f852a08fa120c29504813776149826e84db0a4c136418d82da06320c4c16d0311063e0b6818e83ab05bc0ea41d982de07621a6c2a70699061e0b6818685a30a8c168437587ce0dd21b9c3e706e50dc61f3837084730a5411c423d852a08f20eec16f03b9075e0b781d683b705bc0ed42d385460b4a167c2a3059d0b2e15182ca859b0a8c1664303854a0c0a182c2a506090db61f3836c86df0f9c1b743fb87c60fea1d4c3e507510e961f283a487470f941d143a787ca0e9a6e4c2a31b9134b61f38d2c9a8f05bc6a34d35852a34d2692c16d1a49376e21b851c9bb3342c0c6844b05e1062e22a818a9baf00dc1544dd59b66034a6e9c0b31b691b6e208851c8c671b6c319464b8db6192a6e8c4f71b9f0aa433286d29b9b02c46da4dcb809e016c1784dc980b611541694dc7813e026c0154dc587b617741f84dc3879e0fea410c8210fe5370612587d89b53057c6d44dbf8aee09ba1fac3db07e936f62258484895712b4255841e8d431a8436cc6db0db1093e12787f1049a1fb2127c24f04ae207a6ddc44b090136e60278d3c9b6f16c42dc85989b6b00dc0688db39b0a0aa26d8c5e10b3536be1f38533057e0dca6d6c2f106320b4a6d5c277106536a61ed85dd07e2355c14f4271852609c26d3c8270ffa092c4214021803200840354da5803a01aa6d1c04f03193686229844f0b91071e0b581c69b3f15dc1384d4f8bc2353a410c821049620da2ffc69b0bfd36760b6844b0311366e04781b284e70a4c1394d99852615dc1394d97884e11aa6cac4b50962107a18fc2f1063e0b4a673c2e705b6339a6c9c2e71b23109c1544d099a12206c405824d101d363e2dc85af0ac9363614984dd09c209ba6c5c16900f206ba332c69b0cc936260598035040e34bc694cd2901a1184e34d86129b0f133426385c89b0b199c30ac6510c29160e20784110b05342e22a8d0a9b0716fc2dd85b9030609040a481ba9b03174414e4d7f87b617641f945a38106168c029802a9afb34743124d7b9ada177c2e44d798aa6156c2e44d7780f206b231fc6df0c7d0a3e063834c844b0a3c1124d758bde19826aac28b1aa9062e0b6805b036e062a6b9c2271a1535c603f83008c771bbc31d4d6f8d3e185e37286169a3f347c33c4d6d8ae615c420f4d6b82da062a6b4c07f0605342e0b68d0a9acf10dc28584809acb10dc2ac84809ac704cc0544d618aea0f342cf4d5f81f60e426aec07f0609356e2bc8349074935661ed815f1aaa0fcc6abc6590d4b1a9c3524d5582be0a826a9c56f01fa09aa6a8c2930afe353e25585c89a9b0f8c1e883fa9a970f9414985810b91352623a855c9a8f13ac06381d89a8b07cc05880d29a7710a40ba45fb8886012415a45f38c4e17be37085fa88430bbc03740038842000c65c8437183632f401c85ef194218ac2f986d1000632e421b8cbd1976306c210840b080e0c2469d830d195e32dc1828d430726135465a4d3f8076021a001c00316d60b9c01984211a7e34de31685f58bea19941544d198cbe0aa22b3c5770b91158e2b385b10ac51b5e0d08d008c6b19a432f4003800632ea2f7c1731941000e69d8d37197a000c60d86350bdd05c60b281708c6b1034205820703e22f1c640803d017600aa2f7c03b0bde18b42fa8665183600e400184210c630aa416a806c8bdf306c01c8165084205da0b9c165040605da001ccbb194231f40b98051195610f40278c5d0082007460d848d0006059c69b8cbd084210342048195040605c431285ef0c6218d431f817f035e346410f826503ba32020b9cd4502e6306a35ec6d70d7905ce0278c5d02ce10840ca81729a8b0144655862d0bea199421082d90551350e1018d418b0e13e269bccbb1a6e34fe60d803902ca10840bb8d01032a068462e8b6b009e34f45e38201194134f601e806a9a770c2403f8cae9a6f18b42fa86651a6e34e61848cae9a6f306c01c843719721084205840505520b5416c82e719562dac18c8051059d34d629b80f1047934ce00d801300d934c6274858103b534be219820702ed34b629b80f106e134ae0698d298c56184636086108c3f04d434a86e50c3d349e2a785550b9101d62ba83a480e701d400880729a4b112c11680570319348669180e2800f001c0028d209a4702e405b815299ff0fa425b83228b47047c092808302a602dc67f45a18b4216bc2d14cff82da021c015811f024a33fa683c16f041e341a690c4d7038d19be34d866e9a3f1bbc36146698bde19a268cc007000a07b468c4d1d8dbe18d268dc007000612340d646838be61a0a35bc43d056517c62f886b69a33099c26b81c88cd717c43354d17899e120a320c6df0c6118de32086d70c6d34560568d138d46182636386089a2303ac077802a9a1f03b4074802a9a1b15d408283a49a17016c0c6429f85160a7a684cd091a16092440f4d0b908634261298245104d341e05d84e103b134162db85b50242049c0a94b8585b20b9c1718b849a07089c12f4d0182ca05ca642cc851a02340c61981e31919321664281f903c207d46084d0383ce07f46034d019a02321664281ed04063012642cc2303d23212680cc1318fe07c46544cff80ae054a67ec15f0539) (q (ReplayFast.packedGroup 6 0xa4c14a8eb9818e13ac0ee4eb7852e3a8a752c2771225224e17282a891130b5415448879112221c13c889294b700e47434a4388920b42520c4d9016a0cfa51ec293052a280451e8a3f03ae351c73484e1149627343638a5a947b280414a8ea51482290c14a8293120e099c51e4eb5838e190c30980d09d4f3a9c12e4a41852a096c5204eb381a2184431581769d6310cc26b8eaf89ee1b5636a862f02ed3a8e26781be94833a8c7558a409d5b344c3274eab8fd6092c4074ea9852a096a753c5b70b8a1572751ca011d4628fc14a8ea583c6096c5204ea385260a540eb8e6909c2273452d820714013a8614a8297009e061a368c2830da13a7e74f891504f2243a74fc27d050624ba70fce1f1a01139627484e48b2715b42c94e9d8a0614546ca4e9b87f616c41b94e3f813238fa716c6a50ca20fcc09783909b4f0ebc2b585cf02b238b41438da69d330b8c6cb4e9780d217cc0ba4e95821e16041d24e938bbe142c2b04e658b9e3992748c5e70ac13a3e1e88e8d8bce3792745cdf3054109ae07c856d04d53a2629a82408c9f05741fa464b8c96193a743c43505513a1625284c09be3056407d83b11be20fc273fc86b109a0dec42d485f90be39fa741c37d0fc9378e22f8de29d0303c41ba4e7f909239f61bc885090bf0df41bb885e818b14842a540c1818a03040a94e7b86f21f82459c3b907760eb44594e7987720eec3f34525820609ca073c0e70a49194e0ef8e691909193632686529b3f040c6cf4e33877e126c2e681591c5a351470546c382aa16b62e68e32891316b43614487890e10142444d6382aa182c30d8d629cef024473ac1551c5a39ce68980a8826b04d40544e7186860dc2737c04302fd39b62b585929cd700f40364d538386354a734c0bb03a9399e07883729ccb0fc46d3cda70b21382e2e78e0a87470a9c15283a29cc7040c09645258a4a0892730c01d01c5351635185a71a89397e2f886609cbb16fc2cf4e5b807a36040154e59807a395e6c0806a9cab11441684c69970231a40c98c309ca70fcc6898e309ca31a5434f4e4f853e047430d86589c9b02440544e33893638ca080c0ff020200aa725c4d11a9939262308065097e183405641358c1204d233dc6950cf51b0e36184c09c8f03fc06c812c9c8b16c42dc859e9c87178c2bb859e9c2b174413c8e149c830bd471fc4a90629139627285c888d711ac71ec5f10c4d38ee32c86a507e938e6028806c9c6f15fc13943c58aea0f142cf4e35879e167a376c5e30dd938ce04784a71aed381e1428e069c63023c0544e2f8b8206ea716c3bd0b9e0fca707c2851c1d38ae2e88e29853e164c713c6af0ca538960af8d9a9c4717646d68dde9c4304cc70a4e1f8c5e199a70ecd1307e915be2b782f50721386e687823e862f026418b4e0f82ae383a1b3c0e706cd37be2528dee9c33023c70a4e17807e021a70ac29f1be602a2709c6cb0981186608e8619015138466ad8d5c9c1f0ef46cd4e0d81fa0e42705cdad07e5358e6b1811c9c13112c6b54e078ba20a7a702c105074d380e25283149c0311541684dff81f60edc6fec56b072137ee32886ea9bf3043c2c083a6898b17041b944bf898a169425f4df78bb60a7a6fac5930b4e13026f9c60b0cb137c66b7811c9b3717746cd4def81220c526f6c437090937ae35884c29bd304746b783f29bcf15d41d346cb8cb61b2a6f2c16107f5378e25284c29bc30fcc6ecc6a50d9106ce25481b28c33182430c4dd18d06198a6e1c56b071d36b62c98da78d5e1a7a6c9cd1301550a766c9829c9b370a7c6c9c6590d4a0fca6c4c6650c393606025804d02a5345668a8dde9aef02a4260860d8c1a1b2a6afc01b00d535662188dd09a9f0ae41b94d49812202aa6a2c6b10981350e06384eb03b5168e01f85a29a7710c468c4d2f854a36b267ec16d1bb11bbe2198d4285170a2c6ac46ed87c6370a372c0331b251b8e2b98d4e8dc30a446cd426f852e09ba36fc24f1b4d1b461458d808d8f05946c446c5891e35da360c3dd1abd1ace01a8d2e82e710cc0b946a782ca34ea34dc0371a891a5e2948d48884300ec21041c582d60712150c28b054106ae0b481aa835f05a40d741ad82d206b21f9c3db07e505fe0b3817e83670a440d9417582ca05d20bbc16502ed07260b581c88cbb0a2c67e429d85160a7214dc28b05350a661458298871b0f741c6439187ba0e4218ac3e1062917de32e85f68cb7197432d460d8cba183230dc6a70c3519f6353867c8ca31a9c34b460b8d4e182a007c651001d18be328862e8c03194430046458ca21912342c69b0d091ac636386c48d5f1b9437146958dca1a5233bc6e50ced1936372864c8c8f1b9432345ad8dde16b22f6c6ef0bd91a4e37786928cf31bbc33c46ad8d821b42347c6c10d1d1a36370868c8c471b7c311428d8dbe0a3233fc6df0cfd16b637685ac88071abc20146ab8d5a100a311c6ab0805188635984028c3b1ac420141358c4204d22fbc623026917b630e8134801f17dc007428d8bda003a135c28d04d50e3e1ee838e86cf0f7c1b3431787c20c5a1f8c3db07e10fb61ed83ec87df0f6c1f74dc582be37126dfc2931b7d01d61f280749b4705b46d14d9f8526367a6b9c4551ae5377e0ae8d7e9aab17746aa4d8b891e362a6b8c2a51ae10a3e275828e9abb0a946ae4d4d82c23532698c16f1a61) (ReplayFast.packedGroup 6 0xb5450984bb14320c641984685882e2814246840908223aec50e84d5141e161c34284f28c631354342461d9d760a4c14a81d51cd2075c05784e10c6113ce02081670d7e1b4c30e849d09e6110c21f84bb0a76284c51786d585d611fa342c68506820e241848d5d143118c651b8a1d138e283c36a863114651b562df85b70b3518c601b8293040a161c127891312361b4c13b8ece892f05cc0bfc42d146505ce21a817302fe00e475d804102ce200475b8ae9092e3aec57480b30072010458b8631152a261c0c886d493ab10442048484932f00ec500498785260a540ef81fb03ae138454c48019d6e27ca377cdd1067d1b5669481748d6702bc53046a787be0cfa24bc207092e1aca318c293052a138410681d6892f02cc694424f89aa35020b9c17f02e50926246849c82e70a541498e6903be00e436a8295052639a410581df137210242088d070382092424b853b049e05cc54385411541134e126880082e7134c29d803902e61bbc316866505520b542048411090a2c42127c03900822c5c4c3819102ea18b4332824f0551125e14a8d0700720a4c73481df1372134c0208631032205d43168665055213dc16a803f16060b5c71c8ac284930a541498e690416077c4dc840909a610446838497049200e424b81750c5a199415484f705aa345c58b4631852a0a4c734820b03be26e426981c109ee261a24bc0410322064c4cb4467893635da127c2d50909092614a82931cd2077c01c81750c5a199410589b90812104415482d50a7612141278a9482ff01040b38293052a065421f803902fe341c4dc8e6909a6077c10586a70c4a18ac31386230d5a17c422c8a45008210fc23384f7092e2c620bfca710072010421f8195052a18c44bd804305ce1b9432f86670cc2190431785f102fe1a9c6cb824903be14ec12f89d48c6300e4020819505260a5401d89e713fa13840ee81d7003a077c353862d0cca18c24f3cebb13ce00e4020843f02ce13544e78abb1a76188c24689f695770b8c4f64a71807201040ca8ebb14e21a9c31686130cca0aa41718a3f15c12a0600a8023010d29c601c8041087e0654149829503be081c0eb84d309c2299c680804102ce1894311848d163101b601d806c94d30a5c0df4a65891a299251fc0b301a1261e14a8a991a0e29a2020c987147e0102530c0b305260a5475d81dd09c22bb2528c6691a31093e14a824e808301042138435145d0106020898693730a4c14a89ab817607724d0c5130abd231e75588c6932300d40ce8e968cdf105c28e42e183c2283a0c7c2951d4d0106170804103be063c3378a2f03e22a02337c1df031e13bc14a866f140e079c7538a0a8cdf077c0c78a51052a0a5c0f8899114e101061708a511576135c4d5866f142601040d08e1e8083294455f8041091a2982337c9ab0cde28cc4d086ab807226e2337c9ab05b210f426b816b052a0a5c76b8ea1130201140c381890036103c502848d0612187450c866f0d560c0a76bc4d71dae06847508041091a263255dcabb1db62a0255dcedb157526d601c89b49db70a4c14a82971db6061a76bc03905b226d669b817485c30a4c14a829705c226d455d8ed71db700740ee841103113b5e14a8297030d3b4e02280689577294414a829714e2281c4c8c1870072013c4c889b983423b420c7c293052a0a5c0eb81d5082200740c749b585260a545178b17150200e427081d703ba083c0ef80af1d6627ca170c2e1135728bc5888ea1137226ac1848ad29357294455d82db008a00e45288abb052a0a5c0c489a70ce218bc0bb81e9154d269e207843b1ad21aae18882b285c30b8435589a19d4226f2355c6ab091a3b4a355c3091342010426c86aa93433a844d346ab852a0a5c0c381891d42006c20789ab060a0e4c18689b480830c2476b816b0d5619ac5288295052e061c0c48ea10082006c20789a1134e0c0c16c83110d6d3b5e5288295052e10ec21e818f009e2682769cea113190b860b58a51052a0a5c17081a1030e06245098a371466010400d840f08760b9c502848d0612286418183110d6e19ac76b86aa85c3294476982e11c3e284a76cc0391a6e3402170ce1f146610f40b58a05091a0b8430e8ed789b2287476ac30d0beb0d3c51442e180660b842fa45ff806617fa70fc0311c3e1b922ffc2e1008a17fa769cac3146e00e4768c2e7008a17ba2ffc62d0bfe01a2767c61301a53b360ef825a9d970a3431281749d93103c1814a55884a07cc52a4ec78d0619b2235c42908d61a9a432c865075a21aa52bc5b7052a171452b4af98f2609343cb45ef80d217bc3138d0094af098412d85130ab9295626b8ebc94a30a5414b8a4d88aa016c0c74a45948a2934581853f15f129362a28541162d29165488a950a7a2a6251fc295052e367251ec47d0ab9280603689cd8036021a4c3c98714a20c3452b4987940228f40ef8435007205dc3168665130e29145008039086a293416b82a8930f27347638a5508920bac4c3432d899e0cb24c3ca01147a077c0a585c5149a0dc451f82d100a2261a51fc031086a0b9451f4ec7940228f40ef8a4d1d8b10a401c82e3147f34dc0bb49cd947e0d444e64ec3887a0aba760c3931ab93afe02882d0947f280401a8a3f147a077c6948a01006a28f40ef843502ed3af629e84f6949709fc4154a3f816602c45258a3f1d77))) (q (ReplayFast.packedGroup 6 0x17b217cc3e50f3d025606583ab06b2025415642b5931627dc15a83850702002c0238543019a05641dd83e707e61a8c30480ab0f390ab61f383e5051b137c1a64095802a283a033c98b0556116417882d9084e00dc15486670c02185432f8a470b6a0f8c1f385c307ca0fa4424884b108e21343908a6114ce019c05780b301622b9453b8e7d09c21594289817c80cf0ab41ec80cd012a0a340ac80fb05f2187c4bb89b315ca019c1b281348c3f0f641b1836112ea187c1c64a6787c621341f2884b07ce212401b82a90cce1854277834f09be0d3457b80af1cfa36d4066850b1b4e214a530c0cb07ce0f941d583b106b2033426f80af0699297e270851c81a73614069417583f605d252cc5d51be129261068a489497292c504820114dd292e0f781eb142129262de814709c2089c13981d6800300041544a47921629241848a589317262c5004a3784ee034a500c3e707d228024c5ca371316291601886e5148a199a36bc0310dad291631786d6946f28dc367c2ed0d9d28de5238a33809e271a514cdc905e1287611381d9003a088a501c1a102e927de4fb8a0293170f9c1f489a51b92262a4fbc3e507d20c246b889f68d9f0f9c1f486ce8ce3180433849fb80863a5a40ac81706f220524b5c3e707ca15141b0896a93cb27ec184890b13c928660ae8d1494070f9c1f4843f087a280a509c02301c5283e027806a940f02ec0714a059cbe0aa24e8c9d10cc11b5e21486d694072b046e48a5893b3080c4ec4a019406372450b4339851a0ce431149f787ce0fa421f843d1492372455849f383423b4a038c03d009e01c24f3c3e707d2297c6e48ac493bb02ec0ed49d983e229ba4e8c5f108c9273e27080bb041e076a04bc0971629271e01d806a8567012422182b28a9b1a842a649b985da1b3a4c3c417069926061aa859a92f713840ed409792160c2456b4095812a025c1464867875a219a4bcc3e707ca0a3a49ccd850199244e1c0868d8d1a1982485c3e507d235c2484c5db094a056c442c8850541241e2ec8ddf1bb2130a47cc5db053522166f586568da3057c2ee856b075e0a0c36885919c4e164205ec0bd06992006113825a851f0a9c14746dd840e05d2367c05105991afe2f183d31bc91ace1df81550b9a0a147108e4e8d37160408782728d0f0a14525400788621b34369863f0cca001c15446458ba215ac714463180b6380230ec5e50ac9159e2f085668bef109475e44218896088a1afc449059d0b86208818c851334ac0bb425f9c7a3402111c2270319088621f8e6e82fb089c0ec413d8a6e3a0208bc01b06050456085826c81a302d40f481c90c8a05da049c17f02e6024c08a80d103d207bc4ec40d1807210d40bb862d0cca0aa4309811501a227b417182e505ae27cc4bd89dd00a21082068c0b101a1045621a803913a229b410081770c5a184c06a811914fe0d3c51f8a74812710d401c8293027a051414a821b0c62024c5368a8302ee18b431586130cca1ab4154811505c2241c484812d07aa09e44854115822a29b44e88117023209fc13b8a7f09f6246c1e78a7906fa246208bc0d513a1045602082930c39024e21a803900820a4c1448297044227f45558979016205dc316861301a6044c08c8117022a0b84586822304be243447c828502fa244c04983cf0bee244435485dd07e5097e1338a66844301041498295052e08844ec835f139d088626b84350072010414a80b10d0e05dc312862b0c7e1ab40e384f7044214ec12f8a868d0f02c426b8435007205dc312862d0c5618fc30986ad03921a6c13f84f88d0b10d401c81768c6318c44e882071505191631f86248c87055c727463183e207bc4fe417d886a00e40b3817b02fa3b2a1a0c0b509b20d02310c00d0391167632d86dc86bf099c47c859d120d05fe0b9817f06be3aa4505461d852e23e42cec17b11910d7e503835f138e28145058211146e10c40ef8a0f0c3a02d450e862101be283c1338a0b042216fc14985b7027a0d44514859d07f622741dd89388c4316241a88a288c3b099c26b81c90c7e1b3427c858714650d7e50380cb06be086a2fac1c90c8a18822a5c5d70a961b7432d82a08807175c150435f86be13642018a1c86bf283c0ef80b1140a099c01b81c90c861914309835f01a6287408c85f486bf1a1c19f8341071228cc1848a191ae20c64511836114250b861498295120e242413b888482ff05fc503835f05c2271c0208221048616dc14a85c50c3a02d450e8353146e288c2b08541104d18764e38041044218c450e84d9038e18fc366861d146e0d54514830d146518c6020822106a628dc26b81c70c7e1b3430ec4f70a82288a279c08f092f056c70a435f940e010411080b1006e07941af8a1d01a2183c31f81c709ae28dc201ced514650d7e0f280370162010411084d91d6905ce149829502e6125c30e81df06be28dc10784e1138e07743598015003a271c01b80d10c22198c15482d5080601bc4c0440385ca288a1afc173146605cc75d8a1d092e18740ef84f31372271c149829503ba02bc00e835f049e283a1afc03709aa1b3436986ad0cfe199419f82a906be0b5420186311465100e02081670916103c20182d10886284a279ca33140a10242088ebb143a13540ef804102ce12343428005141e161c27c84f30d9a1b3c33286230d7a0aa4221849d0612) (q (ReplayFast.packedGroup 6 0x2fda630cc6117d6066c60f4c618342064c6304ebb885a109c628444f889e35aa6acc195168d2d660198d58968b2d640ca8b449d6f3adc5bf8b33032a2d2275bceb7185e066c5f64eb7832606846334c6f96d6306c0c98c5c98af09dc75b4c0191ca21fc13b88da97cf317465c819b16d51d9e3fc837d0ff91d8e3b1819b03422f9a3b1cc010326315a3aac045008631ba126c7670ec61d54126828a8a2f145c21c4ea19d4237aa156c15905593ade07c86429bd737ac41f4e1f9c3e1cd275ac5db05413aae2ed84c095772aec6eccdd9097d38ee71d8d549d53037c10e4ea785460bc2750cdeb02ae1f8a74cc0c706b515be1d9856e9d2f15ac07d83b7071d3a0673883d68d430ee41f940c58baa0de435080c49cff1ea43e64e7d879216626f4c15d1bd115be2e882790ade37ec2c94de9877637a23d4c7a90f5609fc3de4e6f8936164a734c13907f5399e13d827d115132766538309193925562eb89549207024404789028f5309e414287a891430ebc4504e5f978231fc0f78c1287eb057c1fa4e4f8d5e163214ec5dd053939063c8879704a61e9215bc049056d2be657c87a49c7b350c69644b38b8212cc1b14e319a86273c1ac4e29802e0094043405d857a01724e6c011139938860e784ec855b03e41564e1f8e3e093438a49558b96255270cccab05b232e270ac27b125d381e0e581149c0b25ec6a1835a926f09dc49b486984f2225a42ec86f10d20de442e4e018936382a6f8c4e103b125462ea85d712a12096412824d108131b6022804318d937ae0af81590fb9372617182e516fd371666b82e716f5369e22682ca8973101425c4d9b92b2229413f89329b2f22a41d8894e90bf217c73f45058a0a36c2586cb851619227613a828105062272695c4e11a550c7e18f844d05e112e620384b89b0b12441814ceb88ba2e5416d8cea9adf01f403d81529aaf0d641ae84df0a39350658c83569a572c641ad4a7d854e29f2694c0e50481280e0e88a0286930f2c1a44d1587920442686c67d0cb133a611e823b01da35aa673c34506e101d60a08074999b0ae41b64c3f807e038a61dc1cb04e130d60b6816f0475111622284809777111423f44b385722c021b1c4b306c52e26277835a86930d243304b85854e0a8c1b64b1982de0a9c275841e962b0b6c61a4b0d9a220dca580c34506d92bb62e78aec95ef02940a9429d82be0a0414e4aed87720fb2156c2ad07dd212e2b7867b10952ba61e68e0495cb17541fa4ad781e20902566c5b30b821572156cd6f05592b160e5821a958704dc1d24ac1879e0d7214ec3bb05392afe2ee829c957717641f64a7599ce29d2558cd2301e52aae28d8438856f110c15b4a9981e208fa54bca9717220b5c5c44a9785b60b946744a95806a3402546c057031929fe6a182408a9b17542a64a7d868e00aa516ca2d187e0c1c6264a7780b635aa533c05714cd29d65c28b8e94e30d3c1b64a6d809e01341204a67845a0632530c0bb03b119766e28d570cb92926060834c8a9b0df42a683f4945b0c241868c3a940b0bbc03946a18d420fd2501c10304e127de18d8d6893e7135c6ac49af80a20b3a4cac409080a089c111801d03b9168e0b685a281a31364068424f840a093a4c8c1fb132125de0ad8e18867f057419f49758852280a0bac03502e901c621380708acf0a4c2b3496b84223aa2425c0991c8115be07e856e9093056c71847d382ba366a110c19b044109ae13f826a8fa3055c70346c582d21b1232ec5dd0cb91ca61f28d0c8e4f10c4449472187260c12377c5371ccd1ade22284470b91148e1e586b6844b148c11246b78686198608283a48c3f016416645ed80aa054a2d4c5a9177607a45d245a9840207ac604454384b20622257c041032a064454a446589ca076a1ecc16d054611546b6438d8e4e1ca420f438b82ae056c3c640c586f203121c2c30d061233321b2c27504ee223a104c1c304110d8e257841e867f023c7398dde8517177414543138bbe157215ac5130ac50ab60ac811c818b175406240cd840e07cc504407185b2375a023c3e507d2011c58083091ae22b32023c0cd08b2011c4f283531316291c15580711b720bc2038c9e513160b645238071056a282451082ad06c2136405a86ee85f319fc19f42b5884e00e4154865f0cce19fc30089f3135e26541b08a40855b1b944c240cd808e27945238d07044e242c0668a9706122a32066c98b08b2011c4f282d906a6291c6838227121602542e185b50aca03345108a1b12d60e2c1aa8a2c819b151421389f70072067c5028e98812b2c0448583091599011e023842713160b6404a8a7d016236d40f78a26812b262c16c842712f22b9451380b31b6a08045514067816602c453b4047948e019c027805f13160b6421380370552198c34786670c2a197c33482b506c2011c1c38545012a29240668a2114ee02c40f78db4819b292415680af149636d204aca8f00d600541564047948e00dc4c582d9084e0aa4333861506c202541b18379008d025606a80cd03be02bc05882ad14ee288427081d903f6089c547404793160b642138037055219842f889f708ca1764033865f0cd2291c1f28159012a04cc02386b70626024417c83bd07621f4c28587d085f30fcc17c869d0d260e3204ac15900be0f6404a83f30d3a1a8c349860901560be407d838f0b52) (ReplayFast.packedGroup 6 0x162e76b8b4f0b163ada3c2c41d08160a9c1ac8f2306ad1cf639e87888e7f00a400c82a706b20d5c28980e28e7b0ec43c246c18d820edc1de87808d831cfc1d7873c8cf7380c33d86c09eaf17a46f24f5583960852791c0df0a393b8e2958b849db3182c0534ebf896e0a8c15280a306453a960a0813902590e8e08283a299ff028c67f4e9383963d0a733c47d1e59394624d8de09c1b0a140b34df382ce22747524db384ae21126cdcd9b04060d9a6cdcd9b175a07b45cf4d9b83d608146084d538396098a2c9c2790b252efe228852b1d7d2bde6b78af6977310d476c4b039cce20aa57ec21104c524ee2968e929173177c2b2489b9b3622e444d8285127522e613b88b88cdf101c3374af3818e34b2572c1fb13692b862e085b30ac9142627e8509083d2b5e422827d10552b2677187f8956b114429582d28c43099c31081ae936b10d44da40d38162034a550c52b06e1093e07d824e94f3000c2408cb894c705745724a239b66033a4f6c53715ad192e2bf827081cf09f40e18d530c96039a443c043110d22560dd81be910f065c034439989260e641824689863211da336cf230cd90206040831d06010bfe1cc82fe8c47133c24344438896345a220c319059d0e3e0f88203040e2ee21b3c36703de0804646436797ae07a45df42699be6029a07cc0f904fe0472127c159076235fc728838e82cf221c44e8e671129034657e80d102e629e2068ca2314c610b401c809302ce034458141c780fe021a068caa104ce0d4c0688ae082cf298c0b38309061a2b24579816b807e01fc095808682cf27b4246842d008205cc53c84d7016207cc184830d02d62b840b386cd049e2a820b3c1670c7e19fc31181c703920d045208443088209a4706868906cd05ae0f980b109ae1234216804106120c345648af300fe0e4c1808319156a110c0b5826715413d4e27281dc88cf1734233472186ba1c841ad4131836a35aa056c36b05a5029e053813101593d460a082708c87174407d83b70c85073e298823f0482073c1314e6f8b9a39ba6eccdd91bbd3d3e29685649e9b103c20b81db19d12ac655881529e97095c4204f49881e101c2404f47882a10342404f458dde27dc53b4f438a5a08f27a0c1cd04713cfe21f84689617056c3d04ad187ca0fa46b88ad106122c2a79ec3e307d20cca6b2c4cf1ac939961de81591cc91a560828161078e04b2344c6950d113cee26785649e73143c27f841e821b11241654109821a0422793c03b1e4d3cde33482ae9e6b15e420f82fd074d353e2958d4e9e6716742a44f319526137c26d8f2f82960dc2084c109005515e62bc857d083d37462188dd08d2318bc348448f87c20f7403c848f05f53cb62f28f0e9e57179c7874f2987960c1269dcec30cd234ea6e8c2a91ba213541ee83df06753c9e03f802a9e4b1a3c3364ec387c20f7c7614f238d1e0e02790c3dd07be02cc19e4f1f808a0ac278ec1df1d79071e26c81c69e3718bc36b4f198b0e10ac24e4abf82be2afa78bc4fd0a120d8a59ac2950a5a172223bc05b1e2d11c623b8471083d2c5659a82e716293c5e22a82ce966b2cfc16c8b349e2b01943c84eaf8a660dca5f0c4331d5d2f765f0830717b9138e27384e30b910dd629785c909ce0dd2789c44b03192a4e26e84db0b9106ce71b8d5c813302640d94a9195262a440a94e3b8bba057c71d4f118a52149c20f4e8b82b63a2a787c52b0ab93c3623e861c9d173a2c0554f0b88ea3c2a327c5d90c9d3c2e23d8d6c9e130bb471c4f078a560dca782c4510b913c0e35b847e9dff3a7c77f48d588ba2352780c16d037538be7178240851b0d741468358853f056c14f4eff928609d449a4efd9d1602a277dc4a51bed0bfe24982fe9df316bc2dc85609def142c77ac3d50b4111e623984791ad938f671e8d3494ff03c43778d2d13ee29fa779c5190b413bc628685a09ddf142c1894e1388ee11c46b644bd808e025a06ac5db1c260a6a067c0d5000a033a1c8c2f5094a173424d83b30ad612f436486510cfa0e4418ac133062921de13c88769d7721e4475827f11b122e613c88b89d4f17642e7895899cf118425f424f8856093a580c4351d7525562ea895495d314bc67349518ba62542282c5710a0912a62978b00862f12a418b472780661c9a4bac03112e90d262bc8348940715ec5014a998aea2ba253bc537153127de22a8a768beb12444fb416b82d617d218fcea7063d3bb628c821c9dd706640cf8bf49dd3317c65f81951839195631986549dcf0ae437743a582820e926e7c431006e373c27d47678ece1fca765c25710d52d3e5a78ecb0342064c63a4ee598b62d8c0c98c129bc317646f084c09dc71ff41bc87f49d573aac75a4ee1839636fa76fc28b0fe13b7646f828b11dd2d4e5a98c211dba2d025a9cedf1dba06445a94edf96e2064c6314edd833a065c5fc4edb971e2d340ca8b3a9daf3b5c63b8c5103262e6276bced7168206545a94ed7834231826e2cdc91b8937de7558df69dab118c230886e9d571b2c7554b4f969e2cf40ca8b9498cb06740c98c649d9f065c5fd4ecb9896066c5fa4ebd8d0a34de21a80391a6d35660c0826096a32d441304bef987a066c5f74c6197f2066c62849f3806627ca5a8c22704352cae5fb8b51167e2cac0cc8b3096a331840cf819116a131866ac8b6e97ef31840d18197033a)))) (q (q (ReplayFast.packedGroup 6 0x3d61ea8e4480df05bc0b6806f0486095c386871280df1bc4206806f0dea3552037c6fb04ea1bc4206873900de03d40bd884902b6180c304863b0cae1b842d282a081eb10340478e29002e1d643a883d306563bc43ab84970eb501be39c86fb04ea1bc47148017004a106c09a816107a60ca41818a9900de03d407e812d01be1d4a09ac0170bc238a46b0806f01fa1dfa037c16f02da27b4037815b0e5a10340478e29002e0a440b7816d07a6391469481348df705bc00b8dbf0e2d0f162f183c48deb1964305884889e714b477743a183e23ac21c7c659053101be1ef83dd0ef9005e391840d002e13cc3a24017802e0e3c03787710ed60ecc17a8769081a06c40df83290e621db2037c723081a06c40df8017071e01bc37a878305ea1dec19483a08deb09e438b406f881a06c40df816d0e660e8200bc723081a005c03784f38e9a1d0c27986f480df1ce42678017071e05b41d0806f06123b5a1d0c7230df61e1c39b83a08df71c041dc83a18df6389200bc7450ee21ce437e802502da005c03784cf010e0f1c2c5438f8e4610340d8816d0e4a1c141c787450ee21cec3ae81bf00de0e841e384cf0b150e86206876b07660ca44258768871f1cac20681b1004a106c0df838f06520c0a1c7c06f0e6a0cac267873d074209e41c7473d82da2cdc5a5819517191cae395840d036205b43a681bf0e6701bc2678eb68e5710340d881bf0ba201bc206816d099e25dc75b86f48e0b1c8c39587330e0a1e1c13c87608e0b1c1439bc3b90e6d1c1639986fb8bba057c206870504f2394c37d4705881a394c3824739881a06c40df47358e9a09e43a146fd8eda173c1dc86fc8e571cac399c7710eda0ee43b887318b9e1bf6206873d0df91cae39587870bba10344bb87048e571c8c39583b90e031c04206472f81be098a389c24b0e251cae391840d1c4a1c063b084f30e011c960898e288e4705bc13681031c5101be00f801700dd1c460cb8bf28e1b345c399440d881a1c343888333037a1c3238fcc6319860654610470b98ba065465c470382b63ad2368c25708be0cfa206c70d037a103224bc0650c8d10363888e290da21afc20687030ef21dbc3b2878b0122125a206ce29081a0f440b0812d02861c2a206c16107c61c4414b840d082a04ac08f8e590e6e1c7c74684808e3f05b42c5871f094a1d1a38fc16d093617342c587470dea1d14048815b1aed1c6674782628e2b056c77d429f84f20a7a388c0a3096e3c02385cf010b66379233dc2f50cf501be195806e8e0f0eac7ab46f399c230b40f88c888da305bc33a467d98d630cc0c98b828c9312c40dd46478bae3a2a27bc2a50ac614b412d400789ae001c27b43138032142c2dc8f0b062516460cd81a117e510f603f8e16883b14a422b4413806e02cc49c82a8853717442c8829a88170f5c14643a3803215ec2bf847087431d0c37d80650ebd0e3e3a6870500ca1dca1c6c27f123505660ac815702aa1f1a19fc5db11090c5616d82d916fd0a9e21882a8854b179451e42a396ca0b645b7424d85b60b9c65642258a5a08fa104c5771b61070e1c28cd1060e337a09ec67f148103960a483228113109c038843d1b1100a60e58212804f19f432882f5062a37f2010ce4f0d3d0066044802900320a8c15282a70042009c09e8b8506de3b8c2d885b902720fec1d0841306ae0d6406580e501c6077c28c8211071e387c75e8c1c81cb0a9c010802706b23b8c06f8785004e3b8c15182a7027a008420e802903b20d5c6cf84ef1a12009c771873505460a9c013836f01ca04f438a87110e32070c11286490c8e082413a871e804f009c1c68021049a1cfc1268021054e1cbc19f835706b21464392433f8e3e1cd439c870706f61c8c19587310d661bca126c021049a1cbc35f8784849b3a3c397402780420a9c1ab84ef071a1d3c39f850b0a260e8c39c87110e561c7c36882510e150086126838d0042362c3bb40218042009c3bb873107561bcc19f840b06651dde013872e8043009c126838d00421cbc3a7c3790e690086151847d0041009e1e880268c870a14321424d804e0f4415182a706de04f45c28ee3004e170415281490b7205041d48e1f05460a9419183ab06661c7c0de8525051609343a7878110961dda013c0270032021a010c02105e1072626c81c89b2717447454d8b86ee1c8a387c5db09851066048815d1b25104e771872f06fa1cd2205cebf0e1d0e3620e840b0832104c1c6464d833a26d2135c64d04d5345e296823a839302d413381c90c6e362a33ac10304d90bee66382d919ad003e007867505f52e2e7068df281130084044840b08260a8c5c58d1714e93d460e5823b047216e47a84f5999de0c2467b4b8b81121c8a392c0290032038a37cc1fd13691bde21a8d0081131c7c5c58089064a0a8c17884590dee1bcc48487248def0a8c1788b8b0bb6022419284590e4a129426186c90c161be47ac86f702b639327acc19d054a30e41848c4897170a8c17884cf0e611be615283f597160c245c8408985460bc426787310e5e176404483f50e3d02262ec82a305e2116426786a30c121ac4261849f094e0a8c15283331d7e0c8c37c80890e813c8e2dc859a9ce70eb4425474182ba02a239ec08f02ba1b0673983f2871f1b0439e874086cf0e3c1b34e038c121a8c1f94d939b260fca3c4c22f0319) (q (ReplayFast.packedGroup 6 0x2612033c10d027e1dd40a887db027a051c066875115a21dcc4428a3b13960d3c106806714421dec3b78db50c1e109c33486e4828f1d44568835104222bc451d83610eb904f609f81510fb603343a88ad10f0e1dcc0a38a3b069e0834510876f141204f430741478ea22b442de83e7028e1d4c1a78519041a2184138882f102a09e441d4815819a2a7c4ed84351ba51d4e06689ff06b610d46da89790ea51e1e06682110f0d1f6e06683e307ce1bea3c3cebd14751dd60868151019a0f8c1f386fb0eea037c1f184ef0ea22b442de85b507ca1f6a3bacb8909de1d44568835112f2086a2f9ca0903e6272a196c4090901054629d813f02a21564442813f019a28ec26b8b5882a304fc2da85c30aba1d44568834f012e03342f98a210f0e109c6e9414d87c60fa4196413f87c60fa416a82e9065a025a086c151029a16d41f183e7027e051c2e1899b0eea0b54548885f05be15940868a8a8eeb1dd440a8a0c910b033475e4869834226d240ac0cd0ea22b4421a8dd3151e0d3c4bc881515391dd63ba89d690ab00c40c989fa8be7033404b84bd0be625d23bac75115a2283406683550eea212e16a8ebc902b29ac0f9c43103e51dd60a8814d0b6a0f8c1f3813f028e170c2b087748eaf133c6dd45f9819a221c2fc85fd0cd218440f88a3f0eae27823edc59b07ad1e2e70481bd1b751d96147835a8ebb271402189e68e9f0b541718097021a0b944d246e58eba025a338c67103e1010e0188e871aea010a2f9c5f30085079e0ca8bb8819b1d445688765019a079c100878483cf1d940f384bd012e03340ca8aa305c62ee2066c7650dca079c04b84bd019a0f9c1f48a210f0e289c01b82e3084e0aa432f866903e226e450b46e58eca1d4456886e5133e2614100835512fd1b963b2875115a21b941aa8aa3144e08044f246e583ce025c1748765097a066c3a7875115a20d544f286e50a11079e3b281e70ab21dde0ef82628ee30b945dc47658eee28ec55782010eca2a143b889fe8ef30b940d08bb88eef1ddc3bc40438062010c0c980688ef31d945378a11040e276c3b8c0bb03be1d443b88ad08eef1d940ef875115a2080c1028a090ef2272a3b8c12b187d03363a88ad1066e0d3c1a880cc83cf079c3b88a9d1512080c50647718eee1dc23b2c76503da07ac0f48a3b0f0f1d44568878586aa27923b2c1c114961d92372c6010cce1b923c1c55904c51e0616f876c8eff1e843ce83790f491d960e087648efb004473047658efa1d94508477d8eee276a3bdca2106c228020f3c2430ee21ddc0f381df0ef607f40fa8aae8ef71d445688a090ef300fc0958a068eef1d441aa8ad08eeb217c54841f383e637323b9c037006625fa3b8c7710ee6275c0fa89da8ee707ec1008a888ee328344e581f714211dbe5108a3f1395079e0f381e314751db61b081f11d8e29023b5c7f304a220da3b4c03d01c51d964ec8aaf03d22a123b1c44b09051d862ac8622821b0f9c1f4810c8ebf00dc511475d83e21d5c50b41f186c217ea066c3e507ce033414781f113d51d5e1f383e908921d7226bc4d509ae1d5c510475d85d60b2a3adc3e707ca29cc1478ac68eb314ec311475792f228223a6c74d115d1d4e0588a8483e32bc41038a20819b03344ff89cb03e2274a066c0cd150a07bc51d4751860e242c1868ada8e9f010c022898a8c770ee414544af895e18ea3a6c869113d1a1e34387db04f21f723a5c0131abd144601d8e568a031444280841e8c7f27dc377462190ae0de442a44f989ae10ac2c3848d09f21b3468e863f0c411ce634d81dc81d71ce4075836e8e930ee41d989268e8f126c75540f982aa0efc07c4745869603641ac45ed80b217b23a1c47b08ea107a2c7c5cd09e2094c2c78e2711f1043e0878581187513de1dc8d7e88fb11f427b473f986607cc60343398672346239ec0a100551cee04280830e0101d61a18e71079201d239cc36d0dde14bc0ec402787661294013473787860fec09c8e7088df0ee4728446d88de0ff42364509805e01a2226c44d1e09006600c85088e6b006479c473380323c9a398c0191e6915e600c857882130064084410180320402396c0191e151cae00c8e128e4b006478847238032386a38ec0191e2d11e600c847888e3006423844b3803212ca1b1c01906c51c5e00c8e9c8e2700646ca470f8032396a255c0190955168e00c85a28e1b00646bd4709803235b2382c0191a1d1c0600c8d1080570064015441f8032107a37fc3b3094a126c2e6856b004e1bac2c646fd8a5a29fa37dc8151035139e273839506991bde01a8eb28de32f2c0ca8ba08dc31d8c5a28b2c8c770104517819914150176204805c8b4b056c150429f8ba20a7a2c9c5d10b25125e253870e88370f9c79843d38aea39f21c2c0390ded05ee12c8e92815b1144056415f82be2c2a09ac0e91e8103f62ee8ea680df00640d8840d1b8d01762088d2a803f028402e4017802e1ce407e83290e9601bc00f816d099e0c9c0368eb6802f005c39c85e11c5235840378135075a01bc712871c81fb01bc7148017004a106c1818a9901fa04d437d806f081a39cc1d68e250ed104d6206876b0dfe17744bb40fd8e72005c714841b004a0c0c54c806f02da04d407e87490e661dfa09ac73900de05b43a387330ee903f6714801705ea0f54037838519a101be384806f0e39) (ReplayFast.packedGroup 6 0x243643d88f3050a237a46ec8cd10f623bc14e88de90ef237443b489995b620d21b2c89906ca246413d893086cb0d9414089109133228c1b2889891bb3aec142827711b921de440887710f116a62d48bd3185607bc64344ed87ae0d442bc84ec873b0e741eb438d871a24324f5c70106e124d613b8934895712ac4f549ff93fe20da568c3b915a103061ac80c10519139e273835c95bf222c48a828512412b6e13b896695a3173c6d68aec8043173c01083f2958f1cac1f34ab18bc2167a557c25104ae206a551c50b1dde16e46d84a9f8b76167a54ec22b0435164676d859118e2064c6234a99809e1072549ca93033a065c5f64a93966606445a44a9195222a4c617819d16fd2a4e0cf81a316652a466528c1303422d8a547cb251762064c5d14a8b96fe0b745ba4a89983632e40d08b6a950b06740c88b4c897b05e40c48041097926ce22689b2874717942638553074518fe31f89ec94ff20dc12b8850877b23cc47783bd10f521f61d683bb10f9292e1dc8a4a820f09cc083877b1bb929ce14a870500560434061824094df09840ee821294d72db465f81a1183923e62d188f891b7239447b88db10fe29562eb8c5694970efc43f48d19192233c46988bb1ce623421bac3751d5e107a524ca4904a209544214a499492206a4bfc53312fd292612b880e948f0a4c0864019802e00642cd4a4182a203041ad4a3d847e354c1204a3b8e0a0982517cbef166d0e6e03f839b0601289e160802a94473b2c41f4a219e8a217a50dc4770596187c7444a1793da11dc3774a118fd61fc4506c2530ff9282e62381a3167528261dd828a940303c429b81cb0481139e273835a92cf1a1c3f3490592ce38fc48249ff86fa210a3c2c7f90f0a1fd24fdc493064527ae24a841e93cf15fc2bd874293cb112c387892293c310c421a842d18a925e6138857b12f1276e21b85f30a39276603f832289c717cc271835a93af0c1c67849d38b8216cc2b049cb95e634d24c2c293027a07cc4c249c58b8a052c1b949b98b7226e2450c3bd114126e624a8974936b02fc3bd49b3808e0b424d2c9750279267e5c882e719ed266e25e818c931708bc09e40eb9a8e03aa064c0c9005526162bd841e92ff0afc22b49798afe107a4bbc44d059d25d629a8531083d0e9e08483a692db124c09e49658aa2155c09e454596760b9c623436b80b20daa29fc9650a7e33942a08cd68a7f14fc2a28cda910b0b5c1718cc8862b0c5444249659952329429e8ca092bf02b4178478988a61e224a2c50d1273177c2cd4923831a0404382810c923b050c09d812c923716e42d7855e922f04a4091810c92172d4413148f981e60432442ccc905ce2dd2434cca9040e2f020ffc1ff1865216605d802a8b331c242cc4825817e03ca36ec82510dd10ce21980350db920be217843317c92056792837e8fb71a3c1bf47878e6a025a3c2c3770fe51dee27281d88eeb15e41d343a385260e8c09e47739a8637e4147476f82161d76083802a86d70dac72a475b96f60b6c663473f86ce1cfc5d1475386f221623a8ce6d1bf6370a3a7c06f03751c3e02b805302191c362188dd68dcb15b413f8e648bdb081c75e4047808e17b2371c0471cad14460238510889b011c22646cf808e2bda35bc0471561183e0238f5286eb011c1ba4465808e11922fdc0471e0517e60238d6e89c7011c27145f3808e2a4a2e4c0471669170e02386b68b7b011c6c34567808e159a272c04709c9030602380c08b6b011c38745a3808e360226bc0470dc512f60238da087d3011c2d143e7808e35e21f2c0470e190f8e0238d2683e7011c6a84153808e34820a8c0471a4504f602385c8821b011c0a940cd808e138c52440978e4a158204ac047023e3482033c0470bda0b3a023c09500ce281408682d70ea22b442de8097008e0d3c1a889e5019a36c479e4047821a011c1b082d7110a2882066c037084e03343a88ad107c60f941eb811314450436086809705c6262c0a8813d142d05463678066827b03340ca89b4821b0fa403382ef07c60cba023c06707c60f9c16b813d02a2011c4af82ef1216025c16b875115a2043425e85fb0cd2197c0388784821b025c2da83e307ce170c2ae8adf0a7a25b2023c2d7027a054403383e307ce07cc086809712162b2450d819500723a1c52380470cc636e41ad8adf0d5a279419b8a550eb504361f383e303e6043442f41f385ae019c06685b507ce170c0f985610aca0bbc289891c85f3013c70441f3819a0f9c0f9891704861d44145413d819a1d442da83e307ce170c1f4892312ca04f4289856104860a2c4a241f380ce16d42e18513140a15720a8c3e707ca0bd442c413d87c60f9c1f4813d12c9051e16a8622827f10442048482827b0f9c1f48620821b0bbc033c067021a26ca033c13f027a019c0a3819d019a26d209fc067028e0674066813f1369051e3a88ad1028e272c1aa8985144e04fc03380cd1476135c2a08b58828f2614513813f0ea22b440658147069e25e42f98a3a828f26140338a27028e025c01780cb027e0334510876f0166374c2fc860f07fe1dec17c414d85ce21a20a3c0cd0ea22b4421382e71ba628841a78979147607cc504406780ce04f44d98a270062051c31686651d0d051e0668684827b26cc09e82e7012d019e033810c827b0b540a6410d821a0b5c3a7410d910a))) (q (ReplayFast.packedGroup 6 0x26aa476c4cf09920b54578897f0a36141c28c834f11d92bc62678a9d96562b2456d48ed899e0b5459588ed15b62b242e28f2e953331ac3f848ed802e107c267832709a2132417882d516562b6c56482c111da2a6409e83710afa1cec1eb4a998b72257c0de86cf073612aa476c12902c521ee476887b11be190c4794a8d8f2e095c3d24a8995e620e2542c9ff010d29b61868ca6935708544d5821c9417035c1f449ff80fe1252463c513048b091c12288c692eb2bdc4014967802e0a4c4c285b9095613946ee46878d0e259c4228277106911de4228cb10ffd114623b845092e30f3c2d045398a32284218fc31f0a720bc24aac449064525460508e089283170c20f4397872e31ba30fc975047d114653b82cb0c3e114411f419797ce065c4a88b4c896f12dc4a041978332065c5c749518346065c6384945861233b2390ca891416067c3904941814606ea10cc219166e07342734539827a113429c493f92ea08ea490cce91b3923e60198037164522be427886988be2142405c43709011f6e0a181ba8ed3198c29e87da89f7064c62d44f589f60ffc27a4721833a2e3a123c247101e092c4054397950a0e5a388cc65184518ce704801d1e99181e6858a8d1e0d114e3188d2d1a160db41b78453151913fe17282d716c91316296861c88333d140c389f7031203bc75743978e222cea061c0c304e50c6e4348c1285fb02fc0ed42978d3635720f9c9ff107d073e75a82a112a225c20d4c3d706b906964f38ddc824f22bc4a18287113d034e069829504b6098428980d3052a09842e2829700e60a940df40d380e6049c130826303e6146c069832b039d034e093826303e6146428d820d15fa01cc1308243039e12ec19381bd03be01cc17686ef05aa1d2c02f803b127e021c0898ebd05fa1dfc56480a70c0e18cc0d281a9087e034c1868ba7083200dc4aa89d081a72eac61b8c0f006e034c03842fd98920c3462241f3824e098c3a58721024e098c03982ed04c21bbc5f681f3177a017410d41f380e60bb409382610dde2fb427382630e9607cc26484d1153a04f20f9c4c5037d049e5f681271d1e07cc2a8851304b61da418d41f380e60cac0df85e717da28146638f0f0aba149c4908bbc824f01cc1768bed140a0bf42a885570a2613fc287825b072e00f469e812714da06fc4bd84c903e62a621cbc2fd0aa2144c12d831b80e60bb43778bed0e96281401d893f00d60c6c53642fd80e60bb45f6874b140a0e5c12d847d0dde06fc19982fd09890e5e3a58259072e1c8606f8e16872f28140398c87159a0bb45f6874b0e4206fc19384d11e5a36c427183971616058c47c85a301491c860de8333014633fc67887208a1b14346438944927f1d2c01d8b4b010d24865f68a05007a08446dc806f159a06ea481c94108be24fa14dc29b10a522be1418281115d23e61ad8c5707ae2bc447c46e39d3e3bfc490412780d6013c5f6806f002e049a310c03b14661d3a20cc6e3107e106431046e38516240c74541cf946606fc5f6874b002e00ec382806f039e049e38981ba824300f409381210dc533c62078da30c9124de4b38285126d3386105805c8e7f366c39f4cad971230ba654c83b06f2210a1cbc35d072e0d6a47cc34311f1315e289835c8b030804342431b86b20d7414687731a86160418d4bf58b8226e236dc4050db5244601b8dd4817f02fc4884a4792fe1c224fdcb9d02322fd24c3ccb7061a32ea4abc5e71e9d1fb6296855c848b1fb412287f08abf17142db855e91cf255c473491f995a3862262c91f18ad0c6e52b84c5063632a248fc35b06ba1c841c9898691ab030c05f8a4703ad233640d88d5119a117c48f48d588c623521cbc3970699207e4b6830489d735243068e8485fb00f4035804b009a2fb43b48db9002e096c52b852d14da0bf428784ff06c62a644fd896485fb3c1c21c8acd0aba10741918d0506ae13ac1a682fd1631091e1288247103d337e248849307ce3d224b6c49112d9097e214825e8ed71dac4084a119492284266dc5c91335334605d8e98998f2b342f38563190e172412d44c594ae25921bac4c506e932b617182d7195930ee1dd88ae92af118c61d895691cf30ec4734cbf8b4e38aa4d7c3191d9226ba4d2c295134932c612588289953361418183010afa2592645c7fb1e9621ba644c40f080e120a280c50113a5321e2dc85af0ab90cb6208832c98d71fbc13c87fe98c7139c1f3492f850a24ba54cc01700d62a6420f4c5799fe0cca623ca7f0fe530ee230845d11d1302e2dc8a3c97df25d43914bed802a36925dec35d06b60f0c1a64b89971208040f48bbc9713322c0f78bd4970b3af462349d1884e2744154473986b6086c0638739069913e616f8ed283db07b427c49b5829626d25acc4e10e711d161e5874480bb105c02e40ad80b202b2581c017083d227644e8b0296a3174c6f14b4b8252048c2884b498402080c5e74a73814a29ca5a2c69b051d12ae00b84aa966f086459aceb906b52c2e1ad835d07960d32511c20303da302a32eca230ff10ab63ff8a4b1616197446c82ad10f12c2e52588da95ef095c4044af384ae215a578c3d7072e0d6a3bac3a906a21dd2576c239047e05bc4ba4723986a1c8a56dcbb9183529f61848cb092632b245868371058229f2488c0c3021922663438898877b0ef44778abf11bd) (q (ReplayFast.packedGroup 6 0x4dc04a44318506163a003c431000d00662ef8018910b07e45038c8487d307e45308c848027004c509412d81ba036401540c383b2030c0eb40ff825a03fc082834c863702ec53084e903a908160bc804107d107fe1dc881c83f3081444281f903fe2e8a0fcc1f903ee2eb2102c31b1692308c1028ba0933b0bac191497f8d0e25d675e8c12911b2ee4609488583f607d40fe8bd6847308ec11c85b11cd1201e03781be8f7f0efc40347af857e0db23d4ce7f0f521efc13b87ae89db04ec276473d875a0eec44644118e7a0cca17dc88505f5088e0be841104450ea614981d4821304241d44647811e191a399c01715021cca4b7c0b902cd257e0e58c0b1bb9201e1da896e86f3201c1bc88089287050c19148058b4e37821bcc379100907265dc81c9185524d6019803716390ab643b8ac9055924be0418915810a00aa487c1790082282a05cc03f187e281c05c826c9117243c48a8277111524ae3188d2d14992436668824091eb1a6c08a83048fc30dec3f0478586f61e723a6c74d0f0a24bc132827f0e9923c614288ca91db2e6c0c98c7891b306840ca8b549187230c61748d59d7a231e5998c3313e6301a461cc2b0a7a30ca460cebd185d20d61928a288c7b2b5c13a828310690ef60ca8b1e82cf18f40b3438d877a049c75b416797160e340b3473d813a0c8a31ec63d02cd027604e873c912f09d444b489d968a350a43ec0bf0c1d115e2d9845690db30345f4819b165d216e4218873050a1f92418cd0b03162692274c4e90a491fd638282408fd316ec52347b79bba09b42d7813707f51ed65dc8c2c8f0b24d44a146f58a6a06fa320c6411d691bce406881d04f2203a372c45f097d1b2e3a4892a8bd317a437946619686314c0cd8bfa88cf129423346418d9612fa0e4cc4117fe30e40e48c08868330a41a08c068c7b0a1c13d88348bd3288c62781e91929169646a81d88a6b12dc6858cfe81cf208c42d886d1062039c431452f84ae1f92249c4931ad113fe09481230d9d068e0ce81a318950ea62bc83a889db050c0a789b2877b24341de44e594da328a165c7090b35019e023810d00ce027401542a389c2345a08bc2cb059a103c08b424d849a0a8a25eca8d0f1d0dde27f837716d512ae4ce89c10b0e26f2228c07b13b1106e1848b66883304ac70b437785b632aa093c12715bd0d2e1dc8020862f0c5c1868a7c863f16e422b431799820c1c6594219869619820a5c83f06ee20ea04cc86110da0de44394029862e052c26781bd13ee0c7c014809914ea311a04cc029099e052c0de831f08320c5c0bc8c4710be0ca404c87f506f61ff204cca8d151225d403280991db218f2014c14b037a27dc267802919722dac65d8cab006610b43908ed1183500a6267814b037a0c7c20c831710be17a46a6841b099200a41108d4d083205e402084e3150227345de8d6b0db60f3c1e2828c805310644fb891f10be35340bc8041095604f4014885f068a385c21e8c9d1c0e1a1a014cd4d083200a410c8519097a160c22844bd83be0f0c1ac839f1d7a28b2255cd4d0a6a11464e68d6a883727340c3431f8bca2b846c785c909790c5e0a584cf05e20aae0de89f684432a0461f41718f662afc3db414b82e2052c2f284cf15c2363c2e488c70ac505c60a584cf037a088459584cf063e05c419587f282e3179426785650a56158c3c287f105e20c9c28582ab0ffe18ec2e887b7118623d42d28d0d062d052e0b884cf02960cac36f8c47083629d41948450883705c436f84cf02960cac2f48d4d1656311c5088f511b9221dc1a2c3cf1de505c60a584cf065606f4595817104432cac1a24171863e23c446f87b51182175c0a6c6f50b49052e26781bd029605340b880170cba284436f8c470ece1e3c53a815d08a2132426883191ea2371455589b9032e106c43b83d310fa0fbc35186090e82023c3f44197810a020c3914171832e288436f414d899e0b540a581bd09762c045958a110dbe077c10f8f4515922e140b88469087e2d340a68bf282e31ad435c86410c5e05c45f982211675106e508865d09de146443b8e791b521ffc43c86e511b1052e267814b16561d9c1a2ccb916d6306c1738bb8863f0b8c1728b6e8297133c16a81bd02963d1454e414b863e052c26784d109922cac3f58c8502e633443bd431f8296133c16a831f080e14540018b2b0fd62b241a28bb918420dc61868c1c868b0c9c26884c9037a0d3c1aa82f10582005c6b48093193a0d142dc8371028226d439d826d11390d1600b813d12be0d1420d812902021b3a20dc16306d317e40434345802a02146f88ddd11390c7e0a584cf09a21324178831f068a0afc5958ac9130d0d162678b2b068a106c2f94345802e1474384859e863f0d540a584cf064e134426482f1165612ac28e83450b2a0afc1618369063d12ae271841b88360da656480d0868b005c28e83c90e1235c4255414b899e0da421c84cf05e20b5457882c1002e052c1b4835d01b603840158357068a13244bf841f068a27fa1b4c5190296133c26482d515e225fc17882c109a2005c595836901b6038410780df0056045443b807f03850da6283851b002e0d641a38369130a29ba0a5c4cf11da10e447684cf09920b54578897f05e20b042688017043a036c07080df00562bcc2978ae90a0a13b40a584e495e7107c4ffc9ff0afe) (ReplayFast.packedGroup 6 0xa540c781df0d0a18a435e80d304922c5c55383a31e322c42124c041032a092214ac293052a12bc2af8653042a1efc4d74249884a010421f86290c4e1af42f8846905ce26f44c684ab0491053e0a7896b0709053e4b5804102f2171c0a7802911290e8e5328b10870b00fc01e80d1939a01aa01ec017007a01ac3a5804d0256049408f85110b6e29a41fd85c5140a12bc30e876701a108d60868273046a04f21a3c1f910350c463b78d9885fb1c4c04d42f585ea37bc68f8b5085f33c6c33342b38232033a0bac029090d01de0c881748013002462c8c1100ee064c0ca82f916c101de64c82b3002200ec5b082fd182200e464c842f00ee18b433282a905ce0b6c64b8441191d0ace64c82b305fb0c2464842b39932304401c842f00ee18b4332807f010e19d41868c951112323403f816b07321cfc10d82b31b621efa159c0770c4a19a40048c5906620c4418c8c93191e0b5c159414785ca221a03bc3851821013e027806c8013304464c842f05fa2d8401880091126324a004c009192e051c64c82fd16c230440188c7b091a10bc0d88a830cbe199c68e862f0d8a06b40bb8c9100ee1cfc01f843d024a047c49142fd80120be65028c96801330445198b61034210a40a38c7b03621b5c3128c991a3a12340d6800905ce17ba0a3c14714662d820a3cc11028e325c4fb8c8f08521aaa0a3c2f903be112c10a8543028e3af460842f993ee323c7048057003a0be45b0844b031205b417e84cf090e0b541a382050ef90d1e60883058e7e3af217eca831e86324c16f8c8d037e131c563847d07461b8a165c2e50ebd06ce3be804b0022025409285a281eb269461f408981120a1c478408990ea0a0c43c40518e5a219477a805101fe32e465d80d101060c341848cb7195e0f342cb8123025204ac1a780810bea0c0418283190be606cc17e8bc7196a31f42458cab190213640b4808880a31afc042808301ea0f5400b8e45161a27ac1a3802b00a20b04014833481eb03d40418ef510ca03fc35f88b910be1dfc1ea851511420c5c4688327063222c442e805f04d220fc16583ad14310b2e1ea8083010a03fc00b8575020a358410c82cb0056372c22b426984d21c0a468c33309ae0c0a458c31905e121963968ef50a1628423a9c94519e91cb61ea8ef28e53005c39d43ad875a1d4c43240c59c760574062471d965623422cfc39d0151104658688b1144d03fe042859f002e1afc77a843701fe04ac4eb850b1e92120422480d906a61ca46ae841081ff167c77a8a690d7e03fc00b854f0bbe0cd4199872d0e3a04f207fc59f1dea29a421b80171e920cb422284811b7625042238449010a005c0418b0d144603fc1ac4a2382762252510c5b11e45276600b89d8924706d449149418b2e16542f98940943b06f470445498bae1522509cc17061230822cfc3d50bc2005c2cf872b08f2188a505c1290246144401448b780e600a239ec73d19fd21f645b8bdc88e311c464344ff9dd23bac27f47ed8fda096a11ac23510f927fe2048405143927ce176833493cb0cbc72583308e8f12943a349dd825608821afc2eb06bd08ee61a823b09c2107a4ecc72d127109ae13587d093af16cc54f49c19a26029a220c44905d6110239bc3c306861cdc1fd85b9158517be01885ee814b012c05249b980a239aa4a1c745125d23d647a894304d926d6162837293170b9416b8b868237055408d424197ea09024c0c35d06b629041e589170e020d324a7c5b30b76166a493c5770bc6166a486c44d05a122ce17282e3167d225e4f68e8905a5222e44588b30502225a062c0c511d1068e0d18a6a920706dc4c548c1995a2302459ce15113d22862db8e5c8fd30c344eb4313862624e23a4c5b10b722604722473d8c6206ec25b8da68e73156463144ff89fe3ba2215c42518a210ac6294425885210942118c5489cf1cf427346cf91ce240a27fcc4b032231d2174ca8b05d20b7c66444e791660ed4493415f82be1d22115c22b0acd02b6056847d04c5138e266896c873b057c3a4883e863f1f143e383af0f990b2e1a48730855b22846cb41c98b360c7c16540ad873a038406f820b03be090c16a801706560c9c0de84cf02c6034c52b82f1055610f44e683690eba02b415282610c7e0ab40e483511de507260e4890d1dad0ab639282ac873b133c21c84c909a20c9c19581bd06ba005c0698a5705e2138c155821b0e7208ac114813d09ce1fa41ce82c109fd0e760b189cd073a1b3a39cc2611cce1ce2494cb9118e6066c67b490d9d7a0c2451748b7861a0c245ec48b180460d1c4f540eb8dde03aa273c295027a139c074890c8ef70ee4458474982ba1e5a1d4c3a90ef50e2e1c587dc8d971d2436548b38e7a223a22bc5b108ad11ce2e5858c820311cc22a82f08193040406448b1875a253a3a4c749075a24a22bdc57b116622dc1d988b08ebb09b408a875c93671f8c73d87e4935f342454349a581b208123c3cb2517aa06845d147258d0e3ada0e4cac90391068e0d18b95033e2cf22b2c7250aca11d43c3493182ce397a3dfc8c911ae09e4465414583f227746424095828a0252329c65303f11cce4e687328af70eec3df42718af609c242cc2ed135d1ebe29987ae84330f2c10c409b813606ea0b7c16f10b11d9e4988766924705b44f2477582da248a30cc5790ee9163e0aa8618812b))))) (q (q (q (ReplayFast.packedGroup 6 0x32e06582a7861a2bfa065c009061a26fc51a8039054e28145894081801202042a089b100661dbc4f780cb0d6e37443868ae30cbe0e4c3348d7100620c6455b46b785aa0b6c1738ab70d6e2bea3b7caff061205ac5654769806600dc4be4541801202043b4876f135205ac4be8037054e26ec2a082d505ae268c35bc31908820e6c19783f9008d15060048037054e26ec1ef83db0e1a374432f8663135a19a434783931d820dfc6b884070a76150418c899913460adc4c48dbd064e1ada3b7c76f00111da6004876f061226fa16ec3e107be0f6c16b83810d161a3c33486630ed1020604082d50709032e57f8309159502060408aff002e00ec00480cb13de00dc6e8830915c61dd456540cb807604ac54080e31e3a2892040c03b001202040958a8101c6265c0ef82ef05da3af450a82dd1461020606589f901020c244f14081802e00ec399808106b5032e00480170076032c01b8dd1054e0e141778b1315d60c2456a877581021cca3b7c3df07b61c9c1728912856f0f841ef82b685bb0f7c1ed82dd0edd1dc603989be8edf14f440a8ec28ed3000415842a787be0f6c153475b85b234ea31ac6351d850a9e1718769054d1a6616b8af48c4b18bc34c458185b23b0a004c00916350c6e21682a8801328e4312800905ca2c12004cd37001100c61f083df008a0b6c15840098c4a00c42178d010d0a064c0ce81df14ba2a6c556858103d20c240bb800915ba10f4113831a8c4b270c01d801706122b7403f8733061a2c3c20c8081155a05dc57785810c4a19fc7904093940a024a3aac2ef0669024e0df82430e1e024c18684fe87c7340c0db83e2851300d4144473d82b63bf2034c75500d11ce653a82e31315053e3d5814f0f7105fe2778f2a827f04fc293817e8e631f843ef419991d238ec47b4093812606440cf8c76812731440cc8bf88103024c0404235812608d21e6c09307990e1604983848e1f024c50546f381262432378c09312051b3e049873886d3024c1b446c58126245a033c09300cd048604981208d7b024c40f40bf812602fa35bc09319bd1aae049896c8cf7024c66d40c181260302329c09313b518ce04989768c53024c4cd462781262592307c0930e1d17ee0498774819b024c06640478126011a288c0930a211136049844c8bf3024c35b45f38126183a232c09308c917c604985fa8b87024c2fc45bd812617ca2dac0930b85168e04985bc89af024c2da43e78126168a1f2c09309ad0f8e04983e687b3024c1f243a581260f8a0a9c09302a505460498150827b024c09e410d81260432149c3d905250d0e7388343074917be1718ae48a0312c428045c797de1b7a2e2cedd11e60ee447745bf8d9e239c46f45bb8e9634fa20acc69177230c21d4cd4d06650b460b083d10106391c48a402b85a2105401541178632045a182c75b05ae0b945ba41e7860a2c945198bb117460ea42dd81e717a916ee1828a0516490ea616a83a917a20c1459285a5807638e21d4c2d717a50c165d1830500be1e1c3b88bd2860b017c5e982e50ee206745478bc10896359422583051d7a089c21081df031200744ff81bd036e0ea42ad8dba897306dc70441e18a263aa20a1c1f503c207dc5cf4137903a0a143eb410b876a19ea075c33102ce16ec1398143028204dc6ee85c101d6102423d84b90b4a06dc51e40eb82ce1a6c2dd82730216377400b81bf1c2e1c4c6c682eb01d61d921c5c7df1d061f8a13dc42f10a9055e0ab838a829f09ec3de4093829e024a2dbc44b1241167e3788bae8b3703ac44e4575863235a22b0c32f015a0cca20bc9a709010206094807f07263b0404084171301157e08c82ca8a872dec5c9858717210c2e66a8cd90616332a298c2d51c720bea189c50b0625089612c8224899b0c2426644e389920cd2266c30d19e614c467784e317b600dc21684cd0552199c3178bdb187a16046674531861a33cc2718bdb0226333c67785311879104e17284128a6310b4569820105963af45c682d50709138e095822103be33bc2668ebd1879133616a82e5132e2e32188ce6b132e037c0d942fd802e0c42012c02505f906ce0a781b2828f00cc0a344c781461cf2257c5311c4102560a180948263014c09844ab8a6626d20afc3eb02bd073e6aa81ce88ff18cc6ce429382da20c2083c293020d0dd64e28374834b005c0d2447d826637a20abc15502ae1e5a234ca931dc9022604488eb11ae0a04440445782ba38742cf41959d5a1d020bbc195175a2814594817717be0b94234419597c62f7c1718457165211a45d6819514662ed2234cbb91759115e5d6877917bd05de0c9819d176a05dc5e7443f9ab61cc2212c03b1e1105de75181bd13fa06dc5db817704ca10fc212800882ef2f940df8a05165227f40d881b708ae2edc2468bad006220bc0d58d1d0c4a05dc0ef846913fe1cfa234c44b02da120424189e707cd115e5db81b7036227f421f8a0516522eb4018836717ca20bc24681771afa06aa21fc2270842265400e860f0ab613346dd442584ce2f5a1e6c4e319bd0eb61d683bf077222b21d6cc3b12c10e8e31e86f2870b01b44cb804b009a245a020c179008227340298057122d0a565dd895508fd09261dc8866831f36ec7a4893e82ff17942b04173994231fc5b18c5b193e1e0464d414f94d2133c25d814f0b7e16dc2cd817302fe) (q (ReplayFast.packedGroup 6 0x225c3bf807706f201545558519011e212436282410e7a180c2c582f30bba19e448240ad801202240568262818b022404280830656002400b80c504c228ec56485370ecd031604480e3015a0312071c0890012098a062c32b073a02140418089048600ac0048017043613bc15581bd0332098431f87f50a3e152c47187b3018a2392056c20d01590226176802880570bb40148059044208440564009801200fc0158327011227345408ab5054a3c3410880e28113002402cc125023e011c00b8083025900ae26785e5001200ac00b855d0c3a08441aa8221024a047c7468047065e0c840a8892e8057005c294811700b22732004c101099e1794158802b0b7214ac2a8811706d613b4004835c805713242678aa302020aac15885a50bca005c157855d0a26143c01589851a960adc4e68a81057e0b3412d8d2d069e070c0448ed7061a2d3a15fc329058a102a15bc01713ca19d4164825b03a624ba015c4cf0bca15742878513099204f41578aa302020aac15885a50486005c0158583056e279404180850642096c3fa87050d8a38c215bc9cd02ce0b3c75b8dc506522372015c0170af200ac0b38eb71b8a23741e182b68057279404180850e8a0b24162802a82030aac08082d70bca1324195832705da005c01485610aa2144c2878985037a020c042825b0dfa1fd4169801d08c9040616b85e5064e0bb400b8405081e040434b82bf058615942ba851305ba0d643b98ea5112e096a16ec5290252005c0de8083010a29cc12d42d786560c9c17682d50992133c2f2853b0976273454082ab156a2c0455182af027a0a94289850f05ae0afc20583890d3634c40b38eb703ce10540e184cd072a11b435a86b90cfe18bc54a834085af005c4b3857902ce0f5c2bd8eb70f690ade3a681c2856318745df8028855f1aac2ba42a785ca0b8c5cc41178b7214ac379411182220432077c13d0af21af2033c11708820c64008801d01de0cbc1cd83f900cd02f630c80bc852b178c71a41b3886e16d4241416f9a26193a05ac50b016a0536131805082131eec0a688fa816b08340284081836210343894077995220fa000c001091101c6516887d0402070a035c6f104c100de3f4875280171b8c33a812680131b144e64005886e16f420f4001800200141758449001210dc24184cf000b002c0028afb148a2892005c00513621094000c00500022ada002c005006e01ac17283df07b60e043478663055210b40058a3480d7002c035898280170204035800b000a00241ef83db086a01c44dd82eb086e02d44cc84cf0ec600c44c4853b00ee1a441c140b5816a01c61728070816b0204035800b001226ec17587608103001401b83df07b60b8c48982a680d71094005c00100d6268c00582e3140a2af2005c001001501ae00082e5001701c450a4005801200141a9800500120d3c4fc830d13e10016000800513be109400289e90002277c1ef83db0ed225f403582e513ea002c175875906fd01ae002876913d20b8c0354031886e112436a4005800a00c416a82e5010202d418889ba816b00040048311134602d400d807f148626a44c78d2d091e341c33983c1132502d600089a30892005c0048437007e0f741ed80b50882290c1af81090e022a8419082950652218a05ac0171c2e016602c801d007e047c0928066810300fc0008ab31c7226b2018c03100e30f7c1ed891314b501ae1ef83db00160e02018c00906aa135a005c3dd07be1a2c347867f0cc60cec1ff82a8800b00140058001142a0bb44dc400b8016077c762400b800a00fc0d9806a800b0b8c004800b135a260c52d865f0cfe02d4002899280170b8c21383df07b600cc48982a88003002c0008009006201c4575835313e901c62c086690cbe01c416b80010102296c50f408180e20b5c2c086690cbe00c4004835314b62722038c03100020024571835313dd00c6005803100e22bea018c3e107be0f6c16b82dc801700c400587710016020457f403180160bbc57f8081137d002e000800b00620bbc186838515cd00c600582ef009e0004004834f085a0c341578af514a600dc16b8a51056d002e216830d00160004004816f0ed20aa432f8669006226b41a789b6855f05bc00489e9069e27c20b7c00906aa0d4c573400b85b60b5c4d840059a0e0e4c4e7400187c20f741ef816f05ae000419e833b000a002a000c3e107be1a04341866b0cc60abc15883fd000105be0b7865f0cd213620b7c3dd07be150479080b5067a0cec00283ff05520b5416d800913de26c453d803f1a66083c0d9816e8a831a0433584d980620adc2c089b1149e2bec177804e8017002c1ff8a5105610f0634180b486871cdc2d88342872700241f083dd07be0f6c1aa83531d2a34b44b48963064a25721a1c5af06850c1e19283c706010b7616e838107fa3cdc34540b589b202d435342a785c63642038c2d90c6a01c2065c2ff07ee04f2040c3df07b60b7c33683e107be3c7a004c0810726135c065830d00120c1c56c400980120f741ed843d02262aa42c482030782189434240cb8102032c26b8009154a080c75e82e5054e2bd226bca2b061a28d21c9c08106b9032e00b808101962c244db839313e20c24567807f087a047c09280d909ad0e4e0408b09001200dc1848acf00fe216455c875b160e0bbc0278a53056e19a432f86990e19) (ReplayFast.packedGroup 6 0x20d9c4a7011e16b4054860b0d92125c26185d312b506be2c180ee833710fc146418b8fb609ca0a9c85f000504a610e853f0ac60d1a091c1e71cbe07ec0f28c0681e70b94326409593fe36ea03cca93033a090c548844b002e03cc21b8b810246077c0fd81e303ce2d7427089cf1a0e08cc03c841f0afe168c04a4123899e10dc425876281e706741218a91170607f426780f31096121c29d8b81170600e45f0830d09aa2df41a88b7881e72e0c01c81e7170203cc2678623191214ec5f0830d061213545be8b771d822de2079c2d50bd902562258437002e138420f81c1085e202c6b383a50afe273c4bd81e7015e07ec4068289101e09ac40e4079889610dc00b84e1083e122c12185c10316020425c84910b3611fc5ab801116ee2de41328e3700f206bc04a863903ce184c0fd8035147d03c654984fb16c502de25f80678c1a029a02bc5b10b72170429284648007306c0018b6b007632ec21780570976019c78484cf123e28cc65c8c1b18ba1c2c12f8f3e80cf00e460d405780ae32ec0018b6b06120c346578cb700fe1ccc183838480af005c0018b6b0eaa27cc1998cb9123e109c65d8309061a00ec6578cb7063a01fc399816b024604a43628113008a32841f387010e0a03cc41280af190207ac488400380ae32e405b8cbb002e000c16d8cab0892261c0338d388007015c65c80b70006133c65d8c1b06120c340788335195e32dc2428bbb07ee01fc1cc8447027902de02b8cb91836017c00182d5197602dc1cb84cf1b7603c602b8cb906120c346578cb700fe17d40b58399008a0e942f68cbc816f0b5456d405788b2015c16a805f0e422b6a02bccbb00ae317422c805f18361c8436b85ff061232ac3448cae805700ac178405785ce066c56d40059a4a00142258057031a08dc0788e91016e08c410b8e09037a06cc0a0816d066a0b5423d81c3127625e4382808302a5070e07880b71a4a00142258057031a08c410b81b3028205b416a847b127625e4042815281e302dc002844b00ae063407480f11c1206f41968bbd1a4a015c0d98e09037a112c0c680f1046202dc002821708b21bec53c400580ae3c4c02b84b9086e015c00285550f150016002816d01d2015c4974005886e05b42258237027a1c2400281410462192c05b81b300ae349470481bd0ec60b54109815382ce25d205bc44b00ae382405b8149027205b40de81c3101600fc497851302a5070e02b844b02da04e40a48d25016e0634118803f125e08540a940cb864a032a0d9c16d0896015c0c682310282349407481df190a10dc4bc81b31ace24bc61f89308367015c50e41998d2a35c20cac35503cd062601c8934830f06241a286ed027236bc00b86bf0efa061c37681391b5e005c1e785e3064a16646db837306be10e20c4c6ed027236bc00b8ac1030f14543848294830b0f0c1a1417d8bbe0f4a0bbc5d70ba225ca0b8c7310fc9054678a87ea8093012416f86710a11045e2668cf8822b075427481d8821f087410d80bf04520772080c201040605da077c5b5089a0bc2073c81909362072071c7ff09361fea027c2df03e101165e6804f164601145e580e3174101160808309178a01fc1cc804f1646133c5d08045066a2f1c1fb82e51d7a06cc0fc404582022e842678309178a01fc1cc85f5009e23e459182d505d60c6c75e8bc30cbe07e40228669086e0e9420b404f8202013c5e582ef0709013e01d8a0f08b203bc5e5803b1e12013c5e182d901cd04065e4830d179903be16a80e79742167c5dc40e385ce00cc17c831a818b153c3558004814336cc3ff40898b2a165c09e40539012134c40140418a7a00d4103843308d618ac20086ad0bed00f612480e6805b17d4077400b9382298a004c5e50112133c01e87ed007a133c004800b01a60bc2005c03d0992189c2f285bd099e142c0de8089001214ec25d805308761074027873900160cbc24989e500822a041108127030e05f4460822d03860fe41b4802d13a1002e2678009007a1324029841d009e1ce4044850b0c4e13bc0de83290016061412d400b881e15a41218017030e089c47a800b0b06250c1d6829b106d014e01e8551099e142c12184c9037a022400485e5002e0314194845100a602840368739071a1714042892f04b63adc3fa81d30dc502862288551002e0284191850f01dd014e2288551002e35ac0c4850f00a503160de832f018a01046b540c5899e00240398739065e142c0448e8f024e3adc3f9403d899e18742938d8f011214b406184c90bca041c29481bd0ac6142c0048017116e0b54178803b007a2a1439a403d83121c3c01e8245018a0e8c72f40c592ea1efc27f830d0e3d01060208e8d139902b61918cff12a1022626785130ac6022426785e50a263c3c12c821b015a1a6c3b240ad959a179466885f28113133c2f285131e1e06f406982590012005c01f80df0416036c4e6843d1c2e061c079811506d2058c2868c8706560fe41d3872510f621dc174830a80a7014c0c280ef064501562ea81948057002417682eb064e0cac01580890486015454082ab04c6098405685190ac102b607187ff1496031405640e39d6e1a1c062c10f1402102a056c87711b605c4712887911c239dc4754055810a020c1768089048600ac195832705d6002400b80c504c2098c51d82ab037a1644056821b13da))) (q (ReplayFast.packedGroup 6 0x10dc6dd813d0426342432980eb02e500060198437018a133c6dd813d08b2012402782390442141c28c843d1c2e1edc0128001062d013e1078e43139d012602483590066013c540828c809f03141e2869b0545012606284cf009e04ec21b8dbb027204f411f85c10091013e1ac8437018a133c6dd813d0dda0fec6ab85b10b66084c063828f0092052411f8b58809303142678437046900ce019816107a2012448e86950181012621b80c5099e36ec01983d10d7e005c09e80df023e032c0868316806703142678437066604c40df402f805e133c0628437090200cc07f80df0db500ce26781bf027a031421b8445005e005c6dd803f013610f40ed8a12805f04f45028033000a0114017802d02ce0b5406284cf006210dc6dd8beb1842305421682a90cbe19a40278c19069e0dc2019c02d02ce0b5450280c5099e00c421b8dbb027a00cc0248b1d168207dc216875f1ba6046459c834f167901260c480cf0cce0aa42168b5300d22eac5fc8c37009217f40fb8c430c220acc1a78c4c819f062430a8601110e051c0fb8a3f019e2fc41a789fa806730946188a93166600cc2168297055100b60b382d5140a03142678031086e36ec09e8003005a04140c78c49085a0d545d281f71ba60d3c620418f82ce0b54502813d000600b42678437018a36ec0188105031e07d4326418f967607d475e410596f631b466c842d185626440ca402d805a33641868cd4805b04f400180c50a7204f40018437018a00b4107818e805b04f421b80c5099e36ec0018017021a04147a8802c820b10dc09e80c50006005c2678dbb021a084c1ac80c71d7229dc14786871d4a1a54082861f081e066c19942bf8f5e202a151c13d09be0d4c75c82131bb50a5e6ba84f884f7317c660827b1839043652f866f0219076e26780c5027a10dc7a48dbb0b8d063e26780c5027a10dc0c786de82cf031431141319b7612da062c4cf037e153c09e8437052e059c0628763026208fa062c437027a0a5c0628167810206dc15140c5852e153c21b81b1081a11d40ed80c5057e144c23a8437074a15e409e82d70ad2155471e8166857f028c4ce41678752055c540822102ce25ec14681230756203c40e80e71c5503160d8840d0a9e155409e8437018a1aac0db823a852f06c4206813d052e0b144f382bf07490b1614b813d086e153c0d8840d08ea076c2aa85130e6a091435583a319390a5e21b8763096e0cc211acdbb112908c623c8ab0841f083c52f41db89fa02041ec41bb9ac60e3a0b6c5490b3a100a09ec4cf086e15646dd8783037e09844058445041a3a24098c1490375043649f8d0880a7024422b400195f21b7400080528197376c3378e10800b04345b8800305d62d94186830916da2d9c03f85f507320e941a78b69000a0d8409880cb027a132c2cb885d09362182098cb7106122d9c2fa830d16da01fc1cc83a5088e00a44054005821a000c5b8830d16da0c245b3834f16d217d403f839905d62d9416a8a710b620dbc0a08139029200145a3876d046a2d6a086cb71061a0c245b6810d16cd04460238376821b133c21b85f500fe0cd41cc83f7074a17c2056c6fb000500662d0894f0032102422580ff026202b408682151356087411884cf022210f401f8369133a0fe419940ad821a102400c80ff015a2a040ed40ad944203fc2db81bd02220b5405689cd1e2504362d080ff021a0fe40b1410d9a4a0064225813101fe2a042e1810d1a2a1682056c409080e05b411e80050ed61d0c5084019889615dc20380190412121c4a7892705d6101c1998297015904461628486821f086c08781cd0b86044216bc9e71b1d0b4e01386c91d090b3e2e783b90d810b360478d928593299c36242c59df224e202ac8d30f62015445d4147808a2c745ce814717490b0e3ee852f0fa90afe25889d3096a1cd215bc0110036060439142b186fa01560478054850f158c3fe42719356075a0a2c1df0289053621486f6825b0efc6b1412b9c06029a092c28700dd035e4768660819b095c22f86d1054216ac799409d813a03341d58ef31dee0532066c0cd0ffe0ee43fc40cd8ffe0ecc04e80d70fe2049474787fd019a1fec24d878f0fd6056c21885a71d5504967478a11019b037c06640d78e0e0272066c6950fed02f606f8694813b1f5404e83bf0ffd027604e87f90faa0ed41e287f6813b0eec3ea406f8b9e11f473a405987ca15dc2b384ad003100f6296851304b23a42016c6df04c2000a00fc72f003e049408f851100b20bc40958e8d00120cd200fc03f0106005c037855302563a34004833505d62c342ac89d908ea11ec2ad8459024a047c288824301be391c1ab812d0c1e0ccc016801f087e027405e87730e0a0334138849f007a17a43c88819120e205a01ec03d0d9501be0418125023e005c01f82631476035c086806f1d450a961998ee706690a6e3b2821a8523067c2f74289802e0c4a0bbc5db02ed05f6285817c8393005c0e4418f9e8e063a132c0170eb9097e0ef83e8849322cc2a24241997e37da11bc3b91c01085e02883d503fb3bcc13141f18b9e1a820f2c7fb0ffa11743f941e39daa22ba0a8c15110210766322812f0ea1074e195807283870204227404786320cbc1cd82ff07f20fdc0238632836707ec0fa81e680030a4425381b302b620ac4228843107615b42e5849b0a42) (q (ReplayFast.packedGroup 6 0x12d400b410f89ba15fc581410d83aa075c00e82e0821304240868c1d03ee30b2086c20103f6328a084cba70366011200bc0170a01032600b80c8820b005c2084097802e025a07fc017125d033e00b82d08197005c23840c5802e28ea061c01713cd02d600b8742814b005c1b1406d802e1c5a02ac0170e11010634d874c8033000400c402d965600040168b73018a2d0a016cc65005900e65c0830916ee00e41868b7c807300e40218b7b05c62ccc0b5807f0732079c036804116c62e0c75e8bb903be07bc75b8b5d09c2089c0614041966600e40218207014a010201cc05500720b54599813d170617b475e81e700f3077c054405580720bac5998b6300f202d402a403980022e0c59980390c46133c29d8b8101962d8c2ad855307422d7406781df040e079c079c01f007e281a067cebd06120c141578b76819701e405a830906620c645bb40b5860a1be2054c01f044102965998eb71702010c21480390d0a0c243168b770cca0414154406d8086079c1488b7a80ab00045c1400b899e002c01d80b501a1002e01580a5079e02d44e6806d0016015401480a5016a146410485050bc20024271832f019606f41308163019e242c08783210151033e12183ab04160d446e287390c7e24ac42f85911dbe300202ac3c90149002e03680a50792002406581bd016a02941d5800b00aa023c6f580cf04aa239407987b2819f254c07987ca811f094450640559036023c12b88d306fa0152005c009019606f405a80a50756002c40d808f0516175c084408f9bd6246407987b88017002427180cb037a02d405283ab019e37ac005808f0f661f143e387cb08c60df452c854d029e147c2b3408f816a032c00480a5075606f4067800b1bd6138c07988ff11ca252c4a9808f00ca03ec231858f16de2cfc1b2825d044208ac5c440f381e61ff415888be81e7019405386090d4607cc1f7400b914e21e445187ab06fa019400540cf8516033c43f88830f5a22d40328646819f0a2c0ac82810532196430d8d63023a03ec3e740cb816a273403680590012098401440b587aa0292054c439039102960528051139a271c4e680a900562734052806d005102a60528ab1002e08c4395806d02e9029600481fc80b320dc054884d0196055c052824306521e6402c80b50c12195c14c8403024e096442840598f320ca40658157014a090c067852d04b2016414c86590c1602d202cc0591115033e052834504c5032e05480ca814b02a405280cb9c962132052c0a9014a213205ace4d108d029619480b50a76311c0ab84030cb2182c0de80a50f3102d642880b50bca3cea05ac52d188e14dc2d88153016a214442980031a9a055c0b88403050a19640968798816b14b4623852d0a6e054c2dc8294815302a406580b500a2033a065c0a90196133c27940cb81960a2c1d581fd0151033e0658e3b05160fac1dd838a8197090c62380b5899e1312054c8530152311c31d40a98bca14b405482430ed6133c4d040a98c76214a052c0cb0151010e66b80f3194a03fc08681e719c610b41868cdd185e033c672834f19a602945bf8dc90826010c6e9811318ce077c5c489cd1502088a052c0f3194a03fc08681e719c60c3466e80cf19ca0d3c66980b30bea01fc1cc8627085a34fc01d8531014a02d446040cf81fe03cc652810d03ce047c01d8531019d047e0798ca501fe04340f38cd71b92033a086c01f087903fe2668ce281e703fc0f38ce3185e07ec1868cdd085a090c66b812901e60d3c5bf8cd3084a0bec6e9410585aa1a2418a40ff820a090c6718a9101fe0d541868cdc820b16ec0908cdd061a338a07fc53f050d033e2f68c2e814b044c48881df0cde3ca2049c009012601cc1778105019e01440e9805f0e9606f405280ff021a0c04181857d0a45043600b83170e761b12082c4c909a228441228d8f0b91033e1938072812728cc06f821d00020ad40de8051020a29dc7a881d300be03fc04980cf0979041610e821309c200040de8bed00a201cc0e9801700be1b7c0ee81031c6e04142d882ed01fe1ca45558374820b1b7c0de805100e6074c02f82ed01fe1ca41b940cf8cba2b2404e80ce81ff000c3bf807701320b341bc40eb83ba086a067c0cf0bba173c47540cf87da1a8c35486090cb60574055808f118a22fc14f88bc8197023c0488900818f048c0a18045040207ac60240c583222d52060c805004102b650880ac80d3126c4ad404f88ba11843fe404992ae14b40008e908067126c120403184a6215a017c7ff05061faa016cecf0e2100962678419066a0ccc1758450800300940ef813d086e03142678dbb000229dc017802d02ce0b54502803106a60d3c36f8005086a011413d88550abe316a018c0c5099e000415f8166804b0314267800102ce0afc0b38437002e000406284cf006212a46ed8187066612cc6dd834f1c8a0dcc0a48894800300bc0b382d51e3a00b40628001099e00cc0178a05086e36ec09e86fb00ee26cc14080f115910006019802f02ce0b545028437018a133c6dd813d00020f3c0128049000a10d4027851d0cde1b6c26d823a809f077c7a888550d0e316a024c02500020fdc1e183cf02ce005c5028437018a133c6dd813d021a3d440d7880a804b059c00083f7064a03140198355079e0d3c012843714be077c425802e804b281406284cf0062) (ReplayFast.packedGroup 6 0x1240198d450041012606f81110936077c3cb85cd02c20f4434a80951cc61e7c3ce87950ade0ecc29082790b261e6c61681e700921b9c19280b3029a1b1c36c81490a8d0086088849b0f2e1e841ce8033077208dc354802104f2196c27787950436072c57c8d54812b1ca40b083d1019e3a6c16082c7010d01ee04f80fe809304442e681d90f2d00ce08887a1073a13da018c80f00f600ec40e803300621e4435987d6806700c43c8807b0076025408682850fa204b432c4031809201ec192807b0076207401980ab0212126c01840ab826e1e44055849b0e2900ce09b807b1d1a0eac055879102b600ca018c7910212056c40d80310c82117c467413780f600ec1d1807b01cf35342d7852480931fac055879100f600ec0ad804902762abc073864080931e44024815104d10126121807b0092091a066c56d046d01ee3c8807b019604da03dc81702ba01ec407881b026e02ac40b83ab0bb2168427780cd0fd504de40b81ff00f702ac40b8ddf0d52196c40787031422205c055880f0fa6377c354865b00f61c0c12183a30322149409b41919b1e000477c407b902e02ac6ef86a90cb6203c03d870280170184005415388c6054a0c7c2bd01fd003e6bf869f0cee3784250800f061d05ae02f804682d3284c186816b183905960b28169180506260d8802282a7013c0c140098012054a08fc009023d061e004884e81cf0024073418380121fea0bbc009100d053e004814e82eb00240bb40e38012038a0b9c009112905c600485be82c7002437a413f8012073a09dc009119904ae0048c8a8243002419640fd801203f208cc0091135045e00485ea822300243d1410d80122242084c009124903be004894681af002443740d180121f22056c009114902ae0048818814b00244994095801224b2044c0091081021e004833080fb002443840778012256203ac009024101b62c3804280ab002404a4023801206fa00ac2270219004e0098085007e00ec065801507923914779807504c628440568045000604244d9811909c9006e0048334802b004c042803f002a00ec00d80091dda032c0ab8a110006008c0fc80c71be20a9414680770efe26cc1d582810375008e3eb880f1412205a00dc013007e00ec00480cb04c6098428c82a50535004e011801307aa273417e8a81038e0f24068803b00aa0d5428c85150a0600044bd80c70036029403681c30e39006e2cb859501960224055853301de006a02ac02300260f544e682fd075600ec065813f00aa035c03dc0cb14210156004803b129e008c00983d5010e01ec0e3821d06a20cd419984510576267428b8055015612bc37a40238012004c1ea808700fa01ec4e6803b00460d543a48351129e058c1b481110bf20db419a82b900b50446004822d1129008e00983d50076032c01182630a32086a06bc0091d42203c0e7828b0cb20d944478d630f75008e065816306d208a4130401381963bcc13180128037002442f85a902a223345c7401381a2014401d85a100023bcc06580d70036008c03e807f00260bf46f3897b018e206c27381a310ea232452a88ca81af014404340d181ae0f5406840d7801206fc4eb8a3301361d3c44a80870276391a01dc3cf019625c41a28e430222005401d803f12f6098c06b813b0dd904464b883cf1c860d1435f80cb1502021c110897b00f61d2c13180d7801225c400082950ae614541e789d7068a178c06580c714222254002829305e20542055c055092a2c0a046c009022e211202dc0090665016676b8587009b198446c80d680570eec095402983be1b6a005c08d01550026004804d01a600262678029001200ac005826100b21ce46e2811106520c8418c817102e6016c4f6885f1eb20b9c1fa405b80b61154318878914ce1b1474041738e7200dc42f82ab13d905c601580090052098402c873900163714088832104c6082c114820d03961a1c0b7c6c506b9044613182610222072c4f286868223285c50d4093807206840214031902600c441c4047800a011c026c0930b75011e0238005066628cc0904047800a1d2c4e38a331a7e013402581610d8a22542d983fa800b2dc4002830d16d9001620d816b008a011c598800516e617b418482d516ce1a241bb4005800a2dbc59880030072080476240479662011c0028b73008a17b418682d506122db40888b66808f2cc4595830d17720c245b682d5049a011c5b341678a7a1c9c346838682b3126c1d9830e8123024423341558b560cfa0a9c0650f45032e144850b127215c42b9815301960cd20a9c50b12e1041e2e48106829f078c0f241498f0a1e620a3c1551c99050e0ad8836800b04f4002413f83be221209cc17b12bd04c609f89d482531e9c03287fe822f126c420410b82160c9441b81291a9a055c0988845079e061441e810b064a20dc0948d4d02ae1f740988845076a0fec09c84ab022e210c28585a0822f14ec08b8ded0b41045e22e811706321ccc675412982160c9441b8185107a178c422812902ae04c63cb849b1c921fc2094c8370bce210c22e85e3108a0f4424d83b319ea33e450282e5172d042e0c2883d107204a42f185e7108a210c08583d109360ecc37f83910a7a33d2094cd4d02171f7409488450f2e20e40c2883d012215ac08541298976061c198412382de1d02090c4b7037d047e0c181be802f)))) (q (q (ReplayFast.packedGroup 6 0x4a4031800f00a5018e01d80e3198500d600580370012013c01d82430042056c0718640806700d401582d507d6053c01080330122035a01ac2d500e600ac311810d006a2e6c0318b9900da002c010803b04d201f2031c063005500d6015803500c7008401d800b001e028409580538d660b0a01ac10d00a6077c16a80730c460014108820d17322cfc5938b5f085e00d40588eb280a7014c16a80731422098c0024053942200c4015803b001200dc02787fd00160084094815b09e2014a030cee10fdd014e0aa816c806f019401040098012060a015c2d50035009e25b805a801f002c047803101be090c36f80a70046003c09a807b0c9202ac28d8aec801f008c06f80a7001e08cc066400f830208f40e680fe801700843f880ed02ba03bc013800f00c221140f886a30c12002c358869f0cee1a7434980370ef6052c41e80890056014a030c03701da00840ae80ef01fa009c3f8877b07e61a7c35186170d62016c422883d011202340158ce7106e019c07487dc806f03b401080ef014a00dc42283b902ba144c044808d08de37642d384591c461a6c15a8c870d0e096410c834901be03aa01bc0ef01da00840ae803707720224046846f0b4e388c34d83a2806f03bc422400f81de003c41e806300ee03b407e802700c23a8400782ad07e21a7434980ad1bfe0bcc1eb803680c72114076802700c2003c15683d7093633d2030c0ed01fa009c0078061063e0fb435186b10d3e1abc33b87cd0f8a15ac04480e5014a1fc424d84c11576163401184a508b213bc3e1806305e60562031c0a319fe158c15d82ed01290186422800f01da1dec007883d0fe20224076864f0d461ac4015815d0c12002c34f86770d3a1a4c07282d500a7126c0ae846f094612840ac82cf1432059417b813300c60ce46e1402b88b6126425f400f8fe200ac007805300ca20da029c00f005601a43e0400f805603b43f88845001e03441dc849b15760684624400f804600ac3f8806100c603b40ae884500de0e2407e802700a61f74044871b1072193c091869f011619dc1dc849b061e003c17980af031e33fa037c84501da03e4089806f0d361a1a015c08901da00ac4e0864e805700ac3e687ab01da1a6c3de856d01a2126c568827d016e00c2015c02b01f31f34068811301da38cc34d87a8805703b407e802a81df032c05240498b9a126c1df804881db009c41f40e9814a1ca46a740e5804e006a05bc0a50a2602dc0698542816f078405240a781d203b407f40a5804e20fc42180890fe2117c01080a7014a3762053c3bb07721f7410b8844814b004c0464067875e15ac07d8125049e374c08d401980321d5a015c15d0055009e0338027106e01a63f880650f2d019e0348089004e00ec3f8806708b211843e088530286173424d84eb127a3a3c44f80a70d860efc302860b11fa19dc35786c9061e130417985a7098e05fc2c64067804e022401d80670f8202444294067811200ec03380911089019e0338027011200ec3e6849b014a01cc07240a580761f341df80890936009c3f88ce70d9219445028b97152e021c1e180230f8a12dc74b833708a5019e03480671d1e1eaa033c06901121fc4747803b1152126c0338ce680d3210c013807300d1024624d80b680d3009c311817101122e3c41b837b021620ea013c325011200ec422803b014a024403487f109361b9436480ef0f86009c3e240ef814a20f401d80a5012201a43f882f5107101a64ad8069129a25242e682d281230c94747803b02ae00840448845012220e205ec47b016a020424a40a5817a04b4056803b00ee034419280ef028e181430b80f90d360292096c0bd02ae00ec010884501220c9441c41119216087205ec3c71d1a210c01d8349030a02f442287f100760234524826302d6011c01d811108b220d45fb41118062292413184f1198a376c661410d8a76054a084c51300610396153899e81ab08546428030819f037c01840cd8426031c01840b3843600c2055c1f9013f0874018409592520b2467a4049825a1b243758df4806721cc01d886a804300843d380330f42032c024403380761e9c010c0330f3e00843c686430f2d01263cb8049097a0a2a024c0330f3e00843c683b1076e1e8401d87a6806700cc3d3803b0f4200843c6817d07921e5c77980311c820a72019c0330d361e52019c0330f3200843c683bf0222126c13f8e6f0dd21ac40888ce70f1d00ce08880330f42126c010878d064a1e6c252879702ae0a146fb403380421e3470787968043044404a8033073a012477b87a7004200c43cb82830f421a6c0668794812b012404a8ef70f4d0256088849b00661e843cf83af0ad600cc3d0802100621e5c1ce82831c150126024811100661e842ec802100621e9400987a709e2126c1dc80950f3e15ac37f834b08e61e6c09786eb0d4a194471683ed1b860bcc3bf8337057233341b785c101c9025601987a100261e9c1dc81110936008401887a509e2012416a8349079633ec6ed8cf9189a117c5dc4049803600ce019803b0f4e008401881110f2e3a3c3d2849b086100ce01d87a70222126c0108e8f1c8200c43cb82830b4e0352010c0210e5a1e9a010c0490f420ee4088849b0f2e00cc010869f0d5e164c3ca80df0a26086c0e587930516092c3c7404980761e9c74780218222126c3d285cd01be) (q (ReplayFast.packedGroup 6 0x1fe0f0803080ef3d54018407183be25ba037cce1006101b6562803080d738bc0114069839a00c2032c0db00610186105803080bf09640184055802a307a029c1b5004501360708030809700546094049802a3082022c01517f9005e00a81a6800b001c002816b17da00bc01186211466271c0dc8016800b0054003802f03be2cac39080490226003c4878005183e30840228423059501260178a910016012416186df04ae09dc42d8ee11065012600a802f165630841788dcb08aa0c2460b88b11a5e35c40c2805a808301fc020404380160944017403f82d60086047800a800f034c021801b007e3a3c003803f0196002c010806f009600e2010c043007e032c00381df024e1f7c429818700920082021c0d3009a010c00381df0e3201d402d404d8086007c00381df0046096c0428083036a047c117822d030204143628d2f00e1010e0058043000e00fc065802f00963ada021c00703be010c4ee800703be002c01f80cb10021cfc2ab855105e20abc020804b85060a043f34043800e077c01f825b044e14b417882210e7e155c1578070808300546188309184d00fe3bb80068067072c0308138800f00bc0698006801b2cd410d4007802a00c400682110416001c76b8eb70dc221b40f6804c800f00540068031003e08441058023000e14ec12c80cb190e342c1378b150d0e231a003c00d006200fc00f821104160024130808d043e0994003802780261a1a003c015118630cc0038c06801b00c40068513002a00c4006820d004606c458082490066098410f802716822cbc58e8b2d0162099c24681ab0c6e0712013c20d0a3209840118041010a020c0538043004e005408b8023036a02343c4806b0d8a0324516839f0d79010e00a802302c2010c63084b706120664517404384c2008c0da808d023e17ea020c68704de360c555810e806700540f38dcd180d0036019800d007100ce009803104360104089803304b201b2019c015049210ac01880330ebe2ea2020c0150046002c01884390492273402180410d0e1a6c0d44041802a09244618c3103ce30cc0208dcf0b0a3892021c21b07d601043438ac503a209840408c870bce18a40c54041802a30ac02181671865003600a8b41167e2cec58e8b43165a14f42c384f50d9a1b4c68e8613031212340d681ab1a36003451b800a806704442c88033009a14f443940158096010400a805300023212029c02f0096010400a807700ca0154021404b806201a4020801501a901060298031005e017c0118041096e021c75e40418016032c0118259048600540258d0b0082007c33a821b027a1ce404482f110a609e441640418016012c4e68157031a3c4c67e840f01121ce40c3885300820a143a38d5d0a6a22aa02fc05300bd02366ac802281171ea44848936810f0b540434053805e077c054801506ce014c09e81a1171101560ce805480ef012c0cf81a1000901be01b802e80cb012c01c81f5000901560f48c8280a700540258039040207a4590402d82ea0a82012c25700c90056037803100a6000401780150c46048401680550156009405c8144805b00b4017401580de014c011802d002a014c0378001015602ec07a402d80de014c0188001005a03cc025810103ce081c33e402d809603c4101802c802b27fc00a83e30186110a037c06f00ee09840ef884b00de01dc029820b004601f40db844b1e26181c00e86ce80fb008c25b808680ef01dc037c1df109601bc017800b00a600040ef86230262032c0c882710a4a01f441088530fbe0a144ba406f83be212c0e5802f0096002c0298001043a077c31180cb011601bc0ce803712fd022e05d8205014e089203ec0cb0016012c01b8039000a11dc14281e11b8101be44c803880a701f40378053005d0226025809280a700c4025825b044e3adc10080f30096014a03ec07d00de0834130806d990e2b34105820d19a20d6c02e8eb90d3609cc036834d028235cc783407d80de01de0ef825900bd01be011807700de02ec0158c3e80ef01a42b180091e39014e02981a1077901be025803103660014022820100860b9c548888c80d3077c289805e8097012c017405f80123af2025c04b00be034c023404b940a067c4e38a330096010c0fa8031002f090c005802302e6095c12585c1002e0adc4134067839605ec030c14104d900be0178067003500be03080690016032c0178a9900ce1fe40c187ff1c1e1f5450181031c6e02d40af80e3013a18ec060824309de246c292406180d2002c03387f9013a0a2c00786df14221f54142827700c21ffa034c0670ff2002c04e8e2480cf002c01d87ff0042060c03386b31532039c3ea40678042056c3ff818301c602741204057856a00c2029cba91766064c593402581be004400080d90062048412f8c8500ae26940cb4011800211ec034819113a6014c01285e7012e19ec0088a84804b01a4033847508f6064400089d3087a009406a84951a81014e00089d300a601a470b806680db062c011406980da019c000819113a6149402980d5017601a40ea852d01ba1c8a036c9a500cd01a606f8067800202aa032c8430fca21cc135883280c7058c04340598936214a029c09b0045013e41488231c1e1f6201ac2851b8100ce02c8eb6805703fc08a8057056d0026010802b00660b5431180370012013c01a800b0076) (ReplayFast.packedGroup 4 0x69446a808b0231004e02f89cd19f900363bb800d000a0984019806100ca01340bb80130d0e01ac02080c4801b000c005824308b205e400c8157005e00b432a8016800b000c09e80050e7e1ddc2ad8022800b0034001813d000a02cc1308069014e01ec0b74005800604f400e855b000a1cfc011c00308f6017466880850102030c041401d8eee0016002800d800604f4059805f08f611d42a9835b001a01bc58c80c3079a008a002c261000604f4059806900da055c4f0800b04860b541ae83ab003a04fc32c80270c36079c002875f01ee047200ec121177a0bac37740059b6a079a001c005000e05ac021800700ae000a002c0030196001c0178b2b152200144d2807100ad0016003802f1522002c00180cb0322001414182810c7a14943f34005800e02ac08480038062003c003804b000a00c40288003007e016c03a89a50016031c0558283005600a404c801d1396063201fc00702d600140188161005e2cac02989a5018e02fc0154031800a001c01f8005000e00bc005818900422a4413a804900aa0a041418045084612340d58d1d0d76127422f87e4800b00140184033806600c2006c00d0061008e05e80228057077c015802280cf019c0184015802a05a203dc07b004502160ef8e048107077c083403d807a00c2040c0810045))) (q (ReplayFast.packedGroup 3 0x1cc01c807f01961a1c033804e800b002c70787de8003000403c80048003001c00180051d9a000439f822700f9001600280cf000a001c001862300be10f403140058006006c00380030c46156c6a68007000202cc001807d000e27342104003800a0bbc0014005800a004c00a4005802e000c000800500220034005802f001e1b7c161846904ae01dc6d54017802a000c000800500220064005802f01aa07044d2800d0dbe01dc01240158006000400280aa80270014001801100420054024400d8092005404f400580060bbc002801f001a01e4002400d800604f400689d90a76002c002824308b20b54030801300ea) (q (ReplayFast.packedGroup 2 0x160178003000200140048a7f030e188c017886900a9001606580010006002c0038853000a003402582851d1e1f7a006c0050006001c01e8820800b000c0038001109a000c065885300fe0012003c00b019600bc0018073000200dc0238039000e00f4747803508ed001e017800b000200dc023824b0006) (ReplayFast.packedGroup 0 0xc0178001000a010c0238037030e012400d803b00b1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21439 : (runProg 6 (evenMask 217) (s21439,get4 s21439 0) p21439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h12 h34 h38 h70 h76 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u82 := (R u88 (R u86 (R u70 Z1114 70) 86) 88)
  have u118 := (R u88 (R u86 (R u70 Z1118 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s21439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4953 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1305,(R Z6170 u82 82),Z1305,Z1305⟩,⟨(R u49 Z2515 49),(R (R Z7199 u82 82) u85 85),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3359⟩,⟨⟨(R u65 Z233 65),(R Z5072 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1512,Z6438,Z1512,Z1512⟩,⟨(R Z2695 u84 84),(R Z7573 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3699⟩,⟨⟨(R u79 Z646 79),Z5465,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1919 u102 102),(R (R Z6684 u108 108) u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2995,(R Z4034 u72 72)⟩,⟨⟨Z960,(R Z5962 u82 82),Z960,Z960⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6837 u94 94) u118 118),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,(R u127 Z3166 127),Z4696⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4981 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1343,(R Z6212 u82 82),Z1343,Z1343⟩,⟨Z2541,(R (R Z7236 u82 82) u118 118),Z2541,Z2541⟩,Z3464⟩,⟨⟨(R u79 Z344 79),(R Z5143 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1631 u24 24),(R (R Z6514 u94 94) u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2808 63),(R (R Z7638 u94 94) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3760⟩,⟨⟨Z704,Z5550,Z704,Z704⟩,⟨(R u104 Z2010 104),Z6735,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u63 Z3024 63),(R (R Z4081 u12 12) u76 76)⟩,⟨⟨Z986,Z5994,Z986,Z986⟩,⟨Z2342,(R Z7041 u82 82),Z2342,Z2342⟩,(R (R Z3228 u94 94) u118 118),(R (R (R Z4747 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5009 u12 12) u76 76) u96 96),Z88,Z88⟩,⟨Z1393,Z6246,Z1393,Z1393⟩,⟨(R u49 Z2609 49),(R (R Z7278 u82 82) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3557⟩,⟨⟨(R u65 Z447 65),(R Z5212 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1800,(R Z6596 u118 118),Z1800,Z1800⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7683 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3823⟩,⟨⟨(R u79 Z747 79),(R Z5715 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2108 u33 33) u42 42),(R (R Z6762 u82 82) u118 118),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,Z3087,Z4188⟩,⟨⟨Z1235,Z6026,Z1235,Z1235⟩,⟨(R Z2371 u42 42),(R Z7107 u94 94),(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u127 Z3257 127),(R (R Z4849 u72 72) u96 96)⟩⟩,⟨⟨⟨Z147,(R (R Z5046 u12 12) u76 76),Z147,Z147⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z6314 u85 85),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2666,Z7340,Z2666,Z2666⟩,Z3633⟩,⟨⟨(R u106 Z505 106),(R (R Z5260 u84 84) u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1828,(R Z6654 u108 108),Z1828,Z1828⟩,⟨(R u113 Z2947 113),(R Z7729 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3868⟩,⟨⟨(R u79 Z788 79),Z5785,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2191,Z6817,Z2191,Z2191⟩,(R Z3120 u108 108),Z4498⟩,⟨⟨Z1289,Z6136,Z1289,Z1289⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7168 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3292 127),(R (R Z4915 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4964 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1311,(R Z6184 u82 82),Z1311,Z1311⟩,⟨(R u113 Z2527 113),(R (R Z7222 u82 82) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3395⟩,⟨⟨Z300,(R Z5104 u96 96),Z300,Z300⟩,⟨Z1553,(R Z6452 u94 94),Z1553,Z1553⟩,⟨(R Z2699 u84 84),(R Z7584 u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3718⟩,⟨⟨(R u79 Z657 79),(R Z5510 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z6695 u118 118),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,Z3002,(R (R (R Z4054 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z965 u84 84),Z5967,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2295,(R Z6854 u118 118),Z2295,Z2295⟩,Z3196,Z4720⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4990 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1370,(R Z6218 u82 82),Z1370,Z1370⟩,⟨(R u49 Z2545 49),(R (R Z7242 u82 82) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3491⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R Z5147 u96 96),(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R Z6527 u94 94) u118 118),(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨(R u63 Z2826 63),(R Z7642 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3764⟩,⟨⟨(R u70 Z712 70),Z5580,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u104 Z2064 104),Z6747,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u127 Z3049 127),(R (R Z4100 u12 12) u76 76)⟩,⟨⟨(R Z996 u24 24),Z5999,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2347,(R Z7050 u82 82),Z2347,Z2347⟩,(R u63 Z3240 63),(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5015 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1398,Z6264,Z1398,Z1398⟩,⟨(R u113 Z2623 113),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3574⟩,⟨⟨Z455,(R Z5223 u84 84),Z455,Z455⟩,⟨Z1810,(R Z6610 u108 108),Z1810,Z1810⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7702 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3831⟩,⟨⟨(R u79 Z751 79),(R Z5730 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2115 106),(R Z6768 u94 94),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3093,(R Z4234 u84 84)⟩,⟨⟨Z1260,(R Z6103 u82 82),Z1260,Z1260⟩,⟨(R u106 Z2380 106),Z7114,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3263 127),(R (R Z4856 u72 72) u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5051 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1465,Z6402,Z1465,Z1465⟩,⟨Z2670,(R (R Z7351 u94 94) u118 118),Z2670,Z2670⟩,Z3642⟩,⟨⟨(R u79 Z550 79),(R (R Z5266 u84 84) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1838,Z6662,Z1838,Z1838⟩,⟨(R u113 Z2956 113),(R (R Z7789 u108 108) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3877⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5853,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2229,Z6823,Z2229,Z2229⟩,Z3124,(R Z4522 u96 96)⟩,⟨⟨Z1293,Z6147,Z1293,Z1293⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7175 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3298 127),(R (R (R Z4922 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4969 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1330,(R (R Z6192 u82 82) u94 94),Z1330,Z1330⟩,⟨(R u113 Z2531 113),(R Z7226 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3417⟩,⟨⟨(R u15 Z309 15),Z5112,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6474 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),Z7611,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3732⟩,⟨⟨Z669,Z5528,Z669,Z669⟩,⟨Z1977,(R Z6702 u118 118),Z1977,Z1977⟩,Z3006,(R (R Z4068 u12 12) u76 76)⟩,⟨⟨Z972,Z5978,Z972,Z972⟩,⟨Z2319,(R (R Z6876 u108 108) u118 118),Z2319,Z2319⟩,Z3200,(R (R (R Z4737 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4998 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1381,(R Z6223 u82 82),Z1381,Z1381⟩,⟨(R u49 (R u34 Z2549 34) 49),(R (R (R Z7246 u82 82) u94 94) u118 118),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3498⟩,⟨⟨(R u1 Z414 1),Z5183,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1787 u33 33),Z6572,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u127 Z2847 127),Z7663,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3773⟩,⟨⟨(R u15 Z728 15),(R Z5659 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R Z6752 u82 82),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,(R u127 Z3057 127),(R (R Z4112 u12 12) u76 76)⟩,⟨⟨Z1129,(R Z6011 u108 108),Z1129,Z1129⟩,⟨Z2352,(R Z7057 u94 94),Z2352,Z2352⟩,(R u127 Z3249 127),(R (R Z4770 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5019 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1405,Z6278,Z1405,Z1405⟩,⟨(R u113 Z2634 113),(R (R Z7290 u82 82) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3613⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z5230 u84 84),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1815,Z6616,Z1815,Z1815⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7710 u94 94) u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3847⟩,⟨⟨(R u79 Z755 79),(R Z5747 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z2169 106),Z6776,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3101,Z4370⟩,⟨⟨Z1268,Z6118,Z1268,Z1268⟩,⟨(R u106 Z2387 106),(R Z7119 u94 94),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u63 Z3268 63),(R Z4896 u72 72)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5055 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1496 u94 94),Z6414,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2678,(R Z7389 u108 108),Z2678,Z2678⟩,Z3651⟩,⟨⟨(R u79 Z557 79),(R Z5275 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6672,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2978,(R (R Z7810 u108 108) u118 118),Z2978,Z2978⟩,(R (R (R Z3974 u12 12) u72 72) u76 76)⟩,⟨⟨(R Z886 u22 22),Z5869,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z2238 u108 108),(R Z6827 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3151 127),(R Z4550 u96 96)⟩,⟨⟨Z1297,Z6155,Z1297,Z1297⟩,⟨Z2477,(R Z7182 u82 82),Z2477,Z2477⟩,Z3320,(R (R (R (R Z4926 u12 12) u76 76) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4976 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1338 u82 82),(R Z6202 u82 82),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u113 Z2535 113),(R Z7232 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3455⟩,⟨⟨(R u15 Z320 15),Z5134,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1627 u24 24),Z6490,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2764,(R Z7632 u118 118),Z2764,Z2764⟩,Z3749⟩,⟨⟨Z690,(R Z5538 u96 96),Z690,Z690⟩,⟨(R u104 Z2004 104),(R Z6710 u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u106 Z3010 106),(R (R Z4076 u12 12) u76 76)⟩,⟨⟨Z979,Z5983,Z979,Z979⟩,⟨Z2329,(R Z6881 u118 118),Z2329,Z2329⟩,(R Z3224 u118 118),(R (R (R Z4741 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R (R Z5004 u12 12) u76 76) u96 96),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1388,(R Z6231 u82 82),Z1388,Z1388⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R Z7267 u82 82) u108 108),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3524⟩,⟨⟨(R u65 Z437 65),Z5191,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1796,Z6587,Z1796,Z1796⟩,⟨Z2855,(R Z7679 u108 108),Z2855,Z2855⟩,Z3800⟩,⟨⟨(R u79 Z743 79),Z5704,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2102,(R Z6758 u82 82),Z2102,Z2102⟩,Z3068,(R (R Z4120 u12 12) u76 76)⟩,⟨⟨(R u88 Z1165 88),Z6018,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u38 Z2362 38),(R Z7096 u94 94),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3253 127),(R (R Z4815 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5042 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1424,(R Z6288 u118 118),Z1424,Z1424⟩,⟨Z2647,Z7331,Z2647,Z2647⟩,Z3618⟩,⟨⟨(R u106 Z492 106),(R (R Z5247 u84 84) u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u34 Z1821 34),(R Z6623 u118 118),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2932 49),(R (R (R Z7725 u94 94) u108 108) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩,⟨⟨(R u15 Z762 15),(R Z5751 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6790 u85 85),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,Z3112,Z4454⟩,⟨⟨Z1285,(R Z6126 u94 94),Z1285,Z1285⟩,⟨Z2401,Z7148,Z2401,Z2401⟩,(R u63 Z3272 63),(R (R Z4908 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5062 u84 84) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1504,(R Z6430 u108 108),Z1504,Z1504⟩,⟨Z2685,Z7396,Z2685,Z2685⟩,Z3680⟩,⟨⟨(R u15 Z621 15),Z5419,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1886,(R Z6678 u108 108),Z1886,Z1886⟩,⟨(R Z2990 u42 42),(R Z7849 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z3992 u72 72)⟩,⟨⟨Z917,Z5951,Z917,Z917⟩,⟨Z2248,(R Z6833 u94 94),Z2248,Z2248⟩,(R u127 Z3162 127),Z4638⟩,⟨⟨Z1301,(R Z6163 u118 118),Z1301,Z1301⟩,⟨(R u104 Z2495 104),(R (R Z7186 u82 82) u118 118),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3351,(R (R (R Z4933 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4955 u12 12) u76 76) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1306,(R Z6172 u82 82),Z1306,Z1306⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R (R Z7200 u82 82) u85 85) u118 118),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3392⟩,⟨⟨(R u86 (R u70 Z281 70) 86),Z5098,(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨Z1513,Z6446,Z1513,Z1513⟩,⟨(R Z2696 u84 84),Z7575,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3703⟩,⟨⟨(R u79 Z647 79),Z5484,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1920 u102 102),(R Z6686 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u106 Z2997 106),(R Z4038 u72 72)⟩,⟨⟨Z961,(R Z5963 u82 82),Z961,Z961⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6838 u94 94),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,Z3175,Z4706⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4987 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1355,(R (R Z6214 u82 82) u108 108),Z1355,Z1355⟩,⟨(R u49 Z2542 49),(R Z7237 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3467⟩,⟨⟨(R u79 Z346 79),(R Z5144 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6516 u94 94) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2811 63),(R Z7639 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3761⟩,⟨⟨(R u70 Z706 70),Z5560,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z2029,Z6736,Z2029,Z2029⟩,(R u63 Z3025 63),(R (R Z4084 u12 12) u76 76)⟩,⟨⟨Z990,Z5995,Z990,Z990⟩,⟨Z2343,(R (R Z7042 u82 82) u94 94),Z2343,Z2343⟩,(R (R Z3229 u94 94) u118 118),(R (R (R Z4748 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5010 u12 12) u76 76) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1394,(R Z6250 u94 94),Z1394,Z1394⟩,⟨(R u49 Z2610 49),(R (R Z7281 u82 82) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3560⟩,⟨⟨(R u65 Z449 65),(R Z5218 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1801,Z6598,Z1801,Z1801⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7685 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3826⟩,⟨⟨(R u79 Z748 79),(R Z5716 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2110 106),(R Z6763 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3088,(R Z4206 u84 84)⟩,⟨⟨Z1236,Z6027,Z1236,Z1236⟩,⟨(R u106 Z2375 106),Z7109,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 Z3258 127),(R (R Z4851 u72 72) u96 96)⟩⟩,⟨⟨⟨Z153,(R (R Z5047 u12 12) u76 76),Z153,Z153⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z6330 u85 85) u108 108),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2667,(R Z7341 u118 118),Z2667,Z2667⟩,Z3637⟩,⟨⟨(R Z506 u76 76),(R (R Z5262 u84 84) u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u34 Z1832 34),(R Z6655 u108 108),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2952 113),(R (R Z7730 u94 94) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z5823,(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z2198,(R Z6818 u94 94),Z2198,Z2198⟩,(R Z3121 u108 108),Z4500⟩,⟨⟨Z1290,Z6139,Z1290,Z1290⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7171,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3293 127),(R (R Z4917 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4966 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1317,(R Z6186 u82 82),Z1317,Z1317⟩,⟨(R u113 Z2528 113),(R Z7223 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3397⟩,⟨⟨(R u15 Z302 15),Z5105,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6460,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,(R Z7585 u94 94),Z2700,Z2700⟩,Z3725⟩,⟨⟨(R u79 Z658 79),Z5520,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1932 38),(R Z6696 u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u106 Z3003 106),(R (R (R Z4056 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z966 u84 84),Z5968,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2300,(R Z6858 u108 108),Z2300,Z2300⟩,Z3197,Z4726⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4991 u12 12) u76 76) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1371,(R Z6219 u82 82),Z1371,Z1371⟩,⟨(R u49 Z2546 49),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3493⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5149,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1765,(R Z6530 u94 94),Z1765,Z1765⟩,⟨(R u127 Z2834 127),(R Z7655 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3765⟩,⟨⟨(R u70 Z715 70),Z5583,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u104 Z2073 104),(R Z6748 u82 82),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u127 Z3050 127),(R (R Z4104 u12 12) u76 76)⟩,⟨⟨(R Z1045 u22 22),Z6006,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2348,(R (R Z7051 u82 82) u118 118),Z2348,Z2348⟩,(R u63 Z3241 63),(R (R Z4757 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5016 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1399,Z6270,Z1399,Z1399⟩,⟨(R u113 Z2624 113),(R Z7287 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3575⟩,⟨⟨Z459,(R (R Z5224 u84 84) u96 96),Z459,Z459⟩,⟨Z1812,(R Z6611 u108 108),Z1812,Z1812⟩,⟨(R u104 Z2902 104),(R (R Z7707 u94 94) u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3832⟩,⟨⟨(R u79 Z752 79),(R Z5743 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z2116 106),Z6771,(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3094,(R Z4238 u84 84)⟩,⟨⟨Z1262,(R Z6104 u82 82),Z1262,Z1262⟩,⟨(R u106 Z2381 106),Z7115,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3265 63),(R (R Z4857 u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5052 u12 12) u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1470,Z6404,Z1470,Z1470⟩,⟨Z2671,(R Z7352 u94 94),Z2671,Z2671⟩,Z3644⟩,⟨⟨(R u79 Z551 79),(R (R Z5267 u84 84) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 Z1850 104),Z6663,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2958 113),Z7791,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5855,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2235,(R Z6824 u108 108),Z2235,Z2235⟩,(R u63 Z3127 63),(R Z4534 u96 96)⟩,⟨⟨Z1294,Z6148,Z1294,Z1294⟩,⟨Z2454,(R Z7176 u82 82),Z2454,Z2454⟩,(R Z3316 u96 96),(R (R (R Z4923 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4971 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z6198 u82 82),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3418⟩,⟨⟨(R u15 Z314 15),Z5114,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6476 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2743 113),(R Z7626 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3733⟩,⟨⟨Z671,Z5531,Z671,Z671⟩,⟨Z1990,(R Z6703 u118 118),Z1990,Z1990⟩,(R u106 Z3007 106),(R (R Z4070 u12 12) u76 76)⟩,⟨⟨Z973,Z5979,Z973,Z973⟩,⟨Z2326,(R Z6877 u108 108),Z2326,Z2326⟩,Z3201,(R (R (R Z4738 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z5000 u12 12) u76 76),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1382,(R (R Z6226 u82 82) u118 118),Z1382,Z1382⟩,⟨(R u49 Z2550 49),(R (R Z7247 u82 82) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3510⟩,⟨⟨(R u1 Z415 1),Z5186,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1788 u33 33),Z6579,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u127 Z2849 127),(R Z7665 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3774⟩,⟨⟨(R u15 Z732 15),(R Z5660 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R (R Z6753 u82 82) u94 94),(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,(R u127 Z3061 127),(R (R Z4114 u12 12) u76 76)⟩,⟨⟨(R Z1154 u24 24),(R Z6012 u108 108),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u38 Z2356 38),Z7065,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3250 127),(R (R (R Z4773 u72 72) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5020 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1407,Z6279,Z1407,Z1407⟩,⟨(R u113 Z2635 113),(R Z7291 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3615⟩,⟨⟨(R Z484 u42 42),(R Z5231 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1817,Z6618,Z1817,Z1817⟩,⟨Z2912,(R Z7720 u94 94),Z2912,Z2912⟩,Z3848⟩,⟨⟨(R u79 Z757 79),(R Z5748 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2172 106),(R Z6777 u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3106,Z4402⟩,⟨⟨Z1273,Z6120,Z1273,Z1273⟩,⟨Z2390,(R (R Z7123 u94 94) u108 108),Z2390,Z2390⟩,(R u63 Z3269 63),(R Z4897 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5056 u12 12) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1497 u85 85) u94 94),Z6420,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2679,(R (R Z7390 u108 108) u118 118),Z2679,Z2679⟩,Z3666⟩,⟨⟨(R Z562 u76 76),(R Z5276 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1871,(R Z6674 u108 108),Z1871,Z1871⟩,⟨(R Z2986 u42 42),Z7812,(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R (R (R Z3976 u12 12) u72 72) u76 76)⟩,⟨⟨(R Z887 u22 22),Z5872,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2240 u108 108),Z6828,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3152 127),Z4586⟩,⟨⟨Z1298,Z6158,Z1298,Z1298⟩,⟨(R Z2478 u40 40),(R (R Z7183 u82 82) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3324,(R (R (R Z4927 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4977 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z6204 u82 82),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z7233 u82 82) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3456⟩,⟨⟨(R u79 Z340 79),Z5135,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1628 u24 24),Z6491,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u38 Z2767 38),(R Z7634 u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3756⟩,⟨⟨(R Z693 u6 6),(R Z5541 u96 96),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u104 Z2006 104),(R Z6711 u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u106 Z3011 106),(R (R (R Z4077 u12 12) u76 76) u96 96)⟩,⟨⟨Z980,Z5984,Z980,Z980⟩,⟨Z2330,Z6882,Z2330,Z2330⟩,(R (R Z3225 u94 94) u118 118),(R (R (R Z4743 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z5006 u12 12) u76 76) u96 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1389,(R Z6232 u82 82),Z1389,Z1389⟩,⟨Z2594,(R Z7268 u82 82),Z2594,Z2594⟩,Z3536⟩,⟨⟨(R u65 Z440 65),(R Z5208 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1797,Z6590,Z1797,Z1797⟩,⟨Z2859,(R (R Z7680 u108 108) u118 118),Z2859,Z2859⟩,Z3810⟩,⟨⟨(R u79 Z744 79),Z5706,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2104 u33 33) u42 42),(R (R Z6759 u82 82) u108 108),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,Z3071,(R Z4146 u96 96)⟩,⟨⟨(R Z1181 u85 85),Z6019,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u38 Z2363 38),(R Z7102 u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3254 127),(R Z4822 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5043 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6290,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2660,(R Z7332 u94 94),Z2660,Z2660⟩,Z3619⟩,⟨⟨(R u106 Z495 106),(R Z5254 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u34 Z1822 34),(R Z6624 u118 118),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2940 113),(R (R Z7726 u94 94) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3861⟩,⟨⟨(R u15 Z766 15),(R Z5752 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6806,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,Z3115,Z4462⟩,⟨⟨Z1286,(R Z6128 u94 94),Z1286,Z1286⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7149,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3273 63),(R (R Z4909 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5063 u84 84),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1506,(R Z6431 u108 108),Z1506,Z1506⟩,⟨Z2687,(R Z7422 u85 85),Z2687,Z2687⟩,Z3682⟩,⟨⟨(R u15 Z622 15),Z5427,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1897 u33 33),(R Z6679 u108 108),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2991 u42 42),(R Z7851 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,(R Z4002 u72 72)⟩,⟨⟨Z922,Z5958,Z922,Z922⟩,⟨Z2250,(R (R Z6834 u94 94) u108 108),Z2250,Z2250⟩,(R u127 Z3163 127),Z4646⟩,⟨⟨Z1302,(R Z6164 u118 118),Z1302,Z1302⟩,⟨(R Z2503 u108 108),(R Z7187 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3352,(R (R (R Z4934 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4960 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1307,(R (R Z6174 u82 82) u85 85),Z1307,Z1307⟩,⟨(R u113 Z2525 113),(R Z7215 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3393⟩,⟨⟨(R u86 (R u70 Z290 70) 86),Z5102,(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨Z1516,Z6448,Z1516,Z1516⟩,⟨(R Z2697 u84 84),Z7577,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3704⟩,⟨⟨(R u79 Z648 79),Z5505,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1922 u102 102),(R Z6687 u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2998,(R Z4046 u72 72)⟩,⟨⟨Z963,(R Z5964 u82 82),Z963,Z963⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6851 u108 108),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3194,Z4708⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4988 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1364,(R (R Z6215 u82 82) u108 108),Z1364,Z1364⟩,⟨(R u49 Z2543 49),(R (R Z7239 u82 82) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3488⟩,⟨⟨(R Z349 u72 72),(R Z5145 u96 96),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6519 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),(R Z7640 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩,⟨⟨(R u70 Z708 70),Z5563,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u104 Z2061 104),(R Z6737 u94 94),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u63 Z3037 63),(R (R Z4092 u12 12) u76 76)⟩,⟨⟨(R Z991 u24 24),Z5996,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2344,(R (R Z7048 u82 82) u108 108),Z2344,Z2344⟩,(R u63 Z3234 63),(R (R (R Z4749 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5011 u12 12) u76 76) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1395,Z6258,Z1395,Z1395⟩,⟨(R u113 Z2621 113),(R (R Z7283 u82 82) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3561⟩,⟨⟨(R u65 Z450 65),(R Z5221 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1808,Z6600,Z1808,Z1808⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7687 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3829⟩,⟨⟨(R u79 Z749 79),(R Z5726 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z2112 106),(R Z6764 u85 85),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3091,(R (R Z4210 u84 84) u96 96)⟩,⟨⟨Z1256,Z6028,Z1256,Z1256⟩,⟨Z2377,Z7110,Z2377,Z2377⟩,(R u127 Z3259 127),(R (R Z4854 u72 72) u96 96)⟩⟩,⟨⟨⟨Z160,(R (R Z5049 u12 12) u76 76),Z160,Z160⟩,⟨Z1447,(R Z6338 u85 85),Z1447,Z1447⟩,⟨Z2668,Z7342,Z2668,Z2668⟩,Z3639⟩,⟨⟨Z512,(R (R Z5264 u84 84) u96 96),Z512,Z512⟩,⟨(R u34 Z1833 34),(R Z6656 u108 108),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2953 113),(R Z7731 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5824,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2204,Z6820,Z2204,Z2204⟩,(R Z3122 u108 108),Z4502⟩,⟨⟨Z1291,Z6140,Z1291,Z1291⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7172 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3295 127),(R (R Z4919 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4967 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1318,(R Z6188 u82 82),Z1318,Z1318⟩,⟨(R u113 Z2529 113),(R Z7224 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3399⟩,⟨⟨(R u15 Z305 15),Z5110,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6464,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),(R Z7587 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3726⟩,⟨⟨(R u79 Z659 79),(R Z5521 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z6698,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,Z3004,(R (R Z4062 u12 12) u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z5970 u85 85),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2317,Z6860,Z2317,Z2317⟩,Z3198,(R (R (R Z4733 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4992 u12 12) u76 76),Z35,Z35⟩,⟨Z1375,(R Z6220 u82 82),Z1375,Z1375⟩,⟨(R u49 (R u34 Z2547 34) 49),(R (R Z7244 u82 82) u94 94),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3495⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z5153,(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1783,(R Z6531 u94 94),Z1783,Z1783⟩,⟨(R u127 Z2837 127),Z7657,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3767⟩,⟨⟨(R Z720 u94 94),Z5585,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6749 u82 82) u85 85),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,(R u127 Z3051 127),(R (R Z4106 u12 12) u76 76)⟩,⟨⟨(R Z1046 u22 22),Z6007,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z2350 38),(R Z7052 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u63 Z3247 63),(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5017 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1401,(R Z6274 u108 108),Z1401,Z1401⟩,⟨(R u113 Z2632 113),(R (R Z7288 u82 82) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3591⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z5225 u84 84),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1813,(R Z6612 u108 108),Z1813,Z1813⟩,⟨(R u88 Z2903 88),(R Z7708 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3842⟩,⟨⟨(R u79 Z753 79),(R Z5745 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2135,(R Z6774 u108 108),Z2135,Z2135⟩,Z3096,(R Z4250 u84 84)⟩,⟨⟨Z1264,Z6106,Z1264,Z1264⟩,⟨Z2384,(R Z7116 u118 118),Z2384,Z2384⟩,(R u63 Z3266 63),(R (R Z4858 u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5053 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6406 u94 94),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2672,(R Z7365 u108 108),Z2672,Z2672⟩,Z3647⟩,⟨⟨(R u79 Z555 79),(R Z5272 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 Z1851 104),Z6670,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2961,(R Z7808 u108 108),Z2961,Z2961⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5858,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2236 u108 108),Z6825,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3128 63),(R Z4538 u96 96)⟩,⟨⟨Z1295,(R Z6150 u108 108),Z1295,Z1295⟩,⟨(R Z2475 u40 40),(R (R Z7177 u82 82) u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3317,(R (R (R Z4924 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4973 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z6199 u82 82),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2533 113),(R Z7229 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3420⟩,⟨⟨(R u15 Z315 15),(R Z5127 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6482,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2750 u85 85) u118 118),Z7629,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3735⟩,⟨⟨Z677,(R Z5532 u96 96),Z677,Z677⟩,⟨(R Z2001 u40 40),(R Z6704 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u106 Z3008 106),(R (R Z4072 u12 12) u76 76)⟩,⟨⟨Z974,Z5980,Z974,Z974⟩,⟨Z2327,Z6878,Z2327,Z2327⟩,Z3209,(R (R (R Z4739 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5001 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1383,(R (R Z6227 u82 82) u118 118),Z1383,Z1383⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z7262 u82 82),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3517⟩,⟨⟨(R u1 Z426 1),Z5188,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1789 u33 33),(R Z6582 u108 108),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u127 Z2850 127),(R Z7673 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3793⟩,⟨⟨(R u15 Z741 15),Z5671,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),(R Z6755 u82 82),(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,(R u127 Z3062 127),(R (R Z4116 u12 12) u76 76)⟩,⟨⟨(R u88 Z1161 88),Z6014,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u38 Z2357 38),Z7067,(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3251 127),(R (R Z4774 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5030 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1409,Z6282,Z1409,Z1409⟩,⟨(R u113 Z2636 113),(R (R Z7292 u82 82) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3616⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z5232 u84 84),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1818,Z6619,Z1818,Z1818⟩,⟨(R u49 Z2920 49),(R (R Z7723 u94 94) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3849⟩,⟨⟨(R u15 Z760 15),(R Z5749 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2181 106),Z6778,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3108,Z4424⟩,⟨⟨Z1282,Z6122,Z1282,Z1282⟩,⟨(R u106 Z2393 106),(R Z7125 u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3270 63),(R (R (R Z4904 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5059 u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1501,Z6426,Z1501,Z1501⟩,⟨Z2681,Z7392,Z2681,Z2681⟩,Z3670⟩,⟨⟨Z618,(R Z5288 u84 84),Z618,Z618⟩,⟨(R u38 Z1873 38),(R Z6675 u108 108),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2988 u42 42),(R (R Z7844 u108 108) u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩,(R (R Z3982 u72 72) u84 84)⟩,⟨⟨Z888,Z5930,Z888,Z888⟩,⟨Z2241,(R Z6830 u94 94),Z2241,Z2241⟩,(R u127 Z3153 127),Z4634⟩,⟨⟨Z1299,Z6159,Z1299,Z1299⟩,⟨(R Z2479 u40 40),(R Z7184 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3326,(R (R (R Z4931 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4978 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z6210 u82 82),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2537 113),(R Z7234 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3460⟩,⟨⟨(R u79 Z341 79),Z5137,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1629,Z6492,Z1629,Z1629⟩,⟨(R Z2775 u22 22),(R Z7635 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3758⟩,⟨⟨(R Z695 u6 6),Z5545,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u104 Z2007 104),(R Z6731 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3013,(R (R (R Z4078 u12 12) u76 76) u96 96)⟩,⟨⟨Z984,(R Z5986 u94 94),Z984,Z984⟩,⟨Z2331,(R Z7037 u82 82),Z2331,Z2331⟩,(R Z3226 u94 94),(R (R (R Z4745 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5007 u12 12) u76 76) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1390,(R Z6234 u85 85),Z1390,Z1390⟩,⟨(R u49 Z2597 49),(R Z7269 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3542⟩,⟨⟨(R u65 Z441 65),(R Z5210 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1798,Z6591,Z1798,Z1798⟩,⟨(R Z2880 u40 40),(R Z7681 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3813⟩,⟨⟨(R u79 Z745 79),(R Z5709 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z6760 u82 82),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,Z3085,Z4172⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z6022 u118 118),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2364,Z7104,Z2364,Z2364⟩,(R u127 Z3255 127),(R (R Z4838 u72 72) u96 96)⟩⟩,⟨⟨⟨Z139,(R (R Z5044 u12 12) u76 76),Z139,Z139⟩,⟨(R (R Z1442 u84 84) u96 96),Z6291,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2664,(R Z7338 u108 108),Z2664,Z2664⟩,Z3620⟩,⟨⟨(R u106 Z503 106),(R Z5257 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1826,Z6627,Z1826,Z1826⟩,⟨(R u113 Z2943 113),(R Z7727 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3864⟩,⟨⟨(R u15 Z767 15),Z5774,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6807 u94 94),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,(R Z3118 u108 108),(R Z4470 u96 96)⟩,⟨⟨Z1287,Z6134,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7150 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3274 63),(R (R (R Z4910 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z5068 u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1507,(R Z6432 u108 108),Z1507,Z1507⟩,⟨Z2690,(R (R Z7429 u85 85) u108 108),Z2690,Z2690⟩,Z3686⟩,⟨⟨(R u15 Z634 15),(R Z5454 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1911,(R (R Z6682 u108 108) u118 118),Z1911,Z1911⟩,Z2992,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z934,Z5959,Z934,Z934⟩,⟨Z2259,(R Z6835 u94 94),Z2259,Z2259⟩,(R u127 Z3164 127),Z4674⟩,⟨⟨Z1303,Z6166,Z1303,Z1303⟩,⟨(R u49 Z2509 49),(R (R Z7190 u82 82) u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3355,(R (R (R Z4935 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4962 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1308,(R Z6182 u82 82),Z1308,Z1308⟩,⟨(R u113 Z2526 113),(R (R Z7216 u82 82) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3394⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),Z5103,(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1519,(R Z6450 u94 94),Z1519,Z1519⟩,⟨(R Z2698 u84 84),(R (R Z7583 u94 94) u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3706⟩,⟨⟨(R u79 Z656 79),Z5509,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6691,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,(R u106 Z3001 106),(R (R Z4052 u12 12) u76 76)⟩,⟨⟨(R Z964 u84 84),Z5966,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6853,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3195,Z4718⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4989 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1369,(R (R Z6216 u82 82) u108 108),Z1369,Z1369⟩,⟨(R u49 (R u34 Z2544 34) 49),(R (R Z7240 u82 82) u94 94),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3489⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R Z5146 u96 96),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6522 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),(R (R Z7641 u94 94) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩,⟨⟨Z710,Z5577,Z710,Z710⟩,⟨(R u104 Z2062 104),Z6745,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u127 Z3045 127),(R (R Z4098 u12 12) u76 76)⟩,⟨⟨(R Z992 u24 24),Z5998,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2345,(R Z7049 u82 82),Z2345,Z2345⟩,(R u63 Z3238 63),(R (R (R Z4750 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5013 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1396,Z6260,Z1396,Z1396⟩,⟨(R u113 Z2622 113),(R (R Z7284 u82 82) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3564⟩,⟨⟨(R u65 Z452 65),(R Z5222 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1809,Z6608,Z1809,Z1809⟩,⟨(R u88 Z2892 88),(R (R Z7700 u94 94) u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3830⟩,⟨⟨(R u79 Z750 79),(R Z5729 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z2113 106),Z6767,(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3092,(R Z4222 u84 84)⟩,⟨⟨Z1259,(R Z6102 u82 82),Z1259,Z1259⟩,⟨Z2378,(R Z7113 u108 108),Z2378,Z2378⟩,(R u127 Z3261 127),(R (R Z4855 u72 72) u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5050 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1452,(R Z6346 u85 85),Z1452,Z1452⟩,⟨Z2669,(R Z7350 u94 94),Z2669,Z2669⟩,Z3641⟩,⟨⟨(R u15 Z531 15),(R (R Z5265 u84 84) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u34 Z1834 34),Z6659,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2955 113),(R Z7788 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3876⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5834,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2214,Z6821,Z2214,Z2214⟩,(R Z3123 u108 108),Z4508⟩,⟨⟨Z1292,Z6146,Z1292,Z1292⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7173 u82 82) u85 85),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3296 127),(R (R Z4920 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R (R Z4968 u12 12) u76 76) u96 96),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1324,(R (R Z6190 u82 82) u94 94),Z1324,Z1324⟩,⟨(R u113 Z2530 113),(R (R Z7225 u82 82) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3412⟩,⟨⟨(R u15 Z308 15),Z5111,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6472,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z7604,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3729⟩,⟨⟨(R u79 Z660 79),Z5522,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u38 (R Z1948 u6 6) 38) u40 40),Z6699,(R (R u38 (R Z1948 u6 6) 38) u40 40),(R (R u38 (R Z1948 u6 6) 38) u40 40)⟩,(R u106 Z3005 106),(R (R Z4064 u12 12) u76 76)⟩,⟨⟨Z969,(R Z5971 u85 85),Z969,Z969⟩,⟨Z2318,(R Z6875 u108 108),Z2318,Z2318⟩,Z3199,(R (R (R (R Z4734 u12 12) u72 72) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4996 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1376,(R Z6222 u82 82),Z1376,Z1376⟩,⟨(R u49 Z2548 49),(R (R Z7245 u82 82) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3496⟩,⟨⟨Z406,Z5156,Z406,Z406⟩,⟨(R Z1786 u33 33),(R Z6532 u94 94),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u127 Z2846 127),(R Z7662 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3771⟩,⟨⟨(R u15 Z726 15),(R Z5653 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z6751 u82 82),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,(R u127 Z3056 127),(R (R Z4108 u12 12) u76 76)⟩,⟨⟨(R Z1048 u22 22),Z6008,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2351,Z7056,Z2351,Z2351⟩,(R u127 Z3248 127),(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5018 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1403,(R Z6275 u108 108),Z1403,Z1403⟩,⟨(R u113 Z2633 113),(R Z7289 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3593⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z5227 u84 84),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1814,Z6615,Z1814,Z1814⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7709 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3845⟩,⟨⟨(R u79 Z754 79),(R Z5746 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z2168 106),Z6775,(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3099,Z4356⟩,⟨⟨Z1265,(R Z6110 u85 85),Z1265,Z1265⟩,⟨(R u106 Z2386 106),Z7117,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u63 Z3267 63),(R Z4894 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5054 u12 12) u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6408 u94 94),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2673,(R Z7368 u118 118),Z2673,Z2673⟩,Z3649⟩,⟨⟨(R u79 Z556 79),(R Z5273 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 Z1863 104),Z6671,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2965,(R Z7809 u108 108),Z2965,Z2965⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5865,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2237 u108 108),Z6826,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3140 63),(R Z4542 u96 96)⟩,⟨⟨Z1296,(R Z6151 u108 108),Z1296,Z1296⟩,⟨(R Z2476 u40 40),(R Z7180 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3318,(R (R (R Z4925 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4975 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1337 u94 94),(R Z6200 u82 82),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2534 113),(R Z7230 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3452⟩,⟨⟨(R u15 Z318 15),Z5128,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6488 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u38 Z2756 38),Z7631,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3739⟩,⟨⟨Z683,(R Z5536 u96 96),Z683,Z683⟩,⟨(R Z2002 u40 40),Z6706,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3009,(R (R Z4074 u12 12) u76 76)⟩,⟨⟨Z978,Z5982,Z978,Z978⟩,⟨Z2328,(R Z6879 u118 118),Z2328,Z2328⟩,Z3215,(R (R (R (R Z4740 u12 12) u72 72) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R (R Z5002 u12 12) u76 76) u96 96),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1387,(R Z6230 u82 82),Z1387,Z1387⟩,⟨(R u113 Z2569 113),(R (R Z7263 u82 82) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3521⟩,⟨⟨(R u65 Z434 65),Z5189,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1791 u33 33),(R Z6583 u108 108),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u127 Z2852 127),(R Z7678 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3794⟩,⟨⟨(R u79 Z742 79),Z5686,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2083,(R Z6756 u82 82),Z2083,Z2083⟩,(R u127 Z3063 127),(R (R Z4118 u12 12) u76 76)⟩,⟨⟨(R u88 Z1162 88),Z6015,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2358,(R Z7081 u85 85),Z2358,Z2358⟩,(R u127 Z3252 127),(R (R Z4780 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5034 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1412,(R Z6286 u118 118),Z1412,Z1412⟩,⟨Z2645,(R Z7304 u85 85),Z2645,Z2645⟩,Z3617⟩,⟨⟨Z491,(R Z5234 u84 84),Z491,Z491⟩,⟨(R u34 Z1820 34),Z6620,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2921 49),(R (R Z7724 u94 94) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩,⟨⟨(R u15 Z761 15),(R Z5750 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z6782 u85 85) u94 94),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,Z3110,Z4430⟩,⟨⟨Z1283,Z6124,Z1283,Z1283⟩,⟨(R Z2398 u102 102),(R Z7127 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3271 63),(R (R Z4907 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,(R Z5061 u84 84),Z194,Z194⟩,⟨Z1503,Z6428,Z1503,Z1503⟩,⟨Z2684,(R Z7395 u118 118),Z2684,Z2684⟩,Z3672⟩,⟨⟨(R u15 Z619 15),(R Z5308 u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u38 Z1880 38),(R Z6676 u108 108),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2989 u42 42),(R (R Z7846 u108 108) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R (R Z3984 u72 72) u84 84)⟩,⟨⟨(R Z889 u22 22),(R Z5934 u108 108),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2247,(R Z6831 u94 94),Z2247,Z2247⟩,(R u127 Z3154 127),Z4636⟩,⟨⟨Z1300,(R Z6162 u118 118),Z1300,Z1300⟩,⟨(R u104 Z2494 104),(R Z7185 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3327,(R (R (R Z4932 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4980 u12 12) u76 76) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1341,(R Z6211 u82 82),Z1341,Z1341⟩,⟨(R u113 Z2540 113),(R Z7235 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3462⟩,⟨⟨(R u79 Z343 79),(R Z5138 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1630 u24 24),(R Z6512 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2806,(R Z7637 u94 94),Z2806,Z2806⟩,Z3759⟩,⟨⟨(R u70 Z702 70),Z5548,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u104 Z2009 104),Z6732,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3018,(R (R (R Z4080 u12 12) u76 76) u96 96)⟩,⟨⟨Z985,(R Z5988 u94 94),Z985,Z985⟩,⟨Z2338,(R Z7040 u82 82),Z2338,Z2338⟩,(R (R Z3227 u94 94) u118 118),(R (R (R Z4746 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z5008 u12 12) u76 76) u96 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1392,Z6242,Z1392,Z1392⟩,⟨(R u49 Z2598 49),(R (R Z7270 u82 82) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3553⟩,⟨⟨(R u65 Z446 65),(R (R Z5211 u84 84) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1799,(R Z6594 u118 118),Z1799,Z1799⟩,⟨(R (R Z2882 u24 24) u40 40),Z7682,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3816⟩,⟨⟨(R u79 Z746 79),(R Z5714 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6761 u82 82),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,Z3086,Z4176⟩,⟨⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96),(R Z6023 u118 118),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96)⟩,⟨(R u38 Z2368 38),Z7106,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3256 127),(R Z4848 u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z5045 u12 12) u76 76),Z141,Z141⟩,⟨(R (R Z1443 u76 76) u96 96),Z6292,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2665,Z7339,Z2665,Z2665⟩,Z3632⟩,⟨⟨(R u106 Z504 106),(R (R Z5258 u84 84) u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1827,Z6628,Z1827,Z1827⟩,⟨(R u113 Z2946 113),(R (R Z7728 u94 94) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3866⟩,⟨⟨(R u15 Z768 15),Z5775,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2189,Z6815,Z2189,Z2189⟩,Z3119,Z4474⟩,⟨⟨Z1288,Z6135,Z1288,Z1288⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7166 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3291 127),(R (R Z4911 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5069 u84 84),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1510,Z6434,Z1510,Z1510⟩,⟨Z2694,(R Z7567 u94 94),Z2694,Z2694⟩,Z3697⟩,⟨⟨(R u79 Z645 79),(R Z5460 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1918 u102 102),(R (R Z6683 u108 108) u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u106 Z2994 106),(R Z4030 u72 72)⟩,⟨⟨Z941,Z5960,Z941,Z941⟩,⟨(R Z2263 u42 42),(R Z6836 u94 94),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u127 Z3165 127),Z4694⟩,⟨⟨Z1304,Z6168,Z1304,Z1304⟩,⟨(R u49 Z2511 49),(R (R (R Z7197 u82 82) u85 85) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3357,(R (R (R Z4936 u12 12) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21439 ok21439)
