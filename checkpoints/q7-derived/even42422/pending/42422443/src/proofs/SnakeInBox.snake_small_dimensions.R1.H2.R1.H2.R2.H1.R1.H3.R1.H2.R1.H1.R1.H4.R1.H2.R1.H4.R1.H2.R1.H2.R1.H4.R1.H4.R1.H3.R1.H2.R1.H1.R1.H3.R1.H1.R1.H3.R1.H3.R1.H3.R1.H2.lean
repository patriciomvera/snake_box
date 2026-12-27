import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s23230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783720904101576748) (lf 57349) (lf 57349)) (node (lf 1026913085091496068) (lf 8053653556) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436432453) (lf 101164197019656) (lf 5436432453) (lf 5436432453)) (node (lf 13724936103172250681444) (lf 7305793452179133595690) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731907719) (lf 10939531350) (lf 9731907719) (lf 9731907719)) (node (lf 33538124898317) (lf 122608700391436) (lf 33538124898317) (lf 33538124898317)) (node (lf 16309248211) (lf 882795691481792524) (lf 16309248211) (lf 16309248211)) (node (lf 2105595) (lf 7231970451485188653106) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 8855193845887406506012) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 860285396771553322) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450596896) (lf 6936714443421567451156) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326251) (lf 8560199086184591867974) (lf 3326251) (lf 3326251))) (node (node (lf 85837127663781805736280084) (lf 92365419888680) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399599773) (lf 122609103372362) (lf 103916399599773) (lf 103916399599773)) (node (lf 131957033582820) (lf 11006738468) (lf 131957033582820) (lf 131957033582820)) (lf 3178869))) (node (node (node (lf 1597587) (lf 107214061436974) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 102261024423994) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241689613) (lf 7231952413996934955016) (lf 6241689613) (lf 6241689613)) (node (lf 70926621122617) (lf 127555697705016) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13624500363) (lf 1135039060579942512) (lf 13624500363) (lf 13624500363)) (node (lf 1360112928808026126) (lf 860285395295158292) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 2007189) (lf 13959299084) (lf 2007189) (lf 2007189)) (node (lf 8658067553) (lf 7231970454783723536440) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537312403) (lf 1134992876326256668) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 13289119814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 127553281785876) (lf 1990851) (lf 1990851)) (node (lf 3473729) (lf 9003002010946742485066) (lf 3473729) (lf 3473729))) (node (node (lf 221199) (lf 94562832252972) (lf 221199) (lf 221199)) (node (lf 175930450837536) (lf 738665108095467528) (lf 175930450837536) (lf 175930450837536)) (node (lf 7315742765) (lf 8560172045895129923620) (lf 7315742765) (lf 7315742765)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 100066497462326) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 860277697908342792) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125265038) (lf 8117459179931387346952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980598971) (lf 127556503011396) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956875) (lf 774698304234946576) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 860280998322323492) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 1098979471933243404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 936849884811231288) (lf 3350935) (lf 3350935))) (node (node (lf 1237129) (lf 8043555127638289121320) (lf 1237129) (lf 1237129)) (node (lf 11585104750433446281242) (lf 105015306715186) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15638241445) (lf 9002857866071852417044) (lf 15638241445) (lf 15638241445)) (node (lf 3457359) (lf 1044956067077619804) (lf 3457359) (lf 3457359))) (node (node (lf 1826959) (lf 94564443029548) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 6789068426640514777096) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 1098968476817391652) (lf 16040943791) (lf 16040943791)) (lf 927831143100301328))) (node (node (node (lf 13355835527) (lf 119859854393416) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 122604674187272) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223377) (lf 738671705165299724) (lf 6510223377) (lf 6510223377)) (node (lf 139105067245757) (lf 120960238452816) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10035389081661512712200) (lf 981863889644355600) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64324987412501) (lf 1044940127917113380) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980353243) (lf 945870276460675084) (lf 16980353243) (lf 16980353243)) (node (lf 3473693) (lf 8117459212916736180292) (lf 3473693) (lf 3473693))) (node (node (lf 10537361555) (lf 819747495990444072) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 1044942878508122180) (lf 1548349) (lf 1548349)) (node (lf 16577781959) (lf 91270471270436) (lf 16577781959) (lf 16577781959)) (lf 3490145)) (node (node (lf 1351843) (lf 1135001672419835948) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 7305649318299359805448) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679251) (lf 8560280133385698639910) (lf 7852679251) (lf 7852679251)) (lf 1134996726765027356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764099630121004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56627600613383) (lf 1135020364117164084) (lf 56627600613383) (lf 56627600613383)) (node (lf 7315480645) (lf 111059801817096) (lf 7315480645) (lf 7315480645)) (node (lf 16980549861) (lf 990885383758381098) (lf 16980549861) (lf 16980549861))) (node (node (lf 92918464454789) (lf 119857706958938) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723173) (lf 122609103093772) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728709) (lf 1044925280483049484) (lf 1728709) (lf 1728709)) (node (lf 2105535) (lf 882803390747803698) (lf 2105535) (lf 2105535))) (node (node (lf 14161240211) (lf 6862963500321660567580) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 990896932791222314) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1892581) (lf 9002749779680795328532) (lf 1892581) (lf 1892581)) (node (lf 3162419) (lf 8117513257211776352326) (lf 3162419) (lf 3162419))) (node (node (lf 103914654638229) (lf 1080956277062631464) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916332482716) (lf 1044950575089516626) (lf 103916332482716) (lf 103916332482716)) (node (lf 131957033566376) (lf 7305712384087305895972) (lf 131957033566376) (lf 131957033566376)) (lf 3375481))) (node (node (node (lf 1409359877) (lf 102265520603188) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 119853210615880) (lf 31338833174565) (lf 31338833174565)) (node (lf 100948774286038799349235726) (lf 7231970428395444469768) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13872528070710259515448) (lf 108864268189756) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3020005387) (lf 6346382602065745772560) (lf 3020005387) (lf 3020005387)) (node (lf 96218744414351) (lf 891817739512496148) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672326) (lf 884748) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1056889) (lf 7305793459875714990136) (lf 1056889) (lf 1056889))) (node (node (lf 1220741) (lf 85769960620060) (lf 1220741) (lf 1220741)) (node (lf 3825655849) (lf 14966997074) (lf 3825655849) (lf 3825655849)) (node (lf 7315726437) (lf 7231925398996240449556) (lf 7315726437) (lf 7315726437)) (node (lf 3178821) (lf 8560235120479169036368) (lf 3178821) (lf 3178821))) (node (node (lf 1319063) (lf 94564442865708) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 882780298318807048) (lf 614467) (lf 614467)) (node (lf 110016824881924623630630956) (lf 8560181053094384680996) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3506559))) (node (node (node (lf 1105927) (lf 107214598504502) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 12818907144) (lf 101716168319113) (lf 101716168319113)) (node (lf 6510223439) (lf 8117477194329896861704) (lf 6510223439) (lf 6510223439)) (node (lf 16846250171) (lf 114362497499206) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222795) (lf 774698307187736592) (lf 11745222795) (lf 11745222795)) (node (lf 1089971177395601554) (lf 860285396368900132) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956382669815962) (lf 936856480001851404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 9003002001051137835064) (lf 3211529) (lf 3211529))) (node (node (lf 12416360585) (lf 9297933724652820332584) (lf 12416360585) (lf 12416360585)) (node (lf 138001394393267) (lf 1004411580903374904) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892455) (lf 8560181044298291658772) (lf 1892455) (lf 1892455)) (lf 3293523)) (node (node (lf 270365) (lf 927836087681400876) (lf 270365) (lf 270365)) (node (lf 126457663250626) (lf 7453151213295266594824) (lf 126457663250626) (lf 126457663250626)) (node (lf 13577380161132323242064) (lf 101166210285606) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 89619862126608))) (node (node (node (lf 7305658333200028598407) (lf 13087014984) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 122605478772748) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843385361) (lf 882786895388639244) (lf 62127843385361) (lf 62127843385361)) (node (lf 1153060609606975708) (lf 120960372670546) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 936836693155233928) (lf 1134986279256653840) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339638464533) (lf 1099000915631702052) (lf 31339638464533) (lf 31339638464533)) (node (lf 138553297944732) (lf 1098992666072973324) (lf 138553297944732) (lf 138553297944732)) (node (lf 3490079) (lf 7674755369545411149892) (lf 3490079) (lf 3490079))) (node (node (lf 12550627475) (lf 837761896110571560) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 1099000917779185732) (lf 8389107771) (lf 8389107771)) (node (lf 62129454243913) (lf 6936741473815424745508) (lf 62129454243913) (lf 62129454243913)) (lf 3228003)) (node (node (lf 1351717) (lf 1135002771930906670) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077023240) (lf 738665112927502344) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577896691) (lf 103365502009386) (lf 16577896691) (lf 16577896691)) (lf 107213658423336)))) (node (node (node (node (lf 1335429) (lf 107213927219244) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 1135026961187029044) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315480589) (lf 127552476479496) (lf 7315480589) (lf 7315480589)) (node (lf 8121147479) (lf 114361155321906) (lf 8121147479) (lf 8121147479))) (node (node (lf 1138699) (lf 1135026965952036954) (lf 1138699) (lf 1138699)) (node (lf 103365704237220) (lf 12818677772) (lf 103365704237220) (lf 103365704237220)) (node (lf 16443482323) (lf 1044926379994693644) (lf 16443482323) (lf 16443482323)) (node (lf 2023663) (lf 8117477217419641045042) (lf 2023663) (lf 2023663))) (node (node (lf 29139004465171) (lf 774704905868115996) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 1098983323848310826) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876131) (lf 97866467393556) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 9003002008747719229510) (lf 3424567) (lf 3424567))) (node (node (lf 990879889489084564) (lf 1134999473396580392) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 138551150084252) (lf 1044956072647655516) (lf 138551150084252) (lf 138551150084252)) (node (lf 7181262891) (lf 9002812838871671652388) (lf 7181262891) (lf 7181262891)) (lf 3473785))) (node (node (node (lf 2483134469) (lf 13086933044) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999399) (lf 138546787385416) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967755) (lf 7453367386077380771848) (lf 131405666967755) (lf 131405666967755)) (node (lf 2056315) (lf 127555966140476) (lf 2056315) (lf 2056315))) (node (node (lf 3020136461) (lf 702640714760290320) (lf 3020136461) (lf 3020136461)) (node (lf 1071961176664260774) (lf 936853735786283028) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398278219) (lf 1098976173398310924) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050865) (lf 882806689282687032) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237139) (lf 1134992876326617116) (lf 1237139) (lf 1237139)) (node (lf 8120639541) (lf 16376389748) (lf 8120639541) (lf 8120639541)) (node (lf 7852630117) (lf 801722104780570644) (lf 7852630117) (lf 7852630117)) (node (lf 3162439) (lf 9003002014245277368400) (lf 3162439) (lf 3162439))) (node (node (lf 1269911) (lf 819749696624312364) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 990866690986311688) (lf 1663171) (lf 1663171)) (node (lf 7449927759) (lf 8117504231320823922724) (lf 7449927759) (lf 7449927759)) (lf 878287698908119056))) (node (node (node (lf 4764803079) (lf 102265520914490) (lf 4764803079) (lf 4764803079)) (node (lf 828755251310133384) (lf 1004410478170505224) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843434569) (lf 8117513223126915891208) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727329366109) (lf 13288439878) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892968591) (lf 819734300642934800) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579237) (lf 1004410480049553444) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555816989) (lf 1098986069003108364) (lf 53332555816989) (lf 53332555816989)) (node (lf 3457297) (lf 8560172059089269456956) (lf 3457297) (lf 3457297))) (node (node (lf 1319049) (lf 837761893560385576) (lf 1319049) (lf 1319049)) (node (lf 102816351084699) (lf 1099000916973879352) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 909808495837659156) (lf 7047274535) (lf 7047274535)) (lf 3359067)) (node (node (lf 794657) (lf 94566053756972) (lf 794657) (lf 794657)) (node (lf 1035941177349128326) (lf 9002677715489687502856) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 141303419314385) (lf 114360350015526) (lf 141303419314385) (lf 141303419314385)) (lf 107212048367632))) (node (node (node (lf 22541129293829) (lf 13087211592) (lf 22541129293829) (lf 22541129293829)) (node (lf 8633913991695816810658) (lf 105014769303564) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14027440272) (lf 990873288056143884) (lf 14027440272) (lf 14027440272)) (node (lf 1153060609204125884) (lf 14764834908) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 114359947894920) (lf 1080943082923098128) (lf 114359947894920) (lf 114359947894920)) (node (lf 64325524299813) (lf 1004403883113906214) (lf 64325524299813) (lf 64325524299813)) (node (lf 778327) (lf 1044956066809085964) (lf 778327) (lf 778327)) (node (lf 3260709) (lf 8560226106682844512324) (lf 3260709) (lf 3260709))) (node (node (lf 14698373275) (lf 981877083783888936) (lf 14698373275) (lf 14698373275)) (node (lf 4094074925) (lf 990900782491205702) (lf 4094074925) (lf 4094074925)) (node (lf 62129454227529) (lf 103365099356196) (lf 62129454227529) (lf 62129454227529)) (lf 3309929)) (node (node (lf 88255274414891845003001860) (lf 100061329932340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416439435) (lf 747672312182259720) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880243) (lf 11409391658) (lf 16577880243) (lf 16577880243)) (lf 92365419511843)))) (node (node (node (node (lf 1335431) (lf 1135001675037114412) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 138546787582004) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315628113) (lf 7305712368694143107080) (lf 7315628113) (lf 7315628113)) (node (lf 16577880247) (lf 103366441533496) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476787339) (lf 13087211616) (lf 11476787339) (lf 11476787339)) (node (lf 12617883812) (lf 1004392886789505044) (lf 12617883812) (lf 12617883812)) (node (lf 2007261) (lf 12616957964) (lf 2007261) (lf 2007261)) (node (lf 9445859000902036996286) (lf 990889781804892210) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1243022086335799314) (lf 85766739230748) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 7010591510958326464662) (lf 12819333180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 108861583835156) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 936859780415881290) (lf 3350935) (lf 3350935))) (node (node (lf 990895282853224596) (lf 783720901215895596) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 175925887434784) (lf 1099005865245966440) (lf 175925887434784) (lf 175925887434784)) (node (lf 16846250155) (lf 9002839860469435924516) (lf 16846250155) (lf 16846250155)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 10939727924) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 122604673400840) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813078204559) (lf 882780301003620360) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255135803) (lf 111063828348996) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 7600815242275805528080) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 1044940126843371540) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 936849882931986444) (lf 138003542139083) (lf 138003542139083)) (node (lf 3219847) (lf 891813888537444408) (lf 3219847) (lf 3219847))) (node (node (lf 12282159239) (lf 6862963506918730334248) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 909832140035276850) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 8117396136133673811988) (lf 7852564517) (lf 7852564517)) (node (lf 3490121) (lf 8560280157574954451026) (lf 3490121) (lf 3490121))) (node (node (lf 1237135) (lf 837764095133827116) (lf 1237135) (lf 1237135)) (node (lf 4899512325) (lf 6124985639985762959368) (lf 4899512325) (lf 4899512325)) (node (lf 16175194343) (lf 990882085223497764) (lf 16175194343) (lf 16175194343)) (lf 107212047810576))) (node (node (node (lf 10134560903) (lf 1135009371618508858) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962452104) (lf 1004417075240370184) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510223433) (lf 9003001974662858768392) (lf 6510223433) (lf 6510223433)) (node (lf 114852675792889672121417788) (lf 120959835799626) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82209907356971112272592904) (lf 819734303461523472) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538661834773) (lf 1004413778584485924) (lf 33538661834773) (lf 33538661834773)) (node (lf 8389402717) (lf 945866977925742604) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 9003002003250161090620) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 92365419610152) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 936856487451033668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257863) (lf 8560280123490093989908) (lf 15638257863) (lf 15638257863)) (lf 3375457)) (node (node (lf 303139) (lf 1080958476085887020) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 6567779555349635563528) (lf 57729796874311) (lf 57729796874311)) (node (lf 140753663541456) (lf 134151559610406) (lf 140753663541456) (lf 140753663541456)) (lf 107212853280796))) (node (node (node (lf 79791760605864921497911300) (lf 113262784675918) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 105015306240012) (lf 1417261) (lf 1417261)) (node (lf 16107839632) (lf 11006148620) (lf 16107839632) (lf 16107839632)) (node (lf 1007735) (lf 16375513196) (lf 1007735) (lf 1007735))) (node (node (lf 5570256915) (lf 756690502795198492) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025198314593222676) (lf 1004423674323501094) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12987084341976450695248) (lf 1099005860212703244) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326247) (lf 990899677409542212) (lf 3326247) (lf 3326247))) (node (node (lf 51129237020685) (lf 1134999473396187176) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107757) (lf 122608834936902) (lf 8389107757) (lf 8389107757)) (node (lf 66527500509225) (lf 114360215797796) (lf 66527500509225) (lf 66527500509225)) (lf 3457393)) (node (node (lf 125905692565637) (lf 102262634922036) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 8117333079141820743688) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007157) (lf 6936804527508742930474) (lf 2007157) (lf 2007157)) (lf 1080956280485314600))))) (node (node (node (node (node (lf 155653) (lf 94568939159596) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 138546787188788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315529803) (lf 103363220307976) (lf 7315529803) (lf 7315529803)) (node (lf 13724918087124272316468) (lf 7453367404769078444074) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 92918464454791) (lf 13087014998) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723179) (lf 108864469516300) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698569875) (lf 909817289648668684) (lf 14698569875) (lf 14698569875)) (node (lf 2105591) (lf 9002857882564526833714) (lf 2105591) (lf 2105591))) (node (node (lf 12013723795) (lf 756690507358601244) (lf 12013723795) (lf 12013723795)) (node (lf 11437512781245968695334) (lf 882810541734133802) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 843877) (lf 7305649324896429572116) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 8117504250012521594950) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736280076) (lf 981877084186689576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021037) (lf 1004418179583852624) (lf 139100906021037) (lf 139100906021037)) (node (lf 1080992019110461608) (lf 134151425392676) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3277173))) (node (node (node (lf 7158066364012550996100) (lf 107214061633582) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 113256140750920) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315431437) (lf 8117396129536604045320) (lf 7315431437) (lf 7315431437)) (node (lf 66528306077753) (lf 12348915768) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 909820593553129611) (lf 138549404860536) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1360147563759878158) (lf 1004400583371014164) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 14832672917) (lf 14093533196) (lf 14832672917) (lf 14832672917)) (node (lf 1056893) (lf 7305757431078695960632) (lf 1056893) (lf 1056893))) (node (node (lf 1220755) (lf 837755297430192156) (lf 1220755) (lf 1220755)) (node (lf 1515577) (lf 14966898758) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 9932996628) (lf 1990819) (lf 1990819)) (node (lf 3506497) (lf 1044946171472969802) (lf 3506497) (lf 3506497))) (node (node (lf 188431) (lf 927836086473228332) (lf 188431) (lf 188431)) (node (lf 1597507) (lf 747672307484426248) (lf 1597507) (lf 1597507)) (node (lf 8389533805) (lf 882795694166409252) (lf 8389533805) (lf 8389533805)) (lf 3408255))) (node (node (node (lf 13221666949) (lf 100066497658934) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 1004392885984198664) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092016033906830) (lf 8560181037701221892104) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315739) (lf 13154222148) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956871) (lf 6862963493724590800912) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 1004396186398179364) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 1044938474622779404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3408135) (lf 8117513249515194957880) (lf 3408135) (lf 3408135))) (node (node (lf 1515671) (lf 774711501327269928) (lf 1515671) (lf 1515671)) (node (lf 11585104750433446215706) (lf 122607492759602) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16443547845) (lf 7305793440084505690132) (lf 16443547845) (lf 16443547845)) (node (lf 3490127) (lf 9003056064037875679324) (lf 3490127) (lf 3490127))) (node (node (lf 8191210140627507527822) (lf 1080958476085690412) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834058006599) (lf 6936642379230459625480) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040714415) (lf 93469628776486) (lf 16040714415) (lf 16040714415)) (lf 107212048089104))) (node (node (node (lf 11208417415) (lf 6443040803) (lf 11208417415) (lf 11208417415)) (node (lf 102816082665643) (lf 1098983321566609416) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965201) (lf 9932275724) (lf 7583965201) (lf 7583965201)) (node (lf 139105067049149) (lf 127557308317776) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 114908697059465) (lf 79171280240656) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538930286629) (lf 105014367191076) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832853149) (lf 990906273405468684) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 8560181070686570725444) (lf 3490077) (lf 3490077))) (node (node (lf 10537361547) (lf 819747497601056808) (lf 10537361547) (lf 10537361547)) (node (lf 4094124085) (lf 1044957722250641476) (lf 4094124085) (lf 4094124085)) (node (lf 16577781927) (lf 8117315080136474017828) (lf 16577781927) (lf 16577781927)) (lf 3514795)) (node (node (lf 1368227) (lf 95662343880750) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 7453223270889304653832) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679219) (lf 990883184735125542) (lf 7852679219) (lf 7852679219)) (lf 1135014318951071772)))) (node (node (node (node (lf 1106053) (lf 927836092177694764) (lf 1106053) (lf 1106053)) (node (lf 56628003266567) (lf 6443155508) (lf 56628003266567) (lf 56628003266567)) (node (lf 5033730061) (lf 114358336749576) (lf 5033730061) (lf 5033730061)) (node (lf 138554908754148) (lf 101167015591986) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11342520453) (lf 119859854442586) (lf 11342520453) (lf 11342520453)) (node (lf 59926403915789) (lf 122609640030220) (lf 59926403915789) (lf 59926403915789)) (node (lf 2007251) (lf 90167201529868) (lf 2007251) (lf 2007251)) (node (lf 2056439) (lf 8117459203021131530290) (lf 2056439) (lf 2056439))) (node (node (lf 14161436819) (lf 774704902646890524) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 1044940128319766570) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 91269397528596) (lf 1925349) (lf 1925349)) (node (lf 3309875) (lf 8560235114981610897478) (lf 3309875) (lf 3309875))) (node (node (lf 121508719763613) (lf 92367030583336) (lf 121508719763613) (lf 121508719763613)) (node (lf 138551150198956) (lf 122609640243282) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925227) (lf 8117369123332002562084) (lf 1925227) (lf 1925227)) (lf 3408249))) (node (node (node (lf 2483101701) (lf 107214866432052) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1080983764853276744) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 7305757404690416893960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13872496543863466164280) (lf 111063291478076) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 24740957921293) (lf 702640710196887568) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 1004411578487455764) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248672278) (lf 16375513100) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8657969249) (lf 7453367412465659838520) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237015) (lf 1134992876326420508) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 14765514844) (lf 8120639543) (lf 8120639543)) (node (lf 7852597349) (lf 7305712375291212873748) (lf 7852597349) (lf 7852597349)) (node (lf 3260741) (lf 945870278205522000) (lf 3260741) (lf 3260741))) (node (node (lf 1319055) (lf 94566053478444) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 891787497707765768) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 9002902910864219226148) (lf 1957999) (lf 1957999)) (lf 13086654499))) (node (node (node (lf 1006706695) (lf 1135007172595253302) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160357) (lf 14966390792) (lf 128105521160357) (lf 128105521160357)) (node (lf 7583965263) (lf 909801898767892488) (lf 7583965263) (lf 7583965263)) (node (lf 16846119099) (lf 115462009143366) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706443) (lf 8855211853688846254096) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376418857106) (lf 1004400584444756004) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1810525) (lf 990899676335603724) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 1044936275868319800) (lf 3293449) (lf 3293449))) (node (node (lf 1220745) (lf 783718698971414568) (lf 1220745) (lf 1220745)) (node (lf 103916399583387) (lf 1004418177973239864) (lf 103916399583387) (lf 103916399583387)) (node (lf 7449944167) (lf 891794097328144404) (lf 7449944167) (lf 7449944167)) (lf 3342675)) (node (node (lf 6509830173) (lf 927836089292013612) (lf 6509830173) (lf 6509830173)) (node (lf 113263053914246) (lf 8117233999950018412552) (lf 113263053914246) (lf 113263053914246)) (node (lf 13577380161132323209296) (lf 103365233573926) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 107212048171024))) (node (node (node (lf 1122313) (lf 131952334995528) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 105014366601228) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192721) (lf 891794094777597964) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153060609606975676) (lf 127557442535506) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 114358941237384) (lf 927820694518611984) (lf 114358941237384) (lf 114358941237384)) (node (lf 64325255864357) (lf 12819152934) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826911) (lf 990907372917112844) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 909834884116725828) (lf 3178789) (lf 3178789))) (node (node (lf 14698111123) (lf 837761897721184296) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 909835989198389318) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500755017) (lf 7674611236765148987428) (lf 66527500755017) (lf 66527500755017)) (lf 3309923)) (node (node (lf 88253503491431971867082756) (lf 95663954657326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 9002749773083725561864) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 107763548586026) (lf 16846332147) (lf 16846332147)) (lf 819747502097350696)))) (node (node (node (node (lf 1597573) (lf 1080958479508570156) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 8053850164) (lf 127005338443943) (lf 127005338443943)) (node (lf 6241787973) (lf 9127690248) (lf 6241787973) (lf 6241787973)) (node (lf 8121147447) (lf 127555295051826) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885787659) (lf 131952334995552) (lf 2885787659) (lf 2885787659)) (node (lf 103365704237220) (lf 14966161420) (lf 103365704237220) (lf 103365704237220)) (node (lf 14161584277) (lf 11408850956) (lf 14161584277) (lf 14161584277)) (node (lf 2023647) (lf 8117504239017405317170) (lf 2023647) (lf 2023647))) (node (node (lf 29139004465157) (lf 9297933718055750565916) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669479) (lf 12819251250) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 101165002326036) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 1044943972449714246) (lf 3359035) (lf 3359035))) (node (node (lf 8117414157133615939732) (lf 783720896652492844) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 1044957723861254236) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 6936804524210208047140) (lf 16040943819) (lf 16040943819)) (lf 3506553))) (node (node (node (lf 4630618117) (lf 119859854393396) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 1080977167783559246) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300559) (lf 7674728314962298044424) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389615731) (lf 12617351228) (lf 8389615731) (lf 8389615731))) (node (node (lf 1171471) (lf 9297861653864642740240) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 1004417076045676564) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278171) (lf 882806686598234124) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 9002893914660080746552) (lf 3162371) (lf 3162371))) (node (node (lf 1237127) (lf 1080949680529866780) (lf 1237127) (lf 1237127)) (node (lf 8120639529) (lf 1004410480989077554) (lf 8120639529) (lf 8120639529)) (node (lf 7315693637) (lf 6936804515414115024916) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 1044949470007853136) (lf 3211591) (lf 3211591))) (node (node (lf 1269903) (lf 819749698234925100) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 1044909887320064008) (lf 1728707) (lf 1728707)) (node (lf 7449927727) (lf 936838889694953508) (lf 7449927727) (lf 7449927727)) (lf 756694357259911184))) (node (node (node (lf 4765048839) (lf 107214866743354) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468516) (lf 891817738707189768) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192783) (lf 945830695786921992) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329366077) (lf 134153707094086) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7600842263877932630150) (lf 79169669464080) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 891817740586237988) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389369947) (lf 990900775847247884) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 9002893916859104002108) (lf 3490065) (lf 3490065))) (node (node (lf 1515681) (lf 92363808997416) (lf 1515681) (lf 1515681)) (node (lf 138001260109995) (lf 1004411581171810364) (lf 138001260109995) (lf 138001260109995)) (node (lf 6912794663) (lf 8117504222524730900500) (lf 6912794663) (lf 6912794663)) (lf 3391835)) (node (node (lf 1319069) (lf 1135001672419557420) (lf 1319069) (lf 1319069)) (node (lf 44535120453701) (lf 6125057697579801018376) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153054011731804368) (lf 120957419880486) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 774708756574732316))) (node (node (node (lf 40134926016521) (lf 138551552344136) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633859947400709554314) (lf 122606955347980) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131955422773392) (lf 1044916484389896204) (lf 131955422773392) (lf 131955422773392)) (node (lf 1056891) (lf 134155183489116) (lf 1056891) (lf 1056891))) (node (node (lf 1204243) (lf 79172891050000) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 1004410480183771174) (lf 64325524299797) (lf 64325524299797)) (node (lf 778319) (lf 120953527566348) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 936856481880997956) (lf 3309861) (lf 3309861))) (node (node (lf 8043618171440365453450) (lf 92365419773992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094074909) (lf 1004423676470984774) (lf 4094074909) (lf 4094074909)) (node (lf 66528037642313) (lf 107763145932836) (lf 66528037642313) (lf 66528037642313)) (lf 3244397)) (node (node (lf 88255274414894044026257412) (lf 100062001020980) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 129206509461643) (lf 93467615510536) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315731) (lf 134151828045866) (lf 16846315731) (lf 16846315731)) (lf 92369916264488)))) (node (node (node (node (lf 1204363) (lf 107214061076526) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 100062001168438) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241787917) (lf 8117369107938839773192) (lf 6241787917) (lf 6241787917)) (node (lf 16577781943) (lf 107764488110136) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 138549404860512) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 1004393986301149204) (lf 1433647) (lf 1433647)) (node (lf 1810581) (lf 13153894412) (lf 1810581) (lf 1810581)) (node (lf 2105473) (lf 9003001997752602951730) (lf 2105473) (lf 2105473))) (node (node (lf 1243022085866012676) (lf 927827290380206108) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9076653869361651925158) (lf 12617244732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 111060607123476) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 8117513259410799607882) (lf 3375425) (lf 3375425))) (node (node (lf 270359) (lf 9297942734051098345516) (lf 270359) (lf 270359)) (node (lf 175930450870328) (lf 134153237332076) (lf 175930450870328) (lf 175930450870328)) (node (lf 15772246187) (lf 9002857874867945439268) (lf 15772246187) (lf 15772246187)) (lf 3391869))) (node (node (node (lf 10000343173) (lf 13087211572) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 860268901815189512) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297862) (lf 9002893888271801679880) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980599027) (lf 114362363281476) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301739535) (lf 756683908678221840) (lf 5301739535) (lf 5301739535)) (node (lf 32439284441139) (lf 122605479493652) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733373595) (lf 945857082320945164) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 9002902921859335503928) (lf 3260675) (lf 3260675))) (node (node (lf 10134659209) (lf 774711499716657192) (lf 10134659209) (lf 10134659209)) (node (lf 33539064487979) (lf 945860937054306354) (lf 33539064487979) (lf 33539064487979)) (node (lf 6778560549) (lf 828743702544842772) (lf 6778560549) (lf 6778560549)) (node (lf 3359055) (lf 990907373990936658) (lf 3359055) (lf 3359055))) (node (node (lf 1564823) (lf 9297996777246626889772) (lf 1564823) (lf 1564823)) (node (lf 11953940559313576148996) (lf 6272559592575707807752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194319) (lf 9003001990056021557284) (lf 16175194319) (lf 16175194319)) (lf 819744752043212816))) (node (node (node (lf 11208302727) (lf 113260637044808) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 990896930509520904) (lf 1400875) (lf 1400875)) (node (lf 7583965257) (lf 1044909887589253128) (lf 7583965257) (lf 7583965257)) (node (lf 114852565098911132447113276) (lf 127556905664586) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10035389073414974177288) (lf 819734305072136208) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325524299827) (lf 1004417077119418404) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510321693) (lf 990902974870536204) (lf 6510321693) (lf 6510321693)) (node (lf 3293461) (lf 1044938474891575356) (lf 3293461) (lf 3293461))) (node (node (lf 3959660571) (lf 1080956277062271016) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 1004417079266902084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257831) (lf 990873289130475540) (lf 15638257831) (lf 15638257831)) (lf 3408225)) (node (node (lf 319523) (lf 94566053838892) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 6789140484234552836104) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153054011731804368) (lf 6936804525309719674918) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 981891931620196380))) (node (node (node (lf 9740205152082650513412) (lf 1080977171206242382) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538124898341) (lf 122607492284428) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 801730896981164044) (lf 1728595) (lf 1728595)) (node (lf 1007727) (lf 6936804531906789441586) (lf 1007727) (lf 1007727))) (node (node (lf 5570453523) (lf 756690504137375772) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 122606687453222) (lf 1499191) (lf 1499191)) (node (lf 12986944728738600452128) (lf 134148204101644) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162411) (lf 1044942872938086468) (lf 3162411) (lf 3162411))) (node (node (lf 51131384569877) (lf 927833888658145320) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 1099000917913403462) (lf 8389107741) (lf 8389107741)) (node (lf 108807456308923179341512744) (lf 115459727441956) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3482023)) (node (node (lf 774711505958748292) (lf 1135009369000722484) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1053955576127045770) (lf 8560054936911655288840) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727597867123) (lf 7231952432688632627242) (lf 68727597867123) (lf 68727597867123)) (lf 92369916461096))))) (node (node (node (node (node (lf 155655) (lf 107213926858796) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 113256140750900) (lf 1368103) (lf 1368103)) (node (lf 5436432397) (lf 107761266884616) (lf 5436432397) (lf 5436432397)) (node (lf 13724936101522781798452) (lf 8560172049193664806954) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11342520455) (lf 13087211606) (lf 11342520455) (lf 11342520455)) (node (lf 59926403964941) (lf 122608834625548) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970752647314) (lf 936838887815544844) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2105583) (lf 7305793456577180106802) (lf 2105583) (lf 2105583))) (node (node (lf 14161207443) (lf 9297915703657241051164) (lf 14161207443) (lf 14161207443)) (node (lf 11437512781245968695318) (lf 891817740988891178) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 942183) (lf 8560027921910960783380) (lf 942183) (lf 942183)) (node (lf 3408175) (lf 8560226107782356140102) (lf 3408175) (lf 3408175))) (node (node (lf 103914386186389) (lf 981877085797302312) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 122609506025552) (lf 139100906021021) (lf 139100906021021)) (node (lf 128108541542568) (lf 6789203550022498926628) (lf 128108541542568) (lf 128108541542568)) (lf 3309941))) (node (node (node (lf 1089541) (lf 1135014320159031342) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1080977167783411784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628045) (lf 828737105475076104) (lf 7315628045) (lf 7315628045)) (node (lf 13872528070710259515496) (lf 134152767569976) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 24740957888523) (lf 138551552344184) (lf 24740957888523) (lf 24740957888523)) (node (lf 1360147563759845390) (lf 1004403881905946644) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 16443285653) (lf 14764703756) (lf 16443285653) (lf 16443285653)) (node (lf 8658034801) (lf 8560136028093227171896) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312389) (lf 9297996768450533867548) (lf 10537312389) (lf 10537312389)) (node (lf 3825655861) (lf 13557555274) (lf 3825655861) (lf 3825655861)) (node (lf 8929278100447367282850) (lf 134150351650836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522881) (lf 1098989367538319434) (lf 3522881) (lf 3522881))) (node (node (lf 10551960966120767406094) (lf 94563771777068) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 565315) (lf 9126903816) (lf 565315) (lf 565315)) (node (lf 7584194605) (lf 9002893903664964468772) (lf 7584194605) (lf 7584194605)) (lf 3441023))) (node (node (node (lf 13221798021) (lf 1080963977066709046) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160359) (lf 1004393985495842824) (lf 128105521160359) (lf 128105521160359)) (node (lf 1712209) (lf 891787500258377736) (lf 1712209) (lf 1712209)) (node (lf 16846315707) (lf 134153572876356) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745239183) (lf 774698305577123856) (lf 11745239183) (lf 11745239183)) (node (lf 837769598262853778) (lf 12819136548) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675162) (lf 891820483057057804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457287) (lf 945857084065988664) (lf 3457287) (lf 3457287))) (node (node (lf 10805747849) (lf 8855211866882985787432) (lf 10805747849) (lf 10805747849)) (node (lf 103916399648939) (lf 1098983324385181746) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547813) (lf 8560172037099036901396) (lf 16443547813) (lf 16443547813)) (node (lf 3162451) (lf 1098999263142969436) (lf 3162451) (lf 3162451))) (node (node (lf 1318945) (lf 94566053642284) (lf 1318945) (lf 1318945)) (node (lf 56630687883271) (lf 7231790284410349322248) (lf 56630687883271) (lf 56630687883271)) (node (lf 1974385) (lf 6936741474914936373286) (lf 1974385) (lf 1974385)) (lf 981874338628845584))) (node (node (node (lf 13355901063) (lf 10939531336) (lf 13355901063) (lf 13355901063)) (node (lf 96218878664843) (lf 1099000913752653832) (lf 96218878664843) (lf 96218878664843)) (node (lf 62128917192777) (lf 801722100888010764) (lf 62128917192777) (lf 62128917192777)) (node (lf 141304224719069) (lf 13959528528) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 114909770817673) (lf 1080943082922901520) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538930286613) (lf 122606553235492) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103053766813) (lf 1044949469739221004) (lf 139103053766813) (lf 139103053766813)) (node (lf 3359007) (lf 891820485607211076) (lf 3359007) (lf 3359007))) (node (node (lf 12550643867) (lf 819747499211669544) (lf 12550643867) (lf 12550643867)) (node (lf 4094124077) (lf 107764958199876) (lf 4094124077) (lf 4094124077)) (node (lf 15503777959) (lf 747687705345048612) (lf 15503777959) (lf 15503777959)) (lf 3539297)) (node (node (lf 1400995) (lf 95663954493486) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 8117306057544056471560) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986896979) (lf 1044926380263669798) (lf 7986896979) (lf 7986896979)) (lf 774711505823563816)))) (node (node (node (node (lf 1138821) (lf 981879287706239020) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 119853210615860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315628107) (lf 115457848393736) (lf 7315628107) (lf 7315628107)) (node (lf 2023543) (lf 103366038880306) (lf 2023543) (lf 2023543))) (node (node (lf 11342585993) (lf 119859854639194) (lf 11342585993) (lf 11342585993)) (node (lf 59927477723149) (lf 127556167467020) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728661) (lf 1098968476816801804) (lf 1728661) (lf 1728661)) (node (lf 2056431) (lf 8560181060790966075442) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 774704904257503260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 105014769844266) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990885) (lf 8117315071340380995604) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 945864780647383110) (lf 3424565) (lf 3424565))) (node (node (lf 121508719730837) (lf 1134999473396383784) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551150198940) (lf 1098993770618060882) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315742795) (lf 8560090981101837107236) (lf 7315742795) (lf 7315742795)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 13086818356) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 131948912312392) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 8560136001704948105224) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13872528070710259417144) (lf 114361826410556) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946296333) (lf 702640711539064848) (lf 1946296333) (lf 1946296333)) (node (lf 131403384971407) (lf 909832138022010900) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248573974) (lf 882803388063301644) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056881) (lf 7674728341350577111096) (lf 1056881) (lf 1056881))) (node (node (lf 5838659591) (lf 981870487116922908) (lf 5838659591) (lf 5838659591)) (node (lf 66524279136297) (lf 14967079004) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258181) (lf 8117369114535909539860) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 8560280156475442823248) (lf 3293509) (lf 3293509))) (node (node (lf 1564833) (lf 1135001672419278892) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 909801896485683208) (lf 1614019) (lf 1614019)) (node (lf 7584211023) (lf 8117477209723059650596) (lf 7584211023) (lf 7584211023)) (lf 13087211555))) (node (node (node (lf 1543577607) (lf 1135014320695902262) (lf 1543577607) (lf 1543577607)) (node (lf 128104447385737) (lf 860285394489851912) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465169) (lf 8117504215927661133832) (lf 5436465169) (lf 5436465169)) (node (lf 9298289549712696230074) (lf 120959567364166) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222791) (lf 774698308798349328) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 860288694903832612) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510321755) (lf 1044942872669356044) (lf 6510321755) (lf 6510321755)) (node (lf 3326217) (lf 1098979471933669432) (lf 3326217) (lf 3326217))) (node (node (lf 1515669) (lf 783718702192640040) (lf 1515669) (lf 1515669)) (node (lf 138001394393259) (lf 105015709368376) (lf 138001394393259) (lf 138001394393259)) (node (lf 7986815079) (lf 9002902902068126203924) (lf 7986815079) (lf 7986815079)) (lf 3424599)) (node (node (lf 270353) (lf 9298086849239174463532) (lf 270353) (lf 270353)) (node (lf 1035941177349128326) (lf 8559955857719852957704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13577380161132188991568) (lf 107763280150566) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 1080953530431176720))) (node (node (node (lf 22541129293831) (lf 131954482479176) (lf 22541129293831) (lf 22541129293831)) (node (lf 129205167022219) (lf 122606552645644) (lf 129205167022219) (lf 129205167022219)) (node (lf 132505178595473) (lf 909808493555515404) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153060609606779068) (lf 14093746258) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 114359947894926) (lf 981863890047156240) (lf 114359947894926) (lf 114359947894926)) (node (lf 64325255864341) (lf 14966636582) (lf 64325255864341) (lf 64325255864341)) (node (lf 794719) (lf 1044950569250865164) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 9002920942854914785348) (lf 3195173) (lf 3195173))) (node (node (lf 12550627467) (lf 927833887450136616) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 1004417079401119814) (lf 68723570860085) (lf 68723570860085)) (node (lf 66527500754985) (lf 97867541135396) (lf 66527500754985) (lf 66527500754985)) (lf 3342691)) (node (node (lf 88255274414894044227608610) (lf 95665565270062) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 6107553867) (lf 91268592222216) (lf 6107553867) (lf 6107553867)) (node (lf 16443662515) (lf 114360618450986) (lf 16443662515) (lf 16443662515)) (lf 837761900606865448)))) (node (node (node (node (lf 1138823) (lf 94568939716652) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 138546787385396) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315529797) (lf 134149546344456) (lf 7315529797) (lf 7315529797)) (node (lf 7986798679) (lf 11946262578) (lf 7986798679) (lf 7986798679))) (node (node (lf 5033271307) (lf 131954482479200) (lf 5033271307) (lf 5033271307)) (node (lf 11611226276) (lf 134155384815628) (lf 11611226276) (lf 11611226276)) (node (lf 16443400341) (lf 11945787404) (lf 16443400341) (lf 16443400341)) (node (lf 1958111) (lf 8117513246216660074546) (lf 1958111) (lf 1958111))) (node (node (lf 10182836931262867980292) (lf 783712100559470620) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 12819300408) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 103364025614356) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 9003056051943247773766) (lf 3391803) (lf 3391803))) (node (node (lf 990895282853224602) (lf 783720897994670124) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564855) (lf 127556167499880) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 8117396144929766834212) (lf 16040943787) (lf 16040943787)) (lf 3539321))) (node (node (node (lf 2483200005) (lf 13087014964) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 1135026961187078234) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967751) (lf 8117450172732132589576) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389615707) (lf 134153036005436) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140973579) (lf 6346436645261274316816) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664227982) (lf 1004418175557320724) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626072694859) (lf 891813885987192844) (lf 67626072694859) (lf 67626072694859)) (node (lf 3187075) (lf 7674737348549831868472) (lf 3187075) (lf 3187075))) (node (node (lf 1499287) (lf 774711498374479912) (lf 1499287) (lf 1499287)) (node (lf 12416639145) (lf 891817741525762098) (lf 12416639145) (lf 12416639145)) (node (lf 7315693605) (lf 7231952420594004721684) (lf 7315693605) (lf 7315693605)) (node (lf 3293511) (lf 9003056057440805912656) (lf 3293511) (lf 3293511))) (node (node (lf 1564827) (lf 9297978762848117375020) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 74774038544392) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 945846088949710884) (lf 7449731119) (lf 7449731119)) (lf 774708755769425936))) (node (node (node (lf 79187223900077411688054791) (lf 1080966176089964602) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1044928033423917192) (lf 1004411577682149384) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412305) (lf 8560280116893024223240) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329235005) (lf 114362765934666) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1187857) (lf 79171280076816) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 1004411579561197604) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241869853) (lf 1044943972181000204) (lf 6241869853) (lf 6241869853)) (node (lf 3522833) (lf 8560181066288524214332) (lf 3522833) (lf 3522833))) (node (node (lf 1515657) (lf 927833887449972776) (lf 1515657) (lf 1515657)) (node (lf 138001260109979) (lf 1004411581708681284) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040927463) (lf 936830093601931284) (lf 16040927463) (lf 16040927463)) (lf 3473755)) (node (node (lf 10805813393) (lf 981879283209945132) (lf 10805813393) (lf 10805813393)) (node (lf 57729259987013) (lf 6272631650169745866760) (lf 57729259987013) (lf 57729259987013)) (node (lf 140753663541480) (lf 127554489745446) (lf 140753663541480) (lf 140753663541480)) (lf 107212853116956))) (node (node (node (lf 9740061023700435124228) (lf 113262784593998) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 1564684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131955422773392) (lf 81371108376588) (lf 131955422773392) (lf 131955422773392)) (node (lf 1056887) (lf 15570141288) (lf 1056887) (lf 1056887))) (node (node (lf 3422724115) (lf 1134986279256850448) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 1004411579695415334) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827035) (lf 1098999263142838284) (lf 1827035) (lf 1827035)) (node (lf 3326245) (lf 9002947964452679057476) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 1080956277062434856) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 1044943978019749958) (lf 8389107765) (lf 8389107765)) (node (lf 66528037642281) (lf 108862657576996) (lf 66528037642281) (lf 66528037642281)) (lf 3285391)) (node (node (lf 95119098552453) (lf 100063611633716) (lf 95119098552453) (lf 95119098552453)) (node (lf 129207314768011) (lf 7231889363602151653384) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846315699) (lf 6936777505910978658346) (lf 16846315699) (lf 16846315699)) (lf 92365419733032)))) (node (node (node (node (lf 1335435) (lf 927848737299611694) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 100063611781174) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315529741) (lf 8560090965708674318344) (lf 7315529741) (lf 7315529741)) (node (lf 135805928259766) (lf 108863999754296) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 11476885643) (lf 138551552344160) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 860280997248581652) (lf 25841409253391) (lf 25841409253391)) (node (lf 2007237) (lf 13288128524) (lf 2007237) (lf 2007237)) (node (lf 8658067577) (lf 9003056040948131495986) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182836931262867980292) (lf 85768349843484) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 13154902084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925315) (lf 114359142055956) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 8560280153176907939914) (lf 3408193) (lf 3408193))) (node (node (lf 270351) (lf 819749693805723692) (lf 270351) (lf 270351)) (node (lf 1441222253529727008) (lf 134155384815724) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1126030764498567338) (lf 7305793448880598712356) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 138549404860468) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 666607518017028104) (lf 101716168335525) (lf 101716168335525)) (node (lf 8191291231262545068174) (lf 7453376393276635529224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980599019) (lf 115461874925636) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154239495) (lf 8855193839290336739344) (lf 3154239495) (lf 3154239495)) (node (lf 92487031301390908245950482) (lf 1099000914557960212) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410684874907) (lf 1044936275599491084) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 909828287046959160) (lf 3285391) (lf 3285391))) (node (node (lf 1237141) (lf 7600833269868454576168) (lf 1237141) (lf 1237141)) (node (lf 32439015923739) (lf 990896933328093234) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443580645) (lf 9002839851673342902292) (lf 16443580645) (lf 16443580645)) (node (lf 3408207) (lf 1044950569519480914) (lf 3408207) (lf 3408207))) (node (node (lf 1826967) (lf 927836086473392172) (lf 1826967) (lf 1826967)) (node (lf 15369543813) (lf 81372987424776) (lf 15369543813) (lf 15369543813)) (node (lf 16175194287) (lf 1044925280752042020) (lf 16175194287) (lf 16175194287)) (lf 837759150552727568))) (node (node (node (lf 13355786375) (lf 113262784528456) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 1044940126038065160) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436416017) (lf 9003056017858387312648) (lf 5436416017) (lf 5436416017)) (node (lf 114852675792886373586534460) (lf 13556875338) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10035389081661512728588) (lf 927820693310603280) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 29140480991253) (lf 1004418176631062564) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057693) (lf 111057922768908) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326229) (lf 7453376426261984362564) (lf 3326229) (lf 3326229))) (node (node (lf 6107144219) (lf 92367030222888) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 1004418178778546244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911047) (lf 1044916484659019796) (lf 16040911047) (lf 16040911047)) (lf 3440993)) (node (node (lf 352291) (lf 1135001672419639340) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 6936714436824497684488) (lf 57729259986953) (lf 57729259986953)) (node (lf 140753663492304) (lf 7231952430489609371686) (lf 140753663492304) (lf 140753663492304)) (lf 107212853477404))) (node (node (node (lf 9740205152083120300038) (lf 113262784872526) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 24741897609229) (lf 105015708942348) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470512451469747699730) (lf 828752495148040204) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 974959) (lf 7231952437086679138354) (lf 974959) (lf 974959))) (node (node (lf 10134659219) (lf 8043537106642709839900) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 1099000915765919782) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 90169885884436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244331) (lf 9003056050843736145988) (lf 3244331) (lf 3244331))) (node (node (lf 51131384569869) (lf 8855364989270316662824) (lf 51131384569869) (lf 51131384569869)) (node (lf 33538661785629) (lf 1004423676739420234) (lf 33538661785629) (lf 33538661785629)) (node (lf 132506789404841) (lf 120957285662756) (lf 132506789404841) (lf 132506789404841)) (lf 3506545)) (node (node (lf 1026915284316102818) (lf 6443040820) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1053962173196812426) (lf 765686710691774472) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867109) (lf 7305739408983605051434) (lf 68727597867109) (lf 68727597867109)) (lf 107213658980392))))) (node (node (node (node (node (lf 155659) (lf 819749701120606252) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 113257751363636) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241738821) (lf 108860778528776) (lf 6241738821) (lf 6241738821)) (node (lf 16980549875) (lf 8560181056392919564330) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731907717) (lf 138551552344150) (lf 9731907717) (lf 9731907717)) (node (lf 33538124849165) (lf 111063492804620) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810643) (lf 990882084149297164) (lf 1810643) (lf 1810643)) (node (lf 2105567) (lf 8560172053591711318066) (lf 2105567) (lf 2105567))) (node (node (lf 12013756563) (lf 774704901304713244) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968597014) (lf 909832139498405930) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 106994141370981130044981282) (lf 738671709997269012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506479) (lf 9002947965552190685254) (lf 3506479) (lf 3506479))) (node (node (lf 121508719730843) (lf 9298140890235679752232) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 1099000918584492112) (lf 139100905906333) (lf 139100905906333)) (node (lf 131957033582760) (lf 6936777502612443775012) (lf 131957033582760) (lf 131957033582760)) (lf 3252619))) (node (node (node (lf 872488965) (lf 107214597963828) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 6443155528) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 9002839845076273135624) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445950943288) (lf 107764756545596) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946263563) (lf 6198808649475800924176) (lf 1946263563) (lf 1946263563)) (node (lf 11142328842320922066958) (lf 1004410478975811604) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1098999269451923604) (lf 15570108428) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8658034785) (lf 9002857885863061717048) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286293) (lf 85768350007324) (lf 1286293) (lf 1286293)) (node (lf 66524279136309) (lf 14966980688) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876069) (lf 6936777493816350752788) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 8117513262709334491216) (lf 3547567) (lf 3547567))) (node (node (lf 1319067) (lf 981879282806980652) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 828737101985054728) (lf 581699) (lf 581699)) (node (lf 8389500973) (lf 8117459195324550135844) (lf 8389500973) (lf 8389500973)) (lf 3473791))) (node (node (node (lf 882795696851320965) (lf 100066497855542) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 128104447402121) (lf 860280996443275272) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465225) (lf 9002902895471056437256) (lf 5436465225) (lf 5436465225)) (node (lf 16846250203) (lf 111063962566726) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892722831) (lf 8043555114444149587984) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376620322978) (lf 14966620196) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029609626) (lf 909834881834975244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 8560280143281303289912) (lf 3178761) (lf 3178761))) (node (node (lf 1319061) (lf 774711502937882664) (lf 1319061) (lf 1319061)) (node (lf 103916399648923) (lf 1099000916571226162) (lf 103916399648923) (lf 103916399648923)) (node (lf 15369543845) (lf 8117459186528457113620) (lf 15369543845) (lf 15369543845)) (node (lf 3277139) (lf 1099005860212736104) (lf 3277139) (lf 3277139))) (node (node (lf 2214830097) (lf 1135001672419442732) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 7305577260705321746440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577312605488510992464) (lf 97867675353126) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 981891930814890000))) (node (node (node (lf 13356032135) (lf 6443040835) (lf 13356032135) (lf 13356032135)) (node (lf 129204361732267) (lf 105013292728332) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750363153) (lf 828743699054886924) (lf 53331750363153) (lf 53331750363153)) (node (lf 141304224522429) (lf 134154378182736) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 87970662170760) (lf 79172890853392) (lf 87970662170760) (lf 87970662170760)) (node (lf 64325524332597) (lf 1098983323445657636) (lf 64325524332597) (lf 64325524332597)) (node (lf 16980353181) (lf 114356457701388) (lf 16980353181) (lf 16980353181)) (node (lf 3440927) (lf 9002902928456405270596) (lf 3440927) (lf 3440927))) (node (node (lf 14698127515) (lf 837761894499958824) (lf 14698127515) (lf 14698127515)) (node (lf 4094124061) (lf 122608700719172) (lf 4094124061) (lf 4094124061)) (node (lf 1908841) (lf 93469494558756) (lf 1908841) (lf 1908841)) (lf 3162467)) (node (node (lf 1466531) (lf 95665565106222) (lf 1466531) (lf 1466531)) (node (lf 12101532530700077023300) (lf 8560027915313891016712) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7718199347) (lf 101166478721066) (lf 7718199347) (lf 7718199347)) (lf 92369915904040)))) (node (node (node (node (lf 1204357) (lf 94568939520044) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 119854821228596) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241738765) (lf 120955406614536) (lf 6241738765) (lf 6241738765)) (node (lf 8121147495) (lf 107764085456946) (lf 8121147495) (lf 8121147495))) (node (node (lf 756683911430455428) (lf 1135026963804553306) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 103915460059301) (lf 127558314950668) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832787653) (lf 11140382732) (lf 14832787653) (lf 14832787653)) (node (lf 2056383) (lf 9002902918560800620594) (lf 2056383) (lf 2056383))) (node (node (lf 1220629) (lf 8855211860285916020764) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 122606955888682) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876163) (lf 93468420816916) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 8560280150977884684358) (lf 3359031) (lf 3359031))) (node (node (lf 846764701413228692) (lf 1080956277599633448) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1135011022429847708) (lf 1099000918718709842) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315742763) (lf 801730900873592868) (lf 7315742763) (lf 7315742763)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 113262784528436) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174537) (lf 8053850184) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858300615) (lf 7305793433487435923464) (lf 114912858300615) (lf 114912858300615)) (node (lf 13872528070710125199416) (lf 120958896275516) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3020038157) (lf 702640713149677584) (lf 3020038157) (lf 3020038157)) (node (lf 855780147877691534) (lf 1004413777510744084) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1794139) (lf 945853783786012684) (lf 1794139) (lf 1794139)) (node (lf 1056865) (lf 8560172056890246201400) (lf 1056865) (lf 1056865))) (node (node (lf 5838921751) (lf 9298140883638609985564) (lf 5838921751) (lf 5838921751)) (node (lf 3825639465) (lf 1564780) (lf 3825639465) (lf 3825639465)) (node (lf 7047258149) (lf 8560090972305744085012) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 990906274479308880) (lf 3342661) (lf 3342661))) (node (node (lf 1826977) (lf 819749695013699628) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 936823494652559368) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 909817291930681380) (lf 7584210991) (lf 7584210991)) (lf 734172510832263184))) (node (node (node (lf 2617319431) (lf 927843788759089210) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 860288693024784392) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412361) (lf 8560226073697495678984) (lf 53331750412361) (lf 53331750412361)) (node (lf 2072701) (lf 127556637229126) (lf 2072701) (lf 2072701))) (node (node (lf 13892706439) (lf 783705506442493968) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286643) (lf 882810541331480612) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057755) (lf 107759387836428) (lf 68725987057755) (lf 68725987057755)) (node (lf 3375377) (lf 7305793462074738245692) (lf 3375377) (lf 3375377))) (node (node (lf 12416458889) (lf 819747494782468136) (lf 12416458889) (lf 12416458889)) (node (lf 138001394393243) (lf 122607895412792) (lf 138001394393243) (lf 138001394393243)) (node (lf 7047274567) (lf 8117477200926966628372) (lf 7047274567) (lf 7047274567)) (lf 3490135)) (node (node (lf 6509830161) (lf 94564443144236) (lf 6509830161) (lf 6509830161)) (node (lf 126457193447558) (lf 666607518889443336) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507192074449) (lf 108862791794726) (lf 132507192074449) (lf 132507192074449)) (lf 89619862323216))) (node (node (node (lf 40134925950983) (lf 10939727944) (lf 40134925950983) (lf 40134925950983)) (node (lf 6862972516324592599178) (lf 122606686879756) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16107839694) (lf 936830091722391564) (lf 16107839694) (lf 16107839694)) (node (lf 1139548161054572732) (lf 127558113624156) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 936836693155233928) (lf 9298140877041540218896) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33538661720085) (lf 1004400584578973734) (lf 33538661720085) (lf 33538661720085)) (node (lf 778331) (lf 115455969345548) (lf 778331) (lf 778331)) (node (lf 3227941) (lf 8117504248913009967172) (lf 3227941) (lf 3227941))) (node (node (lf 14698111115) (lf 92364748685352) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 1004418178912763974) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731273269289) (lf 101166076067876) (lf 57731273269289) (lf 57731273269289)) (lf 3211625)) (node (node (lf 88255274378863047984037892) (lf 100060390408244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 8117315064743311228936) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 127554758180906) (lf 16577880275) (lf 16577880275)) (lf 92369916067880)))) (node (node (node (node (lf 1204359) (lf 107213927415852) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 131949449314356) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436383245) (lf 7231925392399170682888) (lf 5436383245) (lf 5436383245)) (node (lf 7986667575) (lf 134152364916786) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033517067) (lf 10939727968) (lf 5033517067) (lf 5033517067)) (node (lf 12617883818) (lf 860277698713649172) (lf 12617883818) (lf 12617883818)) (node (lf 1810629) (lf 12348489740) (lf 1810629) (lf 1810629)) (node (lf 1958079) (lf 8560280139982768406578) (lf 1958079) (lf 1958079))) (node (node (lf 1243008891726479364) (lf 837755296490618908) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135801968320663) (lf 14966784056) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892547) (lf 107762072190996) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 8560226109981379395658) (lf 3506491) (lf 3506491))) (node (node (lf 990895282651873428) (lf 783720899605282860) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564847) (lf 127558314983528) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 828752498637864996) (lf 16846250187) (lf 16846250187)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 131954482479156) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999397) (lf 105012487356424) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858267791) (lf 8560172030501967134728) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389615675) (lf 108864805060676) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140973575) (lf 756683907067609104) (lf 1140973575) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 1004423673115541524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357895706) (lf 909828284765110284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 8560181064089500958776) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 6715389554328785485864) (lf 12282159251) (lf 12282159251)) (node (lf 12416630952) (lf 1004411580500721714) (lf 12416630952) (lf 12416630952)) (node (lf 7852564549) (lf 7305739396888977145876) (lf 7852564549) (lf 7852564549)) (node (lf 3424585) (lf 1098992666073202768) (lf 3424585) (lf 3424585))) (node (node (lf 1826971) (lf 837764093523214380) (lf 1826971) (lf 1826971)) (node (lf 6778593349) (lf 6051198663690790535176) (lf 6778593349) (lf 6778593349)) (node (lf 16175194347) (lf 8560280132286187012132) (lf 16175194347) (lf 16175194347)) (lf 89619861766160))) (node (node (node (lf 9597689991) (lf 107214866939962) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 909832137216704520) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843434513) (lf 990866692060708872) (lf 62127843434513) (lf 62127843434513)) (node (lf 114852675792889672658288700) (lf 115462277578826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 44531361882121) (lf 79172890689552) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538661834789) (lf 909832139095752740) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605853) (lf 936859778536783884) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178773) (lf 8560280145480326545468) (lf 3178773) (lf 3178773))) (node (node (lf 828750302433935496) (lf 981877083783725096) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010609527555859234970) (lf 1004413780731969604) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577798375) (lf 945837292856688660) (lf 16577798375) (lf 16577798375)) (lf 3318163)) (node (node (lf 1319057) (lf 981879284820557868) (lf 1319057) (lf 1319057)) (node (lf 40136939708425) (lf 90169080578056) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507124957392) (lf 11140956198) (lf 132507124957392) (lf 132507124957392)) (lf 837759151358033948))) (node (node (node (lf 9740205138888510980100) (lf 113260637192270) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695749628042) (lf 1826828) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131955422773392) (lf 747687700647411724) (lf 131955422773392) (lf 131955422773392)) (node (lf 1056879) (lf 134155988795496) (lf 1056879) (lf 1056879))) (node (node (lf 5570207763) (lf 6346436651858344083484) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 1004418176765280294) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827023) (lf 127550597431308) (lf 1827023) (lf 1827023)) (node (lf 3162407) (lf 8560280149878373056580) (lf 3162407) (lf 3162407))) (node (node (lf 33537050976269) (lf 92367030386728) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094009373) (lf 108864469827654) (lf 4094009373) (lf 4094009373)) (node (lf 62129453998121) (lf 111061680865316) (lf 62129453998121) (lf 62129453998121)) (lf 3375473)) (node (node (lf 125905692598437) (lf 102259413696564) (lf 125905692598437) (lf 125905692598437)) (node (lf 1053962173398212802) (lf 7305676339897124077576) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16309182643) (lf 8117369126630537445418) (lf 16309182643) (lf 16309182643)) (lf 107213658783784)))) (node (node (node (node (lf 1597579) (lf 107214061355054) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 100063611977782) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315628101) (lf 9002812823478508863496) (lf 7315628101) (lf 7315628101)) (node (lf 70926621122665) (lf 114361557975096) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13624369291) (lf 131954482544752) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 14966489108) (lf 61026049810471) (lf 61026049810471)) (node (lf 1613973) (lf 13556596748) (lf 1613973) (lf 1613973)) (node (lf 8658067569) (lf 1098976173398786098) (lf 8658067569) (lf 8658067569))) (node (node (lf 1243022086335799300) (lf 85769960456220) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 9076653869361651826838) (lf 14966882372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 120956211920916) (lf 1925283) (lf 1925283)) (node (lf 3440961) (lf 990902975944425546) (lf 3440961) (lf 3440961))) (node (node (lf 221207) (lf 837764092583641132) (lf 221207) (lf 221207)) (node (lf 175930450870304) (lf 666607512983797768) (lf 175930450870304) (lf 175930450870304)) (node (lf 8389501035) (lf 7453367401470543560740) (lf 8389501035) (lf 8389501035)) (lf 3359103))) (node (node (node (lf 13221568645) (lf 138551552344116) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 1004384089891045384) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297806) (lf 7674737322161552801800) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980599003) (lf 120959433146436) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301985295) (lf 756683910288834576) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 1004393987374891044) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407790235) (lf 101162317971468) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293443) (lf 8560226100085774745656) (lf 3293443) (lf 3293443))) (node (node (lf 12416376969) (lf 774711500656181288) (lf 12416376969) (lf 12416376969)) (node (lf 67623924949035) (lf 1044940128856637490) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638241477) (lf 7231970434992514236436) (lf 15638241477) (lf 15638241477)) (node (lf 3440975) (lf 1098993765584830546) (lf 3440975) (lf 3440975))) (node (node (lf 1564815) (lf 94563771940908) (lf 1564815) (lf 1564815)) (node (lf 125357547602052) (lf 6567707497755597504520) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943823) (lf 9003056033251550101540) (lf 16040943823) (lf 16040943823)) (lf 89619861930000))) (node (node (node (lf 11208351879) (lf 13086933064) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 105012488142856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7584096337) (lf 1098953083654602760) (lf 7584096337) (lf 7584096337)) (node (lf 139105067245789) (lf 115462680232016) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10035389081661512728584) (lf 79170609152016) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64324987412517) (lf 990896932388569124) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369885) (lf 1098989367538040844) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 7674737355146901635140) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 1134999473396023336) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 1004423676336767044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 9003056024455457079316) (lf 16040911015) (lf 16040911015)) (lf 3473761)) (node (node (lf 417827) (lf 1080958476622889004) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 7231862342004387381256) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990771) (lf 8117459196424061763622) (lf 1990771) (lf 1990771)) (lf 107212853674012))) (node (node (node (lf 9740205152083120300036) (lf 1135020368882270286) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59926403964965) (lf 107764957872140) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470512453668770955282) (lf 846766893925957644) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 14093889000144529899614) (lf 9002839868166017318962) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10403094675) (lf 756690505747988508) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 14966669354) (lf 30239992635415) (lf 30239992635415)) (node (lf 106390194929471084095471648) (lf 6789140490831622602772) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309867) (lf 1098986069003436100) (lf 3309867) (lf 3309867))) (node (node (lf 85835946946058649289785356) (lf 927833890268758056) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570745373) (lf 111063493083210) (lf 68723570745373) (lf 68723570745373)) (node (lf 132506789388457) (lf 127554355527716) (lf 132506789388457) (lf 132506789388457)) (lf 3539313)) (node (node (lf 8412490009117514285188) (lf 131948912115764) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8634058124478159274122) (lf 97865662087176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 9002857878166480322602) (lf 68727597867061) (lf 68727597867061)) (lf 1135014319756378152))))))
set_option maxRecDepth 524288 in
private def p23230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fa60f28fe89fb70e4c7ed4fad839e3eb27c8c6af1f213f0e2c88fc29e330ec478c4fa18bee3e827bcc5351ef117760f085dc877f0eb41df448189ea12027b3c3971ecd3d6e2728f5a85630e5c15842b7872e0ada100c1e1040107ee0f081fa83fb07840fe444389ee110a137c1e504dd09ce0f2827284e3079413844c189ea13021ffc3b107fd0fe61d883f887ef0ec41fb443d89ee10f221dc4f70875110627b844086370e5418d431f872a0c7a190c39506410d7e1c9835e86b30e4c1ac435787260d5a111c1e30445087e0f1821e844b078c112427583ca09d2162c1e705890b260f382c8890b0ecc242421d83c608721e7c3af079d0c661ca8318863b0e5418e42cd83ce0b32163c1e7058d0b2e0f382ca84ef079413b43cd875e0f321e4c3af07910f2e1d783ca87f70ec41fd43fd87620ff2264c4f50991131627a84c4898713d426144c789ea131a755c3b11d550f461d783d09f9f07947e750218a8a3e927e0c1e11f8106660f381988623078c188501f8a7a182a80ec0370775406e07b8ff08e9f1d8c3a747118f1e1c4280cc5bd0ba9405e1318356a02b05940c75013843a087c00585090401404630183bb0e5a1e12807c0f51fe1403636d878487a3019c2b283d0a0170334064802287770e941dd500989da1abc27e50079a3e38bc0bb8ca4a00b0e5c0628f66a00705bc06081c29fd707447f5500183ae055a7ffc64106b1140627685009ffb156c2c24ffb8b7216dc2924ff9872a04d418c4ff78eba1e363c7878c9feb10242118cde9f6f151c7db4ff38d061a2c3344ff1874a00dc08d8fb907753fbe358866a9fdb1ac47c58fe10a493fae27686af09fa3e541cf4fe98762166c292435b87260d6a7f3c1a70362055a380c7190e013f960d781bd02ad3f8e02d82229fc3158c2af8698857b077c15e4fdf83a6055a7eec28d18f13f6e320835a9f171ac47c547718ee21b2e3ab86ca9fb304d418f4fd7875e15641e64fd583c6156c10f435d87260d727e9c3930c820d727e8c16503293f3e2cd80a104e93f3634e85ff0cad336e0ea80ec856b0e5c15a4c93992632641418ca8998f07740498260880f331c2038ccb081233ca203ccc719b6101c6674fcb87c614b41dd4fc983c208f418e822499b71034663ccdd19b6107c6634fc79802035c64b4fc59b9a08cc7204fc383ba025c130472d8eae1cb27e0c547008a08027dfc5450c153ef607b803505ea3dbc7ddcf6b02351b6e3ab86da9f731cbc36ec7190db93ede02281fe9f6b144c28a864c9f6716bc05c82a29f631a840e88379073d3ebe351839c9f5b13b4355846b09fd3eae29a858f03ba024c7bc825f0df61baa7d4c0f10dad3e9e1d784f707a11c26132826707f903c63cb870881d703c40d580ea9f4b078402082009b4b369429c85351dfd36966d185311b493e8e6b9822b1b993e8608584849f3f15040ff4f1982ce058c1fc4ef38e361c0e3d0870281d306b40df80e89dd31d6c673c79d0dbd18ee31e863b0a49335e6bc8dd10456302a0ffc1e103fd08860f182209993335c7798cc91dd1335e66b840b0812339a66bcf190846335a7cec59707f60fdc00e86430a493e6e0d080dc9f3318fc272866c999310442048cc8887f13dc068843e8903190c24084c49ddf3bbc779842119cd3bbe20f84251991338e6718f2f08463bba7cbc4ed03a23e4427f8f958e461d863b187609f270ca47c8c1d107413e3e31c815f06813e361c986491f1716dc34c4f8989ea0e4c3258698877f010c1df41998bee042c1644197832e069c0cc4f878a5e07c27c2c0790f331bb4364c7990d913e0e2de85d89f03190434c4f7f8d6219a27bec2391b0d3dee32886049ef30764018828b03e51e1e1a581c28ee71e1c3b94f7785e23dd632986049ee7171423941ef803e00341df41458066077413e853b03dd04ee0a2813b03853dc607b811c9edf14e417a81f29edb04747b5c6f10db31dd436c4f698b7617627b3c5bd0569380e31f84c48bbb15040fe40ff876203fa188c55b048a0c4403182228baf175c34285dc81ff166c05083fa81fb03fc07e81c2887f170c21f42b3872e0aca338c4f70b86110a337c66f0d0219c237cc4f7087d1b0636086f88e6b1d5c39a47318cfe172c3cf87a10eed1ad635a87308df71e5c37d47478b1e163470146bd8d7a1d1a3b7c54f078d1ae635c876e8e671ae43994f65875a151c1df4f63875a14fc1df42af872e0aba37bc7970ded3d861d683be8dfb1e1c37e420383c2080a7afc75f0da31dec3684f5d83aa064209bc139026e008a098c1330262008a7adc63f02ce1312044c0b901bd020e0418089004525961988325065e25927accc93051637c26b3cc791b020a146b34ebd851632aa755c16302ce0ff273fce7f1d7a108c7554e7f8822102c7584d91835606cc0ca4d8783b207ba6c2c1e30a2a0b0c11242cf859e39fc6c38d9b05a23a0a167cd8505ce0b3c1718d909eaf3d5c17382e31b05361e16a82eb1b0d3d566b882df1c1939fe7aa8d859cfe0b6c1788d849cff366416b8e7e9eaf35bc1788e249eab364c73d82df1d4d3d4e2258f5111cb28b423088e49ea3116422e844711d5112e22d845f0896288a7a7c05f00c6070a013cf4f1ea2009c0158c609ea33d3c5db8031173d3d3e014802f006a2e827a6c28d0506324a7a5c2830512359a7a4c1d10739) (q (ReplayFast.packedGroup 6 0x41ec4ae4fd9a0d642cc1514fd1899613347ec434386de0d0a0cad06b1fa206544fc815902ce283c86490870e7b1d4c39e5073a0d61364266907314311e8e85281ab0f4540861bc8e329b231cec21547a382ca1e8c13190a5031e0404148804120150c268558a1308f240846c88308a0e73e645074e2f8c8219b2184c8d7135641ac35781cd14ee29d464c8e2f06ca28644fc86b102ca19047ed82b920e6132c27f875d0ebe1c4436880dd215202cc0d189e71ece16f410286990c1a0c5418489f4a17341ac26c84cd1432283c3588f98a0e742e465284d91431408646b8d9121793ec612e8de89c5f1abc7d84d91a0d642ac23c8a1311ae073486289e70b7a432c0cb8d9120e63d9c4fc8e2f14321ac433782990baa09048104e2f89b20da471750cb9426132c82090cd2195433e2058e42a19b41ac1b489f902ca42940d58127031d431623c90ab20d620ec41c90c5032e433450c86b10cde19b414c90210a8a1a3431d857d0ba9433683590ab218a284c26c8e2f06d227e40e98fd0a18b42ac86290cb89ce2862862c8d7039a02e450990ab08f21abc26584ff0ebe1b4406f87590e063e5c820836913f2059486250c987da431e2da842aa18b0e4c035832320d620ec41c82970532096c13490bf05420a8c5038205045e16ac27b895d03ee095c2e8857d0a4a430e322835b218317c434c50bf8b6a0a8a85cd06b194a42e40cb50bd815e26aa85dc04104053ec68298fb0a1731334507848d1eb542de7558442a14b059485250b59de610842078e389de738fc2058e588eff166413b47778c920d72146c6ab0b5e42d44d5828d0b921ddc3bf87030e4a3ecc1409048851b0a3414290491de63eca85ac6ab20d642d42804fd99fb2065285ac7590e063ecc859c25b052d42c60ad8367030542be368875f09f542ae48f8a1309b6235c05681c708f21abc27f875f0da242a44f385bd215542b6325835ca157071c35784ff0ebe1b4485489e7208203741bb8367016626ac83989f8a15302e406e50a789ba1a8427f50a584c641cc346835c868718dc1a150a383a21abc28050a18f061c7284fc1cd015e41d284ec1252137048401150998e9a12b284bc08d01d5425626c908383a2420a2e0c2af056a170413a5093834241d2848c18319ce1d6c27d508f83e2423637a872ea11702340eb907b211306e40ab50878c720fb425b5085817e10b2841c36120814206062907aa0ff192c264507d8786185c09784aca0f7023483cc1d701cd41de09a831ca0eb0e7c82780dca0e7098c159507182be18e41a146e18dc20372835d06b142641be1b0906d8d5e074482a506b942641a622c8a00a0cf057c25b506584ee0a52831c0c719b5418602d82208cb3196427f4f9b9f36060a82fc55b044141760b384c6a0b715941e745cd83a6049c0c845c78b9a19dc2e3505989b213e282bc1c920a1415682490538e461d8428050518d5a0e7a827c6d30e4541365098a0120970744357839f0e461d8422c8500a0931abc1cf5047807a0802822c4ff0ec21c1a821c0c520554106357839f207f3e5427f503d8a7a161281dc41519353ba60c18ee909fd40e62d683c3085940de392877ea06b00f47f643e987860fa2819c059011d40c639380df13ce02cc05d82630566170c503502f8ec21df2816c0c504c640ae2de82b2a053170c159502782aa03aa370c6d10dc1196632c87830eb540967af80dea04708cc6bf50178e461d8480447018e021b9a801c0411fdb15041004fdd9c46386c2118c969fb3059c507405980ae01640e14fcb80121b923b5c1a50ed51b5606e85c90daa1dfa7e4c5bb08813ef605d80de9f5716ec2ed4f9d807a07ea7c9cba518260a145f94f8b994e39d41428dee9f0f1de42e44f7b8b7a0ac27bbc10b0bee0b2a7b7c1e31fd93bbe7e4822099c70e547ec47a98a623dea3d3c5391eed1e967778ce28f470e4c80b47a189ea400a3cfc02d1f951e7631e8f8a8f370a247ee479783b23ef23c7c28b1f551c261d887088edf0e9c3b7477b806a3dba3b1c1d91f0d1d5e3578f928e870ec47ce41eb83b207aa130c1dd04c1097e0ee825e8e4f073404444ff89da13fa106c1db041907c60ec81f083db07640f641f383b207ca15fc1df057d11f61d5847c878f0e9c1e344b789de12da215c4f308551c9639387248dab1c9c36a41a58ec60692371c7630dc51ce63b187428da71d8c36947198ec61ce237ac7190de91b3638c86cc80131d5c00447498eae1d2235fc77b0d7d1de63bd87788e831dec3a0470d8f1e1c323a6c78f0e991cde3c787368f071e743cd47538f3a1d4a38ac79d0e291d9e3d087668d871e8436147518f421d4239dc7a10e751c4e3d087128e1f1e8438747758eea1e0a374c7970dd11ace3cb86b28e8b1e5c3a2467f8f4e19fa3b6c7a30cfd1dae3d4867e8ed31e9433f47678f3e19fa283c7690a0d1ba63b385068dcf1db428346e58ed6141a0d2c6e903491b1637381a48d871b940d240558d86015235fc6c500a9002635f80088d771aec00446b78d6e0022359c6b300111b7e0e584ed09fe1d6c3ce86df02b606043cd86370cae1d643d0871305c20d02254c4f1095112ae27884aa895b13c4256442989e610a2216c4f3085911fe1d5847e89fb13b427e44f989da13e227dc4ed09f540260e890089fff0e4c7ff4e0389ea380a7f1c1e31fc5) (ReplayFast.packedGroup 6 0x3547b941eb87260e54166839704ee295c5208a47149a09f407a82dd03d61bcc36d811d02f2125c52d4a5787260e54166839704ee444c1fe8a57081e02545338a7907ba125c5c84a7983b201441d38393072a0b3455686b301ee03d42428b3a94cf125c56f409787260e5c13b8a8d14ce2a0c53c8a3714d6025c1ee82dd00a20fec3b184270dd61ad43b7474988fe1d243794aad8d8e1bac03c80af21be361c16e852f167d295e5568b6b160e295c56b8b39074e077413e809300a20b7407a8f5121bd025e5468a67150629e45438a3714d629c41d381df05ba03d402880970ec63d4600486f281d311140df8697222211047b0803f01d2237646e8f511446113447151138d1e06d42448497098944461ca8397221f15940338224a21b144c00a8224a21710bc07f510980ba0f3a883c00d04ed441629f90f08e171dcc2d440ef88da03ba196c5e301ea1c2c196811b201a180a881c1bb035a055a880c36713f543d687a81f0a1ff245c1b48920a1fb046c7b58762a1f300d487c50fb8ab20f3a87ccfbb03e143de0f990f58c0643ce3ba86f08e170af438586db023543c601f8f60a1df3d7c85c50ed807a151410050eb872a0e5c874c05b0439439e2d785c89f9311b47e450e586ea3eba871c6370ecd43863569075839a41d2846d08d1b0d43060f281e3056117d62fa90c093eb008c80589f4a1bf00d40f550dd8c22189286dc5af08d2172a86cc6b30dae046a863c0bf218d435e34186910ba943560b8864b0989434e06080c3004543460b18161219b021c0408022a197413c1d050c58c360c82861c6af217142f60e7845504d542e60e784670a0142ce37a86e69c9f393c1eb8e40a15b08d46bf50ab8a760eea84dcc011c4208e46b750998c260c1a839cca7051635fa838cc97051635ba835c6110c5141a60b0818e9de73bcc2034105821204140e1492f89b2136c266892ea09b0e4c0b281c2a0971a042ec50498b86034422050459ae2326413e8de8942704bc509504186ca0974838503183a2412246ec44908c2116446e48db864a236a33dc1cd1f661ab4381871b0741162626f85a30d3e072c22f90a70cf619622c3c5870a1216227cdc1c70da61b8c7cd5029815a071c2309021a14e1c267af80dc8427170c41d80d1056a1c241088213079e110a151c6ab039e0a8a10cc0cd04320ad2094c1230252008a50bc5c3142d3f6e15781b906413f662cc82749fa71d043af4fd1863218641654f87890a129a32cc6a10cb138b680582b494330ecc1d884c2942f034415a4a138c2e0c12507c43f1f9e20ea503d0990e7d28060b581c293f3131c0d986f8923f1a0c342891e8cf71d7c33d8f868dbf137436f49f584ca0aca46bc20f05620abc34888d6923f083c15a88d783720c7a41dc0d1205100ee5099069007520e61c990c2832b07448204083818203b201dc19511ae0754041906b107620e466d80eb03660304061818f0076426a46bc8d7123e065404180eb194205dc0a58d1c93cf15140fe49ab83f607f4006895d8a1609ca46bc08320d638b23d1c63d04e91d4e3a9875a8eaf0e7c36ac1830b4b1b8c391426b817603720cac8d7032a09aa249d08d07750a8e2d680bb0da909ae04189ab015e32820cac8d704d60652146c24d0bad09ae5098083194241ac716883b107209ac4f387a313f20da450c821b142e0a3426584cd1fa210840cb8a0f034e38ec2498e02851b020c7308fad09ca1d6450787510c72057c84384b7140e0fac21f426b8d5e020c65081cd20d602e41468a1704d61ac42ec82970b561a3412d866d0546132c822426b81060734357906b1c5a28641b489f902ca136427f8f970ebe1b4481885a504d6257411d8235024a398c7f68d7884d7020c835826a8b4b41ac184c1d3031d09ae6508e650532108c0fa81f71ec238ea10dc6b11f05065646b8083123e02b46504083942607441848083142641ac41d8839032a26ac10d891f209a0de41b28a1913f205947ed8fd30b4a09ac0628f6703aa063c073803b0202016c01145a5a0d626ac18480831426086c48f904d06f228641b289f902ca3f4c12d86b10d5e11b450389e70b6a02fc151870720e61d8427f421b89b60ddc82041958612020c509906b0d5e169448f90b909fe41043ac87650e061cec392819513ce03148168f67210227e44ae83690eae28644fa86b1043640643bec2990b8f15042c2419586120754041846d140e41ac05f90c9217e0654507825b09ca059c50c8369215a27e22d2c3090106284c83586af08da281c26d84ff20821d641bd83670e061cec50c89f9205a279c05f90c9217e283c12d81711fa50d0e0ad83428107284c0e88309142e284c855891f03aa1aac835883b10723f644d585a5204228643be85c90b8e16ac2d685af140e279c27b80c7072e0acc5008577209625741b289f902ca190413581c306b6040c04180e68efb0c240ea877d0ec23f4427f4fd98612285c50990ab123e0754355883b10723f4427f87650e4a3f644f38397018a039c840895d0eae27d409a8087010211bc27b81c3214b05840b180229fb31aac27f875f0ef20c242d78fd9016642942e54fd1a0d63f427ecc5af0d5613fc3ac87031fb142ae35584db09fe41043ac875f06ce0ddc381877913f226ac83590ab13ce098c14b50ab8d560c242d785cb1fb202cc852ca010aee))) (q (ReplayFast.packedGroup 6 0x2b5c02a82e1004a2a7401f8c1280ab12c412f853905ea011401f8055025a03e4289858b0bc20ef401283ab0e961b9c23e80bd0a9e0f1428381f1044e161462d45078dd61acc04a8c4a817b002c28983cf01f200fc61e840f017912c6012825f05ea298a12fc045007e03e4053420b807e011423f84b115bd04b60ec8be880ab03e401f804500aa0764053c12d17c50156298858b0bc20eac02a80a70dd1015602a80250a62294c28d803f008a003c37580fb17aa2f645588bdc825b103c56f40fb85161dea053c02501f2144c2f0803f008a002c1d5874508fa0f3c05386b3078a2f8461e82f50dae02f624b8c40814f02545f182f5014e2b4a02ac0250a62294c2c585e10756077414280bd00aa1ba205ec28503ba1bac3bd80bc80ab024c0ee86fb198e015412f40f9807e011407c8be9017b011401f8ae080ab0eac3a286b308fe11f409680bd04160f147c7871500a903e607d82b90016003c0128043008a00fc1de85070b36162c2f083ab03b214e430a8ae701ee03e437586f1147a2f3c5dd86fb0dd21dd414587a70f1e331c30286030b6618dc34e860f0eda1c541a040fb807e010c571861501f603dc5df46158a72002c00780250086011401f83bd0a0e17842cd8ae70de21dd430186050d3a07642c583ab0dd61ba43a2851308fe11f42778635079e2bac2128615092e2fe230ac61503b2024c3c786b30b6604b405e820b078a1afc33f4aeb97fa311404983c50d652b9e7bc81f304fa2ff2571c045007e2fa4570c42515bf125c5f245078a0e1bf637e82df05c22eda37ecbbf05ea2f62283c59b0a36144c2f083ab05960b2419c8507176e2fa45ea80f705da07740498aad17b61bfc185800917a6014c1e78be08a0f166c289858b03b20bd429c82eb179e2eec5e0828b155a0c2c37d86fd17721bac2838d870aa2089c2c28bcc95af00fc60a4ad39eda3de236bc5e101ee05e42588f7108fe1d1436b4acf879e2f1a260c63f09812b26139851304412b1617a81d90bc203dc0bc8f710dae1b643a286f108fe1dec25784b104fa312c5fe8ac18b360ff255cc1530286070a002c00500f52ac61a282ca94a70bcc52981770f0a1b6c7b84aad8b1e0a146634aa98616088a550c30b05912a767dd8f78952f142c284842f079a00541fd4a91807207ca546c6a9073a29fc3144a8783921d5a08ac0f502292a0e4cf8367120d001e00382be94ff1c943ca4a798d520e82531c6dd0235297e258847e8d831b043974a5d8bb2161a529c5e11ee9292631186028ec70a2c6c3473580f211ce3b8857a828b153c2bd409781ee3dc430284d708fd01265758395072e025c0a28fd50482091c2398b1d009200e40168a4080930e541cb8fd504822b1402482d10ec5012629d8395072e156c11280491faa089c123911103e21bcc3658a4900f60f5c5904473872a0e5c7ea82451629051604b8aeb08e60512372c7350dc916462c887011f8511ce0f18395072e11cc8094a37814e1aca239ca5d163a11cc51b842314bd11ce8888b21163a298c52e8473044e0144016911114a601ec366872f0775294e1ea83e314a529c6005820294d7002c0ff4a6787260e541cb8271221a09ba531ca6316c214cc5ca4a638a5214b45b24a5d847e43aa0a2c097028a2974297852d159d29765b0853b15c1051604b814515d5296e2e2857a949b188c01d47998a36182a0a2c1450ec72c4c1c98395072e0b1c1628515002e08920a2c14508e72d845ca8423151905160a28473163a444401c852714be2ddc875824307aa089c5a682d109261d8a293c42314e905160a2823908e505160a29111164105160a28473959e2b8c2118a6a828b153c1ee805122221a5c0df802b028a2d943cc85270dd61bcc3768b030d6a1b2c35c8a5b0ede01e42bd844301aa171422b847316b11e666c3828b14fd05160158a4d028a108c3cc8d8704fe29c23ccc3dd00a21e620a2c02b07ba01445868799028a2a42526ca4d14b62dfc2058a9094b70e4c1cb8a578b36028413b4a4d8846102452680a1150d29361c9839704ee166c5924a478e5e1b3403d452780a209fc0f6c7991b0d025e5759111012e149c2a3853f0a860e5c1ca8509043e089c112805b0726142c00a82770a1a005c16681ed009229345238b77092e444c5b883fd081a2daa526cae117322e545858489093e09fc5c487971571291e1c9839704ee29345608b1116022c3424b802b148e0b7c584876321e61ea2526c54f074e07745268ae715c62b24523849f0b1e1ba454b8a670f020b843d44a4d83ba0f742a783a7005629345a28b9b0912163c13f8b8d1b0e179c8594a4d83ba153c1d38a47149a0b7c3b186eb0d6a1ba43b785910b1e109c1fd8b7e949b291c0ee8b41093e125c2c78aa1167a1ba417a87810f51291e2f185e109122cea0f6ca6314be294c52e8a41148e29342c783a70a9e076413f85e305be1ba437581ec9477163c37440e98a260fea04bcaeb01d2025c7b047998f3201ea399c7330d6d07ae07a82dd21f9025e8888393072a0e5c005800d001e0094021803f008a087411282270a2614542a4855b04ee0b3404b81eb16ea2c145548ad3166a14bc13e80f505ba361c37986db023a05e424b8b7083d70e4c1cb827703d62ae45588a3b152e2a7429783dd00a209f46c386eb0de61bb435a86cb0d720f1c03c857b084e) (q (ReplayFast.packedGroup 6 0x122e27b8abe877b13dc57683d116450af67b58af083d7159c562411785da2932026c42316f1012e2a485510a9e012c5228a63077a15442a7804b148a07ac2a48af5057a2abc11f9047022e143457e82ed05e60b84571804d09150af616e82e909162bdc5714117847e43b2026c69503822bd45a9830b05920b1c00b834505660892025c5670ade2adc2a78551009a2bf415e8af307c600b40f5854d0a06141427584f505c20eec394872f0e561d1436e86cd0eea122c35f84a301ee11f408b847f02ea0574025856d0c02193c26b84e915f1122e27b8a54809b15442a7848b0946126457c85050ade053454d80f7057a2bcc1f1802d0a060eec394874508fe12cc23e872f0d9a1b742a684eb022e05d4025856d1601012e03f807b038e013402586c5095915be1de806b14910af62a78551057a2b8c2b781eb0ace0bb434f42bd8ace2adc2a48ae70a9e154415e856f893a2bf215ec1eb0a9e154417a856f155d07ae2a785510ace07ac0aa8a45156e153c2a882bd15e6140c0148655155e0c0c37986db0ed21224251476981ee046a32ac5510a9e07ac15e8af30a922b9c2b7c56f15e9187e0bd8655159d15be11e8fc0860708e40f842bd9606153c2a8850309ee15bc15e83d1201e2bbc35f901b09450af658180370a0607ac2a7855106062bf42b783bb0e5e1bd439480f10a0a152457a82bd201e2cdc2f682c90076005c2b6822303e208f455742bd85f60c2c59b80f5057915be2a785510ade07aa181c54f0aa207ac181856f87c605545224303960600dc2b78aaf0a9e15440f5854d0a96140c282854909ee404430f856d06060f2457a4303806e0eec39587750c0a0c8c27584f707a208f458287690e22403c59b83030616253a582c23d09ea18d44ab456f8a0614142b74b0383d6159c55b456f8ade40441dd856d211d15be28185050ad615bc87a4affa1e607c257bc24300b62aa2578c0350235295659b83d115dd07ae0f58a490779128e27b8af707a22dba1dec5510a9e159c25183bc9493043c7f241eb83d61afc2a782bf16de052c54d8a5501ee1544571850309ee046c36c86db0de21cac3c28a4915fa127457983bb0ade29640f88471155e02348764a498a0614145244a558aa2153c2b3869f005e0ef20f5c5510a9e15240de8693063a2bc454d8aff15ea07ac01a8029155e295411f8fe295ff152457341eb95e22a6c0de8693063a153c2a885491fca0afc57a8b371fc6089c11f81eb155d2bc62b3810f0d3d2b9e27b83c8948b13dc52a83d114892b8e27b8b4907a22bc21dec4f707792ade0a685e6955f13dc5814a3b83ba14a451d469f894629da2f3ca690947179c2518aaf092e1a7a557c5e70946109455b469f88462a9a251c4a30bcf1e3c55d85e70a5a127c5b345e78f1e2abc55d8ae315ca294c5c587a7161e1a7c57384f509ee0fdc2c5850b093e2d9c01985e70e520eea2f3c1dd0bce09e485d4ae3955e1e3c57f8b0b15762b9c5718a5317152b9e27b85510a9e2c12571cae30f4e2b9c29781d909ea13dc2f3858b07ed2b8e3d38ae7006214bc3758d87160e08dc5308149169d179e1d586fb0dd2331c2f385e106722d0c5718b9c8d3f1a7c5bc83dd16112c2e54f84a3884a108c59684a3163d2bfe55787a715fd2b9e145827d161d2abe573849b155d2c260a58a60960f14bc7be4b0596f20f4457d4a5987c60f541ef8b6d057e2962581c5510a9e2afe55f83d115a92bae0e886af202e0e82557caaf08222aea573caeb15cd2a6e27b85510a9e2a6c1e88aaa960324a42688a2e95d7127c5754af389ee15442a78af307a22d5257ec4f715fa0f445bd4af989ee15442a78af907a22dca575caeb1602102c5af4b01881e2bae5be842116ad2b9e55b840f155d2b8e2f68ae182020b2a548c53b152115162a28adf807a080a56bc0530aa60f1a567c5e10cfe3dc2562c6950d0e13dc2ea846e8d7b1af435d4ab19fee18b2547c60514f705d43b646c58e9a1b12531c05d1f4d0afe27b82be94a713d427b83f907ee006c28d84848f1f1e3c5474a3d86be0e323d3c4f509ee02842cd83fe8f1f2e5c2118b63092e10945c9476d8c9e13a23abc0451ec91bfe3c6862c8daf0d141c546bf89ea101a34fc4f509ee0f241e58513002a0ffa33fd00d0c09185605f90be8c1f128433445f79f72045a2d9d02f0b95141e0cd8500896313d407980f701ea2a2c53d85f70909101e1d98fa0878b0bd40f843bd950a0f4453742bf80ba0f2a12fc4df08c602b40e3869f06f6424c3ab420b8c9605c41ae4209a16a101a096cc631a36102c68b40f983c6078412940bd80ce416a053c6b11f01015619a831e808703d42f182e102363ea415f4009807e01140218025001a2b5c2f0800900aa2edc07b849717ca05e405e8be307fa12bc053847e817b011401f8043176e125c5f2817901ee1784012820b014f1d2c36e811680ab009456b8055007e00343cb828b014e0a2c56240a7892e315a02ac043007e2ef2004cad7007e010c07c800901ee2f2420784971795002656b80f90a36162c2f0803f008a010c012800f00160eac02a8bb71792076429c8095017a1bac05386fd05e20bac16582c917862f0419c834506162eec5dc827d198e361c2c886ff0412002205ec5130b160eac3a286e90d6611f41e28ace814f3de45e7405595ae03e401f8045014e) (ReplayFast.packedGroup 6 0x19b27e1c0c7087934c616f8d3097271aa45c94fbb8b2a09da7dcc01b05953eb62ae83c896fb06a45be4fa9818604e40344215803200540058215026e01a27d3cea71a660b8473d492586c60dcc1ba89249f430a5414c838104ed3e5e0f281e105293e561988a1c9f030a5c1ad82769eeb04047ba4307860e2eda7bacf7521a53df643c844710d127c630487688b4b18444f8417f83920dcc62e85a502fd3dd629082c89ea31a5c34686950d0a3d427b9c59307f52dfe063846e8e7f13a42534507866220b2216c3c3085a1cfc39d874d0eb2141c5bf48b988c2112445c45c18d2e1a5415582ad0b811e1e34b86951e0e36fc3c34f6d80c20f3261dc611078630ec2564f65818a039a7adc09d03853d467f082249e930b2c1904f39801a09ca79ac1b306bd3c4e1b8803a9d6b06a475a4f0f82560c82774c4db1dd13c1e2ca82709e0b17e417c4f0194fe2c4a77ac1e503c6079c7ed4ee58e721c8a771c44f078614047e99084825f02fc227812e98bb07241b9839c95df2bbc62e4edf83c607841284edd839e11542804ebf8b9e03aa60fc331183d2a0e12d835e92132a0c1b9836312113ad60dc80ec96e342ec84549b78c0e19a218dc1e303ce0c6a40bcb71136d205640a88170a49204640788110a4936866d483d71b41251629a8d868ceb15cc2bc89448c5f07940f18b608c5718bc33a862a987b30f478083e31db93a7635090588cab02c432a4e8f82ce0642695c5bb1a552dc61b18b74940f184c5b882bb15621e240cd870f060919e633c8fcc93af281c4eb4dbf813209ca503c73b16751cf659c873d1675269e59d89a68c2f02fc097c12f0786185c5034dab84e602640734da39b1a116422389c89b3f3afc75a83d51d5936761ba8c3295df2bbc77e83d91dcd36364e0844913793626272905c9abf0d141384d4d8b7611c2695c4710bad346e35385009a0b02b44854d03890e13225e9cae315ce0f7437e4bc38d4e263a571cae317a6340c6df46fd8dfa2f0a672cce50c4633a2681c2e105ea3632663c5ff13b9281e503842c996f13741bd8b7699030cac5b84c5d95de3bd2627c1b106411ade36486b6988f1abc81f8b1298870f0c30884ac8f171e0c3c54c418d5614025e9cae31a092b9e5738bd2987f0dcc5ba4c3b834610b261bc3e307ba36722e0c5c1038530ce2278b748ee301443b88144985f39fc65f8cb3081232da60fc37316ed2ff624b849f0912356407b8f3897f3125c7874beb98b63bec1eb8f128e171c2c37740d99ebe03625f1cf2319ee102c77d4bb9820e2ee25e8c1c906f63eba37ec1e90dfa2f4416e8c1e97bb3e3c4a046df8d421b7a5edc1d701d922f645e88b917b3114c45d4bd580c6088a5e9cdab1a060b846c44b4f969e368a5e4c2491f39019e033822097871bf45f545c1836617041574bc1988e31741ea8c3a977701941e74bb9868e0b2a5dbc69d0bfe18a25cdc31103851b061988325136515b6360856c972f24f45cb893a860f1e243ca870f0e4a0c1c0cd839c8b830d2c04e85c097330d2c13a4b97878624fa5cac6a715612e4e1ce86ff8dfe1c7a5c8c0c520f12e36757842319792e260e88ab096ff0f0c2564b7583a22dd25bec1b901cd2de61ee83e31dc92dde8048f9516252dd6357905316251dc63b8807895632ac42804b73841e01525b8c6130c592db607b86b296d701747eb4b659fee14025b1c0c516852d8606282ae96bf25144a3857312752d4e5a989bb86ea0d8c4dd4b5996ae367c2088c8096af108c2048c82834f069c0d980e696ab3bfc792840b19f52d4e4d68369133d2d3e6d7840b19152d260ea818e968b01040fd4b4383aa039a5a0c2ab04e12b4e0188ad2953b00c454e459187521642196c2ed065927d686089f4967f1a348254b3da0e639d2151c45705451b7e1b686de94c7041c5314a4983962922384c1cf0e110c0e29783028ec700c43b144eb806a13aa2b6c52d0ad9029e1c980a681f7076407d4b3b817e432259cc15f210d2cde0e690a888a3114481c4b3583c2404a55fc139157d2c961bb9056960f00ac5834055826a0152590c1cb214d1e7e1d2879e8ef707643bd4b138d5e3d2257ec03d15f92c460638fc8961b13d47ad4b0b834e06cc0764b0987160e440b2835e960b00440098ffa8aab15542ab8698860b184c1824b0384a2150412b4b0184c6082a57ec24d1f3d2be60b384c495ef145c287858095eb06c40d4819095e715741e64af180c2070a478c45908ba116c4784abf842a0c7a55bc23b21592abe0ea80c303850f961f28aaf157e0f7455b4aaf87ca2abc61983d9186d0f965788abf07ca2ada578caaf185d0f9655f83e51dbd2ade55b8ef0957f0f8455f4aef95de0f541e98f3495df3c541ef8f0695db03d42814ae795ce0b7c16e8d4c95cf34ac17a8e8e95c72b8c74e82f51a5d2b8e16f82dd1abd2afe1f183d71e092ade1f283db1dc52abe5578c4f07aa30fa557c3df07a6310a54dc24d2069298e0db81b514bf17d41654a5589ee031c0e14a4989a213f2522cd531b620bd47984709817211ac3848fac94031abc7cb47a1813e12ec1fe47698d0a1a3433446c583ae1e8486684f5140119560e490b08c3f1a9c8354601806a0bd4567456f85ea0b84565456d87aa40722a6c0f714bd14162f6860a8a0700d47b681f089d70ba40f844b3847e023a251c2f30c3d)))) (q (q (ReplayFast.packedGroup 6 0x6743a0842a83270dcc01d40e183aa064a06dc0db033a03823a9c6a50e3e1c843c6877918f618b227fc6ab08ca281a25bc4ff0ea612da6e4c2e11b05067e1b6819e999f09bc04c8f5a980308a41158c0097db2fb46e44419883610646674f33a25a105c2118f32a25b3bec20e8ef0a257146428885808827105420951298a6614b429b8f46a24f146428885828033079400c5125a14a063a891cffb0ba943660ed804f21b1298e2a8857a88270ed43d28417082633ca1aac135072a1a64190835514c5185e2da86169b130ca41038dc882f73624631817b193107760ee80930d65014e0ed8052a24313dc88e511f85ea43e281cc50b03dd2bfe29c8aff1c6d381622f8e048e1f03dc2f0847e833f0c9c15d86130c6e40e43878713033d44762ac83c882d705bc0b551198c8614941f784c6a0ff05c4325835a82d705ac011464782e241fa321c6430c8e14927a7c5bb0df13c1e04f83fc89d708dc2754045808a151c1014e058d5613fa700d0470a124182623c1d1188d12ce01e805b096536867838a570df12b060508ac09a0b11b406283d11ecd08967a7822497eb380470283dd17e930de61b88c1016222aa61bc0ad015e241a5f3c0af1a092f7e5ef8c371b412f860aa814d17a52f7e5f38bdf07aa2f827ecc34d1fb10ac62de8f6722320ac288dc5130a16161287bc5f5058d396629c90f697372e6c7b345f39ce239642088ca48bdf17cc2f78698a233032413a5117849617722f5c55b044517a62f585e90d3144561228ffca07f0734354903f074144460e3837f0156060a7d6c64106bd31863558c6087e30fc422146258d4a11ac630875d0ebe1e343bc862518f719f42e54c61839e11ac2804a1d98c20b8463d407f88da16ec03ec6b10bb1000603f800100f908b61168a1d046e08c46b04ebb87923eb42b0c5610d31236e46d8ebaa21b0f5c72250cb817a0ad42e18fac92b74304011900b00b60ad215bc57312b500660f182b68023004400c808e92df25bc4bc50b3839a0e7a516c6a51459421686580dc9eb304d40ab4eeb9c423b064d08375138d38861b88379140525be4b78952845b38841168d6e92df25bc4bb904b116d01861e780610df13ade02e808e8dff1bfc1d04eaf89ce19ba756c68d0d0217522d9c6a508ca16ca6f8c6a919ab074466a4dd5826a0c82383c615218e1ce43834d9f8afa15fc31d411f8a76046607b90f88007047c00181189b1305e40be8d1487b3367c1ec8eaf07a63ada300c5390c0133262da9084968316545a0430380560c0a3b1c5350ec5159631f8d8880cf15940334af39c42386c1ea8e1c943b37541148d7e92c325841998329143910d621a8af2845b08b46e44401999237c42004cbf997e3ab420a841d19653ab665c84231d5932fe7608eb1082e32fa6b3cd6721663d6413e8ca899bb164c1fb44018802101420b8eea8803333c2008cdc92eb25d422f89729bc3041c0b94a3380ba2bca09fc13f0385116e22d8459088e28ca6b1c05b0abd2fbe5f78d63047208ac6f0496192ee0cac4b04fcb9f96415287ecc011c4208cc6e450f59402270249bc947065624da6d5c1d701ce03146d550b39ace09fc7ac4de5982608e46c04bf197e237946de822b18b52fc68598be9045a2fc2859c239216543ce47f8377128543267e59050a17f2e9c1f18cb29767388470d83e318012eae5d583d5176540de1f183d71e293f2e81b8f9097df2fbc5f2822d18a93246644822b1921014e0298fca97472e8c1168bb298ef32241198c769ac736dc1198d6289272a4429d8039092542d607b8ff18a6e3fc2859cd65046636f25f6c23517d942c629c8e78a04714bc7a3455f8abe0882724c5e30c0930468118c111c922f5a811d0b120463582858c23904563752848cc11046e2f5a724c239045a2fb271bc5e10c09301e6038e3b1c6e3012603ce491c6e0f4c6034e499c92302a71bc3db07c238da7c2c1cb2121393e7278c11180e0f546024e4f9c9e0f741f18e36944b112451241f180563e140f850ad80a2013c6e750a78a663692724c3d71c91424e70d8e1d07ae3002847ce431ca20f5c60950878fba0d9c4294f4b9af20a2c650427b84f641126f7cd7f1bde09fc73a4df18806105471c427b9e9637c413d8d809e9b37a41428e3298830a047a68df087bf072480b43d99b3e0f7c1ec8ea88b6731042b985b2945b15cc2e5444b889628b282ac6ad0741414e653862319553e4635685c899ab414c7c8471987ae335238bc6af20a912a630884a886870d0c1f487190e2d417628682ca890705ac241505b83ea022c12c5057888a175a5b2d05721c9187e3538b650c3d3ba62308ee8860b1a5c34a859504ee3fdc04c81c2833f0c140cf8340a0b313843344ee9839e02b47744a7f94fe18aa82bca7f176d0a460f281e105210836029820ca09717fc34e81cd0662439481fca7f20d519e633c8bb6a0731e245db50358662317268dc1cf1a3540be0e88500984f096412980850449036606c84fe91b7309c1eb8eb291a3236c198832b11a1236e46d803aa03b184c5c450178c260cac5c94b898d522e22809c1c906e62e4a4dbc68d0d0a26da7becf7d0892116442e42a7817e0a9a808c3d51a692e365c68ecaa01b092411f831e9fef02747dd4fdb8ae62b8a241c48309913f362d186589b1f341c1708d8e9f931a34342866b0932) (q (ReplayFast.packedGroup 6 0x132444645698e0616bc7d990db21ce1d9c87180dd155a163c2b885690c661c022d1c3af07623f0c5889139113e168c2d585c88bcb0ebc1d8844508ce17922c8c6a1075e0ec42c845e5889e17943e845fb8952008428086a10a42143c30583af07621d643c485b110e2164685c87d10b22111422785e59f8621f22c8c6a1075a0ecc27c8b21099622443ef45019132220c5b9869d09e2164428087890b630cc45db459191320ebc89985b5112a21e4588904b0f9514061d883b30ece438c31a9134804312a400980210a0217fc34e83750b22440440f88211e0241aa2c8c59116e6220c4348879176e1e4c3ca874f0e4a310c0cd90e48b230dd47be8b748a03208c44c88712202367443e40218a420084191833110460cbc19287fd103a2122254c0130a42008401d869d106220d441687db1036440441781d1089e14043ae874d20fa209c2548323066620743f444a9a20220bc1e181d10d3a113c28087590e761d743a68c43034610a483e88270bf613c43c587670b6212a43b287250f1a1eac13c83af1f5e187c55885e506d217f42bc882b0b221fa413183351bf91f6e41688350bf61a741d683af100a32dc3ea87db02aa116474e875d0f1a18b42b38e4e900b20c4278882d106a1e2c2fd869d075e0ec419187db0faa13740e58ee309fa20bc3ac87670b561b8c22187b9016640a23edc83109e220b43c583af0762074c0938a191066116474e87590ebe1cec3b386d1167616ac371882f08861ee40dc815700d61c9a3c5c3b1076618dc31a882b0c8e20ca371c3af0b5e16d441b8b11105d17ee3088830859f379c6b7827d192d004e009837506f22012009c6a30a42143c3058013040600841d883b30f16191c50c82cb071a1f6c167832307361c8c37190bd09963fac2fd87dca17b0eb41d9814d094d1f6e41a87d509ba3faa3c5c5210a1e182c1d683b30f16132c3ed8891824e129a3c5cfeb113220d44458b73066217fc32b878b176d2176448885c90ff1114227889110fd3b8e2da8ee29de70ccc65b4a1989c6286261ec445112244b25b9c6111105214e3e8887d01722dca408c3ad075e0ec461e4655817602e485e45fb82ea1484287851d0a2e0ec41d988111de6195442984e88bcb17942fd8628a2730ebc1d8846f08f2031c2215137824e3f5289ac88b10a7191c42951338b5a16bc85ec87922022082384c0ad0e11195e31a86a30cad2a1e0558a86836f06dc34c492582ca0d5a3a0c74112493ef629d8d86980f16bc2d6887d16e74404411420d8aa6083246bc68b0cd50fa61f4910108e120962908021066a207610788d71ff2098c16543e9839e1abc23085010ebe1b443ae873707d201ac448881d075a0ebc603885c903b0eb41d890bd1caa102c71d43e98e4e22441f4821b1f7a20721f4c891104a21fc4398b730ace0fa44434b738b7a229443983ad075e0f942ed81550d062dcc1ec832b10991f1e26584dd099e1f1a39ec4cd0e7922461d783b11dc11f6e3ed88910fc532460a48ae298ef31dc11c8c90a2631a9c27c47c78f6228643e3512fa25e2264355889ea25f1a94353889491232274268889089830ec41d984c0a25b118422688788fb71f6c26b84dd11151f6e3ee84cf0fb510061d683b108e210020afc4cd02bd44062e183af0762034422150ff875e0ec42dd84429de70eb41d88ef29dc316ec21d4a1982ce286261acef7186a0f747704a49875a0ec4104467181a219c20c0c15b03961a9c524875d0eb21d6c3c6871319ce3e3c0c082d305c241aa74ccd5b1d320b847a24b59928e0cc449a4b4f96b22d3a3a0c37b0e8124963a0892522013a3e0e98e8ea11b098c1c6829892eb23c44ba504f86622dd27eac38120293f4e23685d69d37031c23680ec9d2f13a41044e9388da3a4a1ffc09f07fd3a562cc834d04ed3a4e0638bda946716ec5194e8b8a763a2a3ccc50b0f3125f64be845513113a461fc84009d1700e484683ba9c2f285c07f4e0f889a25ea130c0c701820fea003c33b000e098237cc0c70b7611b437c4451817611447e98c609bef156c5ea4d8b8d6240625eac13517a931061b08c4119251e6e3cd8d81050e32a2696ce1705ba349260dce7919560a146f944ff8ae613fa5f3cbe7118912e62cb84b907f928ee21783d0946f026c21983f881f703ec2118e0e8e93088c7ea805f056503ee07d8425093e125c696447b952e10bc7b080e98016003407483cc81f71094208841d08f6003407d8f61092e413c74940fb892e109407d849d1d3503ee212847b08223a440508df7074e28dc60d85470a7e362c74b80fb0a9e1bac51d85e10e9128de21280510eae362c51b874888f71224896847b084a43fa23dce9508f601443ab8425093a125c74d8a371b1511ee212847b092e3a2a23dc47b0a163d8400584250822144c1e6842f092e3a42896c41d084a125c7494e9588f6142c2128497183743c460d447b892e109423d874989123a5223dc47b01ee125c24e87570e9143fe24b8e94a09f3a4454b8e8a946f03dc1d5802f03b20bd407d8ad3146e1baa3a4c411084a3a446c58e9b1d2a0ff42f080fb095e1d227adc74508fd2a7617a8a9c9b43083c15a4c7ba09e036a503c26f019636823aac00d007a41923a0c92521fd18e628a850d0b0912de23680fe859b17d4166419d865e00ea0afc3ed0c72057c59c84b70eaa) (ReplayFast.packedGroup 6 0xabc1b4837b06ae05943e942af8522148c28888030c1638d40f381e11ea90a8e0f38e0c8513059c27185cc850f1834787428183ce078c0f2835906ae1a2c62740198a02078c0f28b61003109fe7fc87ea8033006428085070ad211d200cc50109e600643178453050211542b487cc803313cc280801903ce078c0f2862f21823dec15786910b561a343e681b31dea0d7c3de81e103ca074414387b506ca37b46bc827f21910a1e3dd82870f6e0c945ba428783c207941b08292803313cc0e787170032079c0f28e11067637b200cc50109e600640f381e303ca43047bd82af0d1a3cd442a42818a0e078c0f28f7b10f500660e787170a0e07840f283610032213c140829310110a060f081e505020a8c14182891ad50a060f081e505020a1c6b544f38a02141c43b8569112616b427981e703c6079431790c1055e1f2422986910d1a02cc0d98ef506be210c42881e703c6079435681cd1c2237b46e8833d06030cfc17f83010ed515a60f181e51ef5148630683208a3b056c77444538a02141c28e84530f911476280850708d6115c43b445388a61f021b4c3691011145e28b87d306ce202228bc36506ee1f5a00cc1e703ca0d5c1ac81b30d1a0062287cc7717462e82283c0d10b860062280cf97100213c60f081e51acd133e2338df0898307840f29044896b449c11643d982e20f62041c01303ae03ac04190cc89531974339865a865b00dc29b832c81df031c07744659462249c26b8a2888a300dc2fb83ba885306ac200c1b303210fa650089fc87cb00fc04740538aa6014a0bdc17b200d0f660f381e50c960d7a06cc1cb09b6118405680d88767327c71c84231cb90ec61d88c2907ba3b421d8c3d707aa30b21d7c537077504be2da812e875b1abc66a43a398022fb21b6c55301ee014a1b5c3e31c0d067632083831fdd060e5aa8ff51dda1044668407b8d6e01ea00fc4490e79004e0c18013113221c42f2850f0a2e1abc817875f0da206743e8836b0d62007c3fe858500e64064393882286d7060c0ce87d1113221c42f286af205e1d7c3bc86d103a2221444f8af7180e11447c885cb10a6037c06e841100d60f74408401f830606743e88013113221c42f286af205e1d94392903106c2147428785210a2e0db440a864f003e0fa414b827700760dac1b987de833b147428785210306145c1b68815113221c42f286af205e1d743a681d1110a0eb41d7819d0ffa02341d18e4f104616047718b1110f906760c188990d5e21c42f2902f0eca1c940e8819d07410e8e880882507450db60c1889910e21794357902f0eca1c940e8836d073d0e8e43e907d10910db6789818386da060c42f83a31be20cc4418436d8306220a1b5c4e7070a11920c1c3b106da0dac52480130982222c3e583d90caa132c27384990fba02b40ae81c707661b840c143b386c23fbc320908687630ec41b584788763004c1b68895226644bc1b587cb07b21304445861109e20ec41d9886915ee15cc78b8f29096a1cc21eccc3d112a11a4434436d86da116452486a706d6004c1ec836d0c22139c24c87b10852072c35883e50ace2ac419887b887b30db4353836b002618440e78a4909ce126421486b107b20f942b38ab1066202b43ea43e5899e10021ecc6b1075a0ebc25484cf08e20f94672815507b1133e2dd85d489531a9c85c875f0da2073c327850f0a2e159c2c28ab107d20cc459b881a88530eb41d783b115ee11e41f28aef02aa0f6467286231e2e102c778436d8026130443084cd0a0e2baa1b5c3af07620dac222836c86d70dac434836b002613042148835066218441d887dd1116404c2b385730af222543fb86f9011a21e41e183ed102110a61b58013098214042fc8835111621a430886a9066218a43c987910e9e1ce43bc8429112a44cc516442987621be443c8c430786068c1f6842886d7004c35384a903a240bc3ae87590e9a1e3439d84cf0ad21f541b58501103617e488080c521ba187c4178579065630ec3f488270b5636822b4c6a7205e1d9439281d106620e82280c3ad0766049c27384a6899f1a9c81787650e4a130426790351065133e353902f09a2307c1b5881b220220bc1f684ce86d7074435383af0dc63b8c4178b110b6620da0c0c36b09a20602254c4c1105a218428084a90fb1140641683ad0766049c27384a70bf20744198861e899f1d6439d875d0e9a310c1e181a30851130627084c08953134460f44658d6238ba010c3d51a2d004e00988a5107e0cc435488870c220eb41d7889d10e607440108b75205e187c55883730eba0bcc16d85790fc61c4450987ff024e213419a90111a6d008643f84651141004e25480210a02004c2b488710bca172444684cf06ea3faa2b4c61110be0e8c74e87650e4a10b61ba833116250e8e1d783b1088a119c22787c31f8621d2009c4a90042140435080130b621e4c3b08e9d088a0e8c2168edd18c2119c42e886c885b1f1c80443a3888a0ebc1d8836d9f863df2009c4a900421404350888510e2179400985b5017e10b2009c4a90026008428088710bca172444685210a1e182c2c8875f0ef21b443d685fb0d4213b41d1887d0b461f4442981cf0ad2227c87f81b3035615c41b68857205244dc3ef436d89b2073c3a8836d20ce196420880dc8b930ec41d986471432215c36f87de8ae30ec41d986310c6a))) (q (q (ReplayFast.packedGroup 6 0x103c5c045db884a103454441ef8a1613d427b83f903de176c5b384251501176e20f8421152516be26c8a008a0b13042ec44f182aa2bca13fcd8f05ea34c20a7cc7505ea322a09fc09d029e04fa078c4d9188d001e2f185310ca6163c30287810df603c400341998a7a14120acc1710c96082c1ad85c10332191a05dc4d909a6283203ec91d09ae2832008cf97002213c4401401981564082008c0bb03c2078c00c85bb02b201f41ab801104fd01f60ac807d03ce078c3418dd50c5d09fe60885db088a17dc3f9415980fa05642fd8159003a0d8413f87cf10de225c2338b748a331094721427f803a0d8413f87bf0f921164827427f896a09fc03e81e703c214640a681550df9146600e836103c2078c03582550ace073480b44b583ce078c19a8ff884ff1eec4238841003a0d8435490b30e461d84861884282b3079c0f183231ff20cc40ac412b88c204aa0acc325108d05260f381e304fd03e60f381e31ff2201a00cc07d00321f343e780f902921ecc8938628829303e400c87cd0f9e01f40f381e103c644ac12a81491fb61efa07cc0190a2214640ac858101f105660f081e3096a1eca00cc1e703c617f400c88471ff20cd40ac87fa803300741b0801903ce078c30a8ff906460cd489382810ff207341cc85af0e421fbc3bc8469145918a60f381e103c615d46488c108c2b01f4314862e8bfb01f417d80190c2a081c2fe462f866e25942fd45fd80fa185431487ef0bfa11a43fc46298a3214442c08019053607840f1825502aa309a2fec019017200741b08629040e21140e685fd0b5e3e5c33d8fcb21c20a144034629803202e400e83610ff207342fe85af1f2e19ec7e590e1050a1f9230ac1e703c2078c30a45fd865e0c943f545fb83ce078427fce251ade0b7c705407d80fa17ec3e48f9709fd17ee03e85f689ff006405c801d06c2225c40786a9213d0c9e19384fe8a47073c06e407d888a02ec03e85230f9a1184449452388c6117c3e4407d8b76148c288807d0c1502ee05d85fd0bf518566e38d6105be37622fec44d08ba216a2fdc7c10176111c3df43d989b61c2212ecd251a220b7c67e4159a24e0a0205dcf97003217f405c825d02b200741b080bb07b21f4c357909e87b3073c00e8361003217ec30a80ab21521b443909030817700741b08877101e21441ec80bb1111187e67391108c2b20241ec880c8bfb09740ac87af0f921ef41ec87c50bf71344841801c84bb3e5c0ac801d06720e220acc01d06c2056483687c882b3007400c81590bee226c43b8385070e2144407825d0e0e18541f587050aca1c54820888882b3056400e8361003221dc35190b311021c8c39c8cc9078621922fbd06f003901960328af08bcb02b47cd45cb815641d22e4c51f03211706050859b04e502ee05d81cd015e427c1f680dd0cee364436740e182ca0e1407045b383a63f9c0c745b1819e008a22bc45717b10f1e37283c688ff03dc23f45ad8c7e19aa153c5b5054d15861c381968abb15742b045a386622d92009c0131c59164600991188ae3004c32145698026448a0b5c01302d5149600991248a43004c4ad451f8026429228bc0131b3d085600982148a0f004c362450180264332279c01321a113be00989f489db004c86944eb80264272094c013025113060098ffa8953004c7b74495802618ea09bc013026d04c600981308047004c011445380261492225c37b17a242842544413943a32321b4cdc91ad90d660aa822c836f06d40db43578a2214642c2433f888a104a19ec63f20b10a8e2e082a2867700e47de43018b7a368217fc52f09d50bf60e69054847f08fc70042bb80260a6c00c900a855f116c22542a38b2a1e1a14fc33120250a460f38f74850f1aa464041a5874635846b7822f17ad056684a801c825713640ca401d8032079414382af1f6204ac1438159003a01fc148880f0f6a073c2308716803b07840f2829302b2069428f801d07f61594143880b101a0fb4715412b853e04ac1488813050e203c81887230ec2074470284cd101a06940ac8b0d09ca059c337849501c104ae0f081e505260a1c151829f055e00640f381e303ca1ed440980b90b5e073435690511bd2372c58d871b067a0cfc36183010ece04ac2908806855f079c0f281591ffe0a44404829f850e130214ece8901f632b2143c28703ce07940ac8fff052220241b88828850f07840f2836506c60a4c401428183c2078c116815518210696148828103ce07940ac8fff0032078c15788090fa6203c0ad81cb050e0a8c6e5833f053e0a7415d81a5100d0aee15d8802850f079c0f281591ffe145a0d2c4ed03ce078c35790310e461c6c0d282870ecd0abe0f381e502b23ffc28b84c08503079c0f281591ffe0a4428b8de882b3056426082ae82b305641bc82ae82b30abc0f381e502b20d941bb8859124a1f820acc2af0032148c0f381e10a22079441e815910b209746fa8d6905be182c6ff415983ca37a40ac83230032079c0f2835702ca1f840e483990e360f6444784ef0502212c1ac863103c6228c35486130ece0a7c6e54159855e00640f381e505fa097442c83d906ae0a040b2888f02b2212c3f084ef039220f419282ff0e460e6217ec1e703c607946e28df51bf20bf47fc884a85ff00640f381e303ca0c9473d8ddb1bf20bfc14e81a4855f079c0f282911032) (ReplayFast.packedGroup 6 0x4fe04c813e8d830cd488746bf813a1ada35dc2ed1b351ade0a886ad828201ba34fc51f00dd1956080802286d319541b4469d83aa1a660b281908d2b0ba41768d8284db0b0413680228d27360c75e8e7880cb1b04032899c857b0af486f46879e963992339c16b098919760d681bf01d9196e34186910bb1196614a834b0531195617a8d2c878b14e401a83c4878f17841e34643a0e2388a31dd0d514ad18ce1d383ab1c95053e0a78cfa8c530afc16445fb99c6155c2c243558b0616142ab8354825f274c4e389cd1336277409789b486a70d4c14b45f78b0a446c1b6839304ed17d617782f11a4917be0768b0b021a13b22f4c16d02d2008a2f3c46d1ed116fe23383ac8b1b06ac8444583872a04d4037443583ae03140374063815200cc21a405f80c6017c037456f83663c6475585bf0881157604e806e8aab0fec1fc8597098913de4b2894f00cb0cac01d40338066019227ac0330ab904fe019813e896300cc87b44a980662ae2249c033199d0b3601982cc86ab00cc1aa44918066297a245c033173511de01985ee882b00cc2f443f780663aea112c03304490ef60199032827700cc09d43af80662aba1b6c0330aa9029e01980a6857f00cc2fa41f180664132082c033020907be019883880b300cc02c41eb80661e720e1c033095107060198fe0837b00cc7c640fd806603f2054c0330d3101be01981c2809b2adc848401f92da252c4b98967003e25c2025c03300ca0f32019c56f0066105420b8a92806700cc2b7806f0f1e2b1452c4033809613dc2b783a50d2a070427a86590cba013405481bd17022a4c55d8b9d0f4e00cc29b8b0f0566294c1fb8093035e2e2c2c58afb0bc20db20dec56f0cb2197402680a9084615bc29983a500961a540e084f509ee2a5453484b1151200dc3d38a730566294c1fc858f035e2a2c0488a6f0bc2014a054c56f081215bc2058a9280df15bc1da804b03de2cb40f8806f02961264243849080df07bc5968499090e0ebc054806f009613dc0468470815315bc0f58b4b216a2d42037c56f075e07bc5968499090e07ac037878f0a5a406c0548b8e80df012c0a581ef165a1264243806f037a1a4c2a082be875f012c0a581ef165a1264243806f037a1a4c2f38aa50a82093415fc643057d01be037856f03d62a2c53685fb14d101be2b781eb00de2a64249828b1a4501be2b781eb00de15bc0f5853b0b190afe18f896083e30554025404d8ade13dc0258b6b009a2a120d7c05b048e417a08fc46b12f502a60f58a4d0f1d029628a85828097012c19183ae80970afc0258ac680df2ba485a8adc809706bc0f8847714ee053403780a50f1e012c2118417170902960a683a5005607640f581ef165a44845918051090e42ac24987290e5e0a2c36e8a9f077a2e2c0528b6c80df0ed41d2802b03b207ac0f78b2d07c60f5c3c78499090e448434e8b6f155603dc3cb811f023601bc36c80a90d7511de0d78477091605345534477857e07ac0f78b2d09ea126424b848715022d9c5b48da516ba3de42fb80f70de22b4c3ba8a8e877b07ac7b88b8a86072ddc4d441f183de2cb423b849714a1012e29d81eb077a08e41f181f101aa14ec0f584f7009608e418186ed0d72296c23a41458dda1ae40a245fb8a76406a2c1c50d0b0506be0d781bd0bf6043c0ab45fb83de2cb424d8aa48ba714dc32a449183d62acc5c38b83216a2d6a15fc2bf075f07bc596849b1fc90afe2b782bf0496089c34f878f0a5a00dc52583bd07c612445988a47075d12460f581ef165a12442c6d01b165115be2458b1e857f0afc7e08b1e88ef29842118a38857f0afc3c7869f006e07ac0f78b2d0932121c23b8a3909622a54545879f0e5e1b7408e81750add11de15f878f0b1a1cbc36e84768b1b1e7c2118a6088ef0afc34f847701ee00dc0f5811a8adf1e7c39587750a5a07ac0f78b2d09ea1db471b447783de2cb42438b28857f06bc0e080e70d2a1a1c27b858708e217620f5c65b038206bc27b81eb0f1e05540738471057e196c12586950d0e29720f5c1eb0d2a1a1c2b385d3038206bc0768476857f196c0a682be8adb15b410642bf8cba15bc57482bf0cb607bc596849702aa18cc5688a430a6e01441eb83bb0e5e1b3403b80d50c5115be33982f5153d122e0f7849716590afe32e82bf0d5a44842f382f516610afe32e856f075607bc5968ae90c762b542459121057e1e3c52185fb0b1a1ca43cf849715a1163602581db0dd2163457246ad8cba2aac17a8b7a8cb7196c58b4677803609d232dc659064606f432d8677153606bc0ab469d94ca2da41eb8b7a8cf7002c11046778d3e0bb4339cb310cbb07bc24c8b2c8cb719640f78b2d0932196c57482ed1531196e17482eb157919660f7849b16591956170900e8c87091c7fe46338c6600dc0168a3e8c672a9c0148a5088ef13dc23b86328bb700c472c456f89ea15bc20385db15690b7e29c82df1c9118ee2f085e30c762b722c6c58d0b1e2b643d38ac28c771afc56546358ae615dc48146339ea62c9a317c1d10c22168a314c4f711ba11c456d4615802a023a2edcb8f05ea2b722b7c56f157a2a6416f8aa28adf15bc5a382dd15d10ef60278051077907be27b84f503de0fdc2ed407d80fa28522fec98d0bfe262a2fdc52b0a5e2ba22fbc5e10bc62d7435f8b3283df07bc2edc5db1526)) (q (ReplayFast.packedGroup 6 0x2dd203bc32f00ed1f861bd89068fbf17e47f747dd8c823fba3eac3ad13b51f4e4e3837b12151f3e1ba837312251f2e4e58c3313b5184630889be87371aa41cd47c182d214023d8c9ad196e241a39ac4230e6908be2c18bb91ff108a602487b1045e08a4520432986660ca44d947b387261c1a3d8c049149e08ac566473d86921cf23d5c9f10f55070602481c08f5726dc260477196ea27020dec5130a3618740de47439e321eaa39acddd046630820b7c05b20c243a428a81c10b0605bc0b5802302d21932383c5e90d6d028e0d880a3026d1bee1b8837912411bde26684db11f91a2626c86888c970d941bb89168a93192c2a4416f82de05b432646c782d63c1a2f7ceb50bdd1b166118ec70472365233dc67b1cdd1ab64c184d511fd0136026909a8d13137c47f467b981e0f7472645499a06131a296c5bd1ac509f66c1827d1be50e3e043838f0d6d01e66bc8dd10452387a016c96500f10006000802d0bad13de2948770871f020427985e9071d0ffe341831b0d12338c83081350b06141c28983fe874f07f40fd85090cf5014e1d38052805b09e400080eb15fa153c6b3802d09ee3e0c06286b101da07541c844f7a23636fc5ed43cfa0da25ca1e6cfeb13f90d3e053834f0722125c0c843398f6209ca074ca9701d207fa146c50914d509c638c836b050a1c5203cc4f700ef0ccc01d402584e240e413740018a5a410c1e790d7005a0a3403c846d0b8a09e47db8f8b0f9e3e4c5be80d50d5a07f40fd85090a1a002c0078025079a088472790ad06421524165833900ee000436382330df6323c6e18aad1bad1ab65be827903f60cdc2d0c041200114b603c802d04f20a340fe850b1b550f3e146802d0f950ebe6208f4d19250e964b0897901e225ca158c5570c390a3603c802d04f206b40d38b7d0a9e359c0f2828d0a26142c28d8595223615a41e790d70d622d0c1d7838b018a08841a2832118220cdc27b8642851b359c03c82791b5501e601682791f3a01e2106c09d04ea09cc0b485bd0a4101e607280e30a9e359c03c839306961ab203ccd670a9e0394071802d04f201e486b867f0716362c3e94079a2361f341388397056237dc037402d8faa00b414680ea805b01e42368d05005a1f5413c8c410f660f3428485131e72080a03cc08d0faa1d5c016827916fa069c0d68c4100f2435c72787c103d6388203cc27904962df40eb87c702ad010e6538c9b07aa3272016d0970faa010c06a85c5044e11b43ab8e2700f238c4296820d1c520f446e58551011a300c01683e3009e1cd2106c0d5044e0f54383808d180501e602187d50eae11b406a822704f215fc2be8241049a173c2e8807914e20f3203cce271c6614cc601802d1b96013c0ed83a5163238a43eb855307ae1d0c03c80a90d8e168437b86e9041a177c36247db9a2a0bd471a47d997ae35d41eb8d728faf38cc71584091c4d1f56021854e8f8341ec21a8dbe8a9f1e6c6b88c99051638ca010cd2100423462239ca2f14360f7c4934465925e1192021c04301aa17141138d67011a03ac23687570a9e3e2c83d80c30f8208f42a48f930f9e00041f18deb19360a14721400188e600023e7c52d0a52390a3e0d07b018603040f087c08a9f010c6b382790afe445c5b845498a9215442a783cd1b9d1efe6f38e23050a325a01bc03719f9010e84080428f3f32a42048c9a8087075c04682790b8207940d6907b16fa030c0608dbf09260a8c289850b0a360ce41a287bf21ae07ac1e787990f3e13ac3ab8203004a060c09680430f9d1efe04680eb035a09e43e185d1066a1efa3e9c27103d60e2a3e8c53521611f3e64a80fb1c290c460dc831105691f3604e8b988f9709e42ee47c58b1a0ad2324c59d08a519163e282508a773ff486245378a6e14ec8538dc086bf0d7c32286488f9314f420a860a8f8f150485d47c58ab608923e1c08d20f603040618edf0f8304a484547bf88a618740f5879107151ef66a583d7179d1e461c980a9037a1e423dcc68b0f711eee7588c2507ae3ae2082c10509090d362cc834c8f7316743b547b7820618a23dac6b10ba90d361a682708f3f09e412a8259066a1e7a3c5ca2114361e2c4fe41ad835a06fc07343cf8baa1ac41c8403380660f3a3d9c00b002a257410147b18a163d823d7c1c104490a4602082908f0f198c3c345718ae208223cfca67034e2d0c0ea8dbf0a26089238cc79f17560f8c38c477980161de23d6c4f30d6d191e27484870c8d1eae0c382088df307ec0fe800b0df11e9e0e08222838f072c0e388ba8f3f331466683dd17511e7618980a88f2b043401147918c8a114a06cc1a101b11e3e28d82748f17067c5174789925e2dda324c64908a51e1e33380a88ef313d41e6476d8eda35145e683d71a911db63b683e307aa2f1a3b6cbc507ba350a3b5c61b0c32114a3b3c59701511cf6054835f057e1872398c1a708691cbe1cb813108691cae28b866c8e2f2e9c65983d7196919fe34486970ba9047633f811c8e2b2fac384cb7918720f546224707805a14b43b8436b97ea1c1c1b58bf68e0f0f541eb8bfa8dbf02c405788ac827b04f40a3806e87630ec436f8ece8e0b42fc65e4701834e2d2237cc509044515c627485711a051b9688d82748dc70de41bb892a8dc305c424046df9daa0f8c61546cd9d4e0bd469946c585f61872361cfd307a1) (ReplayFast.packedGroup 6 0x57e1b0832302be03ac2228b7482bf023419b407f80fe2eb42048bb480ff108c2058c4a80f301fc03c412f813a09da07ccc0f1ba608ac6be40f192320dec50140ef9a0613a2070c04916fa0c1414a407f876610242088c9a80f30ecc8678ca880930004024807913520cc44ed407980fe075c03c808d025e03bc024800101d2038435381d10662264c4d18ee3134903860e886af01c103a64e28331134101fe024800100c901e603c800116b201260eb8049000203e42b3807f011a3b7c077815f0ba203a428b822901e2276c4e089c902de26c2114c08d03ae3d6424d860e81e3000407c856700fe057c22281d7011a03c407480ef21462dd43ae83610e9a1e341c789cb136641f44e840f1938a40744d740e981f2057c2e885cf03ae01fc04680ef0092000407880e913b6277411489b1072a44747ac849f0f9226a42ff88da8453075c03f808d01de000407489c913b603c407c856702df0a1c3c9874f20fa273a074c04903ae01fc046800101f2057c2e885cf088a03bc76f857f0afa159c5ba816f01d22e22078c00101e2057e84b807f81f2159c03c8001128e1aa411486b100fe111423685cf127a24ec4a181d11866428c5ca83610eba183433e878d014e18ac49c85f902be16b44a0407f84520004024807900fe24f44a1893b089e387a114c0790002250c00080791292251c07c8567051a24d207cc1d7009208a4046825704b203bc3ab83d121260004114808d03ae03bc4e080f9137903c622280f0845301e400089470bae11146f8894282b3145c054412f841e4012074c60d0f222d4a070c9c51332276c4e58ee313a1018e07280e300dd0126000832300c60814070844508da05641218245066a03a4358901900020c8c031820501c2111423681590486091419a80e90d62075c0248ead034e1eba074c229025e2d8c07487cf16e908a64d489db13622774354861306ea0c1a078c0f113810566000807901c211b411440e180c6038412285d681c3018c10280490bae02fe2ad8b0b03fd018e0ac832300f200041ae844508da08a419a80e108da1114802800106d2265c4d889a913b6272435485b500c6243462e871f0e461d341a74063800240144cb846d139216d405f89db011a11140318567050e1e4c39c842b16760fac2b289d480c71ac412a80450cfe3ab486b80631c9d0da62228df106d10e3e00e85670a2e1f7c315436988da11143589005000226644e5803b187e244461990a306c21d647cc89d681c326844e08c3f1216139c09380e1102d08a6191822886bb425c0ac807f064601e40008229927a24ec4a18947089e37c20acc323204e08a419a8158869f1ce461d89ce82b30004802844508da04bc4d889971392270430b89ce825f04bc5ba90a306c20dd45a987591326268c0ac873b134d03c64e38ec101e108a603c8001126a25244a1837504510a362ff8a7f085908a622280f0843b1f844d64173821e0da2031c1d5034e018a0b7c9c5007627841ba87ca81f311241d640e98f6226a203cc22700f203a40b9816f045203e42ad81a703ff2f540eb805f086a088207cc07902e6089c074816f0452075c077800103fe0ca417d80f9026a0c7c7ac86830d160fdc7d48129018241e20ffc3a31add05ce0748079044e05cc88d81ff1b56410a0ffd05f018641e20b9c00102e60c8c10e844501d2173c2e882272236075c03c80ef034e039c06182611fae0534181822722360d5c31c85dd026a0e540ff853f092e12247b085cd0b0a1dac2f984c3001e0db47a4834f014e05ec497890c843f1ac4336421d83ae01e407780e9044e17740008da319ad07fe84783b3081210447d18ba881d301e40eb822701d207fc026821d168a3d620ffc0e9040a012403c822703fe087409a8731074d087611380791722087c146821c83ff01e45c880e902e60c2c1918079044e000403385d7088a0c0c0ff849d1c9d07fe1918be1135237c401d40e983ae01e40778001200a30442eb81ff21ae338c19487eb044e3edc6178b8d0e0a03a439a870883ff089c03c8c110bae11140eb80ef00020c8c0ff86850d1a1a5c3bc8303875a27020ffc173044e01e460883230bae11147db900503ae03bc000813503f607f44d589e7001a003c285850d034e0fec2ea8ead21ae060c10486b11e92132c1ae83610ee21f2c5bb8cc7060505ce113833682df3e7c5be85a080f3075c1138081010e05bc0b9807882df05bc358822703fe14b42ea41ff844e3e741ac416f810e02040eb822700f205bc0b9c1af223617ac82180c5041a160a0b7c155044e01e487581e3010e02040ff813502de410c0628435013a141c3d984f302e6041c86b831c82df052c0ff813503ae02040438079044e43ac3618b1102aa078c83085090a26175c07190f1071e141c0b783ff0a4a3a5a0ffc0790282089c87580870102088c10e85132086083421a40798002055403c839506522c5203cc14103fe0204749822722360d5c57e9105200a021c0eb80010fee1fac19483d300f2038c03786c7185d1fde0a0822703fe0d5c31c80870102075c18f83190cb6038c03787b3020e0b2a0ffc0870102089c00081550bae08b407181e11f6e07fc33f90d70a16338c1948c2f0d8e1ada3f5c9af1b1226521fcc09f07f11fa61a484908ef33edc0fd87791c9d0f4e8828b6b1c360f4c70e47e386f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4a0d6c2050381067e01490d882df0e5c245415f86ee2a1a09bc2ef05e234f2097cd731c860a2c64d40ef99fa348c1458c62817f0004008816e80fb003430a40498b9e17440db401f863a0c6c09b4001825e069c000839516fa10d4075846d017e007c0cf804921ae3ab483b8321040a07fc1e885090a2614540e1860b20f203040d38f8104c203ac222807d070209dc1a7829480fb0d841c681ad150603bc263832302be2f84114807d0be5057e232878902be288c1f68a28835f132424784c6825f000405f801f21ae055483b40fd8cb20e3205fc01f033e00041ca8049017e03ac0d38b7d08da446c07285090a7a14fc2a08295053207fc07f9079086a0c84060868b04ee0e040ce824281cb14ec2c240bf833e000402480bf0b9e174407180e52236160c07e81af06aa150414a81098cb204ba07ec19f017e0d5c00080e501c6160c2368135072a141c04385cf088a4414024902d2086401413285211ffa042407e853d0a820fe40aa84a709962d3c0c18c2f05d600ec31081f909f2082e03b895883f31d643a8833312aa254459c8956817f007c75a80010cb6067c1ca80bf0641057e51886a306b9020e14a829104ed007e000839503ce04d40418049033e11b41a990d71d5a007c0af82c106b60b0c816907909da07e40208b050ad2029c34d9079051a0c8c0eb8fd50eae069c2228243146e03fc105836107d609842898f6d075a393c4938a3109be0d761e68a2313d6249c8638ee518b90d6e031816d0a01057e0af907901820d74100800f0596146c1ad435d8a160d6e1fd834e82bf04d41ca808700c6041c82e8200803f012414883531d5a435c041846d000204d40cf839500920a540af80ff06b6144c285851b04ce07ac0d3907903fe3db47a48c11001e03cc080810b0f323d84264801f17be1c6438a876d153a060a1a9c083033e00041ca80490b9e174488d863906ba15042c2836d1fda003c16587e906a50d761488135072a057e0eb829506b641e47b2815e86b7079c07180630a0e02742798de08107067c0f38083003600041608107001e1cbc2eb804901d62a6c88d9064860f0c1c654903b19410c1e1838e3b08463992183c41d082e390a148c295068a0a620cfc001066a02340eb813502ae12d40cf80e680a70c947ca400180a600043e141ad851e28f2029c02d00a62df40248f97000241e4800819f8182030c094414f870609da029c14f00a61ac42ea85b70002067c5be90792002098424f8c2e833f000402986b1009217542db8f970bae3ab433f901901c6067c1c187550d6e02043638ff7052a3f04617419f9fde43b414c40e1820e01ba029c0e10092067c07581ad0ba2014c3ab853f1ec20a6414a8ffd0b0a00348028e9506d9014e01680e1033e00040298541051b2df47d29000833f00b40cf42878a4e2cba0cfc0e1029f441454d80538002012414a8cbf096e30ba017cd3519663ac473e8dfb1bba3acc754802f01ea163c298805281c301240a78001033e069c75680e105320a1c1ad40e1833e03ac2228049029e40b4000836101c21d5c59a802d21fa2ecc1d2428796fa41e4148900081c3067c01680e0849323ec1bd8978833f053c1c9819f03c200f42eb80e301021c1a0cfc049029e0e4c2eb865901c61ada0a7c001009200b40a780eb08da067c7e08249052e03fc6174249833e053c0758445000200b41b0838d16c62cd487e8074833f053c07584450002012414c804d06c201d20afc0c104ed053e00080490bae3f4c33f8f9701c6053c82385090a163f8c802815f052e1afc13b415f8f5a0e320a7c445005a0a6414a836101fe01d41168fe30a1243c46174075805a2dd403a40e196fa3f4c0008049052a03fc617849f200103564f9803b07be2472000c3370092000435880e10baa03541c18fc881c300040aa824b048a06b45be9005050d03560248001066e1ac433f90d70baa40640f5815504921d5c83c826100f101d64b1898d12b2262c0cf8968800301240eb8155029a41e474d8f65034e0304000870105320a5c3ab80ff041203bc323877e8003055483c80c303ae3d9474d815f066e0384000824b0eae0c1c1e58e4f1462286c51789270c2607242d14001866e03841c682270092055407590790186069c0d681d71eca3a6c0a6815f0002171406a8295004e03fc1a28647051a3afc2e88fd70f920c1c37e8ae700a201d436486ed029e25142098425082236b20a7ce9904fe053c2078f24851b05340aa8027044e0c8c12a83d1044a142428a860b060e2f8437e8ae315ce13dc14640e1866e01240aa90790186075c74d815f07020a9c070824b0eae0f2c72740e1809241e406081a7035a03ac0eb8f65052a038413b8513044a09542e881d0869f1d5c03c430793fa28142238306851b28c44fe8a2f0bfe0a32183ca0513e6279430b8a0a854f1e2c518428d9462249c26f844a82bf0cdc0af86b10bce075c0aa907b02863d940d680c1050e092c3ab85d51ee601e2143c04920f603040eb86b105320a541c1830504ee07442ea4249852a0954115cfbb002a3d420afc15f066e012414c82970492092c0fa81f7034e3f4c7568f6101fe08ac121c0ef041108a6497803b22621d64381873b045108ae0af8155029a1c02114c229196e28245088b3b13d108a648a82a71235074628d8599056202a20b7c4c10c91) (q (ReplayFast.packedGroup 6 0x3540dd838d0a2e02a40e2828f09620cf4158851b08e2110c1fe80910bbe0d84222802f03de1eec211871683df2dd423941c5882a0ac20ddc28f22063f9c0008011034b1cf41af40d5860e012c128819f02060a3c8818fe70afa15fc2e7800100222eec0ab81c501aa338c88e842f0f7103561e083610afa15fc2e785d1088a159c0008011034a0e34258864f0a2e0f2425b8565085e177c23b8f7f099630bc02988d101aa13ec09681830eba0bb439b83b707cd069600080110f220d7c34585f1096d051e0a382ed05aa349a0a3c1471a81040e18385d10b9e067c025857f0afa440c24a858d1ece000400885d10b9e3f9c0818325052e295c2b8414785a63a0a081c1ef0b6e130a025c19f0c7206ec101804b07062b847fc83ae8097080c80181bb06c20c1c31c819f088a407c1c6804b034a09e408182911ff1040e0168103086a236c5ba85fc80970e4c0a385590cb204f421b804a8407080c2a085fb075f00b47ee4203860e16347b391030376446c0cf85cf0ba2080c1c1829504ee295c00d84911ff209960168c2e84070c1c0dd8361088a000410181a512de424c83685a0840706ec183838d2206173c2e887c91fce18e42ac90fb0792005c21786470a923e1a0ddc19f0376400c14c40759ff201d20ddc3072236067c2e7858d1ece06ec3be8557014e0a647f69107052d06ee0cf8203037617ea101c3072206173c2e887c90b1a3d9c31c911b033e0ac414c8fed052e003400782771f12121439f41bb8a820a620cfc19f024e067c0e98175060e173c2e88fe722063f7c7ac81bb0066080c01682648407074c7ac85d10b9e3f7c0dd85b31fce440c2c680331ece00042bf825104062bd400684710886139c2e084b9161109967058e231a26386c84980f50a6611420cfcfdd033e1f1c0d28251005a3fe42368b58833f3f7418385d122060ebc1c883890c820db4132806501d20f4c7fc854104060d1400590fb07ee126424380938c6a423c31986c31c8a373464d8d171bd638f41768093033d099618383af07220e242e780a706c23f742228001002209947fc834507da3e4c2a082030ed6002c2c590fb215a0fdc2f984710932121c64e8c8f193632a46518cab084e18cc2a981db0a660f5c1e34265860e173c2c68f6722063f9c2e88001005a23442bf82510406003c3148fad0b8209921d7c3070b1a3d9c8818fe71fba173c2e8800100220ebc0328ff919c6155c1e985410406002c00790fb0922130c2e0852487a706941288935207a0f4a1d7c58d1ece0ebc2e0807887730f5c63543b787720edc30287850db6000c08d80ad01ea03dc65746c388461a5e64e83d71749125634b87c8864b125433540d581aa0c941988a1e8c971ac43254069826201a2195c76b19c5014e029832a8abb02642ae432b865600ea35fc45908ba2322195c32b13dd130e0f784c28d2f126432546958202124233fc7150e3210942118c348cfb1b8c3e9466d8dbe2f9a325c00100221caa324c5171efd18d6847862b980a108c5d246218002187669585d48c3710cc0374617875a27721a3c3ad12850a166918d0f050a318a078c34701e118561d688c88c1f026c1fe460b88ba116445d40a38372028a2f9c0af016241b445745eb8c820e220cfc0f7033d179e83689428b97181c30484528207040c70d45b784d2114a2dac5bd002516b603b8953066225da030c061223916864c5833112b1166645c8e0f1175164e3858d8686530ca449b45778aee277a2bacba5001230322b2c661082a12da29dc4750d0d149e00084708a4b110c23840338ab200ca236c54f07da0e2222bcf5708ae11b471a451981724092280c3ef09d113e622084f7819e417a27acfc71c3d13b61b68452899302c405788a6898f22dc230897289871ddc22944c18ab61d2225bc0a909ea187225ac2d51ad9122e3668d9288db0bac6b8446581c20b2a22bcf571c3110664c5846b117d04162748105094d0d1e1ba837312550cfe3d2833f08323be420e8cca861b0c341a3806e835306c40d4444f8316061c037444b82e60ada224c1e70a3d111e34887b887670ecc67e41039d1635ba070c10301c110d65ba89588857285c237416782ce138c7ae4417927627142ba89c28817423414a4405875a27f2201cd211cee0b8470943ff97720b2c1a8829687f30f4c6b78d1305ea389215bc03b056e254c2ba89fe856f15e415b42ef9a2638941708e0a85bb0bbc16e43f787ee326c28c8e3e87ef0fdc20f842119510fde738842319490fb66b383450a9d0b7616e8e0c87d7164c3b343df95ae35821a9c27906a50f4e34a8cfd079b0bac69243b385e6360a0eac1d51fa90e963ed8d7084bb347417a8e6682e705cc12e435b86b617021d1c3a507660e8c65443b3883a100c64f43a5994239542088e648747101472e439794fa108c5a6432d89b624aa118c2311c8239dc690832d1c250e3e5038d6686d320ec7e7867086bb186c83042318462371c6e68d0b065a37621add04901fd0d5e018803518d10d562378443158241fc52b43538b82359a18dc635126615e4480411f917a25f445e8457023d0a367518ea507aa3a82136c21909dd0996057879f076506a60d4818e84c30794136424386ee172a114c1351e91001e16d800683f3007429241c1838224220e1c3710f9d07061b8864a837706ec3db4013a182) (ReplayFast.packedGroup 6 0x7846b385de83ff031c0718063004a13cc06a86b6838744a40e18efd0a623bea0e1c5290a563bfa082c1c3020906061b88373121503ae24585a4818743ec1e5835e80c703ac0dc857100c6007406180c1025240040718180820b14cc10e40eb81d641e4046808700c6007404087b30282052c2b8802503ae0a6487690470a1a07fc1ca850708ca0c74341868b0cd604120ffd079011a018c0758299208e1424884850d03ae03b414b8001010e007404087b302823f8c163842b060a0d520dace41034f329c0b6c4231ce903ae0009079011a161c0438063003a02043d9857103f6153c0a4819f03823a92031c0c701d605b40a0839500c60606012830682db031c012816d01c60c1a0b6c0c7011a03ac2b880250d6e2c740168396829305245af40eb834e06cc07581e1011a021c0408571004a075c00090471f3a142c286828f161611bc363883b047e08bc1324149882e19d42bb40eb834e02340008587161611140d3808d036a06cc0d88361004a03ac0b6850707120a54560807881d707941408f971ace179a073c0e7199a33dc20f8cf081cf039c77d84211e81039e21284231ded031e0eb800101ce03aa062c54721e100960eb8571004a03140469105010e020409384970d3a172414087f30fde12dc0a487fb0fce0c9c3f640c5824e17c424b8af4804b17cc87885110a1614243ab8001011a441404380810ae212740eb802501da2c2c32e80c1018a031c7b681ff025208b424482af0bde1a1c0418564804b17cc3ab8025052a038c87885110a12021c04081d7000205043d985fb221211bc56083b708d900962f980e321e214442848757000202348828087010215c43d985fb221211bc1b48221004a08b415b8d67127e250449c88f7128606044a345fb8282444c28345f383ae15c45be85f1893e055a2efc2810fc916de297852b0a5237022d8c7d11b0214a46bf45a59242136c50a42e785ce27522ceccf11e82104478e457182aa03ac0aa85708acb2d7c5cb85648ae715cc3a9457183ae0004073cb7f01cd0ade15b8def1269159678a8f0b1a921e5c6d4416d82da1f022b0c1b9021a09422afc19512b10b867698e8105c234fa103c8d9040e22ea2a9cbef0a1e10945f84549987230c42088ba885af0b5c688453386ee1bea16ecd1505ba35c21c9c3930c51149657589a889f72bac46a420d841a1e52277ccf1176208e464341bd974a08cc64740bb817606f206cc0d91dd1137645784d9116502ee05d84cd1421116e344845b12090fd61fa892f1262134c4964237846e23b426988f48917136426f891c88b7136c4c640d781ae398211bc4d9099a23ba085c10b18aa08dc5f240058d960012157c45b055d0fd626d83f48477139c11d42838d02122a003c283000d13461b889ba855b165415641e783ce1952261c011000221aa25bc01100021fe20e8c59503a112862788e4e89171a343f44463930a13444c542e789aa2432172ce170b810ab61568dbe85c70b8c22f846111950b8e464846313b104de09b82e305ca1aec68042e585ce0b946844137891604dc6cc82f319fd0b8e17482e305d635020a3c03b028e3e9a1fac4df07e912563008e5e87cb016c1f2443f9156136c46a42d3887e019c169448d97720642242cbbd1a420f7468c43d391e20f4a06bcc0f01ae3292108c21109dd0b5616a833688e32a8428a8aa880b306240c2805888db0c142214349861e0d24054439387260b12228ce53221a3052203c6130b490f561ea8c188797432c06680d107950fd626a8a3480d301a401143e798220c2c0b943d99322262c26e890287a72394231845f11c50f267bb84a6878f0f644a643b790762b0433842af855e117c51243af85b20b746b6436393ee0d9c48c435f8d82095216ac76b03dd0b4e21e843b019e157a107c20f04a90a7e2738560831f06cc0d5818e850f35e47318239181509a66be8e6f0472303a103c207119d094606585b08477049c2b0421586c6248a101c6f70d5907be6ea8336838b1e8430d41bd817628520d2c0ad01b5067e03b8b58824713ac7ef410b846a08ec6db4103a0da2562080cbc1206e3b9c1ee8efc81ab0a1c58e404b9d5a3fba017c02f1fba095c02540918be641b40484093a1ae338a048c8c9015a243200cc1cf0031012e86b8ce3005900ce0e98fe7032100be0178127005e074c0cf83070b9e00047f3858d22063d647b38fd50322121c019849908e2110c52b80911fb900be18385cf033e024c1ca802f1ff204042e8849100020044025857f19c61dac134868b0b3a18641ff848d027a126c86a8a36812700bc0cf8307009615f42bf85cf0ba200040088093091a0a5c24d84a1041203541c685170cd103560008011072606f486a8f070349024e017819f009609440fa857d0afe048c24d85b50412166c7f48a5701421b841fe402f833e0c1c025825103ea15fc2e7800100221634081828f01aa00bc7fc8ce3042a1ee43b581c50126129c203810b07ea008a049c1c5005e0c1c0258ce304a2067c081828f0c1a03541b084450ace121c7ee809320da249c4fe829f145d071624c83f68377239c19888d2805f040c18385d10b9e067c025857f0afa094406a81bb071a00040088517220602a40e2828f056211dc01780918126014a017c3070ba2173c881804b000200440818567033e15fc2be82510b1a))) (q (ReplayFast.packedGroup 6 0x4622f7c437095117ae01282808bd314f42e8836d0b0915a61458b06813f10cc296409b8136027a0f8c1f108c90c3e1878be283a3142c28d81d10ad1014662c8dbb00a23c422bbc1cd2109084601280110116021410840e181c2008a291c05f0a450d060ad834083930724173421d8aba3f6208ec11d043905b611f87a102d9035606a857680b3035402c409f81aa027a2aec0d50ab9105606a8414861b035418641e581aa0792031c0d500c5030606a80c0869303541a441c581aa07122f3c0d50d29119606a846481c30354070444f81aa113a1f5c0d507d5074606a81d08ba703543c3413d81aa04f2296c0d50d6d148e06a87a680bf035402f413f81aa04fa258c0d5096112a606a84a88927035424942cd81aa0b32248c0d5092111de06a8476844b0354112413b81aa04ea1b6c0d506d90afe06a82be83d703540f5446b81aa3bba054c0d5015101be06a806e87ff11ac836435981aa1ac431f836c863303542ae8276814b0354123822d0596124429680a485b70b6407d82f31a522efc1f18d2e85b30b6416d8d24855f148c15742c181d63b62108c0d503a61a7a009c2110025056606a86b102b21752118c00f0582007a00ec0d50afa000400886b103d600720bdc54f02f60c620d3c1a71c8208c424b8e6e846335fc0d38e411cea10941ff41bd9476393a0b6c2810885041e0b6835902da03140b682271f3a05b40a581bd0ba605b401e8227046208042868107077b03540128151077911b652b846c8ba7089c876816c8463089c0b680250462389470d8d131c16174c75b84a08bbf0fdc2e4c0d500f20714183423383a607e20dec15502db06f465381bd0b92089c6088fc102da3f120dec5c9044e30447e08fc50466375c21181bc8b932e94608822718263f042118c04855b41242e082ac89f316ec82484f88b8f43c428491088967009425945c38fba1b921bbc025118906060c089a106ee2462295c0d50a55169e042815680c316ec0308ee08b4b021404585e88b27089c5648c1085030a0423c40058a720bd400240d5965e29d406a84251655035624b80d48b23021404580228aef17442e787c88ae7072453c45718496171a2b2c4db05cd0076325857f082a00722b0c017001e023a2a4c3f1083a10941b4854908f62fe22a4c4971e590fc61ff8757191107ce29a874b0e8a1bd43c083f103e50ffe1ff8549093a33e43bd8561091233b22b0c6f10eea0bd42f087a9092e33c22a4c1e920e50da672d84090822333424b836887ff127c6394005806a0f1487c80050de50fc62d38e3686d3396c208840d19e10c3e72d8409081a0c3c77b87571b6d0c3e72d84110812125c666429f853e01120dfc1bf06d10aae348830e84570aac11543af81960fc2141c68f0505041e08383fe864b0d841d740618ab2018200ec01d064914de01288b48a670bb47f8452b8aba09ca294c2990209149e756800100221ac433486070ad1148e00088dc8a23132417380ad116910ae215895f06e6241210bcd8508a6085c16445078e060a82279c6a90d5e28ba233c46721de148a0a7c299029e0a52276c4810b211346217823e85a30b4407d432d865a137c26c8926865b0cb451844bf8a2a0004008876b218a029c16541459cee32ac7298d83182a09f40a241b7836e0b9a18cc19705cd04e609c8318896f35f4652828b1ce10de610b832a86cb13441bc89ad06ca27ea1bcc64f06f22d4a1b4c09906d110f626684d3131910ee0e98698855b10ec156843c894b3f042a08a9b08c50c3e341830f072512362f0860289171aa419986fe888f1d5c12040a38146111c18f446f8a7a160208dc0f70db2046a231c5871ffa00ba0f6c0251d6d05162978239160e0f740a240518a5e08e41ee805103d911261258fec81f73a7c07d8cb080073dac001409f813e1ada215c37b06ea23e21d9c68303dd0e961d285f507650bf663d82fc884340fc4c0429f853e12941c38eae882f1a0c46b44158cca197c20a84ec88032cfc7f74241849609021f6c5350b250e5e24681968567100415943958a7e3ff21b8c7cd03210da67ec82ad01510d8e46089a100e624d21aec4df09b627721aac02508f10d4631c901e85cf0b9c48643058ae60bf2173c2e706090c9e10282a0860b0eb44888331120d04762f180f502390b9e486845f08c2243c00088a8858f0b1c3558bc2858f2624352898a856f359c1f686770589036e7af80da850300046a64265802a0034047c025011d0906120824d005d09260188d8683db00ac0f6423f8a4e11ba116c00f002e023a069c05701a508767098bff047235b210ac1b30ac100266288009176107fe63c8ba50472329a0f2ca170b861e720f0cbb119e20f7466941d79c960f7473541d59b6e0f746d341b789b60b9a0b3c6850d1a19aa085c31906ba41da076c36306e6085203fc07f0a91038e231890280eb10c404f8075036d031e12483ce8183191412c409d82e23f3a046c5371b49021e33485eb0cdd020608586c480eb12fc1fe4063813a0d443c78464804b018c0938167004a01d466d9063018101d600080c7011a161c0a0806301da02040eb8127010e07e41b081d5047615c422280e303c213cc22481e3050201d20f0c58300de00b458a40ed80c6049c01281d702ce0784585865d01da3ad452a80c181823a420f0c0c7011a00042c381ff03ca) (q (ReplayFast.packedGroup 6 0x30c7eb80d301ae23740518d531b623cbc7988f27148a3c0c47588e301ee17840f983c308f9034e24f8489092e12747b1800b001a030c00080110c92111c00088dd0d0e0e8c2aa80ff1e320a541ae82e681872cfc00080110c92111c00e857f0afa16ec06980f302162bd408684f5018617342b78060821b000400883230245042e1fa84ed036643ec22040f3846e2be4070c4dd09b6137c47a40d38002035c05188f311ea235452285ff19ea10747a240a3a0121d9439280a3148a1164473842d11d1028e25b80a308b2234a051cd531b623cc43cb8f26803b00748828306803b05040a8814b010a022c07984450096091c127824d00d615fc00080110ace04341958ff9021600747bd80a30136034c070401d9ff2096c2ae826104de285c00e838b026e08cc4d089a5133e268c4d6834305cd007600f838900390436126824f048e012c2e885cf01e6022c042814b028204740a8800100220ac428d8477057e04346b3855d041904762bf857d000200442b380a90f220c7c28b84b107160d942a781370466051c03281c9080e2e4a086c0f3220a093c0328fdc81e705040a8814b010a022c13c85cf0ba244140258247049a15fc2be822700020044086812502420a542ae8fe9004603cc0968b4f023a0af2086c14102a2052c042808b0002004428d8477057e0a542ae8023021a06cc2d28f6704ed049612685d10afe15f4000801108a6074414a4121a20a091c127824d0afe15f402a8619052a3fa461740d38866034a08fc2bf08a5047617483cc82174414123844704f2359c17280788097126402540cb918226a44c981cf0a32346a060c1ad0441005e18a85630446005c1664059817215da01bc059006e35ca02cc03906ad007e273801f009712741fb404585ba0c9416b8cfc803f08ec273801e803b059c20b801c803f007c02580630089007e00f8025023a11d47a980419cca39842128ca0803f19bc00f8059030a009400881210275007e3378189030a0e14022804b1fe6042c00f8041217614242868b0315c241dc11240418196160c060401f8cde0e147f9810b0096011400f80410279007e0c48185003e42ec08f81250181007e284850d16062b8400f8224827b0114025810b0cde3fcc08f8025002213aa092c1e7003d048606584ea823f06240c28059157e030208ec0250022011432487690f69042e022804b09ce19bc03181850242049415d813c80c7074c0c88af5036608447f3404b80c604741c28387023e283c02580251ea6042a031c04b004a11e4012804b023a0e1c1c28063027e042e08e838500c6053402282270c9e05d41678f77021504fe171838f1ea5047e01284790097012c2738ff28097047402280250022012c27387688097174c32487b4803b0074025411d829a018c14c854f0646065c265849481870554061410b82e635e47088d1d0fa22bb2031c0630d620a7c022824b0baa1da42dd84e519ba01e2031c02508f200943ab83d31c76399420f84e71cc10116022814d008a08ec5a280630a9e19bc265819f168a115c2924063808a06340c285cc808b011403186b10b0d018e273823b008a17740a48eaf0cd22bd46b381d30439017e7fe81ee808b3abc022814904760e1434186850cce017c3588d67167a074c0c881b300c6112a02fc1fb03fa0034007850b0a1a09d41658f8b050a306c08b87bf03de074c15983a6808b08ec085804503f607f4006850b00be13941e4405f8476042c0fd800f1d5e0e140fe850d0596003428582750a12002c022805f004a2bd43b48ff30baa0c84235883b1ea611d43d2410b823a042c02f81491d5e0e1411d802503a604d410e8493054604fc50b85d5023e14ea08ecd670291042e0a48eaf070a08ec083810b1682359a085c14900be041c0c58eaf070a08ec0df811d0d160c4c18b803b009a042c13e813f8552113c334411d84763abc1c2814900be041c0df818b0c9e05d42e980a91ace2bd42d8869301de18f413a831d027e009c08e41bf862a12440548d6700361e8a0c5c17306160fe202fc05f0d1a05247578361047600943b484cb031613940c38523020e06fc22289751ed216620dfc1070abe100c0b98d670b2a0ada02fc1491d5e08ec02f86630c7a0dc40df8d67008a0fda0dfc68b069a06fc15a437182923abc11d86f91ace074c1b8405f804a08ec75783850962175433480a90996062c27281870916158c02f822289170d8408389750abe05cc201c04503f607f4006850b07930ff403c41499d5e0e141b0823b004a067c1e488cd11860e6c0a4871b05723ddc3898b0d1f1e231a1e4ceaf070a0d8411d848b1372276c0e686a9073e052438d82b91eee1c4c5868f8f13a9052611d85f109ce3abc1c2819f07920cdc7f9813502e60c842ee83a70806362c0a4448b9d5e0d84818871b0e2608ec0cf85f1070a139c7f984a7008a05cc15c8f77161a17cc24585bf138917ce5ee8938891708ec75783850be2067c27383c9066e073c253804502e60c2c08385670b7e184424544a784763abc1c285f1033e139c1e484a71eee16fc1d6817303de363422283a7017a41221e4c3f905de01141e445f19d5e0d8411d8025118226a481887230ec226a423090a2892b0e9429242cf9af2347424a8e6684fb0b3c6f7862304fa414a0afca3111c6249c4e086a3048606840af411985d2) (ReplayFast.packedGroup 6 0x6fe22283d31dc223720dbc3750075046e306811a821b19f43b840f981fe166c0e240ef888a0022062c49f21e2150c24b866f018a1d5c68a819702aa062409b81170581031624b910500bb3b6c76b84251985016602e8058805700ac2448306805700ac733849d09320cfa015c0c50056025c6bc8307093e34741e28227050e0e5466b402b8056025e3ab8306805735e41838539018a302c01586f10eea1bcc36d86eb0e8a397c2f085f9093e125c68e825d012e3982062c15501de4414077849d1cce03146bc85390296347470f82ed1cc60bfc31186f10eea12342448e5e818b0314077ce3b076a0c1a070c0ad015e0b9a06bc01f1dd50356289850b0359028e7da836c80bf14fc1df90f11ec21d5c006805f06aa000400e85d1093a125c24480d3014605ec1fc85751fb2359c1b140a38b9e174400e8299052a028c7fe87c481a70db40d640a39d2a17da02fc3550146035402f40cf853205ea02fc01d000214fc3ab8f6121e20efc02f82990a9e05ec1d2848f06c615d202fc53f035a17441b68f61001e0a0c00e853f035a155c02f40a38a7e3d8400590fb0bd614fc0d68025222a028c29f8f61001a06b428983fd003e1d5c8788479047e04843388443029e09cc0598d67036e033c4a38511116a250c077893a819f125c07c40a386b211e2004c2af0146125c24f8489093a009c2dd9049088206cc06780d70902175c0d984c50d16380c86a81ab032200040138567220a3d8c00e905f001e08a43a080d300120744070810d08b20f6c1038dde821b239c47488e31de622b2070c07308c211ca06bc027014616ec2208ee10c1e144c28581ad0bae028a069c32d08ba0382051c02507a502562c68442809f0c342324035887a04344c340319e1a3cf41ee8c52804f125c002c1cf093e1224002849d0062009c79f8f3d006a171c62940358eae36d411c87571b6a33bc6ab800382f20bd400183c4804f00c424480050eae127424f81cf017a171c5f8802701a600d46838be91b8235942f081db009e02546d7847b083636ca04ac0f70756025435e854c806b127c3ab8005093a00c42e38489039e02f45f880d3004e06fc0e7849f000a1d5c24e841b081e072423d8f231e4a08e405140318912001424e8cf31e8a3cec24f81cf1ab603dc1d587571b7200c40ec80bd0b8e378c5f78c57009e0f14375874503ba1acc3878e09012a12bc5608f1e800b171c24b848903ce001401a840d084a336423d8ce0806b33ac793841108f63c6a002c49d0eae073c24f81e7000a0f042a4840d084a07bc0f98035190611ec6424035806a035a0f9cce908f6337a0f7cc6f08f631b201ac50f04720f445d7842f1759001624e87570782073c2a485b7093e009c24b81e703de104401a81f3041a0014626847b189100162f0828b0bb607641d58497093e08e42b486eb017a2bfc2cf86e90aa215ac0028d0c841b07cc52282f508f6353a0f9cdb108f636b20f7c5b718e233d42778c8701ee447a0f3c1cf004a415c1e941d18c16131a0e7c53f0ab206b20e4c49d1e6e3cbc244849f1e56035c6aa41bf98a62f3c62f80d718ad06f617582d0835b161400e8580831b0d7c12c418b9efe082431f8ac08313062c24e81888317125c0a387570c8612240c587971b2a31f42128d96831732ec76284251d85062624b8ec91982109476641478312051c24b8d34828f051c69d418998ce34e42128d3a830b009400885090a260de20b3c46f003a40f20a4c01d0bd1051e2118c66827f1d5c0de413d9f820a5209dc01d0f6a27c4293412f803a175a092caeb12b1048e6df84a88243007412a411fa03e14f43588504823b10c411f411b839a2a3206dc0db1a35043626c898281e7110c33884f681df1a9c233405980ae110a02ac9eb00b2238a01cc39102f500de1c68291072100d679084d11e61007600e805507ed007602a849b003a345c02a8241003a04bc1138055090e126401b801d048200d40468d870de61b6c3758745006a391408d8e3c803b00dc11380550482126c079803901de3a2c00e810d09a21ef421183b9173d043602a849b007204b2085c4bb095100e601b8227003a01541208487093203cc01c808d02161bac37986f10e8a1b6c39683bb047e043421784510236392c1eb8c0c82370bd42f0847f15fe3dc42578a7a821b00e408682f5023a102408d8e6c823b046c72b410d9fea39e2085c33b078a1a4a01bc0f300aa090424c808d090e126c00e80371ae6360467e8d831af603dc5ab8d7309a208fc3ec8d75084e0eec29987291ade1ad412283de81e7015418340d7806a035a069cc8b18ea33ec01380d719dd028e6d780d71aa1015606980a30b9e174424f801d088e009c24e857f0afa089c02a8d2501de33f407984251a4503ce29c8d870de21dd400080110b8a31d432883ed05be162c08f8c6480ab034c05185cf0ba212747b1800f093e007422380270912015465584251cf1015611380f31af603dc2f080551916194429884a318fe042c56787a909aa3d6c3c0410b85da104c63e83930692124202ac1791b0219442988acf07f205cc122839305560152079c0d71946109473640d7878a1bcc36d86eb0e8a0bd457f870f09ae3dc2069c4470912125c24e84b7093e030e7398d1f1afa1e5c73440a38002004424e84970c923d8c006800b093e007422380270912)))) (q (q (ReplayFast.packedGroup 6 0x7412b416782d214b208dc53902350596082816506c9053e6bb82391811053650b82728253379473a410986d22f8a07dc40b072103ce00d812a818711341354063824e018a060c0c119661c5c5d383e11972134461740c19c36108c65f8e7f09a21eea052cc5b084a125c62a408384f2125c3ab80270912127424f805f0002004414a8ead014a00fc878850b0182094c02d81510ce60504560823f05021574109808308850306878850b007e1d5c14a8001045a01f41de82810a420422052c04d04b200d4061408785c20b6407d82f31a51005e3d0860f0951003e00786b10bb216e40d6853f060e003e0258017001e017c01781510d62050406a801f014a021c2e4823e814b0074252800100be00bc03e80d5014a053a007c01701aa173c00e80f9033a0cdc09a8153001e0a5418c80a5942e08fa007c0d5003a3fb42b8800f0251005e0db80f90ab6059c02f801d0b9e18e406080a5002e170c3ee8fb8802f0d1400b40a5803a3ff42a0801f0b9e1ac40008d6709820c5405385e7014a0fe461b8363174903060db80f9003a3ff42a0855b02ce017c06a801f0b9e11143588001037a30dc64d823f029a03cc6b3883b0181053600f866b029a3262079c7cd01e610cc217852d0d2d005e00b85d3031506de00e8ffd0a820a542ad816700be173c11f818b01e6138456040f3817a03ca002c00517a505ee0938e8e82bf049c7ef415b875a27aa0a6c1c10c820412099c12703a604cc2d9808b03f1049603f812d03061f5c17983e909f601cc0924149847e175a04cc0990142110a08fc32d1402057a069c1b3216d032e1fa867a818300ec1b180ca811b02341ea8c1c811b0f5c1f18e8c8107020c10a4045853202340228401093a0302022d1170a9e445c1918001029a0114066c03b118226a426789a08183056c29e86b10182197c06940c18182033414c817a819b1ac429e866101a5030606085cf019a1a2c0a440cd800200440f580cd07ed0306224800b0d620004008801d0a7a196c59f821b023e07ac06085ed05a9056e00e8350823714d481140b19fd602c4836411387e233da088c4df0bc901ee2698656806b01ec00f8034816f00940e8403580f60a2401a407b88b606dc2658203004a01ec05b88bb0d6243cc31f87f30f563dfc00c85a1015217e408d40b792ea077203dc1b70396080c01281e306c20e0c4b4815b12b222ec05681c70c7e1fcc26580190b421aa41ce817f0e3e044c088878d00f61ac43d58f7f015217e4304860d0c4e159c293407b91761fd43f8898912ea438417e80b5016e088403d41e3836e132c01288bb003219bc2d085f90841072e47f81b789961bdc012863f036e1ac47bf860901a618720dbc4db11f6136c48084cb0dee009445380190c7e0c6c0db85f90c4906de3378f7f06c20ffc48041ab824e16ca0cdc183025a30bc08b830e81bb1d3c36984ab0346066c06e419989be2f441bd86d4832718ec5604045808a06641d241859fa2338a091c0511e8503e61aa80cf82aa017c00e80cf088a0c8c0c2862b1825033e04680d5019e03e43e6812300be033c07c85cf06223d9c0d581ee82470aa425440f9a22e359a067d1171ace023406a87cd0245023688b815506460d5402f801d01f2033c2a7808d0b8a11140c28bd71826301460a8c0305e22a4432986ef0ee616a4204858f181217045f940cfa22e053424c80ce81f303e441d823e830b0004181861500e60d1a07cc3550b9e0c4402f83f702a603e20bdc14d02f5005e341801682bb007427c41338266169a00dc01b0461055e19a81848257078c10b41298a1212fa071c3e70099036602f8bfc819b14f420a407587d601d2058c02501620abc265844507a6033431f85bb13f23dfc1f780110b960d642eb40cd88c2136422c88e88193442405e802e81631164230845f099a23840008a2a8157038446680b1116100664c580c9128e04ac05583d91322240c066898f000222fc11480191642068430f875a819b02ac4c8812b120603244a3837f0b110326066898f08be04ac48180ab132203244b580cd131e18dc1b781cb036d03360958903019225ac0ad80ab13220dbc35080011dd222fa064c0c9129a02ac4c8812b1206009445f80b92051032605589910d4204ac48187fb04c608941bd8001117e20ec815897f035606e406680c908aa1f8c191812902ae01ac06c40ab8256240c055898f02ba088c4a38383004a10641198b0101c6064c0ca4233815600944c788bf02560f1c48142238256240c26d80ab058e263c09589030396088c3b284fc84471c94592415d92d604ac481815b06ce088c05582c702563ba448140ab8256240c00088bf0d5e08cc05586af000222fc09589030c820e0c10f803b09c20dcc4c2815d1dd108ce4b583670a3902ae0958903128e08cc00088bf08c2251c095890309b602ac0e58237215e037211bc12b120606847c2423386fa00ea095c12b044506de26c8fcc8257007c4c881b7025508a61148461117d08a6000845f131d08964c88903004a263c12f88be8447009445f422188d20c1210ec6c70a59010602f8009892e0024020420d8eae076a103c38b003e0e220f9c01d0f6907be07c83f683cf08fc157802a83bb11e401540f9860e03e403c41bd89fe06f425a8d8283b7007412c41d982420eca0e7c3610a51072608283910189) (q (ReplayFast.packedGroup 6 0x14348768025045a05540a582c9005a0bba044c03d04021434876808f00ae054401280c3153605040aa814b0966026c01682fb0272338c11781f1082e10ac044409b9f8200940618a9b09e1023619b90d70641022e000808480f702ac19984c880e30cbc198801880db02347438e8507ba305a025c06d00e20c8c045802511c6249c51789fd0ae60dcc391804b022228c2025c06d011628bc1918071124e15cc39189fd06e6012c514802511c613542f2404b8d62012c19e407180da022c0388a2f0646009447181cd14f21c743c189fd06ea17fc03d8289145101c600f8a3080db015400080710b5a1aa4036808b004a41dc47182b9039a29e4391871b0da61c4c493809b017e288a04dc1cd0b7602b42bb81a1033228c435880a7015228843188367068101c60458a2e80db022c01288e3145e1aa402a80010b5a183404581cd03ce29e4213871f0e4625cc4318867144e249c3a6878d0da602b40d2857700e201b40d081a3016a026c0a3862d01ba12b407b87330edd026e087817f13f9015609a80548117006c1d6405580fa057a000c01d0bae111400d83ad09e6006c00088e3039a0e8438e87830e3e1e345178055003e28c404584cb13fa0dd433c408b94620154279801b0002238c0e683a10e3e1c34517808b03d200744fe90d706ea17fc17c82f7021e0ae457a809b064208f418e409b946202e45174055924e026c196809b099613cc00d800111c607341d0871f0e1a022c0f4801d033a01540be81790f6a27f47828768813713cc00d800111c607341d0872313fa0dcc2f2408b80360074000809b033a175c222808b0816047a045c09b003a175c222819d0036022c00e85d7088a006c04f85af145d027e04d81bd0d3600742eb84450036000404f81cd07421c7c38880af0166068c7b38301040a42642d78a1a81730eb420285a30c26286a057c09b037a1a6c00d81cd07421c8c369801d0bae11140ce80df00d6076c1078255015e026c00e85d7088a067400d8303075a0a641c082a6815f09e42a78d6707160aa41a584a8813706b404d409f91c6234c31788de8137006c000809b075a238a04dc01b02b6000400d809b0172035c1b0809f0e461b4c0578b3681af0d843b840b980360eb4000801b01360d8404f871b0e061c8c36988e313d602e4393829500d6096c193812081370a6404d409f87360e640e688e68137027c06b8001013609ec46281cd0036271453c871b0e06265405c801d044e171402e8d710a5e326412486ed0d7215ec531854b0549026e04d809f83023264000866c813b139c10f409b803e3bac2e08c991c661044715408b875a28c2042c02507a6077202ecedb1986021424b805c810b108c768402381360004008801d21ae04bc140815903ce3ab4049808b010a01f4274816b075e008c04f84828127007451981f3017a442428a812f04a607a47df85c703ce10bc0a5819a80fb01f4049808500020044045851f0a5a03b4078409380fa00742eb807d010a049c00080110116079c0c4851f025614b203ec07d024e06247ee807d8126074c093806f00f9024e049802d026a074c000806f07ca12cc0cf81ef0529024e000802d026a08b40c2407d9faa067a032c4b300de175c86b8107088a338c0328329068d019656f85470a1212cc86b8ce30bae1114756854500de0194884809306c2128403e40939fde04cc082810c80fb006c3b8406f82a20504037807d1f1602740f7406f812601bc0a580f31836045c14240f381e6027603e808281270274049802d00dd027613c8545013a01f41294093813a01f4049409d80fa020c04e80f3828205440f7409d8966359a03ec06f04f2007457e9105013a01f42ad8bd50036003c1c881d303de359a03ec0d50002007403e827915fa079c0a68d66813b09e457e854e80df05440f385bb04f2000400880f30296027404587bf055a02640c4813100de04ae2198c2e813b03cc0f385bb00020044116814100de04ac128406f84f2110c03787bf013a2b02095c03d0c8503ce13c87bf0b8e032428980f3036206e429640f3879614aa04dc1e70b7600743da812f0002004404180630412026c219818b0b22166c0b3838d052d03c60a58429003a020c24c8109025a045c0c140ed825e08fc21981410421020e00090f1092e127c013850b01de00ac11f8281010610a4069852c810703bc01580010502020c3da81c8810703bc041802a81d300ac7d582ae818b065445d40c3807a3ada05fc0ad0185022608380c51c6238a46e58e270ada345200dc053064616b400d81bb003a247c80c401b836e13cc2d683230172006c05f81cd048603a403580890da21d7c390839f06c204cc851892681d306dc279801b017e02e41918053026a090c0af89290662246205fc1ad0b59006e2d681ad036e02e414d84f300a604d42d6801d0b8a130c19180e921ae338c102801b06c202fc035900d0e4e0a4c367825b0a0d02fe00e90d720ee338c55f813502be076c07880ed03ee07ac079401b803a435c671820520ee2afc756905b025e073405c829b02ae04d485987230e361b4c38180df054a0a8403585ab04b6057c0ed87b5052e07dc1c6801b058604ac01180bf07e608fa0dec01d203106ee4f6833113c506de00081ba835b1114097419d803a362a019c12700650416082828c8317416c042821c82d3) (ReplayFast.packedGroup 6 0x11844e0401b808200ba00cc2790002006c00c85dd0bad006e00c85d71ace006c00c827901fe0d6c7e78ac10872007a00dc01904f2359c1ad80270ab2032200cc01904f200046b385dd000209e401080070032359c7db802f14761efc138801a804300646b38019088a09e40008fb71792445c0fe81fb0a1600341fd842f04e201ea00cc01901fe09e47e78ac10866000400f86431f6e3f7200fc1710951006600c8ac100020a2413c80248033442c00c801d800e2e9464e801b07ae0f7464d805f194d006613c8ac101fe3f3c0b884330952325a003c007003a00fc0aa8fdd000201ac003815500de006c00f8459007a01c401d8333003202c41b08298803f0004038820a8033006404f853701b6250a00ec001011e015c02d81ed007a15842da801d0bae041c22281e70c4217ac02c86b1018e007c0aa8082803f0004021852d013e008c14a401d81aa4414000826500ca079c0a885de800f001403e40039c9e012a000c01f00620084013875702aa00740008029000e000c11381e7093a127c06883b70ce21214257803907ba32746ba8e530ec61bac3a2870f03ae011e25e84a8807312bc24e8227174a2f5c60a87630dd61d143878489181900a600180291825001e001801f0072001c6098027005339441ee808a800f00a40008003000e007c023804907ba1044723404988223022023c027007100a60008039003e000c5d283dd004e3272003c12f007211ec0148323003e111400e85c50eae127431081e706a61ac421980470b82001c30b87d50bfe0512023c29514ae196425440238046295a01cc01f006301e40f3812f003a10bc02440298052007c1a781da8053007c0ed8169025e007409f8000802f005c33f402382e22b02010c20d003f055400e801f0002008c0978445012601bc03e804305ce052c01081770121007e01e8023003a3ab424e8497029605540318f7f0071002e0058015067100466af81eb0dad001e19180ae8007007c24b801f0276007400183690eae175c0088007029210cc0e7805d095203f41c84017800e175c11f811d02a6050c06285010389000e00181550021000e00e8c5b0116005c0018efb0e2a0f84268802a8007007424e849f1aba00743ab81131b7a3d1c00184971e81000e1138002802f007404580290e2a125c00b4029803a009c0844011803a004467b8011011600a40b4801d06d2018438c8a3b025d004600e8029009e022c0238c5b00d2039c3ab8027093a127c2448dbd0062357408d801080d3125c0848f3309a21c52030c0290419013e014820d003a0da420e802b005205a451d80499c9e022a023cecb171a109424b8ec680530074041801f803a06d200bc369022616742078f22802706cc0534011846a0462003c085000b001427180110026033c0aa844500f6079c0028017000a001c0c384a880270554008844500f6079c0028007030e004c00e84a9002f10dc24b8e4e8027001c1c0800509ce0044222807b03ce061c0e98337026a160c24b80d1017203542e88319014615c414a401183ce00142eb80d5002e0182003c155003e001426581e7000e049c18480270f42063c7a78499088a01ec00883230165004609381a903a640548348175044e007419a81c3058a004c008807f025a04241f1829d01ea140c5a7823d1c86285c18c8746803f049c0d4818f000e074c28d80d503e2007c07480bd025e0eca00fc1d3024e063c0d4851b03e203542c58007004e079c0028175088a1264217807b0022004e16d808700ba0f8c6014011838600ec03f812d0212060c1f180290ad60a740ef81150bc61b7437383a91c71001e002849703ce001c19b808b003a16ec09381d3061241a40c7816301a60044221859b0b2e0ec414b809d02c9001e0f385bb024e074c09a8309031e034c22084430a3603542cd8597088a07c404e807b0f320554036836b07621c540038100800b049c0cb812703a6037c0c8842915ea05840b18005042204bc0098295047a07d40348757024e074c0c88209085e1d0a009c01f01be001419a80dd024e10a457a8211051e048411581d30322004c0c6846d03cd004e0b0801304ce011c0f3802701a5001609381d301be06440b0817b08520e1c00f83610646055402485bd0bae0cdc81582191ece09b4222828f08e201ec023849d009e001421a404f81c602ec1344049824e074c0c8817b08520cdc046804f0a36079c2dd816301a60ff4024408d83ce049c0aa8429003e16ec0468441088a01ec33f80df024e074c214801f011a2bd406e846d027902360938af500ce023206fc0dd040d01260138208803f007406e8207066e049c0e9819102c62bd40bd8429003e007406e80d50c720e5c32680e50a823e847b381e707fa0c4c0248f4e81bb049c21d40d780be3d02066c07d0355031600787b4818719c40f340bf9e22369c6a387971e1102e62eb8323094217bc0f3407b8096022c19b4025804a01ea05ac025018900460088590816700940924069802201a2057c025019902ae01281be814f00940b6409f804a144204dc025087d025e01286be812300940484089804a1852032c13100230094008403d807a009423c8096807b00f454d815500ca008e0aa8022807b2a6c2598107007a080428690ed011e015c0a8815509660094044809b19c608bc20b896e813702244a9803d0402))) (q (q (ReplayFast.packedGroup 4 0xc3ab801f000e000424f849d026e19bc07580810856004a010c4970005007e00f8003801a001c01085d70006393c0298fdc80071114001402183ce10bc2eb401f801a001c00f84970065007e0068757000e01341b08497002700040f38035016e00ac2178013000e078400bc035016a41b405688fe802702dc1e7400d801a415c000833703ce0014015842f001a005c00980070032012c24f849d092e122400f80210226008c06b80d90246356454e81d48047000401a84250aa601cc7a3830b04fe026a010c00107ba008401a80be803f079c0068017005610bc025849d093e004c0038019003e000424b8489004200d40288be517961e5c62840218af2154c01d830b17a5007e0528112802f0064010801f002e270401180050ac9005e0f3800d0032008400f802b085e001c38c8019003e0c8c00b4023864643d2010c01303ce008421982951582042c1fb4021801a175a00bc00501c20222009c00d0bae00340f38007085e1d5c222801700f5003601085d100be004c2b8844906da003425c83f6802700840f380d5086610bc07c82951582011c01180130951008e01080f9052a008c34585d103ce00040c981e5066d008e01080450ba2079c21985bb00ea02a4011829501423a540a9816e804703e4010c02b01de0c1a00fc09706ee) (ReplayFast.packedGroup 3 0x3ec03d838d006e0d2c0ec81af00ce13a40654015800601e2009c003008201e2007c003004e030a006c00300f2127c0138007001a000c11f85bb012900360018001001a0b4c0f3400d8056000c003802f004e02aa001c007001a000c00d80bd0006079c006815d00be1114007804b00263f72007c00303ce057402f800d000e003c0608013800200b2007c00303ce057402f800d000e0064000800f033e424a007c00103ce0034001800f02ba017c003801308c6150402a840a8027000c0f3815d00be0034003800120be424c00a84630a8201dc0008445052a0a642cd83611f42005c00e4003801a007c0668021001a)) (q (ReplayFast.packedGroup 2 0x547e080090bae111400583470252004c0ff4009801a03e4004400b8c4200542eb849d093e11140008fc121ae153c3cd8d67004e0014342800f03ce0044005809902e6164c0814013834e10440a74005800600040028fc100f10016009800d000a0a6414a80030002175c7568445002a05242dd87b50baa) (ReplayFast.packedGroup 0 0x428007001a0c8c0018001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23230 : (runProg 6 (evenMask 217) (s23230,get4 s23230 0) p23230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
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
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h70 h76 h88 h90 h96 h100 h102 h106 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s23230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4254,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z914 u90 90),(R (R (R Z5549 u90 90) u100 100) u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1925 38),(R (R Z6794 u24 24) u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2986 u42 42),Z7444,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4678 u107 107) u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1084,(R Z6064 u70 70),Z1084,Z1084⟩,⟨(R u106 Z2115 106),(R Z6907 u70 70),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3248 127),Z7578,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z440 65),Z5070,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z6298,Z1356,Z1356⟩,⟨(R Z2479 u44 44),Z7042,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3525,Z7773,Z3525,Z3525⟩⟩,⟨⟨Z694,(R (R Z5299 u107 107) u112 112),Z694,Z694⟩,⟨Z1534,(R Z6624 u118 118),Z1534,Z1534⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R (R Z7213 u24 24) u88 88) u118 118),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4356 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R (R Z5668 u100 100) u112 112),Z966,Z966⟩,⟨(R u38 Z1942 38),Z6819,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3084,(R (R Z7509 u24 24) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z239 65),Z4728,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1150 u24 24) u31 31),Z6118,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R (R Z6952 u24 24) u70 70) u88 88),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3267 63),Z7633,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z5114 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1393,(R (R Z6366 u24 24) u88 88),Z1393,Z1393⟩,⟨(R u113 Z2537 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3617,Z7814,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5330 u90 90) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R Z6714 u70 70),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u38 Z2763 38),Z7254,(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4430 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1000,Z5962,Z1000,Z1000⟩,⟨Z2028,Z6852,Z2028,Z2028⟩,⟨(R u127 Z3154 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4785 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,Z6174,Z1273,Z1273⟩,⟨Z2342,(R Z6981 u70 70),Z2342,Z2342⟩,⟨Z3328,(R Z7671 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5203,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1470 u31 31),(R Z6442 u118 118),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2571 113),Z7127,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3684,(R Z7849 u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5378 u100 100) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,Z6736,Z1765,Z1765⟩,⟨(R u127 Z2847 127),(R Z7292 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4572 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1048,(R Z6024 u118 118),Z1048,Z1048⟩,⟨(R u38 Z2045 38),(R Z6884 u70 70),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3210,(R (R Z7548 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R Z379 u24 24),(R Z4863 u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1298,Z6222,Z1298,Z1298⟩,⟨(R u106 Z2380 106),(R Z7016 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3455,Z7737,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z645 79),(R Z5237 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,Z6558,Z1500,Z1500⟩,⟨(R u113 Z2634 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5417 u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1831,Z6755,Z1831,Z1831⟩,⟨(R u49 Z2920 49),Z7392,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4266,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z927,(R Z5565 u90 90),Z927,Z927⟩,⟨(R u38 Z1930 38),(R (R Z6798 u24 24) u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u106 Z3008 106),(R Z7484 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z179,(R Z4694 u112 112),Z179,Z179⟩,⟨Z1094,(R Z6072 u70 70),Z1094,Z1094⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6914 u70 70),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3252 127),(R Z7595 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z450 65),Z5076,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1367 u31 31),Z6334,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u113 Z2525 113),Z7052,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3553,Z7783,Z3553,Z3553⟩⟩,⟨⟨Z709,(R Z5307 u112 112),Z709,Z709⟩,⟨(R (R Z1547 u90 90) u96 96),Z6662,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R (R Z2699 u100 100) u124 124),Z7218,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4374 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z972,(R (R Z5779 u100 100) u112 112),Z972,Z972⟩,⟨Z1999,Z6829,Z1999,Z1999⟩,⟨(R Z3094 u44 44),(R (R Z7513 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u38 Z257 38),Z4752,(R u38 Z257 38),(R u38 Z257 38)⟩,⟨Z1167,Z6134,Z1167,Z1167⟩,⟨(R Z2210 u44 44),(R (R (R (R Z6957 u24 24) u70 70) u88 88) u118 118),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7643,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R Z5155 u100 100) u124 124),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u32 Z1399 32),(R (R Z6380 u24 24) u88 88),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2542 49),Z7097,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3632,Z7820,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5336 u90 90) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6721 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2775,Z7262,Z2775,Z2775⟩,Z3885⟩⟩,⟨⟨⟨Z88,(R Z4464 u124 124),Z88,Z88⟩,⟨Z1010,(R (R Z5974 u24 24) u88 88),Z1010,Z1010⟩,⟨(R u38 Z2032 38),Z6859,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3165 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4795 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),Z6182,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2347,(R Z6994 u70 70),Z2347,Z2347⟩,⟨Z3352,Z7684,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z605 76),Z5207,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1480,Z6460,Z1480,Z1480⟩,⟨Z2594,Z7142,Z2594,Z2594⟩,Z3704⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5393 u112 112),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1812 u100 100) u107 107),Z6740,(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨(R Z2883 u24 24),(R (R Z7308 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z4576 u100 100) u112 112),Z139,Z139⟩,⟨Z1058,(R Z6032 u70 70),Z1058,Z1058⟩,⟨Z2049,(R Z6891 u70 70),Z2049,Z2049⟩,⟨(R Z3224 u118 118),(R (R Z7553 u24 24) u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4867 u100 100),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1302,Z6232,Z1302,Z1302⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7021 u70 70),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3465,Z7741,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z656 79),(R Z5254 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1504 32),Z6568,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2653,Z7191,Z2653,Z2653⟩,Z3769⟩,⟨⟨Z864,(R Z5430 u90 90),Z864,Z864⟩,⟨(R Z1843 u44 44),(R Z6762 u118 118),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2940 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4200 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4300 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z949,(R Z5580 u90 90),Z949,Z949⟩,⟨(R u38 Z1934 38),(R (R Z6803 u24 24) u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3024 63),(R (R Z7494 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z194,Z4708,Z194,Z194⟩,⟨(R (R Z1123 u70 70) u88 88),(R (R Z6094 u70 70) u118 118),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R u106 Z2168 106),(R Z6929 u70 70),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3257 127),Z7608,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z465,(R Z5086 u124 124),Z465,Z465⟩,⟨Z1375,Z6346,Z1375,Z1375⟩,⟨(R u113 Z2529 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3575,Z7793,Z3575,Z3575⟩⟩,⟨⟨(R Z719 u70 70),(R Z5312 u124 124),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6690,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2719 49),Z7226,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4400 u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z979,(R (R Z5785 u100 100) u112 112),Z979,Z979⟩,⟨Z2006,Z6840,Z2006,Z2006⟩,⟨Z3124,(R (R Z7519 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u38 Z267 38),(R Z4766 u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1177 u88 88),Z6142,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2300,(R Z6970 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3292 127),(R Z7650 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5189 u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u32 Z1407 32),(R (R Z6400 u24 24) u88 88),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u49 Z2546 49),(R Z7105 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3642,Z7829,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z747 79),(R Z5348 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6727 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2823 63),Z7274,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4498 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1017 u88 88),Z5992,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2036,Z6870,Z2036,Z2036⟩,⟨Z3194,(R (R (R Z7537 u24 24) u88 88) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z346 79),(R Z4813 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1290,Z6196,Z1290,Z1290⟩,⟨Z2352,(R Z7000 u70 70),Z2352,Z2352⟩,⟨Z3395,Z7694,Z3395,Z3395⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z5223 u90 90),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1490,Z6492,Z1490,Z1490⟩,⟨(R u49 Z2598 49),(R Z7150 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3733⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5406 u107 107) u124 124),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1817 u107 107),Z6747,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2902,(R (R Z7313 u24 24) u88 88),Z2902,Z2902⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨Z153,(R (R Z4584 u100 100) u124 124),Z153,Z153⟩,⟨Z1071,(R Z6042 u70 70),Z1071,Z1071⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6897 u70 70),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R Z3229 u118 118),(R (R (R Z7562 u24 24) u88 88) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4898 u112 112),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1306,Z6248,Z1306,Z1306⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7031 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3493,Z7751,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z660 79),(R Z5272 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1511 32),Z6586,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2659,(R (R Z7204 u24 24) u88 88),Z2659,Z2659⟩,Z3799⟩,⟨⟨Z888,(R (R Z5515 u90 90) u107 107),Z888,Z888⟩,⟨Z1912,(R Z6777 u118 118),Z1912,Z1912⟩,⟨(R u113 Z2953 113),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4237 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4310,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,(R (R Z5586 u90 90) u124 124),Z960,Z960⟩,⟨(R u38 Z1938 38),Z6809,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z3057 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4716 u112 112) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z6104,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R (R Z6948 u24 24) u70 70) u88 88),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3263 127),(R Z7628 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z5105 u90 90) u100 100),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1388,(R (R Z6358 u24 24) u88 88),Z1388,Z1388⟩,⟨(R u113 Z2533 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3613,(R Z7801 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R Z723 u70 70),(R Z5325 u124 124),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z6706,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u113 Z2744 113),Z7237,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4414 u90 90) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R Z5956 u70 70),Z986,Z986⟩,⟨Z2016,(R Z6846 u118 118),Z2016,Z2016⟩,⟨(R u63 Z3140 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4776,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,Z6158,Z1235,Z1235⟩,⟨Z2329,(R Z6975 u70 70),Z2329,Z2329⟩,⟨Z3320,(R Z7658 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z555 79),Z5196,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,Z6418,Z1447,Z1447⟩,⟨(R u49 Z2550 49),Z7114,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3658,Z7837,Z3658,Z3658⟩⟩,⟨⟨(R u79 Z751 79),(R Z5359 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1725 38),Z6732,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u127 Z2837 127),(R Z7288 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z3996 u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4510,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1022 u88 88),Z6004,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u38 Z2041 38),Z6880,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3201,(R (R Z7542 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z375,(R Z4834 u112 112),Z375,Z375⟩,⟨Z1294,Z6204,Z1294,Z1294⟩,⟨(R u38 Z2362 38),(R Z7010 u70 70),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3417,Z7729,Z3417,Z3417⟩⟩,⟨⟨Z618,(R (R Z5231 u90 90) u112 112),Z618,Z618⟩,⟨Z1495,Z6542,Z1495,Z1495⟩,⟨(R u113 Z2623 113),Z7167,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5412 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1824,Z6751,Z1824,Z1824⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7319 u24 24) u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨Z164,(R Z4636 u112 112),Z164,Z164⟩,⟨Z1076,(R Z6050 u70 70),Z1076,Z1076⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z6903 u24 24) u70 70) u88 88),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3237 63),(R (R (R Z7566 u24 24) u88 88) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z5059 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1314,Z6280,Z1314,Z1314⟩,⟨(R Z2475 u44 44),(R Z7035 u70 70),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3506,(R Z7764 u118 118),Z3506,Z3506⟩⟩,⟨⟨Z689,(R Z5276 u100 100),Z689,Z689⟩,⟨(R u32 Z1515 32),(R Z6596 u118 118),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2667,(R (R Z7208 u24 24) u88 88),Z2667,Z2667⟩,Z3829⟩,⟨⟨Z909,(R (R Z5530 u90 90) u124 124),Z909,Z909⟩,⟨(R Z1919 u102 102),Z6789,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2965,Z7423,Z2965,Z2965⟩,Z4242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4258 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R (R Z5550 u90 90) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1927 38),(R (R Z6795 u24 24) u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2989 u42 42),Z7445,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z173,(R (R Z4680 u107 107) u112 112),Z173,Z173⟩,⟨Z1085,(R Z6066 u70 70),Z1085,Z1085⟩,⟨(R u106 Z2116 106),(R Z6909 u70 70),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3249 127),Z7587,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5071 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1363 u31 31),Z6310,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u49 Z2509 49),Z7044,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3536,Z7778,Z3536,Z3536⟩⟩,⟨⟨Z695,(R Z5303 u112 112),Z695,Z695⟩,⟨Z1535,Z6632,Z1535,Z1535⟩,⟨(R Z2695 u124 124),(R (R Z7214 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4364 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,(R (R Z5764 u100 100) u112 112),Z967,Z967⟩,⟨(R u38 Z1943 38),Z6825,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3086,(R (R (R Z7510 u24 24) u88 88) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z244 u70 70),(R Z4730 u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1153 u24 24) u31 31),Z6120,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u106 Z2180 106),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7634,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z5128 u100 100),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1394,(R (R Z6368 u24 24) u88 88),Z1394,Z1394⟩,⟨(R u113 Z2538 113),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3618,(R Z7815 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z735 15),(R Z5332 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1659,(R Z6715 u70 70),Z1659,Z1659⟩,⟨(R u38 Z2767 38),(R Z7255 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4454 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,Z5964,Z1004,Z1004⟩,⟨Z2029,Z6853,Z2029,Z2029⟩,⟨(R u127 Z3162 127),(R (R (R Z7529 u24 24) u88 88) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4787,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,Z6176,Z1274,Z1274⟩,⟨Z2343,(R Z6989 u70 70),Z2343,Z2343⟩,⟨Z3342,Z7674,Z3342,Z3342⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5204 u112 112),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R Z1471 u31 31),(R Z6444 u118 118),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2575 113),Z7128,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3686,Z7850,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z757 79),(R Z5379 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1770,Z6737,Z1770,Z1770⟩,⟨(R u127 Z2852 127),(R (R Z7293 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4028 u107 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4573 u100 100) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1051,Z6026,Z1051,Z1051⟩,⟨(R u38 Z2046 38),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3213,(R (R Z7549 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z386,(R (R Z4864 u100 100) u112 112),Z386,Z386⟩,⟨Z1299,(R Z6226 u118 118),Z1299,Z1299⟩,⟨(R u106 Z2381 106),(R Z7018 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3456,Z7738,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z646 79),(R Z5243 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1501 32),Z6560,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2635 113),Z7184,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5421 u90 90) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1834,Z6756,Z1834,Z1834⟩,⟨(R u49 Z2921 49),(R Z7393 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4282,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R (R (R Z5573 u90 90) u107 107) u112 112),Z936,Z936⟩,⟨(R u38 Z1931 38),(R (R Z6799 u24 24) u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z7489 u24 24) u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4696 u112 112),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1095,(R Z6080 u70 70),Z1095,Z1095⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z6915 u70 70) u118 118),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3253 127),Z7601,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5078 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,Z6338,Z1369,Z1369⟩,⟨(R u113 Z2526 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3560,Z7784,Z3560,Z3560⟩⟩,⟨⟨Z713,(R (R Z5308 u112 112) u124 124),Z713,Z713⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6668 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2700,Z7223,Z2700,Z2700⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4376 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R Z5780 u100 100),Z973,Z973⟩,⟨Z2001,Z6830,Z2001,Z2001⟩,⟨(R Z3095 u44 44),(R (R Z7514 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z261,(R Z4754 u90 90),Z261,Z261⟩,⟨Z1168,Z6136,Z1168,Z1168⟩,⟨(R Z2212 u44 44),(R (R (R Z6958 u24 24) u70 70) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3272 63),Z7644,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z512,(R Z5156 u100 100),Z512,Z512⟩,⟨(R u32 Z1401 32),(R (R Z6386 u24 24) u88 88),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2543 49),Z7098,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3637,(R Z7821 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5338 u90 90) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6722 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,Z7264,Z2806,Z2806⟩,(R Z3918 u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4466,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1011,(R (R Z5976 u24 24) u88 88),Z1011,Z1011⟩,⟨(R u38 Z2033 38),(R Z6861 u118 118),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3166 127),(R (R Z7533 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4796,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),Z6184,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2348,(R Z6997 u70 70),Z2348,Z2348⟩,⟨Z3357,(R Z7685 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5212 u100 100),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1481,Z6472,Z1481,Z1481⟩,⟨(R u49 Z2595 49),(R Z7143 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3706⟩,⟨⟨(R u15 Z762 15),(R Z5395 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6744,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2884 u24 24),(R (R Z7309 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4578 u100 100),Z141,Z141⟩,⟨Z1063,(R Z6034 u70 70),Z1063,Z1063⟩,⟨Z2050,(R Z6892 u70 70),Z2050,Z2050⟩,⟨(R Z3225 u118 118),(R (R Z7554 u24 24) u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4879 u112 112),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1303,(R (R Z6238 u24 24) u88 88),Z1303,Z1303⟩,⟨Z2401,(R Z7023 u70 70),Z2401,Z2401⟩,⟨Z3488,(R Z7746 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z657 79),(R Z5256 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,Z6570,Z1506,Z1506⟩,⟨Z2655,Z7195,Z2655,Z2655⟩,Z3773⟩,⟨⟨Z885,(R (R Z5469 u100 100) u112 112),Z885,Z885⟩,⟨Z1871,Z6763,Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4302,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,(R (R (R Z5582 u90 90) u112 112) u124 124),Z950,Z950⟩,⟨(R u38 Z1935 38),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z3025 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4710 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z6096 u70 70) u118 118),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u106 Z2171 106),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3258 127),Z7614,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z476,Z5087,Z476,Z476⟩,⟨Z1376,(R (R Z6350 u24 24) u88 88),Z1376,Z1376⟩,⟨(R u113 Z2530 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3589,(R Z7794 u118 118),Z3589,Z3589⟩⟩,⟨⟨Z720,(R Z5313 u90 90),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6692,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),Z7227,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4404 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R Z5832 u112 112),Z980,Z980⟩,⟨Z2007,Z6841,Z2007,Z2007⟩,⟨(R u63 Z3125 63),(R (R (R Z7520 u24 24) u88 88) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z300,Z4767,Z300,Z300⟩,⟨(R Z1179 u88 88),Z6144,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2302,(R Z6972 u70 70),Z2302,Z2302⟩,⟨Z3317,Z7651,Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5190 u124 124),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u32 Z1412 32),Z6412,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2547 49),Z7107,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3644,(R Z7830 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z748 79),(R Z5350 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6728 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2824 63),(R Z7276 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4500 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1018 u88 88),Z5994,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2038,(R Z6872 u118 118),Z2038,Z2038⟩,⟨Z3195,(R (R Z7538 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z349,(R (R Z4816 u90 90) u100 100),Z349,Z349⟩,⟨Z1291,Z6198,Z1291,Z1291⟩,⟨(R u38 Z2356 38),(R Z7005 u70 70),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3397,Z7696,Z3397,Z3397⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z5225 u90 90) u100 100),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1491,Z6500,Z1491,Z1491⟩,⟨(R u49 Z2610 49),Z7154,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3735⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5407 u107 107),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1819,Z6748,Z1819,Z1819⟩,⟨(R Z2906 u118 118),(R (R Z7316 u24 24) u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z4126⟩⟩,⟨⟨⟨Z160,(R Z4588 u100 100),Z160,Z160⟩,⟨Z1072,(R Z6044 u70 70),Z1072,Z1072⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6898 u70 70),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3232 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z406,(R (R Z4899 u112 112) u124 124),Z406,Z406⟩,⟨Z1307,Z6256,Z1307,Z1307⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7032 u70 70) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3495,(R Z7752 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z669,(R (R Z5273 u100 100) u112 112),Z669,Z669⟩,⟨(R u32 Z1512 32),Z6588,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2664,(R (R Z7205 u24 24) u88 88),Z2664,Z2664⟩,Z3813⟩,⟨⟨Z889,(R (R Z5517 u90 90) u112 112),Z889,Z889⟩,⟨Z1913,(R (R Z6779 u24 24) u88 88),Z1913,Z1913⟩,⟨(R u113 Z2955 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4238 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4316 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R (R Z5613 u100 100) u112 112),Z961,Z961⟩,⟨(R u38 Z1939 38),Z6814,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z3062 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4718 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,Z6108,Z1129,Z1129⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3264,Z7629,Z3264,Z3264⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z5107 u90 90),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1389,(R (R Z6359 u24 24) u88 88),Z1389,Z1389⟩,⟨(R u113 Z2534 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3614,Z7804,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z727 15),Z5326,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z6710 u118 118),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u113 Z2745 113),Z7247,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4416 u90 90) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,Z5958,Z990,Z990⟩,⟨Z2024,Z6847,Z2024,Z2024⟩,⟨(R u127 Z3151 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4780 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1236,(R Z6164 u118 118),Z1236,Z1236⟩,⟨Z2330,(R Z6976 u70 70),Z2330,Z2330⟩,⟨Z3323,Z7659,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z593 76),(R Z5198 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1452,Z6426,Z1452,Z1452⟩,⟨(R u49 Z2551 49),(R Z7116 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3680,(R Z7838 u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z752 79),Z5362,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1736 u42 42),Z6733,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u127 Z2840 127),Z7289,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4558 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z6014,Z1023,Z1023⟩,⟨(R u38 Z2042 38),(R Z6881 u118 118),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z3202,(R (R Z7543 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R Z376 u24 24),(R Z4836 u124 124),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1295,Z6208,Z1295,Z1295⟩,⟨(R u38 Z2363 38),(R Z7012 u70 70),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3418,(R Z7730 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z621 15),(R Z5232 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,Z6544,Z1496,Z1496⟩,⟨(R u113 Z2624 113),(R Z7168 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5413 u112 112) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1825,Z6752,Z1825,Z1825⟩,⟨(R Z2910 u88 88),Z7332,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z4172⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4638,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1081,(R Z6052 u70 70),Z1081,Z1081⟩,⟨Z2083,(R Z6904 u70 70),Z2083,Z2083⟩,⟨(R u63 Z3238 63),Z7567,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5063 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R Z6288 u118 118),Z1341,Z1341⟩,⟨(R Z2476 u44 44),(R (R Z7036 u70 70) u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3517,(R Z7766 u118 118),Z3517,Z3517⟩⟩,⟨⟨Z690,(R Z5288 u112 112),Z690,Z690⟩,⟨(R u32 Z1516 32),Z6600,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2670,(R (R Z7209 u24 24) u88 88),Z2670,Z2670⟩,Z3830⟩,⟨⟨(R Z911 u90 90),(R Z5531 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1920 u102 102),Z6790,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2966,Z7424,Z2966,Z2966⟩,(R Z4246 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4260 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R (R Z5562 u90 90) u112 112),Z917,Z917⟩,⟨(R u38 Z1928 38),(R (R Z6796 u24 24) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2990 u42 42),Z7450,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4688 u107 107) u124 124),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1086,(R Z6068 u70 70),Z1086,Z1086⟩,⟨(R Z2135 u107 107),(R Z6910 u70 70),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3250 127),Z7588,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z447 65),Z5072,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1364 u31 31),Z6314,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2515 49),Z7050,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3538,Z7779,Z3538,Z3538⟩⟩,⟨⟨Z703,(R Z5305 u124 124),Z703,Z703⟩,⟨Z1536,(R Z6648 u118 118),Z1536,Z1536⟩,⟨(R (R Z2697 u100 100) u124 124),Z7215,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3848⟩⟩,⟨⟨⟨Z35,Z4368,Z35,Z35⟩,⟨Z969,(R Z5765 u100 100),Z969,Z969⟩,⟨(R u38 Z1944 38),(R Z6827 u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z3092 u44 44),(R (R Z7511 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z255,(R Z4732 u124 124),Z255,Z255⟩,⟨(R (R Z1154 u24 24) u31 31),Z6124,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u106 Z2182 106),(R (R (R Z6955 u24 24) u70 70) u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3269 63),Z7640,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u76 Z496 76),Z5137,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u32 Z1395 32),(R (R Z6370 u24 24) u88 88),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u113 Z2540 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3619,(R Z7817 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5334 u90 90) u107 107),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2769 38),Z7256,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,Z5968,Z1005,Z1005⟩,⟨Z2030,(R Z6854 u118 118),Z2030,Z2030⟩,⟨(R u127 Z3163 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4789 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),(R (R Z6178 u24 24) u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2344,(R Z6992 u70 70),Z2344,Z2344⟩,⟨Z3345,(R Z7676 u118 118),Z3345,Z3345⟩⟩,⟨⟨(R u76 Z602 76),Z5205,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1478,Z6446,Z1478,Z1478⟩,⟨(R u113 Z2576 113),Z7134,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3697,(R Z7851 u118 118),Z3697,Z3697⟩⟩,⟨⟨Z758,(R (R Z5380 u100 100) u124 124),Z758,Z758⟩,⟨Z1785,Z6738,Z1785,Z1785⟩,⟨Z2859,Z7296,Z2859,Z2859⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4574 u100 100) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1052,Z6028,Z1052,Z1052⟩,⟨Z2047,(R Z6888 u70 70),Z2047,Z2047⟩,⟨Z3215,(R (R (R Z7550 u24 24) u88 88) u118 118),Z3215,Z3215⟩⟩,⟨⟨Z397,(R Z4865 u100 100),Z397,Z397⟩,⟨Z1300,(R Z6228 u118 118),Z1300,Z1300⟩,⟨Z2384,(R Z7019 u70 70),Z2384,Z2384⟩,⟨Z3460,(R Z7739 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z647 79),(R Z5245 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1502 32),(R Z6562 u118 118),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2636 113),(R Z7186 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5427 u90 90) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1837,Z6760,Z1837,Z1837⟩,⟨(R u49 Z2926 49),(R Z7395 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4294,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R Z5577 u90 90) u112 112),Z941,Z941⟩,⟨(R u38 Z1932 38),(R (R Z6800 u24 24) u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z3018,(R (R Z7490 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z184 76),(R Z4704 u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1096,(R Z6090 u70 70),Z1096,Z1096⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6916 u70 70),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3254 127),Z7602,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z455,(R Z5084 u112 112),Z455,Z455⟩,⟨Z1370,(R Z6342 u118 118),Z1370,Z1370⟩,⟨(R u113 Z2527 113),Z7064,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3566,(R Z7785 u118 118),Z3566,Z3566⟩⟩,⟨⟨Z716,(R Z5309 u112 112),Z716,Z716⟩,⟨(R (R Z1549 u90 90) u96 96),Z6670,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2706 49),Z7224,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4384 u90 90) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,(R (R Z5783 u100 100) u112 112),Z974,Z974⟩,⟨Z2002,Z6836,Z2002,Z2002⟩,⟨(R Z3096 u44 44),(R (R Z7515 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4758 u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1171,Z6138,Z1171,Z1171⟩,⟨(R Z2214 u44 44),(R Z6961 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7645,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z5183 u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1403,(R (R Z6388 u24 24) u88 88),Z1403,Z1403⟩,⟨(R u49 Z2544 49),Z7103,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3639,Z7827,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z745 79),(R Z5339 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6723 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2814 63),Z7268,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z3966 u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4468,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1012,Z5978,Z1012,Z1012⟩,⟨(R u38 Z2034 38),Z6865,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3175,(R (R Z7535 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z343 79),(R Z4797 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,Z6186,Z1287,Z1287⟩,⟨(R u38 Z2350 38),(R Z6998 u70 70),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3359,(R Z7687 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5220 u124 124),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1482,(R Z6486 u118 118),Z1482,Z1482⟩,⟨(R u49 Z2596 49),Z7144,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3719⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5396,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1814 u100 100),Z6745,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2885 u24 24),(R (R Z7310 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z4038⟩⟩,⟨⟨⟨Z147,(R Z4580 u100 100),Z147,Z147⟩,⟨Z1069,(R Z6036 u70 70),Z1069,Z1069⟩,⟨Z2066,(R Z6893 u70 70),Z2066,Z2066⟩,⟨(R Z3227 u118 118),(R (R (R Z7555 u24 24) u88 88) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4894 u112 112),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1304,(R (R Z6240 u24 24) u88 88),Z1304,Z1304⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7024 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3489,Z7747,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z658 79),(R Z5269 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,Z6576,Z1507,Z1507⟩,⟨Z2656,(R (R Z7202 u24 24) u88 88),Z2656,Z2656⟩,Z3774⟩,⟨⟨Z886,(R (R Z5471 u100 100) u124 124),Z886,Z886⟩,⟨(R u38 Z1873 38),(R (R Z6765 u24 24) u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2947 113),(R (R Z7404 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4306 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z951,(R (R Z5583 u90 90) u112 112),Z951,Z951⟩,⟨(R u38 Z1936 38),(R (R Z6805 u24 24) u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z3035 63),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4712 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R Z6100 u70 70),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨(R u106 Z2172 106),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3260 127),Z7619,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z5088 u90 90),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1382,(R (R Z6354 u24 24) u88 88),Z1382,Z1382⟩,⟨(R u113 Z2531 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3591,Z7795,Z3591,Z3591⟩⟩,⟨⟨(R Z721 u70 70),(R Z5317 u100 100),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6702 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),Z7234,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4408 u90 90) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z984,(R Z5865 u112 112),Z984,Z984⟩,⟨Z2009,Z6844,Z2009,Z2009⟩,⟨(R u63 Z3127 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4768,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1180 u88 88),Z6148,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2312,(R Z6973 u70 70),Z2312,Z2312⟩,⟨Z3318,Z7653,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5194 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1428 76),Z6414,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2548 49),Z7108,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3649,Z7831,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z749 79),Z5351,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,(R (R Z6729 u70 70) u118 118),Z1712,Z1712⟩,⟨(R u63 Z2826 63),(R Z7281 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3986⟩⟩,⟨⟨⟨Z113,Z4502,Z113,Z113⟩,⟨(R Z1019 u88 88),Z5996,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2039,Z6878,Z2039,Z2039⟩,⟨Z3196,(R (R Z7539 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z353,(R (R Z4822 u90 90) u112 112),Z353,Z353⟩,⟨Z1292,Z6200,Z1292,Z1292⟩,⟨(R u38 Z2357 38),(R Z7006 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3399,Z7702,Z3399,Z3399⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z5227 u90 90),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1492,Z6536,Z1492,Z1492⟩,⟨(R u113 Z2621 113),(R Z7156 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3738⟩,⟨⟨(R u79 Z786 79),(R Z5408 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1821,Z6749,Z1821,Z1821⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7317 u24 24) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,(R Z4136 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4628 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1074,(R (R (R Z6046 u24 24) u70 70) u88 88),Z1074,Z1074⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z6899 u70 70) u118 118),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z3233 63),(R (R (R Z7564 u24 24) u88 88) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4900 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1308,Z6260,Z1308,Z1308⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7033 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3496,Z7753,Z3496,Z3496⟩⟩,⟨⟨Z671,(R Z5274 u100 100),Z671,Z671⟩,⟨(R u32 Z1513 32),Z6590,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2665,(R (R Z7206 u24 24) u88 88),Z2665,Z2665⟩,Z3823⟩,⟨⟨Z902,(R (R Z5519 u90 90) u124 124),Z902,Z902⟩,⟨Z1917,Z6783,Z1917,Z1917⟩,⟨(R u113 Z2956 113),Z7412,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4239 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4340,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z964,(R (R Z5615 u100 100) u124 124),Z964,Z964⟩,⟨(R u38 Z1940 38),Z6815,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7503 u24 24) u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4720 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,Z6110,Z1141,Z1141⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3265 63),Z7631,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z5111 u90 90) u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1390,(R (R Z6362 u24 24) u88 88),Z1390,Z1390⟩,⟨(R u113 Z2535 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3615,Z7812,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z728 15),(R Z5327 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6712 u118 118),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2750 u118 118),Z7248,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4418 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z998,Z5959,Z998,Z998⟩,⟨Z2025,Z6848,Z2025,Z2025⟩,⟨(R u127 Z3152 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4781,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1259,Z6168,Z1259,Z1259⟩,⟨Z2339,(R Z6979 u70 70),Z2339,Z2339⟩,⟨Z3324,(R Z7665 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5200,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1464,Z6434,Z1464,Z1464⟩,⟨(R u113 Z2569 113),Z7117,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3682,(R Z7840 u118 118),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z753 79),(R Z5374 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z1758 106),(R (R Z6734 u24 24) u88 88),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u127 Z2841 127),(R Z7290 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4560 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z6018,Z1025,Z1025⟩,⟨(R u38 Z2043 38),Z6882,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3203,(R (R (R Z7544 u24 24) u88 88) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R Z377 u24 24),(R Z4860 u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1296,Z6212,Z1296,Z1296⟩,⟨Z2364,(R (R Z7014 u70 70) u118 118),Z2364,Z2364⟩,⟨Z3420,Z7733,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5233 u90 90) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,Z6548,Z1497,Z1497⟩,⟨(R u113 Z2632 113),(R Z7170 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5414 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1828,Z6753,Z1828,Z1828⟩,⟨(R (R Z2911 u88 88) u118 118),Z7333,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4644 u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1082,(R Z6054 u70 70),Z1082,Z1082⟩,⟨(R Z2107 u42 42),(R Z6905 u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3241 63),Z7568,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z434 65),Z5068,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z6292,Z1343,Z1343⟩,⟨(R Z2477 u44 44),(R (R Z7039 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3521,Z7767,Z3521,Z3521⟩⟩,⟨⟨Z691,Z5289,Z691,Z691⟩,⟨Z1517,Z6616,Z1517,Z1517⟩,⟨Z2680,(R (R Z7211 u24 24) u88 88),Z2680,Z2680⟩,Z3831⟩,⟨⟨(R Z912 u90 90),(R (R (R Z5547 u90 90) u100 100) u112 112),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z1922 u102 102),(R Z6791 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2976,Z7425,Z2976,Z2976⟩,(R Z4248 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4262,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R (R Z5564 u90 90) u124 124),Z922,Z922⟩,⟨(R u38 Z1929 38),(R (R Z6797 u24 24) u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u106 Z2997 106),Z7458,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4692 u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1093,(R Z6070 u70 70),Z1093,Z1093⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6913 u70 70),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3251 127),Z7594,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5074 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1366 u31 31),Z6318,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2524 49),(R Z7051 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,Z7781,Z3542,Z3542⟩⟩,⟨⟨Z707,Z5306,Z707,Z707⟩,⟨Z1546,Z6652,Z1546,Z1546⟩,⟨(R (R Z2698 u100 100) u124 124),Z7216,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4372 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,(R (R (R Z5775 u100 100) u107 107) u112 112),Z970,Z970⟩,⟨Z1977,Z6828,Z1977,Z1977⟩,⟨Z3093,(R (R Z7512 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u38 Z256 38),Z4751,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1155 u31 31),Z6132,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 Z2187 106),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3270 63),Z7642,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R (R Z5153 u100 100) u112 112),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1398,(R (R Z6376 u24 24) u88 88),Z1398,Z1398⟩,⟨Z2541,Z7096,Z2541,Z2541⟩,⟨Z3620,Z7819,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z742 79),(R Z5335 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6719 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2773 38),Z7261,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3884⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4462 u124 124),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1006,Z5970,Z1006,Z1006⟩,⟨(R u38 Z2031 38),Z6855,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z3164 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4794,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),(R (R Z6180 u24 24) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2345,(R Z6993 u70 70),Z2345,Z2345⟩,⟨Z3351,Z7682,Z3351,Z3351⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z5206 u124 124),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1479,Z6448,Z1479,Z1479⟩,⟨(R u113 Z2577 113),Z7141,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3703,(R Z7852 u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z760 15),(R Z5381 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1788,Z6739,Z1788,Z1788⟩,⟨(R Z2882 u24 24),(R (R Z7307 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4575 u100 100) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1053,(R Z6030 u70 70),Z1053,Z1053⟩,⟨Z2048,(R Z6889 u70 70),Z2048,Z2048⟩,⟨Z3219,(R (R Z7551 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4866 u100 100) u124 124),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1301,Z6230,Z1301,Z1301⟩,⟨(R u106 Z2393 106),(R (R Z7020 u70 70) u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3463,Z7740,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z648 79),(R Z5248 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1503 32),(R Z6564 u118 118),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2647,(R (R Z7188 u24 24) u88 88),Z2647,Z2647⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5429 u90 90) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1839 u44 44),Z6761,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2932 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4198 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4298 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,(R (R Z5579 u90 90) u124 124),Z948,Z948⟩,⟨(R u38 Z1933 38),(R (R Z6802 u24 24) u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z3023 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z190 u100 100),Z4706,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1107,(R Z6092 u70 70),Z1107,Z1107⟩,⟨(R u106 Z2167 106),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3256 127),Z7604,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z459,Z5085,Z459,Z459⟩,⟨Z1371,(R Z6344 u118 118),Z1371,Z1371⟩,⟨(R u113 Z2528 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3572,Z7791,Z3572,Z3572⟩⟩,⟨⟨(R Z718 u70 70),(R Z5310 u124 124),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1550 u96 96),Z6672,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2707 49),(R Z7225 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4392 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z978,(R (R (R Z5784 u100 100) u112 112) u124 124),Z978,Z978⟩,⟨Z2004,Z6839,Z2004,Z2004⟩,⟨(R Z3097 u44 44),(R (R Z7518 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4764 u112 112),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1176 u88 88),Z6140,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2295,(R Z6965 u70 70),Z2295,Z2295⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7649,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z531 15),Z5186,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1405 32),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u49 Z2545 49),Z7104,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3641,(R Z7828 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z746 79),(R Z5342 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6724 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7270 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4482,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,Z5982,Z1016,Z1016⟩,⟨Z2035,Z6866,Z2035,Z2035⟩,⟨Z3177,(R (R Z7536 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z344 79),(R Z4809 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1289,Z6194,Z1289,Z1289⟩,⟨Z2351,(R (R Z6999 u70 70) u118 118),Z2351,Z2351⟩,⟨Z3392,Z7688,Z3392,Z3392⟩⟩,⟨⟨(R u76 Z608 76),(R Z5222 u90 90),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1483,(R Z6488 u118 118),Z1483,Z1483⟩,⟨(R u49 Z2597 49),Z7148,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3722⟩,⟨⟨(R u15 Z767 15),(R (R Z5404 u107 107) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6746 u118 118),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2891,(R (R Z7311 u24 24) u88 88),Z2891,Z2891⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨Z151,(R (R Z4582 u100 100) u124 124),Z151,Z151⟩,⟨Z1070,(R Z6040 u70 70),Z1070,Z1070⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6894 u70 70),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R Z3228 u118 118),(R (R Z7561 u24 24) u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z404 u88 88),Z4897,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1305,Z6244,Z1305,Z1305⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7025 u70 70) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3491,Z7750,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5271 u100 100) u107 107),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,Z6580,Z1510,Z1510⟩,⟨Z2657,(R (R Z7203 u24 24) u88 88),Z2657,Z2657⟩,Z3794⟩,⟨⟨Z887,(R (R Z5511 u90 90) u100 100),Z887,Z887⟩,⟨Z1911,Z6775,Z1911,Z1911⟩,⟨(R u113 Z2952 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4214 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4308 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R (R Z5584 u90 90) u124 124),Z952,Z952⟩,⟨(R u38 Z1937 38),Z6808,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z3037 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4714 u112 112) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z6102,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3261 127),Z7627,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z5103 u90 90),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1387,(R (R Z6356 u24 24) u88 88),Z1387,Z1387⟩,⟨(R u113 Z2532 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3595,Z7800,Z3595,Z3595⟩⟩,⟨⟨(R Z722 u70 70),(R Z5323 u112 112),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6704 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),(R Z7236 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4412 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,(R Z5954 u70 70),Z985,Z985⟩,⟨Z2010,Z6845,Z2010,Z2010⟩,⟨(R u63 Z3128 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4774 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1181,Z6156,Z1181,Z1181⟩,⟨Z2319,(R Z6974 u70 70),Z2319,Z2319⟩,⟨Z3319,Z7657,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z550 79),Z5195,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z6416,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u49 Z2549 49),Z7109,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3654,(R Z7832 u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z750 79),(R Z5353 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1724 38),Z6731,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u127 Z2834 127),Z7287,(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4508 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1021 u88 88),Z5998,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2040,(R Z6879 u118 118),Z2040,Z2040⟩,⟨Z3200,(R (R Z7540 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z366,(R (R Z4824 u90 90) u124 124),Z366,Z366⟩,⟨Z1293,Z6202,Z1293,Z1293⟩,⟨Z2358,(R Z7009 u70 70),Z2358,Z2358⟩,⟨Z3412,Z7727,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z612 76),(R Z5230 u90 90),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1494,Z6540,Z1494,Z1494⟩,⟨(R u113 Z2622 113),(R Z7161 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3756⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5410 u124 124),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1822,(R (R Z6750 u24 24) u88 88),Z1822,Z1822⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R (R Z7318 u24 24) u88 88) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z4142⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4634 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1075,(R (R (R Z6048 u24 24) u70 70) u88 88),Z1075,Z1075⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6901 u70 70),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u63 Z3234 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z415 1),Z5057,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1310,Z6272,Z1310,Z1310⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7034 u70 70) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3498,Z7763,Z3498,Z3498⟩⟩,⟨⟨Z688,(R (R Z5275 u100 100) u124 124),Z688,Z688⟩,⟨(R u32 Z1514 32),(R Z6594 u118 118),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2666,(R (R Z7207 u24 24) u88 88),Z2666,Z2666⟩,Z3826⟩,⟨⟨Z903,(R (R Z5522 u90 90) u100 100),Z903,Z903⟩,⟨(R Z1918 u102 102),Z6784,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2958 113),Z7419,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4240 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4348 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z965,(R (R Z5648 u112 112) u124 124),Z965,Z965⟩,⟨(R u38 Z1941 38),Z6817,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3082,(R (R Z7505 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z238 65),(R Z4724 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1142,(R (R Z6116 u24 24) u88 88),Z1142,Z1142⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3266 63),(R Z7632 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z5113 u90 90) u124 124),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1392,(R (R Z6364 u24 24) u88 88),Z1392,Z1392⟩,⟨(R u113 Z2536 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3616,(R Z7813 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z731 15),(R Z5328 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z6713 u70 70),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u38 Z2761 38),Z7249,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4420 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,Z5960,Z999,Z999⟩,⟨Z2027,Z6849,Z2027,Z2027⟩,⟨(R u127 Z3153 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4782 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,Z6172,Z1260,Z1260⟩,⟨Z2341,(R (R Z6980 u70 70) u118 118),Z2341,Z2341⟩,⟨Z3325,Z7670,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z599 76),(R Z5202 u107 107),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1465,Z6438,Z1465,Z1465⟩,⟨(R u113 Z2570 113),Z7118,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3683,(R Z7842 u118 118),Z3683,Z3683⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5376 u100 100) u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6735,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),Z7291,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4010 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4568 u100 100) u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,(R Z6022 u118 118),Z1046,Z1046⟩,⟨(R u38 Z2044 38),(R Z6883 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3209,(R (R Z7546 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4862 u100 100) u107 107),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1297,Z6218,Z1297,Z1297⟩,⟨(R u38 Z2368 38),(R Z7015 u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3452,Z7734,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),(R Z5234 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,Z6556,Z1499,Z1499⟩,⟨(R u113 Z2633 113),Z7171,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5415 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1830,Z6754,Z1830,Z1830⟩,⟨Z2912,Z7366,Z2912,Z2912⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4648,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1083,(R Z6062 u70 70),Z1083,Z1083⟩,⟨(R Z2108 u42 42),(R Z6906 u70 70),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7577,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5069 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R (R Z6296 u24 24) u88 88),Z1355,Z1355⟩,⟨Z2478,Z7041,Z2478,Z2478⟩,⟨Z3524,(R Z7768 u118 118),Z3524,Z3524⟩⟩,⟨⟨Z692,(R Z5290 u124 124),Z692,Z692⟩,⟨Z1520,(R Z6622 u118 118),Z1520,Z1520⟩,⟨Z2686,(R (R Z7212 u24 24) u88 88),Z2686,Z2686⟩,Z3832⟩,⟨⟨Z913,(R (R Z5548 u90 90) u100 100),Z913,Z913⟩,⟨Z1923,(R (R Z6793 u24 24) u88 88),Z1923,Z1923⟩,⟨Z2978,Z7443,Z2978,Z2978⟩,Z4252⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23230 ok23230)
