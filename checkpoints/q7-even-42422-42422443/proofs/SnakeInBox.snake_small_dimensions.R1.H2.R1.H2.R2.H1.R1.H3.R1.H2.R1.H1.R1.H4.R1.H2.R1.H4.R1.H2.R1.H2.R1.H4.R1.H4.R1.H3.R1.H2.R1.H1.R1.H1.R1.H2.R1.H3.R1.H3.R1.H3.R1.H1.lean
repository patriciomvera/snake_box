import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s31351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 8707628904894762926116) (lf 57349)) (node (lf 55528894308389) (lf 7896134284241535614992) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171361) (lf 136353267253326) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564517) (lf 1062972120223285308) (lf 7852564517) (lf 7852564517))) (node (node (lf 11342585993) (lf 3178833) (lf 6936804527508742930474) (lf 11342585993)) (node (lf 7315218469) (lf 136347495530520) (lf 7315218469) (lf 7315218469)) (node (lf 59928820162635) (lf 12818186252) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943823) (lf 74770012012552) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 878307490117713936) (lf 7453367409167124955186) (lf 14161191059)) (node (lf 33538661834773) (lf 11274911784) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 105014366699556) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1062940778772611084) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 16644333688) (lf 51131384569869) (lf 51131384569869)) (node (lf 136352328261800) (lf 981902372551442484) (lf 136352328261800) (lf 136352328261800)) (node (lf 120410684874907) (lf 1099000916034355242) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 1099008059235991564) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597579) (lf 3359023) (lf 7305712384087305895972) (lf 1597579)) (node (lf 127005338443943) (lf 10469212184) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 16912449648) (lf 1613893) (lf 1613893)) (node (lf 2023655) (lf 909835982755938374) (lf 2023655) (lf 2023655))) (node (node (lf 42332338626571) (lf 3490139) (lf 1062947375842476080) (lf 42332338626571)) (node (lf 26941189349415) (lf 95667980976156) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 122609103093772) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332403) (lf 7674584199774221926408) (lf 8255332403) (lf 8255332403))) (node (node (lf 83418980840616371656237060) (lf 878307491728326696) (lf 7453367412465659838520) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337364) (lf 11677368366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045637) (lf 936838888822538276) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 107756703318028) (lf 8255135803) (lf 8255135803))) (node (node (lf 990895282853224602) (lf 7084252365015470014480) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9224227824150620029098) (lf 136351656640566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492372788973043788) (lf 120952655151152) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 8658067577) (lf 7748398204264028389396) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 7453367401470543560740) (lf 13221568645)) (node (lf 31339370061861) (lf 864786790262095896) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893165191) (lf 860278797419986952) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 1004418179181199434) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3441009) (lf 909834881834975280) (lf 13892706443)) (node (lf 35737416622121) (lf 116558702215196) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297862) (lf 1004396185324437524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867061) (lf 7674674271766769500168) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159239) (lf 13087146036) (lf 7453367414664683094076) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 954858786031042606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 860288695038050342) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852675792889672121417788) (lf 891813885987192844) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564833) (lf 783705505100316688) (lf 1564833) (lf 1564833)) (node (lf 4362575901) (lf 113262583201856) (lf 4362575901) (lf 4362575901)) (node (lf 1827035) (lf 990889780932476978) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 9002812830075578630164) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 828753594659766310) (lf 11208417415)) (node (lf 3959808043) (lf 100060658843672) (lf 3959808043) (lf 3959808043)) (node (lf 50032947060747) (lf 1004418174752014344) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930637) (lf 990907373118521426) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114909770817673) (lf 3506553) (lf 990907372917112880) (lf 114909770817673)) (node (lf 32439284441139) (lf 11274715176) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222141603906) (lf 909808494965243924) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298276040563618513108) (lf 765702099425329164) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6107389979) (lf 1335372) (lf 8117513256112264724548) (lf 6107389979)) (node (lf 66524816023605) (lf 963875879145439284) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120885273) (lf 105014769352746) (lf 8120885273) (lf 8120885273)) (node (lf 139104664395965) (lf 945863679390810124) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4362346521) (lf 9150404794865009737744) (lf 4362346521) (lf 4362346521)) (node (lf 1564735) (lf 1117009263874179148) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1004418177973239864) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 9002956945263654748180) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 846766893926055972) (lf 155659)) (node (lf 1026913085091496068) (lf 954842293356625936) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9445602264933595545760) (lf 119860995244116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876165) (lf 909834883244310596) (lf 1876165) (lf 1876165))) (node (node (lf 2885787659) (lf 3195219) (lf 8707709972986590625834) (lf 2885787659)) (node (lf 4094042149) (lf 1117009263874179096) (lf 4094042149) (lf 4094042149)) (node (lf 42336231399437) (lf 97862910623756) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 1062924286097981448) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 107212048302096) (lf 9002902918560800620594) (lf 14161240211)) (node (lf 64324987412501) (lf 113260972589096) (lf 64324987412501) (lf 64324987412501)) (node (lf 5704933397) (lf 1004400584444756004) (lf 5704933397) (lf 5704933397)) (node (lf 8121131065) (lf 846770192460890124) (lf 8121131065) (lf 8121131065))) (node (node (lf 85837127663780156267462668) (lf 756683904919994384) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665754) (lf 16643981364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 122607894986800) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 6789140490831622602772) (lf 2105567) (lf 2105567)))) (node (node (node (lf 872488965) (lf 3162419) (lf 8707664933691781955620) (lf 872488965)) (node (lf 6715398561535624495238) (lf 819747494782369816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940565910645915652) (lf 105015709261880) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 945864779774967878) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167620109) (lf 3277149) (lf 891813885987192880) (lf 5167620109)) (node (lf 131403384971431) (lf 10469408796) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523139655) (lf 122609640030220) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 7674593206973476683784) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848892909928580) (lf 13087604776) (lf 8707746009480191049784) (lf 954848892909928580)) (node (lf 30239992635415) (lf 819750797209681966) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 990896932388569124) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980598971) (lf 115454224236556) (lf 16980598971) (lf 16980598971))) (node (node (lf 270351) (lf 9150287701274697891856) (lf 270351) (lf 270351)) (node (lf 1548349) (lf 9150449853951027707962) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 129757338239024) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034753) (lf 882786895388868628) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 882795696851320965) (lf 3350935) (lf 9002893903664964468772) (lf 882795696851320965)) (node (lf 10920724719606218145800) (lf 1135002771930857496) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027382981) (lf 1004400582565707784) (lf 14027382981) (lf 14027382981)) (node (lf 16040960235) (lf 1062960569982378058) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 1062957271447273520) (lf 7600842263877932630150)) (node (lf 62126769446959) (lf 10469900316) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092016033906830) (lf 1004400583371014164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 8707745983091911983112) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1677910025) (lf 13087719478) (lf 7453376421863937851452) (lf 1677910025)) (node (lf 35737953558581) (lf 136351119769646) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 882810541465698342) (lf 1761367) (lf 1761367)) (node (lf 139105067245757) (lf 990893079265738764) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564827) (lf 9150368766067990708240) (lf 1564827) (lf 1564827)) (node (lf 8389107765) (lf 117660629778496) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 1099000916571226162) (lf 876645) (lf 876645)) (node (lf 3260681) (lf 9002839851673342902292) (lf 3260681) (lf 3260681)))) (node (node (node (lf 22541129293831) (lf 3227975) (lf 936839987327270950) (lf 22541129293831)) (node (lf 129204361715851) (lf 1116992771199516696) (lf 129204361715851) (lf 129204361715851)) (node (lf 99740291233316286277107722) (lf 1062924286098661384) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554371817700) (lf 1098993770618060882) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114359947894926) (lf 3391869) (lf 1098999263142838320) (lf 114359947894926)) (node (lf 133603213631667) (lf 7600878305864728363048) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953392339) (lf 945837291984273428) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513980628) (lf 846766893925957644) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14698127515) (lf 13826023502) (lf 9003002007648207601732) (lf 14698127515)) (node (lf 35737953443865) (lf 1135012667535654964) (lf 35737953443865) (lf 35737953443865)) (node (lf 1549304248285167640) (lf 1004403883382341674) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 9445872513900345000124) (lf 909835981346619404) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12953329809) (lf 837748703044780048) (lf 12953329809) (lf 12953329809)) (node (lf 516143) (lf 1117010363385823308) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 1098983324787834936) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 7231871364596804927524) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 936838887815643172) (lf 1204357)) (node (lf 30239321546759) (lf 136349106503696) (lf 30239321546759) (lf 30239321546759)) (node (lf 565315) (lf 119861129461846) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 945863680263340100) (lf 15906676901) (lf 15906676901))) (node (node (lf 80396297311661228071944203) (lf 3342675) (lf 8707809052178392956970) (lf 80396297311661228071944203)) (node (lf 7315365937) (lf 917528) (lf 7315365937) (lf 7315365937)) (node (lf 51132727140421) (lf 122608163454988) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577380161132323242032) (lf 6789068426640514777096) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 29139004497941) (lf 117660831105048) (lf 8707854092572713254962) (lf 29139004497941)) (node (lf 31339638464533) (lf 117659019165736) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 1004406082002976804) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130745) (lf 936842186350477324) (lf 16712130745) (lf 16712130745))) (node (node (lf 121508719730843) (lf 864770297587499024) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001394393267) (lf 105565330604086) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398294557) (lf 107758515421232) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 7674584206371291693076) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 7674674287159932289060) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 954855485616750616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 129755190755423) (lf 1630279) (lf 1630279)) (node (lf 2040039) (lf 1004423676470984774) (lf 2040039) (lf 2040039))) (node (node (lf 5301723147) (lf 3162467) (lf 990893079265738800) (lf 5301723147)) (node (lf 1071961176664260774) (lf 9150422815860589019164) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912858300559) (lf 129757338238988) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315731) (lf 828737101985349640) (lf 16846315731) (lf 16846315731))) (node (node (lf 116558702747780) (lf 107215269134388) (lf 8117504242315940200504) (lf 116558702747780)) (node (lf 101717107957911) (lf 7822284274044454305838) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 1098983323445657636) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250171) (lf 828760191729549324) (lf 16846250171) (lf 16846250171))) (node (node (lf 778267) (lf 756683907336044560) (lf 778267) (lf 778267)) (node (lf 33539064504349) (lf 117660227125306) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510666338460) (lf 1004403883919212594) (lf 121510666338460) (lf 121510666338460)) (node (lf 17249018049) (lf 1062930883168043028) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 8117477209723059650596) (lf 2617368583)) (node (lf 12416524455) (lf 113254932578328) (lf 12416524455) (lf 12416524455)) (node (lf 14027382921) (lf 882810539452432392) (lf 14027382921) (lf 14027382921)) (node (lf 16040943819) (lf 1099000918181838922) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 3309941) (lf 936859778536783920) (lf 26939175837705)) (node (lf 7583703081) (lf 783718699239850024) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434513) (lf 1004406080929234964) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187076642734132) (lf 81367081844748) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3825410069) (lf 107215269232704) (lf 7453376426261984362564) (lf 3825410069)) (node (lf 35737953558569) (lf 864791188308672564) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 936839988334166054) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719085) (lf 891816085010481164) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826967) (lf 79169937899536) (lf 1826967) (lf 1826967)) (node (lf 139101174472891) (lf 138551351017536) (lf 139101174472891) (lf 139101174472891)) (node (lf 942183) (lf 891817741928415288) (lf 942183) (lf 942183)) (node (lf 3440907) (lf 7748515297854340235284) (lf 3440907) (lf 3440907)))) (node (node (node (lf 9740061023700435124228) (lf 3162443) (lf 7674728331454972461094) (lf 9740061023700435124228)) (node (lf 1053944578863022218) (lf 963875879145439256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129207314768011) (lf 81370235961356) (lf 129207314768011) (lf 129207314768011)) (node (lf 138554371817700) (lf 1062972122370768988) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3422724115) (lf 3506557) (lf 7453313365971596410930) (lf 3422724115)) (node (lf 1089971177395601554) (lf 102265856147496) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120410819158163) (lf 1004423673115541524) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 936838887815544844) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 1117009268907638868) (lf 8707809069770579001418) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 7516815412) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104575551798932480008470554) (lf 1004411579963850794) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056879) (lf 945866977925742604) (lf 1056879) (lf 1056879))) (node (node (lf 417827) (lf 105562780467216) (lf 417827) (lf 417827)) (node (lf 1564847) (lf 16643981388) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1004410481660166204) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 6567806592340562624548) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1098968476816900132) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 783712100156669976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 14630649946) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1062957271447494724) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3277145) (lf 882803388063301680) (lf 13624369291)) (node (lf 7315169293) (lf 138546787516440) (lf 7315169293) (lf 7315169293)) (node (lf 51132727140365) (lf 108858027065356) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577380161132188794928) (lf 738665108900970504) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 83418980732527781374738436) (lf 107212853313564) (lf 7674692312553558081592) (lf 83418980732527781374738436)) (node (lf 64325524299813) (lf 138549740404776) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241820693) (lf 891817740586237988) (lf 6241820693) (lf 6241820693)) (node (lf 17249018041) (lf 1098971775351734284) (lf 17249018041) (lf 17249018041))) (node (node (lf 121508719730837) (lf 79172353589264) (lf 121508719730837) (lf 121508719730837)) (node (lf 102816351084699) (lf 113261912113206) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556749) (lf 114362027737136) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023615) (lf 6789149498030877360148) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 7674692301558441803812) (lf 4630683653)) (node (lf 22542605918217) (lf 1116985074618007576) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504384708614) (lf 1004384089891045384) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16711983273) (lf 1098987168514957382) (lf 16711983273) (lf 16711983273))) (node (node (lf 9731956871) (lf 3539303) (lf 936852081955274800) (lf 9731956871)) (node (lf 3288719401) (lf 9298023790048298139676) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717255) (lf 738671709124853780) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 1062924286098276360) (lf 2007157) (lf 2007157))) (node (node (lf 3691175955) (lf 119859854393396) (lf 9002956965054864048184) (lf 3691175955)) (node (lf 100617327796375) (lf 11677564974) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206549) (lf 105014500917286) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329366109) (lf 945853783786012684) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614215221262) (lf 783705503489703952) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570860061) (lf 12885524544) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 1004413779524010034) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 7305712375291212873748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 9002956954059747770404) (lf 11208302727)) (node (lf 11342749833) (lf 7516618776) (lf 11342749833) (lf 11342749833)) (node (lf 1712265) (lf 909832137216704520) (lf 1712265) (lf 1712265)) (node (lf 15772246187) (lf 1062963868517261392) (lf 15772246187) (lf 15772246187))) (node (node (lf 82208726765350394861289480) (lf 3408249) (lf 945870276460675120) (lf 82208726765350394861289480)) (node (lf 62126769446953) (lf 819747494782468136) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396716465226540220432) (lf 891817739512496148) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 139104933028069) (lf 909808493555515404) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269787) (lf 105564055928896) (lf 8117477227315245695044) (lf 1269787)) (node (lf 66524279136297) (lf 1116992771199516724) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553853078) (lf 1062972118746890278) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224653501) (lf 1062952873400696844) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214830105) (lf 7084369458605781860368) (lf 2214830105) (lf 2214830105)) (node (lf 138551351550138) (lf 981897974504865868) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892581) (lf 936853738202202168) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 9002902902068126203924) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92918464454791) (lf 3457357) (lf 846770192460939306) (lf 92918464454791)) (node (lf 3288686605) (lf 1135012667535654936) (lf 3288686605) (lf 3288686605)) (node (lf 1053962173196812426) (lf 122606552645644) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211047) (lf 1099008066416705644) (lf 7584211047) (lf 7584211047))) (node (node (lf 82814444134824463330082835) (lf 3408255) (lf 7453331380370105925682) (lf 82814444134824463330082835)) (node (lf 31339638579237) (lf 864783494948585512) (lf 31339638579237) (lf 31339638579237)) (node (lf 8043744303020015894674) (lf 1099000914557960212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 1098968476816801804) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 14631067738) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184553) (lf 981901273039798324) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733439131) (lf 1004418177033715754) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007711) (lf 1062963868517138444) (lf 1007711) (lf 1007711))) (node (node (lf 1466531) (lf 954842291477512208) (lf 1466531) (lf 1466531)) (node (lf 96718788228421268288241712) (lf 116562057658446) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852630117) (lf 1004417078730031164) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 7305676355290286866468) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 9002776810074652622884) (lf 155653)) (node (lf 6778429477) (lf 113259361976336) (lf 6778429477) (lf 6778429477)) (node (lf 141300197728441) (lf 138552290541646) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 1099000917242314812) (lf 6778560549) (lf 6778560549))) (node (node (lf 756683911430455428) (lf 3211601) (lf 7305739408983605051434) (lf 756683911430455428)) (node (lf 4093992973) (lf 963883575726948376) (lf 4093992973) (lf 4093992973)) (node (lf 44535388921869) (lf 6375735308) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 828737101985054728) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 10939924496) (lf 7748515314347014651954) (lf 12013723795)) (node (lf 64325524299827) (lf 92366493548584) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241820755) (lf 90166329212964) (lf 6241820755) (lf 6241820755)) (node (lf 16577650871) (lf 93461709930508) (lf 16577650871) (lf 16577650871))) (node (node (lf 85835946946058649289785356) (lf 16644595832) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064487979) (lf 14362001460) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 105015306240048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 6272631656766815633428) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597587) (lf 3408175) (lf 7453286336677250744356) (lf 1597587)) (node (lf 100616656707719) (lf 85769423388696) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940565911115702338) (lf 122604673818632) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892551) (lf 1004413780866187334) (lf 1892551) (lf 1892551))) (node (node (lf 1946296333) (lf 3539291) (lf 1098976173398310960) (lf 1946296333)) (node (lf 91277957943850287122169870) (lf 783712104586002460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59929625468941) (lf 114355585286156) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 8707601867903835865096) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108525670547) (lf 11274616867) (lf 7674728341350577111096) (lf 117108525670547)) (node (lf 1499191) (lf 95665028235310) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 1004417077119418404) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 108856349163532) (lf 16980599027) (lf 16980599027))) (node (node (lf 990895282651873428) (lf 7822122127965194256400) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9224227824150620029082) (lf 1116992771199991862) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839352759550854397980) (lf 122610311200816) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 8658067569) (lf 801722100888240148) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074183301) (lf 3440955) (lf 7674728330355460833316) (lf 11074183301)) (node (lf 26940786647049) (lf 11677319192) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503909063) (lf 1004393985495842824) (lf 15503909063) (lf 15503909063)) (node (lf 7315742795) (lf 990902981514461258) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222791) (lf 3457393) (lf 936856480001851440) (lf 11745222791)) (node (lf 26941189333009) (lf 954848890426392604) (lf 26941189333009) (lf 26941189333009)) (node (lf 8191291231262545068174) (lf 81370236190740) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528305913909) (lf 8707691939896383438856) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642887) (lf 138551552344116) (lf 7748515319844572790844) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 117659421818926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 828753597277077542) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852675792886373586534460) (lf 909828284765110284) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826977) (lf 7822203192758487072784) (lf 1826977) (lf 1826977)) (node (lf 8389140541) (lf 116561118134336) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 1062947375842844722) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 6936804515414115024916) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 846767993437683750) (lf 13356032135)) (node (lf 7181033515) (lf 954863182198259736) (lf 7181033515) (lf 7181033515)) (node (lf 99740291233317385855918146) (lf 990896930509520904) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8389533805) (lf 1004423677276291154) (lf 8389533805) (lf 8389533805))) (node (node (lf 87970662170760) (lf 3187075) (lf 1062964968028782640) (lf 87970662170760)) (node (lf 92487031301390908245950482) (lf 92366493351976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102157552558725185994768402) (lf 1004413777510744084) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863588) (lf 90163174998028) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537361555) (lf 1597516) (lf 8707809066472044118084) (lf 10537361555)) (node (lf 31339638497305) (lf 12885426228) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120868889) (lf 122606955397162) (lf 8120868889) (lf 8120868889)) (node (lf 139104127525053) (lf 990899676335603724) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4362346513) (lf 7084387473004291375120) (lf 4362346513) (lf 4362346513)) (node (lf 532543) (lf 1135023662652096588) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1004423675531460664) (lf 1925351) (lf 1925351)) (node (lf 3424531) (lf 8707854076080038838292) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 882795691481890852) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 117657408552976) (lf 125355399856260) (lf 125355399856260)) (node (lf 1153027620231151776) (lf 14227996756) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876133) (lf 1004413780731969604) (lf 1876133) (lf 1876133))) (node (node (lf 5033271307) (lf 3227987) (lf 8707755008982864412714) (lf 5033271307)) (node (lf 3288637453) (lf 14362001432) (lf 3288637453) (lf 3288637453)) (node (lf 59929625469003) (lf 122607492284428) (lf 59929625469003) (lf 59929625469003)) (node (lf 1076488969238724782) (lf 6051198663690790535176) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161436819) (lf 13086654488) (lf 7748542335944778924082) (lf 14161436819)) (node (lf 33538930286629) (lf 7896161319033439420456) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995625029) (lf 860288694903832612) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 882798990016725004) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736230924) (lf 783705503086870544) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550600218) (lf 16912449588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 105015977410608) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 6936714443421567451156) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 9002812838871671652388) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 864783491727163416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943859833552900) (lf 105015977697340) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 1004418178912763974) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000833945388945089052676) (lf 3293533) (lf 909828284765110320) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 85769423585308) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465358) (lf 120952655151116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 6789167505832317108232) (lf 16443662515) (lf 16443662515))) (node (node (lf 116558702747794) (lf 107213658914856) (lf 9002893914660080746552) (lf 116558702747794)) (node (lf 93696104730989123407855638) (lf 102266258800686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206611) (lf 1004423674189283364) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315739) (lf 120952453464076) (lf 16846315739) (lf 16846315739))) (node (node (lf 778273) (lf 6420223621556246741008) (lf 778273) (lf 778273)) (node (lf 35738222026805) (lf 12482871354) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766813) (lf 134153237332016) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969217) (lf 909808493555744788) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3375425) (lf 8707755005684329529380) (lf 1105927)) (node (lf 101716168335525) (lf 100059182432280) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630405) (lf 860288693024784392) (lf 1630405) (lf 1630405)) (node (lf 16846266603) (lf 1062972121162809418) (lf 16846266603) (lf 16846266603))) (node (node (lf 1187857) (lf 3178869) (lf 1098986069003108400) (lf 1187857)) (node (lf 62125695688721) (lf 136349911810076) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 860288693830090772) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582258228) (lf 8707854069482969071624) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3825410071) (lf 878307492936286266) (lf 7748542341442337062972) (lf 3825410071)) (node (lf 31339772813353) (lf 138550143057966) (lf 31339772813353) (lf 31339772813353)) (node (lf 5839151175) (lf 882796792805621798) (lf 5839151175) (lf 5839151175)) (node (lf 139105067180253) (lf 1062950674377408524) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1826971) (lf 9297942718657935556624) (lf 1826971) (lf 1826971)) (node (lf 68723570810909) (lf 119859653066816) (lf 68723570810909) (lf 68723570810909)) (node (lf 942181) (lf 1004406083345154104) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 7674692292762348781588) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666230281) (lf 3260743) (lf 1062940778772693030) (lf 22541666230281)) (node (lf 837765199679471754) (lf 102262098051096) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291233317385788735498) (lf 1098983321566609416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817700) (lf 1098993765584724050) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 936836693155233928) (lf 3416479) (lf 1099008059235991600) (lf 936836693155233928)) (node (lf 133602945163411) (lf 100066832859176) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605092925651) (lf 1004418175557320724) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982748884) (lf 882795691481792524) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12550627475) (lf 981901280086278228) (lf 9003074065242245660740) (lf 12550627475)) (node (lf 66524816023593) (lf 116553870311476) (lf 66524816023593) (lf 66524816023593)) (node (lf 189124053729304) (lf 882810541734133802) (lf 189124053729304) (lf 189124053729304)) (node (lf 9445872513899808129212) (lf 1062958370958917644) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 105563922071696) (lf 864770298393133072) (lf 105563922071696) (lf 105563922071696)) (node (lf 1581247) (lf 14630469708) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1098979471933562936) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 7674593222366639472676) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 945846087204601892) (lf 1335429)) (node (lf 56628540153895) (lf 138548129792016) (lf 56628540153895) (lf 56628540153895)) (node (lf 581699) (lf 14362214486) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1004418178778546244) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3424599) (lf 9002956957358282653738) (lf 11476787339)) (node (lf 7315267597) (lf 16643981336) (lf 7315267597) (lf 7315267597)) (node (lf 59928820162629) (lf 107764957872140) (lf 59928820162629) (lf 59928820162629)) (node (lf 13577312605488510795824) (lf 8707529810309797806088) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46731190542357) (lf 1335320) (lf 9003074055346641010738) (lf 46731190542357)) (node (lf 64325255864357) (lf 119858042454056) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158293) (lf 882810541331480612) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018101) (lf 945849385739436044) (lf 17249018101) (lf 17249018101))) (node (node (lf 103914654638229) (lf 927820693310210064) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399583387) (lf 864791191529979958) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605901) (lf 122608700391472) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056383) (lf 7748371182666264117268) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 7748461263454904713252) (lf 2483134469)) (node (lf 1384489) (lf 963862685005709336) (lf 1384489) (lf 1384489)) (node (lf 12027736550504854511682) (lf 74773166129160) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16711999657) (lf 1062958370959122502) (lf 16711999657) (lf 16711999657))) (node (node (lf 5301723143) (lf 3260771) (lf 1062950674377408560) (lf 5301723143)) (node (lf 1071961176664260750) (lf 7822284264148849655836) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405666967751) (lf 134148203995148) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 846751500763267080) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 13086851124) (lf 8707800052675719594040) (lf 1237015)) (node (lf 135802102669491) (lf 105564793733166) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319253) (lf 1098968476817285156) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846119099) (lf 882803388063301644) (lf 16846119099) (lf 16846119099))) (node (node (lf 778263) (lf 92368640737296) (lf 778263) (lf 778263)) (node (lf 68723570860085) (lf 119859250413626) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135028616763703452) (lf 1004406082942500914) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304157634752) (lf 1098959680723877908) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 8707773020082839044132) (lf 4765048839)) (node (lf 11342766217) (lf 116553870114840) (lf 11342766217) (lf 11342766217)) (node (lf 1630345) (lf 882780300131205128) (lf 1630345) (lf 1630345)) (node (lf 16040943787) (lf 945870277333106768) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3342709) (lf 990902974870536240) (lf 44531361882121)) (node (lf 4362477585) (lf 7822203205952626606120) (lf 4362477585) (lf 4362477585)) (node (lf 62127843418129) (lf 882810540257738772) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104933028083) (lf 828743699054886924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2214797321) (lf 927848738507571264) (lf 8707755023276515573828) (lf 2214797321)) (node (lf 35737953558553) (lf 954863182198259764) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951430) (lf 1004417077253636134) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719069) (lf 909830483788398604) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564815) (lf 954842291477315600) (lf 1564815) (lf 1564815)) (node (lf 139100906021021) (lf 1116998268758130752) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 1004411580903374904) (lf 942187) (lf 942187)) (node (lf 3490059) (lf 8117450179329202356244) (lf 3490059) (lf 3490059)))) (node (node (node (lf 9740061028098481635332) (lf 3195211) (lf 8707745999584586399782) (lf 9740061028098481635332)) (node (lf 8633913991695749628042) (lf 12885426200) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053962173398212802) (lf 122605478772748) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16913375460) (lf 1098999263142862940) (lf 16913375460) (lf 16913375460))) (node (node (lf 5570207763) (lf 3539325) (lf 7748461271151486107698) (lf 5570207763)) (node (lf 1089973376418857106) (lf 864783492532666408) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 133605361377491) (lf 1062930883168428052) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 945846087204503564) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698373275) (lf 1135023667417153620) (lf 8707854105766852788298) (lf 14698373275)) (node (lf 106115288719529) (lf 138546787221556) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608357357961242) (lf 909820589593149482) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 990902974870536204) (lf 1056863) (lf 1056863))) (node (node (lf 1351843) (lf 864770300809052176) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 16912449612) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1004411581171810364) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 6789167521225479897124) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 6789203550022498926628) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 85765396856856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 136354072559706) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1062972120760156228) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3293529) (lf 909824986230177840) (lf 13624500363)) (node (lf 7315365901) (lf 92369446043676) (lf 7315365901) (lf 7315365901)) (node (lf 59928820162573) (lf 122608834625548) (lf 59928820162573) (lf 59928820162573)) (node (lf 1990771) (lf 6567779555349635563528) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371656237074) (lf 10469269532) (lf 8117414170323392626744) (lf 83418980840616371656237074)) (node (lf 64325524299797) (lf 1116985074618597416) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852433477) (lf 1004411579561197604) (lf 7852433477) (lf 7852433477)) (node (lf 1153058410315284664) (lf 97859890708492) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 846764701413228692) (lf 1116971880478343184) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 138001260109995) (lf 117659958689846) (lf 138001260109995) (lf 138001260109995)) (node (lf 51132995575837) (lf 114355585286192) (lf 51132995575837) (lf 51132995575837)) (node (lf 1958111) (lf 765693303735009300) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 8117414159328276348964) (lf 4630814725)) (node (lf 31339370061863) (lf 95661001654296) (lf 31339370061863) (lf 31339370061863)) (node (lf 98531217821735768159698950) (lf 860277697908342792) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876137) (lf 1099000917913403462) (lf 1876137) (lf 1876137))) (node (node (lf 11745239183) (lf 3285391) (lf 990895278289027120) (lf 11745239183)) (node (lf 4362477615) (lf 954848888547278876) (lf 4362477615) (lf 4362477615)) (node (lf 113813078204559) (lf 1004392886789505044) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306159669) (lf 1098953083654111240) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5838921751) (lf 1335348) (lf 8707854095871248138296) (lf 5838921751)) (node (lf 135801968418983) (lf 95665028431918) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 122606686961702) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672658419804) (lf 1062947375842476044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319067) (lf 6715398548333900709904) (lf 1319067) (lf 1319067)) (node (lf 4362575925) (lf 105560633081920) (lf 4362575925) (lf 4362575925)) (node (lf 778331) (lf 936846585403932722) (lf 778331) (lf 778331)) (node (lf 3260675) (lf 7674647256766074994708) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 8707854084876131860516) (lf 13355786375)) (node (lf 12416524425) (lf 136347495333912) (lf 12416524425) (lf 12416524425)) (node (lf 114362498449544) (lf 1004413776705437704) (lf 114362498449544) (lf 114362498449544)) (node (lf 9224444023324234301610) (lf 1062972121565462608) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82209907429036952849072140) (lf 3424633) (lf 990906273405468720) (lf 82209907429036952849072140)) (node (lf 62125695639569) (lf 864783491727261736) (lf 62125695639569) (lf 62125695639569)) (node (lf 14027448465) (lf 891794096455729172) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 945837291111350284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3959660571) (lf 107215269527616) (lf 8707773037675025088580) (lf 3959660571)) (node (lf 66524279136281) (lf 954865381221548084) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 1098983323579875366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224522429) (lf 891820483057057804) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2214830097) (lf 819734302119346192) (lf 2214830097) (lf 2214830097)) (node (lf 1135012671898730652) (lf 13825065036) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 936849883938816056) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 8117477200926966628372) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9731907719) (lf 3408207) (lf 882798990016774186) (lf 9731907719)) (node (lf 7315267627) (lf 116553870311448) (lf 7315267627) (lf 7315267627)) (node (lf 8634058124478159274122) (lf 122606686879756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 666607512983797768) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 3473791) (lf 7674692309255023198258) (lf 10134659219)) (node (lf 31339638579221) (lf 9150449844055423057960) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929188018558074372242) (lf 860278799299035172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 91262686642188) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 14631329882) (lf 33537050976269) (lf 33537050976269)) (node (lf 105565532897448) (lf 14227767348) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003542139083) (lf 1004423674591936554) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 1062964968028782604) (lf 974959) (lf 974959))) (node (node (lf 1351717) (lf 9664299024) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241696) (lf 117661569302606) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 1004418178241675324) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 7674611236765148987428) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 801730896981262372) (lf 90119)) (node (lf 88255274414891845003001860) (lf 7896161305839299887120) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 869299194305118368) (lf 8043744303011894837332) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1941733) (lf 891820484734795844) (lf 1941733) (lf 1941733))) (node (node (lf 1138699) (lf 3244369) (lf 7748461266753439596586) (lf 1138699)) (node (lf 7315365931) (lf 13825064984) (lf 7315365931) (lf 7315365931)) (node (lf 51132458688581) (lf 14965669900) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 882780298318807048) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 13087408144) (lf 9002893911361545863218) (lf 14161207443)) (node (lf 29140480991253) (lf 1116985074618302504) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933445) (lf 122606552743972) (lf 5704933445) (lf 5704933445)) (node (lf 9150697582724241866934) (lf 801734195516096524) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280084) (lf 16913031292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 67624059232307) (lf 14630469684) (lf 67624059232307) (lf 67624059232307)) (node (lf 8191345281055680184474) (lf 122607492284464) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 738671705970737172) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3440943) (lf 7674647265562168016932) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 1116978477548142616) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953868503918561476612) (lf 105013293342740) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892519) (lf 936857580520210502) (lf 1892519) (lf 1892519))) (node (node (lf 42333143965709) (lf 3178845) (lf 846777889042399280) (lf 42333143965709)) (node (lf 91277957943850287122137102) (lf 864776894657495068) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 122609505796108) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 9002749773083725561864) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670533) (lf 11275624488) (lf 7748515317645549535288) (lf 117108525670533)) (node (lf 31339772796967) (lf 7084369475098456277038) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045589) (lf 945860936114782244) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 111055640854540) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282853224596) (lf 85771570872336) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 9224227824150619963546) (lf 7822284280641524072506) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105181121517887267174711324) (lf 129755190755376) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8658067521) (lf 828743699055116308) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 8117450188125295378468) (lf 13221666949)) (node (lf 31338833158153) (lf 95665028186136) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023109831) (lf 122604673695752) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 990902975072010314) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706439) (lf 3482023) (lf 945863679390810160) (lf 13892706439)) (node (lf 62125695688745) (lf 117658213859356) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092566125297806) (lf 122605479002132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329300533) (lf 9002839845076273135624) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14429905047) (lf 954870335600754742) (lf 8117450201319434911804) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 119858445107246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 1004403883113906214) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067245805) (lf 936849882931986444) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269911) (lf 95667175669776) (lf 1269911) (lf 1269911)) (node (lf 68723839311901) (lf 954868681635692608) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 1062972119552196658) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 8117396136133673811988) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 882796790993518630) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 12214255640) (lf 102816082649227) (lf 102816082649227)) (node (lf 99739700883462732043010058) (lf 990866691188293640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194637) (lf 1062964968028889170) (lf 7584194637) (lf 7584194637))) (node (node (lf 936836693155233928) (lf 3219847) (lf 1098993765584617520) (lf 936836693155233928)) (node (lf 92487031319405306755432466) (lf 7084369471799921393704) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438002440724053245970) (lf 936830092729516052) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863572) (lf 801730896981164044) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10537361547) (lf 138551552344140) (lf 9002956971651933814852) (lf 10537361547)) (node (lf 66524279119913) (lf 105560632983604) (lf 66524279119913) (lf 66524279119913)) (node (lf 189124053745748) (lf 1004400584847409194) (lf 189124053745748) (lf 189124053745748)) (node (lf 9445872513900345131228) (lf 1062957271447273484) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10805813393) (lf 837748700628860944) (lf 10805813393) (lf 10805813393)) (node (lf 516155) (lf 981902372551442508) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 1062954527768805432) (lf 1990887) (lf 1990887)) (node (lf 3490067) (lf 9003001981259928535060) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 891802890870849572) (lf 1106053)) (node (lf 1368103) (lf 119856431841296) (lf 1368103) (lf 1368103)) (node (lf 1153027620231119008) (lf 136353669906516) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443613413) (lf 936856481008582724) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3277139) (lf 9002902914162754109482) (lf 2885804043)) (node (lf 7315267621) (lf 1117010363385823256) (lf 7315267621) (lf 7315267621)) (node (lf 51132458688525) (lf 122607894986764) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722499121) (lf 666607514862911496) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7748434236364146507923) (lf 116561319460888) (lf 9002920932959310135346) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 116559507521576) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045651) (lf 1004403882979688484) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130805) (lf 891806189405683724) (lf 16712130805) (lf 16712130805))) (node (node (lf 103914386186389) (lf 79168327057424) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399648939) (lf 138546787516468) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 122608163455024) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 7231862348601457147924) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 6936804524210208047140) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 92364077334552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295801989) (lf 107764958093380) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 990900782491205702) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154255887) (lf 3318163) (lf 936849882931986480) (lf 3154255887)) (node (lf 131403384938639) (lf 1134992876326256668) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300615) (lf 122610311200780) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 8707628889501600137224) (lf 16577880275) (lf 16577880275))) (node (node (lf 116558232961156) (lf 11678277678) (lf 8117477220718175928376) (lf 116558232961156)) (node (lf 93696104730989123407757334) (lf 837765195719196718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330785941) (lf 1062939679261450276) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315707) (lf 129749620228108) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 756683905725431824) (lf 221207) (lf 221207)) (node (lf 4362575931) (lf 113262180548666) (lf 4362575931) (lf 4362575931)) (node (lf 139103053717661) (lf 134148203995184) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050873) (lf 936830091722620948) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 9002902910864219226148) (lf 2617319431)) (node (lf 11342766245) (lf 105557411659800) (lf 11342766245) (lf 11342766245)) (node (lf 13356277897) (lf 1004403881100640264) (lf 13356277897) (lf 13356277897)) (node (lf 15906726091) (lf 1098989372571549770) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 3195253) (lf 936857579513495600) (lf 26939175854093)) (node (lf 4362477609) (lf 138548935098396) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434573) (lf 828743701672427540) (lf 62127843434573) (lf 62127843434573)) (node (lf 112434528969722038816768052) (lf 738671705165299724) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 31337759285257) (lf 13087752250) (lf 8117477222917199183932) (lf 31337759285257)) (node (lf 31339772813337) (lf 1116988373153480750) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038389123694614) (lf 1004410480183771174) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139105067180221) (lf 1098979471933243404) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1237135) (lf 819734300642934800) (lf 1237135) (lf 1237135)) (node (lf 8389107741) (lf 12885819456) (lf 8389107741) (lf 8389107741)) (node (lf 827427) (lf 882806688410271800) (lf 827427) (lf 827427)) (node (lf 3326217) (lf 9002857866071852417044) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79790579942186610048679940) (lf 3293511) (lf 1098969576328527910) (lf 79790579942186610048679940)) (node (lf 1053944579064422562) (lf 105558217064472) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314800843) (lf 1098953083654496264) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906717924) (lf 1099000918718709842) (lf 15906717924) (lf 15906717924))) (node (node (lf 114359947894920) (lf 3441021) (lf 6936804531906789441586) (lf 114359947894920)) (node (lf 837769598262853778) (lf 819747498674798632) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 118211795902611) (lf 990896931314827284) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 891802890870751244) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 14228414548) (lf 8707773038774536716358) (lf 14698111123)) (node (lf 66524816023577) (lf 117653516156980) (lf 66524816023577) (lf 66524816023577)) (node (lf 1794139) (lf 882798991828877354) (lf 1794139) (lf 1794139)) (node (lf 9335178535360133824700) (lf 1098987168514752524) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 303139) (lf 7822284257551779889168) (lf 303139) (lf 303139)) (node (lf 1564859) (lf 119854284357708) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1099000916973879352) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 8707610890496253411364) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 990882084149395492) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1116971880479064080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 136353804124246) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 990899676537126980) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3178841) (lf 828760191729549360) (lf 13624270987)) (node (lf 4093943821) (lf 16912449560) (lf 4093943821) (lf 4093943821)) (node (lf 44535388872717) (lf 107758515421196) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279995991998988336) (lf 9002677715489687502856) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 46732801155093) (lf 1597464) (lf 7231970454783723536440) (lf 46732801155093)) (node (lf 64325255864341) (lf 11275206696) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820741) (lf 882795693293994020) (lf 6241820741) (lf 6241820741)) (node (lf 141303956283577) (lf 990885382684229644) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506840682645) (lf 954842291477086224) (lf 121506840682645) (lf 121506840682645)) (node (lf 138001394393259) (lf 9150449851752004452406) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398229021) (lf 108858027065392) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023663) (lf 8707601874500905631764) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 8707691955289546227748) (lf 4630618117)) (node (lf 26940786663461) (lf 11274616856) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027664488512300269574) (lf 860268901815189512) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892521) (lf 1062972120894373958) (lf 1892521) (lf 1892521))) (node (node (lf 5301985295) (lf 3309923) (lf 1098979471933243440) (lf 5301985295)) (node (lf 1071961176664227982) (lf 105563585773596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858267791) (lf 134155384815628) (lf 114912858267791) (lf 114912858267791)) (node (lf 16309182643) (lf 882780298319101960) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 116561319460916) (lf 9002947957855609290808) (lf 3691192343)) (node (lf 101717107859607) (lf 864786793483468846) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 1099000915631702052) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298289549712696230074) (lf 891810587452260364) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 516111) (lf 756683909751963664) (lf 516111) (lf 516111)) (node (lf 4094124061) (lf 12483166266) (lf 4094124061) (lf 4094124061)) (node (lf 138553297944732) (lf 1004410480989077554) (lf 138553297944732) (lf 138553297944732)) (node (lf 3162371) (lf 6936777493816350752788) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 8707800041680603316260) (lf 9597689991)) (node (lf 101716168319113) (lf 117653515960344) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712325) (lf 1004410478170505224) (lf 1712325) (lf 1712325)) (node (lf 16846250187) (lf 1004418179583852624) (lf 16846250187) (lf 16846250187))) (node (node (lf 44533509398541) (lf 3252619) (lf 1062960569982206000) (lf 44533509398541)) (node (lf 7583834161) (lf 95668786282536) (lf 7583834161) (lf 7583834161)) (node (lf 1513271052884099148) (lf 882786897200971796) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 136905641320661) (lf 882786895388639244) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3825410057) (lf 981891934036115520) (lf 7674755369545411149892) (lf 3825410057)) (node (lf 66524816023607) (lf 12214255668) (lf 66524816023607) (lf 66524816023607)) (node (lf 999917328870719638) (lf 1004418176765280294) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224719037) (lf 945859281344233484) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1826959) (lf 9664102416) (lf 1826959) (lf 1826959)) (node (lf 139101174472861) (lf 954876376337989708) (lf 139101174472861) (lf 139101174472861)) (node (lf 942115) (lf 909832140437930040) (lf 942115) (lf 942115)) (node (lf 3326221) (lf 8707745989688981749780) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740061028098951421958) (lf 3244363) (lf 8707800042780114944038) (lf 9740061028098951421958)) (node (lf 3288686629) (lf 105560632983576) (lf 3288686629) (lf 3288686629)) (node (lf 981897982089117834) (lf 105014366601228) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 1099000919389798492) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 3359103) (lf 8707691962986127622194) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 7600923341861002149928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410953375891) (lf 1062972117538930708) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 990882084149297164) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618171440365453450) (lf 14362632278) (lf 9003074068540780544074) (lf 8043618171440365453450)) (node (lf 136902151184567) (lf 963883575726948404) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 936842187357421610) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 1062960569982205964) (lf 1007735) (lf 1007735))) (node (node (lf 1368227) (lf 9150449830861283524624) (lf 1368227) (lf 1368227)) (node (lf 35738222010417) (lf 136347495825484) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 909830485197799484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 6936741473815424745508) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3424553) (lf 6936777502612443775012) (lf 1204363)) (node (lf 100617059377319) (lf 864776894657298456) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 138553095848026) (lf 1663171) (lf 1663171)) (node (lf 13208400242012120989734) (lf 1098986069003329604) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 15944059559947) (lf 3391835) (lf 936846584397054000) (lf 15944059559947)) (node (lf 11068532865974057336844) (lf 783712100559470620) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 59929625468997) (lf 111063492804620) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679251) (lf 6789140484234552836104) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840614172431630340) (lf 10940022812) (lf 8707709980683172020280) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 819750793317351470) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704818709) (lf 909817291058266148) (lf 5704818709) (lf 5704818709)) (node (lf 8389615707) (lf 101158828245004) (lf 8389615707) (lf 8389615707))) (node (node (lf 990879889489084564) (lf 6420169578360718196752) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 138001260109979) (lf 119858981978166) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556701) (lf 122609640030256) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 6789167512429386874900) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 8707709969688055742500) (lf 10000343173)) (node (lf 26940786663433) (lf 819750793317302296) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430101703) (lf 738665112055087112) (lf 14430101703) (lf 14430101703)) (node (lf 2039977) (lf 936859779543466058) (lf 2039977) (lf 2039977))) (node (node (lf 13892722831) (lf 3375473) (lf 1062952873400696880) (lf 13892722831)) (node (lf 3288719377) (lf 10469605404) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717199) (lf 860278798225293332) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329415221) (lf 6789203534629336137736) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12282159251) (lf 548916) (lf 9003074058645175894072) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 113261375242286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 860285396503117862) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792889672658419772) (lf 846777889042399244) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319063) (lf 6862972500923845558288) (lf 1319063) (lf 1319063)) (node (lf 35738221977629) (lf 1116998268757835840) (lf 35738221977629) (lf 35738221977629)) (node (lf 778327) (lf 1004417078058942514) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 7748434233061047418900) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 9003074047650059616292) (lf 11208351879)) (node (lf 828755251310133384) (lf 138546787024920) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663051) (lf 936823495659749384) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1099000918584492112) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849072136) (lf 3449251) (lf 1062963868517138480) (lf 82209907429036952849072136)) (node (lf 62126769446929) (lf 92364077432872) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027440272) (lf 1004411578487455764) (lf 14027440272) (lf 14027440272)) (node (lf 136905641205973) (lf 1062930883167813644) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6107144219) (lf 1135014321366990912) (lf 9002920942854914785348) (lf 6107144219)) (node (lf 35737953542185) (lf 105558217064500) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120885333) (lf 1098969576328912934) (lf 8120885333) (lf 8120885333)) (node (lf 139104664527069) (lf 909834881834975244) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346525) (lf 100065222246416) (lf 4362346525) (lf 4362346525)) (node (lf 138551150198940) (lf 963886874261880908) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990885) (lf 1004417078461595704) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 8707773011286746021908) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92918464454789) (lf 3490127) (lf 936842186350526506) (lf 92918464454789)) (node (lf 4093992997) (lf 117653516156952) (lf 4093992997) (lf 4093992997)) (node (lf 44535388921925) (lf 93464864047116) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210991) (lf 738665108095467528) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 3539327) (lf 9002857882564526833714) (lf 10403094675)) (node (lf 64325255864371) (lf 927833887450169384) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929206032956583854226) (lf 1004393987374891044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 882796790993436684) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 1335408) (lf 51129237020685) (lf 51129237020685)) (node (lf 136352328261814) (lf 116555749425204) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 1062942977796333610) (lf 121510733373595) (lf 121510733373595)) (node (lf 974943) (lf 1098993765584617484) (lf 974943) (lf 974943))) (node (node (lf 3557105701) (lf 79172354015248) (lf 3557105701) (lf 3557105701)) (node (lf 96718788228421268288176160) (lf 119860592590926) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693605) (lf 990895278490615868) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 7748398213060121411620) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155655) (lf 3473695) (lf 828752495148138532) (lf 155655)) (node (lf 125355601207458) (lf 116557896908816) (lf 125355601207458) (lf 125355601207458)) (node (lf 1153027620231151800) (lf 117661971955796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2007269) (lf 1004411581708681284) (lf 2007269) (lf 2007269))) (node (node (lf 1006739467) (lf 3162451) (lf 8117414162626811232298) (lf 1006739467)) (node (lf 7315218445) (lf 14227767320) (lf 7315218445) (lf 7315218445)) (node (lf 59928551710789) (lf 105015306240012) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 990866690986311688) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 89619862257680) (lf 7453376416366379712562) (lf 12013756563)) (node (lf 64324987412517) (lf 7822347321140702724136) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433491) (lf 860285396368900132) (lf 7852433491) (lf 7852433491)) (node (lf 2039929) (lf 828755793682972684) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 1135043458626453624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94902964506261946789871642) (lf 917556) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675162) (lf 105015708942384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 6567779561946705330196) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3506479) (lf 7748434241857140441124) (lf 1089541)) (node (lf 127005875298439) (lf 92362466721816) (lf 127005875298439) (lf 127005875298439)) (node (lf 11953940561512599404548) (lf 105014367084580) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 1004417079401119814) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167521805) (lf 3244381) (lf 882806686598234160) (lf 5167521805)) (node (lf 96218744414351) (lf 954848888547082268) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 115455096930316) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 7231871349203642138632) (lf 16846332147) (lf 16846332147))) (node (node (lf 85771907383428) (lf 11274838056) (lf 8117450199120411656248) (lf 85771907383428)) (node (lf 65424767508531) (lf 100067235512366) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135043605) (lf 1004418176631062564) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 114354578391052) (lf 16980599003) (lf 16980599003))) (node (node (lf 270363) (lf 702640714223419408) (lf 270363) (lf 270363)) (node (lf 9224227823600260169882) (lf 105565599039546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766869) (lf 129749620613168) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034801) (lf 846758097833033748) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 8707745998485074772004) (lf 13221798021)) (node (lf 31339370061833) (lf 1116988373152940056) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486466157489704943750) (lf 860285394489851912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 1004423676739420234) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892968591) (lf 3506545) (lf 990899676335603760) (lf 13892968591)) (node (lf 35737416622097) (lf 119857237147676) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092566125265038) (lf 860285395295158292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329169461) (lf 8117450172732132589576) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870385950048390) (lf 12215148598) (lf 8707746011679214305340) (lf 963870385950048390)) (node (lf 1515577) (lf 11677859886) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 1004406082137194534) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139105067245789) (lf 945857082320945164) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269903) (lf 783705507516235792) (lf 1269903) (lf 1269903)) (node (lf 4094074909) (lf 9150539929242110165056) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 1098976173398679602) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 8707691946493453205524) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3211591) (lf 891803990382477350) (lf 1122313)) (node (lf 129205167055019) (lf 100063074762776) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291179273090748661770) (lf 1004423672310235144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501005) (lf 1062972121699680338) (lf 8389501005) (lf 8389501005))) (node (node (lf 114358941237384) (lf 3375485) (lf 1062970465587003440) (lf 114358941237384)) (node (lf 102816619585683) (lf 819747496258879528) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020455122562727954) (lf 1004417076045676564) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1117027414004498644) (lf 828752495148040204) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12550643867) (lf 13825761358) (lf 8707854102468317904964) (lf 12550643867)) (node (lf 66524279119897) (lf 1116998268757737524) (lf 66524279119897) (lf 66524279119897)) (node (lf 189121772027928) (lf 860288695306485802) (lf 189121772027928) (lf 189121772027928)) (node (lf 9445872513900345131196) (lf 1098986069003108364) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12953329821) (lf 102264245534736) (lf 12953329821) (lf 12953329821)) (node (lf 516151) (lf 14362001484) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1062972119954849848) (lf 1892547) (lf 1892547)) (node (lf 3522835) (lf 6272640672762163413028) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 909817289648767012) (lf 1138821)) (node (lf 30239724216359) (lf 9664593936) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 138552693194836) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 1004417079266902084) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033517067) (lf 3293523) (lf 8707800044979138199594) (lf 5033517067)) (node (lf 4094042125) (lf 14630469656) (lf 4094042125) (lf 4094042125)) (node (lf 59928551710733) (lf 103360468844556) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242064) (lf 6567707497755597504520) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1220629) (lf 117658683621400) (lf 9002956961756329164850) (lf 1220629)) (node (lf 64325524332597) (lf 954855487496159272) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135158341) (lf 860290893927120932) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 909820588183601164) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506572230805) (lf 819734300642705424) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399648923) (lf 864791189114060854) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294605) (lf 107764957872176) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056431) (lf 7305649324896429572116) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 7305739405685070168100) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 927833887449874456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026937276495052932) (lf 122608834625599) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 990900776048754758) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301739535) (lf 3514795) (lf 945857082320945200) (lf 5301739535)) (node (lf 855780147877691534) (lf 102265050841116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131405666967755) (lf 129749620613132) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 801715503818473480) (lf 16577880243) (lf 16577880243))) (node (node (lf 954848892909928580) (lf 13087653934) (lf 8707773031077955321912) (lf 954848892909928580)) (node (lf 101717107957927) (lf 864786791067549742) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 1062972118612672548) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846250203) (lf 134148203610124) (lf 16846250203) (lf 16846250203))) (node (node (lf 221199) (lf 7084306408210998558736) (lf 221199) (lf 221199)) (node (lf 4094124085) (lf 116560715481146) (lf 4094124085) (lf 4094124085)) (node (lf 138553297944788) (lf 134155384815664) (lf 138553297944788) (lf 138553297944788)) (node (lf 17249050817) (lf 990873288056373268) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 7748542328248197529636) (lf 4764803079)) (node (lf 101716168335497) (lf 5100699672) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712327) (lf 1004406080123928584) (lf 1712327) (lf 1712327)) (node (lf 15906726059) (lf 1098989367538212938) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 3277173) (lf 1062958370958917680) (lf 26939175854089)) (node (lf 3288670225) (lf 7084333443002902364200) (lf 3288670225) (lf 3288670225)) (node (lf 44535523155985) (lf 1004403881905946644) (lf 44535523155985) (lf 44535523155985)) (node (lf 112434676543674628493180980) (lf 765693303332175884) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1677893641) (lf 105564055633984) (lf 8707773033276978577468) (lf 1677893641)) (node (lf 66524279136309) (lf 1135002771931398190) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 1004413778718703654) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067049149) (lf 882808885621522444) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564823) (lf 864770297587728400) (lf 1564823) (lf 1564823)) (node (lf 106115557187741) (lf 136352327729216) (lf 106115557187741) (lf 106115557187741)) (node (lf 876647) (lf 1004410481391730744) (lf 876647) (lf 876647)) (node (lf 3391755) (lf 7453367392674450538516) (lf 3391755) (lf 3391755)))) (node (node (node (lf 9739988966106397196292) (lf 3342663) (lf 7674674288259443916838) (lf 9739988966106397196292)) (node (lf 1053937981793255562) (lf 954868679756480536) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410416439435) (lf 1099000913752653832) (lf 120410416439435) (lf 120410416439435)) (node (lf 16913375466) (lf 1062970465587028060) (lf 16913375466) (lf 16913375466))) (node (node (lf 1204243) (lf 3473789) (lf 7305739413381651562546) (lf 1204243)) (node (lf 1089973376620322978) (lf 9150404808059149271080) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 133605361361107) (lf 990873288258060308) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 909817289648668684) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 14228676692) (lf 8707800062571324244042) (lf 12550627467)) (node (lf 66524279021593) (lf 622644) (lf 66524279021593) (lf 66524279021593)) (node (lf 51133398278219) (lf 1004410480452206634) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872510601273245884) (lf 936859778536783884) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 319523) (lf 7896071233846752313360) (lf 319523) (lf 319523)) (node (lf 1564855) (lf 917580) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 882808887433527356) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 765702099828031524) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1062939679261065252) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1134986279256981520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 138552827412566) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1004423676336767044) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 3211609) (lf 846774590507466800) (lf 11476885643)) (node (lf 7315365925) (lf 136347495825432) (lf 7315365925) (lf 7315365925)) (node (lf 59929625501773) (lf 122608700391436) (lf 59929625501773) (lf 59929625501773)) (node (lf 13577380161132323012656) (lf 6272631650169745866760) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 46732801187861) (lf 878307490923020316) (lf 7453331383668640809016) (lf 46732801187861)) (node (lf 33538661720085) (lf 136350717116456) (lf 33538661720085) (lf 33538661720085)) (node (lf 7852499029) (lf 1004410480049553444) (lf 7852499029) (lf 7852499029)) (node (lf 16712114361) (lf 1062942977795899404) (lf 16712114361) (lf 16712114361))) (node (node (lf 121508719763613) (lf 9663873040) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001394393243) (lf 12214435894) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 111063492804656) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023647) (lf 9002749779680795328532) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 9002839860469435924516) (lf 2483200005)) (node (lf 31338833174565) (lf 92366493253656) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736546106338197510) (lf 666607518017028104) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040037) (lf 1098987173548294214) (lf 2040037) (lf 2040037))) (node (node (lf 9731956875) (lf 3506535) (lf 882808885621522480) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 9150449837458353291292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 860277698713649172) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056519836713138) (lf 936823494652854280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 117660831105076) (lf 8707809059874974351416) (lf 5838675991)) (node (lf 135802102669479) (lf 9150449847353957941294) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 1004396186532397094) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 909824986230177804) (lf 2072701) (lf 2072701))) (node (node (lf 778255) (lf 9150341744470226436112) (lf 778255) (lf 778255)) (node (lf 8389107771) (lf 136351925076026) (lf 8389107771) (lf 8389107771)) (node (lf 138553297895580) (lf 1004411580500721714) (lf 138553297895580) (lf 138553297895580)) (node (lf 3187075) (lf 7231925398996240449556) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 8707809048879858073636) (lf 10134560903)) (node (lf 12416524453) (lf 426008) (lf 12416524453) (lf 12416524453)) (node (lf 1613961) (lf 1004411577682149384) (lf 1613961) (lf 1613961)) (node (lf 16846250155) (lf 990906273606893648) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 3375481) (lf 1098989367538040880) (lf 44533509398537)) (node (lf 7583703057) (lf 783718701655769128) (lf 7583703057) (lf 7583703057)) (node (lf 1513254010252525584) (lf 1004410478975811604) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 139104664576213) (lf 891794094777597964) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84626873552489231146975240) (lf 13087801408) (lf 7748542345840383574084) (lf 84626873552489231146975240)) (node (lf 31339772715033) (lf 100063074762804) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951382) (lf 1004423674323501094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224653533) (lf 990895278289027084) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140627507527822) (lf 79172353818640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 105565801365660) (lf 963883575726948428) (lf 105565801365660) (lf 105565801365660)) (node (lf 106994141370981130044981282) (lf 1004413779926663224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 9002893894868871446548) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740061028098951421956) (lf 3260747) (lf 828755793683021866) (lf 9740061028098951421956)) (node (lf 4094042155) (lf 1116998268757737496) (lf 4094042155) (lf 4094042155)) (node (lf 1053955576127045770) (lf 90166329114636) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211051) (lf 1099008059235991647) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570453523) (lf 3383707) (lf 9002839868166017318962) (lf 5570453523)) (node (lf 33538930286643) (lf 105564391079976) (lf 33538930286643) (lf 33538930286643)) (node (lf 8929206034056162730178) (lf 1098959680724262932) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 1062939679260966924) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (node (lf 136901614297257) (lf 13825065012) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439179) (lf 945849386612178986) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 1098989367538040844) (lf 1007727) (lf 1007727))) (node (node (lf 1400995) (lf 9298023783451228373008) (lf 1400995) (lf 1400995)) (node (lf 96716463925156082222497824) (lf 1135043453861691468) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 936852082962071612) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 7231889378995314442276) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335435) (lf 3457325) (lf 7231925407792333471780) (lf 1335435)) (node (lf 96218610196615) (lf 85767007469592) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 16643981424) (lf 1728707) (lf 1728707)) (node (lf 1958119) (lf 1099000917779185732) (lf 1958119) (lf 1958119))) (node (node (lf 1140957195) (lf 3440987) (lf 990889780730806320) (lf 1140957195)) (node (lf 1433647) (lf 7822203199355556839452) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 111057050353676) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679219) (lf 7231862342004387381256) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840616371454885892) (lf 13087506460) (lf 9002857885863061717048) (lf 83418980840616371454885892)) (node (lf 93089501971846011145191444) (lf 954858784151732270) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7852433429) (lf 1004413778584485924) (lf 7852433429) (lf 7852433429)) (node (lf 8389615675) (lf 103358119936012) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939732) (lf 702640710196887568) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7010609527555859234970) (lf 12214730806) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718491165) (lf 120959097602096) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445859000902036996286) (lf 7305676346494193844244) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 9002857874867945439268) (lf 11074084997)) (node (lf 31338833174537) (lf 837765192095219736) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843527) (lf 1004392885984198664) (lf 15503843527) (lf 15503843527)) (node (lf 136354878750888) (lf 1004417079669555274) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 11745222795) (lf 3408241) (lf 1098981670956531760) (lf 11745222795)) (node (lf 7583703087) (lf 113260167282716) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 1004393986301149204) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867093) (lf 9002812823478508863496) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642899) (lf 1597492) (lf 7305793462074738245692) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 116559910174766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 1004400584578973734) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792889672658288700) (lf 882806686598234124) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319055) (lf 7084333429808762830864) (lf 1319055) (lf 1319055)) (node (lf 68723839311925) (lf 1135012667535753280) (lf 68723839311925) (lf 68723839311925)) (node (lf 778319) (lf 1004418177570586674) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 8707664924895688933396) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 801731996492890150) (lf 13355835527)) (node (lf 1400875) (lf 864791188308672536) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 945830694914506760) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584194667) (lf 990907379560972370) (lf 7584194667) (lf 7584194667))) (node (node (lf 114908697059465) (lf 3473785) (lf 1098992666072973360) (lf 114908697059465)) (node (lf 1466419) (lf 954855485616848936) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 909832138022010900) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 747687700647411724) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107127827) (lf 116561319460940) (lf 8707800059272789360708) (lf 6107127827)) (node (lf 35737953542169) (lf 954868679756480564) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839167513) (lf 1099000915765919782) (lf 5839167513) (lf 5839167513)) (node (lf 139104664527037) (lf 936856480001851404) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2214797329) (lf 819734304535265296) (lf 2214797329) (lf 2214797329)) (node (lf 138551351550108) (lf 14227767372) (lf 138551351550108) (lf 138551351550108)) (node (lf 1876163) (lf 945860937456959544) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 8117513229723985657876) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9731907717) (lf 3539279) (lf 1062942977795948586) (lf 9731907717)) (node (lf 2885984269) (lf 622616) (lf 2885984269) (lf 2885984269)) (node (lf 51132727140427) (lf 122606955347980) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449731119) (lf 765686706262343688) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 864780748316999696) (lf 7305793456577180106802) (lf 12013707411)) (node (lf 33538661834789) (lf 954855485617045544) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206034056095482002) (lf 1004396186398179364) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 936839987327189004) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 1597552) (lf 51131384569877) (lf 51131384569877)) (node (lf 136351858475176) (lf 1135023662652096564) (lf 136351858475176) (lf 136351858475176)) (node (lf 138003407855819) (lf 1062972119015325738) (lf 138003407855819) (lf 138003407855819)) (node (lf 909407) (lf 1062970465587003404) (lf 909407) (lf 909407))) (node (node (lf 6778331173) (lf 1116971880478769168) (lf 6778331173) (lf 6778331173)) (node (lf 96718788228421268019740704) (lf 13825343566) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564549) (lf 1062952873400983612) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 8117333094534983532580) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p31351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x107c27d527183e618948fc800d045d49be0b880b703ad200642b8800a4db1ca41d0526b8ac6157454548db91ba236a1acc35924d628ac1aa8a28a4d70db41ad8ae486b30dbc1ac836b14bd49a6312863ea4cf016401e80829eef121c2508f76a44f185c9135265905221628b2cfd70a124592931c7850f1a1d92577c41100720474914842889f71ad427d4a6995de29a25d4c41f0832150a558cba9156e0eb455852618b861bfc2218558a4bf432c7d9851121c913ee08584faa4bb107432c85f487470fb41d14b9580b2020a577cb9506d20d4c5774b9595f60d5c5ca525b808e10ba534ca6914720d4453b5259820213f292bc0190105495602c822ea4a717042e184f6a4a318b4314879e85c707c4171524f87ea27d45e9924d85962cda5d4c3b507822ea2925c29105363b8a924c41f020213ea923c729074549163d78408a487107c27d47cb915a1f2a920c1f50c4a08aa152c0ad05490e961f683a4a47f0fb439483a4a47b059c0d0523b8cb2026c13852398f421b0439f42b587e20ad2105c1f30c2a082a142c2851e2e3c2413d8f589e2f45e413b8f16850b3c0c78f82851e592e961478ba49eff0ac47b9c6870d0617d22b4c54b0ad1109620884249ec705540a78ed29d573aac7b98f63090e3dfa7b9ceab1ee612147b24f7389163aae7ba8f73093a3d725b3cfa5029e3ac25acceab029e3e7252dd19714b62d9c5a8836d16b12d9e1a9835b16cd296e8cb8a5b14960d5452652378086049a91ac7a30e7d48ce1f686a70d560e9a8b3c48d0912459a918c6e50d5214fa917c5fb0855218645688608fdf22b43f7522d8c1a1d7c371522b8822127c0be91c723b248a643187f190921fc2913c04710f1489624e849f1d111cd62f185e50e6945563179154a447045c0c252218c0a18948cd521f918a230c34b521d8cfa0fa416580ad0545486e3d1871d0cc2164c3a08695243323a447588bea42f02ec074521587aa484e3d7840aa42307a4205520f8822124c2fd8426a41b182c3029046a41720a43f45209a3361eb43cf52078e221c643cf482991c620a2076c6630cca2fca073c0ed037e039a902c14f1f5108260f980430411480e05e80e4a403480430085fd22d5480682385f920913fa6121823d1fd14196805823920c947fe2fa86d30cd147f608584fe86570f9c19551fb8f8a216a8fcc60b10f147de017842680bf106c02f80c7088d47d60b4816508e9208647b8820a3e707040e980e48ff323ac3fc519b8e4a1c8c2fa516f83d202ec075515fa02241a411c8eb6845b07d4116515583ea466a7b7d0dd090e4342206c3eb0f620dd42064f5f9ede457c7af91549edf3dbc24484871ef13dbe8b784a11edd007e32a847708e6007c39585f4a3e30fac20651ef8c0e1b6c31f51ed8c0e1c5c31f51eb82ba15d27afc48f090e3d7a262c5c5018e13128f4c72b09de161a8f3c60523cb193433651e38e4205841c451e18b820fb4399879ea3bf1b6c3b451dd8d6a042c17851db817607a407141a58d4a17d437a86e68347068c0dd81a4a3b30c2429380f1023d2e3e1b48357171d475e30d80530871475603891d3901e1f1647287c4a3a3137c29e51cf8f6e21628e6c7630cdd472e1c981d6a3931c0c0a2834090e321c44718858a38f17fc01c852708554716359873305e5470e28980f3023d470638181450aad46fe06e88e911d61f628dec11f237720443f6c8bb0fd946e638687130f3d46de0df81bd056a1e541a151b58e4e161a098c60b040d04ae0988011025546ce8d9828d05163a228d9ce7d05263a8a8d6c41d235946c63128251066a018411751afa352049a8d6c659013611da8d5c731074146a607e80fb03ad131634484c485670fc4159476f8b8a1a24264476d8eda1e0c3b7518b83f2462a40dc5c509891f063e0881aa3472064436c8ad10d922f63c0869711ea23dc45e486591c621c23dbc7b710c921e60f982088ffb1ff44628878911b10648d148738f7221ca433c48b218d1ef63de888c8f731ee443351a78c2e1f728d2c44b2199468e309853b085d0abe1f882ae902f238c40b47dd83e6082a339c8c50fb9050e09f8143004919be33985db0cdd46860a0813d0049467e2e080bd0172009427885870b0a195423b440b87d6102a8cec72702d2161a8cdc063045d46661e781e7081506d60da81af0e3e0e2c3a0883f11ee239a1fec3e307f901f607f82f080f301e403e80248dd7028c06c46e58dd617743725197a32e46641b3834f14bd46668cb8b95069a29da8cbc36106920d7c5345195a3263c0c14c907ea3270a3414582751e2d46467719017050e3fba8c7d05d20320a4c77c518d85320a347974ba5852609e484443af875e2e928c5c0ff0d560bc2896c1bd038a0682890d121224e12248965121891a127c890518982ca05a423c5183a30644bc2509120a307123c2449128a1ef06fc0e381a0a037406c87b9183207e0be487e501ba0360c3c17b830b205546168c2830f061640628c3c78b0f06059c1d1518385fa0c4c80e50f7a306406e87b83030632406a87bd03705fe43da8c2d007063242d28c1d02d21da0c1c88f518180ba01840eb517f85920b744e44fdf8a0a14547ef517d88221474212517ba2f645f4014802d1d9945f68bd8e8b006639ea8bdc02b006200dc73e517985360a441428f02a2ef0a1414882971fdd) (ReplayFast.packedGroup 6 0x4bb67958f21090a3c92975c24d25394ba624490c8a5cf1bec3cf467f88be19fc25546af8d5e1e7a972c67f05454b8e32792e18c0a19b296fc0430fb94b7696e849f091a430296ed0c70912434a96dc65704e54b66056867d233d4b5e35286e6a5ab071c91f52d38f1e0e92968c15b259f1c7c1c552cd8c9e09b2788c28b1e214b2e3d283fd25931d04963c8b710994b1615782b50d0609c2961c81510c54b0641087d6a57f1c8422f8574a57b1ccc2c552bb8b16162427485b6a5733bc478882751e4d4a8e33087a30b3e057438e845f0e824a8c2ba52b782e6162295ac80111e54ace04080e6a5630a6478852af887e17d2956c05904594aae312822ca553184410352a782d21622952c67b09554a8e42488f0a36b13a48da52978ebe151a0dac71f0e8206d4473882105451dc60b987330b111a6608981848d271a643b88692a5171eac1fe481f81760aca14ec3fd053a207c4285275807e21e2937d0c7092a3caa92fc4931e412326393858890ab2154464524b8f6a2162917c51b214d48ae33d8696a4431a2415951ffa4e6497a3f0c0dd0fc21a5a8fbc7bd10bd47ae02191f8a3bf42cc83b82871e39476602a805703ad46de302863ea33f036c34a87e18fc223228bec0170105459e2ff928a8baf22d42eb51658c0a49a2832c43d0ab13fa680585ff20313dfe05f82ae9e2f00fc8fc4a6982161ad417948fd816e467a47dc60d23fd23e60fa929691ef0fc47bf48f5a4e64592475c28f1e2d23a67f490648dd7076c37548e5859a49d2471c5c124dd2376247916691ab0a5c92542a587d20a921acc35914d1233e0fa9220918b104491748c3882247da45dc039245522be2dd91ea915b07048db401f883a007a450c03923b10ffe3d691de87c70f8c1ff42a387d20a8a235c41508d510ce20984328873104c21c432d87ce0cb210cc1ef0431085e0f78216842b07bc10a421b83de086a233c41508cd08160f6820485cb07c417243fb87c60fea1fcc3e307f10fde1f183f6884f10442134857807245f2211c411084510ae208842a89cb105c2724435882610d221bc413086d10ee209843a89c3105c27044e3882e138a2b8c5bb0ae115d62dd8574895716fc25547e790ae1f9a3e8c8570fa1215642b8854908f215c423483b90ae20ea3f0c8570fc106e645781b881f322bc07c4091915e02423ffc8af0ffd21f6457887c909322bc45047df915e1f7a3fac8af0fe9002e424800a902b212440a47d590921f523e6c8490f9922ae45688aa913722b444d488f915a223a45cc8c51185207e462881e8fa723743e9483191ba20c2449c8dd11251efe47587be916f23ac474489d91d62272420c8eb108120be475882e901723dc40547e391ee1f8a41fc8f7107d20ce47b8832916b22ec46748a9917622a244cc8bb113120f645d883c914f2354453488591aa221243ac8d510e9225e472889691072394441480791c6201a3dac8e30f69221e47188868f0323ec3c048b391fa1e02458c8f90f01202e47a87808c3b22e430e4809916e18722ebc8b30bad201e45885d6900b22d42eb41b9901206e2401c80703711f9e40581b88fcb20140dc47e3900606e207cc7e501f11f4e3f180f88fa31f9c07c40918fa602423e7c7d101211efe3e7809080171efc00547bb8f76002a3dac7b500154a860228537085d0e1e1f2838687130f941c4438b87ca0e2a2b9c5bb0ae515362de854c88cb10542324469882a11a2231c41508c5139e20b84e69fbf14747ef527f883249fa93ec5c124f949b61f6926ca36b17048da524587d6491292ac1f524a9496e20c925aa4bb07dc92e524787da491a92cc41f24b14836304920ca53f07a490b51f5883a47d28fec6b523f9471e20891c6a38b07e48e251e387ca478a098c1f30261475e20991d6a3d317048f451ab87da46aa8cec5ab23390ac61f882b0856f0fc415b420783e6081a264c5c5099109ae0fb826a84df07dc137426d83ee09b22c1c5c10b0510be20c842e88f7107423d4475883a11d2239c41d08e501f60fc807c8987171426144c18b8a1302263c5c5098d0cfe1f7833e86870fbc1a1434587de0d1227bc41f09ed0e9e1f683a687430fb41d0439f87da0e7a117c1f5045d08ae0fa822a846307d4118427183ee09c2176c1f905d90bc60fc82f089ff107c27f44f9883e13e2114c1f50451156e2e1855a8ab3170c2ac45578b86155a19ec3ef06790d061f78340a3330fb48cc42f583f20bd2177c1f905dd0bce0fc82f284e707dc13944478836111a23bc41d08ed11e620e847889fb107c27e45538b86154a2aac5c30aa9101e1f5840688130fac204440587d610122c5c5c10b15161e2e085868b0b17042c245898b8216228c4c41d231149ee20d927aa4a7107c929523b83ee48ea94ec615041148560f39214a383170c8e051dd83f247728e4c3ef239146c60fa91b0911b0114446529b8c0e1b8a905c0f105c6482c08f529980ba08b23f9c8dd0fe54a5e312822ea52b00e42145293a45210a2948c6070c7e4a3e2f286e2903b237440e483791ba20da946d2870d994a2e366928988524a1e43088d0a50b03c4577528383ce102a940c7ef11a149fe307842ea4fb05c48da527b80c618bc2235279818602fc0124429882210a293bc0150bbe21e285dcfaf217605ec7955275859e0b444f952738a0e147c28d8fd089f7)) (q (ReplayFast.packedGroup 6 0x377e027814d00e537661f683ef07e2375617782ed0bca00641184dd1902621842134d9f8cb2026c13949938c12264a6cbcd9717cd332e32384669327264c1008d9f199536ae006842e9b3f0fbc1f892410c7a365e5f8856114fd332e4c98799040231640e7855917cd264e100899308aa332a676c4e519bf1ef44354ccb87de0fc492083ef07d6094431e8a5b1bb132768e9807298d715845054c638a962a32541c14f00e528063e1807293270fbc1f88993085e003411486350461264e26583ef07e20fac9dc8c9d13264ef4500924108ae093431282510c7a08c400b84770c9a296c6258de91b0e332c6858de5029e0c743468a5894031e4c0e4852f0a6a161a4c9cc9d1402264c23f8a8298b30fbc1f8862f00c608c2541ccdf0996074c0e0845718b203ac6cb814f01ae265a500cc9d09964ee40e781d303820fbc3cc83f10a6a14a42ab927b2482115c128863d01d64d4c50087091bbe312c6ea8dd11996152c0a784a9150528060e084cb03a603ac6d58e691c9a38dc63580d70a9612a450049939c8633b426593b903a6070422b844b18c638b40758d9f029e12a406b8992993b132c9dc81cf0f2607243cc92a10a62161c2ab927b277a327472f8e2d1c86152c2548bfa993b126423f8c9ca77b0fbc1f8847308ea4eee2f1801704614ee63ce81d307de0fc4263843f088208c29dbc15500e54ed630492a0a7671aa437053b187da0fbc08586b505e94ebe3268668a75b1cdc33453ab97a60d6c5c953a987da0fc496653a7823a4a0436653a58086082a6a0c01d025908066a0820127430fbc1f593998c7a0df29cbc6070dcd4e563ae86e4a7271aa43ae86e8a71b013c21c51bb806e04748dd82049ab71c245c44d498d4603dc2724d419a82080469ec3ef07d634e631e8a5a99f704040964b1d8a3a04723c5c78b0f321c6a100c2011a7a4e3458e4cbd8d9a310645a88108403080467d83ef07d64e5c58ec3ef27320fac5a88ad907e22c72100d39907de0fc41f58c41272a34f49138d4904024e641f783eb1ab647ac65e93a10072149c69c8b510d3e0b8c41588290fde232c08e86cd06da4e4a9cac3ed07de0bbc17685dd002221e269cd38d061234f2100c2011ab618042ff93a4840334e467d8603040235244468cbc9a734e641f783f107d631069ca8b5115b22c7669c8b1c84034e9c620939907de053c514820114954e9e2fb927519f6180c22b8d48a74b33ec9138d48a7330fbc1f5837b27314e8e34f86cca7430fb41f780ef01e20bb469e539f8d5249629ccd39907d635049ced39d06a20d5c526539d944e0d4c56d539b87de0fac1bd5399a71a34f49cc8cfb272a356c18491eb19794e669c68d3d07de0fac9cbc2f927254e569c68d3d07de0fac94e8cbd05f64e4e1bd8d409a730b0469c5391807e4e3e30a8878a71b0fb41f782ef05da4cdc2ee86ab002232f443c8d5b063a33ea405c3e50e3e202a9c5c1f703ea0ac2357c6b30d5d4e2638f8740a70f1b5c36f8f72a70b193c33452af9036131c23692aea70701cc8e98204a7030134017807326ff47ec212537d82e61ccc2c3537b8f5a1b6c38d5379816e02e4012537782b61c7c1c453758e020d1209dc6f102760cb29b9c1e926d70de49b55371856a4b143c39198908720dc421536f908222c23c0c68f11721e029b6c60308514dae3d891f0a6d31bbc1ad870aa6cf3b0c0a78fc6a6cb0d6c09a86ef06594d8e9b18f1d051a3b9a9b1c2990526401a9b0cf4b051640d2076c0ed1842199c5f7535f81523cb29aec5610ac6301a9adc1450ab5456675588dd22b212848b94109821204140eb53598526416a9abc4e90aa54d560f083bf0f4a0d7c1fd53539422133c600535187da059c0eb534f82ce0e92984c26f0d024c229a6cc1f14221344600534b8d12031c2635287a50e1b229a4c27f1a014d1e8048f1f04fe41e2996c13b26594bde327826ea5e30f4c978521da43a2842911c167248d487660f84d317e11fde35586e68fe705742c892228fc71c8490e467383b61e8c05292f681b719cc06d40cf89d2155a066c15b07ca076c0678183019a03443f287f302ad033e3fd87f70fe61f8c0678156a6734ce40b682eca68b013410c531b8d124c6a99cd1dd26720bba9a1c65704e14d0608881d903094cfe38e8740a67b029c796531da63a061299dc3071d754ce63598586a3c70b848f1533781fe0bb299ac1450ab122ce41d88b2836b09840da5333a4f20ad2998c41f083a161298dc0c705694876130921d26360e2a997c26124394cb6378832aa657131491d922082e305c42c453298032049a993c6c7022e3f9243fc7e710fd4c963ff8184a6471624990c1c710354c7e1b991f10f0a1e1c98a531d8ffe211298dc84110454c6695a873ea62f071c2c45313843a0ac4157879526254c5610e82b5262707341a1531189d24702910c0c724414c3e03d8024a61b00f48ec8024a61700f48ec8082a613196440d530781fe04b27b7cf6f21854c162ed85eb0dcd4c0e30a8206a56f09bc1358659256d4c068fc8207001e176c13752ff8c221f7297ec3fd030e1ffc42952fba58610a297cd0dd052e404297bc66125b105960df840a82c7058c0b28078a5eb020407152cf82b64b3a979c16302ca0092967c3b9259d200e0f492128ce719cc401487b913a21ea978c167247d4bbe0b18123033d) (ReplayFast.packedGroup 6 0x140c60249db8076276aa24c88709c9511e2a58d48a88b03c41828aeea8871aac37151bd806e46f41024c7f850231faa20c38d04d550fe1c68340a87b0c44102543ba876342418b8db2a8770c141808d10a8730e341595437899a2c226efc02b1bbd469e02391a6a823170c2e29410a86b0f4c3b4540b8b861714a055433862e351a3c0c0f30a121e02620cc41040950c601b811ca85f170c2e28d5524f638aaa16c5c30b8a374c93d8d44a85750ac17c830b1b6550ae6e582ff1b6150a63e6886ea70701349c154278b864f3e9e78a56a84b0cbc17754238466489aa10c52b2791507e2ed92dea83b00740934d7f853209fc6bf541b81fe049a92dc61724b550663b185b4a82f12a444f45b382ee1cdc2d95415807a495c09653ed8332170429c93eca827193c13844f98a5a13e2a08ccfd24f6346aa07c6ab0a722c729fcc29319894f1e2e0853527f24f1aa06c7610dd121fe43f84aaa817353493d8e06882b1054a0180f70f7550262e185c51abe49ec71d527f8b8617049e84e31808a49fa6d1c28b1b45355e6ab927b1c61398e9e485051cc516462e0859117d5501e6608279198950161458cc4a80715bc35154018d564ffe07f82f2a7fb18549fd4d298d5634a29fdc03f0fb94f1e0e181cb0b8222349e353f98ec216ba968c78903864a06205837a913f014c30d8436908f1a7494091c28f771ef43dd47e788160e02350c17727d1014634f87f10bfe104418488a101e21b3c36681d902ba1a8417282e30b2e15cc1dc8135113e228c41b88470fce4d9402892d0a7ef170c2e0856118214e762ec939ca79b17049e653f58c1e4a829f9ccd910c54fc639b86e2a7df17042d7447b8b82171404d865908f54fb63b085b2a7d71aac17953e98e6e16d29f3c5c10b8a11d4239800f0bb610ba9f2c5c30b8247f29f1c38d07ad4f869dd93a50ec94f7e24f842aa5034a0436753dda3e2465a972c0b525c94f6e9148118a7b3159c44b885aa43f487c1f1536f8e424dbc8f153d78f560fe290fd21f10a14f56963873ea7a7140428284f919514f4608084fea79f15845c153cd8eba16ba27cc5c30b8213e29e5c0ff246d4f263549252a78f066c2d844f9820213e29e2cca9191647f620f91fca787184493a53bd863a08129ddc61125bd4ee62e085c52763193423952ed8e6605cc1d252dda5ba4bb29c9ced11f5612247d446a18d421c7c172535b98d6284297ec053042d3ab63128d189d3709fc7564e8f9d1e0c1c1848e8a9d1f3a3c18e8e9a9bd3193c6f4524f871a48ea734c38d065e0bb26f4c38d04e1374639385829b1f193c3364d838c9a11da6b5c65908f1021e04381b89acf16bc0b485b69a6305a42c54d29871a0bca687c08b0c86343a692c04f086d3466197822e9a271ca43b34d0f891e119a683c32f05e133663f8811c99a712842134cc78e064d6a65bc033005a3a12643d1f7085531d62bb925898b300ec9b64c478db60df261ac6010d3e081417188291019309e0ee92fc8d4703dc35184e6963b1d7430686e8811b18349c9405183de0234028800a93d7176c2f586e093cb47ec03949e38ba20b8a4edc42923ee13924c9c7630ce11e060a8811c87c30af41698b34870b21cc23343278d52490a17ac53b025908066e8820480db08041f783f11326490412682531ace01b417a8b1d064e00ec0178c3a864f0fbc1f8862504620064006924104a6093461a8d312316341c4ed8d0f1a020fd461d8c2707da074c1f081c107de0fc41f580e3278631d44ec89bf13c627ac193863d070a128424a924f13e61e9c33e878093b70fbc8c58d0718760fb40e981c1024e066407193c318ea34a424f89d113ca0b844ed4c35986a0be46ec8d830516321a61ac60307de0fc49208233040a204c43083ef07e218941188019001a37a40964b1d87de0fc4920824d16390bd60368d6707de0fc4920824d05ea2c766898d8f04ea4ee46b542f587de0fc492082530c4a08c400c804b0466316458e860300760bd461a8cd9188e081440987cb18a3055472f4c4785f2376466342f58076180c188820510261fbc3e5851d02a2047407880f305ea01cc62342f587da0fbc9d882f50d5639a258ec3ef07e249041298233049a316468c8c3b196e00bc0a68e5f0f921fb46288b1d05f637646834c5181e203cc68393b11a4901b66b383ef07e21894118804b248208cc129824d18b24eec03685ff18a2346461d8cb7005e05342938e5f192747ec2144c5198a205540a88c3498a317fc01d8313040a204c43087cb00e630d4293842880db344c6288d8f19a61804189802d029a081440987cb00da034464953bb9ace0fbc1f88625046249041198253049a4eec689860118a200b4189820510261f2c6c7804b192603440aa806ca7770fbc1f8862504620064025800d248208cc129824d277617fc9de802f08524f04431881527860c4c10253c39a02034463a53bd8bfe4ef461d53c1805e10a48fd8070a77f17fc9dec3131bcb00ec6f253bb8a0204b26b3c3ef07e24904128824d1a16361c13a8d6727730fb41f783f104da4eec13547e5906e1f929cec5e30cd14d4e0cc8128a5f717ac3344b3185ba0b2c59852858c1a1d743704ad9a73a2b628e9c5272509397e02780729c9b00dc0a682452705390e3348e378bd61b8a716c6a9020214cc9214de98a0210a26f2d2fb0409))) (q (q (ReplayFast.packedGroup 6 0x3d2c79f84871e853cee30d843a9d7f05cc0b584fc9d2b05141a14e8f807608125a7c78f0f0e0f4c3b543598c760d624d6c61b25f90d664d6835903d2539422c94ae95c7042427e435986b22d3c0d382cd03fa2d920d3cb4f1629062e0fd8e8f1d2a0c1475f41898312069c0c547fb8d821e8c3fd87ff11b623c491c87750e1526b61ac89ad046a0a348c9828b29223c024d6c6071fda26b4146919305162b8c1c68f81060e3cea571c5dd0bb60a348c9828b04e23e0400e830705e63cea4d6c9ad15c53fb6144828d05163d625cac8e70e7926b616b89ac963750fc11849cd939a0b5c5ab4a37a42e52f24dbc9b7200253524dbc2d505ae20644ec834f139d0d6631d83589313538440cc2d505ae27d21acc35910321e1c4c494bb1e2e09ec5ca94911fda08ec3038637231e1c244db49898c1609eca488459172a3fb411d88e515ae02ec0748b4f115a2bb21acc819294a176c2ec87870f2a0d648f881bd131251c4305827b0552523c137838d002e0d0411849e1969a0af450a49cd93c227344c6834f131d27361ad8367139927864f08b89069a266a4c4c3590f0e52ec30591b3172a091c4c48155146d262612382d702aa26224dbc9b705ae2c6a1acc63b06b1400680082d30692277a800cbd3069e2e4a7a6cf4d052644f21acc8e515ae52bc305827b292222b45ca863706b12e569b19034933b26744c5811113712d5e5ca8b8916ae0d6c52c4b95972a0d9c1a78a66972b2e8c1a68a9687c30f8416a82d7057e26fa5a7c2d505a22bda57cc061045d2bb651b8af906a62bb240cd4a522de533c200881908b2539240cd20d04b609eca488fed0802182430385db0bee1e743cd89b5053e114c22c86372096536ca63861b00a64c2c5ca800f04e20e341bf832324ca086ca4f881910c22d3a13dc27b20012e56200879d0f362e5404194c723b1533e8b7825b299d53962ed85d9253e52f6a5e80e8a9c72eec15d8b3a9f070c247c15047a09a3e3c1849020969f2d3c1498eeb10ae3b325a7d04710ae3e5250bcb4f057a285aa70ca1505a62f4aa56d4ad208d3bde8238ef70912414aa56c2931dd5412e776829320953fb67f682931dbd26d64da82d7057e0b444d548e5a95a239416a82d7135d537ea4f9047092a3bdaa6dd05505263bc2906c2551e2d45be30594db0c76176c2ec863722de136c34591db0c6e45bc22785db0bb2136c345920d162a0b345e6520d81960b54168920d0cca476c579520d8c0e17dc9068ea320ba412c28d94cca2df176c2ec916f0d1602f407581e915af2b5c16a82bf05a22b3a8b7d16f07015376a6b8c1e966b05cc1d34ad7966a2be415d8ad680c7018c11654dba9ba536c50754dd8c76536c1678b14a9b70b4416b863b1365536602694aaa003400413c8ef684f70a4c13d8ee09d4b3a3c75254d79522158c60554c7838e531c15749c782e605a41ee49b5a9ae26d415c89c6a9af0af41678ad69647266415e8a4493af275c15e8b22a9ab2d9416989d693e72f3415d8b4687c30f844f982bb138d2cd616682b9166952b6a5688e51369534e02c8057068949967ca905d20520c2493254d1903221b48eb54cf8c6e0e02a66c04f2781532e42c87b70871532606b93c0a4cb411c82e8f95205200e4293869f01e20b8c9328428a98f0e4c04b92c4a98b0e4c13854c3833204aaa60c3d105e53dfe25791ad1efd52bea5794bf839a038aa5ec0bd0d1552ee0f491f0a9731a2426e54b7817a52d626d80eaa967042427f51738b26117c8b954b1895e46b2a57c5db0bb21e748ba80e3122202ec34554ab805e52aaa56c2d3059e2be2a55c071295347ec46154a781760abaa52c60b292d2cde16a82bf166d528e7a984871e9d5286a509041091e3baaa50c4a1090e3bbaa4fc49309363baaa4ec4891eb110560458414a937136c34551758376071c071516ba2d645d42448f809eff1a2c7bf8476a93307940cd5497a92e0a441478ef6a92f3ba4149903ca923176c2ec9490a92b0794071549381e25132a48c2a9045a005c137548f855209b247ec1c711f910560f88414a5b30b2c96c548d806a334a61ac307186939361888e4c8ce7134c33953278b3a4c9aa45c51b290151a630f9468a8bb49aca2e543d806e50f29efc03527bd19fe05a867ea57f058495f54898c065222046c52b0119088e0a08222a79314049e445918b36164265bc03b196d4dde1dc9376a73f14cc9cf519d8b824672a44c03b084d521e0dd81c701d152161ec83df02ce0e9a423c513108d520e28e8428a90317fc214547f8aee11e2a3ed2c504d551ee0219352a8f346a409754778182130a99ac703266951d630f86210f3d51be2d4946ea8e71bbc19554718c160972a37c4e928db05a42c3546b838a06f40ce54698c9218142fa422384460d0a8dec0f123793f66a348307060a3f62a34cfb9063a4422a33c2591e2d519635782f29223171405e81d6921f243c48885f4a8c71c1c6cb5461914e222a559c5bd182929be559946116be04445375461822e044c5264ab3943a2a9408a8ab2a8bf2d240568a10a8bb2a4c2af8c14a8b70b8419054598cb2026c2d58478a8af1a042fa54558f1e206aa29c6630f461a52a28c7870f1e1d92a27c1e708114f26284851f0a3a387c9e48e12908f00dc18e88469b03394423d8d80a89b1a7c171544b863a0c246844c058a96) (ReplayFast.packedGroup 6 0x295a0c4c83b057612945e684a50312307a4eec53f0a8e1aa437149c5a9e614f24d7d4f30a8526861b38ada91ff06f4a8842b9a6de0af41698a408313062490a883b057212940668787154652ec401834707520f4458a8ac9170e2ed4a7f826102b62e7c170926510860e1a459c0bd010252d2458c56317bd062641d82b9094a03341ac87871546542458a81e929fe102c5cf83a9170e06248cc88b310322ed413080ed1af906262528c210d821e840c48ac8907712940668b46894b0b5415f80cd1666033415f8b49094a03344e2880307a20ea43c394bb068e485415f883b29fe2c845508b2b164e26bc08881d902b604d4a39883916721ffc05481829077033416882bf15a92066329826c894b033415f82d51666271415f82d10f0e07a420583a915aa2d2ca7f8b2110762ce2066c4a51522129406682d514e51ff65e682d3141d129625280cd06b21e5460f897f12fa2f347b982d3141e02eca6b856129de304a252c8ff29da206416a80cd0d120d644ab8bc11ee653544d093872a1622c4a288ab5075216342d381d917962ee40ae845f0cca133405481870ffa12924d0c2d5019a268240cc2d505a2033440c88ff03ca02ec97a8af693432f3c480c563178523fe16b82d5019a27c240cc2d505a203341ac881929da54243ca8ab512ae2bdc5e883cd1ee6198c5e78b6307be0d9c2b0911d179253e41be481986b2542416b82d5019a1e5440c88e5120223fc4fb89a11ee6198c1e689cf07be0d9c88e856106fa53e44f747fb8ff62a42066c0cd1522277406682d129e228d24eec0cd152203343fdc2d7132d033606687fb183d241e02b81468ff703341688b1729e20b5c50880cd8ff60334344835917fe16fc4598b9f263e4dda459c787170e079c8f88347026a22ca066c787019a07a420594ed0ff60d643c7879512fe3dcc4ee83d10ac2304c5559387299e13ac4834aab8ff6535a4eec0cd0ff62e1c564878703d2102c1d48c210f421b040c4cacf17dd033606687fb170d03363fd89dd263e03340c44a13851a0a2c76e40cd86ce1a241ac878f0f0e25fc564897d17fe283c5cf8f7302220f1c2df8135019a2ed41e8840b0376491c355950283131fec5648c21141e04441e387a10d82028c0c48bee93bb1fec555480b8cc619945b947fb8f0e1feca5d880b29e20dfa405c7870ff60d64a8247fb85ae1fec48193608ff73a9498f82d70d121fec3c39283075248543d38a0313ba275450985bf0dde198c40547fb9d4a4c7c4e686890f4e0b5c3c386750f2a280c4ee89d5134a16fc0ec8111078e158c6358a0709d6155c0e281bd08161fec50691e90b4e284c4fd86c1159d4d8616b8359120a3dca752c2d11d492e965d2828492b34d8c9b049098b5253ea483c6b70aae04fc17648ff91fe241c169895891ff0b5416b88fe920324044ad82d31211240616a82d7120124aea8f895b059a24aaa8fc2d105aa24823f9c3bd0fe554763af86e89d533aa41218feaaa3707d40f9825ca57f4bb42d8489d8bca17ac34547218b7e4afc390889caa3306f42ab55178b4e47a2a8ac16f04dd544e0e680eaaa230734074550f89d6155aa86c1bb0815523e2ce948eaa171e3c3c385ad0dae1d92259c4b30ab15426324866aaa0f07d40fc833e91631e3c3c39502913b22744585505a9fe4dde30f863ea63b4ddc1dc815b2639540e3b395018c9219b2a7fc373297553f621e94e0a8af1a14a2b549d8d863f228a3d14f293a451aa3cc79d0f3651e2a7dc4ef28d9411e8239368a9f308740a291c10d6a0d12a7bc41f0836154aa7ac145068a4704a79c1f9083e1ad42fa531f86e64c7c456c21d115953c604091daa9df5384275844f08a6155c0de80eaa9db07dc0fa94a6a9d70b7c35b54e98d521b9aa73c7610dc953961c682eca9c313ac2a954d58d060d6433654cf89d64702a63c35f17114bf62ac92fd0aa52fde049826e90f72fdc3618b728cff4afc43d867ea97b162c0e2855a953b04540898a9ca95f1c740ae948f8e7e4ad695a81848e871b1c5c445998b321b1c3a1520d8152483241dc737169220ec3d086c123322b3c550519384de024c071427ba32609ea9b7c98b057626425cac5ab254d2b3e0548111031126fe1c6826c91e716ec9b7483b86ce2ce45938b2b135e04d4a39883b1696199c38f88f30f42523a4d7cb2705c22caa0c4c6670b3e062495a874293572b3c4d582cd057226fa4d5cacf13560aec4d74acf859e0b4c15e8ace958705141a24aab9fe62c524f3cac313ce2aaa561c11102262df24f3c115158522ce37783e70f0e19d48cc9215176a3084170871f0f4222cca39480b8f0e19d48cc921513ce284c38f880b0d822e523fdc6ef0f4e0ea40ae936f13ce0f4450985970ff606129b7c3e726dd26e615f82d71371400e80182791df13fce1678a0e9d4b0b5c4d9418b83163a92773cff31dce09d47834ff3851609e47f94aa3941e0af45a349a7934e0af455154a584f23baa4e4c2bf05ae2722a4fc2bf05ae26ea4e2c2d7057e2712a48d4d11359523e360873c933329d4169899897470db41a98ba2a87f079448852fd827e13f2932c13528e5485e2c4858302da490a823c8b711b13f667ec904686b318141ac520d82220622522ca45057e0b545204a4594ea0aec5225183a98e075a8b7c03b0855412e21e868aa003041c0eb4feda306)) (q (ReplayFast.packedGroup 6 0x7a445955618da61b64a2b518187de1be43cf4d6b813635aa801d003051609d478c4fb7a30208c27c6cf8d063a0c1c7db555f814e02a44cf53438dfe156280fc39526853e367c68309203d5556aaa82b0aabb1abc1774987aaba25cc4c386c3128555763a189710d8224d27eacfe31faa12147ee555b85620acc061822e8e871afc3a15559a35a555c23b46ad8d621ab43cf4be397c62dac3608be0aaaf02fc1595555817e09c2aa9d48910ba1352aa8c25702612176442885caa9f1a9c352879ea9cf1c5ca73554d8c2a1ba23f0c729074d1bd637a86f30be902be0f180af0f5619ec26887e0aa9710f483281cd098d55263d894baaa8b18c4aa2554788de1322aa2c63723353fc621e934a9dcb3b341848ee49f073e0c7f8554383ca52643b1819c80ef1bdc2ac407580ee000403a49c3a1d2145486542c7858e270a315c62b0f3d550612a9226aa53078c94545758d5213da291d0c321b6148c7d643af875e0eec1d68b5a875f0ebc5af45258a4a431c87485271f5d04861df87a527aa4d5208dc55926b5000e0908003023512ae30285e30c96481c31f41af88be19ec3d186610b261c7434788c7109221f42ba81af095554560be81811f4d543e1b4835114c95236154822ca90700aca4148478c02211a339c5fb29190b2e1658672a32309ec8c854ed8cba53b2a70c6fb2a1d3a963d38ea4a4cb0d6c932548b8df6538274ac02f291524263958908972b1c9c5ca462f8e063a52031c62f00c5488e1e9922290ff16fc43f4ad185b20b24568524da166429c2508f1c9ebf3d7c8add15b0926126c2408f5ca2675454899924d177944ce1b5836f14d944a68948f459e8a124c24d8f3e9e8b3d142509122a25344cc89484951e9553f696e8d96a563127c2488f44a49b0da454049819302244c2b089749d2f3a5c9265195892211fc8605191a32254a48ca827f1e59423e958908f1ef209fc82a5177a9fa146c28e8fb29d2f45dc74b52738ca211ca8add273090612548ad52739eca11f47ba4e979d2e3ba41408f089d2f0a6474b4fe1962e2c442b08a3491eb23d4939851d0a0a3f82160c2c1167551e601e9478845b0164116553f8f1e1e542ad81c50b0d54f62d0953b914e2172a9cc59518110806301803b04015496a92827d052a3c2aa9bc17d023e002405552898bfe00e429392890da154d624c849f218554ce58a9437a86e2c02292c5251f6614847d445258a4a148c865508fa562423aa98c0bb01c554be314822aaa4f549c8bf5159a2b245faa96c55f16214ac6a968281256154b677882871ff52b9e5168af306a62b9aa95c2cd05a22eeaa94d1910502465274bc28705363fd273fce7f050e0a6474b43b5955e0ed2a93c85520954a2e945915990aa4562665c08f199554967fb82831dd5548e93e8d82aa433b8c7c2817d2029547e3079500aa2b28b4582836d15e5544e079851115dd544630090ea845b18a4116550ba1d6149c7d85505805e459a7f4cfe90c02180c86555038d3e1b3aa6bc5a729ad53f6865851f1f5153ee34e86cea9f321c42334ea3a1ba0a0483e4e7f9cfe0a0473e4e9b9d123a6c75151d5805a475410254f18072149c8b35067809e013483349cf8d6a273aa77c5fd040953b62fd9200876b0ed455a54dba9b60a347bc828b29b5535680892b585323c9a935d2b524d54d76240849321814ad68bb907f04fa405a8bcc6530d1541e683c828721792f4e141917920fd2d2e5e98b4aa4d741e485e828120112e9e1b68a7e876b0ed45d348b191622fc2480cbcf120229ca458c8b114fd49367ac908904fe40f2390c94912d2247c4b1894d12f61bbc2ca8720a2ff1eac1f151598f561a52557c3c1075a2aba825c7ab0d213cee3d5869110aa4a2a755d35d24d62a1a5ffd26d2a2a491a5e9c1e103ba28825e2c10b0a851d0695a8740969b107c00a84190046049c29f4b418c4e412a598c651095e11ca0d6d473035a0e22592c5a70ec92376755915911ba128c24f915a9413014c10c46998b3a1a624ddcb251375133e2678bfe93db0dcc20342c796622f141638b40938727b450482c913852c9659282dd16992e4e1b382b893eb10f499a49cf821613f24cdc9cf133627d41b3899093370d7c1b0899a939f2e244e7836d13192c965928b9293b3014c79d49bb93b226ec4ef4b2585962c925a6c2c7165126ee16489ba942b28548bf8bd3058e2d328bfd17f24992856a6a8a14a9af13fc2a154d5a2fe27d2a5fc79529fa515aa5ec561168552d6080853ca95729a4a00853ea7571e3c3ca94bca6ef0b8498e536f8c1a19a2800c79d0f36040c80053618f520fea555cc1f152215846094aa3955629142b08aa2a39712247ea51838d560bc2876c0bd09853a963d48bcc80cb02e4032435594ce0d5453a4ba397464eaa635c06103112f0600e82f2976b06f4a5f4b9fa23e3f0c18490ec96e706f4a894b4b94e6076455a4b4786fa092c1a249af8d5626ba551caa316852cde5e68bc1099a2ee2595c59f0b2e2faa593c6df28a12b6e2fd94aa83131e743c7879b0f0e0622567c65108ed2aae59b8c1e9547304c1648bc895431e743cd82a90556460a520c79d0f3620645fb91ca94230114298842e871f041c1c782ec93ef194c13749ef85c24cb2252c09703ad06269288230819b062406684a510770afc52144a583122a4215dca21022e) (q (ReplayFast.packedGroup 6 0x11362df896912ce16f45fd844d0082340c21746bf8d7e3002681c4e929164d5c2aa878d0dfe07140a185f508e2162a67bd4570982131c23681cd268617d2661c1c5039a51542c54cb9829e30ca63ac1c70976162a5a2c5bf0b7616f42658b4518222ff407c8c6d8aaa154c0e68795098d31ae96483fa968b16ec4bc85bf17fa16f4608841f00d2132c07c8b45181252fc26380bd141a2fac2698c18968b16ec2df8bfd099603e49a58b450b7a304499a8b9d00d200fc2808beb1832134c50690ed017a131c3ca86510ab211e45b98c6b001e02042178b13041e146c6a54825904a38442938ce8904b143c4124c3d8982130c3ca8c37839a156a453c1c70b15223e2de8c130b7a132c876888b941621762698be6904b144c66a48238982130c3c79316903b160c2c2878f264120260b992bc8fb71f6c704848319291f7e2c581c709851f6e24a847d193d1f669d584c08faf1cac39785f48fa702f426347d18bfe34b23e7c7950972156a3dfc6611c311bae31086fb0be91aee24b849b1955197e28b8e148c3b031401244d78a3e30da26ac51f19dd119632685f488c7126465742a3806a021443884268437223c468411f8b7e16ec047864708d503e62df85bb0b7a304421e8bfc81ab178c33640698c1201a2048c2991a2901a603486051c32182c68a828d1b2102162df85bb111501a601f80850c0a182c232811f00d231a461e8299186501a642d88830b7e035424984d709aa034c06b8c7710b2219423185f7005e34b42ee809100d2080418e8ca7043631c2048c85f113216f40488527063a08040358566812321642fb885f1132218c04886eb104a16f43db85bf086a07b44328463005e34b440b84110efe1df40d881b3036e01ac10082810cbe0c4c18387cf05461ed407c87d110720cac10a851b0aca187435d8806812316f43db85bf086a07b443284630bee00bc696881708221dfc3be81b1036606dc41b86eb00d60804140865f06260c1c3e9832b0a36159400586bb0f7e0244403882310120a8c10a421b8436327a375c51b0b7a159a2d0c527063a000a232c5f708ca00bc461920f19ed11966348c3d0076483a08fc85f1152047c6348c650926148406c411f8a36217c45485f701aa124c06c885d01ae368206acc6d19ee554c06b8da6813f217c44c80d4810b00fc04284930bba17dc2df85bd023e012c02d851b0846216442f87b710ca221c454843508c632cc06c8e291c4238bc10d809e849314b492c411f810a124c2fb811f10b2146c211411f9a66027c01e811e843714b463a411f8c76020a04fc0850926182c2df809f1972471c42d888309aa1a3468140d98b76229a04fc0850926554c6ae868d00765224431829710be22a445a87f1102e019c2fb877f0b7606c40d581b7053203643ed87d70fb2207441b88210ff20a041518663013e080466185272512168436781870ba21a7c08f800324ca001c1b7821b0491027e18e8cc2810b019c2fb877f0b7e16ec0d581b70ee631b401d8d2d19ee554ca448d5d10b2218c43287f10f6e18147328deb010a33cc16b8691118e1f7c06c86eb013e09fc14a88a108ca35f46ff8dc3249e3922042c5e10bbe16fc2dd803d0202009404284651c92026c657827f1af937ae2df85bd0096016c21a8e329a5b143c6964dc7a3ee10a2699c51b1a6533de24a8cf69a67032c2fb885d092a124c67b4d2d885247dc6594cf78c0a32ba659c5bb0b7a1a742704c6d8c0a182c696485d8b7e135c42e842297db16ec2de869d0a1a2fb4a3084e097db16ec39c850d0b411f1e2dd85bd0a1e1a743e388c4914f1ce42d047c7a3ee138201fc03f0f8e55a470e47c78f8e33dc304845718da32cc4538e6b11bf16f40a785090ace138c4438894914f00fc24d8483093239dc7278e730c9a14a4a3f800f085d221644c886a88c716fc2dd864308c503560a78566807f035463685bf007e21a4442956709ad00fe06a8c6d007e38742df85bd17d9035601f84571c3900fe3e38cf70b7e16f4453851d10ae216442f885b0f6e226444185670aca135426b814f18da55ac0658deb0efe1df43b9825b0e16020c46f803f117232cc69980d505321a42453c7c719ee16f428e885702a24f62452c8990acd222e04584648b4705f42d144e38b7616f407984e29103119443288a48f8f1f1c70e956d1116393c45388810b7e135cab3845718d92fb62258dc6914f16fc2dd886508ca022c659488b8f8e38749da87c71c3a01144458609085d222e4458e771c721f1c70e8531114e4df4ab685bb17d938e63468dac914f1f1c70e85311c7222244534e398f8e38742df85bd0f72115c2258c6d1b8f38e45f2c04f0869222e739956d0f8e387402284190b7616f4307864d085e14042988e6b11161384351869b1b8e07e42fa8be526fa229a5f2c5bb0b7a11cc5f284450dfe154a453c5012ade39aa445c5bb1116229c9d685a0aadf16ec2de84e309c21a8c077869b05e6371aab6ccb30f8e387424d84991cee4fd473955538b7e554aab5c5bf0b7a012c02d84351c711f1e3e38d330b7e36b4659849501aa554ea44885d09ad35762df95528f8f010c8fc9467046631b4021802f2ace1f1c038804d1aba09348fc47c78b7e1f1c44284d72ad31254659556781ae36b2ab2c7af080d4bee2688b76a45b183497d922caac720646cf881a9167) (ReplayFast.packedGroup 6 0x6c40d58773025612fc60b83cb0b3912fe2de897512ee16ec60885b90e4e55848c0879f17361c3c1a68ccc878b044c0bb85bd12ea25dc2dd8c110a021de42dc81b103561dcc1f983c5182e1c9cab08b8302560d7c6128ccd0e1e1e7a1e2c6b90b3a0f2c1e28b6088e311c40e684bf0afa16ec60d86f720c915f623881cd0a0200fc383860725ae419225fc471097e156c42e84cb0fbe13042bb846d0dfe1bdc0e985b9007e553c44786070af9223e280803f10e617843734873883a00fc265872b19ed217625f84cb08e2156c63687df8f1a153c63a455b83a607342dc84cb0f3e10f42ad857f098112fe23881cd0f2a12fc2ac472b88ca184c34cc72b0d3115ee4d984d31629135e2dc872b09ae1e7c2bd86999c2a124c73744d7985a124c618444d8996206c22684f32a12135a2cec59d26321a62395c491092e386230ec685088a131a238c03f099611c430e872b0d521d0621e8c6c8e571e54280843d25f9187626585e888cb1074306846488e3132c23885e9887a131a2bec41d0d5225842fa44d59c32141428a8e650aee39ba238c03f0c0e00fc26584d50d521e54a7b86810d0a11c42fa44f3807e1834309844d09af392423e8e1889ab1e5463685570972330a238c6810d0a1e54280801303ea53d44b0842f03ea1a24342803f099625f4496894709a610f4481845b122602048f6892506ae083c6a1446f8efe06ac1b58d32889b12042498e088597132c08dc7870f0a552a034c5e50bd2111467b403f968a00fc2de84cb089a046c03482cb087a11bc60a86c3170511be21e85bd182635742628b430c7a2c4416291770b7a2e0c2de85010d8e305c220cb9502550b2e265844d007e2d1408d80691aba13042618795039a41944474069823611345a28069007e16f426584410596106c21e843f12ea301c3eb853d0a8631d42c685a70b52043c60b8be7158a11bc23684b90bea11c435b86f509aa3052238c5bd1516043c3bc85b9036206ac3b982df263a2ec41f682e917062e6c36083cb069a2acc3a092071e8911be2de89750356202440d8bb10f2a515ca75931c859711042268b450b7a132c6368c07059611bca3b42cb968a132c034844d0236116c2de8c6d12ee25d42a184710e5614f42d48ac517ce169c60b803d26962d0c16584c70f2a304c35b84d301fe4c3c50542cb8b7a02f41658a0a88e300f4a2b84c1098e11b405e80c50bea18d40414441823611345a280690b7216f4265841f0882116c2798975180e13c427794570982131c23785810aee06fc0e9930d0a8d110620f844d168a01a42de84cb087a10fc4ba8c070fae13bca2b85f508da131440d8b43038e02f42c484d70b4e16a460b8be7158a0b2e1658c12823711345a280690b7a132c20c8471023615f421e844112ea301c27884ef085a0094a2b846f0182206a2bec4190b7a13cc4ba8c0709e213bc216852928ae208c263846f0c3913ce27984e912da33da08dc5bd099611345a28471007e115c2258c6d180e4d2c5a185bf023622246598c5f1c52013c21a886b1132159c0a78ce90a6e4df440e8bb11b3e09846bb411b8b7a132c2268069168a11c401f844b18da301c5f387b9112e15942b387070afa1a1431084c71826073405e84d3023515f62de8975089610643eb87df0e0e10b42de8975089610642df846d08de17d42be804b018a10d426380cd1b2915f62de8975083200940b69517182e13563608b8288e311c401f8069168a113426a84190996112c26090ed09861e5426b81cd20ca16f442e8c1289af16f44818a0b087a13cc67b4471807e01a45a2844d09aa132c23892a110391356280842f008a145c26a857708e3147c2838ce8889b16fc4b4896700d216f45fd8b45007e15f42268da117f2145c23884d725423192238c5bf00d22d142de8bfb12ce25a42be8da117f200fc28f851708e21354022842e88e316fc03485bd0afa11c422592a118e2336c6708483010a013c439843488e315f42df896912ce16f45fd8b4500d211c45fc8da1885a112c681447180d215f428085bf12d2259c2de8bfb168a00fc6d084f51b5611c227ac5bf0c6213d26d0c57d089616fc2de8bfb0fb7154c37b84f59afa2a12238c4f509e615dc2fa8471004a011428b84d48afb11342df8b4500d200fc265845b0c4615f45fc87db1abb146c28b85071c2a15dc7084d3385b2549a696cb090c7a30022bec5bf12ce25a43eb85bd17f606ac98884e90a7a150ca378b990b1a169c0878abf180615f44048bad263a20961708b768afb16fc2d38c0312ce25a43eb85bd17f651bc55f810f0b1a4c445cc84e9035646b42be882508ee17ac696801116ee0bc41d39377175934b62df896912ce16f45fd81430aae1bdc5bb86c1180120962df896712d21f5c2de8bfb28de1afe007941c889b16fc4b489670b7a2fec5a28069089a1afc2748543007a114c68146bf807e01a45a2844d0b7e25a44b385bd17f616e45fc84530d7e34b42aa8553104a07140de81cf027e1bac2c58471261934b62df8b4517f200fc034844d1a5a00f428b8d3309a934b601f8069168a16fc5fc86bf0b7a2fec279896912ce34b40e28143150a35742c484710bea18c46bec56318011afe2df896912ce1c9c3eb8c030c621afa6aec069168a1134699c5770fb716fc3ed8bda9a5b00fc2de85bf17f601dc60086c316ed))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc4128bac859725a44b387d70b16161c92e858d0b4e0e9c6018bad07721cfa0d9c4e90b721bdc38b80cf185207148dc86510b15067e2df819e82af046c0c3859d007e055c2df85bb17fa16f45fd896712d20b2c5fc8a85036635f2165c42d1a0506ce2df85bd17f64cd45cc8a8508c62afc2dd8bfd0dee01dc9ab813f17f2044c0d98717199906ce022812882af167408d85bf0b762ff44b48967030e132c22687d708b6019c2de8bfb266a2e6401f86b90ef206ac0d98773150a118c25c86f718024da447088d90ac61fd445b8bf902ae13a4087853f0b1a169c5ed8c0305961cea25cc5bf150a2afc2de8bfb0b762ff42dc855926ae06f40e681cf17f2044c2b18c010e2e46e4a3c8ccc88c70d6c1ab8d2c889b16fc2de8bfb0b762ff437f863126ae0f16542819f9802158c5fc4187830e17941e24187889a067c2df811b0b762ff40c38bdb0b5616a45fc859d12d2259c01f87d70bea1aa469882cb0ce212e2226c11b0b7e16ec5fe81870b5616a42ce803f0bd61ba21e2c5bf023600fc2dd8bfd030e16ac2ce85a90dd10b2e24d84931929067e2ce811b0b7e16ec5fe81870b5210bc020800f007e22345ed896912ce067c3eb8a850596360c0468d3085972174165849b19710b2e0a78c68833f16fc27a8bf8830f00fc165888d0b7e046c5ed85bb17fa167423183c502d225a44b381870bc6067a165c03f023616fc2dd8bfd078a05a42ce896912ce16f45fd8bdb0d32061c2f182cb225a4982165c75f26dd067e0d1875f0ce1061e3eb84650b11046e0cf82cb089a16f44ba89770236061c0cf878709962f9c60984d3141602f4957444d823600fc2de86130c1a2f9c34c844d0a7216a45c1885d158a0444545444d8b7a067c01f860d0c26046c5f386990ea6305c2798c0709aa1984609443f83d2101208dc19f0b7616f4265811b1821061e0c385bb0996067c3c28787007e1aa42de843f1821061e01f86a9033e1e0c3c285bd030e4df42c3946d038a113425d8557180e2b142cd8e610a121414677888d1c2912ee0cf8783007e1aa40c38587038a1e142de855717cd113601f86d70d561e142de94e1182e2f9c5628b831762167c1e58dc11bfa0b841ed8b9b08060d020c3c4cb033e00fc2c68753089a16a436a811b0ef206c40d585bd182e2f9c5628b83182a0f2c91c88f10ffe02a40c3444d833e00fc3a98783089a16f46098c17180e1aa42ee85eb17ce359c33486610b1612e626a8e65111a1424679444d833e00fc35487870f0a132c21fc43d186e131a0cfc03f099610fc0cf86a9089a10f461e446f82222dea0cfc03f0c0e067a226c4cb08de113435d843e833f132c21f846f0976067c2dc84b912da13a43a044bb883e107420d87d88973515c0348cf70fae17d4236881b03a61f7c3cf446f889a10fc0cf803f0b76132c4458c08889b10fc21e843f007e132c22686a918d9113626585bb089a25ec4bc843f033e30242ce9457098e0734237803f18da4d0c29784650d322faa237c5bb089a25e44bd843f007e132c23784b9187a13043549456897310f421f446f8b7613cc5f5444d887e132c226843d1045113621f819f007e16e422681c703a612f425d954f0ab61e3437f858709d225b44398bde889b10fc265844d0f1e17a2226c4cb087e187420e819f007e16e4226843d098e54fc274858112da2f7c39584d6889b1aa42c381c503921f3caa7443f833e00fc2dd85bd099630444bb8975180e11bc2268c170dae1c9c36f9457264611b42fa84b9087e131a25cc5bd12ee25d40cf8c07007e113460b86df0dae16ec60884cb08de1c9ca2b932308da17d42dc81d328e911362de8c130e6e11bc0cf8c070b76304401f84cb17ce134c50580bd09722074297844c8973067c2de8c0708de223c6098be70cc21a1439b897512ee16ec608803f0b7211b425c936f0d3230c4309954f0be9223e2de8c1317ce134c50580bd0cc21cdc2dd8c11007e132c87684c708da1e3c9b786991cde14bc2cf946d15891a162de84cb0d0a2f9c2698a0b087e1f4a3bec375289d135e3eb85f508da1622237c5bd033e301c2dd8c1117ce169c60b803f0a6a16344ba89770d721de43b984cb18261984269873b141623b405e88db089a11b49598b1108de2acc36a86dd0dea515c9d784d688df1df43b985bd0e1611bc1a394bb1791222e29587408d7715dc3a044718ac629f21e2c6a70d5251b20cfc19f078a1c1c28086e5007d067e2de84710b763044265803f078a1c1c28086bb033e2f9c2d58ac50eba2e0c08b812b10bb33cc24d8c70833f16ec2de8c110e4e25d44bb85010b721dac42e860d08da2f9c0cf8ac50b3637f4445937d17620ec45c1488b8a0253a20cfc7270ed618340b4919d0d5238b42fa9457033e06fc0e0862b098d1aee2de803f0ec21d7c5f384638d76118c737485da42e1aa440e457d82e61ccc1d143c588e216f41e28a8a897f39942888e18878b11c455985bb0b7a304401f83c5158a2e0c08a857d182e46747168c25097d15f62de8471170615f41d483bf179248444458c128afb1cdc2de8471007e2acc5c18115078a2b142dd8c110a02167437486a70d5215f4a36950917ce304c3308cf3033237fa2cec607007d15f62dc86a70d52553ca368c25033230aa1fdd3d507f50f162de8b830b7a0f145e483eb022605dc28086b90ef2) (ReplayFast.packedGroup 6 0x254433686651b2b10745ca895512a2117c86a914f083a0a3c7ba4d7d925a37044ad89210bbe17b44ae866b125a37046bd89530cc6107420f8d7d076e252c4048955035e25426bec92d1b8235ec4a980210bda107420f914f1afa09c440f878f1a6236526becd7b125a37044a980230036008400a841d083e20246be89549bfb00842f6841d083e385c6fe903d229e09d46ff90889bfb107420f8289076e414c6fe894a9c2f00842f6841d083e49ac86a8dff84e237f64048d959b2a2552490c92d1b8202ec00d85df004217b42f38dfd124208bc93b92c512b624ac1e9895d0cd624c433181fd202d37f649681e501764bd26f5c41d22e625426e0c5f1004600842f692151bd60bc46b38271103e1e1c6e092829bd7485498f8dc1017600849b881e5003617b42f3840b080a1e1c68c881f04e2359e1e78d66925b177c6bd85ed09ba19b46f54903925a240a6d3c1bf1b4d37ae20c841d1ebe258a6f2c1770b69378e33193889b87260c3d3897e9b83177c01085ed002a0f3c138866b0fba46421eac1e707aa49126d5d09f21d20c1c80a4da784e20aca6d1c5df0bda19b26d0c7af07a254349234d958046006c01080151afb117c35d4d7b8d12106c20e80c7099135de37b94f69a2705a4998495f8bbe17b420c841d1a26257a3b7c0c70edd359e8c392829abb0dd437c8341037a10326abc6c12005350e8aa931a9a67528477b4b0396060b545794d2d9a5a0c644814d2d9a5a3e5c1818f869a5b0c0418d902a9a571d5c3a5879e8e6b07a42064397938e0e5c39a4d138cda237267bd2bb0b6933c66788eef006a4102678c03300763d72677c657072a09ca2f4cf8d0bd12b961af834d15c933a6324864b0f3d338656b88e5019a2b0a221c4430e0653d266dc6a90dd133367b985f50c9e0aca511c9e71446045c52c4cc383ca03a265cc7510eae151a656caab05a23f8263ac6490c9e207a633ca35162e158c5864c2da6362b3c6164c418bb638da61ed01f08061e7a618c10b238130b68d682b098570c4428e8b4498531b4c36c85f4984f4c6c8d64c258f0e207a60ac05b0105300e3d78d1297d34494283912a97c73f5c28b8fd297c3125401a842684ab09549c84bdd89363bf25e9c6f906892eee2db85b5176315dc2a1435986b254225d6c53929852e663278b98974f02f405b847697371aa42324b99a82609b404982b496c30b441004b458c0637925a1c75d275d2b8e3ae936e95a3437c28d90c2958702ec15a41af899a06ba348c73b24321a42559d293000523ae1d4828511d62f4a46ac3a911aa0a24a4b48d591aa405c14a8f2c95031c0c5614a7da1460c147d945e98bd241224bec577139d210e21e84db0fa50ece1d982e123c6210c9964979809a25d204ec509013925d611f93b6929f14ac4a744759ad6488423a48a5914a21aa4b6c01708e912c604a84b108e9259e2a590fe8bab08bc920805d05650466253856d08e502760a780f3082e00c4027854b12ce17542e8843910de1fc43e6800b023202740374967829e03cc018804f0a96139444887f10f9a0464052806e929f1aa44a3c57709f924b61838319063a3ed2481c903060a0c5c87e49039f9a0bfc7e048ed843a0ad23f2c1350fca4992470c1db014a4b6246cc26b0182558a46bd2310dc5223e29093de911715dc9cf487b8b864b9a439c50102561492433c60d0cd921760548c26904b151ca3f854290471a7407993a6903b05b427885848feb14d43efc613085d1f6624484248f9f2e8c54b477d8c1a1f723bac5190a2e3eca3a1ca9114fe13345424741890e219a1c4c775071112961849018833f0ecc0cf42a58f621df2107c0c70d5a2b8a06ec26b01261292056c2db041e02b433e82a525820372395c78f0f361e1ca3a91ec8e3f2f8c3a1887a8dbb432c797849521bd1aee4a8894f00491a665d394c7150108b63ca822d06851a1e32684788d0b18cc31c85f485830b045798b2f058a2eea160cad105822c0a30ec1f7232117a60fd8f8d220a0c147eb459d892a128482a455d8c0a160433444718b3a11c45f4855f150111c62ae84708b3b29ec5ee856117c116062f185db0c7d0d3e254834e8ab7179c2ef863e89eb17bc2f0866889e74cd4031862e89af1be41a044d5a35212ee01e812c897307840f1899688c75454768817f1e3d113604487b4859712e470b82cb1a56519c633802f0976391c656848908c6113421244638972118c70b444d90c61f341658d2b28ce319c26a8cf1026211341658d2b0466095c039814d1bc513561658d2b097b182c96f44bb88f64ee46bd8cad050e39c225cc2cb234e34aa231c5010a36398c73a444d8b861714026804f1aad0d3e23e94f929110b2e6d18cac8367180462094fa835b1a74273419f869e0b84377871f0f421b040cf88d70e15067e419883f0359036e05680da830f1bdc2a941738dba1b542fa415787e21a1c3cf411b8aca15ac09b854c807f046c01f85bf0b7a2fec2ce8187157e055c2218173150a16fc5fc8abf0226067c38b863d16122ddc0958363199905ce2df85bb17fa16f45fd86b9036206ac3b984e923822e6454281730dae1b54a708b77180630040e2811107964da48f488e10b1a4c920b9c5bf12ce25a42fa85bd17f616ec5fe84e923822e643eb86b90ef21dcc23181b318024da446b88d9106622dc93282df0596)) (q (ReplayFast.packedGroup 6 0xea49a0893e801705740f888af0ae21ddc07b8d4910fe224405880b300150efe2f68914854b106c20f8555038a53dc3c686711aee0b7c2f885df0832247c4b785ad0dc624fc2a182e103320e8c4a6415f8f62102a05ac0b512ee258c486815f0e6a1e8448f87d91306261449f83bf0036255c49782a51256079c9b58949122a2414494897f03be134c056c06b0159243639a891f0b5a2382424c41b083a107c8b8854b22d91cd639a890d0fb3158448a47a18f421f642448848921b02d44bb4735816a1cd44bb88e192de157c48a4735816a25dc39a815f11c123c68ab854b22a1212620c841b083e2122470c4190836107420f897b1012169c4a68963130a0ee43d087d9091221268a1854b227d1f9626988e08fb3106c20f8f510a963d5239ac56d02ee008c20c8015083e16d439a89828f43106c20e841f2292152c8a547358db6245a05acd771306057ca7b841b083e331c2aa81bd039a10743ca84c9038a1e342c5891512f625a42b1896f016a17c4011841d0336258c29c82f1127e117c88690f90632408a338c41b083e331c4a440b5922a106c20f8555039a1074a7b8795099207143c6858b198e247c4a4897b12d207640ae83e724ca0d6c2dd87e5106602d4425892f00360f049b045ed9aee158c4c1415f8b1a106420d841d083e0ea44ad815f198e53dc2aa8d770f1a0714424858b0bda1d842a1896e8bdb17c42ef8419083e1b8c2a1894512e224344b58973130e499438e87a10e7e22dc41a415f92b6057c4b745e7847208d4757415f804600544a8815e830b07740ae818482bf057c2f885df17521d842b9c7170dc5057e0af85f10bbe17b42f385730fb2243c2f8802305e60e3420d89190ec21cd4338892111e209fc7a083111dad23c684183111f3d19c62ef85ed083e152c47889331de63ff4143867120ad24ce20f83111db609fc7d049198be2008c179838d083e2464499854b1efa416413f90929267106c7b6904d04fe423248cc41b123224841898f4104fe420a490c41b1ff23bb413c900c9233177c2f6841f0a9623c41898ef31ffa0a1c4c9905691e3107c8198f4704fe42123ecc15f0836107c49089190fb214e4499831311e124ce20d841f221e152c88449218ae617c42ef85ed0bce243a48cc41b083e24843ec831111e343bc2a590f28fb3106c20f90270a9640822b9c15f0b1a17c401185df0bda21245d486b90ec225dc2b985a912f626144b1871d0242255c1e7867105e6199c4784573909224642b987d91243106c20f8fbd0a963ee23ecc41d02a204443ec49199232044448f4919883e10742f8802305e620244248ba90ec21ae41d4858d123e25ec4c281d9295e242e3d1897e91e343d4889902906221cd47df415f82be21260cc89208fb33cc48788489123115ce20c841b083e259c88143fb848a2d120afc15f12b624d20afc95b075216342f880230bbe107420f86b90ec21cd4371894312660bc41798809071a24e438e815f068e0dd448589570f4a07841fd415f9aee24dc20d815f0a961f6481785731f1d1f666bb89370a96106c3ec8f410ae63b5a3ecc41b04fe0a64337908a82bf107c20e880912720ea420c815f224a3f442b9c1511215057e4a1871d0b1a107420f8941246a257447890331de6413c7c9884902a200d43ec857310c6057c66c495d8bbe17b420f895d1e2619ac1408f7a92bb177c2f6841f04fe0a643359090926717c42ef8419083a107c3718d77126e25742a591031e7224cc885495d8832106c20e910721fe3cd4499c4891265256e28080230832005420f895b26a623d24adc5010be2177ca06495583961e7a4a9c03b0c06254a49acba91269254e2428c87280525460cc81268e6b14e439a494b8c063a3a498c6f9067d21c62548be110e2343a496c9850b2625ea495c7b1242124860118015024d245e093854291df47142c14735804600549a946bb8f62101a2adc24d045d0f6e18391668797473c21443b7a95201ca1bbc78d0f061c6a127c61b141106d60cc854280430edc0da401b925a0ddc477824f126224b41bb88ef049e107c20e83db1012255448b895d079635ec4a980230036008400a895b25461aea1edc377125a23bc127891712ba0f2c2ef80210bda00541ed87dd04e219ac74b424f83d2156c98f894b103e248405d83f1049e10141c98734849f156c05d894b049e0ad239ac02303d2006c8f887850f1224ac0eb455b9296006c05d82b50bce08bc39a855a9297107c20e8921101207a405d83f10be2177c20c80150f3654248d785b50a7e23744af86e9123224cc9938964925753dc0a3492183d200842f683dd04e2309420548ef925a177c01085ed002a255c40187dd07a209c46d19190849f093c8ed4377925a37046be895d124235ec4a981e50176177c01085ed002a107420f895b0cd619ec3d1866312560874a538ac3258a1e54404895512621f746f583c91bfa163499f838d11de0cfc07488b906ee132c0669452925724b46e08d7d12ba256c3318d7b12a6177c2f6866b083a107c495894b101225544a8845f21a9252e495895d12b61e8c33d894b076e25442669453243622fc4aa88b71a2616346f14d7d8bbe17b43368d7b125a37044a9841d172a25544a8845f124202ec010895b0cca365486a83d3125608749624921924224b46e08d7b12a6177c2f6895b1afa) (ReplayFast.packedGroup 6 0x166c71f8df719c6366c720854b17f613346094c0588b2383a23fc4851bfa11fc707844f1c0e122c70d86050b86170433685eb1bb6494c709856f1809376e24584851bfa386c302866d0bd619bc3cd8ddb03aa0acc6c9858d0f12170c0e18dff0ebe1b6c2058aa29bff151c93f853c9bfb1154246847f1949376e242848b091a11fc6ed92e31c3516469dc85909bef17140a787429bd72c643608b169bc71a7434f8e1327ca36d22cdc59b092e122c71f459b9c9611fc72d45918b22166c24b84a31bb71154652459b8b2232c424c84551cb516462c88e1b0946325a2c8c49d093e32c22c7c5c10b222b0455e858f158d16462e085910b362f7a107c6890b8a0fc41074dc3801e45f25f4c60b17d1370612b92268c2f185c96f4dbb862a05344114da381e614442724d9b8a6238c25e9cbd3027e15526cac6070e2e510a6bec4a3219135ee540837c9aef427486f8307202135d67718f1b060e3cba6a8d0b5200e0c1c84a4d2d9d324cec7574d2182223b42689c717272d340e7d98fa3060e3e12678c60d2a39339630386e8981b3aaca2e8c0c99b318dc31885f4999b0b549454cc7930e0672651c09b0cb209ba64ec67b05aa19949454c87a07e0c2480e4c5d818a0092614c3a703ae0a9c94c4c2589a226ca5f4c25704112f4e2a993350df60bc25d4c60f23c92d36000800702392c9601d8245193a252a550c0f309cd2a0e29692489483011408085310259093ea68824e94131aa429792428c5718940fa86070e2646e4aa786570be9189e0158a828877189c31542a18c36014c150843b234626b2005c00b199927860058c289393002c999468580161a120b9c00b02e51f5e00587d680d3002c03449af8016340a375c00b0dd5261e00592f28deb002c37a4985801655820b1c00b02c5260e00594be9303002ca2b497f801651a24bdc00b270d23f6005937891f7002c7b948f7801623da467c00b119d21060059208907f002c47d41a58016069241cc00b233520ce00591a0905b002c47e41438016050a03cc00b00f1009600580248beb002c2fa438982b60b8418f882d106620fc1c44387907220d43ff882f1082060c18f827f070d25de4e489e092e725cc13a8f1092e73fec13c8ef092bf257c8c74475a35a11d4939955692e307f44b7d3cf171125ae767831d1e3125a67728ef892cf002c8dc865702e52596154827a92c70a2c1468f6492bf0a2c1468f80894b1294802495d88222f8401a924a92b700d42124955839225524abc1f903ea2f4a48cc5dd123121fe1e1887e92a7142c4a948718bf621c24a8c3a91a591cae3ce872a85471224151494d8e4e2c92057c2dd015d1f8e55087e2911f17fc4474949807e33924a2c03f1b35250e01f8e0c928300fc62e493f807e395a49cc03f1aa124de01f8dba926b00fc6ed4933807e35d2498c03f1a4124be01f8ca2925b00fc72c492b807e38f2494c03f1ca5248601f8e24923f002c473927880a316ec0284031806254da48cc5e5135d1fce2cb94ae8fc7194c520459b8b3654e22f0c1dd0fe515ce2f985e10ae505860b087e2922f02f440d49159e0609f4771490f89a6029c332919e921b00fc6fb490583f207d4482490b837a1022482c375126123c611c8eb291db07e40fa8a81126226023f0c7e107ad2156825885527ad239e2f785e10cda18760f9861c91c33ba413c8ff4915f09d41458f088ff31fe442683f691471e8c331873c87130e24195487f8f4a0b341fc485d984e529a424c62504a64952400c00b2a891f6628490128e4300e439047a18eea3eba39ac03901e61c869ed84288ce319c48ca90d308fa431a338d0d121b61214861446388c642ea334c58b0b0a1c9c2db45f19e4a430425090d48bdb1eac90f45df8c0a19a22b8ce7f1d35107e3c78768883b0f3ca2743b7805e0eda20dd1211e911066873874121a5103e3c6876882bb05742ca83c110b90efe8b58f7722ba123c7b343ab9e9e12147a9438b82223e12152c1cd099109861a391f083e316b42a2415f8f5e52ea099c3c72419006e773801a824341dc80382812165008e1b1836f1711006e83b900704fe3c7200ac0bb11d9002e20d841f0036155400581331aee331c0118419002a24544c189490ac60d6c4b7853d0a7e1ae4087918b02422614093893f244625341709473106a20bca2d83ab242a255a090c00b083e106400d89151aee260c2b1896f0a7a17c42ef93f081ef3f7c7e9850922c1006e00d89768163140c7e8401b8016006c5a688e0803702c40058d130832107c470897b0a7a048435c86db0036255c4c2892f03ce1c740af83a9079e25341308161071620fc473890b12f6261438e80f70e7d04860058d130832107c29e86b90db624544bd893f130a1c7409080f7925a258a05acbe90a36141489c40b3817a1322005c00b0bbe00543ee40b18fb2260a005c9630016368c20c841b083e02cc05880b5091e03dc7b040b38836107c059884909123dec2a58f6a81ef152c7ad40b58832106c20e841f11e102c62508487016102ce20c841b083e458c2a591528163106c20e841f1ed2152c7b8400b92c6106c4bb94f70f2a107420f8555039a13240e2878d0ce20f9c0998d77198e02d42c68dc3077e0a9448a898303b205dc20e841f0b160b7c207841912f625a44bf815d08be133433d8cf100161c8445183a31002))) (q (q (ReplayFast.packedGroup 6 0x3cc6c68c8518c60d1c0e88797068634ec17781ef009a25d41c687c3089a358a4ddc0430a724c1a4c7c3f514e2098416582fb05ee33149f68d8c87eb1e240e1834723e22214a3381d503a21e5c1fa80e3151a0d047358c3918e626ec0aa80d10692263a735c1d1068e1e5c1a0888528ce0bec6458c4901a205344c7834913212a36442860b151a318e1268206951b29c435581c3110a07441a3878923e2182c3cb8343232e0bc4008863d10f126ee61c81c3068e1e248f881d518e6038c54643f58f12070c1a391f114e22214a338261059607540218539260e26ec17b83f51892038c6458a8d81a227c24ddc04325d609841658539260e07543cd82b5068e1e5c0e8834327da519c6a38db3064a1e240e1834723e2075407189ba94e3070c0e883470f2e29c410683430f1247c438d919694e32214305813125be09346af8315197d221613082cb151a5084442834703a2170c3cb85c514e2318c76d8e6b06163a6c9f68dfb0686152c93d8df29cd709841658a8d284229c44428c631db60c442e185c51d9e49ec675854b19b9318e11f82371a4e30fc2a584531a3529c6442835d06c60d1c3c485c3038647c45384a8d9dae39ac546803d068e22141b1835d06ca1e5c3c4871b18c6506a76dcd270a965042631c26105961e240e18199081229da546c885151a30fc11f941104c20b2c76b84f91a4e0d941b183470f12170c3cb871b18c52a36189824518dd221676d8ed704c20b2c7748d35061e34440cc8885282213e46938e6b068e1e242e187970e36152c3848ee5187e05545464ee99db63b5c7358261059622141a387890f2e0c4c18594091c06066438d8e710a0214dc70f8603007610a443187cd18a231bc772c03d283539c62e18c0c9cd739ac7388dc89db722143038261059650841a381d10b861e5c76d83411dd2043c1888e7f1a4e50443b081511dc93ba61a3879703a23b6c1a0826105963ba465d93ed281e3444697829b18f13ba62e185c5068e1e5c0e88edb068649ec1a086ab04c20b2ca10830b1dd23bdc672853919d63bcc66e4ef784c20b2ca1085c30ec237cc6fd8ef38a962c42774c3470f2e074476d83410c0e09841658ee90ec239fc29c863d0fed3ba6303863d28853b6e442860704c20b2ca1083470b86171474d8e7f0ec23b3c93d88491dd233ac65d8cdd18720be42a581551db63322774c8851d363b3c424826105960d1c73f87610c0e50842e1831105f6349ca088d091bfa3b962a58edba88618f45194ecf997e0c4467e4885868e098416581d10f2e08341a18ecf1cfe3b5ca108761110a0c4417c8ceb1992181c35586e905e2140429a801919ae3524301803b19ba0f2c71e4885868e1e5c0e8820d06863b3c73f826105963b5c3b094211a4e32ec284815105f6342435582f10032181c6a494431a361c1c4424ed79dae34d418a8cba9daf0c441898cf89d9f0d1c3cb81d1041a0d0c74d87890e360d1c3cb81d1041a0d0c1a3878903864f72442ce3d110a15a274dc34704c20b2c8c593ed2856342417b8d109d2f0c248e946c98e6e1b22104c60b049a0822747ce8f007200bc61c4e8f99ae00ac62a4e7f9cfe3a3c667830b19a13a3e18883171b9539fe6868cbb061a34426a4c5c30b8a35222adc6250ab539de0a88e7580724fcc42b4e7382a22bba738c3131a1139ae17e82f91a69398e11e94c89a93188c2234cdf8a9638f466f8d489cc30d345c84e598c060be470b4e57a3fa38aa729c03d024d38de71b8e0305fe3722559c0391565393e72383171c97351c11c8c4e9c8f32fc11c8c389887310c6308e3d8a96475a4d6cd5518c208e44d64e398b8625c47f04e37860e0c646d94e2f8b82170c62d91fd1bb633aa712c601060e540a707c69d0d3e383c69346458c86191468f847b19fd38862e185c11b7247f47204e1d8b8617046e291fd1ccd385e8b792c31295383e9f28d0887670ecc6c24e0d9296180c961916e9c0311ec6eb4dff8b86303438b8dfd199e055461c4dfd829e05446264bbd9b7236f42548db68de317fc946916e8d331c6c60645979b7e152c6db4591996a0c1c645458f89a22fe223fc2c925150ffe0f08a7e876747f46ce43898d322ef4536836716b909861d981770b2e11fc2c68bef1bfe170c23f8be714fe04dc1d981770b222fbc33d85970b1e3834087858d0f221e246fe82610de21e9c5f886db07fe1d941e8859b27762eac9ff83891bda36c41838d0c87130f1c1bc837516022e5c0fe83888de30f1c2e08beb0b862f9c3c887971b2e4dec1ff837507a22e5c5d586f111e50ece23f8e0f076638045f785c517b62ee40768bf314fe19ec1e182d503c23cea700ce0f0b1a11fc1d98bef1bff2ee45b78a7f03c2170c5f382d50b8a2f6c33d87910f120eec2af8bdf1b2e1b6c3b2865d1e750ece23f85c117d6170c5f387890386485433780ed17e62dbc1e48e01079e2eac6ff91f1068e0dd41d98b969c1f11fc55e42618f12070c1304e0d9c1a16340e581c3033a11fc55e8dfd022229fa2cbc47f0b822fcc5f58597157938366398e0d0c0a19b432794069c1b4fe467a4dff8b86365a6fec47f16dd376e736831d1a4d316e62d8cf919760c1c6644c5ba89637241828d348b3717ac2ee866c8b2311fc2e28bda88ff164423f859b1c16127c650459b88fe16442e185c50896115c7118c5b08aa) (ReplayFast.packedGroup 6 0x1ba4693854b0b22342401981cb0f36075471e843919fa186419782510fce08ac00c94e505651fde2cb8c3f0dd2349c2a585911a12039469a8e0f0066072c13082cb1d2a21643db88871c7a368c67e8cbb0fce0664546477d8486364a39ad4291c790f2e01683cb26d9165e2cb873501ca072c3be8c5b1c5e33e465d850708a6085466e8cbf00a6186c22b8cd70076532c9b6477d8dd20394019859104c20b2c0cc803d2986049ca0d85010a6e03bc6e48d091b7e36d434e860113b5165e37480330b220984165877d033200f4a0d84530b2d1df639a80e51c5e152c2298cdc8e6b1ba4072810f1bb6114c22b85430e6a152c71d831d1a351cd607286e91bb614242e18c06838703940e1444d8a863032105c5c31fc1070e72e831d1a45039601981cb04c20b2c3b08d950b22082c07281cb03aa070c6848c8b04aa31246c280e3029e263a1e5d1fb0f21082e01982610596072c3b08d950b22322c1458d8481cb00cc13082cb0ec24fb40e585911b2a3322019c77d0066098416581cb04161cd4a1d8d950eba113429a850101ca114c37487f7006e0c5c6fd8df31be238f430183ca8fef349c68d8d2f1a2e38f42fd803907951df60e580e504161cd4a1d8215286633f239ac03304c20b2c22685350a72140407284530396082c3748591197633746758cc919ae00ec301842910b21edc71e8215197d113601981cb0e2e39c2072c0330416072c2c88261059603946278c3f18920c5c3558c390a72344a072c0330416072c2c882610596170c38b860701ca34246ca87f70eba14d46978d171b2e128463c40e58066181c0e5871704c20b2c07282330486113429c92691c9d113630381cb0e2e16443fb8d8481cb00cc30381cb0e2e164413082cb01ca043c29c87f7089a4e5414b8dc481cb072c01987170f3607543c485c303863f84128840b056a2a8c6c68317198900ce10580331a6a380c1448dae80671df42c88db30416344418e8cd101fe1cd40e582610596141c072803d08a637cc0968537192237c4019936d10b21edc71e8d47042b01643f340e58e6a141c3be820b1a220c746688261059607542e181c3189e08546f88537089611546f98c911bf203942a580d3140908563be8c4f0e6a141c1058d110c02072c74a88590f6e08541288d471b1a38f40268e631be6113c6fc42158efa082c6888c4f1d2a216440b87350a0e18042c88db3039621e4191832f1a8e392c026821527820af46c64879a5a2072a3c8c02d009a08e4039477d8e6a082c18c877d1a2e143c2c88d090396221442c87b710f233f41288625065e49543c848858bfe31e401a842890f3082c18c87350f22114c71e8d1a8fcf094475647918632082c61f87350efa345c2c88d0903961e240e18e9510b21edc3c88cfd04a20cbc940479198f230fc0ea81c31c7a346c2278d2301ca034c24a89fa8efb0c6418d8a7119751cd610586e91a4e39b418c8dfa8dd3098416584df284213e47174615a7ca37221fac7170701082eaa881cb87ea072c6f6820b1b960c6418d8d0d097a333a105c3f50416379c30a8d69050e3232105c3f504c20b2c0e58ded0416343418e8ccf0332221230ac3f5039637b41058d0d063a333c2c88db1071a098416581990f12070c8f883d684170fd42c88db10f360754305820b071a04c43ee824d001e0ad4135420b87ea35a41fa8c8d04f236220e8c2f10022082a0e5c3f50b2236c413082cb0f22170c0e586070c2a1ba4a218c0d0eba1d846cb85351bce39fc6e781d1090e38041d246e987ea17042e185911b6247f46f08615199e142413082cb0f2e1c1c374853526f6373c01c877d1a1a1cd42298dd30a964db442f88990ac91cd6301850904c20b2c2e08dfd1bca1cd23bec63d0261074630386ab03a21e5c9f582ef00220d0c12688788dd30fd42e085c30b2236c48fe8de10c2a333c28486070d56098416586e90ec239fca338dfd150d18561fa85911b620984165940f1376379c6868299191916461fa82610596170c2c8830306020bfc3be8615199e343429c929d0c7a30323bec97519f1185638b83a90f12070c30a82570fcd185638b82610596170c65d85391819164616f83f50b220c2430a8dcb2876380c38b82570f12070c3f346158b220c1418482df07ea098416581d10f2e256c1a08ded1a1a508430a8de10a121df46a2824d0ab6003443c477d87ea519c6268261059650846f0804d0efa337c6e9477d87ea519c6268c8d0c2a112c6a48dcf089e00346ee88790efa034c24a823315b6379a4adc95b0b210ae615c8115058d256eaa88305021e0b7c13082cb18b65084a738d270a0214d468b8c7918c6114c68d8459288e348c3de849510be256a631cc7903aa070c61f814f1a0a038c4c7c0d1132d164616f83f5089a1644667955119765014639459187ea16444c784bd1a19263e1fa826105964fb42c88975033213e45f48d270a0e31e4a6185371a2e17fc01a8a8d1a92263c68d4a8d801a4ca2538c261276a0b2a4bacded17d234d22c8c26105964fb416f830712ea16424c7cdc7288d25d613082cb27da06642e085b50ec60a6473c488584c20b2c2e09418889b0fd46e58cd1089a38dc5f48d10889b33441fa8dcb04c20b2c2e185390e2e30321fac261059629c4a1088850c16519c1fa8c451b3a105c4c78d850d5626ec662830d0056)) (q (ReplayFast.packedGroup 6 0x12e08e80ef04c61df40d78c3f0b861ed461c851f006e3aac60587eb0d3e1a7402547eb835e30fc30080330d9a234c40a820505a231123dac77d0f69070e0d78c3f18aa00ec0e147b584c20b2c27c8c610a0e1f023bec1af187e00cc13082cb0a02098c35c84e518aa00ec5a286a109f2318434e81c30e0e06bc61f85c312e11a860d78c3f0a021ae42728c5500764db442f88b510b220a44318c231872150c26f804b0d3e165c0e1869980a24fda272c1af187e18042808261059614dc2948c3918c200dc34e80f30d3213942a5844b18ad1a66280803304c20b2c2e08891110e1fc446591c30d4253ea131cc6f0e2e098a077c11d01de098a2e6c45b0c4618fa20bc5dd0c7d0ece13082cb1a4e13e465d40ef8e0e00cc38b86370d3200b420b85cd01de18041d98de30d9a234c40a877d04090ece3838717005a0eca077c02d006603bc70f45cd84c20b2c9e485cd1c3e33e428284f91cd917369e482610596146c2838cd709f2384a20bc69908aa112c20b8e5d0f6a37dc67c441784c20b2c20b85cd0d3a1ed43e085291caa37dc67547c180662dea20bc26105961404283851f27ce105c27c93f51cce0a6465444178b86171466e8ce719c6105c254855f17f51736300802d0066098416586cd11a2226c3da87c10b9a33ac2948b7a8f8300cc3e0814f10451f0666e854b0ac91ed613092a105951a660d7803304c20b2c69a8e0f0b9a32ec27c8d270a0e54145388d168b9b00cc0a78a56876700cc077cb450486170c2e08daf01de1a7c34e83b2823b173462681af1a1a37f401680330f6a373c3e087c90fda1a646f080f30a12047234cc26105961e242e18797284214a434c47c1805a1e44a16804f00de11546ee80d319191ed601982610596180ca898de128424f946f685971b6117362e68cce8dd300b411c93828b9b098416581af1a1a1e242e187970b9a303438d93ed1b9609841658297279a379a2e6c261059613e46f081af1a1a313401680330b86140429c85371bda373c34e93cf22cd165e2ff8e96835f06bc2e18033279d06be3cb95510f1206bc38d8033171115a66378c610a1e31520d7c1af0b86303420b8dff0c7a4a72230c155082f00cc52b41af84c20b2ca1095510a7214d47478417189a30e462a8c6102a206ba20bc261059614d429c8e8f0a025084aa880330b8217142b48de11b9e333c20b8dfd01e6047457787e90fda17342e585fb110e217c6d18aa11bce215c2a593b1285a375c02684610f6915a613082cb0a6a14e47478501284215a46758e13029a165c4bc942f1bbe091c6ce459784c20b2ca1080330b821f243e687ed10c6000ca4181770bf616d43ae8e668ad3098416585350a723a3c28085690b2e08fc01985c10b8a05544bc93810f861f243e687b70fda218c71e8781085233742fd844f19ea339c9d8847d19c5165eaa88261059614e429a8e8f04c20b2c29c85690066170c2e28155035e32fc93d8cdd0a9629520d7c5010066170c3cb85c501e61e045778e770fd2172c4438aa114a24f3c5c4937b14ba06bc52c456984c20b2c29a85390a0200cc66b814d0f021fac3e2889712f2502ca1385688b231f34313443984c24fbc1654413a7d253ea131c0330b8625ba10bd2690689072e2f286e6838700cc62a916718dd03be0198d9322ce36ba019c1cb2aa200ca072d3e51ac9012e2e185c1189247f463040338dd203942cb804b006638bc0778d351a3630fc65d8507029e112c2a18a8681df00cc02585970dd203942e185c5082603bc93d844b11ea150c606863d150e2c340a78e4681df039466e831d1c7500ce025803304c20b2c0cc8a8d01de352468d40ef809600cc13082cb03322a342c88d491b6e506c64d800f053209fc71a8de91ae1012e2cb86e901ca00cc0e5859104c20b2c21c804b1b7e38bc630819929862a3429b941b005a14047098ca9001e4db442c87e7102e26b414f827f288235e2025c597087203bc37482630a9603940198261059638f4025819918b61f0410b8413009e10d425484550385104e0728c6f063a30e2025c0ef1c7a1ba421c82630066072c2c882610596012ca618a8d0a6e36d43f38d4c809703bc71e86e90b2e10e4131854b01ca072c62d87c108aa070c10b84a9086a012c0278412842f072c2e085c5042e0c7465f8ce312da1f9a10bc0e50b82171410b896d1ca11f060728e1f063a335a0e1c1c319cd098e2a580e50b86108428282630a86303431e81fd1615098e71e803304c20b2c0cc8a8d04c6085a209c7e71885098e2a5850500764db442f88991c7a072c13182510aca1c1c71c426398f6159401982610596170c38386c1182e1d8c6cb84a11ab1085e07281cb0b2237243f38d5e81df10e42cb803304c20b2c3db885901de530c3fb850118b103be2a584390b2e03942e18c5b01de33e4637814f151503be43587bd0a9600cc0e5879b03aa0c74300869d0a0e30e427280ef042e32fc197825105da50e49204217809e21bc3e0886d03da104c30d8239100a085c320829f04c626fc66047f790de1f0443681ed0826039401981cb0b220984165819929862a3429b8e1f18aa36d4300869d009e1f9c6a6861b0472201410b8641053e098c4df8d6e88731ba4072803304c20b2c69a8e0f1a4e152c28387f71a2e10e443587bd09ca03cc65d8537298510e62cb8c3f009e) (q (ReplayFast.packedGroup 6 0x47600291ae81df00148d440e5800a1e7a043c00503ad016e0ee83bd0ff21782028c0050d5a52ca025ca352a5a2c32019c6f50e350026002865312cd001602581af038600242298051000a082c68d88711a3e11ec1438cfe800b0144025800528ce34ba002c0510b8a012c002800908a606bc0e18495006a17049d8820b0066346c1d98d1f084a152c04584a910b21edc43284330b9e119a02cc70922cd0146028800905160a546c64051801209fc14c828b1ac636a413082cb0c0a193c4c94009800a06bc00493d318e500ce00281af0a0a0eca004c04b0012519c63c4009838606bc02580330b821714301800919624ec4650845308fa326c70b916f0952216c44180ef190900260d7803b0c060984165800518e613e465481c30066170424988c510be0a5c45a8c9127da06642098cb4800b001423d93b9001235fc63f8cb08013082c00293b908f633fc697828718f100160d780510096114c0e180091ca238ec23e8004801306bc0e18009092a11f46504009835e0024288804b08a600e4019842510b2218c3db88870fe2016471187811c7a511c6eb8d4f042a36e202cc033035e00e40048511084a218c3f8804b08a6016c1198781000a374c38b82551c72346a002c1af0012144401c842510b2221c43287b70386152c25480051b450026028804b08a606bc01c81c3084200cc13082cb01ca01642fd920f10b21edc4328087023a50847158e410952505c321800508ce35540bc8009109236fc1978de1279239ca08ec087035e00e40e18059241e216402880e51ca239b408e8614810f014422e80871b0232d413c8dae810f11ec13082cb284235e465482791b39016602882610596016422f808728424ee4733405980a203940d780591cda4f946e4811d10b2215a08ec0f10386014402584531c7612a401987b710522194a0b80051abe0474171405980a2039402584530386098416594211c56399c25481d510b21edc432800500b205e46df40058ba6174400241d584c20b2c3ae805101ca06bc01c84250a0210e20bcc0f10096114c71581c300661edc414941705c6355408ec3231091021e1308087059503960e181af04c20b2c249847d08c2021e22f94211c8101460e181af023a014423e8461010e3882028c051035e17fc01c85270852216443287b70b8a012c229805b0466070c01985c100b2021c70e8db7276218147108179282e039469f81f70c9e18942fa869b29e21c1c93440598f6e1714025845300b6070c2e185c105be47f470e8e2b27623884a0b8d5500b21f9c6f08d9d0482519c69340518b861704028811d010e4f120bcc1c30996170c2e08e2119962ef42548e56810f06bc2ff80390a4e10a442f88b510b220a443180330d3e165c078944d29e20f9c34c400588ce001421b405185320a1c0288087023a012c22981c3035e05e423d8e2110e2519c68d41798096519c67f408783de06bc2ff80390a4e10a442f88b510c61fc442c882900b6070c01985b90d3e165c078944d11420ca417286cf03b20f9c1088179259e25740438844823b06bc2ff80390a4e10a442c888700661a74a8982631b45014614381af0bfe00e4293842910be22d443187f110b220a435c804b08a6070c01981d500a221c408e88490646524c710847b01cb03946bc4461835e070c24a8493277232c222fc5c10b8a39e49d88e5080b7016c22f81af10ae070c02585c508c1016e22f81c30096171402d846188c20964a994461838606bc23e84930b82171469793b11a3d016e025805b08c21c1ca3384d888c3016c025846109b2096458244d990b21edc22f8261059634d4a108d270096114c68d85c31fc238f41298cfc88c3016c43187f108be06bc01c803304c20b2c2308d3528421c5c69387811a19118602582590b8a54cc0e1405b80b6082ea33804a823b353c23d8d3680b7117c02d8051035e17fc42c84110096383c2308d2f0c8a082c1298cfd03de0472105c033035e117c70794f10e0e082a230c45f0f6e070c02585c10b8a4ec468f84a9282e33f41298afc80b7016c0254051985e06bc29385ff0d72217c45a88630fe2216441480390066075471593e51b6e1a7c2cb805127ee53c222fc033035e252c40988610c0600e40e1920f17c232c42e285c104c20b2c9d88033035e070c5a282010a02149c23e93cd1ca107560d785270072043c210803304c20b2c2e084df238653ec2a185b28387012c22c81d50386152c72a81d5038606bc01982610596508427c93e51cba36f4673869f0b2e098e2b094f083ab012c2298e2708b2012a0e1c2630386012c3cd81d508b238fc22f847b05660b3a22fc1af04c6070c71f8d532772475c72d8ca50f6e216433942cf80b2094c95542638066170c2e28b748387070c01985c316d9070e01985c30b82117c5c041af835e115c02541af806617145bb804b180a012c0d78e0700b7016c6a441af8952382c23d93b91ade386c1438c96823b186c403404b835e012c1318c54809706bc025834704c20b2c3c485c30f2e108408e8c6f0e361c2460681c309f21a8208ec11d007606bc025803304c20b2ca108c610a0a4db443187f10f0230e429c87c084c7098416593c7035e012c1a387890b861e5c637871b09ca30320e1c1af18de31842b4869d038506be230804a823b012c0d78461187d03be5b082cf09b1) (ReplayFast.packedGroup 6 0x9dc1268343107607441e78a3d13320a4e50282931425074613b83dd074e47740e8844c907719bc651883b13762d5c4df89b8907719bc5558d97107605447f64a3f828e4dcc0668a3b03d2095c12d9193232128ee8ed82531585286620282bf143228fc5434a19953a286408b8a3a93e717fc30194ed20b921ae30382cb0dc517a64d68fe483173f642f494cd03150d56312826285ab10cc3364147828e181443589f2828f18f44f982d5019a2b0c128821d028e256216ac24d158618f4066414786aa0b540a34b2d85520972594c7950f0e1c6a591cc3123912a7ea2881ae95331e640e78558880f101c06e4a97a5ee0e4c9d480b7010d29c63af860d14d710cc33549f393e60b5415f8b3294cf25644f4c367134d25a632b89e892b72a440888ac88e671ccc59a4279a006256c4b482791f05297652e827505163c32524c60d1c85291e13c8fe692d7005c4b54a1794e209d41458f0a93d30e5413642e585ca490a0e0c1c103a6038a4dec19f057b26f44f482bd165926f616b82bf1379277e135826d001e176c3ee49d7a93e277a4e5ca1705ae0afc4e549b997de0afc59c498b96460b5c15f898a934f26e44eb499d933a275c5918111134d277e4ef82bd1651267616b82bf13390b9e17388fc947b28f415f8a99152e29ac52c819f14cd28f651e8a3a947f2c7c0888a9e947b291c51e8a49033e28fa5b2c4f904512d860f2819c93e31d3c4f84b2f8e020392585c27716161ebc3a683f105620acc02e8ada96174e741ac955a960b01741174aa195420b447f946c18d82257a581d31b09b92bf699a8cac95df1eb412a4adb83aa08ba550c9b305ae2c52545d1dd17a529f613a828b1e1e3c542428f0a94e352947fb4a5d9dda09e47fc4a5596c639845394a5190f61bfc2fa4a458bd609c2511cbc3051329cc2af8bc8828f2e441448bce82131adc08484eb028d074691981d080bf0fc421c805e942705540a88e92940b3d8c0a88e7a93b73d344dd830921ea0a4c79849bf8cca276c4df49f18eb603924f3c9e705264d9a4f3cf631d05276e8e58fdc937f3b5476e84871db126ee76982931f8d26664cc8b59029e09e474149ad8a3a147c28c916893333b4c13c8f9c8e031c0437e85f493274c7c4e6499195560b5c4c6d35b132d259e4b3898c92bb195407247fd8ffa0b544ae496392c652b24c7ca131d9a0a4c7ca47158e1e1c54072498997320ac24bac64f0be925ae00e814692cf0b5c52c495d85ae27c24adc275051625aa422c10d123d0e4e1c980972825101e1c98086880b279c5118a8687471d343ac80e485130d6c5394277851209dc09842d3a22a445c23e91188523540415a428fa2ea526213bc96705120a3c30582570c7a10fc2028407019a06ec0de81bf0f0a1e0c15a83430fba003c0088291139a09da148d47d04de0e8c2f582f0851f259c144860b04ae18f4066828f07c20ac41488d8f12b50a464b9898913360d9c169428f8c7a0334144825728ce182c4b38ac3234e1f745da917500222114522828f174a09dc2cd866f14b648fc179833c851f0a3c6518d8f12b90a3e14782911b1e256c0aa8e8892cf240c144495b92ce0a441478f4a84ef256c13b828f1e0d25ce4b982d5133125ce4c882d714e925c6106806d04160cec21985f492db54ac58149679e7a0a4c88e495da28e0a4ca51495b9e7a09e484046698cd216c2481c24d026123863d687669197184443548c5aa020ac2457c7030865216e63a92e0900f17ec2c8472184a249a22c8c51d029e520c3908863000e1642144c289100e4b8ca4b428985120a34145885b1eb1229e293831d1689228688f831d1f85224607f85e0910b1bd40d748838f5a1c6a42dd2e310b521e63a882ca90db132426e486b98ea19b242dc289115d2116a7182d5057e2cba074c1e901d1210618a903e900f2384147827705123b8497188d48d6b03fc01244a58d6a12923fcc6130a5e336a3fbc1e502ce06723f6c8390ec91fae188831520311fa600481728f9f0c4480847c1a032463487547b5a9b6535486e479f9dea4d6480a479b8e9a08423cbd0111e4e0a5485c42d385a60b5c5b247938382074c07447898fae160a3c0c0f30f02152ca2487e88efb040c0a3435597460d543e746cf8f26162235ac31d14f91abe4ac86a08d5b180401b93bc8d434d8c85941438286155234cc64f137d1916345820a806705cc019462ba06242b411a906e847708ec1208fea8c2b4ae44b9901104fe41f22f0c20b05e1173e3eb858882eb1c9c0ba45c5862e0c647d945c39e42430c24190c08b833dbc9ae90d508fa43222dcc1e503dd16ce4818c871f1515a6236872f114e13220b7c26502de4b4c1594511871a29a227cc06100ba021a272c1c723ea462434084c68217042c35a8d0689b3180ca2244d58bfe4a52255c527114248a4a40447b8e520f443b44467812e021a230c087130e047222fc45f02aa053c7c4445f9d3a05447454005800a30a221dc0050c5510e6002843a886f0014aae4433800a33a2209c0051a550ef60028c3c81bb001406e4157800a055a1d9c00509a90ca6002946485cb001435642cb800a553a131c0051f6d098600284aa84ab00148c04211800a51d2105c0050d5d07be00293508213001408441dd800a4c2a0ebc00523b1075600292508387001490341af800a21020bcc0052371)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25cc11f8237187525ce0368c4b0472342a4b6c20d0456075603681d48fef1fdc1ec46cf8f4a1cf4963935483930724367496b9dea0a0c7ff4967852a09f478a49638bee2a941e18aac92b713ec47a49599e7a40b413f908082d70e940b585e1074124568438f5704fe40ea475c96b010d1b862a38543032215e42da436f85961b821b5c02306d60d741b28a7686d70dac5c441b58b6a06d42d7436b86de0dac52648d7a56244c424a8f4891ab404483482372159231680590cb060e426243dd1d52015216e1f68086907723a475a408fa0ee42b483090ab2152023c8534647819a3c84805827f20f5111e2f18446895300ac6dd447d8c0608e4a6c4385819a3a8a047c47d0c8e023c2548385282d20d632b826c905f03346408da5053234023feca2714560d8451c47979e3a42cc14d90a4850b23ac06690790509188631087048cff3e9c18e90be8bef0eec1e383c915710d660668796869f03341a78359052a0a0c7f74359819a2452146d3a905190d3e0669346863f03348528f1d052a401a166c0cd11aa402478f829921790af660d8c01176e19fc5a442b18c8e0d3a090c0cd02410a360668d6126923202145c5c3092a11f4792427b819a477a13bc0391f0909d62fe9510828f05440aa8e8c819b09dc0a3827b0c0a03344da88e5051a1ff413a83752a022c2a13ac7fd019a051c13b827b051a23944da87b123e206fc159879506b21d7c38d40cd84f6033413a82530c0a1ff446242758c7a051c066825b04ee09ec302885b28ce0b3477340cd84f6181413b863d019a21ec13a828b04a20ac44c483d127090a2e43d82750c7a03343fe82b3037e47c43d7866f04f509d643d83eb0c7a033441d827b0c0a051c13b83a9131625dc42d88d7068e100c1b989d7134e17dc4ce895907a20af421b82e124ca20d4417831f04ea0a2c7824959828e269c13b827b0c0a216c4bb8a491aae272a46bc277028e09ec302885b0c7a25dc4c5883b13d23b9a42dc85b270921ee31e80cd1076051c1f087fd0562094410e89b70035216e96683d107c120ee13d81472aa209349dd87fd0c7a0334158898b059a26623fed2e304f51fee38083408e5b07348d882b484cf099c1eb46c1812e53121f8c453266a2122149c01726e22a3213dc27b028e2a8213dc63d028e09ec149825104ae096c8d980cd056a07341f8844b13221554520898f029e1cb21f8c14704f60a4c128931b04ae18ec31a825b236609dc06682b1056a02fc80f83f113221b04201887b09ba49740a394db1ebe035c4fd479b92b62e1a133c267071a1cc6380834485270a4c360814712b2264c13d472d828e1fea360c1470ff90a4e066827b028e182ca33824d25be0ad415881bf039a1b0498f91f10f0a1ebc8d389cd028e09dc14989671322155c28889db0dca14ac46b46c1a8ce182c96f8147052625ca2fbc14707c217dc13b427b8c7a09ec12d946712b20b360a3897713d2262a13dc14707c209ec1bc898b059a051c1f0827b131618e41bc872c84f7051c1f083eb04ee1cc412b8401080609ec360921507a2037413581cd001e04744ce898e8d83051c4d38977019a0f841f589cb10d61b02398c14712ee262c53381471316182c396d2df052517de90a83cf137a272a1dfc34d17410d561ad836716a90b368d9815512b10a4e14989e6834f0d5412e414784ee051c0d3828d059a216c56b42cd87d655243d887110e590a36302855d24d21d6467083eb057d069e0a382cd051a02ec22c80e9034d0a36166946704f60a340a3827715ae25a41f581e92a921ec410881c30ca6526c51b42cd828e0b348ed81a6859b0704146814704ee2b5c0f4954901c6554438880b704f627dc1de428d828e1604066828d28ce1164229827b059a02ec15a862515fa4952166c14715ae2fdc074428d828e160406680cb01ce115422784db059a02ec15a91db2ab249a44b685f70c16181c1df8d332366258c146828b0486146ca668f6a859b051c2c08ad703d20b32168c09704e10b360718bf7026209ea15fc2bf0ab9069e0d382cd05a22f32396c43325c11136398872d19b10e9e3028a6a857f1e6c8db4279842247b20e8ca43297a2d220a3c14726e6033451d81e907d609dc13c825704b62ed40e89215079e19bc06e919083a309e412d80e7176a051c1b981d104ee100c128825726e6033451d81e907d604ac31a863b08aa113c28089b9057e2a5c337866d0b36479c8e68a1714ba1d7c219870514fa400c29e85490202049c013948110b21edc8eb8a471dbd0afe0a381e904b6038c05b8bb506e6095c0e89373019a0fac13b8a3f232217ac32c83bd0e0a2374296855484f3051c9b980cd147607440f483eb04ee057c15f83cf097a02045da866f04f10afe0a394bb0f0a057c0f49373019a28ec0e882770c6a02045da80e30cde02e425e83dd04f62c6c12e427981ba09ea0e8c14726e6033451d827703a2095c12d837301ce11541d39191142e19bc2cd91cd07a21d7c177854704f2400ca6e851b057e2c7a1d3c1d104b6095c0a380e708aa012431a81e901c602dc8ba8bb506e64dcc0668a3b07d609dc0fb92f704de09ac1de88fd131e17ac1e7838d021a2864276870483a3051c9b980cd147608cca5d815f0f0a1e0c337808125662ed48ba8455089e15640e8827b131e25644b18ca31b2e30ac69941d18cde) (ReplayFast.packedGroup 6 0x1be41f7801f1092070c00e80b70ca249cc6618cd91ca6120c8bb951717bd099e1c0837b00ae370c51b826689cb12ec4848e5284cf239c229933508ae18c431b87170e32519c37c83ef1092099c1f7803d0976394c01284e500aa534c0eb84c7032a1a044e2426784ce129650b84a490932b3c55042c1a6960b023fec0410fe91fae2bb91fe890745dc5dd84828f9f1fac7c283131f651e4e933832f1f5a0c1484e468b863640621b5cb8725f6275216cc7cf1f59099e5ef8b6f23fe13ec32541ef86d61ff44c889a115f5015e22b805681132bbc1bd4057819a114c02b81ef21da519c16c8793011218c4133929f03d21ec40749549081602dc388919122f22a0a133c6310c6e212430e90ed11fe1ed48c882cd1362194c3f188710d160794133837a909343b43c98ac30f6a464416689b112d2070c43844f58cfa549a044c60508a6015c0f7946705b21e4ca8080892a9209843364089851618c458086050f2613d43d687e90df21c4438689c314a202245ef81f70c9e00ca3f4c8e7035d13d630290ed09ea177c556864f11aa26c4047467f8cfe40221e6c3cd07822da21f8d00f21360c1c86b42d983de18dc02b82cf253e23fc3c988490df20b3c05d862528ce07d416c9191059a52340d785b885b32bb497041ef88ae3c5c02b81ef08a60fc4876858111fe0b649708f5e85b3365c5808bef266a156416c837f0f0a08eca5d8b3687e30fc4934860513ad07be78b845703dd157e07f8bc483df015c22981ef21da0a2c47f8d9716024cd42ac934306fe1e148db88d5297626c443841ef88a60a2c1679269253e18141c0913310e102be2af8b8280af3c5c0668457015e28dc6e18b350c621fa401e8e5324ce020c02b805523220b34a3e819303dd1fa614587e9094928be5808b6f06960d8c1ae8a611aba29b23f4c8e7232220bc51787e917bd2cee7d6831d21bd1c5632b86530e2912968bb9191059a27a45b78bdf094a14442a14b35815e0a2c2298d9716022dbc99a837f109221c446a836524392cbe2c092e096370d8c54347f382221fca585c75d14912bf61f786f908652bd68bb8bde8c97129468140af851628dc47380670b3619bc229860525c225fc6c7864b0b0213045778849015e0fac90a8a3f02f255943b18e5322ee120e2a38bde815f02bc1bd808e89032bd424084831e59120624d84811e492bd679390d1091e4372241c48321a92bce4c684d315552bb62f18c7525592ba68908f3e95cf1eb43b44add87de2cba4a7cc2d129d2a5e54b92e91e592ae62be8da11ace16d2556c7930e2218c413081af0bbd2a8600f80e4952f121c54b4a9d9a864d2a3f2c7a70fc92a5e2478f20951316ac0d148d991b2464253ed22124761dba144c28914f928be502851d13d126c63a18b3706d254ca4d3ca232a1e012a057c9a713622bb457980af145d0a26280828900960b64548855f18252a0e0728ac319dd29f66058bc305b2012a53cc9fb17b613445f7494f9ad615f46cf413f8ab2154c09f894e94ef131c3ca878f0d6e2602533d1cf113d29766519190882f179420b4a5589de1e22517ca2f15d20d4c57a49c3934e2b9a3ecc7d91385294691790b48fb3146c28b90c68f431f647c247758eea1e8428f90e8948f0a341d1834e947f09849704a3b947642e251ecb15184a2c2216dc8fb05690b0e16182db167528ee7938fad02f628ea16ac60d0ea20b5251dd0c3213a437c01c8fac947300e480240d58bb2035251bc01124ad256e280895a945b432c86b84891e5d286606692dc83bb077450c9045091a3baa50cc48509123bd20eeceef2082127c82840fd81fa06340ee495fa1563c7424490a68f8306f40cd451392be1f02254c513095112ae2668c9c8017239c0054039807212aa0aec0cd02b927269c589c880d317640344919819a49aa47bc5eb12311ace06694528c57239c47b45698d6618aa0b7c6810ad102fe05f816e88f71ebc23d44798aee14a42ed8479003a177427e490f871a17742ed8bc104e1075610681d48d231e8c34842d785ae243a1dec3eb0779285e32688249047144c41145c38f4e48aa16ec2dd2a51110e221933484c3192413042b195e628b41af8adc81fb394c07e81dc85170a2c2e190d109123c9a044d0071e3a429c85490ad20ee42ac04482b0844b472411294f294270c5c18c8fc8940b402c86482991e4127a60668f851f620a6476845e98a2a17a24d6c9ad17c5279e97691fc90e33c7485690a7215242cc43890aa93b741ac8678e3d21c517a628d85e893af3d7c6cb49cda196402c18e8fa8934f2e3c4d349bf937e29cc5b1836315ed272e1ae836314f126fe4df835f06ba28d24dfca5706d22b82419c3412a0e20ca3fdc7fb03ea0cf24dec9bd1e5a497c79349bd937a430c25090dc937b126c24a90c884873b0412190308b9f162c54185ce93770d9c5e349b986c20d7c544499d91ae267424c8f3e936f29544db8a57069229924dbc35306be2d52442c88513c21e2a4dac107010d269e536835114c1267646b912693331e9463546218c420392370c6e119ee151a4c9c09704e526461b694c681c3038406f8086931f294407244a5821e12924c5d00105d923c680488f120c518ae1c882ee847718ac11d88d48b730f7c2dc83d892ef0f7c852497385964e5a3d4c78f0ed50fe63d483f88fc31f841ef423f80da)) (q (ReplayFast.packedGroup 6 0x21fc33183c3109e2144a93889311721dec3bb867b12a24b2c5bb84cb0b1a3fc43e98b830862112c09b91d10a99256e389870d035e0b2c6724957819a04c48034009801215c24a8c0cd0cc61a4a4a3c131121303340fe900691ff0bf480248f781762fda472c10707492286450902c91af0c4c80448d582060bca44fd1852149220e4ce88d72245217626989d487c7260426040f7a2fe0f8c7528c1e81633f7c07b8519016117a62f489ac90b7152c1274849a1f60c147e5483f96fa17b45af44cf89a6133a412c4cd17f11fce2668b76822f045c08a8a1e8b6725442d94055a9be01523f5c7510e8a2b723e0c1c50f8106460cb8191010d12ee2a384bb0a851fa63eb85868f9f2bcc6cb47938bb24a3a194c2f3113a0ca2345cfa7217e0c2484b412d8d163e12081c103136900e67d390b7217e00e484b401f88b2007a077c0ef02591c66514834914551b765708a35162a2c6454d8b130f4607643f9441ba242106c57484851e8519ae1b18ae48c8b183421987450cd51676322859c8d0f19846074655a8fe17ac4a345f18ee229a22ceca4f06d22d722bcd1830d56139e083810310b60bba272c7cf200e3e9418e90b4897715e427f42eb9f4a42d4184909481fb0c5c07e42c181d2365a116c59b0dcd085610a8f211afa431a10ac215093a127c7964215a1ce128479541efa35a03a20d6d191071a0b3207ec305212d03a654b85f081070d8c1ae834b14bd01fe3ae866e80d3145428e8fae803f115c066801e80af194432a81c30b010156821859d1de1007e02a801f00d203a405b808301f9015678b82c0803f007c78b87b5003e4f0c80880570c9a370c861806908ee129c02a8fad0a3a316442c87b708a643349a5889f059e41a2034c0cd1e2e007c3da801f202201fc03488ff1e4e430c01a80570c9a114c0f78707068e01dc473863119b21a6c0d681730d56135c4d341ada186437c568831322cd01fe78b801f215a3664175801f2186404430190ad07020dec37c87071e4e00d46cc80570e321c5c1618ad10856216442f87b7116a01fc84e821520d218dc22990cd266a38f486c91fd14d253cc30f91e080ff430c30190df15a20c1c9d1406980ae06b41a381ef1e2e01a44de864d0c6e01fc2ef4069835a0d1c02b82c100d208b2160c01f0f6908b66e18d82835b28dc6e1801f21863c9c02b90ad070208b44de95350d0e4f0c32690db0ada4044a3f90d909ca141425d8c591f5a21640798295110e139c85c81ad0d3633c436e422d87020dec37c870711ce007c79390c3006a366402b946708a61c6438b86370c62404456890cd0586437c2fa94890d3621648b387b70f260c1c834909d1c7a53cc86c401f88ae007c11680cd137908b68f3805680ff1eb447386f519b21b4c38d407b8ebe559200fc01f08a601ec03f80830fd5007e03d801f00fe129c4738f1708a64d2c1678289045a1ec431b91f1037e131c4c08b290d5628ba116c07f1e2e114c9a58057165e297203fc07b00ae29e407480b7109101ee3f482c1003e01ec3f4807f23f223fc253845326961f4c167822d13860a22160c45305811fa603d801f00fe1fa48fc89b10d5d1fa600f805713624f0c8d6801a80f7007c78b807b11ca114c9a582cf094e0a245808b6f06c629fa322c36306ba29b2252d0a70a3a3e92144d0a7200e42a48308a67291101a602b864d1b86239c34386050bbe01a431886f5107e220a034d1b700d2365a03dcf1700ae0a2403d4483a00e3e9418290948513370c07ecd8300ad01ee8d69190803f115c07e807b07d6015c00f948711fe07a40748911016e2e9c56786550385007e07e807b0f620fac00f80571b863c5c32280550e2e1c441618825019a45dc46a8a8716f648544e68ac1092a348203dc45700ae0a2403d809b24422b5c1bd83ef003e0bae51f89bc80f71fa414480bd06f603f447f895700fe01ec37c8057004a114c9a584c7059e19441758cd885130dec07e87e9003e015c8d688f7003a02dc6618e530906114c56b933510ba11d440f946712ca12941444483a35a23fc4ab86f9137a4f0c32693b1094a1c6438b863119b2120c8bb832f0c962dea252c64d094a2ec42a348f7a35a2b3c6c1881f15ae26f246ac5df13791fa678b8dc306f603f400f80570c8a2354a0a88e508ae1fa2472c453269626aa3f4c9f50df20fbc1a389bd0cba193451184b90e2e18dc31885df22ee1fa460586752a4d235622b84e580ae139447289bc89cb28dc6e188e70c9a1a1c2528a1709ca3362252c6db26dd03f602b838107d603f4a4388ff03d203a448880b7174e46b46c185db24ea464207ec37f003e2bcc229933480ab00f460a8054803f015c00f80fd03d203a405b83eb094921c644e82ca894b23fca43891110910b0e328895c81fb007c07e84a506ea29e454e82c2894b03f425294150e2e115c57a44a59e2e007c07e8a791b86015c38b845308ae01542524849a8ce19123f5d34b05872c0416189fd058a270207ec45306fe4cd46cb4083817a03a202aca3707d600f4729808303ce015407e84c70f0e4a0a322d1ad1b064642133c7eb0a49007e066838106f6015c133948711fe007a175c2eb0689120e1f794a70c8a0d1200fc95700fe114c99a84570c6e1c5c37c801f017a1f4c9a58cc313020b3c1a2941b12b623dc5ef401f88ae18c431b87170e32) (ReplayFast.packedGroup 6 0x29ca2b8c36706be2f3a2b7c72907ad15760d193a50ed915362ee87dc89eb2e245b1836d14ad13ce1b08a9288bf1d8c94b424787920eec5df42418dae1b7c2fa40838482091c7504033810600ca226cb890ac6295a019c03315b1051e0a38b66883b107405480a71345107655d80a313f10fde24290d487cf028c78f43d582060bc21bbc0cd0f2d0d96227886c86c70b340d683d686af461444f88d7217d0d464008aee869b404475b824521590d2e10885f4865b182493442b78e020d0a063c689018e0ada195cb451d310c8631285d485bf039421c8704857f001c73a423f9d723a6414c8e8080df00bc03742258c0e18fa109ccd903ff194c32b817883db4cd42a641af80c6116a0b9c6651b2d054e36885cb0d9505260f0917e826b07f42c840af819a42b2004c13514ae04d45c38009015e008c0048b2f026a03345b781378cca42ca09ac009015e04d41b28023152504d60988909015d046e26d8ff0815f002457080af162e0d9c51a40af801202bc7f0811b13ea28d458a8af716120eec0f084ab1601046e00480af0262033458b8a35162a2bdc57587a707760fe43778135109e20dc46d832b0e160c1c80340af815e319c7f083eb0f5e046c8f7821124c21d24485411b9fc202bc3d78137082e04c46338149162e046c58a4149a3922c8c17994c11805046e1ea8a9b078e1e9c3d7894d16262bac377811b0cea1e3c479876707a22bc208dc3d515360f1c08d86651601046e08d913c826f0fac15f91b7081206f4930411b8f5e0fac88e903507a20c1c21b90f4815f15749488b151bd62c64331913c806719ac38c4009806602bc0048ae1146a0d7c57b400980662b843d883eb015e00cc00481370db6012c109811a80131ec41f580af0c6e04c401981490e1a29ac51a834d02aa18c44928aeb0426012c004817282931ec409bc3771652095408dca35069a2baa057c03315c202bc35c80cd006628d458a811b15ee0eec0f0917f109e20c409b8b190db6012c586811506420b7c8e48aeb28b62bc4911812b1f4904de0f083bb019a198c36787772a4d046e0198925146a02bc389870d0c6218dc09883eb02361b6c1ea89e1035e2c3409584330ca6045422f8b5905023f1a08dc3eb00662c5451a80af0e261c3435c86310c6e29ac58c83c90cc63b0c88e814f1f8e2eb408d821323162bac87a82e115e2107409586dd0a664df208dd13b124a012c7168173226e0b0c3c4912f0ade2c4a057c033146a00cc570811b0f621c6c01986f706ee2ca412a80af16020f540668b1515d62c4454d866502921a4c09b94368293230446388370ffe27bc0998af10b1a11ea057c1310f162ca41bb811b0f620954057814f029200cc08d87b10e361bdc58c8637124a1bcc376837716520954066863102622c545758b110f46198c1f385bd02a625444608837065627bc16f8af1203607b40ff8b090cf622f438e8b13138e1ccc9c2925d0b9e3f1a0ffcb19162a198c26d89b30cde2c040538f4a83db44d4183903082a704dcaa48a3c826f132c09b813b8af62c0209bc1e92405046e0198a3500662b843c58b2906ee18c431b81310066046c3d68aef0e3602bc37986f702a62bdc1dd8b01019a0fdc42888b9109e20dc58a8aeb16221994255813b2a4e1a4c584820d0cfa132c2bd891715aa02f492e82b6823700cc38380cd1246249c57b8b1516320eec0f0917f0cc6213c42688512a4e224c45b88b90ef61ddc33d86790cee19f4451895113322c2456a86c50d8e1af4265858d2696201458684310896226c29e84df0235020e0418137149a0d44525413786d20d5c5a840af9d3a3b14183831d1d7a22447484033826e089411f822514ae07fc0f683eb0426089405780330db62dea019c13702aa07fc0f683eb120a1c3431b81310f6229ac0198d5d0d563364329857080670fac48286310c6e1ec44ad80090065089609b834b06c6299409b836303fa07fc09881ed07d6033410982250db60f5458d812b1aba13ec3d042258e1a18dc3d883eb14d62a440988a9503fa033411241ff83da1ec409b8377165209540ff823f94ae0d5c5aa41ff8f6209541a5836314c907b609b81ff03da1c4c3868131047e18dc09b80cd03fa0d741a5836314be29d41098a230db6272c53582258cc6405a0f6c13703da07fe52b836916c507b60668b2903fa04dc1ae836306960ddc52f8aef139629d433181310cde405a09bc94714ae07fc09b9303047e251c0f686db07aa2dec554812b015e044c22f82131d2218c42a682391f31084e31b88ed0c5e13cc8e48b23238208949f58683089a05e20ffc137260608fc4a38b6304262e2c43f884d116e07fc5c3421392764c0c369880102f233643248653024107fe3d586b9019a2e2c33183c30e7a1ddc42a4137928e04dc52b81ed07aa2aa4aa489d500d6028c74141ed970e2e2c331954913aa01ac3378ec2826f255c0ff86310c6e251c0668137170e295c3d6871b0dee02bc3d6871b0dda0ddc5948aef0e6e07b4383893b127a2d8c5aa888503c245fc09a8641109e20dc196832b0472084c76286d10d3e175a09bc94714ae251c06681371d6201ac4ea41379652251c06687d31d62054c0668b63170e2e2c09b866309ea2c823e9c0cd16c62e1c5c58b7b03c2198c0579527108619ec5bb454da2aa2be403b4137819a2d8c5c38b8b03c2))) (q (q (ReplayFast.packedGroup 6 0x1ca361c0cd14090b6e47382da851b0a3441742ab8ca60aaa35ac1f90d69173e0fb89748213073408442938fae173a061c0c3052500161f680048d1714243c044cf83f225c2010c0cd004112e660689f5078b0f149a684cf0b1d0f16a6e84b90cf60f122c7cc0b0b1e281a315c6350be90a7614e900a8b670c6c22642f1819a0bc485c45718cf62cf225dc92512d62452178cf27050641f215cc0cd0ae10606125818102fe3b4a01cc0cd00710a7685b82951e4106864c381a085230494091802484fb0bc447282ee84973f0c88d817d1e79076e14a952504fa121478741658c9e2ffc966400b80164eec48f4039a03242fc14a8f2e80172cbc00582910899002e148866f03b61ebc01c80d50b361974125860f0f4e0594005424b819a076c01c866f0522092c14e86790572150c8ee8da11476137421e8a7c85730a444b7429d8cba1e9a083c2f105de041c91f424b8cde092c0ed42918cde076c14882572ac90a460ed859b0cde16cc18d837305e20bbc08392e3247d092e3d789ec83b7197401c8233123e469c12581db0496247c308866d0fba00446c780390b360a7412b86110fba00446c7859b0cde1eac15c84bb05224b54179429d94b60df41788b9f23562ac41d78aaf0d86248a125c91f0c2219b432691a70496033414e8a5b06fa257c5b7429d923e092c14e8257122d12ee10e833d039a0a4214ec3ef123e184433787dd0022363c33691a70b360bcc14e923e8497247c308866d0fba00446c780390b36092c52d837d05e22e7c8d583b4849700e448f86110cde19b46c791a70b3612ec125862b07c222bc8d583b50d1522be65c88ec8977247c308866f0fba00446c791a70b3612ec91f82f323921eac19f94d7081d1eae10e83e1121112ee1f7891f0c2219bc33687dd0022469c2cd829d997222bc25d41db819a45dc0668aa713a62df45af841d03b61eac1e0829d168a3d3a4a3c7ab02b924f6053899e9277309c65142ab85562fda01ccb2f0cde24ec911893d00724eec4a780cd069e363c91d860f128d253e3379223081e44b490a93bb20360df41a2821d259a0d3a49dc66f0072166c49d4947a5ba2dba49ec66f00724eec2d686dd127a488ca09834e927b166c337893ba7fe4b8c978492592ce245201cc1770b3619bc0d1871d151216b43ab891f0c221f748d3866d1b1e00442f192f109fa0bcc941800b07c247fc1d78038889b11345bd491fa5c60d3a485c91f114323ec1594841923e002a15cc2b912110c6e18d8925114221047c548a1861e0c347cb431b9142284c81b831b1f110ae648582b8924f113c2644917a39225ba484c91712112496188830b06263f32181d0a5216a0c0c84a492394de3f2248bc9171f660c3485f4917861e0c547d3490b97262852163caa506da286a15cca15058e0ae4a4e4909a14a42d418d8fa4920b040c17648f39682154a2cacb2b0b2923b61f783330865236e9a792be908f211c86c48d78982133202ed1550ede0172460c70b1302206a45ecfad21be404418e8fad21be3adc80890690c02053c374450d829e3a02224c44926691346473844909a2137220ac50d082921b6224886c882b3adc80890cd21b642748688f2721b200b402784148a1b437c86d850d21b1228e12d801e913f0e8c9ce41d7832606340eb489d86660e4407244c78e16131a44dc3ed05d9224e1d9819a8973537425c89008103020400f47b388061eca164c2c9163d224629e884509fd21fe9028eb490bb406483682391d752156799848d220116565f98595183908f611e82351d41133e2b184ce909b1c5c91648498e8a1d4413c4845a96a151a421caa329f912e625c9158907f42e486f8319202120c66138d9e900b212418b82ff1f751f962a98c0c855b375421b82ad13151f4e8a284892299151653485448f4f2e245908aa9170e2dbc3f289d48f43151c29e8101246d1e6686290cb0a1a431a3cbd2211ad61dba3c5c30101fa40123c4c8710dcd13362668a788923124493790da892354d479084911e4d1dee620873106f91dde15781c7039a211239ec00b0e3b071c0df819a8e37140c8624095812a360a1cec33106660e744aa808680c70c047c8405d80c608a4a97805d09911c668c591dd0a7d134638584c8899f265c54284d1152113362678a03099a283a385c0c118b9107e3c3841e88c3279c534422791ce068c89690f7024a4dd41138460881f1e1420746f3aa464ec2056c1df01591af635e855683c72d7c41f81e313a51bbea4085ff250d1bb60ca818f010d1b760078d408da308448db46cf90721da21cec087073a2352365c2ed086e0bbc08184b711391b1e00c8d18842f1c0410b46b1891a127c8a043e98f0a0fa21d0d1c118190e7e97689cf07420e7c3588ebe8d8b05a42c243e98f1a1e544c743d593ea137206dc3e901b505ae0b582ef113a10da0b5c3a502d6071c44e83d48bbf09842ef46bd8f1a1e543cc898e89cf139c1784439887217d233ccb6f10ba2e1a0bac22b03aa1ca4106806d045608a45b281d5002e00640ba4677a44a3b242518e848cd7033478e464993f6028c55e463790721d9a233c09308cd18c63998ca310110b9600882e48baf429c78e849f2161032600c80c90205164606685908bab128476345919f6215ee7cd82871da115c678e90770506429227ac09b129d13ce27a857109e6) (ReplayFast.packedGroup 6 0x407c15580e489cf2ee40548ab4873b0e7427346c78bba17643638d0686df1d741b7491fa3ba4df499c45e7a00a179c82f423d847a457a45dd0b11f4a3c748539095117642d248bc63d1221245631e80089223007c00448678c9a219a46ac257069d227e959801f01cd21ee32b80e490ab0bb4177801d14891ea68388bdd20e51676a83833f0d5617d2158c59d05610ffe1ff8bb88e3f2e1c1af8a908d872ee453f835f16dd191e3c387a88c3b04940ce443781ca0ccc21b45e388aa009a222c4450ab10d8e0e3855e86572ed407180bb01b90b16a8590c883a33f840e882c51555050e31e8064824f295c0f08b6280cb050c11980cb17d209440738455024e18146c791e70cde166c227806506e6485403e812b0a0203343238fe9065625746964065976a019433685ef01aa166c3378d8f22ea0df499a829306c6525405b829118190d8e09588910ec60d3a093c14301ce11545da917517d20d8c0f48911010e02dc05c8127242a07bc30e82910e3e144a093cbb506c607a41b9814301ce11541288be90466032c095844f0a020e6406682cd0d864644195895d08061f8c0938d2c86c7050c0738455176a45d45f4837d06c60794488844f0bc50d8e0a180e708aa2fa4128836309b607ba1b1c37d06c62a046cb46e190aa127c2428f368caf195c137418b9e5e128486541438286095c48f814304ae0b320a1c25701ce2ed431e863b089e136c22a804903161b840f4837323b60f4406e919125c2256c22f85ef089a03340a146e1a2ea0df437092e10eb2550c6c788ed0fc11b861be85e3a66a07bc6cb418b84ae039c22a804909b6113c31e8bb504a208cc3d9866f031607a41b991db01c60b9c06e91ad0bc625a41e786e110f50b9e337919083170df42dc83d9266a062c47382e68317032c1cc896f28ba062a43dc5b711a90cae195906712ba21ea316cb6f170e2d8c5548947170908c6294842e83130624118862d113d241619784e6812f0cc404b808691e32f6c9728b388efb0b7c3be48e98a823032470c2c3174d237645894dd09562fe246ac8dd116121fe20b9396908b1e1c3c7876690870e3448245e3816e09bc15585e30bd61c14541423d847a3aa22fbc0e3042a025496e42c996be0b245be454d85da0bbc008854c873327cc9004099813211da0e5c5d90395025e04b8399148a2352063c5f7018d20ee80490b711e22d12037c02f26fe01ba41cc06f005e324a223c80111c1005e135826d002e111a402cb6307822aa2322c78d0f0619123f9cb6f0fe62e1a2e1cbf10b862f6a397d37d247609c439785828d9f19bc06a86ce8e1723443f7943080c7201481280632071188682d8fe3060a44422f0d0c9168a405a2afc1cd021a1c2a275c8dd1b2d06be16781ae89731f8c8c840db83be036a0f7c0cd03de464223dc83b11d23a7c11a8ea6878b12742438fda82870b7c32586dd19f6050a16fd3351515009e492825b004d08b63ae82d480bf05941a74027924a18f40138925078a116c12b805f087a29243af84cd06b1017e1e2860d045a24940138635078a239c52486d708ca2c2c22d875105be1d14128897f00be0f843388d9685bf29243a2875107d60dcc2cd897f05bd0bfe17f8fa2879b087498d43c5878a0f3432e834706fa033425c43c5879a19bc0058763108a14f43ac89250c7618d4128837d078a2a0448a43cd91ce19bc49280270c7618d441c825704a2116c1f583730f5e48540058763079a04ac23d843d019a1f642c788bc88f70fac4ad43cd80161d8c473853d12b613ac2a78438878b23b4a79434d8c96245a093c55f0bc1031e1e68962804f009c30680c7045a18f449240c7869a13744fa866f004e1b5c47380d508ca0fbc06381270db61d74421434d824e009c623866e824f19bc01386d70db61d143a8875f0c1a249447383eb06e6102c0df897f11ce18844c7864d06c9009e492863d12ca009c3378347069a04ac90a8126869b25940138347069a049e1be812713ea0f121a6c9650cde249401382d50e6e08cc23d896722f603342928fe9150e21fc214885f116a257c227834c92bf192c4af496784ae24924b2cc0d004f009c33782d500160df429e88450cde13744fa8605122b1d642cd95010cda363c27f864d172a24541eb412787c224941be821d1605009e280866f05aa1cdc492823306e6485423d80cd0a8e21143d086bf266e049c7f49413004e191c214885f116a257c6ba8dab093e19224afcb45200a540c80c495da0ce4f024adc0d50b36540438283a292af4eec2a343c58cba0f124aaced11e5e0c2478d489b887a0f8a07ecfa701fa40222f0c89b0bc125467d7909f061243a2195c32b1d69245e48b900b1f5246f484c4917968a245c80c494faa32102a492d39b147d10e621984388a17148428590e49247166c9ff46ef8776333219bc69d0ddd017e02f82b485ab1d8c00540c78c1a13746c782d5066e031a1b7c60d06dd245e5a28a391f092456399833323c123ae861851d1f590d365348bd2848716f42df8bfa81070d34041824291cb1c5c948415793c21bd40ab48af83aa08c2417d01121720c5c7d64301a12a42941808fa48faf14ec718459588b209722c9c595157a2b342c98ac684e709cc4c9809311d50b1e1638b8888870df42218c0c8f57438428790e88f4f051c52947818a6a4a12003c7cb000e)) (q (ReplayFast.packedGroup 6 0x516407444939d6e437c7d6901121b21804254414382861254250907482873c042498efe806700cc0a1479f80661e7a0f9c03303e52276019943e81df00cc07741078066041a0ebc03303ad08c6019823088cf00cc233436f80660dba1f4c03307d1224e0198926886f00cc21b40978066025a105c03304150cae019832a8f1300cc3c448438066210a43dc033153d069e01981a690f300cc44e4439806610e2139c03304e51b4601986d090e300cc449484980662122113c033044d05ae019816a8ddb00cc37646cb80661b2a2efc0330bbd09e6019827890d700cc4b941ff806607fa081c03302050646019819080af00cc02b46458066191238ac0330e290b0e01982c2904b00cc438481f806629c21d1c0330745038601980e08fc700cc4c7471b806627c2374c03310d51ac60198ada8d5b00cc5b2462b806621e227cc03309f101460198050886700cc21944138066104a06ec03301b90ece01983b2859700cc16542638066098a130c03304c115d601988e2838700cc0e14179806605e208ec0330239039601980e4810f00cc04344bb8102499a21dcae700150ca601982a90875084e01981f7042503260198329003a03220b0cb1f02c2274a16dd55505b5102e85e8f1f094242da1c3c8fb103d0de6019871a85c300cc13c874911c9076653f87af097607a420583d1242a15d41bc8bf1068e2af40ec8b6f17560444170838724c915d61b98b9689770dcc5cb8a7f16de0dcc0669215157a19241e381111da23c7c1e88bab266e0b8478d419f833e2fc2203c1170256076a1d8c08116590e1e17083b102b60e1a024c42d0091067e5f98b971756067c5b7411782ee101c53d8117149d101e088811316d50846019821087df00cc3f182b5080d043608685890ae90fb601986050e261c34319843313c229aa1d5c505168907069a58ca303810776126926883b703347d3406b80662092018c1dd0976076c35883aa800705f418e87f10faa2054018800300d61ab217bc2f707d90fae3158bde855700cc155887a800f0c74003428d8bfa1ba2019c0cd0066361c4a3828c80670fbc1f58d3d0065251e12b939a91c333b49c6446185be1182069cf2d01a64372395c52f29d10d2e9c7801127d507ce305825703e61c5c1a540d781a2035c7bc434ba5221cac2c0834a8fa71a7c90546b18d621f4a450c2570c16035431f4891816619ba32ac6ab281911e623c8529085e003c0088654800f00dc35691bb000e204a3bdc311048a46ea0e9c5ad0b56273a0e4c1d303910bd602282f481671d7405946ff805e25e232bc1d311c117962f288908b83195c95b44458dfe1112117c0c12a8d08a621085c083f708bc2f281f50bb2228411441cfa8861dea084c1cf0211076e0fd81da8ca319447bf490b948e4642465c8e71215068647381a09123177452a42ad9bb20ab23c5c3a90f151fae30687ea904b119c137479f84da09c439684668c572094605424b8c7618aa0a1c14306f506060c0824b1e9205ec7e2479d81760b6a3b4c7430c7a22c23a1c92512210806185820080431e8c010471b83860022367c233003d133e0668fb2857f0be415f4485a75634c4264878d186d117e0e6834116090fde24e83f6877f42c48558485214d0d561aa83be87db425c85f82fd21490c3e28a871a860717ec1db42f786060bdc18782be874f03343cf8f2b0532439a168c79d0f0e1e541d3419b85a2066a0f1cb7d13a62dac26981e28393024c4a341c189820aac26141898bf64f02083c143070101b63d7840880cb01943c187850166166c8f3808101ce113c22a8bb522ea15642c4889080cb02040738081020e18f4059859b23ce070403292e10c0a01b42f781890d9d070604091f30392113c22a8a991121041e04081c1020d062612e93bb08aa117a083c081147e0022036c59b0166233c3b4820d00da18940fa8605010217d40838c7501ce062422a80b908be525454641078c0a07d431285f50c9a233c106806d12fe039405980810e06041c0eac45501cd041e44891750b1102ce040874b0b4e16b43b1875701660754302839d0812166c004824d2a02363c083901b0c59041e2678106873b08340368970857b053c41140b3933a1d8c2d685a70b1a020440183ed073a18f4a38825d1b1e54048f380b3019a26641da8eb3214a0af40aa8742857b02044cc88cb10060e241da82bd0e1242fa4ccd175247d0e76040839d02850fb62d68763100603344cc8a3f07da0ed46c5499f90060e024cec081089e039a35ec6bd039e263a4ccc081001110260f48408932702044c8c92513174e840a1439d87de4e62105c20b0739008633e866300410b9636d85ad0a8108c6118852905c90fa61f4855289ab149c26a49878c7a2e224b8c251147d0dc6191837092d718040168313048a08124b3c75f149111f624a80d308f92596129801e857f0334851406f857e01ba4b1c25723f119fe2bb8d6a8b8b053c28e8ab2825b19fc2e2812c924f13e447c436d950e0db44dc89ba86db2e241b68b5e87430e841be463791ce1eb431986390c6d206e493881a8d0b1b4c342444791ce111a1a5c7530e8e0b2c1a5448b91ce004400c8cc6878b3f541e28fd309163f3a1a6c5250699257e3b287250e461a124adc6c103391eae4e98b1f16f205865be816116b51e66a9d842a8a171e6428587aa928f) (q (ReplayFast.packedGroup 6 0x314a048ccd5000216fc2dd809117fa2afc0be817b1c2a37bc3b08bdb0b6e02942748a031c22020446f8c528123000435c803f0ef206ac0db877309b610f470280d913f6033455e817d02f638546f787610b6e2fcc280873f012246fa06cc4db0152029c4d2409f80260f042de809f158a090c26d8be7014a282a04fc08d013e16ec2de8c110b562f9c60b866f0f7e304a04fc08d0026021404f8e1481a300042848e110d5215dc1518e190c1a4a144c082a500ed027e2c681a307520f0401f877f0b7616f46088be7048605a425184db033a304c50581e705ba2f22046c455002501061f4818713d5004e04283c1128625240468013078224fc0be80010c2616fc2dd85bd157e24745638ac5087a288404f8041029e250204fc9af085d004e00085350c2625243fa8011002601044a088df12521aa423c8a091256226c00085bf0b6e2f6c3ae848f125902364a483c1000216ec04f893f01a2250446f892908f202343fc892b125a2e542478bea81a31ff4000409f813e115c4a0409f92921464000814f11be24a42978a86810b000404f83c1089e0004042888d1c0902160008085013f22344a140858002036430380d1013e38640428e090c9a4ebc57187450ea2239c1088b9b08ca1bcc257862a81a30b5c11a8d4b12ca314a04fc0d9013e03640008029009e08d443787cd1b22034414c80711a2a08cc94e4085800221a443a85bf0b76022c042846b091a19045718e1481b32234000c00108aa110a048c5bd029e229411a400185c20004048865f0506024606c8001012200bc08d40918122325206cc091192a0b8428d800101b2069463240d98886047c06c836988b231a206cc2e10bfe127406c88a910be108a08dc2e10bfe024408f8caf195612743cc80d8813f1164629400181220b8464a800118e2027c0d28c32813f149c2de809f1d290006048811b18ee02440008ca70a5a047c65782972986323a0d2c45908850006048844305c2137c000411b81220b8408d8ca70a1e32cc3de885f28ce3a54619411b812214b425581a50236327a0d2c091191e14b42dd85770cfe25f463e839f19120e0c5d9411b8122047c657848705062f7a048c09105c2047c496842b127e046c498873906d2469c4a1411b88a224a428b81a51156234414a8287023624344998511126d10ae04882e1023e24b42fc84e3128600d4250851b0856217c44c82991262146c2de85650ace1c2449a946717d225040a7894889c7114449485bf0b7a11e4294892b1a1e21dc44c829912620a6c48684ab1292147c2b285670e12053c49a9541128112ae080947a88a316f42288943095624fc2838cb31112225c271853712920a6449888df0aca250438495411269138e228894324b60a6449844ab89462fb2228c03508a111be5ef85bb0b7a2f9c2748bea88a312843e3438b8b7a2f9a16bc5bf0b7a2762151c48f09423822150c08b0b7e16ec24688810715069625180d88123069408f809108aa3862048c1a508aa113c2df85bd1c0a11646298029009e10d443787cd0122314c6e6800904663142048d55101210696170851b089e069401a811f05c2520442c87b7054212847198459046a31a2150c5bd0542136c16b8be709d22f7a150c5bf0b7616f45eb8bd909d22f52141c51b05c1069617080350fa2047c73282a110b21edc0d2844f1c51069611a845918bd00062df85bd194e143c3e88cb3000200bc4448c330f72114421a8c98823f0f048f382e1023e11bc2ff82a30cde1cdc1b48e450ec637d414a8d1d0c22363c1418d72823f1154497860f05c22ea4495808b0956047c3838709126a112c59788a11b1e24841288931126624e40d28944823f16fc2dd85bd0aca225444b8865119a047c23589330b92174c36493848957140428f8e31129111be2df85bd1286181422c844f18a63814027843510d221d46c791e71ada047c7044443819a25121e0c0cd19050ec63ab866e871716ec24685a286d316ec447849f0a4254f21aec6eb26ad0d4e90a83e08693138c07987ba85c303346d642d78efe16ec0d581b70ee62fac50682d718310a862fd8cd2846b16fc2de8be4834b16fc2de82350541050e0a187a88313202c5b8866717190486472875505c1046e39c85171c4901e6543846f1581012e03c856f02422b4c02583bb15bd012e51881e1161e2bfc2558b070236012a090c0790262048409580cd150e2b045bd81fd0715058e3328bde824315bc6058081019a07940b18bdf0cca0484a5b80bf22b219ec5fc41638102132c073412186ba0da452940bf83c22a1a03cc56f11ce2cfc03c80cd0242094405f4121817e181c38b8ac30d060fcc22140bf810202fc05d823301963ac409082af07624184971925b009a42cc0c490a68243020405f821d043e156c31e81d5200e181c11990a7168a0eec3729305272e06948528755103e0b2c5968120817f0204a988347115a02fa03ccb3f0ade239c03c889e817f0d4c531834914a501e603c80bf07e6020426d898b1696245446e410383ca058c43840bf81760204a4a407987e60ebc1e083a9017e01e41dd83c316fd01e60f280bb24465254081807887830f041dd8aa686a70d7c1a98b52876302ec56183b1055d15be2b78b3e89f313e4358456f978602ec0f4808101c512a63b6856f0ec90b6e11082da88cf119c80f4495842a) (ReplayFast.packedGroup 6 0x183c9fa80450042239c39b8e311b361404091951f0b362ea46c784d111824bc406684cd27fe437c80890d1213a436c86c8e250436500a001c743000601440cc94511222239c90a837b06a20e02028c911242a111c1c04039a322033401086790f6a2dbc22a849480072444028839d000648541bd813100a20cd41c087110f5a00e4473809e8007033490a837b02620144048832f0c4a0e043d687070646007c01c83d311ce1cdc0bb81970eea45ec1ce83a72322144c4f487ed2476054c3e9860911a6401478d8eaf0dc2000a028d21507021c441bd8131019a00e41e980210e6e05dc028834514d20b9404a81bf032e1dd404285e3004e00fc2258ba900ed02163d694510eca02148c84095a42a0e041bd803907a61c44028834514d20b943d6813111ce025404fc8010972039204ad21507021eb41bd8131019a00e4010876315fa1dd42f1802712b6067430a844b1752071c03bc4c30b1d014690a83810f5a0dec03b8131019a48541bd83310c9605140e681bd07021c443d683470042239c028880101ca19d428989e90a3e078a028c5ad129a1504a2880508123192c19784e4810b1e344b481c9056901de57e92e0807301dc95480cd025a068c1a780390b5a51645b780850c1e363a042c0cd053a4e4c2938b7a80ef485442280770e3a0ad415980cd059a469c8fc8207092a003c2ed82b104e20ddc363922280ef0a1498082cc807f40447d6884721bd00860108455113d0086010803f0b5a066403b94950176021414282cd283e23da042d2e30b361d2c9dd88db27fe017a03bc021007e066447385ad113e007c06f8102807f0334040949521ee0f4c0f2832b017a00842fb803f097a464201fc0bd0b3602543af8b9500ca49642858bde804300845b0808122e9008644f85ab0b5a0204a4a9175051e12c4aa18761019a03a457a40138c0e0b2c2fa40018b7601dc0008ac70b7e2ff422183c109b602145f540018122110c00085bf00262f6c26d89fb17de0084295857717be16f45f385bf17b610f43b78b3914fe16fc5ed85bd17ce27d45cb803f0ac602b45f8863d160100862de8be70b7e2f6c21e8a7f030e2fc42b18bdf0b7a2f9c2df8bdb087a05bc4b080010c0e0d72009c3c1015201dc22185bf157e004c26d89a480270f040098077157a12842df8abf123616f456280910042110c01a84210822000405080d100fe10f42bb8cf31cca38cc25f8349009e0da2048c5bf01222f6c0488443078201dc26d86488123000408d8867012101de010803f0efe16ec0d5877300ee068c1d4809f01222fac0668169033a079c5dc83fd10a222e434b8bee813f008403b800103461d7c3374077800201fc0108013078216ec03b8beb094233cc04f85ad0a3a302204fc0f90b7616f4608858d00021ae43bc87730b5e307429591c1030e1cec5ce8c1b208e2a3a03bc58d00021ae43bf87790b5601dc06880cd17de2fcc331869080ef16ac2d4858d0aee03b401080130842000435c803f0efe1de43b98cf3097e302c607868f24321cea010c09f01a2000409f86a9019e492408f809f088616fc5ed802100ee23240e280d90d5249243ca84b281b3071c2df8bdb087a132203bc11f013e00843b88bab019e2f7c08780010d721de40d881ab0ee62fcc06c8001027e1aa406780210b7e2f6c924811f013e110c953878f02f601dc264417b800204fc35480cf249216fc21e8bda804316fc5ed8001027e1aa40679249088605ec03b8001027e1aa406792490b7e2f6c08f817b0b6e06645f9858d013e1bb42a881450ede462c59c857d17de00845d54077839a12d403b86e482f7047c067809f088104fe067811f013e043c000838b17be04fc0bd87470b1607142df8bdb087a15520bdc10f013e047c0678bdf027e16fc5ed838b0b6e10f4242413f90122eac00086b90ef206c40d587731ba21b145f980d981b22af2067c11f013e00042de85390a66046c2c185850f1a07140678be6823f16ec04f80d117d5046e00983c10912127c72240d180260f0400084890942127c724807f1c89027e06891e7012216fc5ed8443095e03448f38091013e000408d939f0afe05e4458411b888612b406891e701220e2c04f85bb0aa6061c2aa878d038a161c0bd8c08813f03448f38091088600042dd85330716027c25685530aaa1e340e2858717d5027e06891e70122027a068c11b0002222c29c8013078216ec2de811f17ce304460384a108da2b8c068411f8886046c25684af0002222c29c8013078204fc0c387850f1a0dbc473811f094222c208fc443095e004c00085bb1cca181c28286bd08da302208dc001111614e4121811b0b7e1f6c5fc411b889e110a06cc3b9291d03462828e64813f16fc5ed409180260f04250849f1cdd023629986a919e102160528a0c80270004046811b00fe38641e0808d010a004c04f809101b2046c08f843d000216ec151813f0dee03442d485ad183a198460c40d1878202340428013013e024408d811f0b7603446048c0b0b561a1a068c3c1011a021466a8013013e024406c811b023e239c21e85bb01a205ee60d8563151d047e2dd8beb17de16ac5f9866f0cc6386208dc08d013e036421e801311ce0f04042809119aa000470a946b20ca11142aa85190d4a0a8470484651c32128c23740d980261374042808d0b7e33540408a85029e))))) (q (q (q (ReplayFast.packedGroup 6 0x17c00180850345024600193a5059a000c02f80858eaa1d2401f407d819a4be2035c05f00061d4c3a385ad007d017e010805f09ba01ac5a7805f019a000c01088e7242a01f410a80850db625ec1c4881923be55448c84085819a085430384cd0f6a4e949fd82571f5a148c75b90ad029a29ea03ec06b169e017c00191a700fa181c3c787870f2a239c042868311f6055c354844b0fc90216303863d0f1101f6473897b10324642035c00311ce48543b0861f0c0e1e54166828504ae093432983770d0a167452d405f8006181c473868913021aac911881900be1d84142405f8c8e0ea434480030042239c30389810d56488c40c86a9233a187c3408241130a48548c893a5234e017c3e0876128d5017e40c80cd0f2a02c41b691df168e1aac35480cd06da1eac1d0848280a3014413b900a80a300ec01b8fa8807f05e4435403981fa1e2c17f8f84802f3ea47d584871f61000e01c84bd010a00e40cc8051007e017c03e85eb000609b41a740038bd600e407f8085031e0654028801700064bc4174806b120e069a03ec1990b5a4ffc16692f10dba4bda02fc05f059900fe01f80850072063c0ca81990b5a014400b8003012201f491191c9034e0ecc0e680dd069d01f68e0807c812300fc04280390b5a01442f587230df61adc04892f10dba09ba048d1c1266d00fe0428039033216ac028824903a617ac2ee922304da4b7c1a74039810a16b42d58051002e000c01092150e6e05dc1f080390ec61d2c3ab859b121219e45bd803f03a613dc27e81652392004400c92ff115e1654178403fa3fe469c22a803e807300e4028809107a6008490a83e1002e13944ef8085000618f400b84e50b5a496c90a917706da477a01cc08501220f4c1d4802100a248541f085ad0b561eac01c925b22ed024616680850b5a496c010801700a248541f0890916de0084028921507c2125414240858122021400b802100a248541f084e5015a115c0a38a56815b024404280170042014490a83e109ca02b429280af14d246740f88b79075e0582057c0850042014490a83e101223fa4001823302ee0d32048d1a7010a02b4048801700064854057854d1a7222ea057c05100420d4a048c08500a2008490a91a7015a0f8404840ad87a6068a048c0850122184400b88e7242a4bfca358011015a07c405782f30bd6240c15b40af8a4a135c1b688ba815b29a48e483410ff61bf432680ae8123021402880170006008447392150eda498c04891a707a6277c1f080ac815f2e5427f40ad8a4a51ac8ef836d0a8a0d02042c4bd015a021401084dd099a1ed2056c0c1015a021401088e70006005c0488051242a0f8422b80ae8183021401088e70006005c0488051242a0f848d3821507120282056c0850eda064c0c683d30042239c00180170122014490a83e1015a03048d389df042a03161c491de8183030404381a704ba0ce436e80af0a62112c22a860914ed02be10a83890d5d02b6042876d07a6498c0288017000602b402180c4815b064c0c680cf25be02b405781a6819f17642ee947127fe20cc13140c580a202143b6926307a65144135890a815f1ad441940ad8326063405640858c0a540404240ad83ae088c0d3408580a20214010921507c2239c8f3881b018a03041488e3125ba1da2042c021010a1ca41e9843a810b0144966802109ba13349dd861480a3021400b800300a21e543c394510d06107c05780ad262622b410e895b12460cfa056c051002e03343448021242a2ca452d94b9099a42b2028c0ad00a102be3949434815b021400b8003262a0874931840f07a62622048c7ad12bd0146001863d00a2005c90a8a5b0122028606684bd0d41024690a8a5b00a202441e9808501420bb4177801d091617ac6d340a1802e1abc0428017234e033445d405181220f4c001921507462624110805114b600842cd87050142137497192208143005c0108ff1099a02ba048c08500060084050876c810b024405684c5010a00842668359019e03542cd93bb0c221cf2067c0cd2172437414d8f26815b16aca2c922108e902462d685ab004202443d684dd0f2e10f460640918042000c0428091014318f400540918006021447387670e461c941254085802e000c90a8763010a02442ca863d043a025652d86ae812316b492d8085032e1d6c3b181990b5a16ac00b80030042485426e9221079a083c31e88f528b2296c7f68bde810b1d8c0cc83d30b5a16ac00b80212656133423a808524b63d7c0668b6f21be3eb418a90ac810b008426687630f69005e010809107a6005c04a932b099a021204ac0170006008426e82512635021604a80850f69005e0108091012a0f4c04280170f6a027e46c84cc802f0244028921506fa00841f083d3010a005c04f864b14d20ccc198855711d21c6c0c884b709b9027e028921506fa005c226896f0b5a11242a3409581220f4c0428051002e48543ac874d012a1e5421b80cd0c960df4381896e812b024401083a32a3e009a048c085059a0144010800a810b095c00140518c7a000a00bc00304b6014400188e7002e18dc31c86330e22066443d401780a2005c5f482cc802f000c12884bd00a20664a28926303260f4c010921506fa464491d879f172a03342f593ff068a2a040e6872d27a2206c00b84dd099a105203bc2151b2d014601080270c2e) (ReplayFast.packedGroup 6 0x1cd431340659752547c2604031889e19bc018875f00ca19bc0498123800604aa049c08108aa19bc3b480110062002431e86050cda1934066875f0bd2057c1b683be8063020400484550c7a1814336864d0cde057c2cd92e30022024c001803103ba4e949cb8bb50a7e118419e8a5b0836048a018c0030102002431e815f25c600c455e838912b20f1c5b74093824a19bc03280810c0a19b42f7866f02be166c97184550022000c1c3812b063617a40494125802219bc040800908aa18f4302866d0c9a057c00192df0f4217a43b4836d083502260448380823b0c4c15f409385921e9a008c093010201fc4c880930212224409580930212473403f8081122a224430285b30762473420492e30b624bb42cd81dd25fe00445da82f3067a296c15c40938cde03ac30292e30762024c37c86f7024a000c08e412588b2245208ec66d0c9a5404337874b0b360ec48e684dd11ce009c43693f5046209f40e38669085a157a084c0030cdd03be96e8389003503ae116866e813f115c004405d902e20a44f1934480a303347d2400f846604bc4928233027e04bc00781310f621c440e49190801f0174119801f027e04bc09880cd0e2e217438884010f621c1c04f800f01d611ec28d815300a20abc119801f0262217423d851b080203bc36583d105cd03be119801f10ba179c34f812501863a647f78f852a0a04746ba8003050e0b4480b40c38d3e00ec1ed40518f1e1ec438381f707de210c329844f19b21a6c061864b00a2459a061c0ef023a0424a459199018609ca0a9c233027e04bc38881530746177a0a9c13f00ba0ad4119801f06f225a4098919081d7115404f400f8466007c09f812f0802038c04f813f00ba1374119812f0bc6003c0988711263646444fb83bc813f0174119813f025e04c438b80cd02a62a7404f800f261224948c8409f84662a740988401124a08cc00f823d01d619e404f81ad079e047432541538466007c02e813f025e04c411e840101d6133202ec157027e08cc00f87b124e204bc200815300ba058415487f323b652e430a416184661ec409f812f0802054c4498161038501760a9915500ba29f20a9c153000605d20b0c1c7038a1e3c23382b282af08cc00f8009046649c409f80cd0f6210040b083cf02d205ac0e3815702c905ae119813f0802224a0b4c569071e13e20b0c13f080208cc93880cd0f620ab40b081658e2e192a0b0c233027e10043d880cd02c206344494161855a49c40fa83dd02ea05843258a8d11f1058638780910da61b6447d4157951a1afc358901f03f504fe35d823302622494166405d80ba0f4409f922102a708ac356839712d904fe32c86c1072a13e2097c2331221004e38682c3002500d601a802f007639f2092c69f061253c2091c1811579047e0f281a3024a068208dc9f528c5040e8648741218103f6a33800881f31a7434540e189f618bc8ee40df81fe39a206ec0432a9a000c09740db8f0e1e5404940d7949e199452c40d381d219444de40d180d214647d440cf853235d2062c0d701a502be066823e812f0a4c9e8409388664b8200ec607012a025c04986ab0e5250943ce82f3003a4b6c14240938102039c04b8095018a1dac0f980af018a024c0dd81bd01c2025440186ab03f21c5c13c939704220df406882410ca60392062c097012a0b3404a88030f5a095c1c040af812e02541424097812606ec04a86ab03f21d443a292e3074a25fc21b4093812a1aac06780930ea21d1497180af02d623b43364093818a1aac06780951006000c06682851946025c0e6809311ee03740d680e90e2a4b7c1be833305561d4c06cc4631579025e04b8578819f1e7405d8904818b469c04a82cc815f07e44c080bd0415025606780950ec21d7c05780d90e3102be04a87610eaa1d7c06283d1295602bca7f81212975031606780c50012025436d8380818b033c3af80c501b3075405740c5812a03643af800327c61b6c3b080cd042a095c06240d980060f5c3af81ac81a30ccc19d825c819f025436f87610ebe020405794ab27f606b204ac6ab272e1aac04a8717003e2452064ca25143a0d8450d40af8d5602bc179801d00220bbc53486130eaa000c0fc91c101a223ec4c080c908aa1d243aa82110c2610bc36d91ef03d6469c06740d18d5602bc17782f300221d243aa82110c2609540488437044a0cec22b87dd04b9033e98f826b1b2e2aac4c684d3211d02be8d3838d2321025631e9396810b1f7c00883268043239c47d4003a42a000c010801f07ea002202fc7450ea21b42010c00300be1d743af8021274a068a010c00300be18343af875d0042239c0d1912d069e193c04286ab231603fc2e787eb0e020bd431480270685021602f864f00061d7c3a2875111ce488c0b28271010a03944bd86dc810b193c30687950d4a0b6c2e7406b8d5600e202fc08500d6000c02f80910599021603580cd0006021436d8021242a02bc06787030129033e90a80210006021436d80cd015e2aac2798173216502be1be8703155626340578d968183428480b83051f6102be332933c80d7033400180850db601ac02f9215234e157410a8091015e000c03580850dbe03348d3821527f64e9436d8233242a05dc1c490b31f4a429c4038eb0815f0df43818d968003000406d40ad800206e2048c7550e920392042c09100d6)) (q (ReplayFast.packedGroup 6 0x41a43c8828d0f8643743db91e70c8a112c86691d700a6152486c86a90a5e28243c084fb09ee05b4082810c806f00047d680370076054400f825b215900ee00088eb2186016402f90ad05b200dc01d901080bf01648088037001a437c00088eb21863eb438b825b09b2427405a8d952172017c03e4059a8ce00da01dc6cf168900de0008fad1d6e053c47590c3001a437c3038037007608cc1269069270226f42488b43051500ee00690df260600de0008fad1d6e053c47590c3001a437c80883cb20d200dc85682d907f500de30387170e4100360008fad001a404418e8601006e430c01d805900e63adc11e814f00e101ce367805880e3165ca89909d0216436202cc037218600047d6800d114e404201dc0372186003480880011f5a147c85693bf00023eb4856800d2022147c01b90c3063a0fec3678eb6806f115c00690110c0200047d6831d0d723adc0a78037215a020ca1e8709144e204424980b3107a0dc48ee40378002003475b86b9117a094401b8707065900de0008fad029e00348088601063a00dc28f82bd21b2042c84e80f10e164e8a006c00d008e258c0008fad001a489c8568709062a261a006d46721863adc74a88630f9a003483486ff2aa242b2006ceb71d2a217c44c80011f5a053c2cb909d0a3e09348fc800d0fce42b4016c7090ad5000600086170076437c0168eb70002430c74a88630f9a2fa485686ff041241a201dd3a5000100b6a33800180b2436400085050a0601c4861400180b24364808803b21b600b485680730002437c34e86010e1205843668eb711a2115c4308c5921850006808803b21b600b4856807300b24364046909d0002430c04f90cd07f6114c75b408da02200ec86d802d215a01cc446940f218626f40b2407386260be418590df213a42e430385390ca901c69da90da807701c401d90110002430c02c90d918b20d6442c8887016a4274351856d00e6500c83e8d6b21a101ce046866f00e502363af80738502437201dc0710c0e404400090c3007642b40398eb701060fec0aa8c5905f20c2c1e58863213a42e483487cd03f203fc355918b28020254694833b028a0e44a2183850e2610e2039d0ad00e2181c02c90d9202200f403982f90616427485c80ff0d56462c69488cb06460b3c22990690476216c8664073807a1ed48f380710c0e0004861858d00b2436480890d10ce2254c706909d046608ec07f86ab0c4a21040d74071a0220004861858d00b2436486f869d005a42b4189870909221bc2016c001011a1ed2000c05921b240443da87d721be115c34e8eb7005a0584856815720d208f402681691aee20fc22590cd0a9638f430d824f292221bc4708139053e1f3407a869900e601c483e827f000105a686f81b30e6e19ba0b0c60106261c2465e896a82af18940fa8609008a0944337826122ca000c46786f50bea506c35b4059a022016495a90dc80b30164520808d913e009a02cca41215a016486d9011218614540b093bf168a437c185808d217101660ab8169113e05ac86f9011215a0c4c47393f5218600ec5688605277e016411d869b0c2a18944ba416ba7ea009a0b4c52d2022437414b94c32171059670681618466007c0414157a0220584446815721850586354852d1639055e44590d121ba190c114939f0ada522442c886508d2022c79340dd82021aa406e4147a022043c0a38b3a828b051475b415390c61f3437f4147a022043c4178305213a02d604a8d948167427417d80f1021e08cc75b814d016a404405990c30c0623ac8dd41459cbe4332059c0b520223adc015823301660514a1e40b3a13a02cc83481f51d6e02d41a38147064640442fe860121ba437c1f6866f00f6296a0a3d011029a00ac17d80f1046630d486f8147040a53bc2e590dd05c601fc41590db0fde1464a1841478466051640987cb18a2469205ac0b3049a41a2059d09d05f603c4119832501663adc015814d009a017450040b3a13a08cc12c901108ae0c9417d80f1021e430c4a5880d1026205c41487ef05c6174410c88eb02a22d3204fd44723ee3162047c93d157901b606d808f00221d5c3a586050ec6239c3ae8413013e4b8c03680810166240460687e30c9a22c446d80b51c62496c2d940b588b60b4c2a783ad016a2eba04fc22d011f00443ab874b04221814473875d0c7a2ca444282550c9e193448a80cd013e4954229808e818f031c4bb412fa02e0c1c85040fd80ca133207dd0a502fe42c2030c12f04a608cc8d880fd00c201440a98145019a401c0a3803701f505160978233236203f40308153019a051207ec24d01f9051680384a5168a429a07dceb1089611548548b73215a397c3e187c50f6e203c10285c71a4a129c2664061a362018425d800880c30334129824d02a601848d881f50c7a18ec11980fb037a07140b08145034e055c022844b004a28441f485eb04d2232a0abd00702ae429c2a88b450a2a116c85880110d410586803816102ae429c7168b450a3642d20b0c45516e61f3c8564157a00e42bc1d590a682a701840de81cd02a60ce48d8812f049a094c3be863d089e2dcc2bc81571086006a0abc00b0d5d054e0a9812f049a46c431e86af12ce0c7a0a9c12f049a46c40668d50825f007c097413f80420aca097d1b10011021e0c68193010d04963d6894c81271fdc0d1405380a6) (q (ReplayFast.packedGroup 6 0xe6c10840398076009c14286070e2e00fc00f8055004a1b5c01380390b9a18d492e8f5e807300ec0138dc10599009602a803b004a1c5c01386071b2a1e4c94d8721044a095c03b84f50082223422584550a6a522c08e8aab12de164c03180390d1a1882020c07700921c5c3c9803b044a095c94d8c411b2a015401f8025004e01fc227948b12de010413880cd1572085203fc03b1b2a1c5c3038721007e01dc27a80271ebd01de38b87930076235411240558e2e1b9438b86070dce01243d7803b0e2e1aa4352894f1819012638b804907421c5c303804929d1014e013891880931c5c1c080cd04ae228c01f802700a610b402485390429014e01d802712c60b32020c6bf019a00e201fc71711621c5c6cb803f087a113c06680f1007e010422784530e2e181c5b994e10dc5010601f844f0c46033438b86071b2e10f431f80f104a201fc0708d7a807f1c5c01f8d97266a0dfc0ec837c807f239c38b8607007e4ecc0208470807f1c5c3038d9729161b8a01dc0af01a61d8438b8607028a009c01f84550242094401d8a81019a01da01dc02700760df201fc0d30eaa1d2402a88e72aa21c5c3038121003e094498d80db007e014c21e805908b6011402440538f9e014a06dc8e7019a260434080010d521b5c90e81051d55034e01295510e2e181c0a280270dc60f741ef86a90d4e1a9420180e5015e1a2431880d18b6a164c1d340af819a015426e80f080ab009438b86070102227c26d80550dc60f7c3d991db1049015644f84550242094404087170c0e0514012802700aa0df4540876122ea1f8449d84ea80ab04843b08455004e00ee0ec80cd0429009638b80250076096c12b82510c6a000c37285390a6a01543d986e9004e03340698a7f013f27a40a780ae80ab009438b803b00061b9429c86070ae6094402a87c1039d015630387170076000ca218d6703ce009437285391882095c013819b123100ee012871710fe1c5c2d69290804b027c090809f004a1c5c0018403019a0f3c0f386070dca05140138373007614ec10a819e8077094438b80032aa2181c37186a918821b943c98573004e14fc086844b08aa10b43bb811714ba00ea012c6070e2e027c0018c410ae605141be838102ae51ac38b809f00061b941c085731882181c0a2837d02ae06f437181c50c3a04f40a08025299e1a9c013853b00060234a4280cd04ca328c02a8d96813f1c5c30388e7013e0e041288003225a073a04fc6070e2e027c31f82570163009c166409f83ce1c5c31a81cb06fe059497793eb044d01fe00e8d9480db0914100406b8ee24a9c1eb406980d20344863405f8c7a2924001896711ce01fc013807b00be01ac036897f019a1b5c35486ab01620db4180805101f62a9a036c06b00be18f4524875112ce239c03f863501fe286404f406b8c7a29244b386350c0e4e9406d862b0b9e0d3a02fc63d006222348d3844b08aa2ea44b388e700a6017c46b897f019a01aa013c065004d01560818418803f1164029801f08b2020422b84cd08a64d2c16788a300da05840a1811b027608dca3380548237020422c84cd08a6058400f845704b2046a0b0c8e702c24b8208dc4cd269629748ad406da25201b4441401f88b202040b484cd08a64d2c16784a7019a115c53f801f0c7a096412d921d05120d6c08d8b9682d3033422c800082070fdc081416583ce48f205cc1e5038e02dc05c8291033905862ed85eb0c9a0f8a07ec44b08aa00c407e4027804e00c6018816102ca1d7c42641618062181404092e30196059438b8a4902c21d44001801d0466094412b926d1006529c44f84db08aa113c3c483b50a0203348048eb3216e20ec101895c82cb264c0184161933e00c6018889e81eb19f423f408f811e557c07a415784a218ec39841538b02085a0a8c6771d0e175476540398072365409640f1899a000202ec0f1064a01720a3c025043e2722042c52f0109049636d8124828b0254a2141398c16077208ec5f30bc9037629980dc822f20942fa410d92b6066a085c0cd11e104163ca88f281ef0fcc07b40ff8596119207ac0a313a1029e05380a9135102d655e812b016903860ec815e81b3101c55e40b5822e0142032c45500c902ce06680030ebe036204fc0cd08c6068c55e4065819a227c00084cd08960192046c3d900060f5a041c30f21c21414863407d944a0d7c55b40738daa084a01acd51023a23fc80c4029806a32dc74f80291dd501c6038866b04f6033400d90b10c224b7c028817d08aa429c24f866f00062af2038c27b00db01b4337405f86d607041a7405998da260c27684c680a70334000403b87c6130c35486ab06c500de0a98e94801b20744774001806e000422b8eb68003014c0008fad007642b400690df006e184c033951b01661aac02c825d0c4a17d402f90d90a5e184c39587f914d207fc04a839e80bf00ec02c90ad00020b648088fad0056054401b850901e61dec2e5868b234901660008fad00a600ec85680670166003486f8037049a41a402c87c30f6e017c86c8e3d2349017e29780e080b3014c126906900023eb401d90ad005625e2029c03708ae002401dc037001a437c38b803b065a00dc22b8eb7001a437c01d80011f5a053c6e09011028e41a414690dd1092177a01dc0011f5a00dc22b8eb7029e003486f8dc120221c5c0a3823304a2) (ReplayFast.packedGroup 6 0x9c05c80b70466113c22c80991e423c747978f231d0217fc0aa804f007600bc4f240b7804e02da05cc02700be244205bc459001102d600080fd0ed2479c1454031994600c2006c5f100190086010813f06421be422f40af819a2974074403391ce00ca007c00f06c902b647381468157003c1ea40a7801e029a047c00f011d02a600780ea8027239c009409791ce025a04cc00f0839024e473889a8123003c16a400b801e002a045c00f0cf1022600786488103003c266407f801e263203ec8e7100101e6007899a80ef003ca2f407191ce25fa031c00f1329016e00789fe80b3003c4e8404b801e265a024c00f09b900e60aa8a7e802b0f9400a4033887a0162018c7710b8220d40b8401d8c0604d42e24017a3e20e2200ac15b0159003e04080e7001e020400a80cd00ee0074019801707fe00e408380f710a61ffc5b783bb006201242c68b6f14fe2af405a8111030a169c5f54031807200cc00b8bf1019a01dc00783ff01ee212c410884f106e00c400e8081020e29fc00a94510eda01242b08be700e2097c9f191c9172e4d9410684db1586042a01cc0150f5a007400780310072163403e4039802a000c01980cd00ee005c53f8bef0292214c3ff8b6f0776005400e803108aa2af4088818517d604940958af48067003c03f863d137d005e00e80cd002a00c422a803300c6012c0018873007216c41338016809700cc03b84cb017e2dec605805b0095018e0318033803a01dc0668015001e00c422a80810092022c03c85470b4e18b40448033020e1eb4aa880e90816192c598887907ad0226066803100a204dc3cd4079801e01dc024808b019a00c422a840b0092033400a800f006211541eb8729249a01240078b4b003a01dc06680150062115404084cb1316041c04491eb024a19d43168b310bda34cc0fe8b1480b7199433e86ee803b02a402d80150126000c36d812b00ee003c01884550072022c03c81db003a1c3c3b083d701220f1404c8b308153016c00780150126000c5a586db025601dc06684cb136e00e4045871f0df2076c33280910cea4a2a02dc00f0d8600540498003157a1b6c5ef8077019a003c05a801d0e1e2dbc045805b01b22fac3a4876107ae02440358099a9621cca049c09317de033403b807f001e0ffc07b88511172132c26d85c28127024c03f8077019a00545488b87183e0eec2b083f91826214c3ff8003001e3a9403b8b8707762a440f080150f362b24054815d0266158c0c18c190b1a302c0ac91b4812701fc03b80cd0996024c9eb885111721994349409380ee0054007800301170eec402407f801e13ca03cc12b00a200e601c807880fb000c2544077801e2f345dc86650092139c06680311e59018e09180148093000c00ac0cd002a012400786c28093012400a800f048e0054007803108aa020406580632166429c75880c7005e17ec0bb81e500fa038c78e886301760a1c3ea90770156328c04590aa80c7003c031807f07b2059c00a800f07fe02042658bb5292a227405d8bb917de03b403b407f806203b485e4063801e00c41ef9551059901265b780158062018c00a80cd031242cc00a8b8b002a062400780630102012405d89bf136e22b40714049801e049c2658b630786012200ac0cd00c600c400a807f0cce42ca03fcc21002a018c0188136802b005403f835f152901fe0078bd0802b003c03f835f137e26dc5e680930cea19f400a8b32812701fc1af800f179a1e8c1e486670996486c34a8bcb118e22fc3ff88b70b322f0c0498ab50b3e04ca049c03108aa02042d4815502a101fe0078a730792199c031800f09961e944df89b709e6244c37c8223152201fc359921b199a231c45f8a8f03522d2c43e88b70b322a1c2d4811f07b21dc422e92a501262a1414884af095a08ba03fc6750cfa00545214063aaa202045da800f0062115416681ef017a16e201dc02f0851003e066803b2a9207a404080e30f621c4432b9373081a00c422a80e9001e2c0201dc1e9010200ec2c0844f176a038c8ed8ba700fe0dfca5d87850ab2018a03fc1e9010200ec8ed858101c62e9c227933500c700c422a8d9703a203a201dc08100c618ec01d4063804a262a01dc44f09b600c422a8081297610fc0af951b0f0a01fc01d85530132018c0da8c4108e602ba031c53d00c613aa04cd4bb007601fc3c1815f09b607a4018845501022ed48ba91db0aea162c23b8c410a8612f452e403b80fe52ec3c280812a36057c227863500764d5c27780990aee02be066803108aa0b0204cc1e90062115404089dd22ea038c8ed8293105a328c021919080770204a8d815f03d200c422a803b13ba040407188fd0172010c068403ba9761e1c3c1878502be10fc0f4803108aa02042da83cf06562ed40718559016e12c432d80cd007501fe04094bb0f0a113c6068bb50ab101f633988c31d0501de07a85712515018e620879308e602643f4405594fe044455e405385d60c5417e8fa280932d8c5c380f516410106aa880b0807f0b1c064836700f900ee4598d9708ee03a201cc2bb0226045455440258072181c38b8721009200943d780550dae00ec4738803242613740dd81bd037e260440d803f247e010412b834b02a60dfa020c6070076015401286d700921ebc38b872111ce00e440184dd1302484c0df881b00a600fe92e84f51062)))) (q (q (ReplayFast.packedGroup 6 0x2edc9978015104d005e1aa8b88800f001c10a80270bad004610a8007803a008432e801f276a1154304800109363a0476884810056053c23c8f2901e614240148ee30bfa004433580251e5e005c0038823051a08cc38392691df500a69da8ed1003e3a0401580470896258c3fa8f231e3a3cbc18a80f880431154000849b092e3caa00bc31d0031003e00480ed00090036066800f0e6e140400680170a5a14dc48b84bd0e0e002400288a3005200b401080ce805b402c80c83372025003600784bd000600b4007800d001200148c880211ad635d41f8848f011100b6004800f000600b4017800b097a1c24289402f9e5e0c4c25e8ee2805b0024050400f801e0334017400f819a0024018864b09ca00b43ad874f001e000404081ad23224cac40c8436805b002400280330a81003e27284550a86009c002800d000600b40198531042a003c04495511ae900ce0068003001e25544a884a3011100b6006852d005a003e8fe91dd05be10f4055800e805b00b432540318082000c01880cd06ae4f2c17b4031819a2422006c5a7001a00243b6400d801200cc278894d0f5e0234066800d00621ccc0468003246e06b2019c7270b4e4df42c3808d03761ebc8f88027129900c600685a7006200d40198a4124fa1cba01ac357004e1db2019c7270b4e00cc2c4806b07261ebc4a64033801a00c47f485a70ada1cdc280924f013623146ba80351b561cbc9ef849f004e13a442f812511521694051807e8063169c0188727008647ac96f93bb27c2176c593876d0f5e1b040358587013613c4056400d8b4e00cc00691a70a8d0036325812d249e0032019c039006600da01cc5a7234e192c272891f004e0ccca28890a806f00bc4e640338b4e10842a3402f805a5544484801b003a006432e91df062a15ea016c0192aa2014a00ec0090009006600c84e5004e144a00cc13128ce3aec00c90cb099e08cc12b824d216a41b40a6804d003a28b4004830300090076a338ebb20da0134305801d23ca001200ecebb219617ec0c583b68033469c2729019004e007479782992031003e0408000800b001400f8eb8800b001400780190c121154950800121ce12647964021859a46440d6808d10aa4ffc1b98375082d001601090c9005a113c867803b005e42ccaa89017047241ac03086252912217c45a802521d6146c1cc823300323cb414a90bd232207f406f90a10186540c38387370b021b040028087054e2fda002c3dd07be0e542008004805f08cc00c8245202e4a7401990ea805b0084864800100323cb4062802d21665544012901721d609fc23e829520fe41ac85e80df025e0162016c0c51e5a0084864802f005a14042128863102a00dc80b824512d609fc0368e5921d641fc85e90a10c0e01cc0a2403780424324017802d0a02109443187cd0032055403a803304664a748754033803200dc104906a805b00848648bdf0a3643ac01280392165008600c86092542439c22a844b003218245208001219e006402290e30a06152c010808100662f9a010cc0718da0faa00cc0192aa2405c0108025058a43ac864801f1d723ec40078f2d013e135443187f1063a01bc05185a08043469c80b801d9f62006401290eb063a115404580008033007c7d88eb92166053400e80190896433a00ccfb1003e3ae4859814d0056013c00c9017062239341228b250b96171c13a862721921a2c3e190e30f6e4e342a480848033007c7d88eb92166053400c801d801e29fa00cd423003e3ae402784311f6242cc0a686270f861edc00c938d23ae1864835824d027207b45194019803e3ae40278fb10c4e1f2444c87c3216605342a4854b21c60064875851f0059006630590b3003e3ae47d886a90a5e282427d801921420bec02e906b049a1894955813906520082007d0c9001e405c01e8fb126be007201ec03d21d6003c10a8bad059900f6864800f202e3a5428d885910c61edc443881512d642cc79689bd01d2085414a90bd033200f4871869d089e433c4ed804f0a96094421a84e100ae046201ec52d0131003e25e8fb1029e003c01e804a801f4cf47d8814f21921474031805f001e113c867405f9f6243242ff90eb089e433c7968215013a14ac871403d8002134c548400f809e053c864802f0a3a10a443187cd107210c40339551216625e483586250272116c02490c91e5a03a405284af0b8a003c18a90ea80774324017803b21d617fc21388630f9a21643db804f076e10c40a78c510a363ec48598be9202e17840978319217a464428880df13b500ee027802f004a42cc0aa8c51076e1f0c3e685c70c061edc431938d202e215c2a58fb101ba438a00bc013002d006e1c6885513be243c103931f0119005e00487ad00fa1d92009c025122d00460a6877a801f1c4c009400b814e2af4051805a8013009c008866f0076019406680a90012183403d88671b1e03ba004c011015219bc06680650076009c005875900121814971866d0c9a003c96e80170035003e302866d0c9a54040074017837e005a004c00900ca004405485470a7a03542cd80cd00020204302807123ce206c04981c7012d00ee8d3866f00764e943ae8867143202ca01dc66f002202444ab8008802318f43a14009819a02d40088455021200ec04187d900d20404004803d02510026013805f001100ee08480b508aa) (ReplayFast.packedGroup 3 0x2c0038015062e02c48524007819a002c08780950ebe03040038299060a3c6a003c00b019a1d8408780150006001ca908abc802b0bec186831120120254802400b8006033400b800b0256003429c8009002614ec9d282150d5e29fc1b3801517e9002e00b80cd00a200640058f8505f20c2c7d1809503b5002e0048019019a3b448d38fa90026005c0288003000a128453f83670015006600b80cd09ca006448480530012006c2c84017802e009caa889e8802f000c0128016802b033400a8009000a199402d4017801a04aa00ac1df00462c5c00b8347019a052c00480050cca0e24001931f2aca0f445a48acb00ee)) (q (ReplayFast.packedGroup 2 0x4ac005851f1da100360668003000e023c78e8f2f122e356a005c1631815000606680010116001e004800b0006001c0068405019a00143328054800f002c00180cd000e469c00987610ebe085402a401380120094009800b000603341bb9565061a01e41f3803e800f03340058015000e00948034007819a) (q (ReplayFast.packedGroup 1 0xb349d293fd019a00140038ed10a1a035a000c0070006023c06680031e5e0024002800b000201240068009000e169c22784552aa21e5c0578b6e8017) (ReplayFast.packedGroup 0 0x66800f0002002400380cd00222dba000c0070006023c00080090ec2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31351 : (runProg 6 (evenMask 217) (s31351,get4 s31351 0) p31351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h70 h76 h86 h88 h90 h100 h102 h108 h112 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,Z7200,(R u1 Z3 1)⟩,⟨Z879,Z4877,Z879,Z879⟩,⟨Z1644,(R (R Z5833 u48 48) u112 112),Z1644,Z1644⟩,⟨(R u49 Z2550 49),Z6528,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3689,Z7423,(R u100 Z186 100)⟩,⟨(R u22 Z1083 22),(R (R Z5027 u76 76) u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1927,(R (R Z6046 u70 70) u88 88),Z1927,Z1927⟩,⟨(R u127 Z2846 127),(R (R Z6717 u70 70) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4008,Z7589,(R u65 Z441 65)⟩,⟨Z1294,(R (R (R Z5281 u48 48) u102 102) u112 112),Z1294,Z1294⟩,⟨Z2136,(R Z6178 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3062 127),(R Z6930 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,(R (R Z4714 u48 48) u112 112),Z691,Z691⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5572 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2339,Z6348,Z2339,Z2339⟩,⟨(R u63 Z3247 63),(R Z7036 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,Z7218,(R u65 Z30 65)⟩,⟨Z950,(R (R (R Z4917 u48 48) u76 76) u112 112),Z950,Z950⟩,⟨Z1712,(R (R (R Z5870 u48 48) u112 112) u120 120),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6571,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z251,Z3739,(R Z7499 u88 88),Z251⟩,⟨Z1130,(R (R Z5098 u48 48) u112 112),Z1130,Z1130⟩,⟨Z1943,(R Z6072 u70 70),Z1943,Z1943⟩,⟨(R u49 Z2930 49),Z6757,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z485,Z4212,Z7644,Z485⟩,⟨Z1311,(R (R (R Z5427 u48 48) u90 90) u112 112),Z1311,Z1311⟩,⟨Z2153,Z6207,Z2153,Z2153⟩,⟨(R u63 Z3140 63),(R (R Z6949 u70 70) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4757,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1495,(R (R Z5648 u48 48) u112 112),Z1495,Z1495⟩,⟨(R Z2369 u48 48),(R Z6387 u88 88),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3265 63),Z7076,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,Z7249,(R u65 Z65 65)⟩,⟨Z981,(R Z4955 u76 76),Z981,Z981⟩,⟨(R u100 Z1798 100),Z5966,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,Z6608,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z341 79),Z3828,(R Z7523 u88 88),(R u79 Z341 79)⟩,⟨Z1187,(R (R Z5174 u48 48) u112 112),Z1187,Z1187⟩,⟨Z2024,Z6112,Z2024,Z2024⟩,⟨Z2978,Z6822,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4412 u90 90) u120 120),Z7689,(R u79 Z555 79)⟩,⟨Z1390,(R Z5491 u120 120),Z1390,Z1390⟩,⟨(R Z2185 u108 108),Z6246,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3201,(R Z6973 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z745 79),(R Z4804 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u22 Z1514 22),(R (R Z5728 u48 48) u112 112),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6435,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,Z7106,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R Z7308 u88 88),(R u65 Z128 65)⟩,⟨(R u22 Z1025 22),(R (R Z4982 u76 76) u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1880,Z6008,Z1880,Z1880⟩,⟨Z2767,Z6659,Z2767,Z2767⟩⟩,⟨⟨Z397,Z3863,(R Z7553 u88 88),Z397⟩,⟨Z1236,(R (R (R Z5231 u48 48) u90 90) u112 112),Z1236,Z1236⟩,⟨Z2104,Z6139,Z2104,Z2104⟩,⟨Z3012,(R Z6902 u70 70),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4606 u48 48) u102 102) u112 112),Z7755,(R u15 Z634 15)⟩,⟨Z1407,(R Z5536 u90 90),Z1407,Z1407⟩,⟨(R u44 Z2252 44),(R Z6294 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3222,(R Z6995 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z764 15),Z4836,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1553,(R Z5800 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2529 113),Z6472,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,Z7162,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R Z7204 u88 88),(R u1 Z12 1)⟩,⟨(R Z914 u90 90),(R Z4886 u120 120),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1655,(R (R Z5843 u48 48) u112 112),Z1655,Z1655⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6539,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3699,Z7442,(R u1 Z200 1)⟩,⟨(R u22 Z1087 22),(R Z5040 u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1931,(R Z6051 u70 70),Z1931,Z1931⟩,⟨(R u127 Z2852 127),(R Z6729 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4040 u120 120),Z7604,(R u65 Z450 65)⟩,⟨Z1298,(R (R Z5288 u48 48) u112 112),Z1298,Z1298⟩,⟨(R u44 Z2140 44),Z6184,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3087 44),(R Z6935 u70 70),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z696,(R Z4734 u76 76),Z696,Z696⟩,⟨Z1470,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1470,Z1470⟩,⟨Z2345,(R Z6356 u88 88),Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z7041,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,Z7225,(R u1 Z36 1)⟩,⟨Z964,(R Z4924 u76 76),Z964,Z964⟩,⟨(R Z1736 u36 36),Z5907,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2633 113),Z6579,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3746,(R Z7503 u88 88),(R u22 Z267 22)⟩,⟨Z1168,(R (R (R Z5111 u48 48) u90 90) u112 112),Z1168,Z1168⟩,⟨Z1978,(R Z6080 u70 70),Z1978,Z1978⟩,⟨(R u113 Z2946 113),Z6772,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4240 u48 48) u112 112),Z7650,(R Z507 u76 76)⟩,⟨Z1355,(R Z5440 u120 120),Z1355,Z1355⟩,⟨Z2167,Z6218,Z2167,Z2167⟩,⟨(R u127 Z3154 127),(R (R Z6953 u70 70) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4766,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1500,Z5661,Z1500,Z1500⟩,⟨Z2381,(R Z6396 u88 88),Z2381,Z2381⟩,⟨(R u63 Z3271 63),(R Z7085 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3613,Z7256,(R Z87 u70 70)⟩,⟨(R Z995 u52 52),(R Z4965 u76 76),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u100 Z1845 100),Z5980,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2727 113),Z6623,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z349,Z3832,(R Z7529 u88 88),Z349⟩,⟨Z1191,(R (R (R Z5187 u48 48) u112 112) u120 120),Z1191,Z1191⟩,⟨Z2029,Z6120,Z2029,Z2029⟩,⟨Z2986,Z6846,Z2986,Z2986⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4456 u48 48) u112 112),Z7697,(R u44 Z574 44)⟩,⟨Z1395,(R (R Z5504 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2189,Z6254,Z2189,Z2189⟩,⟨Z3210,(R Z6978 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z749 79),Z4811,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u22 Z1518 22),(R (R Z5739 u48 48) u112 112),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2510 49),Z6448,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3355,Z7117,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z147,Z3645,(R Z7313 u88 88),Z147⟩,⟨Z1065,(R Z4989 u76 76),Z1065,Z1065⟩,⟨Z1896,Z6023,Z1896,Z1896⟩,⟨(R (R Z2800 u102 102) u120 120),Z6670,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3874,(R Z7563 u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1274,Z5239,Z1274,Z1274⟩,⟨Z2110,Z6147,Z2110,Z2110⟩,⟨(R Z3016 u90 90),(R Z6906 u70 70),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4636 u48 48) u112 112),Z7765,(R u79 Z648 79)⟩,⟨Z1411,(R Z5541 u90 90),Z1411,Z1411⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6304,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3226,(R Z7001 u70 70),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z792 79),(R Z4846 u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5805 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z6490,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,Z7178,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R Z7208 u88 88),(R u65 Z21 65)⟩,⟨Z925,(R (R Z4899 u48 48) u112 112),Z925,Z925⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5853 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2574 113),Z6547,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z218,Z3706,Z7477,Z218⟩,⟨(R u22 Z1091 22),(R (R (R (R Z5051 u48 48) u76 76) u112 112) u120 120),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z1935,(R Z6060 u70 70),Z1935,Z1935⟩,⟨(R Z2881 u52 52),Z6736,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z471,(R Z4100 u76 76),Z7628,Z471⟩,⟨Z1302,(R (R Z5299 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2145,Z6192,Z2145,Z2145⟩,⟨(R u116 Z3106 116),(R Z6939 u70 70),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z707,(R Z4740 u76 76),Z707,Z707⟩,⟨Z1480,(R (R Z5604 u48 48) u112 112),Z1480,Z1480⟩,⟨Z2355,(R Z6363 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3255 127),Z7046,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,Z7231,(R u1 Z40 1)⟩,⟨Z969,(R Z4930 u76 76),Z969,Z969⟩,⟨Z1765,Z5947,Z1765,Z1765⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6588,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R u15 Z315 15),Z3765,(R Z7508 u88 88),(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),Z5136,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2007,(R Z6096 u70 70),Z2007,Z2007⟩,⟨(R u113 Z2955 113),(R Z6794 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4380 u90 90),Z7669,(R (R Z511 u76 76) u90 90)⟩,⟨Z1370,Z5457,Z1370,Z1370⟩,⟨Z2171,Z6230,Z2171,Z2171⟩,⟨(R u127 Z3165 127),(R Z6959 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4775 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1506,(R (R Z5694 u48 48) u112 112),Z1506,Z1506⟩,⟨(R (R Z2396 u102 102) u112 112),Z6404,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3297 127),(R Z7093 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,Z7268,(R u1 Z100 1)⟩,⟨(R u116 Z1005 116),(R (R Z4971 u76 76) u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u100 Z1851 100),Z5990,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2738 113),Z6628,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z365,Z3848,(R Z7539 u88 88),Z365⟩,⟨(R u22 Z1195 22),(R Z5213 u102 102),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2040,Z6128,Z2040,Z2040⟩,⟨Z2991,(R (R Z6887 u70 70) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u44 Z581 44),(R Z4520 u102 102),Z7733,(R u44 Z581 44)⟩,⟨Z1399,(R Z5510 u90 90),Z1399,Z1399⟩,⟨Z2230,Z6267,Z2230,Z2230⟩,⟨Z3214,(R Z6983 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4817 u90 90) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1530,(R (R Z5749 u48 48) u112 112),Z1530,Z1530⟩,⟨(R u49 Z2515 49),Z6458,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3365,Z7131,Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3661,Z7355,(R Z164 u36 36)⟩,⟨(R Z1074 u86 86),(R Z5006 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1917,(R Z6031 u70 70),Z1917,Z1917⟩,⟨(R (R Z2804 u86 86) u102 102),Z6696,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3878,Z7570,(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),(R (R Z5254 u48 48) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2116,Z6156,Z2116,Z2116⟩,⟨(R u63 Z3037 63),(R Z6910 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4668,Z7806,(R u79 Z659 79)⟩,⟨Z1418,(R (R (R Z5556 u90 90) u102 102) u120 120),Z1418,Z1418⟩,⟨Z2317,Z6316,Z2317,Z2317⟩,⟨(R u63 Z3234 63),(R Z7010 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4855 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5812 u48 48) u102 102) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6496,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z7189,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R Z7214 u88 88),(R u65 Z25 65)⟩,⟨Z941,(R Z4906 u76 76),Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5863 u48 48) u112 112) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,Z6563,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3729,(R Z7491 u88 88),(R u65 Z238 65)⟩,⟨(R u22 Z1095 22),(R (R Z5055 u76 76) u120 120),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1939,(R Z6067 u70 70),Z1939,Z1939⟩,⟨(R Z2885 u52 52),(R Z6750 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z481,(R Z4156 u102 102),Z7636,Z481⟩,⟨Z1306,(R (R Z5309 u48 48) u112 112),Z1306,Z1306⟩,⟨(R u44 Z2149 44),Z6198,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u116 Z3115 116),(R Z6945 u70 70),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z716,(R (R Z4748 u76 76) u120 120),Z716,Z716⟩,⟨Z1490,(R (R Z5628 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2365,(R Z6374 u88 88),Z2365,Z2365⟩,⟨(R u127 Z3259 127),Z7056,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,Z7241,(R u1 Z44 1)⟩,⟨Z973,(R Z4935 u76 76),Z973,Z973⟩,⟨(R Z1789 u36 36),Z5960,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2688 116),Z6599,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3792,(R Z7515 u88 88),(R u79 Z331 79)⟩,⟨(R u22 Z1183 22),Z5147,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2015,Z6103,Z2015,Z2015⟩,⟨Z2965,(R Z6804 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z524 15),(R Z4404 u90 90),Z7677,(R u15 Z524 15)⟩,⟨Z1381,(R (R (R Z5477 u48 48) u102 102) u112 112),Z1381,Z1381⟩,⟨Z2181,(R Z6238 u88 88),Z2181,Z2181⟩,⟨Z3194,(R Z6965 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z741 15),(R Z4799 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1510,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1510,Z1510⟩,⟨Z2401,Z6420,Z2401,Z2401⟩,⟨Z3320,Z7098,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,Z7282,(R u65 Z117 65)⟩,⟨(R u116 Z1012 116),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5998,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u113 Z2745 113),Z6647,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z374,Z3859,(R Z7546 u88 88),Z374⟩,⟨Z1200,(R Z5222 u90 90),Z1200,Z1200⟩,⟨(R Z2053 u36 36),Z6134,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3002,(R Z6893 u70 70),Z3002,Z3002⟩⟩,⟨⟨Z618,(R Z4542 u120 120),Z7744,Z618⟩,⟨Z1403,(R Z5519 u90 90),Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z6288,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3218,(R Z6990 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z759 15),Z4827,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5791 u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),Z6466,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,Z7144,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z173,Z3675,(R Z7400 u88 88),Z173⟩,⟨(R u22 Z1079 22),(R Z5011 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z1922 u102 102),(R Z6036 u70 70),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2811 63),Z6712,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z429,Z3882,Z7580,Z429⟩,⟨Z1290,(R Z5265 u120 120),Z1290,Z1290⟩,⟨Z2131,Z6168,Z2131,Z2131⟩,⟨(R u127 Z3051 127),(R Z6916 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z676,(R (R Z4694 u48 48) u112 112),Z676,Z676⟩,⟨Z1438,(R Z5567 u90 90),Z1438,Z1438⟩,⟨Z2328,Z6328,Z2328,Z2328⟩,⟨(R u63 Z3239 63),(R Z7020 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4869 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1628,(R (R Z5819 u48 48) u112 112),Z1628,Z1628⟩,⟨(R u49 Z2546 49),Z6508,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,Z7193,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,Z7201,(R u1 Z5 1)⟩,⟨(R u22 Z882 22),(R (R Z4879 u48 48) u112 112),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1645,(R (R Z5834 u48 48) u112 112),Z1645,Z1645⟩,⟨(R u49 Z2551 49),Z6532,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3690,Z7425,(R Z188 u76 76)⟩,⟨(R u22 Z1084 22),(R Z5030 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1928,(R (R Z6047 u70 70) u88 88),Z1928,Z1928⟩,⟨(R u127 Z2847 127),(R Z6719 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4034 u48 48) u112 112),Z7591,(R u65 Z446 65)⟩,⟨Z1295,(R (R Z5282 u102 102) u120 120),Z1295,Z1295⟩,⟨(R u44 Z2137 44),(R Z6179 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3063 127),(R (R Z6932 u70 70) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z692,(R (R Z4716 u48 48) u112 112),Z692,Z692⟩,⟨Z1452,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1452,Z1452⟩,⟨Z2342,(R Z6350 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3248 127),Z7038,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,Z7219,(R u65 Z32 65)⟩,⟨Z951,(R (R Z4918 u76 76) u120 120),Z951,Z951⟩,⟨(R Z1733 u36 36),Z5874,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6572,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u22 Z261 22),Z3741,(R Z7500 u88 88),(R u22 Z261 22)⟩,⟨Z1153,(R Z5099 u120 120),Z1153,Z1153⟩,⟨Z1944,(R Z6075 u70 70),Z1944,Z1944⟩,⟨(R u49 Z2932 49),Z6762,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z492,(R (R Z4237 u48 48) u112 112),Z7645,Z492⟩,⟨Z1341,(R (R Z5428 u90 90) u120 120),Z1341,Z1341⟩,⟨Z2154,Z6208,Z2154,Z2154⟩,⟨(R u127 Z3151 127),(R (R Z6950 u70 70) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z722 u70 70),Z4761,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1496,(R Z5650 u120 120),Z1496,Z1496⟩,⟨(R Z2370 u48 48),(R Z6388 u88 88),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3266 63),(R Z7082 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,Z7250,(R u65 Z69 65)⟩,⟨Z982,(R (R (R Z4962 u48 48) u76 76) u112 112),Z982,Z982⟩,⟨(R u100 Z1799 100),Z5968,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2706 49),Z6614,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,(R Z7524 u88 88),(R u79 Z343 79)⟩,⟨Z1188,(R Z5175 u120 120),Z1188,Z1188⟩,⟨Z2025,(R Z6115 u88 88),Z2025,Z2025⟩,⟨Z2981,Z6827,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z556 79),(R Z4420 u90 90),Z7691,(R u79 Z556 79)⟩,⟨Z1392,(R (R Z5495 u48 48) u112 112),Z1392,Z1392⟩,⟨(R Z2186 u108 108),Z6247,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3203,(R Z6974 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z746 79),Z4806,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u22 Z1515 22),(R (R Z5734 u48 48) u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6443,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,Z7107,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z7309 u88 88),(R u65 Z130 65)⟩,⟨(R u22 Z1027 22),(R Z4984 u76 76),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1892,Z6014,Z1892,Z1892⟩,⟨(R u22 Z2768 22),Z6660,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3866,(R Z7555 u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1259,(R (R Z5232 u90 90) u120 120),Z1259,Z1259⟩,⟨Z2105,Z6140,Z2105,Z2105⟩,⟨(R Z3013 u90 90),(R (R Z6903 u70 70) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4608 u48 48) u102 102) u112 112),Z7757,(R u79 Z645 79)⟩,⟨Z1408,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1408,Z1408⟩,⟨(R u44 Z2258 44),(R Z6296 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3223,(R Z6997 u70 70),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z766 15),Z4838,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5801 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6480,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3405,Z7168,Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R Z7205 u88 88),(R u1 Z18 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4890 u48 48) u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1656 u88 88),(R (R (R Z5847 u48 48) u112 112) u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6540,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3701,Z7459,(R u1 Z201 1)⟩,⟨(R u22 Z1088 22),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1932,(R Z6052 u70 70),Z1932,Z1932⟩,⟨(R Z2855 u120 120),Z6731,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4068 u76 76) u90 90),Z7606,(R u65 Z452 65)⟩,⟨Z1299,Z5292,Z1299,Z1299⟩,⟨Z2141,Z6186,Z2141,Z2141⟩,⟨(R Z3093 u52 52),(R Z6936 u70 70),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z697,(R Z4736 u76 76),Z697,Z697⟩,⟨Z1471,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1471,Z1471⟩,⟨Z2347,(R Z6358 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3252 127),Z7042,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,Z7226,(R u1 Z37 1)⟩,⟨Z965,(R Z4926 u76 76),Z965,Z965⟩,⟨Z1737,Z5911,Z1737,Z1737⟩,⟨(R u113 Z2634 113),Z6580,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z269,Z3747,(R Z7504 u88 88),Z269⟩,⟨Z1171,(R (R Z5112 u90 90) u120 120),Z1171,Z1171⟩,⟨Z2001,(R Z6087 u70 70),Z2001,Z2001⟩,⟨(R u113 Z2947 113),Z6781,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4244 u120 120),Z7651,(R (R Z508 u76 76) u90 90)⟩,⟨Z1364,(R (R Z5450 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2168,Z6220,Z2168,Z2168⟩,⟨(R u127 Z3162 127),(R (R Z6955 u70 70) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4769,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1501,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1501,Z1501⟩,⟨Z2384,(R Z6398 u88 88),Z2384,Z2384⟩,⟨(R u63 Z3273 63),(R Z7087 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z7263,Z88⟩,⟨Z998,(R (R Z4966 u76 76) u90 90),Z998,Z998⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5982,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u113 Z2731 113),Z6624,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z353,Z3842,(R Z7530 u88 88),Z353⟩,⟨Z1192,(R (R Z5188 u48 48) u112 112),Z1192,Z1192⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨Z2988,Z6879,Z2988,Z2988⟩⟩,⟨⟨(R u44 Z575 44),Z4472,Z7706,(R u44 Z575 44)⟩,⟨Z1396,(R (R Z5505 u48 48) u112 112),Z1396,Z1396⟩,⟨(R u44 Z2191 44),Z6255,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3211,(R Z6980 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z750 79),Z4812,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1519,(R (R Z5743 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u49 Z2511 49),Z6452,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z7121,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z158,Z3647,(R Z7318 u88 88),Z158⟩,⟨(R Z1070 u86 86),(R (R Z4999 u76 76) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1897,Z6026,Z1897,Z1897⟩,⟨(R (R Z2801 u86 86) u120 120),Z6671,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R Z404 u88 88),Z3875,(R Z7566 u88 88),(R Z404 u88 88)⟩,⟨Z1277,(R (R Z5243 u48 48) u112 112),Z1277,Z1277⟩,⟨Z2112,Z6148,Z2112,Z2112⟩,⟨(R Z3017 u90 90),(R Z6907 u70 70),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z656 79),Z4656,Z7768,(R u79 Z656 79)⟩,⟨Z1412,(R (R Z5552 u90 90) u102 102),Z1412,Z1412⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z6310,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨Z3227,(R Z7007 u70 70),Z3227,Z3227⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4850 u102 102),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5807 u48 48) u102 102) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6491,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,Z7181,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R Z7209 u88 88),(R u65 Z22 65)⟩,⟨Z926,(R (R Z4900 u48 48) u112 112),Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5857 u48 48) u112 112) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6548,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,Z7478,(R u65 Z232 65)⟩,⟨(R u22 Z1092 22),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z1936,(R Z6062 u70 70),Z1936,Z1936⟩,⟨(R Z2882 u52 52),Z6746,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z472,(R (R (R Z4106 u48 48) u76 76) u112 112),Z7632,Z472⟩,⟨Z1303,(R (R Z5303 u48 48) u112 112),Z1303,Z1303⟩,⟨Z2146,Z6194,Z2146,Z2146⟩,⟨(R u116 Z3108 116),(R Z6940 u70 70),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z709,(R Z4743 u76 76),Z709,Z709⟩,⟨Z1481,(R Z5605 u120 120),Z1481,Z1481⟩,⟨Z2356,(R Z6364 u88 88),Z2356,Z2356⟩,⟨(R u127 Z3256 127),Z7047,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7232,(R u1 Z41 1)⟩,⟨Z970,(R Z4931 u76 76),Z970,Z970⟩,⟨(R Z1786 u36 36),(R Z5955 u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 Z2682 116),Z6595,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u15 Z318 15),Z3771,(R Z7510 u88 88),(R u15 Z318 15)⟩,⟨(R Z1179 u88 88),Z5141,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2009,(R Z6099 u70 70),Z2009,Z2009⟩,⟨(R u113 Z2956 113),(R Z6795 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R (R Z4388 u90 90) u102 102),Z7671,Z512⟩,⟨Z1371,(R (R Z5460 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2172,Z6231,Z2172,Z2172⟩,⟨(R u127 Z3166 127),(R Z6961 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4780 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1507,(R (R Z5698 u48 48) u112 112),Z1507,Z1507⟩,⟨(R Z2397 u112 112),Z6408,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7094 u88 88),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,Z7270,(R u1 Z104 1)⟩,⟨(R u116 Z1006 116),(R (R Z4972 u76 76) u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5991,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2739 113),Z6631,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z366,Z3849,(R Z7542 u88 88),Z366⟩,⟨(R u22 Z1196 22),Z5215,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2046,Z6130,Z2046,Z2046⟩,⟨Z2992,(R Z6889 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u44 Z583 44),Z4524,Z7739,(R u44 Z583 44)⟩,⟨Z1400,(R Z5514 u90 90),Z1400,Z1400⟩,⟨(R Z2236 u108 108),Z6268,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3215,(R Z6984 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z754 79),(R Z4819 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1536,(R Z5750 u120 120),Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z6460,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3368,Z7133,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3663,Z7360,(R Z165 u36 36)⟩,⟨Z1075,(R (R (R Z5008 u48 48) u76 76) u112 112),Z1075,Z1075⟩,⟨(R Z1918 u102 102),(R Z6032 u70 70),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6699,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,Z7572,(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),(R Z5259 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2121,Z6163,Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R Z6911 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4672,Z7813,(R u79 Z660 79)⟩,⟨Z1425,(R (R Z5558 u90 90) u102 102),Z1425,Z1425⟩,⟨Z2318,Z6319,Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R Z7012 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4856 u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1606,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z6500,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,Z7190,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z7215,(R u65 Z27 65)⟩,⟨Z943,(R (R Z4907 u76 76) u90 90),Z943,Z943⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5864 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6564,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3730,(R Z7493 u88 88),(R u65 Z239 65)⟩,⟨(R u22 Z1096 22),(R (R Z5069 u48 48) u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1940,(R Z6068 u70 70),Z1940,Z1940⟩,⟨Z2912,Z6751,Z2912,Z2912⟩⟩,⟨⟨Z482,(R (R Z4173 u48 48) u112 112),Z7639,Z482⟩,⟨Z1307,(R Z5310 u120 120),Z1307,Z1307⟩,⟨(R u44 Z2150 44),Z6200,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3120 u108 108),(R (R Z6946 u70 70) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4749 u76 76),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1491,(R (R Z5639 u48 48) u112 112),Z1491,Z1491⟩,⟨Z2366,(R Z6375 u88 88),Z2366,Z2366⟩,⟨(R u127 Z3260 127),(R Z7068 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,Z7244,(R u1 Z45 1)⟩,⟨Z975,(R (R Z4952 u76 76) u90 90),Z975,Z975⟩,⟨Z1791,Z5962,Z1791,Z1791⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6600,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3823,(R Z7518 u88 88),(R u79 Z334 79)⟩,⟨(R u22 Z1184 22),(R Z5158 u102 102),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2016,Z6104,Z2016,Z2016⟩,⟨Z2969,(R Z6805 u88 88),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4406 u48 48) u90 90) u112 112),Z7683,(R u15 Z531 15)⟩,⟨Z1382,(R (R Z5478 u102 102) u120 120),Z1382,Z1382⟩,⟨Z2182,(R Z6240 u88 88),Z2182,Z2182⟩,⟨Z3198,(R Z6969 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z742 79),Z4800,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u22 Z1511 22),(R (R Z5722 u102 102) u120 120),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6423,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3323,Z7100,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,Z7288,(R u65 Z118 65)⟩,⟨(R u116 Z1016 116),(R (R Z4977 u76 76) u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6000,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2750,Z6648,Z2750,Z2750⟩⟩,⟨⟨Z377,Z3860,(R Z7548 u88 88),Z377⟩,⟨Z1201,(R Z5224 u90 90),Z1201,Z1201⟩,⟨(R u100 Z2063 100),Z6135,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3003,(R Z6895 u70 70),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z621 15),(R Z4544 u120 120),Z7746,(R u15 Z621 15)⟩,⟨Z1404,(R Z5525 u90 90),Z1404,Z1404⟩,⟨Z2241,Z6290,Z2241,Z2241⟩,⟨Z3219,(R Z6992 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z760 15),(R Z4829 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1549 u90 90),(R (R (R Z5792 u48 48) u102 102) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2526 113),Z6467,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,Z7148,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3682,(R Z7401 u88 88),(R u100 Z174 100)⟩,⟨(R u22 Z1080 22),(R (R Z5022 u76 76) u102 102),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z1923,(R Z6040 u70 70),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6713 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3884,Z7581,(R u65 Z434 65)⟩,⟨Z1291,Z5266,Z1291,Z1291⟩,⟨Z2133,Z6170,Z2133,Z2133⟩,⟨(R u127 Z3056 127),(R (R Z6918 u70 70) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,(R (R Z4696 u48 48) u112 112),Z688,Z688⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z5568 u48 48) u90 90) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2329,Z6336,Z2329,Z2329⟩,⟨(R u63 Z3241 63),(R Z7025 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z864,(R (R (R Z4872 u48 48) u102 102) u112 112),Z864,Z864⟩,⟨Z1629,(R (R Z5824 u48 48) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2547 49),Z6512,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,Z7195,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R Z7202 u88 88),(R u1 Z8 1)⟩,⟨Z888,Z4883,Z888,Z888⟩,⟨(R Z1653 u88 88),Z5838,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6535,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z194,Z3691,Z7428,Z194⟩,⟨(R u22 Z1085 22),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1929,(R (R Z6048 u70 70) u88 88),Z1929,Z1929⟩,⟨(R u127 Z2849 127),(R Z6721 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4036 u48 48) u112 112),Z7596,(R u65 Z447 65)⟩,⟨Z1296,(R Z5283 u102 102),Z1296,Z1296⟩,⟨(R u44 Z2138 44),(R Z6180 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3068,(R Z6933 u70 70),Z3068,Z3068⟩⟩,⟨⟨Z694,(R (R Z4720 u48 48) u112 112),Z694,Z694⟩,⟨Z1454,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1454,Z1454⟩,⟨Z2343,(R Z6352 u88 88),Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R Z7039 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3539,Z7220,(R u65 Z34 65)⟩,⟨Z961,(R Z4919 u76 76),Z961,Z961⟩,⟨(R Z1734 u36 36),Z5883,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6575,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z262,Z3742,(R Z7501 u88 88),Z262⟩,⟨Z1154,(R Z5104 u90 90),Z1154,Z1154⟩,⟨Z1948,(R Z6076 u70 70),Z1948,Z1948⟩,⟨(R u113 Z2940 113),Z6763,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z503,(R (R Z4238 u48 48) u112 112),Z7646,Z503⟩,⟨Z1343,Z5432,Z1343,Z1343⟩,⟨Z2155,Z6210,Z2155,Z2155⟩,⟨(R u127 Z3152 127),(R (R Z6951 u70 70) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4764 u48 48) u112 112),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1497,Z5656,Z1497,Z1497⟩,⟨Z2373,(R Z6394 u88 88),Z2373,Z2373⟩,⟨(R u63 Z3268 63),(R Z7083 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7253,(R u65 Z70 65)⟩,⟨Z984,(R (R Z4963 u76 76) u120 120),Z984,Z984⟩,⟨Z1808,(R Z5976 u88 88),Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z6615,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,(R Z7525 u88 88),(R u79 Z344 79)⟩,⟨Z1189,(R (R Z5179 u48 48) u112 112),Z1189,Z1189⟩,⟨Z2027,(R Z6116 u88 88),Z2027,Z2027⟩,⟨Z2983,Z6828,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z557 79),Z4444,Z7693,(R u79 Z557 79)⟩,⟨Z1393,(R (R Z5499 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2187,Z6248,Z2187,Z2187⟩,⟨Z3208,(R Z6975 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4809 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1516,(R Z5735 u120 120),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6444,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,Z7114,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3642,(R Z7310 u88 88),Z139⟩,⟨Z1063,(R (R (R Z4987 u48 48) u76 76) u112 112),Z1063,Z1063⟩,⟨Z1893,Z6015,Z1893,Z1893⟩,⟨(R u22 Z2769 22),Z6667,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R Z401 u70 70),Z3868,(R Z7556 u88 88),(R Z401 u70 70)⟩,⟨Z1260,Z5236,Z1260,Z1260⟩,⟨Z2107,Z6143,Z2107,Z2107⟩,⟨(R Z3014 u90 90),(R Z6904 u70 70),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4620 u102 102),Z7758,(R u79 Z646 79)⟩,⟨Z1409,(R (R Z5539 u90 90) u120 120),Z1409,Z1409⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z6300,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨Z3224,(R Z6999 u70 70),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z786 79),(R Z4840 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6486,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3408,Z7169,Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R Z7206 u88 88),(R u65 Z19 65)⟩,⟨Z917,(R (R Z4894 u48 48) u112 112),Z917,Z917⟩,⟨(R Z1657 u88 88),(R (R Z5848 u48 48) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2572 113),Z6543,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3703,Z7460,(R u1 Z206 1)⟩,⟨(R u22 Z1089 22),(R Z5045 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z1933,(R Z6056 u70 70),Z1933,Z1933⟩,⟨Z2875,(R Z6734 u88 88),Z2875,Z2875⟩⟩,⟨⟨Z455,(R Z4096 u76 76),Z7611,Z455⟩,⟨Z1300,(R (R Z5294 u48 48) u112 112),Z1300,Z1300⟩,⟨Z2142,Z6188,Z2142,Z2142⟩,⟨(R u116 Z3099 116),(R Z6937 u70 70),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z703,(R (R Z4737 u76 76) u90 90),Z703,Z703⟩,⟨Z1478,(R (R Z5585 u90 90) u120 120),Z1478,Z1478⟩,⟨Z2348,(R Z6360 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z7043,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,Z7227,(R u1 Z38 1)⟩,⟨Z966,(R (R Z4928 u76 76) u102 102),Z966,Z966⟩,⟨(R u100 Z1753 100),Z5915,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2635 113),Z6586,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3756,(R Z7505 u88 88),(R u15 Z308 15)⟩,⟨Z1174,(R Z5114 u90 90),Z1174,Z1174⟩,⟨Z2004,(R Z6088 u70 70),Z2004,Z2004⟩,⟨(R u113 Z2952 113),Z6791,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4354 u48 48) u112 112),Z7663,(R (R Z509 u76 76) u90 90)⟩,⟨Z1366,(R Z5451 u120 120),Z1366,Z1366⟩,⟨Z2169,Z6227,Z2169,Z2169⟩,⟨(R u127 Z3163 127),(R (R Z6957 u70 70) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4770 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u22 Z1502 22),(R (R Z5683 u48 48) u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2393,(R Z6399 u88 88),Z2393,Z2393⟩,⟨(R u127 Z3291 127),(R Z7088 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,Z7264,(R u1 Z91 1)⟩,⟨(R u116 Z1000 116),(R (R Z4968 u76 76) u90 90),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u100 Z1848 100),Z5984,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2732 113),Z6626,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z356,Z3843,(R Z7532 u88 88),Z356⟩,⟨(R u22 Z1193 22),(R (R Z5189 u48 48) u112 112),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2033,Z6123,Z2033,Z2033⟩,⟨Z2989,(R Z6884 u70 70),Z2989,Z2989⟩⟩,⟨⟨Z579,(R (R Z4500 u48 48) u112 112),Z7708,Z579⟩,⟨Z1397,(R Z5506 u120 120),Z1397,Z1397⟩,⟨Z2215,Z6256,Z2215,Z2215⟩,⟨Z3212,(R Z6981 u70 70),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z751 79),(R Z4813 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u22 Z1520 22),(R (R (R Z5747 u48 48) u112 112) u120 120),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2513 49),Z6455,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3359,Z7127,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z162,Z3649,(R Z7319 u88 88),Z162⟩,⟨(R Z1071 u86 86),(R (R Z5003 u76 76) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1911,Z6027,Z1911,Z1911⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6672,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3876,Z7567,(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1282 u90 90),(R Z5244 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2113,Z6154,Z2113,Z2113⟩,⟨Z3018,(R Z6908 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4658 u48 48) u112 112),Z7774,(R u79 Z657 79)⟩,⟨Z1413,(R (R Z5553 u90 90) u102 102),Z1413,Z1413⟩,⟨Z2295,Z6311,Z2295,Z2295⟩,⟨Z3228,(R Z7008 u70 70),Z3228,Z3228⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4852,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5808 u102 102) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6492,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z7186,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R Z7211 u88 88),(R u65 Z23 65)⟩,⟨Z938,(R Z4901 u120 120),Z938,Z938⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5858 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2576 113),Z6555,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3725,(R Z7489 u88 88),(R u65 Z233 65)⟩,⟨(R u22 Z1093 22),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1937,(R Z6063 u70 70),Z1937,Z1937⟩,⟨Z2883,Z6747,Z2883,Z2883⟩⟩,⟨⟨Z475,(R (R (R Z4108 u48 48) u76 76) u112 112),Z7633,Z475⟩,⟨Z1304,(R (R (R Z5307 u48 48) u112 112) u120 120),Z1304,Z1304⟩,⟨(R u44 Z2147 44),Z6195,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3110,(R Z6942 u70 70),Z3110,Z3110⟩⟩,⟨⟨Z710,(R Z4744 u76 76),Z710,Z710⟩,⟨Z1482,Z5606,Z1482,Z1482⟩,⟨Z2357,(R Z6367 u88 88),Z2357,Z2357⟩,⟨(R u127 Z3257 127),Z7051,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,Z7236,(R u1 Z42 1)⟩,⟨Z971,(R (R (R Z4933 u48 48) u76 76) u112 112),Z971,Z971⟩,⟨(R Z1787 u36 36),Z5958,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6596,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R Z7511 u88 88),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R (R Z5144 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2010,(R Z6100 u70 70),Z2010,Z2010⟩,⟨(R u113 Z2958 113),(R Z6796 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4396 u90 90),Z7672,(R u15 Z518 15)⟩,⟨Z1375,(R Z5461 u120 120),Z1375,Z1375⟩,⟨Z2179,Z6232,Z2179,Z2179⟩,⟨Z3175,(R Z6962 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z738 15),(R Z4781 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u22 Z1508 22),(R (R (R Z5702 u48 48) u112 112) u120 120),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6412,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3317,Z7096,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,Z7276,(R u65 Z115 65)⟩,⟨Z1010,(R (R Z4973 u76 76) u90 90),Z1010,Z1010⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5992,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u113 Z2743 113),Z6632,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z369,Z3854,(R Z7544 u88 88),Z369⟩,⟨(R u22 Z1197 22),(R (R Z5218 u48 48) u112 112),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R (R Z2051 u36 36) u48 48),Z6131,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z2994,(R Z6891 u70 70),Z2994,Z2994⟩⟩,⟨⟨(R u44 Z585 44),Z4536,Z7741,(R u44 Z585 44)⟩,⟨Z1401,(R (R (R Z5517 u48 48) u90 90) u112 112),Z1401,Z1401⟩,⟨(R Z2237 u108 108),Z6272,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3216,(R Z6986 u70 70),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4822 u48 48) u90 90) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1542,(R Z5789 u102 102),Z1542,Z1542⟩,⟨(R u49 Z2522 49),Z6462,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3380,Z7135,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3665,Z7381,(R Z166 u36 36)⟩,⟨(R u22 Z1077 22),(R (R Z5009 u76 76) u120 120),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z1919 u102 102),(R Z6034 u70 70),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,Z6700,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z3880,Z7576,(R u1 Z424 1)⟩,⟨Z1287,Z5260,Z1287,Z1287⟩,⟨Z2122,Z6164,Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R Z6913 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z669,(R (R Z4678 u48 48) u112 112),Z7817,Z669⟩,⟨Z1427,(R Z5560 u90 90),Z1427,Z1427⟩,⟨Z2319,Z6323,Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R Z7014 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4857,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1617,(R (R Z5814 u102 102) u120 120),Z1617,Z1617⟩,⟨(R u113 Z2540 113),Z6503,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,Z7191,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3510,Z7216,(R u65 Z28 65)⟩,⟨Z948,(R Z4910 u76 76),Z948,Z948⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5865 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2619 u52 52),Z6567,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z249,Z3735,(R Z7494 u88 88),Z249⟩,⟨(R u22 Z1102 22),(R Z5088 u90 90),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1941,(R Z6070 u70 70),Z1941,Z1941⟩,⟨(R u49 Z2920 49),Z6752,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z483,(R (R Z4174 u48 48) u112 112),Z7641,Z483⟩,⟨Z1308,(R Z5418 u90 90),Z1308,Z1308⟩,⟨(R u44 Z2151 44),Z6203,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3127 63),(R (R Z6947 u70 70) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4753,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1492,(R (R Z5643 u48 48) u112 112),Z1492,Z1492⟩,⟨Z2367,(R Z6380 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3261 127),Z7070,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,Z7246,(R u65 Z63 65)⟩,⟨Z976,(R Z4953 u76 76),Z976,Z976⟩,⟨(R u100 Z1796 100),Z5963,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6603,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨(R u79 Z335 79),Z3826,(R Z7520 u88 88),(R u79 Z335 79)⟩,⟨(R u22 Z1185 22),(R (R (R Z5161 u48 48) u102 102) u112 112),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2019,Z6106,Z2019,Z2019⟩,⟨Z2972,Z6806,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4407 u48 48) u90 90) u112 112),Z7687,(R u79 Z550 79)⟩,⟨Z1388,(R (R Z5484 u48 48) u112 112),Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z6242,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3199,(R Z6971 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z743 79),Z4801,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1512,(R Z5723 u102 102),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6424,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,Z7101,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,Z7292,(R u65 Z126 65)⟩,⟨(R Z1017 u88 88),(R (R Z4978 u76 76) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1871,Z6003,Z1871,Z1871⟩,⟨Z2753,Z6652,Z2753,Z2753⟩⟩,⟨⟨Z378,Z3861,(R Z7550 u88 88),Z378⟩,⟨Z1202,(R (R Z5226 u90 90) u102 102),Z1202,Z1202⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6136,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨Z3005,(R Z6899 u70 70),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z622 15),Z4552,Z7747,(R u15 Z622 15)⟩,⟨Z1405,(R (R Z5533 u90 90) u102 102),Z1405,Z1405⟩,⟨(R u44 Z2245 44),Z6291,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3220,(R Z6993 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4834 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5796 u102 102),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),Z6468,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,Z7150,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z179,Z3686,(R Z7404 u88 88),Z179⟩,⟨(R u22 Z1081 22),(R (R Z5023 u76 76) u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1925,(R Z6043 u70 70),Z1925,Z1925⟩,⟨(R u63 Z2815 63),(R Z6714 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,Z7587,(R u65 Z437 65)⟩,⟨Z1292,(R Z5277 u102 102),Z1292,Z1292⟩,⟨Z2134,Z6172,Z2134,Z2134⟩,⟨(R u127 Z3057 127),(R Z6922 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,(R (R (R Z4710 u48 48) u112 112) u120 120),Z689,Z689⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5569 u90 90) u120 120),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2330,Z6343,Z2330,Z2330⟩,⟨(R u63 Z3242 63),(R Z7026 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u22 Z875 22),(R (R Z4873 u102 102) u120 120),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1630,(R (R Z5828 u48 48) u112 112),Z1630,Z1630⟩,⟨(R u49 Z2548 49),Z6519,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,Z7196,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3464,(R Z7203 u88 88),(R u1 Z9 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z4885 u48 48) u112 112),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R Z1654 u88 88),(R (R Z5839 u48 48) u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6536,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u1 Z195 1),Z3697,Z7440,(R u1 Z195 1)⟩,⟨(R u22 Z1086 22),(R (R (R Z5038 u48 48) u76 76) u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1930,(R Z6050 u70 70),Z1930,Z1930⟩,⟨(R u127 Z2850 127),(R Z6727 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4038 u120 120),Z7597,(R u65 Z449 65)⟩,⟨Z1297,Z5285,Z1297,Z1297⟩,⟨(R u44 Z2139 44),Z6182,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3071,(R Z6934 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z695,Z4732,Z695,Z695⟩,⟨Z1468,(R (R (R (R Z5581 u48 48) u90 90) u112 112) u120 120),Z1468,Z1468⟩,⟨Z2344,(R Z6354 u88 88),Z2344,Z2344⟩,⟨(R u127 Z3250 127),Z7040,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3542,Z7221,Z35⟩,⟨Z963,(R (R Z4923 u76 76) u90 90),Z963,Z963⟩,⟨(R Z1735 u36 36),Z5887,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2632 113),Z6576,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3745,(R Z7502 u88 88),(R u22 Z263 22)⟩,⟨Z1167,(R Z5108 u90 90),Z1167,Z1167⟩,⟨Z1977,(R Z6079 u70 70),Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6769,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4239 u48 48) u112 112),Z7648,(R (R Z506 u76 76) u90 90)⟩,⟨Z1345,(R (R Z5439 u48 48) u112 112),Z1345,Z1345⟩,⟨Z2156,Z6212,Z2156,Z2156⟩,⟨(R u127 Z3153 127),(R (R Z6952 u70 70) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4765 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1499,(R (R Z5659 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2380,(R Z6395 u88 88),Z2380,Z2380⟩,⟨(R u63 Z3269 63),(R Z7084 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z7255,(R u65 Z71 65)⟩,⟨Z987,(R Z4964 u76 76),Z987,Z987⟩,⟨Z1817,Z5978,Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6616,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3831,(R Z7527 u88 88),(R u79 Z346 79)⟩,⟨Z1190,(R (R Z5183 u48 48) u112 112),Z1190,Z1190⟩,⟨Z2028,Z6118,Z2028,Z2028⟩,⟨Z2984,Z6844,Z2984,Z2984⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4454 u48 48) u112 112),Z7695,(R Z562 u76 76)⟩,⟨Z1394,(R (R (R Z5503 u48 48) u112 112) u120 120),Z1394,Z1394⟩,⟨(R Z2188 u108 108),Z6252,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3209,(R Z6976 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z748 79),(R Z4810 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u22 Z1517 22),Z5736,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2509 49),Z6447,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,Z7116,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3644,(R Z7311 u88 88),Z141⟩,⟨Z1064,(R (R Z4988 u76 76) u120 120),Z1064,Z1064⟩,⟨Z1894,Z6016,Z1894,Z1894⟩,⟨(R u22 Z2773 22),Z6668,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3873,(R Z7562 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1273,(R Z5238 u102 102),Z1273,Z1273⟩,⟨Z2108,Z6144,Z2108,Z2108⟩,⟨(R Z3015 u90 90),(R Z6905 u70 70),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4634 u48 48) u112 112),Z7764,(R u79 Z647 79)⟩,⟨Z1410,(R Z5540 u90 90),Z1410,Z1410⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z6302,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨Z3225,(R Z7000 u70 70),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4845 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5803 u48 48) u102 102) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6488,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3410,Z7173,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7207 u88 88),(R u65 Z20 65)⟩,⟨Z922,(R (R (R Z4898 u48 48) u112 112) u120 120),Z922,Z922⟩,⟨Z1659,(R (R Z5849 u48 48) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2573 113),Z6544,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3704,Z7472,(R u1 Z213 1)⟩,⟨(R u22 Z1090 22),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z1934,(R Z6059 u70 70),Z1934,Z1934⟩,⟨(R Z2880 u52 52),Z6735,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z459,(R Z4098 u76 76),Z7622,Z459⟩,⟨Z1301,(R Z5295 u120 120),Z1301,Z1301⟩,⟨Z2144,Z6190,Z2144,Z2144⟩,⟨Z3101,(R Z6938 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z704,(R Z4738 u76 76),Z704,Z704⟩,⟨Z1479,(R Z5599 u102 102),Z1479,Z1479⟩,⟨Z2353,(R Z6362 u88 88),Z2353,Z2353⟩,⟨(R u127 Z3254 127),Z7044,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,Z7229,(R u1 Z39 1)⟩,⟨Z967,(R Z4929 u76 76),Z967,Z967⟩,⟨(R Z1763 u102 102),Z5918,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2636 113),Z6587,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R Z7506 u88 88),(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),(R (R Z5134 u48 48) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2006,(R Z6095 u70 70),Z2006,Z2006⟩,⟨(R u113 Z2953 113),(R Z6793 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4356 u48 48) u112 112),Z7665,(R Z510 u90 90)⟩,⟨Z1369,(R Z5455 u102 102),Z1369,Z1369⟩,⟨Z2170,Z6228,Z2170,Z2170⟩,⟨(R u127 Z3164 127),(R (R Z6958 u70 70) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4773,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u22 Z1505 22),(R (R Z5689 u48 48) u112 112),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6400 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3294 127),(R Z7091 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,Z7266,(R u1 Z92 1)⟩,⟨Z1004,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1004,Z1004⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5988,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u113 Z2733 113),Z6627,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z359,Z3847,(R Z7537 u88 88),Z359⟩,⟨(R u22 Z1194 22),Z5211,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2034,Z6124,Z2034,Z2034⟩,⟨Z2990,(R Z6886 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R u44 Z580 44),(R Z4518 u102 102),Z7710,(R u44 Z580 44)⟩,⟨Z1398,(R Z5507 u120 120),Z1398,Z1398⟩,⟨Z2229,Z6264,Z2229,Z2229⟩,⟨Z3213,(R Z6982 u70 70),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z752 79),(R Z4815 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1529,(R (R Z5748 u48 48) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2514 49),Z6456,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3363,Z7129,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3651,Z7336,(R Z163 u36 36)⟩,⟨(R Z1072 u86 86),(R Z5005 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1912,Z6028,Z1912,Z1912⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6695,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z406,Z3877,Z7569,Z406⟩,⟨(R Z1283 u90 90),Z5245,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2115,Z6155,Z2115,Z2115⟩,⟨(R u63 Z3025 63),(R Z6909 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4660 u48 48) u112 112),Z7801,(R u79 Z658 79)⟩,⟨Z1414,(R (R (R (R Z5555 u48 48) u90 90) u102 102) u112 112),Z1414,Z1414⟩,⟨Z2300,Z6312,Z2300,Z2300⟩,⟨Z3229,(R Z7009 u70 70),Z3229,Z3229⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4853,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R (R Z5811 u48 48) u102 102) u112 112) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6495,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R Z7188 u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R Z7213 u88 88),(R u65 Z24 65)⟩,⟨Z940,(R Z4902 u120 120),Z940,Z940⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5859 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2577 113),Z6556,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3726,(R Z7490 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1094 22),(R (R Z5054 u76 76) u120 120),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1938,(R Z6064 u70 70),Z1938,Z1938⟩,⟨(R Z2884 u52 52),Z6749,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z478,Z4148,Z7635,Z478⟩,⟨Z1305,(R (R Z5308 u48 48) u112 112),Z1305,Z1305⟩,⟨(R u44 Z2148 44),Z6196,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u116 Z3112 116),(R Z6944 u70 70),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z713,(R (R (R Z4747 u48 48) u76 76) u112 112),Z713,Z713⟩,⟨Z1483,(R (R (R Z5621 u48 48) u102 102) u112 112),Z1483,Z1483⟩,⟨Z2358,(R Z6370 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3258 127),Z7052,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,Z7237,(R u1 Z43 1)⟩,⟨Z972,(R (R Z4934 u76 76) u120 120),Z972,Z972⟩,⟨(R Z1788 u36 36),Z5959,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6598,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3791,(R Z7512 u88 88),(R u79 Z328 79)⟩,⟨Z1181,Z5146,Z1181,Z1181⟩,⟨Z2013,Z6102,Z2013,Z2013⟩,⟨Z2961,(R Z6799 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),(R Z4400 u90 90),Z7676,(R u15 Z519 15)⟩,⟨Z1376,Z5462,Z1376,Z1376⟩,⟨Z2180,Z6236,Z2180,Z2180⟩,⟨Z3177,(R Z6963 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z739 15),Z4782,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u22 Z1509 22),(R (R Z5703 u48 48) u112 112),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6416,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3318,Z7097,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,Z7281,(R u65 Z116 65)⟩,⟨(R u116 Z1011 116),(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5996,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2744 113),Z6639,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z372,Z3858,(R Z7545 u88 88),Z372⟩,⟨(R u22 Z1198 22),(R Z5219 u120 120),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6132,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2997,(R Z6892 u70 70),Z2997,Z2997⟩⟩,⟨⟨Z586,(R (R Z4540 u48 48) u112 112),Z7742,Z586⟩,⟨Z1402,(R (R Z5518 u90 90) u120 120),Z1402,Z1402⟩,⟨(R Z2238 u108 108),Z6280,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3217,(R Z6988 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4823 u90 90) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5790 u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),Z6464,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,Z7136,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3666,(R Z7399 u88 88),(R Z167 u36 36)⟩,⟨(R u22 Z1078 22),(R Z5010 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R Z1920 u102 102),(R Z6035 u70 70),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2808 63),Z6711,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3881,Z7577,(R u1 Z426 1)⟩,⟨Z1289,(R (R Z5264 u48 48) u112 112),Z1289,Z1289⟩,⟨Z2130,Z6167,Z2130,Z2130⟩,⟨(R u127 Z3050 127),(R Z6915 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z671,(R (R Z4680 u48 48) u112 112),Z671,Z671⟩,⟨Z1429,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1429,Z1429⟩,⟨Z2326,Z6327,Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R Z7015 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4858,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1627,(R Z5816 u102 102),Z1627,Z1627⟩,⟨Z2541,Z6507,Z2541,Z2541⟩,⟨Z3451,Z7192,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3531,Z7217,(R u65 Z29 65)⟩,⟨Z949,(R (R Z4912 u76 76) u102 102),Z949,Z949⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5869 u48 48) u112 112) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6568,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u22 Z250 22),Z3737,(R Z7497 u88 88),(R u22 Z250 22)⟩,⟨Z1129,Z5095,Z1129,Z1129⟩,⟨Z1942,(R Z6071 u70 70),Z1942,Z1942⟩,⟨(R u49 Z2921 49),Z6754,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z484,(R (R Z4176 u48 48) u112 112),Z7642,Z484⟩,⟨Z1309,(R Z5424 u90 90),Z1309,Z1309⟩,⟨(R u44 Z2152 44),Z6204,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3128 63),(R (R Z6948 u70 70) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z720,(R Z4754 u90 90),Z720,Z720⟩,⟨Z1494,(R (R (R Z5647 u48 48) u112 112) u120 120),Z1494,Z1494⟩,⟨Z2368,(R Z6386 u88 88),Z2368,Z2368⟩,⟨(R u127 Z3263 127),Z7073,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z7247,(R u65 Z64 65)⟩,⟨Z978,(R Z4954 u76 76),Z978,Z978⟩,⟨(R u100 Z1797 100),Z5964,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R u116 Z2695 116) u120 120),Z6604,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3827,(R Z7521 u88 88),(R u79 Z340 79)⟩,⟨(R u22 Z1186 22),(R (R Z5168 u48 48) u112 112),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2022,Z6108,Z2022,Z2022⟩,⟨Z2977,Z6817,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4408 u48 48) u90 90) u112 112),Z7688,(R u79 Z551 79)⟩,⟨Z1389,(R (R Z5490 u48 48) u112 112),Z1389,Z1389⟩,⟨(R Z2184 u108 108),Z6244,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3200,(R Z6972 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z744 79),Z4802,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1513,(R Z5724 u102 102),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6428,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,Z7105,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R Z7307 u88 88),(R u65 Z127 65)⟩,⟨Z1023,(R Z4980 u76 76),Z1023,Z1023⟩,⟨Z1873,Z6007,Z1873,Z1873⟩,⟨(R u22 Z2757 22),Z6658,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z386,Z3862,(R Z7551 u88 88),Z386⟩,⟨Z1235,(R Z5228 u90 90),Z1235,Z1235⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨Z3008,(R Z6901 u70 70),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z631 15),(R Z4596 u102 102),Z7752,(R u15 Z631 15)⟩,⟨Z1406,(R Z5535 u90 90),Z1406,Z1406⟩,⟨(R u44 Z2246 44),Z6292,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3221,(R Z6994 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z763 15),(R Z4835 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R (R Z5798 u48 48) u102 102) u112 112),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),Z6470,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,Z7159,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3688,(R Z7409 u88 88),(R u100 Z180 100)⟩,⟨(R u22 Z1082 22),(R (R (R (R Z5025 u48 48) u76 76) u102 102) u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1926,(R Z6044 u70 70),Z1926,Z1926⟩,⟨(R u63 Z2826 63),(R Z6716 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4006,Z7588,(R u65 Z440 65)⟩,⟨Z1293,(R Z5278 u102 102),Z1293,Z1293⟩,⟨Z2135,Z6176,Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z6925 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,(R (R (R Z4712 u48 48) u112 112) u120 120),Z690,Z690⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5571 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2338,Z6344,Z2338,Z2338⟩,⟨(R u63 Z3244 63),(R Z7032 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u22 Z877 22),(R Z4874 u102 102),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1631,(R (R (R Z5832 u48 48) u112 112) u120 120),Z1631,Z1631⟩,⟨(R u49 Z2549 49),Z6527,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7198,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31351 ok31351)
