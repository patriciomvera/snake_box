import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s31507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 9003056046445689634876) (lf 57349)) (node (lf 103914386137229) (lf 1116994973108994106) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 936853738202202168) (lf 16443547845) (lf 16443547845))) (node (node (lf 684626317392527492) (lf 3195211) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1315106069256880132) (lf 1135030264486920288) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535523139655) (lf 123159127523406) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 936823494652755976) (lf 1974385) (lf 1974385))) (node (node (lf 88520417976457) (lf 3506559) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466419) (lf 9297996766251510611992) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 1044909887320743944) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 9932406804) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 107214061027372) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 9150566931048665137180) (lf 16711622839) (lf 16711622839)) (node (lf 8389369947) (lf 111057050353700) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 107763548586026) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 86441664369572614215221262) (lf 13826023502) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 8855401025763917086774) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 945863680263340100) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3539287) (lf 13624500363) (lf 13624500363)) (node (lf 15637880999) (lf 9664036880) (lf 15637880999) (lf 15637880999)) (node (lf 8781650092016033906830) (lf 131956025983066) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 9002857859474782650376) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570453523) (lf 13087408144) (lf 5570453523) (lf 5570453523)) (node (lf 12416606357) (lf 9150539907251877609496) (lf 12416606357) (lf 12416606357)) (node (lf 1098995421161226388) (lf 882810539720867852) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114409) (lf 134150351650836) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268893333) (lf 123156241842220) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 1116992771199516716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 828755796300333098) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 108863999754296) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221568645) (lf 3195187) (lf 13221568645) (lf 13221568645)) (node (lf 2214830105) (lf 954876383787122766) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504384708614) (lf 131953878499386) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2056427) (lf 1004417079669555274) (lf 2056427) (lf 2056427))) (node (node (lf 85771370446980) (lf 3309923) (lf 85771370446980) (lf 85771370446980)) (node (lf 90068884532266470469812234) (lf 131951059927056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131956429430990) (lf 9150593986731289870426) (lf 131956429430990) (lf 131956429430990)) (node (lf 13724936103172250681428) (lf 9395535884) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10182981046451145187346) (lf 878301993096364056) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 31339772796951) (lf 7822203199355556839452) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101255833) (lf 1044912086343999500) (lf 15101255833) (lf 15101255833)) (node (lf 16846315739) (lf 15570108452) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959644171) (lf 837769597188259894) (lf 3959644171) (lf 3959644171)) (node (lf 35738222026781) (lf 1008922871206674476) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 13154115652) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 114362363281476) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 11208417415) (lf 11208417415)) (node (lf 15100813465) (lf 1008923977362178134) (lf 15100813465) (lf 15100813465)) (node (lf 129206509461643) (lf 119859653066816) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 6936606350433440595976) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3375481) (lf 11745222791) (lf 11745222791)) (node (lf 25841409253391) (lf 837753097467297816) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605092925651) (lf 105012487553032) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040563618513108) (lf 9395994636) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295474325) (lf 878301993364799516) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 113260167282716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 909808494965243924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598973) (lf 115454895603748) (lf 16980598973) (lf 16980598973))) (node (node (lf 18143888187405) (lf 1116999922186387510) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091067) (lf 7822284274044454305838) (lf 16980091067) (lf 16980091067)) (node (lf 1925283) (lf 15570108511) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 134154512400466) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 9003056050843736145988) (lf 1106053)) (node (lf 846764701413228684) (lf 12885450816) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11806492703664705601568) (lf 116560447045686) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449927719) (lf 882810542942093372) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033287691) (lf 3457359) (lf 5033287691) (lf 5033287691)) (node (lf 56628540203047) (lf 1135043456478969976) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967755) (lf 117661971955796) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194345) (lf 93467615510536) (lf 16175194345) (lf 16175194345))) (node (node (lf 720655664502898824) (lf 734170311808974864) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 9150449835259330035736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672045637) (lf 860268902083624972) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 1044916484390027284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1253401) (lf 107214866432044) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 9298167905236374257692) (lf 1515673) (lf 1515673)) (node (lf 68725987057749) (lf 12818546724) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 127554758180906) (lf 2105535) (lf 2105535)))) (node (node (node (lf 872488965) (lf 3375405) (lf 872488965) (lf 872488965)) (node (lf 1564833) (lf 14631067738) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 1621361843598311524) (lf 1044942872669577284) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 24740957921293) (lf 3490139) (lf 24740957921293) (lf 24740957921293)) (node (lf 15570763942) (lf 95667175669776) (lf 15570763942) (lf 15570763942)) (node (lf 5436465169) (lf 136354475212896) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 891787499184635912) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 963859940119330832) (lf 14161191059) (lf 14161191059)) (node (lf 16443138197) (lf 9298140881439586730008) (lf 16443138197) (lf 16443138197)) (node (lf 14430134471) (lf 909832137485139980) (lf 14430134471) (lf 14430134471)) (node (lf 16712016057) (lf 936830092528189460) (lf 16712016057) (lf 16712016057))) (node (node (lf 88520954912905) (lf 136352529055788) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399583387) (lf 1116994970222805036) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 891817740988891178) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 12348784696) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 882786900221427845) (lf 3506487) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 2214797329) (lf 1008919579315667022) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575865442498) (lf 8265096210403906191418) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 1044946171204460618) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973575) (lf 3309929) (lf 1140973575) (lf 1140973575)) (node (lf 837765199679471754) (lf 9150593946049359642640) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1080987069898670224) (lf 105012756471820) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 139104933028083) (lf 1098955282677268492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321931657363) (lf 10939990040) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633159703) (lf 8043600157037493141532) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711852185) (lf 860280997248581652) (lf 16711852185) (lf 16711852185)) (node (lf 16846119099) (lf 936852081955274788) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 12214255651) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 1135026961187029036) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 13557555274) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 134153572876356) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 8265006124671490523280) (lf 1008926174237950042) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1053962173196812426) (lf 138551351017536) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960527) (lf 81372987424776) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 11142328850567594852390) (lf 954846689523761176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133604958691475) (lf 9127583752) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986896983) (lf 6936804511016068513804) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677910023) (lf 13087506460) (lf 1677910023) (lf 1677910023)) (node (lf 1515577) (lf 123155772080156) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 81370236551188) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980549821) (lf 1099005860212703268) (lf 16980549821) (lf 16980549821))) (node (node (lf 51131384569877) (lf 12483584058) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472861) (lf 123156980039726) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 882810542271004722) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 7231970454783723536440) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1099005860212703324) (lf 1597573)) (node (lf 270359) (lf 954870336271843392) (lf 270359) (lf 270359)) (node (lf 9445602264933595545760) (lf 136351656640566) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257863) (lf 891820491177246788) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3277139) (lf 9597722763) (lf 9597722763)) (node (lf 12282355879) (lf 7084234350616960499728) (lf 12282355879) (lf 12282355879)) (node (lf 131405532717255) (lf 136353669906516) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175145169) (lf 101164197019656) (lf 16175145169) (lf 16175145169))) (node (node (lf 936836693155233928) (lf 89619861700624) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16308953267) (lf 119856968712216) (lf 16308953267) (lf 16308953267)) (node (lf 14295916741) (lf 860280996711710732) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259417144) (lf 93468420816916) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 31338296188937) (lf 113260637044780) (lf 31338296188937) (lf 31338296188937)) (node (lf 136902151184537) (lf 11677319212) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725987057693) (lf 765703202493775910) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 7748524317148222898218) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3506477) (lf 1409392645) (lf 1409392645)) (node (lf 1564827) (lf 16107044899) (lf 1564827) (lf 1564827)) (node (lf 125357547602052) (lf 7822284280641524072506) (lf 125357547602052) (lf 125357547602052)) (node (lf 16712016101) (lf 936857580520210502) (lf 16712016101) (lf 16712016101))) (node (node (lf 3020136461) (lf 3408225) (lf 3020136461) (lf 3020136461)) (node (lf 15570763912) (lf 102264245534736) (lf 15570763912) (lf 15570763912)) (node (lf 7584096337) (lf 138555109113976) (lf 7584096337) (lf 7584096337)) (node (lf 16846315731) (lf 945830694713180168) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 1008895936393117712) (lf 14161240211) (lf 14161240211)) (node (lf 16443220117) (lf 819740897712635932) (lf 16443220117) (lf 16443220117)) (node (lf 14430036119) (lf 936825694683004940) (lf 14430036119) (lf 14430036119)) (node (lf 8389615723) (lf 11945787428) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805780617) (lf 11678277678) (lf 10805780617) (lf 10805780617)) (node (lf 138001260109979) (lf 1080969471201902636) (lf 138001260109979) (lf 138001260109979)) (node (lf 12986944728738600452128) (lf 105014769713194) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050873) (lf 108864268189756) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 4764803079) (lf 4764803079)) (node (lf 6509830161) (lf 963886881576763476) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 8855419042361449857082) (lf 1663051) (lf 1663051)) (node (lf 16980517099) (lf 1044949469739343952) (lf 16980517099) (lf 16980517099))) (node (node (lf 3154239495) (lf 3457393) (lf 3154239495) (lf 3154239495)) (node (lf 8633913991695749628042) (lf 7084252369413516525592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 47834460741651) (lf 105015709261880) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443662549) (lf 6567806579146423091212) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408787) (lf 963859940656201752) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 102265050841116) (lf 101717107957927) (lf 101717107957927)) (node (lf 136353804877976) (lf 860285395295158292) (lf 136353804877976) (lf 136353804877976)) (node (lf 14020102025499227619420) (lf 107758314094628) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698111123) (lf 927848737836482614) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 1117024657037197356) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 13960208464) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 13556744266) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188963496369373188) (lf 3293509) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 352291) (lf 1135026963804553306) (lf 352291) (lf 352291)) (node (lf 6241738821) (lf 8043744292016778559552) (lf 6241738821) (lf 6241738821)) (node (lf 16175194319) (lf 7453151213295266594824) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907356971112272592904) (lf 3391869) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 131403384971431) (lf 7084333434206809341976) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 891817738707189768) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 8560136003903971360780) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659591) (lf 963877533110681628) (lf 5838659591) (lf 5838659591)) (node (lf 66524816023577) (lf 8043735265026314502172) (lf 66524816023577) (lf 66524816023577)) (node (lf 1126021967331803290) (lf 778276) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056879) (lf 114360350015526) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 954870335869190202) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 9298113871936450363438) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 936853737799548978) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 7674728341350577111096) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 1597575) (lf 1597575)) (node (lf 221199) (lf 1116998271643877440) (lf 221199) (lf 221199)) (node (lf 565315) (lf 8855392018564662329398) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 1004413780731969604) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3408215) (lf 11476787339) (lf 11476787339)) (node (lf 15503646887) (lf 7822122127965194256400) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092566125297862) (lf 131955757547606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986913395) (lf 9127559176) (lf 7986913395) (lf 7986913395))) (node (node (lf 1812111379) (lf 837759150552727568) (lf 1812111379) (lf 1812111379)) (node (lf 102816619585683) (lf 138548666662936) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443416773) (lf 860285394758287372) (lf 16443416773) (lf 16443416773)) (node (lf 16712130793) (lf 111060607123476) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330428900450345598984) (lf 117658683621420) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 67624059232299) (lf 12214255660) (lf 67624059232299) (lf 67624059232299)) (node (lf 8389369885) (lf 1044926379995160614) (lf 8389369885) (lf 8389369885)) (node (lf 9445859000902036996286) (lf 107764085456946) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 4630683653) (lf 4630683653)) (node (lf 1564815) (lf 16644333688) (lf 1564815) (lf 1564815)) (node (lf 56630687883271) (lf 116560715481146) (lf 56630687883271) (lf 56630687883271)) (node (lf 8255266891) (lf 1044943978019749958) (lf 8255266891) (lf 8255266891))) (node (node (lf 702640716170477700) (lf 3514795) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 58827026571307) (lf 116557896908816) (lf 58827026571307) (lf 58827026571307)) (node (lf 132506252353743) (lf 9150566962934502342742) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007157) (lf 666609713080860684) (lf 2007157) (lf 2007157))) (node (node (lf 46730922074131) (lf 1134996725959720976) (lf 46730922074131) (lf 46730922074131)) (node (lf 134153036513428) (lf 1008892084880769052) (lf 134153036513428) (lf 134153036513428)) (node (lf 15101255893) (lf 76971988475916) (lf 15101255893) (lf 15101255893)) (node (lf 16980599027) (lf 13288128548) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 963877534318641198) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 15033172012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821457) (lf 12348809272) (lf 17248821457) (lf 17248821457)) (node (lf 17249018097) (lf 127555966140476) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208302727) (lf 3277117) (lf 11208302727) (lf 11208302727)) (node (lf 12953329821) (lf 1080980471888609364) (lf 12953329821) (lf 12953329821)) (node (lf 7181393995) (lf 9298276008120105762874) (lf 7181393995) (lf 7181393995)) (node (lf 16108044516) (lf 127550328922204) (lf 16108044516) (lf 16108044516))) (node (node (lf 11745239183) (lf 3178869) (lf 11745239183) (lf 11745239183)) (node (lf 33538124849165) (lf 9150287705672744402968) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438002440724053245970) (lf 12818571356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114389) (lf 107761535320076) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268876933) (lf 1116982327987077144) (lf 10268876933) (lf 10268876933)) (node (lf 100617327796375) (lf 7822284264148849655836) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 882786897200971796) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020088513050675216444) (lf 1044946171204288548) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8043618171440365453450) (lf 1008913531129298998) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559227) (lf 7822239238048180518958) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 1564764) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 13959397456) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10268778631) (lf 3260743) (lf 10268778631) (lf 10268778631)) (node (lf 1466531) (lf 1080987068958376032) (lf 1466531) (lf 1466531)) (node (lf 5436383245) (lf 9150666030031676768320) (lf 5436383245) (lf 5436383245)) (node (lf 16040911055) (lf 9002677715489687502856) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512712200) (lf 3359103) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1071961176664260774) (lf 7084387477402337886232) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 936823495659749384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 936825694481678348) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282175639) (lf 1080953531236483100) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 8043744272225569259548) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057755) (lf 107758515421220) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 9002956955159259398182) (lf 1007711) (lf 1007711))) (node (node (lf 86322065875085) (lf 981891933633462330) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581247) (lf 8043618185729653817398) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 97862910967858) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 909830484996472892) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 909834883042984004) (lf 155653)) (node (lf 6936696433977169445004) (lf 1135009371618508858) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806208975238779568160) (lf 8043645207327418089526) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 936849883938816056) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3342667) (lf 1138699) (lf 1138699)) (node (lf 10773348923200854310916) (lf 1117024659922944112) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100949364644900102929465358) (lf 131955220676686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657395039200723048) (lf 74772964999176) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 114908697043081) (lf 3539327) (lf 114908697043081) (lf 114908697043081)) (node (lf 32439284424723) (lf 105563317338136) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158341) (lf 1098953083654234120) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 909808493555646484) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642887) (lf 100066497314860) (lf 14429642887) (lf 14429642887)) (node (lf 1581241) (lf 9298140883638609985564) (lf 1581241) (lf 1581241)) (node (lf 6241869853) (lf 114355585286180) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 108863060230186) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597587) (lf 3260711) (lf 1597587) (lf 1597587)) (node (lf 1319067) (lf 14228414548) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 8265123229802647207990) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 107764958068804) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637733513) (lf 927820693310373904) (lf 15637733513) (lf 15637733513)) (node (lf 1712209) (lf 136354072559706) (lf 1712209) (lf 1712209)) (node (lf 7718199347) (lf 7748515291257270468616) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 927831143100301328) (lf 10134659219) (lf 10134659219)) (node (lf 16443187379) (lf 9298113859841822457880) (lf 16443187379) (lf 16443187379)) (node (lf 1761367) (lf 882782499154460684) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 7674674278363839266836) (lf 16712114361) (lf 16712114361))) (node (node (lf 101715094462601) (lf 123158389325868) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550600218) (lf 1135007169977434156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 846770194809847850) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 111063023042616) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000375941) (lf 3326259) (lf 10000375941) (lf 10000375941)) (node (lf 2214830097) (lf 963883583041880142) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 136351925076026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925323) (lf 945866978798223434) (lf 1925323) (lf 1925323))) (node (node (lf 85771571798148) (lf 3342691) (lf 85771571798148) (lf 85771571798148)) (node (lf 102816082649227) (lf 136349106503696) (lf 102816082649227) (lf 102816082649227)) (node (lf 123159329751184) (lf 9298276025712291807322) (lf 123159329751184) (lf 123159329751184)) (node (lf 13724918087124272316500) (lf 846753699786424332) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981044251920580612) (lf 837759151089598488) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772698647) (lf 6863008536317934354460) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711868569) (lf 105013292859412) (lf 16711868569) (lf 16711868569)) (node (lf 16846315707) (lf 16375513124) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107127819) (lf 878304194132918326) (lf 6107127819) (lf 6107127819)) (node (lf 68723839311931) (lf 1080980466318344236) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 14966882372) (lf 942181) (lf 942181)) (node (lf 17248821441) (lf 115461874925636) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 13355901063) (lf 13355901063)) (node (lf 12953329809) (lf 1080981569252753494) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173398212802) (lf 123158187999296) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211051) (lf 630578720796672008) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706439) (lf 3424633) (lf 13892706439) (lf 13892706439)) (node (lf 61026049810471) (lf 864774695634173976) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211795902611) (lf 74773166325768) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 127552744914956) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 837759151358033948) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 116558702215196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 936853735786283028) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050869) (lf 1098993765584617508) (lf 17249050869) (lf 17249050869))) (node (node (lf 33537319477269) (lf 1135007172595253302) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100906021021) (lf 9150449847353957941294) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 16376127604) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 16375513180) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 936859779342139466) (lf 1138821)) (node (lf 846763051944411276) (lf 13087801408) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705568800) (lf 119858981978166) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 882808887433527356) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885902347) (lf 3490127) (lf 2885902347) (lf 2885902347)) (node (lf 10847144912193109418018) (lf 1135043458626453624) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912858300559) (lf 119860995244116) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194321) (lf 7231889363602151653384) (lf 16175194321) (lf 16175194321))) (node (node (lf 7674566190327676371080) (lf 878285499884830736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11289920815357025861650) (lf 113259898847256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995510293) (lf 666609717040283660) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 7231871355800711905300) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13745439023113) (lf 105564055535660) (lf 13745439023113) (lf 13745439023113)) (node (lf 2039993) (lf 9150666010240467468316) (lf 2039993) (lf 2039993)) (node (lf 53332555767837) (lf 6376095780) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 134151828045866) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 1409359877) (lf 1409359877)) (node (lf 1826977) (lf 14631329882) (lf 1826977) (lf 1826977)) (node (lf 11953940565910645915652) (lf 9150666024534118629430) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145191) (lf 1098986074036666436) (lf 16175145191) (lf 16175145191))) (node (node (lf 1946296333) (lf 3539291) (lf 1946296333) (lf 1946296333)) (node (lf 15570616456) (lf 7084369458605781860368) (lf 15570616456) (lf 15570616456)) (node (lf 62128917192783) (lf 138553498501216) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 9002902895471056437256) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 963877532305375248) (lf 12013723795) (lf 12013723795)) (node (lf 12685090965) (lf 8855446045267516456984) (lf 12685090965) (lf 12685090965)) (node (lf 16577650899) (lf 909804096918732812) (lf 16577650899) (lf 16577650899)) (node (lf 9445854497302812360888) (lf 91265639432228) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268876937) (lf 138549404860460) (lf 10268876937) (lf 10268876937)) (node (lf 138001394393259) (lf 12885426220) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 909832139498405930) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 127555697705016) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1105927) (lf 3522871) (lf 1105927) (lf 1105927)) (node (lf 4362346521) (lf 1080977171206242382) (lf 4362346521) (lf 4362346521)) (node (lf 963883583311200390) (lf 9150539925943575281722) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 945870277333106768) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 3342697) (lf 3154255887) (lf 3154255887)) (node (lf 1053944579064422562) (lf 9150666003643397701648) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131956429430928) (lf 105013293342740) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712114419) (lf 6272640659568023879692) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876947) (lf 13087473688) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 8855256896282189807644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950489) (lf 765693306889125908) (lf 16711950489) (lf 16711950489)) (node (lf 9298289549712696230074) (lf 103360267517988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 12215148598) (lf 12550643867) (lf 12550643867)) (node (lf 35738221912093) (lf 1080987063388209196) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 13556768842) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 114362497499206) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271623) (lf 3178821) (lf 13745036271623) (lf 13745036271623)) (node (lf 1335331) (lf 1008926176385433690) (lf 1335331) (lf 1335331)) (node (lf 5436432453) (lf 8855392024062220468288) (lf 5436432453) (lf 5436432453)) (node (lf 7449731119) (lf 6936642379230459625480) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361898509) (lf 3187075) (lf 44531361898509) (lf 44531361898509)) (node (lf 11142328850567594852366) (lf 1008889885857513496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 860285394489851912) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 7674674273965792755724) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 927831143905607708) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 131951865233436) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126021967331868874) (lf 1044940126843371540) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975676) (lf 6567806593440074252326) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51131384569869) (lf 13087752250) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091037) (lf 131953073193006) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 882803389875388466) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 7453331383668640809016) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 1138823) (lf 1138823)) (node (lf 270351) (lf 981890282822516800) (lf 270351) (lf 270351)) (node (lf 1153027620231151776) (lf 138550679928886) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257831) (lf 891820484734795844) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 3293523) (lf 10403029131) (lf 10403029131)) (node (lf 11745419399) (lf 83572547584016) (lf 11745419399) (lf 11745419399)) (node (lf 113813078204559) (lf 138552693194836) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952529) (lf 103363220307976) (lf 17248952529) (lf 17248952529))) (node (node (lf 936836693155217544) (lf 878297594512916496) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12550824083) (lf 123155503644696) (lf 12550824083) (lf 12550824083)) (node (lf 16443416787) (lf 765688908842614796) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710125199416) (lf 101165002326036) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330320810210796666888) (lf 113262784528428) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16711622809) (lf 1116988373152940076) (lf 16711622809) (lf 16711622809)) (node (lf 8389369941) (lf 12819152934) (lf 8389369941) (lf 8389369941)) (node (lf 2023615) (lf 9002902914162754109482) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 2483134469) (lf 2483134469)) (node (lf 1826971) (lf 16107462768) (lf 1826971) (lf 1826971)) (node (lf 1026937276495052932) (lf 8265006138411358617658) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712081641) (lf 945864779774967878) (lf 16712081641) (lf 16712081641))) (node (node (lf 80999653353768227677749252) (lf 3440993) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 105562780467216) (lf 1400875) (lf 1400875)) (node (lf 6510223377) (lf 9150666037728258162766) (lf 6510223377) (lf 6510223377)) (node (lf 16846315699) (lf 9002956938666584981512) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 1080953530431176720) (lf 14161436819) (lf 14161436819)) (node (lf 103366442500244) (lf 10469343260) (lf 103366442500244) (lf 103366442500244)) (node (lf 16577650839) (lf 1004417075508805644) (lf 16577650839) (lf 16577650839)) (node (lf 8389615707) (lf 12348489764) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416458905) (lf 13087653934) (lf 12416458905) (lf 12416458905)) (node (lf 7010609527555859234970) (lf 1116998268757737516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695200) (lf 1044928579018416170) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050865) (lf 111063291478076) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 4765048839) (lf 4765048839)) (node (lf 6510092321) (lf 981901280086278228) (lf 6510092321) (lf 6510092321)) (node (lf 6107553867) (lf 9150566947541339553850) (lf 6107553867) (lf 6107553867)) (node (lf 16980517093) (lf 115461539463250) (lf 16980517093) (lf 16980517093))) (node (node (lf 5301985295) (lf 3482023) (lf 5301985295) (lf 5301985295)) (node (lf 33538124898341) (lf 85772107743256) (lf 33538124898341) (lf 33538124898341)) (node (lf 63228026216531) (lf 107764958093380) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028053) (lf 7674611223571009454092) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86321931657349) (lf 963877532842246168) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957911) (lf 8264979100320919928860) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354475983000) (lf 801722103908155412) (lf 136354475983000) (lf 136354475983000)) (node (lf 14020102025499227619388) (lf 1044942872669356068) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12550627467) (lf 954870335600754742) (lf 12550627467) (lf 12550627467)) (node (lf 11658630518499585654812) (lf 1135043453861691436) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1876131) (lf 13959422032) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 127556905664586) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188963496839159814) (lf 3342661) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 417827) (lf 1135026965952036954) (lf 417827) (lf 417827)) (node (lf 5033730061) (lf 8855446067257749012544) (lf 5033730061) (lf 5033730061)) (node (lf 16175194287) (lf 7674512142180183867400) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035389073414974177288) (lf 3416479) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131403384971407) (lf 95667712540696) (lf 131403384971407) (lf 131403384971407)) (node (lf 8043744303020015894674) (lf 891787499385962504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 9002857861673805905932) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 981874339434151964) (lf 5838921751) (lf 5838921751)) (node (lf 1405189058732695606) (lf 8265096193911231774748) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956382669815962) (lf 105015306240036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 7748515307749944885286) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 963872585778118714) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 8855446057362144362542) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 936846585403932722) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 909828285973217336) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 1204363) (lf 1204363)) (node (lf 778267) (lf 1116999922857476160) (lf 778267) (lf 778267)) (node (lf 581699) (lf 9150539923744552026166) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 936856481008582724) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3424599) (lf 13624270987) (lf 13624270987)) (node (lf 100617059360903) (lf 9150287701274697891856) (lf 100617059360903) (lf 100617059360903)) (node (lf 8191291231262545068174) (lf 136353804124246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255348851) (lf 801715506637062152) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422724115) (lf 878304191582781456) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 7822347312344609701912) (lf 133603213598867) (lf 133603213598867)) (node (lf 14295802005) (lf 860288693293219852) (lf 14295802005) (lf 14295802005)) (node (lf 16712130745) (lf 114359142055956) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330428900450345582600) (lf 117660831105068) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 32439015923739) (lf 954863182198259756) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 12819185706) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 114361155321906) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3506479) (lf 4630814725) (lf 4630814725)) (node (lf 1826959) (lf 16644595832) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854511682) (lf 117660227125306) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255266859) (lf 1044943972181205062) (lf 8255266859) (lf 8255266859))) (node (node (lf 702640716170477700) (lf 3539297) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 58827831894059) (lf 117657408552976) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085573265) (lf 9298140915524447191126) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867123) (lf 81373255860236) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 46731190509587) (lf 1135014318145765392) (lf 46731190509587) (lf 46731190509587)) (node (lf 134153036562580) (lf 1116978477548273692) (lf 134153036562580) (lf 134153036562580)) (node (lf 16711868629) (lf 105012756447244) (lf 16711868629) (lf 16711868629)) (node (lf 16980599019) (lf 13556596772) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 981891932828155950) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 16107044908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101206689) (lf 12819333180) (lf 15101206689) (lf 15101206689)) (node (lf 17249018081) (lf 134153036005436) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 15100813469) (lf 1117009268907638868) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 113262583201856) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16913400042) (lf 134153237332060) (lf 16913400042) (lf 16913400042))) (node (node (lf 13892722831) (lf 3277173) (lf 13892722831) (lf 13892722831)) (node (lf 1351112876580225036) (lf 9297861658262689251352) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 102158438020455122562727954) (lf 860264503768612872) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461525) (lf 111060070252556) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295441557) (lf 1116999920173121560) (lf 14295441557) (lf 14295441557)) (node (lf 135801968418983) (lf 8265006121918684200988) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626206978131) (lf 891817739512496148) (lf 67626206978131) (lf 67626206978131)) (node (lf 14020102025498824769596) (lf 1098989367538040868) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1286173) (lf 1080963977066709046) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 102266258800686) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892515) (lf 778332) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 127557308317776) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9731907717) (lf 3293511) (lf 9731907717) (lf 9731907717)) (node (lf 1315075282931302404) (lf 1117015863829921888) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6241787917) (lf 116562057658446) (lf 6241787917) (lf 6241787917)) (node (lf 16040911023) (lf 765686706262540296) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 102264782405656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 945830694914506760) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1044912086343974924) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429659287) (lf 1116982328255512604) (lf 14429659287) (lf 14429659287)) (node (lf 16711622839) (lf 8265105201110486532124) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 108864469516324) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 97867943788586) (lf 974943) (lf 974943))) (node (node (lf 103914386186381) (lf 1008908582051905594) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564859) (lf 9150422830154240180278) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 1044940128856637490) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 936852082760745020) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155655) (lf 3490077) (lf 945863680062013508) (lf 155655)) (node (lf 720662262378037388) (lf 12885426211) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705601592) (lf 8855301946572114755638) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 945860937456959544) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3359055) (lf 2885787659) (lf 2885787659)) (node (lf 1368103) (lf 1117024662070427760) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 136353267253326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395039200723024) (lf 1098953083654012936) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 114909770817677) (lf 89619861889040) (lf 114909770817677) (lf 114909770817677)) (node (lf 11289668611578869858322) (lf 8043645190834743672856) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 46734814781461) (lf 1098983321566609416) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295481) (lf 936830091722522644) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429905047) (lf 107214597963820) (lf 14429905047) (lf 14429905047)) (node (lf 12953526425) (lf 8855446047466539712540) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605853) (lf 115461539381284) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 111062083518506) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1319063) (lf 14228676692) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 9298140897932261146678) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 107758515617860) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 15637880969) (lf 1008885487811002384) (lf 15637880969) (lf 15637880969)) (node (lf 6510223439) (lf 138553095848026) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 9002893888271801679880) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 927848735286345744) (lf 10403094675) (lf 10403094675)) (node (lf 12685041813) (lf 8043744270026546003992) (lf 12685041813) (lf 12685041813)) (node (lf 12618104422856248672278) (lf 891817738975625228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018089) (lf 7674692292762348781588) (lf 17249018089) (lf 17249018089))) (node (node (lf 10268893321) (lf 131952334995500) (lf 10268893321) (lf 10268893321)) (node (lf 103916399648939) (lf 12482723884) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 882810541734133802) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 114361557975096) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 4362346525) (lf 981897981551394894) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 138550948364346) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925291) (lf 111063492952138) (lf 1925291) (lf 1925291))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 129205167055019) (lf 138548129792016) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955422773392) (lf 9150666047623862812768) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936101522781798484) (lf 76971988254732) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046450943836164) (lf 864780748853870616) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 100066027552796) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950549) (lf 81370236092436) (lf 16711950549) (lf 16711950549)) (node (lf 16846250203) (lf 936849882931986468) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 864791194952532022) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 1135023662652096556) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 13289119814) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 13154091076) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 13356032135) (lf 13356032135)) (node (lf 15100813457) (lf 1080981571400237142) (lf 15100813457) (lf 15100813457)) (node (lf 981897982089117834) (lf 131954281152576) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 666607514057605128) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3449251) (lf 13892968591) (lf 13892968591)) (node (lf 61026049810447) (lf 10200907800) (lf 61026049810447) (lf 61026049810447)) (node (lf 133605361361107) (lf 860280996443275272) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147479) (lf 134149814779916) (lf 8121147479) (lf 8121147479))) (node (node (lf 7822122132367603810436) (lf 864780749122306076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651826838) (lf 117658213859356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 936830092729516052) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719037) (lf 127550328897572) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559197) (lf 9298023799943902789678) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 16375513183) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 7748479285549995622450) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 945866978596896842) (lf 1204357)) (node (lf 846764701413179532) (lf 927847087293972544) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 869299194305118368) (lf 123157516910646) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040927463) (lf 891817742196850748) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033385995) (lf 3162451) (lf 5033385995) (lf 5033385995)) (node (lf 10847144907794593103878) (lf 684626311150501904) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912858267791) (lf 123159530176596) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074449) (lf 765686709618032648) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936828446616682632) (lf 734172510832263184) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12550856883) (lf 116558433779736) (lf 12550856883) (lf 12550856883)) (node (lf 64327672045589) (lf 105012755988492) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 7748380189865518874644) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31337759301641) (lf 1335340) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622809) (lf 9298275991627431346204) (lf 16711622809) (lf 16711622809)) (node (lf 8389402717) (lf 127556167467044) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 6789203553321033809962) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483101701) (lf 3440941) (lf 2483101701) (lf 2483101701)) (node (lf 1269911) (lf 15033720928) (lf 1269911) (lf 1269911)) (node (lf 125358554259650) (lf 9298276005921082507318) (lf 125358554259650) (lf 125358554259650)) (node (lf 16712016103) (lf 909835989198389318) (lf 16712016103) (lf 16712016103))) (node (node (lf 3020038157) (lf 3318163) (lf 3020038157) (lf 3020038157)) (node (lf 127555698213000) (lf 100065222246416) (lf 127555698213000) (lf 127555698213000)) (node (lf 53331750412305) (lf 136355548954736) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 909801897694150664) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 981874338628845584) (lf 14161207443) (lf 14161207443)) (node (lf 16443220153) (lf 9150593950447406153752) (lf 16443220153) (lf 16443220153)) (node (lf 14430134423) (lf 1004413776973873164) (lf 14430134423) (lf 14430134423)) (node (lf 2056315) (lf 11408850980) (lf 2056315) (lf 2056315))) (node (node (lf 12416393365) (lf 878301994572759086) (lf 12416393365) (lf 12416393365)) (node (lf 102816351084699) (lf 954868679756480556) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 936842187357421610) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 134152767569976) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 1006706695) (lf 1006706695)) (node (lf 6509830169) (lf 1080977173353726030) (lf 6509830169) (lf 6509830169)) (node (lf 1035941177349128326) (lf 8043744288718243676218) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 114362027835472) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 3285391) (lf 5301739535) (lf 5301739535)) (node (lf 1053937981793255562) (lf 702645107706527768) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 1564767) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 6936723446222775697420) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537312403) (lf 927848735823216664) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 9150404801462079504412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354475983060) (lf 12819005460) (lf 136354475983060) (lf 136354475983060)) (node (lf 2072701) (lf 909834881834975268) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 12214362166) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311917) (lf 1117015860944044076) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925349) (lf 14966931530) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 114362765934666) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271621) (lf 3195205) (lf 13745036271621) (lf 13745036271621)) (node (lf 303139) (lf 1080983768276009050) (lf 303139) (lf 303139)) (node (lf 6241787979) (lf 9150539929242110165056) (lf 6241787979) (lf 6241787979)) (node (lf 16175194347) (lf 7231790284410349322248) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361882121) (lf 3219847) (lf 44531361882121) (lf 44531361882121)) (node (lf 11142328850567594819598) (lf 1116976278525018136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953375891) (lf 882810539452432392) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 7674692288364302270476) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 927848736091652124) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023607) (lf 136349911810076) (lf 66524816023607) (lf 66524816023607)) (node (lf 999919527894007962) (lf 1044916484390510612) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1056891) (lf 6789167522324991524902) (lf 1056891) (lf 1056891))) (node (node (lf 85835946946058649289785356) (lf 927843788759089210) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135012671898730652) (lf 136351119769646) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258181) (lf 891817741525762098) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 7748479288848530505784) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (node (lf 778273) (lf 1008911880586788928) (lf 778273) (lf 778273)) (node (lf 1153027620231119008) (lf 7822347328837284118582) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 909834889686761540) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3342675) (lf 11476770955) (lf 11476770955)) (node (lf 15503581351) (lf 9150269686876188377104) (lf 15503581351) (lf 15503581351)) (node (lf 131405532717199) (lf 119861129461846) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731804368) (lf 107761266884616) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1204243) (lf 819744752043212816) (lf 1204243) (lf 1204243)) (node (lf 16308986035) (lf 131951596797976) (lf 16308986035) (lf 16308986035)) (node (lf 14295916693) (lf 12818939916) (lf 14295916693) (lf 14295916693)) (node (lf 136905775554793) (lf 103364025614356) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345598996) (lf 116559171977260) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 837769590141796396) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 882796792805621798) (lf 6241820701) (lf 6241820701)) (node (lf 1958111) (lf 101167015591986) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 4630618117) (lf 4630618117)) (node (lf 1237135) (lf 16107044931) (lf 1237135) (lf 1237135)) (node (lf 1026937276495052932) (lf 8855301948771138011194) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117024664621465828) (lf 108864469696582) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 86321394720907) (lf 3473761) (lf 86321394720907) (lf 86321394720907)) (node (lf 32438747504683) (lf 9150449830861283524624) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965201) (lf 8265123246295321624660) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 1098953083654471688) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 1080971122617221136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134153036562610) (lf 954848888547016732) (lf 134153036562610) (lf 134153036562610)) (node (lf 118211661586583) (lf 945860934504169484) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 12616957988) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393353) (lf 927848737299611694) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029098) (lf 13825065004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 12819251250) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050849) (lf 114361826410556) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597689991) (lf 3473723) (lf 9597689991) (lf 9597689991)) (node (lf 10805813401) (lf 1008922875703066708) (lf 10805813401) (lf 10805813401)) (node (lf 7181295691) (lf 9150593969139103825978) (lf 7181295691) (lf 7181295691)) (node (lf 138554573144292) (lf 115455097012306) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 9731956875) (lf 3506545) (lf 9731956875) (lf 9731956875)) (node (lf 24741897609229) (lf 7822122132363240767512) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020456222141603906) (lf 108864469721158) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980582645) (lf 101164465455116) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537345173) (lf 981891931351760920) (lf 10537345173) (lf 10537345173)) (node (lf 101717107859607) (lf 9150422815860589019164) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354475966616) (lf 846758100181942292) (lf 136354475966616) (lf 136354475966616)) (node (lf 114852675792889672658288700) (lf 1098986069003108388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 14698111115) (lf 14698111115)) (node (lf 11658900734477227884572) (lf 7084369475098456277038) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925351) (lf 14094426194) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 134153975529546) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188963496839159812) (lf 3162439) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1368227) (lf 1080987066810892384) (lf 1368227) (lf 1368227)) (node (lf 6241738765) (lf 9150593972437638709312) (lf 6241738765) (lf 6241738765)) (node (lf 16040943823) (lf 7748299118475156291592) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389081661512728588) (lf 3506557) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 131403384938639) (lf 100065759117336) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 909832137216704520) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 882782498953134092) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893331) (lf 981891931620196380) (lf 10268893331) (lf 10268893331)) (node (lf 12953526455) (lf 9150539909450900865052) (lf 12953526455) (lf 12953526455)) (node (lf 53332555817045) (lf 101161445556260) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 9002893904764476096550) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663780156267462668) (lf 963877535123947578) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 102266795671606) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 945860937054306354) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 945857082992246840) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 1335435) (lf 1335435)) (node (lf 188431) (lf 1135012670153392192) (lf 188431) (lf 188431)) (node (lf 614467) (lf 9298113876334496874550) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 1004417079266902084) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3473751) (lf 11476885643) (lf 11476885643)) (node (lf 8486322024707295297670) (lf 819734300642869264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297806) (lf 138552827412566) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679251) (lf 9002812823478508863496) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 864780748316999696) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 8265096191712208519192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443416725) (lf 860290892316508172) (lf 16443416725) (lf 16443416725)) (node (lf 141303956283625) (lf 115458653700116) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84122774184073) (lf 119857706909740) (lf 84122774184073) (lf 84122774184073)) (node (lf 67623924949035) (lf 981884780365135916) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 11409285162) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 103366441533496) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9463472261) (lf 3522863) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140627507527822) (lf 16912769148) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512300269574) (lf 119859250413626) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181262891) (lf 1098987173548294214) (lf 7181262891) (lf 7181262891))) (node (node (lf 79174300680324) (lf 3162467) (lf 79174300680324) (lf 79174300680324)) (node (lf 90068884532267570048622626) (lf 119856431841296) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 132505178595473) (lf 9298167937122211463254) (lf 132505178595473) (lf 132505178595473)) (node (lf 66528306159701) (lf 7674512144379207122956) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46731190542357) (lf 89620398571544) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 1134992876326191132) (lf 1499191) (lf 1499191)) (node (lf 14430150809) (lf 76972190040076) (lf 14430150809) (lf 14430150809)) (node (lf 16980599003) (lf 13959299108) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 1008913530592428078) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 16643981356) (lf 1548349) (lf 1548349)) (node (lf 17248821409) (lf 12617244732) (lf 17248821409) (lf 17248821409)) (node (lf 17249018049) (lf 108864805060676) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 11208351879) (lf 11208351879)) (node (lf 10805780625) (lf 1135023667417153620) (lf 10805780625) (lf 10805780625)) (node (lf 129207314800843) (lf 116561118134336) (lf 129207314800843) (lf 129207314800843)) (node (lf 16913350884) (lf 5460866824533992112136) (lf 16913350884) (lf 16913350884))) (node (node (lf 11745222795) (lf 3309941) (lf 11745222795) (lf 11745222795)) (node (lf 1351112876580175884) (lf 783709901133545496) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 102158438020456222074355730) (lf 630578720997998600) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549861) (lf 114358605185036) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312389) (lf 1134996726496591896) (lf 10537312389) (lf 10537312389)) (node (lf 135801968320663) (lf 8855301932278463594524) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626072629275) (lf 891794096455729172) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599029) (lf 1044949469739221028) (lf 16980599029) (lf 16980599029))) (node (node (lf 15944730714125) (lf 1080971125167358006) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472891) (lf 7822257252446690033710) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990891) (lf 1826908) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 134154378182736) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10268778629) (lf 3342663) (lf 10268778629) (lf 10268778629)) (node (lf 1315106069726666786) (lf 1117015865977405536) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 6241689613) (lf 117661569302606) (lf 6241689613) (lf 6241689613)) (node (lf 16040714415) (lf 9127100424) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697059469) (lf 3408255) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071961176664227982) (lf 8043618169236979400728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 105012488011784) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 1098955282677727244) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 1134996726765027356) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 8265123215508996046876) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 108858027065380) (lf 6241869909) (lf 6241869909)) (node (lf 909407) (lf 101166478721066) (lf 909407) (lf 909407))) (node (node (lf 88521223348365) (lf 1008913531397734458) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 9297996782744185028662) (lf 1564855) (lf 1564855)) (node (lf 2007269) (lf 882806688410271800) (lf 2007269) (lf 2007269)) (node (lf 3375389) (lf 1044938474623041596) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 1098986069003305028) (lf 77978150488493595035746308)) (node (lf 846764701413228692) (lf 12886237248) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 96718788228421268288241696) (lf 113261912113206) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 105015709237304) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3408207) (lf 5033271307) (lf 5033271307)) (node (lf 30239724199943) (lf 1135039058432458864) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300615) (lf 138552290541646) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323209296) (lf 9002758780282980319240) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 114909770817673) (lf 1597475) (lf 114909770817673) (lf 114909770817673)) (node (lf 11289920815357227327522) (lf 8265006119719660945432) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327135158293) (lf 1098953083654496264) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122665) (lf 81370034765844) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7896026202252887867526) (lf 102265520603180) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711688377) (lf 9150593952646429409308) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 115455096930340) (lf 6510321749) (lf 6510321749)) (node (lf 2105567) (lf 114360618450986) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 1319055) (lf 14362894422) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 8855446061760190873654) (lf 1728707) (lf 1728707)) (node (lf 1621357445551800420) (lf 1044942878508122180) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1946263563) (lf 3473755) (lf 1946263563) (lf 1946263563)) (node (lf 12349390984) (lf 1116971880478507024) (lf 12349390984) (lf 12349390984)) (node (lf 7583965263) (lf 131956428636256) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 7453376393276635529224) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 954870333050617872) (lf 12013707411) (lf 12013707411)) (node (lf 16443220147) (lf 8265123213309972791320) (lf 16443220147) (lf 16443220147)) (node (lf 12618104422856248573974) (lf 891789698409218060) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018041) (lf 909808494763917332) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393367) (lf 136350381572140) (lf 12416393367) (lf 12416393367)) (node (lf 138001394393267) (lf 1008908577555300396) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 882798991828877354) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 115461069619256) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 13221666949) (lf 13221666949)) (node (lf 6509830173) (lf 1008919577168183374) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 8043735281518988918842) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 111057050501194) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973579) (lf 3211625) (lf 1140973579) (lf 1140973579)) (node (lf 129204361715851) (lf 9150566924451595370512) (lf 129204361715851) (lf 129204361715851)) (node (lf 1080987069898670224) (lf 9298276029010826690656) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13724936103172250566740) (lf 1044912086343516172) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981046451145187332) (lf 878307490654584856) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 65424633258023) (lf 7822239228152575868956) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101239449) (lf 747678908379611156) (lf 15101239449) (lf 15101239449)) (node (lf 16846250171) (lf 909830483788398628) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 878307492667850806) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 1008923970718318636) (lf 68723570860077) (lf 68723570860077)) (node (lf 942187) (lf 13288333382) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 127556503011396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15101075617) (lf 1135024766928781398) (lf 15101075617) (lf 15101075617)) (node (lf 1053955576127045770) (lf 136352327729216) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 6272559592575707807752) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11142112669538808283150) (lf 927825091356885016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120410819158163) (lf 12818907144) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 6936777489418304241676) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 10940022812) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 119857237147676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 105013293318164) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050813) (lf 134148203970596) (lf 17249050813) (lf 17249050813))) (node (node (lf 51129237020685) (lf 864793393975787578) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980123837) (lf 116559910174766) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 860290894866645042) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 846774592655032370) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 1098989367538188362) (lf 1335429)) (node (lf 270363) (lf 954868679756505152) (lf 270363) (lf 270363)) (node (lf 1153027620231151800) (lf 131953610063926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 103360469106748) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033517067) (lf 3195219) (lf 5033517067) (lf 5033517067)) (node (lf 10847144912192639614982) (lf 6715299469142098378768) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405666967695) (lf 131955623329876) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248952553) (lf 9002776794681489833992) (lf 17248952553) (lf 17248952553))) (node (node (lf 936836693155233932) (lf 878287698908119056) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12282388627) (lf 117657945423896) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 76972189581324) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466164280) (lf 9002758786880050085908) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31337759285257) (lf 1597484) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 864786790262095916) (lf 12953526425) (lf 12953526425)) (node (lf 6510321693) (lf 127550328922148) (lf 6510321693) (lf 6510321693)) (node (lf 2056383) (lf 7305793452179133595690) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 4630585349) (lf 4630585349)) (node (lf 1269903) (lf 15033983072) (lf 1269903) (lf 1269903)) (node (lf 116561454579844) (lf 105565599039546) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175145189) (lf 909835982755938374) (lf 16175145189) (lf 16175145189))) (node (node (lf 24740957888517) (lf 3375457) (lf 24740957888517) (lf 24740957888517)) (node (lf 127555698213000) (lf 9150404794865009737744) (lf 127555698213000) (lf 127555698213000)) (node (lf 62127843434513) (lf 138554572243056) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 9002920909869565952008) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 981891930814890000) (lf 12013756563) (lf 12013756563)) (node (lf 16443187349) (lf 9298275989428408090648) (lf 16443187349) (lf 16443187349)) (node (lf 16577650887) (lf 936853735249412108) (lf 16577650887) (lf 16577650887)) (node (lf 8389615731) (lf 936842186350477348) (lf 8389615731) (lf 8389615731))) (node (node (lf 101715631349897) (lf 878304193596047406) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260109995) (lf 1008911876090232876) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695248) (lf 945860936517435434) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8657838145) (lf 107764756545596) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 2617319431) (lf 2617319431)) (node (lf 4362346513) (lf 1135020368882270286) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 8265105217603160948794) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 114355585384528) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239499) (lf 3375473) (lf 3154239499) (lf 3154239499)) (node (lf 1053944578863022218) (lf 6862891440528599253016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 105015306608690) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549875) (lf 93467883945996) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108525670547) (lf 954870333587488792) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730988573316399126) (lf 9297978754052024352796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123159665344664) (lf 9932890132) (lf 123159665344664) (lf 123159665344664)) (node (lf 68727329235005) (lf 945863679390810148) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 13087719478) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 1135030259721961516) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 13959299135) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 115462277578826) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188959098322862084) (lf 3260741) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 319523) (lf 1080983770423492698) (lf 319523) (lf 319523)) (node (lf 5436432397) (lf 9298113881832055013440) (lf 5436432397) (lf 5436432397)) (node (lf 16175194343) (lf 7305577260705321746440) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3375485) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 96218744414351) (lf 1134990677302935576) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 882780300131205128) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 846753701934104588) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659603) (lf 954870333855924252) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136281) (lf 138548935098396) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331868826) (lf 1564708) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1056887) (lf 103365233573926) (lf 1056887) (lf 1056887))) (node (node (lf 85837127537679366701088780) (lf 927848738104918074) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 8265096203806836424750) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 909832140035276850) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 9002857885863061717048) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1335431) (lf 1335431)) (node (lf 221207) (lf 1080969474624847936) (lf 221207) (lf 221207)) (node (lf 1597507) (lf 8265096208204882935862) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 909834883244310596) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 12282290311) (lf 85771570872336) (lf 12282290311) (lf 12282290311)) (node (lf 131405532684431) (lf 123159664394326) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 114358336749576) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 878301992559493136) (lf 1543675923) (lf 1543675923)) (node (lf 16308920467) (lf 136349643374616) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319253) (lf 9396019212) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130805) (lf 107762072190996) (lf 16712130805) (lf 16712130805))) (node (node (lf 10330428896601853558792) (lf 116561319460908) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064487979) (lf 864791188308672556) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556701) (lf 936839988334166054) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 103366038880306) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3440943) (lf 2483200005) (lf 2483200005)) (node (lf 1564823) (lf 16107724912) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 9150449853951027707962) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 108858027245638) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 3490145) (lf 86321394720901) (lf 86321394720901)) (node (lf 25841543503883) (lf 113259361976336) (lf 25841543503883) (lf 25841543503883)) (node (lf 62128917192721) (lf 9298276022413756923988) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 9003056017858387312648) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 1116982327450206224) (lf 1220629) (lf 1220629)) (node (lf 134152768077972) (lf 981870486713892892) (lf 134152768077972) (lf 134152768077972)) (node (lf 9076798001593970114710) (lf 945832893937762316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 13153894436) (lf 8255135803) (lf 8255135803))) (node (node (lf 6789122479188201341064) (lf 954870335063883822) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227824150620029082) (lf 14227767340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450596896) (lf 12819300408) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050817) (lf 12617220156) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 10134560903) (lf 10134560903)) (node (lf 10805813393) (lf 1008922877850550356) (lf 10805813393) (lf 10805813393)) (node (lf 5302214667) (lf 9298167921729048674362) (lf 5302214667) (lf 5302214667)) (node (lf 138554573144292) (lf 1098993770618060882) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 9731956871) (lf 3539313) (lf 9731956871) (lf 9731956871)) (node (lf 33538124898317) (lf 8264843990133075312664) (lf 33538124898317) (lf 33538124898317)) (node (lf 102157552558725185994768402) (lf 115461539487826) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114405) (lf 103363488743436) (lf 16712114405) (lf 16712114405))) (node (node (lf 117108525703317) (lf 1080953530968047640) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669479) (lf 105563585773596) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 882810540257738772) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227422780) (lf 111056849027108) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14698373275) (lf 1008906383028650038) (lf 14698373275) (lf 14698373275)) (node (lf 11658900736126696652828) (lf 100067235512366) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1990887) (lf 14093639762) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 115462680232016) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9731907719) (lf 3211591) (lf 9731907719) (lf 9731907719)) (node (lf 1400995) (lf 1080987063388209219) (lf 1400995) (lf 1400995)) (node (lf 6241787973) (lf 9298167925027583557696) (lf 6241787973) (lf 6241787973)) (node (lf 16040943791) (lf 666607517815701512) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512728584) (lf 3539325) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 855780147877691534) (lf 8043600154838469885976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 909801897895477256) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 909804096717406220) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 1008895937198424092) (lf 10268893319) (lf 10268893319)) (node (lf 1515703) (lf 9298113862040845713436) (lf 1515703) (lf 1515703)) (node (lf 6510321755) (lf 107764957872164) (lf 6510321755) (lf 6510321755)) (node (lf 1007727) (lf 7674737338654227218470) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736230924) (lf 981886984287633466) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 7822257256844736544822) (lf 516143) (lf 516143)) (node (lf 1908965) (lf 105015306584114) (lf 1908965) (lf 1908965)) (node (lf 3408153) (lf 882808887232200764) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 778263) (lf 13825761358) (lf 778263) (lf 778263)) (node (lf 680003) (lf 8043744286519220420662) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 945863686705791044) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624369291) (lf 3490135) (lf 13624369291) (lf 13624369291)) (node (lf 12416508041) (lf 864770297587662864) (lf 12416508041) (lf 12416508041)) (node (lf 8781650092566125265038) (lf 123159932829786) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 846751502910849032) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422740499) (lf 10939924496) (lf 3422740499) (lf 3422740499)) (node (lf 12685090995) (lf 8855392002071987912728) (lf 12685090995) (lf 12685090995)) (node (lf 134704470204565) (lf 846753702135431180) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249018101) (lf 9932865556) (lf 17249018101) (lf 17249018101))) (node (node (lf 101715094462613) (lf 119859854393388) (lf 101715094462613) (lf 101715094462613)) (node (lf 94902964506261946789871642) (lf 1008906378532012076) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 801734198536060970) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 107764488110136) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 10000343173) (lf 10000343173)) (node (lf 1318945) (lf 16913031292) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 123157785346106) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1958123) (lf 936859779543466058) (lf 1958123) (lf 1958123))) (node (node (lf 85771571798154) (lf 3195235) (lf 85771571798154) (lf 85771571798154)) (node (lf 90068884478223274941366282) (lf 123154966773776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353681) (lf 9150666042126304673878) (lf 132506252353681) (lf 132506252353681)) (node (lf 68727597867093) (lf 666609716838957068) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182728842672787832836) (lf 819744752580083736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772796967) (lf 95667980976156) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950551) (lf 1044940126306500620) (lf 16711950551) (lf 16711950551)) (node (lf 16980598971) (lf 753700) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644179) (lf 1135014320159031342) (lf 3959644179) (lf 3959644179)) (node (lf 35738222026797) (lf 16912449580) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564843680) (lf 13154902084) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17248952545) (lf 111063828348996) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 13355835527) (lf 13355835527)) (node (lf 12953329817) (lf 981902379597906006) (lf 12953329817) (lf 12953329817)) (node (lf 120410416439435) (lf 117660629778496) (lf 120410416439435) (lf 120410416439435)) (node (lf 16913400036) (lf 630578717038575624) (lf 16913400036) (lf 16913400036))) (node (node (lf 13892706443) (lf 3342709) (lf 13892706443) (lf 13892706443)) (node (lf 1433647) (lf 819738698689380376) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 860268901815189512) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549845) (lf 115458116829196) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108525670533) (lf 89620667007004) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 9150449837458353291292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 909832138022010900) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 1098992666072973348) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537051025429) (lf 1116992774085738550) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107357) (lf 105564793733166) (lf 12685107357) (lf 12685107357)) (node (lf 1925315) (lf 15570821224) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 14093615186) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10268844169) (lf 3162443) (lf 10268844169) (lf 10268844169)) (node (lf 10773348923200854310916) (lf 1135030262339436640) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 119860592590926) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 909801896485879816) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697059465) (lf 3441023) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781505959233624260750) (lf 9150422813661565763608) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 74773166784520) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 9003056020057410568204) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 14429642899) (lf 14429642899)) (node (lf 12416639129) (lf 8855419025868775440412) (lf 12416639129) (lf 12416639129)) (node (lf 68725718605909) (lf 111063492804644) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 103365502009386) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914654638221) (lf 1080966176089964602) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564847) (lf 105565330604086) (lf 1564847) (lf 1564847)) (node (lf 1876165) (lf 891813887665029176) (lf 1876165) (lf 1876165)) (node (lf 3391773) (lf 1098981670956793916) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p31507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118e2128462893716ac24d44998b56126224fc5ab093d0d861fe836086cb0ff41b2436787fa0d9a278c42709e10eee1fd83ba876b0fec1da43b387f60eca14ec27505390b3e13b82ce89f3109c27c44f3884e13ca227c423089d14de2d4853686bf0ff41af436387fa0d8a18ec27906390b4613b82d0889b108c226444988461122225c4230895119e212846688d3109423444f7884e13da207c3f9081d10461fc8410881b0fe420645738b4e15ca2b7c5a70add15b62d3856c8ae3169c2b85021884a40822dfc5a50b7d439613b90e4a1830964860507387fa41ca89bc0452081147e023851ea26b19cc34a5133832a44c645987f991ca1fe2405c80b044144be01c842aa25b212444fc8b9113d211e4728846a257017411e512984ba0442787c6c3085621c446e4f0b9e163c3a893c259082544963f888dca247186c309872aa243194432985e6a23f075482d511d84f21cfc39c831ca237038406e80248857106421551198b3a1ebc2d94f739e3e3edc0f28ee09e1b1cf43b544f5884e13d2785cf0b1e1a143c7b94f0b8a0e140c78551178796162c87b511587fe036482f5113848a0f04888c1bb03e1443e0ea80d5047944363d385a12212133c45188a511f623cc45788990b660844292510b8f4e162c7308247117607c4403c869100d43de12990f6a213071439b84cf0abd441e12e81b69ef31cfc1da45b78b3a16da219c04108653dd6337866d0bcd3a7e1fe817906bd39ae45988e391ca238a730c59d048e162c2d94e5d9cc239ac0f481eb1cb939ae73b81e51cc539867358e6103ce3a7a27ac6b509e92ea65d48b5f16aa0efc59d4f0f9e1e3de42828f74a20b3f2479085051fc113d609984f4a1ef16743d785b3212610225d4d0f717660f045d443b787f60eda881c223045a06da880d0f904aa08b410350ff825213da87ec31d004a0b0c0e983b8a1f7186c30b8798861309cc18450f984aa06da87bc3c5079630da87ac427025213d2879c73f076d43c63db8410a1df109c27a48c991921f6645687d8a1db108c308844c90ff0fe412f83e7082120ce43f8832a1d7032c17643b987f60ee2874c3fb0e7e0ee2873c1cb0411439632780a1059d0bf61ff82fca1c70fe412c840ca1c317b431450df85f2437633d86770bcd436e1388085058110563e18414a1b317b421550d788f611e423790029d233a440768ed4a1ab09c404782c090e322b443850d3823a00dc28382830fde050a3f8c8ad0fe1434643987f390b61fca867c5d50bae1d2a866c5cd0b9e1d2a865c5f70c26429a24ec5a50976036c24e50c987f21f0c1338410a18f1f0c1338412a18b199c1fb80cb05d5430e06c810ea1830fa485fc7b7082542f63338684a1771e8c20350b984c6104a41fd0a70f621e62061c2650185044e475883e821b044c113810ca16f036c08550b58bce1b2432a434b87ea0d2a859c7d510d942461f89090a16316a432f8025038e08f2857c8fb106542b61148239021542ae2ce85b503de42a645887ff91e61ffa853c73b0e72179a852c2630187036408840bf817e002c06150a3812e119a850c3f90829427e10c80f4a13b06f42b050558b56039482a509b812e11a284cc74109ca15ba84bc5f70c86196284ac59d04a642442da909390ca22de45c88b6a123094c205508f8086048c012508d8e6e07141d0508b87f61d1c3368798a113169c1fd87490f3110c60238430a10f1b4c3b5508584ce1052106c0d904c60422105c20b04460832841c50f02360512840c5ef050141fe3058053088141f603788ed902e1f5647687d4a0f709b440a8280a0f31f1c43550778ba2172c226507583fe040405c47cd8f9a236c36250738dfa06141b150718d021312837c1a9033a08f2836c68f0d121e62835c507023a0512141c5f3050541a612382210b66202447d88aea0cf05143f7c8190e3b23343f747158e2a1c743cc506583321c44831c7fb1172239a830c227044a0bf43c88364a0bf19cc17e505d908a23ec470505b8e7a15ba82cc63520971c643928798a08f109432780a108cd04963a383b482470494091823c903f411c40f5043805a00ac780904b2085415e5b08b3f20ab19f424e42fb87fe0bea829c5ab0cfa1282828c17906f206da827c5ab09394136412887b915a21ea825c027108121fe47d88ce90eb23ac43f47c78f8e21d2824c875208f23ac462451f8842147a413c8eb104d220643b8880a08b05ec11e48918f9a2242463c605087d1f2e3e588c690ef1f2c43b48418842146c2174821904223b44205043805e00b479b451f8c02147a820c4210bf610c228fc51f08650bde1ff82f6a07f146c81ec421086540ee475881ea07310842185037916a1f9646987e4a06b095c05b82048cbf05fc0c180248cb7197c2e6865aa06706040be8024a063169c06d80d7004a139c2b7856d0c96119a0bac17702ea0092209c3f9082540be39e81cd0add40b606580f6a05717dc34a440987e21022814c66709621eac2cf82510b6a1f4645a87d111a21a12813c07700f60092812c0a901dd408e112822d041140860e481cd08d1407e113822f041109fe136827ea03b1e243c081cb076d406e80b9019994e12cc56050178962129c640501580ba018411e4435808a10d272fce5f202a00a40168eb8a02b397c73280331cb9397e0158031006e397a809c253080d) (ReplayFast.packedGroup 6 0x458e1299162a43b2294458521b881207cc90cc80510c9485e06680f4a37b46f421552158cca033486c52138f6a460214dc29b0632009285cc7c1217148460e381c9204d483e05b90b0a41b071c0e48024a417073c11e520982d6066285fc263217d481e0e68208a40b1f944074887914a221a901c8cf0d0948060e590e8a3ff1e8c1e68152a3fb3b8476c84711db547ee4428482a3f30ad47bf51f78dea1e628fac45323e719ac24151f18e860edc357c6af0f3147be12c84138f82104a8f6c66b05d547ae31491e98f96205a8f3d1e708fa11d47df51e79f8a11cc7e851e58e8e0ee28f1c7c5102a09fa8f0c0cb0cce43628efc1bb078207ca8eec3cf0f4610228d5c24323b20f248d551db819603d28ecc5910f4216d28ebc1bb0e6a0e8a8eac7bf0b7d474e32282caa0bf19cc06c869520be04428e8c601207941162d49044a39f1e8c8e551cd8f821a528e5c4090eae472646d885e82a7093c05691a08293054c0a48024a0bf0a8c82f51c7856a0e8a898c5b7226206628ddc0a923754716022842ea33b1eb48ce51c385ee0bf433b82cea38308648d051bf837607cc3ff88b10b6146f640e8872a377032c15a80f5218a46e685787dea36f01fc12e91a9236b08d40db51b38e6e114c2b051b1880e46be8a88198890b034c24251ad8e9215ca1c7c25f071e42828d5c1bb0b22091c45887ff015607ca8d4c07f04ba04228d3c17906c5469606591a0a347010c05d51a1881245b407a519f8cce46768ba919b91ae1a128ccc8010ff206528cbc8a30ff946563ab88f7900e23da8c9c1c50e6e0e8a8c8c80301e9463e0e28560a31b05e41b2518b859a0eea8c4c7a10b1a45168a285b4a13f427c0f951878bfe10b28c2d16d0811460e0b68198a303096c2df517f839a15c28bec61d089d042e117810aa2a7454c342517b8e6a41d433382b5229f233c857884f229e0baa8bcc1d70e9215c28bbc13d03e145d6122916ea2e745a48b8c865116e16da8b7c7ad081145b63f38864a2d7036417d51698f5e10228b3d0a903e5459606c914aa2c71ebc2049161a12616d28afc1bb03e545767e284791dc1456e01e9159812e03028abc1f3215216d28aac76d0811235e43388d68fef1ffc3fb5153a29a16da8a8c7fb10c9453e10c83a2a29b22dc46a514b8ce60bea8a4c67d05f5451e33582ec912317ec21648038fca200a437c89110dd45163ab914391b622c28a0c8db0ead443e1fc8414a21b2194884c8b7223143f612c90a0a1d7015402b823c9023001c40850df8442230a86cc0f50d0a1fa446b50d38ce2127a787c5f11e1d23c639988f0a19719c434a50bb9e6e17c47a150b58f42164489f50ab8a063c5a84ec67305f1425613c90fca063035481850878bfa42d2834c59d20d140a62bb9028a10b1b94886508387fe437a840c247215516ce3d385b2a0eb1e7c85e506187e24252812c2432049404e2d3910e9207167c8844901805e436247fc3f721d523f613a90ca91f70fc485d48f384da434a478c59f213923ae114906091cb1efc84248c78836231a141c0370505234e1369080917300f483a48ad8072420a454c7b1210d0c16139830484f709b413d440b87e2102a175c3f705d50af613882bc858309c416042bf84e20afa22dc41d08b516d62ce85b48877106c21d4441883611021a6c3f506990a3e137828e851709bc145428d84de0a32176c3f705d90b9e1fb82e6869f0fd41a742e987ee0ba2140c26d050109f6136827c861709cc185430784e60c1a434c3f12025101e1f88406880b0fc4202440387e2100a26cc41f09b110f620d843c887f106c21f44438836110a26ac41f09a9137620f84dc89af107c26b45618b3e1582241c5a309052036434880c90cf21a4433484b90d2212a41ec86910791fa643487e8844322e4110480591722012445c8b91115216e45c88a88fcf22e43f347fb91721fea40ec85b10391f6e42d87da9087216c4214007915a001a3eec8ad0fb9224e456889291a3234c468488991a6222241cc8d3107120be469882e9137239444d48db91e623c2452c8f3114921464798850905723cc41548bf91f622fa3e7c8fb0f9d228e47d88a2912f23ec44b488591f62212427c8fb109d211647d8844919b233446d4859919a2162426c8cd109922f647588bc8f8b23ac3e2488d91d622323bfc9030efd23e647e877e918724043bf48c191fe1dfa45fc8f90efd172645f85c8917b22f42e4481391861722408c8c10b9108864088220901f203c110480d90260882404c80d04411f3e4048220800f1f3c00347c98f92001a3e2c7c5000d0e7e1f9839e87430fcc1d043a387e60e8a2afc59f0abd14962d085248a4f168429344858b46121226dc41f09b544fe2ce85b28b5f16742d745b18b3a16c288fc5a7223d446612991189ef30fec7bc4433884210ca82dc5a720b543c61fc90f0882b099c20a4435884210d2879c3fb21e543fe21390fe90ff0e1443f50918f5e424286ac63d21a944f613190c2a137109484d507780b641da846c3f32119428e21290a2a0ff106c83f4431884210c284cc5a72131417e1ff905ea277011481c503f8bf640fa092c3fb02492106023884085f30ffc17c42ff87fe0bfa250c5ab09410b2613b82c8859b09dc16642cb84ee0b2a89cc425086915ae2d3856a885f1084217442d884210b2232c42508c9)) (q (ReplayFast.packedGroup 6 0x1aa437052c187f60ff495fc1330d6a0c7295ec6430ca94aee2fd9166a5731d341f652a98bf610d281fc047207d20f641e877ea54312f4088529d87f60ffc9434ba197660dac5d0529987f60ffc8e95287812a0b2292dc1430fde234a928c60500a21102923c037028648fe3f78280a47b181487050f58a5243d290bc52923e7184422751a18d46048426c44338c021464219519584fe4626361916d919a20628b3c0412071451635490fea1a712f4869514387e61cd445f513d908a2172847c24f2341331e2eb844d198d415e13b827505f1331e277853699871f041c74cb7899e114c2be900c8d5f1acc3574c598e6a1d5a62ac03704f53146055824303e530b6300913a984b1efc13284bf0b7d308e06991f297fb1b940b6852697f7097c2064bf980e223b41404b8d83ae1d242b74b878f42450a5c0c0d501ae00925aad16d08152d3e1339246969315dc22984a520152d0e12884ad242d2cbe375817306991e6e131879a96530f4415a91d6841b098c06c820d25392c062c881f2959705b437285248f0f16643c34a8b86021ae419c479b870e1ef4850478787924652385c5b7256e212c45d4415a06600941878362869f025413b908e858f1b9c1b7870a841b098c1c190a1081a0fe410687c101b21e1417e829507b20b1c3c38781012a0b3c2e6905905610b1e131838321421e0406c878505fa0a4c106803d081a0f641fc8787012a0b3c2ef8277204e4ab49548103249648fc03f828507ca0ef43e087bd0f361054052929505be0d3c1638acb25310d3e03f806921ca0acc5458c3f19561cd45b491d710a6213c3fc88ef069e1d5a545ca8b1602415c2558b6a9603091c57e8ca50b2244fc45788b1109e236c6284afd848e06f42bd8adba2ce44fa545cadb049a2c9c2db88af1162213c3ff88db15fa2c046128a8b17f92c062c891d703e606f45fc4afd969e2d249438b4a95b72b6c56982470b22476445788b1109e1ffc8eb81f3037a2bf256dcb2915b62c04545c2472479083694a80d904c60fe489e820d094601a494e8383247e46a48508415081a1e6c3c087850f0e1ef41de83e507b20bf414282c7151632ac58c8b2718252a2e2518a8b16d246a403484a3165e1cd456984a3049a4622597cb43164e2b3a545d1a900d22a2c61f8bf515f62c9e1b792a0951746a4159873523ae214c42787f911de1d5c2c8834f80d216141a78b27184609041b79208869f439403d807704ee4aa42b88427255a027481342c785660b1c62a8cc7170e1cd48eb884f11de496a163c2c715fe2b645978735048e16448a242c7a1ca01ec03b82b304ee01a4126834f171a30b462c8a8b02d606ec2db88b3115e1fe44278193074604f46618cb72552494427382c7204d0d3e126834f16aa1cd42db9145115e15e44278b81074606e42b8434f849a16448ec88b3115e22c43fc8847109e236c8eb8bfb0eb605ac0c991450d7204dc3ba833706020d3a95bc36f179305ac373834c967b4adc5e4857b16794ade2bc8591166d4aa687282770ae602740e882cf0bbe0092628d2b7188231449548b6aa56f4a1c3ab873518794ad60c28536a5671ccc8a252b1849a0662957c6e50e194a860b592a0a55b04c4096823ca557137c2a94b838b1a163c2bb8b82a55306ec1d15251a1ca0b3c00d809d202649442b952a78a5a1482952c16104054a8e10490e703920b3a950c7a7226309348984c518e6a1ccc628529f8706428294cc0d904c64a6494ec2fb25370e0c3c290a0a5334a5466383d918aa1cd41f28b8703760ef4159809507464a644278cc511de1e7c92dd25b0ead4a6685c83d9252f1914167529587ce42fa949c00900260302948c1cb07be080a947c7a30e6616048e5528d87f6072c11e528b83960ee2661c7370e6a330a944c7810e861d1c81585e6a50f1eac39985790ead45a6129885d22d14a1633e80e5093d4a0e16a8d6ea5033cd476b82d51efd49fe1df927d856a464a93cc3a324f2102293dc2b5077e1cdc0e29169074649e6428885ea4ef025493ac645059920a633383bf056a0b6c414882f215e218c175821322dd49ce2588caca4e31294642520187c64802937c25322d149b642783a2a4d70ad41df82db105220bc857886305d61dc42044cb3894a12cc55b4acb896212946594ac9a4d62b242588acaa4d712cc25a8cc4a4d342bc42e840aa47b06ec39b857b074648f40f951e181564782901c8bf2405427e12187e7100a427a90ac7ab04a24852902d20501e9499e01e80b8a4cb013c147524f8cfa493a931c2f7046a0d9a930c64d059d497e26285bea4bb1ccc3ab5199a33207da92dc58d0b322e1a92cc03f010105f60be835ea4af16241269143a27e450c3aa525589f214828a2c7a12289494e21384250ad9494626f8186a49f039417e523b856a431491d83a2a49b072c103524ba0aa43948a447f78fee07b2924c06901ed491e3e185bea48b1e043c292438ae24906117904ea47f0df485087830f0a48ca91ec80510ad48ee4288834a32b06ec39a919503e548e63fc88089023013c3038810a46f23dc3aa5235845e15c2918c29105f20bdc3c89230a4670a4417e9231846a0d928a4c0e5229148be034922d850a1884157522b84b64752914d1af081547c61fd91f0a44f00fc8758024a44b450c89f5223845e0442910c041085d487e3fc88610815) (ReplayFast.packedGroup 6 0x37b601d82809b53006c00680bc9b27004c05e4d8d807a4b3a6c4c00d003602ea6bbcd771a9a36fc9608de90a0a3752678c11519e1361600d80c0909717dc4254d779aee36fa6bdcd0511bd35de19492c11bd2378c2818dd49ae7140c3614d5b807634fe8de88d299c3211c3f14cdb80de232431348798c0a189a439c05924791f5e35490ee87a717e428c903c823f047483586c50b0a136a025cd9319b6047c151887910e61f5c6df804b007600bc670404b9ade17d41fe83ff0c260a7400a8013009600241518281103620643ec887110b2339c6f1832900e201bc2158db5031203a427d816506621c846dd8d3f07a6350e1b58371182134fe16c80bd1a2933f610080c087af2ffc1b78c6687a7076c27d83d307ae0e5c3a685931b6217e41fe83ff0c260a7400983fb05a2177439086e08faf21e43eb8dbe99e3047469f47d785464b643eb8d4d007617d4140881b10e210ac2858cf1031e33f269fc3fb07fa4b0418e86ab1cad33c601d85f50502206c3ec850b1c6a38b467e47d785464b646bd8ce11a8600bc0c78e2d0fae1c7467881430a163622678c11b023a35cc9608d8490e736fc15188730a123762439c5f119e200bc2158873103a0a046b74cf18be237a46704ced8c8633562fb86910cb12276017842b216601ba43cc2a11b6d212e34886348f9b144c87746bd8f9a21e2331c36f06e22e5a31dc3fb07fa0ffc16592d5059111563ec8e2c823f336c08f84550bde17b46bb44559c4e17d46c6411f823e377a13ec8471011047e6c98d6f0f121e4c08f870107161cac2fe86d508aa09f2312c0590539115601d82811ad6205c3e5845500d20ac222ad2d907fa0ffc69f8cf10c4a0164340829d0883175432a416f87161caa08fcd931ade09b40b78e11083200ec14088151036205c3e381130fb221c43e58ced1202143c28485031c2a38f487086270e061c1c35e88bd0cc6047c0288e2d087e110403784a708aa03345658483060f222444e411f86d2364c96c83ef19aa4a646ad8da906420cac31d8ded1c1a1dfc1cb884b06160c1c08f834c9c7b4b643028dc49c2b4b6470a86051c69385687087091c0d33b66b7803b0502205c3e583fd07fe34fc6738059053a172c2ea8ced0c4d384666d8dbe99db1a0432c416f9ade05bc27d8ced1bd300ec6b14d05903a0a02676ccdb1c5617f436f827d9b264b6466d8e110c0a09f440b87cb0c4e2bc6340865a84fb0ff41ff8281005a41c4676416f99b635bc0b788cb103a0a0413e803b006e38ac6ab9299066236941698e0882df364c66d92d902de384430286271b26336c6b78e2b0bfa1a0422b86cf0ed2382432c92d91c22106c136878f07f608c41fe83ff0baa190c322829d1c2a15c46d2804b002a016404782d309ee0c74676827d1c3e37a4016881511cf04843e244578bfa1b842ee865482df364c6b792d900760a0440d881910e22164215816f1c7a4a646d484571ab60ca41988ded1c1a38d41cb82d30b2a164c1ea44578a1638d20b7cd931ade00ec140881b10e210ac40a87c7083209b43028d6b0c4e2bc4282850b1a0a0da414f816f00a233f20b7c7a5087e110433284a70dca4abc473889f1116149410e816f0906115c0034d058d024b946c94af19b2635bc6b5860500760a0440d87d9102a1f1c5788d4d25ce0a7c1978d04a5cf1a04972c3fd07fe0ac402c829d25c7172c970c5d50cb14b7e093831ca5b7040c91ec03f03560202578c7a500a238b4037843f0882062412484af0cca42f491e837115e148f60b692af23d7418c0ca50bda17a20cc47f50ad8c86428a838c059053a38e62ea865c9ad700ec6b582809c5b01440384bf9806e063c5fc4dab8d5204a428b90ee9aff47a43124d6b902e1f2c91e4d63a37a0a0269fd2d907fa0ffc3018605053a01646784d298c9e02841684d25805a234a66dc5ff19b534368f4862699eb002481c4ceb8baa119a66dcd93215a10b466d903899cb17bc8f588d299bf17cc1404a9187424352547ca8f06da2a4266dc4fb25b20fec1fe83ff0012002c0068027008e0104022829d0baa175c301861305a20c7466d8cdf1c7236a46ad8d7b1bda17bc16a811b04fe206c3f8814503ce38d266fc3fb07fe0b446728d6b1ac6337c6a18d490bde014416a827f102a206c40b87c70fb21f2c21f806f0c4e11fc074907099cb0fec1fe831d07fe0b4427d8cf519c2339467582d5023609ec40d87f1028a079c67e4cf587f60ff418e83ff05a24b6c2348cf508ea021c6c4826d00a2106c1fd83fd063a35fc3e387c50882047408d852309f237d2053c81510361f143f880a70289336e1fd83ff05a234fc6928cdb1a1a34a4028846711a611fc40a87c7118d224e449881a9aff1f4c40a806f015a315267acd5f1c5a36ac67a8d7f1bde106c13882d5010a014408d92dd18a934a669f8d091a4a34646948cdb1a1a344420d82730236014404788d325bb001c40d50ad894608e43cb92d9093e1e2411490390082011485685bf196732cc64084a9157d4b6e3c782310a2215ba96cc3fd07fe4b5e30e80650539496e01b818f24b54b562ea92d380260a72968c64321354b3e04092cd802602ea965c1550aa94b261c582a88877181421d52c78a524b1602d844ea57318042164bd58ed20fb2424c1db25711fee42487fb03292bc61fe83ff07f22f541b78af0a587))) (q (q (ReplayFast.packedGroup 6 0xe44850427f84ea0aa20f0c06522f907762ce85890d7e16cc735870c82e30f84879410b8446042a053d18702e2029c0ee8041008e399408e869d09f6009c005827f1cfe11a42ab84db112a1fcc0f0427f80820a1a0f0d06b03ce3a0a0eec1710d3a461c27d802704da17cc13f82bf1a3a0784180852705aa0a0c40a881b1032209c44687f1119a136c83586c50d8607740f3879d0e661d5c47a88ef10b6213c54885608a4f0784013827f02e2461c27d82bf014e1a742ff80450082011c00586090a4e1fc48358e8d059e0e9472e45278be6237429341e1804e09fc0b885f3230e13ec15f80a70d3a17fc020800b03c20b542e386098be61a740f381450cba1fc43a688dd0d89171e27d8e9b1d1a0b3c1ca830b02262364293c6c50e9a19720f0c0270be613ec68e826d0d3a010414188f3102a206c40c903b022622343f888cd09b6136483586c50d86167c0b681e103ba079c399879d0dca3a6c185830907e60dbc0cc87f5108a213c44b87cf117e2cbc8eb852705c2182421cc05305190afe02080471cd109fe0238041023a39a2053c041008e190c053811d1ce211d473b40a7a30e05c4321869d09f6010402380270012029c7328e7104da17cc04382bf102a09fa15fc5d50c6e107c44688bd0f8a136429184391b5d09fe13f82d50c8a399a053c171230e1a8415f85f30082171c31b869d09f6009c20f88951026136442c8439014e0a0242cc0090baa148c227864300823a9c23a8ea88d43009c15f85f31a090afe0208643057d171e13682710c8a39ea15fce7f050f11d47414171808237bc7578e8504da011c73c811d1a06341c8c384fb0bfe009c007800b0842107c266864308d2155c42c8827111a136c14384d70b8e170c34b8e9d1a3a179c7508d771ace3a3c04290db057e1f140688de702e23adc69a881b0fe205140f081dd0442215c3504859a30e01040238e79023a009c3f584fb10b137be02084751d691a8635086a30741379e30986111d0e014c7554d6785aa3a3c3228d669a3b0b6468e4db1874a43926d7c44f1cdd35de3228b8d059d359e1d282ce9abf07948354d5b8e7a15aa6abc6450cb9354632286589a931be42f34d358bde09fa68ec1e520ce09fa68dc64308cd346632784689a130e2c2aa40b380d602ca0d9c1b3034e08f2676c5550de2153a5ecc7b10aa92e763028051087d18a6302862890b305140f38eb49093027c05083b887ab1bf495a42c18b9a172c243844d0026119a145c1210616216413f408b9ade33c404584fb1b7e00ec2fa828b06720b0468c8d091a3a0f5408d827f10361fc46ab8144858336ec01d85f51c56206c3f88815104e20741608849253a3524169839721aa357c3c782310a2615bc96848498dbe044c20c84fb07fe0fe408d814503d2144c72986a306160c241cb83c9078236c40418be4858317d401d8d511bce38ac40d87f1173a07a46fb428b9b7e022c6b78cf110920cdc2fa803b17b20a2c6b384710582357a145c03b060a206c3f8929d07f60fe41458b9d03b635da5cec4fb028a04742898df4860b17d46f6428b823600ec27d804b102a206c089888d0fe20514182833f05160c22182c4fb0a2638147038583050d0a2e351811b00960a2c182878f04620ff4289856f1ca636bc2c182b517392f660258d191a12346c08d833f0502205408983090d46144c69a48499ade36fc04584fb19e235344248df717b237ec23b84711be233b46f74849865a21246f14d3f880e2bfc386484982361a7c424408b811636fa690c5f30d3e0a04184885982262052145c859102a0a042e185c1061220841454859a076044c7044849806e17cc42482808117022c6b78cf110b23452688d1dd18971f3c42e485990b235342858dd897ef091490d485990b2312a424c3fb07f2206c40c87f1119a051442486c490b336d42fa803b1a7e35341de8bf710b2378a5fbc5f50076012c140869f0236205440d881902261fc44668309061622b40a186c50d860cfc1a3839b048216643ce81f30e22238c4004bd98bea356a42cc859009634445ec833f065a11c47034bd987f60ff41ff8bf717b20ad45cd4d1188e237da618c81d04fd21661608def1abe046c2fa803b07f60fe43b483ed03b60fbe91f814485831da4160428782420a1a144c5f5007609fa143c6a309b5022e6dd8d6f19e2022c6908d191a1200ec2fa83d504fe206c3f8811b1aae05142858d3a8107012c13783fb07fe0a2414388130f8a18dc04182d087ab0b4c94c8d10811735bc6788dbf06660ce46da86b91862022c6a642c18bfa0af6321865c811700ec2fa8e2b1032216440a8113104e012c08d850b1c6a0b4c1cb83050616171c34b82bd05820b8404585fd0e461b841b4874d07aa04f40f18cd907dd38d694e850b1b6138ae13f82d3189530c66a68c3118974a746cd4c3182360da42fa803b00960fec1fe83f905a60e5c13f8bf71862206c1a387f1028a0e2c0f18c4b1c4f1ea4711c70d08162bfe43388e895f30c2c421881287df012c1fd83ef07f20d14110886507122be457f8e1f8f52102a70ac5cd0bba1b82708c55909b5383630892c69c130a2c6d2c5c5061135de36f83ec99e333c46b74d5783d234ea678d2c11aee17d42f98d211c3e38ac1938329253a38246ab8da5006e33c41698c5510361fc470685011c4538360a281e91c45) (ReplayFast.packedGroup 6 0x1e849ca539b839a08129ccc38905614e5e35f8754a72b16342d75393848e16c445880b10ffe3a0a643c09905992f8e65584a5190d221e8d9888723bd2f865f186bf17c14e462528b0aa71f129462d5225850a0aa262cd22518b14bde1b892f6a71b154c9c18554a71704741f753898a2214da9c3c3cf16714e165dc84a517694e0e26f83d491ef02c41e8813d11ed4e0602c8080a6ff04f40cd530987164c229bed1eb0e194dee1d282ca91ef16640cd88f70eb54de63f38856a6ef1e9c2db537581562cca073c01b002a039a9b9c30d20e54dc60c28366a6df0f948f7536d82e614929b5c81f23854da65e6836f173d38f671e9300a15301a41554e2ba15244fa037c05124a238ac037536787b20c7419b5365a55603029b1d0c10cb544b6565912d256d4d862df82230add4d7e12b8eaaa6bb16441e792f8a6b70ddc19d535986da4bca0b7c7910f0a05ba9abc29106ee0aa29aac30d02e14d46058858f26a145f60b5917ca6a701bc3e4c7d50f914d46123915f878a457a8b0c5710ad6074487748698f5e4584434534f8f4e4d36126870aa6971eac2db534987160ac23fbc2410fee06529a3c3cf1745497647d91c924b94d161c192f499cb181467248c980a2232443c5343866e0c4c1f6534182560cda99fc123030d4cf6373836f0e214cee2c68bc4a47348e40ca53398f5e44c299bc12f04794aae06d92aaa0cb1b9c0b59064a557024c04b8eab2632126a5c7d2ab0aa92b765c7837115b94cd63058442a66706141b253178a2210ba745c015010110e657292b717310846016803b1d1503c612885b7206e03c20fbc60b087107d608493170219066e0fa820f03ed065e0cd8211032d4cc610b81f0a24f0f94893532f908e45f2996c44d01c20bda97dc5cd0b96430c97d532b98ca303c1b58b14a653073c8135327874a0cda8d8c7a923614bee97d810ea363092c8d8531381264c4a992c09701794c8e0208080a643015c29b531f86ee0a72981c1d70775207e06e9302851b181c146881f0c4d44f63d4824b22794c761259304a6371b9c0ee531980c614c42274e3d805638f298bc26509814c563d3824d0b6d4b3600492cca62707ec05c531182d644c2987c09303f60302972c00b25c94c36028889ca6172ef41b88baaa27b4adc89e840695bf0db456f53098f0a1e4436b86310e554c1e1d482cea60b101c548ca9110c14bde12592f6a607025417b5301a26616da97fc25325ed4bf611a8108a5f7036c33f52f9a232424c43452f78f5e45c443448c9919201ba97ac263214146661209198a5e71b9c38852f180b643b2977c1cb076d4bb606c82f6a5d70bc433f52e981b24b9e12b811091c3025405e48458dce211447052e58026020296ac223045e0422967c3b92516074c0604e3d809e0a3471e806ea56b040c959c03d01794abe12b8202a53b1224851528980b6113292dc69f02360c2a92bc0d9247f095c0844e77823639da470c8e10e19486e04e82cca06308bc818428b8d460a2a90ac78d25110a6e13c829a91eb140447a45c18076170268ec0331a3907763ce81dca3fb15e495950bd8cce42f26b5c5ed1ad547d625792149603091c58051ed8f42495a8cfc7ad233d45ee1e3917aa34b093c8d2507b8c1a41ea741c57b1d05479e01b82809c231404708512f8bda44ba6afc0311abd477e06991f4a36707148d951dd849e476a830c18120c145d61e591749a6b00b469a50f58a2a43d28ecc24523b9451612d92069203091c8ec441988322402472c3f911c921a63d788688a2f145c8a250d381b6434a43fc7b710fd40be2d3902ea3af0e0c1f651cb844608bc0874f778c0a181c7bb40b3883a021c05987c4a38317b46f651918c1a183c3cc517d8dce0d2a8a6c09501220bea892c4df221b07342b750db8f221e3435b8f74a1ab018c22550b3845a08941024cc7802a05fc663507b8c7e17dc2f350718c2a1132833c05f0479418614b83649d6f095c06b823c9d6b046c1f74eaf86420c7c1034eab8b56036c11e4ea9849606524a9c27508461874853495192a2254c2f34ea78cea179a750c5bf0446089c2b8878d209d3a763d790609d371aac3704e8f812a0b3a141c7bd05053a3613284bf021d3a1e12c84109d0b09548db807f016e02d40ba81b69d0706f412381f2965b0db41b58b2c9cff091405480cd2322477a73dc7a7255d39de34f83089c2304747084e7191c61c321f7c03707dd225e44b88e09cdf1e9c57e4e698c0210d25fcc5ef24b600145fc4e6787d602fa732c5070d85358e17d829c91eb07a43a788f48b8317046b14e5d806e050a72bc1ab05612be61368af9117a000c83d4e3da0761f4a71cc5dd0b9e197271ac095059938ae3ed887c9c3b058405f4e0989823872702c4c11c8112062408d76851b181c027828c9bf71a8c19f83089beb107c28189009be3094c3d78defa21a102a6f3c1b50aa536be023842e9aef014c305843e91eb1a7447a906a9acf1a7c3624d078d2a1952682c5cb1c71340e2ff913a9523238c38848f5a24a1b12479c36306ca0c4446ec2990bcd21661f5876a8477034c8f6422b847608ac2ff916722760422413d14d0d0d1e7e2d385ab0d43190c231460980b6112a2e3c599096a02ac121879f079e470490d45b38e92075c1dc45278f461ccc8e542bfa3ce47f2143cebb1e3211cc78b428384be)) (q (ReplayFast.packedGroup 6 0x2c265ae8c6315a21e9c8a98c648fa32e145d98b0918f22d7c63a8ba9186e093425887d0970b318c56887a718ca12c48a94b3996722d765848c7918ea09345a9c4b10f56454a59ccc6315a22c0c9fe87a722a6301257ccc6716064ff4631824d0f4e4ddc45a88d10d0a2ec45ae8c350fa302c48df45b18fa216c2570c89b100124fe1b8836d127d2b661298a778f5e45ca16ec7a9081610241b88ae115a50ae64f0943715ae128c31f86610cb217a44f087a908162184432885f10c6211c47188b71056234434285b70f52309c5c28bcb16562fcc53b80b10dce0f2c16d913d22fa0ae416e931d0e1a0ad4303869f15f12786330879115b22782596cb2d16a60efc59c543b8daa1caa711c7ad0d062e9e46b916e965b0f2c1e08ba691e71ea438086e7165a388a46ec377278223ca188c37727820614999831111b950e65f482b5187d50de1b8836d15e94cbe7bc932f21e52b6643188d1286e32a43d78ad9171712c43424ad98b1e2e2a4f0cad717a20da44f093ef175249bc8b78cc493c32b644f0926f0796198c576543790ca22dc88c8ca897a3100c20587ad17a12b861e583c115c150d6a1a858f0b2a3232a1acb690b0e2d8a5e8cb8b07962f4262bc24b048a2b4a56bcad10496091456b4b8997120f0c1e78b529713315c1e08b88969b1554271855295b32d341b58ad8a8674cdc18e4c298496091456c49e1965a30a24adc9e112b550c6323848908c5085e10b83a095ff094457f4e2b8d7e16245c34aff815638aa387caff0e1d50be04082aa80a7014c147542d82c2082aa15c0ab0b063bba8bbc59722ed4ef62be93bca7ab1e343c293d4a85309449bb51bf8b1e46faa13c2b1055201649d3475191b61d42a12d3370049502e15882a900f20a72895c7970f2a502c895829ca8470ac49c0c2a9007a4e029f6c13309ed4cd60aa90f8956b0c349f683b6955f1b9c1b693049557014c99a4a95807a0202547ca95151e0dc41b78aaa952b2ad454a836b155d508645b93d6a83f088c2df541d801e007405d53df850a4f7a9eeca2f094a28829c8d3911625286e1bb93dc9283251c1b6894093c3286c1b589e0a73b4e745894c598b223162a0dc5fd0ca94cde3cb879502564cda994c1d32651506613280db0976043aa0bc363053e0d9aa0ac1850aa5504e13c812f204d50463d4840698ef2d6c61983c918ed503e0948164a81b036c24d4c738f4e1ea463953058f524c1298ec7a92639502e03093a6a8133194656837116292dfe2c7857716fd2b461298247049a2b42a03d0610829501630a8448a5fb089497e53fb8b964fea033c0170026002414b903300cd1fde607816b227a1fdc09e8c6aa8072c4c1b88ca8a8034bfc6068b13227a32a2977d2ef0aa54f4e11293d2a5df1e4429b92ef084e3dd2583cb0704822d6a9ffc7a90f5a32b29fecc650962318a9ddc5f727754fee2e6867e98a706f40dd8c52a7f31e343c885e30d6e13a401253c98bb24f229d3c7970f1a1e543c293a6a7ef191c23353f58f2e1e549f9c093012208f202fc05f08994f6e32482cca7a3027411e53a7a1f60a72979c17527b60092346c25502aa0e24880820700fa01e40e381c9004a09e4199466d871219b433786710f22097403f868d234e4bcc8308179274e43b40db853702b61532346c07f071219bc33993d10d1a0ac29f8c1f901814f4603f83892252035c9e852238446488a9f7c30d02e24fb61168362a7d74a4c14e538fa71e318a9f4c01b02c94f9e11783baa7cb09dc13c8a132606279a9f1c7a906e24f8a9dfc13d0b2e1e849df522f844a48ba8f6c735078e47b28abc16706cd41a62bd81bd20d138ae2c79156960316447158b00a7c70f2c09e8595266147ae44f8864a33304f42ca91989c7b01a471e4711a3d61c429f0c057030d4e762558b0aa5df4e7429b4e3d82da46c2602cb2718091c2e12693771166238c3d3816b0e1638f459350818b1e4202735c3df062b0c5497749c786de39aa4a3c94706de271a9efc6210555498e13b827504f2498a9eec79120c241cc0c29071274e14da979c37f0561417682e92f2a7b7052c0db53d984ea0a9a899c37922654f5e12884ad0b6d23ee12283cf11f62bfc9da53bd8b4646cc39b93bca6630904203886110ca1fe44029330a7ab1b7c3b5521b876a486c1db4b9587862e529aed35d16614cbe0e982cc90134cbc40453d3846a0442917c235021d39ae12693771cd61e9c91753d1853a0a9a9e7c17b0a994f3631a82b0a79709949d8804300f607d29e4c5df0cfd4f1e31f8656a78b1cd48f653c383960f7c18683b6a78309d413c8360a77f090489f88b311621fe43ff9331a66206529dec8a511f14eee3068634a77318fc32c4ea78cf23a9a2aec55d09054ede18a83b6a76b1e7435f870ca767004400f80c0a7631e5c3ca812302c94ebe0e58170a75b1e343c884e10da21ada4cdc4270846266c1ea8984a757010c0b253a985220e04157539f8f0a1e441c5939e97432eac1b58b988cc7198c5d04e3d9c7a4bca9d3c279084e1ad42f348eb852223aa9d2c4b1177148be9a68b27245e4bca9d1c38307ce103a4d4c9a71352179a4d1c9a11346179a188c31106c54e861bc91a6a73f1b2c39551338622469a730c24d027a44cc730539d89c21552389c27704ea4bb2387c7130ede1c3a5f2c6e50e212f865f08be4a72b) (ReplayFast.packedGroup 6 0x4212975c64925d53da63458f68a7971ed42df4b398e7e2ce2639c7a518e54eee39e8570a7671a249dd43158e860c529d1c7b7274545f61b7917c890b19ac2424cc78dea331a899c6f7226539ae3a18e6aa7631cf48bf53338dfa4cca94ec647253902ce01480b2a643016c99053a5807a040c9d253ad86661da419b4b7f96fe329a9d2d213018146be0b591aea73b034c058926aa71311dc2368fbea6ef016c83853658bfe459a8b9c19922a2100a882c78d0f2214dc116856e996b160c2c78cb48acb027c2b281d8980b45cc6029104a66f11ec23e8fc0a6634cc479085091e2d4cc6286850b1f914586345810ca23f458468d801b21de447a98ecb61094e2daa986c0d9021116c63d585b091af235c4a0530b861a3de2975c61725d54bee9d28bba985717bc0288c2a96b704f49984b2d965a2d6a977c8d722dd48a69fd93b8a37f4e7458a48d791ae2d2a8ded11f1a3542ee13183e721e13da62ff93b89d670a242fa803b23793a962f88f689d470cec1a883389cf31454a074e75a17617cc2fa8fc89cdb3a8c7368e750a0639e2751cea30a1e14147594ea39d4a141c75151999e724c3479b5173a2e6441278ccf191e3e11c478b51738a0e143c7e14d85801a36128b8c69d0d8944b66478c7b0956323283ec6df20f942ae7c48fb905a63d0283ec6d50aa9405e9e9922302223aac02f50138aaa15340bd853696bf0f045af4def945a12c45194cbf8cea426ca064c539ef2076261bc4a5190530d60278c2a98670bc49ed4c2b805a41f41404c2984f25092610c6b527d92d6e6108b5a95af2e2c5ab8bab078a30ba568cad715a1198e3318ae2984330cc1e28bae97a332b41b68c0e97172e2c1e583c117492e2e59983bf16a12d7e0dd8bf696bb09145574aeda79e06da56fc66315be2bb259cc3e107712cbe9c48552960f215441c823a95a32b44583470f8f521c3c20547958f2e1e54595d2ad09e52be6007801d0181286e15a823a93c3094c1258b1292b7405c6534947a6162b9221cc7f712b50ae615c86730cfa036421c807f22524e64260854b277510e631f82b90ce62e2c21c49418f5a102a36ec5370aa510e615c863f0ce619642fb93570bfe4c2421c80d90cfa1e149a2866103ea01a436e84c11672278456b87a9286e102c5958865116e250414f8fa5096230d24a0c63f057219cc32c867d087217fc4a346dd857219cc33e843901b207d403d80770c7e19642fb93570bfe1b742e885cf0e261e5c13292fb12820f8450d9433053e0cdc9e581510a72409c0c3901328620afa50dc67d128f4bb482382be92831e349ea93b106724cdc84a47f792820dc44a34439857219cc31f86591436040c15c86730cfa130425180d90f0a4d1433093090dba17fc2fb935705620aac1b4828508724f541de832b0a72148426687f718ce2c0c5ff912d18bd1fde3fb8c2917a22184431884711a22d2c65f8b2f18551fde62b87a928222184431889b11a21a1458a913d1596308221cc105094618fc85180a50f1a198463a83bd07c22be40b3822d0ae21fdc1078b5d08722c0c5ab919918b910e6201886110c6211c468843896bb314c5b644398f5210e43428b6b162a4f8c6474b4b8f5a1a1257cc0a50f2e1e54330823d03721fde3fb8b0317fe2d5c62e816b23311fde3fb8cad233a2db23fbcc570f52504443188d10d0a2c5489e87f71695286e15c86730f0a4d1431f8a1b00f6040457c865900d219f43398661261217dc0609357103e4fd459c829f02ce278456b87a9286e102c7d28b2b10c24e443fc92b095f3286c08087850b7d286e31f82b901b219cc3c293450186044411f86590cfa19cc33093090dba17dc15882ab26ae0da41428c75077a0f8457c89e108062184a00884727224adc606866d981e12ac60342b985721a243298b5d143630943364a1b94362d7c15c868b24261a245ae855496bf0fac9ea4a1b85721a245ae86530d1619c4337863f16be459c9448c37143648bc33892ef003a31e623382be943730dc15c86710cde2d7c329807b00ee1a245ae863f02024ecc060801b003a4fd47ba8c790aaa37bc2a98a1b284d37be1bb831f275a061a63cd3b30ca6030400e8f750d9e31d63c687850ed530de15c868b0f0a309e13285be980b42ac78e4b5f85721a243458b5e857318fc15c807f27322f2e2fb865885730ae41f58b858c7e1e343c28b850cb10b768b8909085730b7431f865927f617fc2fb848905720ac4584c103057d0ae616e863f0cb24fec25d930909461e149a2866106ee0ae458442dd8c7e0b745c5c65907d61e343c28b858dba1daa16ec63f05ba4c2432c47d1824e059216ec2dd0f0a4d1431f86610f2219642e593fb0bee2d7c034807b170a2ce41bb93ef0fa12cae59587ad0816218c46890170d092cae6628c27165631cc0b5922885bb18fc32c85f716be01ec03485ff0dba4fec2e58785268a19843c88b8515ae27843d48bcb284e0aa49f7828505ba219442e8863116e42bc4688c05171630d63d491190b6e2c541b884771f3d30165f48bb928720ba25f9c2b505d12f2e4f087a915ae19841b483770816218c4688bcb17160da43c687850ed60cac56b8bf3286a14842a984df16fd2fce3d48dee97971ea420588610ff22c4c9048c0c970b1e5ca0c826526c92d7e15582b1021a0ddc94993a696bb1e143c8838b2875)))) (q (q (q (ReplayFast.packedGroup 6 0x48d672383a3094644ea8d6c49909361e3491a513b8ad615b43c69240a26f184429b4ea183ae46b2723c711291935262cf859d193d33ee2758ea69617128c3a28b0a999316845b247458f6a1d12585c5a119391c46388859f0b4232541d184a3161649147504b0ba9061c4629c9489085a1c423a2d41f27751c461d1871108ee11ac72347118746385c2368e248b7b1d043a285e6874733ec25194a3199214e45a785410a7e16f4648877b042a1dcc58683a318b916f6a518cc90a72150429f84a3169e5294a44842d084a33ec6f285a30b3e166ca5085bd0d7e1c445888b0b1632252422e87b50e7a523c2df93b304521e62388c4250b46167c388836f06e2318462d8d4917fd16f629c842d0a7e168c2cf8ca3190a11742de8cd98b7e1efc3da86548b7b168c29f8c850b3e328c22e8a390b3608a42de825b29262db466c94a69a931174a4f4cc999f6332472c8d4908ee38a26a4ccc919f6522489d8cfb199211ec72c4cd98a06142472a4cc9a94652246f2859b19b211dc23d8cc9226e334c32192d1295a025c68d92d10c86334c212859b0b3a388427f94a9012e51b2691c5f309fe1d3c8b84cc9884a166c6918cc91a913366a5184252912166c66c94ab1a9340e4005800f0c86346c6a48468a957528c21294891bca389423c8d3d0c86025c96890a3295e1334a55946d8a42010ca3654afa5a2190c66c94a32912166c72a94ad8a56158c8368658a95733642cd859d0a0652a652a8d48a94b33eca448e5908ee11ec71491391a81528e2ce85a12946325a89dd13b1a81528e67d877b042a1dcc2d084a3169e528c6448c5f0a8a151c64d8b0f07470dc41d154a3a90652246f285a109f610b4a5094a3234713ec2cf85a1094652942a887bb0b7e309c12d8c9515762d9422f80ab0b2a34f48d18d68a94f165471254a58a96326aa51c4fb09461c0435f855104c216fc3da8c9ca92710942b184eb29255286287850d1c49527e37e83108e231dec10a821f0ee61c42a4ec0db093d21be2f8886ea93716842ce8c96a93314fc64f5497813e11a2a4ac791092214daa49d1910bcd5246007802102c94fa600593e8a91f183c37a85e6a91b168c2ce8c80a917045492354858b3e168464a4cfb99f65212a3fc6410c8615aa69bc6430bcd33ee67d84fb230d33eea448de519f640e402091870a2233fc6c58e551a4a224ca3f4cfba91240e46f2804519f651fc23d8d370a22461a67dc045291233ec44a881d1a4a11ec687463d8b46167c047863d08b5313e2d0859d189e2f1c1e38cbc9a93196432e86710f661cf43cc86f51a9133ee81c913b22ce10b466e80a70a2233eaa44c5ff2909521e00a8164a90b52146e0546b808651aaa42c4771bb5520e2d185a118f952062cf8c8a90df140c215886f28ff167c2d0869d09a951f60808eaaa8f7025c012506f81264fcc8378101152951e60488097209d10ee2d185a1087551de4379472a8eb13ec21754738b3e168408e84d6a8e304a4012546f86e24df221ec051087951b60b080c0a8d708048ac43098d460c22a34c7b7081d21a612988689013046408b811b1011519e1fe86f30f310d363718791069a0a1417e54338ce64f3a9d2c7bf22ca12fca19902b018645349d28d569a33028468c519580ca4652a32c6f10e55518e3df86710b7e089c24f5375801e007405e5015a02a0a728cbc0ad26e9465630e844c98a346cc8cb8c508d6317cc8ca46ad8d621ab43cc54618dea1e643588536a8bf0e0c8874f4f89fe3d3a7b0c5031ec149861d59260a8bb17fc81c40dd9a36411c06e82fa8d4b1a9c3528798a8b7090c1e880a903e551661279457879a102288dc14f02be446aa2ac14d02ba446aa29c24f077e10228a3c0d3228d51464308865113622dc5fe93d710f24124463544f8bee18d2a26c6ef0dda179aa25c7bd070e43f2a24c7b922421bb4364872aa88f12e433894458f7e1a52a21c16d0dca1ea420588610ff2226c4718ea91596141c38654418f7a4bd2a1fc7ab04a212dc2db543d87d242e2a1bc257097a036ca1b810ea873095c1025437a86e12f406d90d30ce2413c3d9869525a21844963902ea86f12f406d92e6a86b0814052808a8a6b14d4031844e80eb1f0433884bd01b640ac15e904e80e701d40008072a5170f7c945543381b23a32a18c665233550162249405284f18643cc5425a32218d2a00c613054d4fee0f082fd0cfa50129fad057004a446c02c82fc907b09d417f4833849e1022342c6670d0a20cc176466b8b460fdc335883d05d92d564c789b313d645ec51f47ef96aa03d2140c179036d04fe01b82810fde04fa387c24f0e1d4fb67e08fd90a163c6a9f1c2a70c2618d29edc5d70c694cc63088634a30b461407c5279931a263c012405f8bae017a743d3311f8a3f8c2878f1e9847142c7e14a918e6a083a220c5cb08810e8e548840a870b3f147ef85051e3d0d2e1f283851d0d085e430885d108e213c10b834a85bb094c16e420f877e0ad43d68667041e0bac109821924f1083e41a90af10a221741d1820f22dd222e11d8c23111620ea9eac62b0c5e429a8cdc7ad233610129e7c63325bb1ee434a41478bea141408e92468283051c001814084f74b7413d4c7783ce07ac78a4b89971231da7c4ccab18c60f3c5b44ee39dc60b547c44fd39f8e3b8c2398fd2a4f7094c93d50858aea) (ReplayFast.packedGroup 6 0x12520eac315042a01d41d184a303aa096c9099181039a2c2c3c085710dc217348519145066208120eac4a3042a01d41d1859b0d4e1ed439e87450b7e109411182610ade1aa43aa92b90bfa1da488f8d1b0c8614ac00e80970bce075434b821b0cde4c742ca8d6903ca34f23aad3e91a351a9e18a84a3042a0e8c2fe84570dc21efc35386a926c1125603a9482862b085403a853f2905075603a85a318f507460ea81d0843f00f4a3d421b9c1e382c2858d54842b523403ac3a304361c7c24a8315043e1e143c087830d721de410a87730b3a128c47b85130f0e2e342b7910d084a1174116822f0bfa1d8ca0d87c1171201d429e8ccf0bce09d413c8a7b142a29fc4bb8367127e16643aa40758b3a125410d87c1171216845bd8075197923de1d1821b0e3e087c47b87b30bfa1b8247bc31504360e8c25192450bfa1d8c95e4495862a086c1d184a30f7e1ed4922845d28350c5610d8d490f86125418a859f290a1504588837118c11dee131840c892b167c2ce8c9f04361f0c18a83a30d721dec2cf87730e1a23a44338c61042a1dcc2054315862a086c1d1859f0b3a1c7c660431584361eec2cf8ca2843f086c2cf88f7092a1eec651849507461ae410d86ab11ee1eec3da87c3043e15042cf831506d241cc52a837106da2bda52acb0506de300a18ac21b092a1ed43dd83a30d721aac47b87c3043e14e4a40859f18c2167c652877b0ee61ae438688e910ce0854a0883bd0b3e23ec1e683c314aa0c5459b4a558b3e30f210fc7830ef6167c10a87730b4232ec6388cb914aa34fc2d0859f18e20da410f836d234e307a52ac59f0b420ef41e783c316f2407462647558eaa4724a0844958b3a125447bca5504361e041d186a9221a23dc2ee871f0ec6506c3e0877b0b3a15548998c8d16d232ac6068ca91936318a52ac21b09461e043c283a30d521e1c2e787bf0f6a4af247bc6d107451e1e24c946d209d099e67d849e8437167410d8267092b167c64f421b8f0e128c10d913b0a5246b210dc78704ce086c117849511ee1e2c295856e843711743c383a30946333c10d86a70e7a29545e3c5d30cb9295669b83a28437166c1d187871876128c66782670436167469b8bc714a930ee354856f045a08c4a4a86a4978f1e1c2cd84a309be15bc1168231292a1e64297849e964b16f42f3845d0ae101d603a85991c1d01d60ed874d0b4216745e383ed00ea166405880bf1a791e1ea4d82678436128c61382670a722ae425185bf044e099c66785390452088c10d83a30b3e166c6459253144612d464785fd0ce2524a133d4850946309c13385a11575099e25185bf0446086c12d8cc90b42322405583a3042a1dcc2d0851320b62e3464e87871875087e2cf85a118e20dc4592421b8436128c10f82670e0213ec2df82610aa1326e1b688fa96171a9c354910c8e1f17f432e439183ae1d241db425f8722097c208421b8436099e10f949a8437087c25182672302086a34bc73d0f3208a42df421b87461ae43bc821b042a1dcc2d08c9b16ca152c3918b0f027a1a5c8d18b0a8d2f33441de83cf2192317a24bc6112589099ea42821f8b3e125c10f8d490a7e328a10fc59d0b3e125c64f86970a82125c06d8ccb0c420e8c35c877b0b3e085410f877316222af4133937d027a1c3c5b3912718c1332e34b84a3092e432c91a44978d2e089c25185bf0d2e125c47b852b092e1a5c47b878b045e15ba47bc239046a166c251879911ee108c222859d145a52242de48f78a6e158c24c44978d2e036c11a83a30f22125c29b84270d52332c29f88f699971e4434b8235092e14dc1d186a9092a08bc27d93bb29121b8247bc6710b3a52247538a75096a24c234bc6971996128c6678cd311ee126c6fd849e99a71a5c2518ccf09f60e8c2aa817b19ae23dc24d849f292a1aa469b48f79996334c25185290a5e23dc248913a91ef1cf42cd88f70f31335e34b859d1459334e34b8ccb0946333c1d18cd308ba335c3908dfb0bfa341a6fdc45d084a0e8c2ce8671145a421a66bc3a309f6335c66584fb0746166c251849f0a5217f437086a70d4a23de118856e8d2f13ec1d1859b094614fc95c88f71bf6127c29486969bf713ec1d18cd78ce2115a669c4a3209e522433893c699a3165c91b917691ef23dc1d18ccb0a82128c8c086b90ef6085410f8773169e16fc613822320b614a4a318cd3096a2dac58a8cd118c9334e54b8a931566334609e946e91ef332c29f84a311ee16fc613822320b614a4a318cad096a2b0a47bc4a323020e8c29f85410d721dcc5b68b17196223dc5de46978bfa1b843528cd719a6141434b4ccb8746167c6658d490a82328c588826719a1302e2fc86e084cf0da4605837118c2099c193841099a3167c65183a30d721dec10a821f0ee6128c9be813d23022d9a667c679088a127a665c59f0b3a526234bc6a90d561a5c2cf85a10096335c6678ccb02421374197889519a2210c6fd4c0b86d20dbc8398c0a9a6f10942fe8d36a92716f43cc904f0dea11742f341d183a20092a36c22f092615caa0fc257216d486690c8406a48300fca0752358b46167c91a8c7f01b612d455e52358b3e3282388d16702190e8e388859f0b3a0e8c64f4e478932126c3c88cfb846a14da1d1ce4707461c4491a9241084e52242ce949b145a33ea920c5a10b3a128c24c8529192d)) (q (ReplayFast.packedGroup 6 0x17c434f83091086237c6b954119bda140c8c453d18de60d8226ec5a10b3e13728f1c26d0066021c8f142838506282a580c7a116014eee15c916a881f1ef42074cc1861a0d841af878b1981014e3058052a76f0fd41fb89ac96a7199c5a948878aee221a67dccfb09414ece21184251d5d4e9621184250ce212e424c539b8ce64e92741c425084e27ac7508a2a950b4e8c505480390063a0a530c9d907aa2982495c91707aa24aa53ec22308211eae9cd8a7d0f562a129cdc7a50f4e29e2871c38321c543c612c83e921e1494e9298a0a9ab710942138d5aa4a717442ef93a30cb9463e0b08520a0a70c3419a4ff98cfa108c21280e509413fde1168225040d3fce21184250ce212827f5c2b514b53abe3388498969312544b4841393e2096c2098a7b142310842118425084e2884515857d08a6403480185030a0a133c8078f27144e150429f83d508720cbc7f949f1839a494a4a7c5930afa29ca24ac421084a25bc24a82be8ab317442ef8658892b12540e68a53039627c411785d1003e177c4a78a570ab228444cb82cf24f626dc8a586588ab347bc2ac4a5b968646e411d4559892a08bc4a78a57039a294c21184250ab2126c5a48a408ab3296424a822f0ab2249c4a78a57039a294c2118425098e40a49d945598ba2177c85c8658892b156452b8495129f17442ef8659003e004461280bc908b05c439f83290ed51566774894f11ee3fdc4f8935502e2274c7578a110ab2296c3d7884494b71cfc2e885df2735211635c86d514b621147f54eaf8f6e09647574ff791ee3fdc8608a109fef494c52985770f5e494c5298737038a0e541f98ee9129e23dc1268ff9092a167c89f88af11461f3c8c78ff70572249c24180cb019a26dc8a48a409ff3108c213816b02da4eda7fbc423084a0314250845314813fb607290529fd70c04186917d13a53abe75790fc9dd309540aa820691ef17442ef865c8ab312542ef836906e20dac52d89d30de60c341b083b3052238d224ac20b0412055411f825904ae096c4a78a11124e295c2ac89f111ee125452e83cd132d29461868ade892b295c4a7935502e21cfc4e9832906d61dac3d9849514b123de9298a530842109447b8a5d26aa05c44e9832106d63fa47f584731dd123de210842511ed1566104825b14ae494c5298421084a4eec2ac8a5d11ef15e47778ff708e63fe22acd3bb0412096c52b825914221ebc12b8927041605544a7901f24a6294c21184250ab2265ca298865116e23dc52d87b10ed61e3425093d7148123de43288b70f5e108c212842725ee23dc9eb84a314a2391c5204559884a109c36a832f14b60dc497c8fed0ab23faa9ddc20904b228441df8996a76f274c1ea8a50a767414c4db539b8ed61ecc32c537d838e05341035377896216c2993d32706754dc612a928ca6c309549cd533fa49e41c417e531d8f32158c93652b1890e346a936c6ad09ed487e90f8364a48b13ec2aa52378f66341291ac5290a41487e30c86fd258948763b08d0483ab06ec2c783c501620752905c4bf28892dc62bb858f0b0e2dc2904c0db097a043a8fbc7b10e561b4c2a751e18c321bc496251c98eba1952722c47d08e639128ddc5630a4146b63389376a34718fc3208798a32f05ac1b792b0a19719cc865518585de482c94b5181a1ba179c32282faa2ef483412b823d021e02d481951458c7e19148b5513b8d5213da230c0df08c144ce132810ea24f1ee410d4f958c8a3e52871c3e521c5447e06d80d508cd0c2e34f830aa1971ecc34a4e9ba29a03020efc5fd1d3504660ef81190289421e3c187910d293e5694b82cb01320bf2230c461209d37a62fa8de89e9b036417e4ea581b619c425e904e8907191474743078dca05b42578665019a120c18385249cf715040f04e0f8dfa4dc2705d197154137ee2eb85cf0c6933ae1608487207200240058ceb0899115622a881a9af70a4417e4d55849e0f2c054918484fb05ac13e917c9a93090c8f048d786d6235a12fc7bd04bd34fe1b592089a7b16a48fb47fda4da1ff2683c6af063933f62e78654914f17f432c488981622fda2b0c4530e6e07148d98561114e084c444848299af06ec1cf4cd39efa3e541cb8f9c99a3099404b849d0f2e19e49554ccf85464ecc17e4ccb84ae081a07cc03f28e103ce079821301f133261fa816b1019330611683b68b6b15dc22985618b6a48742b04cbd905620d265dc7c1081d32e63a193b695ff12cc57f4c9d8f824bd263bc2c901324f42413c6670f5650fc25b882698e3090c8dd4c3b9e7a30ec7604c4d9f923b9423c8fdc832f065c61ec24b243d0c260908308987711bc23c8f4c983f190c2344c038496510a5e3c62d0c62179a5c4d33f04792e1e2f08bc696f71e2c29b4b7982c2154252ac5db0ba618d2331ca550cc52cde2f68ea4960b17842e9865495ef17542e68634907b09dc41e4adf8de60d8a56dd20d040529ee25c922a94ab100456f48f790c2238c44d87f906e2094c24a87a717fa05b45f28e7b256217ac02894508f0f31dc75d81e91dad021613880850f891dce348865a8eab17cc6bd91708d4f010c67e4697823a141c34e84da8b3717fc95e457f8b22091c5c34495a87e424c4a043a3839a096c10343158afe240a10dcf750d2907561238ada80eb168c0ea80750b3e31fa10ac6110891075610a81d50a72) (ReplayFast.packedGroup 6 0x22cc47185590b6229cc64d93b514160da464e87c88fd307c44fc85d10bbe19740e583e31dd11f2651d87a70b5e22d43f2892f133e02b45a1448594d6114c524447f81e215521f4c47f084a108c1f4940c887310e42c9848512fd1eae211842713ea0f544e147518f161daa385c5870afa29aa362c1bd0b060f2c44445b181e228922afc58d08d61d449ca44958846109c1ea80f10a9912164f8894e887316642ca8a5c83e323dc6ad81f087e71f2403843e9897628820f8c55907d228ac0f883f328be12fc9d280f114160f042428a210b06114c8d988ab100e444c09b8438890b160c0e28a4118a2249a1f4c1f1094628ac1f98a3b01e212142be849512de0ef41f489970abe282c52087a90ab2309449380cd02a512162d88485141643044b445b181e225bc1f584948abf4e942ac448594761ea420081f11456071439b83f30846109c4b48485115623a42d889030abe059c51383d50a821fdc36288610ff252842838ea912951b1651d87a90d89121651d87a9080203c4211842710ce1fa4242855107aa1fdc362c40b0496252a2d8c3f314761ea42008a2b0f6a108c21388ab11d2240c51383d50a8214dc3fb86e30f161c3435c88588aeb092c4a044858802128c2108425084e15045088a271ff212ec26789b312424034802847323b910e62108425084e400c80685051e4d07c651583f30f6a03c400f80110846109490985bf184e089c13080bb093607c44b7896d121e15f422984a9201507c65a780f10b0607c44938a41015612a477c41f194160f042c18a3b0bc617442ef85d903e210e44a88485129910e63d4837116b507c650583c1048a28ec3d481c50846109c1ea85410872101c432880510b607c48d9813d12990fce51d80f107e615d45298a6b133e1e9c0ea858712ea16c449784b304a216dc45d925310ce514a2d8c42321a650f45228a0b094a0efc8b14575945e15d454245a989660944a1480ad116a1f948ed457581e215dc88c88af114646cc2ba8ff90b5226dc93d89968b5328ec8428df121ee0db41df899a8aeb28ec0788a41210a290c1b692f9077e264a2b0c4cf26d90fce2d48a3b01e2108c21284270ac215d41f98a5914f229bc8428a650996391a1f9c5610aea3fe42d88a2f0e6e167c7fc87ab07e628ec21184250aee12c42d788b70d8a230c33084cb09311b1637286e7137240a449545b181e2294c53589bb125e161c25886670b6115862b092528b6309442d845b58846109c37286e728dd16a692985a90aea15863d585b514561b142bb84a50ac11b161f98a3b01e229849de8a568b6b1ddc3328a7914de094c25281c50b6915d651d80f1148229245268a45210a12c42ba8a4324a60db474e45a981e2108c213947b0f22404a2aed0490c5112162128427196d0a3615c8f4c81e328ec078853d231e289a078d49b145e463c47b8423084a109ca4f83d50aba0a34251894b01e216a40748ea5090916a625193151166238c42388bb049a1ecc211842707aa1e9c2ce874d09f6273c0b5836f269a4c04137804f0056130c8be933d06de108c21383d50b52105c7fc8ff30ce233ec9db80c504721e643718cc90e1a202434f85eb0d8a236408987c5038251c2078c8f7293628bc2118427293e0f542ae828d12961c2c25187a7164e221448b84c31fe6031407880ad130922166ad84a3164e27542128ea513a215dc2298eac8e17128c98a88af1146356c00c8011084a01a40408b271d4a27544e885772366270c929949325ee26141e58960851b526c211949f084a109c72388f70aba4f7434083d5145e1e9c8c78d5b0e16242c45988af129628ac4e78a2111c622141b786e7269a4cf459391df0e1a17ac146470b81d212164a58485262915762118427293e0f54a4d8a2f231e23dc6ad8425288a391c2ae948d01d21e9c6ad8485262a16bc2bb8954890b22bc44288b311c61e9c4a589cf144205ac1b7933d164e4c04015870b00de12122aec7a70b3a406c4858921115e09444a58a37145650fc4e78a21110a05ac3738665019a1f3c2ae88be99f7108c21284270f161e3467d490ba62a50a448554a18e1a1b9c4e75301849a4c02a22d49b11ee132c15c9444a93f154ca4dd18f0a72289aa49c3e3292552662598920a91b518c51b518fa31e23dc21084270dbe056c290539387964e4aa3dc423084a510a8c7c94b231e23dca3d87f910c25234a4c949b0f52092c205548da91a494c3d48371081551ee47b816d24a61b7c210842706e251ec754549b91ee4a54505549986d20dc485d8a0aa92b0fcc1fb89ae8d7b17ac35e88c6a31f23dc21084270dbe463aa49c7b3003e004439f81cb0ed614741058ccb017952361208249121d52267be8f3305aa3b52849c7a128b2424c9eb54858046006400f801124f1520e51589f112d15206a318b54a1fb1f0487e4a618846109c37286e714c149361ef924c94bf16842cf8a5ea2230f24888547b826e1482521c423084e27441ea8a429257108c213892aa8e31b9c8be830b0e1926e62118427135a0f544dc546f94be0f544ea47518ea222c2a36c6330559518e2118425094612aca068a20a8a31ebc3d18a80a88b108c21284c10996510e06d84a0a87f0fc4929541b8f5a1a1a2b9c57314d5352625a8d4891e3114c4784d7393ea3a8452f4bf78156481246fc0a917ed08ce11987989087))) (q (q (ReplayFast.packedGroup 6 0x27944e983c327890dce0c4806d06d203c4a208a0b06d610e400f85df059e0dcc20b84850546521451b92ed136603c4a208a0b084a109c2ac89fd13b2083c2d8872d0e6e08b42b94559849627aca3184cf877e29da242c01f002200640118485087e49e42678a36887f03c429d801f0bbe0b3ca208a0b087e47dc3c8916a899f007c2ef82cf01e2510450589cf246252044fe89bd15222a02242c423084e153c1ea89ce882f0dcc21c801f0bbe0b3c0c4806d06d203c4a208a0b06d6459431988f7082e10fe078853b1ab647dc37989c3130a26b44ec927b13a9105e0788ced037d0dce0368c250ab10b9e3dd85be85a351942a741c18cce1fa20dfc7b12875064e05480f7856a3b3a036c43906d203c400f806d24a60dac07b89ce832303c400f80f7852216c411a91c280db00640088189010210e42118427292a133c1ea806d13d624844d98a27037e092406585a102da1f3c40687f50fbe22ac0c98191145e526407b4191826e03c421084270a8a2894736813d0daa25a451f89f1062a28aa0c6c69d282101b64d9806d050a06340c88423084e133c1ea8439292a27ac4908a27019616840df82211076008c00c801f0022121417341bf838a06eca41406d831a064407884cf0846109c1ea833d003e10e42ef82d1292a0064008818901020da4011892100d601b44f589b3144e168415786210c661c840df8a37104e28bc2a28a25090a108421184271f223e3c2818f92837f032c48380f10e02105c31086330e4228dc3338827145e15142e480530c162094411887b109a10fc1b984af2836235411081bf0382001a2e4ca2500461084008842705da3c2c41d8165044227c40e28a2a899f24844d984390fee282c4e780f10032176414e80230bc60c7400f85df05a200444f5944b12d202e44c782b501523b4419f8eca890b0ad493c4439890a0dac4e7843901e21bcc2e4848507e2109c2128ea106d2108c528830d27de059c116823527a20a44397876f28a21cc425084cf0f911cc60788a51045a0c3400f85df0e611f265228a4920d225b23b7c0f106d20c349e882910ede03c418693d1050a294411a86f327de108c212893b122624943d18ff3093624d425186848edf03c41b486f30f760c349e88291050a294411293ef07d2293c4da85bf0f460fa425184bf0d0a2932397c30d06d203c437993ef14a212142e493d10522108c21383d50e5e08b426789688e5f109c2128ea114be1cbc51f858504960fc40b381bd10162294478472f872a3a0a267c01f0bbe222221cc0f106d21f243978427084a3a8421183d514be03c437985c9090a092c1ca836914a24fbc0b384cf0872299c442897107be2022267c0f1061a4f4414286f327de133ca28876f27ae22bc8579147137e424c4c0476f81e21bcc9f79451061a4f4414285e30ba2177c2ec89bd1502451c857885d28b2268a267c9b301e21bcc2a2830d27a20a14528822d02ce4fbc21384251d42007c2ef9147106e42bc44d885d099e20cc1de8806899f1dbc3d1852514e6133c52e47e9850a0bb2397c5c9090a0da43f480f1003e108c2128a51061a08b411a93d111461cbc25048a381e20c34528822d02ce1bcc9f78427084a3a8421183d514be092c00f85df148a293c442896d11130f7c403488587e206f4688480981e20c34528822d003e177c403c2cd076517262e484850fef0dac4e745c9890a0dac12585c906d21fa607887c9861a0a449e845c986d203c42e486f327de23da398c78d23151cbe3c68c3307751c2e2c693768b93108c21289ad0196034c48b89d1281a3a94a3d84a30976277433082b928a2454c4ec45b18de60d922afc7a1227d1256a2080f0890b0da450583d9081e03c223fc73f0f6a0f8c9d7825b03961dac1948206887310942138d7288271cc439785c883e30f645fd40f18b6215640f885e30ba203c420986e108721214251801f0842004421290d708fe3094915846b01763bd2209c41303e2128c2ac801f0842004421290d7090a484c61280bb1dee11ac77a448583e2156425193b327b9104e2d885870afa157c6ad8a6a83e316c407881f1092a104a23fc421084a109c801900d0a06403a209c413084a3f420f8c413084a157c23f900b0abe1084212870b200607c424283e113d51c2e2128427201912162ac93a50b62288425f8921019a07c4741859f287e28ec0788423084e133c2828a2707aa15044e7894b049205ac1b79239037a2d2223fc55f082616c451d80f10bc61744370847f0d7e28fa23fc425201d104e0f8848511ee07c42ac847f274a104c4fc845313dd104e1f0855f003e00442ac8c2501e216c420980bb274a2d24385845314411c2e497899f01563bbc1e5925288270f8c209455f8ab216c40f880f10afa165421c8b491ab627e41f1897488ff16c4078847f092b1c2c6ad843888ff07c423f84858aae3a0a23fca2f08fe23dc2ac8ff3045e3fe400f85df090a0b3459c44858ab2108c8698ff903e228ec48d89af0b52262223fc47f090a12542af8a448b6b1b9c1b6870c8abf28ec3d385b101e2178c2e884210b6a1b8452786bf0e66157c80345b583e227bc43f83e11416264c9c9896d03963ba224aca3b0f4e16bc45988e308fe15640f884530b6a27e424a89d50fd225d43e4873f0f660f843b586b90e1a21fc1b68a0a8f9328ec2da87a70b5e) (ReplayFast.packedGroup 6 0x45bc42e90af218a2e1c13c82771ef20ecc4fb82b513390ece12182e504a645bc43087ad0cce2e1c12f87b504f2003c39e876b233a128c2df822304c2416c289940f275a0da44e58a39092a25221cecb870f6a276c5418a6d0f520db4373873d10661dac43086b91ce10e661cb82e5170e097c3da8399073a29b439e86d50ed50e761298667233a128c3da85e5004216fc29f8545044628a4877905a873303a4a0e82e528550e5e074827904ee2e1c7bc89e7003a003c05c883d13150b9617182e507820f144c542e584f209dc5c38f7905c61eec4f342e3a18e097a170c39d0f5509f64f381bb12c9097e1d9827904ee2e1c7bc825304ea20dc4c3895f134206ec123825f0f563dbc1ce82e305c209f44c187870db2262a13ec25305c20b8c2ce83f7068e1ebc2d4425f8b3a257c123827904ee2e1c7bc89870376094c1fb87bb072e0e644c5887f04be24f44d387a70bc60da41ba89830dce125413e82e51181178e5c38279066a178c19947878b3a094c1fb827904ea1ebc937886510ba08843c388be906f0ecc13c8277170e3de412982b512c60074007882707960b4c16b89e7252a02e4760482795f21a1a2d4d3a313150ece5c3801d001e0ecc2d490bf122202e44af827701563b3a2d4c3b304f209dc5c38f79104e262a1d9c27904ee2e1c7bc85a9076620dc4f343b384f209dc5c38f79003a003c42680b907663b3a2d4c2770b520f147bf484da17e2e1a2d4c5a9170e21341df929512c9213613b8f7e8b53094c00e800f017220dc41e896512ee243412f85a912f520f61e28686906f09e413b8b871ef2209e3dd8f7e9047209c2c88822904f25cc2bc897690471614534480b9896100a1a4c85d215e21941fb80cb049e23fc1a48220900f0dac1b689588feb0e2419947e984f209d41c093d08f5709e47cb47878dc6455a36cc27904ea0df41b0835f0f0612b611284108957096490343b392c602a448c439b9c1e275a1c3c0b90d0d094e4d8827504ee4bb4129425fa89609e41c3825f06660cd436c949084a7094c4d887ab0f0e1fa4263425393620e6c129871309561fd425687e91265094e1cd89b1076609e413a82770e26415c84e82f70cc21e143c68933045e089c1dd929f123224741298911077e4bba1d9c9b10766281c82b827704ea0bdc113929a87670e6c1288a77100e0eca404c37706bd201e13c82770fef3e6c1cb8f86876726c41cd83b304f209d413b9057213a0bdc3c693e713fd1fd63d5827504ee427452543b384a229dc3d583bd076627b44c391f504ee0b5c16c8f2e87371e1c4d887ab148e1fa453a86650b4609e413a82770e26415c17b893109561e443c2878d018a08bc11392630776275c4fd839b253e28521cdc3f504f209d413b87ad049e3e6c7c38f7107360d1e1ce8345068e437a3f4c27504ee4272257c3bd1dd112ae3c389b10f5612bc2558930895f1e1c4d887ab096e12bc52347c9923a24641e0890c895712ac49147bb8f76257c1e089868f770efc1e58962876b269450b83bf13fd0ece13c827707660ed4117878d10791eae072867d10791e1e13b827513620bdc82b82270f0a4274927871324bd1dbe2f086588eb7167c0de824317ed1d661f58af88e6317842e986588e5f00742f0800f0972517463c471f87d62e1a343c2772501182e2c791628be314bc22745e38dbe43c443f94908bbf056c19b40f183ae03c22ecc27904ee0f847bc45d18022036c1fe81850dfa505c75594130126043a2e4c25b040915ce3ad876d0eb1158615a8667229e1a0a2acc78b0f060f6453e83b6899f004408580b724191256373816b0ff2211c471819522fa1c3409b8a8a890b17d461a443f8a52078221cc3b70766193471a442781b64a82212cbe5112e2ff2211c7170e3e1e62210c68b0d261a9220bccab0b322da21f4c50b0a0a3fd21b9c37327123f442358fc486e73f347ec84711f810b763c38f72832319c496e418d9dda3fec0f38f2481e309e413b8749077501b62fb865480230644036842100223e7c2138fa701e21c043908fad1cea063479942838d3a46246f642038be210aa0c8c38b01e101b600880f10e0210842118fab1f3e3e846b58f328047161c74e401f8f5e0b7200cc6eb0ac100460c8806d0046006400f8011129649e4078879b1416152c5178549144a445c4b480f10ba2177c210842702aa301436a865c832301b44a5819101e2152c5178549144a52144908251293229dc1de801f0022445c1df896913d6055412a81cb017a080a0c8c28301e101b6078806d06d21e6c505836b0322273c07886f3146e03c42e885df0c6606fc32e419180da03c43cd8a0b06d60dcc1f487bb0b4a10e41b480230032007c008868113d6273c0c893c91366519c396820f24f10dce036843901e2105c1b98425049a518c3cd8a0b06d6270c267898486e7105c1b4806d01e20dcc3798439145e518c21f81bf27522d5221fc06d082e0da421c84951416092c517862128c64d2c45a88d10f5a007c2ef82cf2462521453b8687077e199c4d74417882e0da407881890846109c1ea854f0db21bcc51b87b90c661caa20bc06d087206241b480f10ba2177c2428a0b06d6277420b86330f721cac676843f0cb9121603683690929109603680f113b20dac3cd8a0a882f06240788423084e1ae483e86d90a9e148c1ea87ab13b2)) (q (ReplayFast.packedGroup 6 0x4aba2cdc7a3079a4972248c6430bfe184481c80090016113422784690922255c2de906d0f3218d43d8859a80030004002814289b7047426d4971808622be04993f08af31ccc2bc88bf115e157a4b7c7910f0a1caa13dc26d04f5064631981908c2b1854a1340118022449a4b6c011230125a6008917681f3004407c496180222f1a10fc011043d25660088b248b7b00442de49578022523a0e8c01103a125560088ada8437004410d495180224fd24a7c01122352536008920e92970044906494980224f524a1c011289124fe008944c92770044a2a4935802230a246ec01111b90c460088310925f0044994492b80224842033c01100cd249e0089406924b0044979468d80221a32490c0111d4d246e0088e84922f004486d4913802241ea487c011170110560088414829300440a4434f80220d3a485c01121b9241e00892148537004414d49038022489a47fc011224123f60088f7491ef004484a48f38022420a478c01111f920fe008883e91b3004485848d58022429a460c011206505d6008817491770044818465f8022197a455c011204d009600880248bcf00442f348a587ce26aa1bcc27904ea0de474f48a3849645ca44bc78d0d2908ce1188232895f091c2574889848e2c02443c6672835221625d8cd090f719cc6bd484f8bea2cda426c5ef23cd20f628c92b8906f0f849854675812a4982230c67508c1209e03a8d64901701d46e9480780ea386a3fac07519f11f3603a8e508f9301d472747bb80ea365a3d5c0751be51e1e03a8e028e6f01d46d646d980ea360a343c0751a61185e03a8e3e8bc701d472545a980ea38c2257c7a118b112562f293f8876b32fca4e43b386e246c21ccc59519690d1e30b912a85c30dac89e41c58f524d620dcc46d1db5008e129827700460e648fc8731004606e45c381c5286e156c4d0891104a212cc8f78a77131507165c381b90bc2007423393b1004626444ce84531f65008e0dc827904ee2e1c7bc8023068e128c90983b3038a0efc1709437092907161da802303722e1c1a384a32426071450a9437094a283224ac9fb094a27b21dac84d00450ece0dc8b87068e128c90989a1004612c425289a5286e26421a3c34707371a04398438784ee3cb21a3c02304f209dc5c38f79068e0e1c85f83b4870f008c0dc827904ee2e1c7bc801d0bc23094a1b943d08ce4ec44f48253077e2854506888714250d1e01181b904f209dc5c38f7904a600742f08987134a3094a1b89a11322119c9d8888713390b8e06d904e85c327fc25889fa838b285c2588a1480470ecc24a8387077e008c2cf81c5049e094c06583f704f209d41708347127a269c3d4837108162194110816b02da260c707899880470ecc1c383bf092a093c5c382e30f6606e42f28279004200742f08275133a3c349d8902f039a1ae423384af127a0d1c36f89a7132a43bc1b8802314f623cc1cd40238966008a1c3c387140d156e25c9212892b0e1c1d9891d077e24421d9c27904ee2e1c7bc8919130e4dd4056839d9d9e0b4c7604397896a02b486c4387970e43040dc42e385c60b8400b8275001e50ba1a3cb8704f21b541c5833485cb4c541b7849511650b8e13c8b8714aa1b54394833485c306e413c81550fe9097e49f880713bd06e612f81b9104e257a12fc27904ee2e1c7bc81b905c61eec4b241b9837209e413b8b871ef2007400782e304be24443e4838684bf097c61287308373097c86381b8842f09e413a8167042e260c707835f133205b41bc893c842f05ac0b9893d0a8226620dcc1b9072e0b940748b8704be1ed400e800f042e02e4170839d068e260c0b583b2868f0e5c1ce81bb042e094c1728243019603a41fb8279003a09d400780b9130602ac7738ecd1a3e0cfc405421783720e5c172824301d2097c13c8277170e3de4129801d04ea003c70780b9068e156c10b85a11b4627cc15a89988ab72e1c3da82e1073a26640b683b3927a1cbc1a4439d8486094c06580a924d50b865c3827904ee3de4170434984c216fa1a3cb8704f209dc7bc81bb05c31a1c4c3421784a6032c1fb827904ea1f3c110885d107620cc20187710f520da417593d114020ad44d341b984a60e5c172824301962e1c12f827904ee3de41fb8275042e383c1a381b913fe298c0dd85a105c21f3c42e834885c309e413a8e0f14c6059c0b6835f06f2255a0dcc27904ea383c129824301962e1c3da82771ef20fdc2f280210f5a45bc42e8dbd215e431417087cf037206ec4fb873d20b61f343b542e184a6199c13c827507ee059c1b386e3117e0b841ccc27904ee2e1c7bc89e8868f09e413a821704a60e5c172824301962e1c13b8f7907ee167c0de83470cce1eb48b7886510ba08840b383670dc622fc39b89e8868f09e413a8347069320cc20187a906d24f44541434784f209dc5c38f7913fe094c42e884f24fe269210bc253072e0b9412180cb04be09e413b8b871ef20fdc13a8399073a167c0de834713fe276c54187370f520db4373883310ca085c11083451edd0d1e0de859f0aae094c12180cb04f209dc5c38f7907ee179401086670f5a45bc432885d044242bc47f834713820d240b58345117e250c7f3855b0a8e13dc7f2434784a6199c8b7885d215e23fc862884f0f5a167c06583f724fe42341a38982873b0e641cb82e504be0e74129824305ca) (q (ReplayFast.packedGroup 6 0x94c1cd801712720f9c2ec83eb123a24644868911048a06ec057885710ca45548e340af802e0e6c49c85d9123209e413a8805113e02e405783030242245470783790fd224a44848acb126d02e600b839b1272244412985d912320ad413c82771ef502be1358017073624e4011891107d6243413c83bd120a0f9c48e824504a6176448c81bb0172034406780f101ee02bc3e2881503da337c00b8023073624e448882530bb2246415a82770ed23e2a0f6c017073624e448882530bb2246415a838681ef07b409b93ac81e3094c00b8023073624e41f3891107d624342ec8919056a247412283bd06d2100c42f882b05b6005c1cd8939004624441f580b1121902e600b8023073624e41f3891107d624342ec89190376094c15a891d048a0ef41fb845301720da41c483770806242448a885d02d642bc110877d05d502e600b8023073624e41f5890d0bb224640dd83e71222114c12982b5123a09141fb827904ea09dc05c891501e23dac6cf8f8d06860882078c25307ee09d413b80f104420d141a08f6c81e309d413b8d91067e368205cc01700460e6c49c83eb121a176448c81bb07ce2444229891d048a094c1fb827904ea383c1af892902ce16841104017804603c41f589670736008c07883e70bb20fac00e800f017209f41cf825301960ef42f285d30bc2176c07b89870376005c41d885710ca20cc201876d0ee21ea41d082ed13520cfc3f48982802f17644c381bb00460f9c1f5839f003a003c05c80170e62008c1de85e50ba617842ed845113461ebc57f44518f6612e405587e7100a094c0658023077a0fdc0f680ef0d0e08842df818b04c224f207bc0f10bb227a4054802301e20fac00e800f0172094c13b80f684fb0e7c12980cb07ee09e413a827708a209f44b289e701520ad42298d131da23b2c110834502ce20244e2439f849e090c4b240f18736008c078824f048628741f2897c81e30e6c01185d30bc20e7c50180f107be0f6432b8a7112fa06f44d580a9143a094c0658023077a16dc81280690e5e2194402857a8e5f008c1de82751066100c3d4836928da2a222dbca7112fa06f44d580a900460ef43f087ff0af7160c0f9439f873626ac00b839f037625f401183e5143a094c06580ad24d50e7e12982b50196008c1de827708a60e7c2ce87790e6e29fc91d84b9150d0e7e12983f704f209d41108167073e20244f1439f84ea09dc1cf816b06820d144ae83891ed9114e12982b500460ef441d885705d61ddc8e3439f80460ef412983f704f209d413b839f1ed6215c110816b068625741c48f8c88a3008c452898a87371d345c3421789661cba0c9c16b1145054e12880f4802f005c48f84a9143d005e1cd8253042e032c0c98451002e008c1de874508a615ec4af89650f5e054a2bdc25100460ef4129857b0eb602a48ed87e5116a218c480926f143a279c39f93e48af7008c1de857b0b6e458c4c5445380460ef452389a113f62854078845314d11d1610b819308a2005c01182530e8a26844fd8977015203c41ee824323b629a453f87e1037a208c3ff945a8e8b114410b819300460ef4128874512c603c41ee897323fa25f23a2c2510046094c3a2875b0152476c3f288b512021f7c1f38a028fbf008c07883dd14e11d6e4c380f113391d1601185b707b2261a2dbc25100460ef412980a91006476a10bc19308a2005c011890d12622464078892d0af60f6401183bd22c624720c9c01d08a2003c05c801704a616dc10b81930e8a26844bb82b5160e2ca23a2c2530e8a0ad48d5895e8e8b094c11d8745107516de228801700460ef4129890d124624c4488824703760ad411d883b106a22dc42891c70eda16da10bc451002e094c10b8a47134225dc15a8243015208ec8dc91da842f094c065801d08a2003c05c8023077a085c3ad896b141a26443d789948eb7008c1de875b15b2262a3adc023077a094c15a8a5b047602a4857916912c9085e011825307ce064c4be82171355064e129827712d6064c4c8445180460f9422847458f425082228c0170046094c3a2875b0fbe29fc52383e313f6268415a888b0476114441a93b110a249fc53447df80460ef456c475b80460ef41298a0d143a0f8c4f3898b056a222c11d8451106a4ec4428927d14251d165168a0700460ef4397c58d22c5085e0548fea802f1cbc00b8217150e24cc4bc824304a6008c1de874514da03c44ff87350376269405491c726f2476a3a2c93312f2094c0658023077a06f439985850e8a285c3d1899513491d1601183bd04a60f644d289ff0152471c84f8856842f005c499872f12f2090c525802304a6269405491db0fbe42bc11d82b507c227fa00bc72f170e005c00e800f01721efc01182790bc209dc3b084670b7e2d3c3a2823f04460eec10b82530eb624344918919273a24723adc023077a094c13b80ad1da60ad44f689e708a627da10bc25307ee24444af899d0196085c3ad4017802e09d40078691135e0aaa4d8c389010126be040838905511cbe9ba8731170e1cbc90949ad846208a4a1a499f80c6419a4cdc0ab213d265e0eb8749171a13d41db49958152423a4c9c9030409263e4a582048c9f028432782cc88a7033412780ad02a6114c07a877123f61f7a4c4c1cb07c6332a4c2c66525dd2606071802492ff0fac0e68ee892f709447154975816e) (ReplayFast.packedGroup 6 0x28a252cc2d10aa9295e9cd94330aa9294e67685210a56154a528c25112f61dd40ee4a4f942e13da526cbff18ce2f245814a4b87123422524c5ff1aad291e69e83e1143d28662dd8539143129163b083ab23ad13a6356852089c70b7c12983ff05860eac01284f7026a138c27486fe94871ab4520c5e521dd28fe6358b1f06d6306237dc61508991bde37d86f70bcd28ee16785dd063928e632584f6942b28542a94a3780f60302517cb4d026928ae13586410845208e16f825305de0b0c4114a29866e0e9418e801b252d0be67ca82f8944f19142f34a259a7a154a510d16b01b20a4c14a82df04a60b0c1d288ab02a20cda50fc3ff05de0ea494b823d143b006c0c34a19847a154440181870bca148250bc5330aa5285616f825307fe0b3c32f8a1487530ea404e9296942b0ea411e47278ec21d9c27b471b8e361c9c27b4a1385724f1a508c229047204424f5c83f0cae0ae44f54a0da666154a505c22d125e1f7a503c83f0cb9280e0df865a940322ac48780a292e716dc4b9808093fb096c4fe49ffa46a154a4fec553246a15524fdc023125e0ee24fcc02f0bda23224fbc65d0e72179a36ecb4d0db927d64a6855293e71ee4135893f0e5527c605880ad152d27be0a6890e93db027c68d49eb8b4e195a4f4c28500961abc1ad89e7907e179a4f2c285009608f4460873693c708bc113820693bf24b419c49dd8f161e0439549b393ba26cc5ab49dd879a0f2c5b749db804603644ed896c93b327641e683cb16ed276e33991652446174c241434f820a0d3a14dc0d907fe02dc0e593af0dd20a6c030865f02ea24b24eccc6f07a22d6242bc673229a00f44a883ff0906215c0e7812b05460edc3c0869493af048c47b49d596d60f2c63249d380b6465499f49d18d4a273e3578338915f1964865865c869f010c1a788af00c127162828de89387061c11e49c18bfa259432e49bf9a7a23fa4b2c6530f6610843ae8964937b17fc32e49bb87fe0bc430986350b4f24fc2d3482382ea208a4dcc7630d4926de02280bc920f008c48349b5853a1cdc0e5929293670f4463449af8a62112a4b1c68924ea19147ca809d12c526ae30385ef0c4e232c40e830493530ddc96b49a59a0a4a224d1cd0505392686131810e933f0d4496b499d809e181c66d49938d12258a18cc03d00b20c624c8d2e5034b06940d8823c863338d404a85d506320b224c3cbdf15e60dc45f6497d8d1e040401e92f1092e14c42978ea51d5620fc810915888a311442aa4907920e0ee22acc6410ab125e62fb92e10c6925de2d5829c92e706944b5c75b017925a639f85ab11fd25962d585e692c7008c31585f70d1e174c2f343198046009414e81cf063210e24afc94b047925760938024928b2ab4561836d156524e679d8f3f08ea3b0249bcf3d1dba0b647da49338572169a498c2290472043a12fc25f143225141b789c48ad716f42b5492d8256061a494c78f0ae1249e2f991e69247318c1b68c0c8acf0ae41f641d39dba3cf416a8f868353159c119419d83a6073c0124149808606740d4875b029202ec0fc85b6923f1c549494287865637a4287828688df3b647e0846f1f7d1c4668185ff0e21247611391b492330ff40bc823c922b199c5f94303861a0f6418149118bfe25b20a4c0170eb6010c0a480ba80c3018402e823c81a31a74068490d875a08f2456c50f1bd121b628788ad21a2080a2e2c20310da1f2c87085c51e1d24260fc823c920b1e9c99e9063232d240e3b0865c9203027411e457f8e6a0f242bf48b586ee249a232c46708ca192c2b7434f820a0d3a115d3db0dc107b611581ec914b08ac4cf40f1845603c230ac22b0c29222e1158992892308ac248442184561082211c22b0845215e1159184907f08ac8d1483b84564c7241ac22b24d9208e1159370901308ac4b4480384562e223f2c22b209506ce11581b28fbf08ac63b479f8456341a3ccc22b20dd1df61158b2a8ef308aca304771845650923adc22b27e51ab611586ac8d4b08ac35247458456501239bc22b20291cbe11594668e2b08ac75b46eb84564642357c22b0d5d1ba6115928c869f08ac1a745e584564ab22ecc22b1205174e11591f08b6f08ac87545ab845643ea2d3c22b107d169611587148af708ac836455d8456422a2acc22b20b1048e115812289ef08ac3cc423d845608f2269c79d272d12b612283c12432444a1d2c3a5061a358a236c64f22f1114e26986e90a49114627d8de88767006c167422b845637721d0c5f31acd054e45a87e502a50e7e2ee85cf0cb108ae3cf822b0b4a16ac1cf846d08e238243cf839f045616942d584c108ea11b46818d32873f08ac2d285ab073e386423b8e04873f08ac2d285ab09823904681847b1a590dd62ff8658845708ac2d585a706ea118c6e6422b88e211d42368dc30b4a16ac681822b1a650e6e1f5820686eb17542ee85e111fe0dd42d3858d0aee32921c3c0091b250dd62ea85e10bba23fc2d285a7193e1604655422b8456130a1a2c4f70d521ce43b5434384960b84557816b050a188485483b286831bac9b6430386ea156455a83630f0212b213ec4a7286109ae36b86cb0bcd088612587a920c907b61fc87c10d5903d612492b719c203d207bc55d24a103c601e8a95004a04049f940d1823a141426c40b98a222242057c31d063e16ca00bc023077a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac1588555232a20b445185ff20722cbc00483570ce9228e6828377053a004c417482d84ea1d842d58a2484bf1ecc15c8694803b3094143801d03a6097c41689a1239a18fc388911f0ab920b6143882d04be007444b91cb114619c4904869504ae1ecc58f48a3905a0a1c00e81d304be225c451938e915f1ecc329821a9147074c9c88369245e472c03483bd06560ddc18f8a2f114605ac4e591cb00f628043508b8f0add20b612f801d112e472c143883100f6459413f82a9105a1efc74682650d2a29d406a8791116920b612f82a9050e4594418801d112e09fc4169489193a18940e943d79a860f5a416c07b00ee434c33880db03c24b5c594880914bd18969c7939106e249c4654401d8d2612f403b828710622a0c3129365020e1a2c25f825f003a20b2418cd9b2506345200ed365097a0074417cd1b057d20b6196832b053e20b441780a323ad20be2aa855309c22e2430f482d86562c02270c8ff09c21482312c0ff020e1a2c34984bf097a097c03b828722ca09fc1548285232a012c33a82990aa618940c286fd0ef20f544f4823d09ee23fc5c7892f219919d6142804b053a48744bb425f850e0a941518c9d2912097c271cc2509c51576237847908d63b6a12fc2a5193a18ac425922f12621a24347862f21a63a949048497243e190c12b825f0aba179a271c2a5291218ac42581d3141a0d369c78d4327210b16487923e850f0ef4159929907520a1c05292770cea0b6c06c911527360a444168831105e211c45b886309c60b140d9911506d20a1406c83bd069a4294088823f080629321a6c67327360364251869314e613dc0b3834d15ea303498a8c10858b0a1c93b939b09c60364162912910f71a4415842c5850e49dc9cd84e305620a1c93b911527360a4c14a8483253209dc31782c50aa5138e93b80d9012a191403f807b02022852143c645075222bc43d8287021a4bf48b084bf0d26295c06c9115052a0a44149923f148a0cac18f8a7d137a475c02484e30aa929f6349929904ee289651288fe94af04343498691253249d41d5801306ee28a64bb82aa850f22bc43d829f222a0a94514864f050d291e01c8f00850f0cb43888c3b189a0a1c2374a298c8a321c74683ab07524a64349868b155922be03f825d23524bf406c8b2a90f729fc1588a7f0c8a09dc03b8c7701b24454339887b052a291c865810f04ae29f416188af115628a40a88a56948f31dc3398645222a09dc94c89c1020e1a4c14a80d910f64e6c03b8a7f148e355c514812318f2058452c4c79a22a19cc03d8a7d14420592523c673253209dc3b08a4711fd31de03b8a7f055219149bd83ab253209dc1ae922f189631ae14e923712ed312e1b18c4b0f061e44815435d87564a64349868b020e25dc27b835d165529fe322929904ee18bc315884b0d1e1a242f3810d14fe0a8c7a683ab190e34f4746855298b305845804b5b82022d6a628c62b0d121a442fb80170bce32cc321904e98971bdc1b14c358dee469a3fdc16b0ff64ada619c389066d306660c9296985317dc32e4c1987c2355a2aec55d1a7907b61fc81ed0d4a14824a4c1ab12912fde04e930697e7440c1408b4297930cdc1d283ec978f14f437f84e98d4a13a25c4c32d14a525260d682a68abb18bc315878b129215741f64b81845208dc0db4b1f963e0fb25bbc09d059d2d6e07d812311552d5629884a09693025c25041a1834203025a1c6130e6d29fe03f825d2352035406b93d9236e24960ac892494bb0e2412e807f27a628443ad91290d4e247250bc83f0cb1051e0c78146937f0c341f645678776159a481c2f1054d03e607c808b0bc91d0e37e88b48e3f1d0c3a38960864f30940fd8201016a02dc9e9891f0e3e15540128b4d026a0c9c29040f18d22361457c862f0c5618cc47882a3054a22ac9999479251230949498d8515f215545a1868f01e2285c48148f18d1e1a449498af90c5e18ac508922311e23d341539277063e26fc53f455d87f613dc2ae8a5c94bf4dcc53e49bf929226fa478c68f0c5e18ac1628a7d11e226fa162ca5f0af6255c37e829d058a4592481c57b107e240a5a1c79307f608dc29b8515257e144c19b4b3784ee282c5274b2ba4ea0ea494c80d504792ca602d8b258f661bd427b4625855241cc3124b1f863e0eea583c0b5170e2532556c69509ee041c50b823c949f293c11e40a387f601ec03f8695020e03fc25e84bf0aa62e1c556892f014608f43508a172111281e3dc86d70daa281a580c92b04092bfe891872b0de60a7256dc0b512990eae32683aa93eb02d44fa4ab5a57e1482556c92f0cbe08f2545c74926051d2e27b883f0e9503063ad80c0950b0ff41168235245e202493b8a84943b004c50e4a898a5e154a37ac615089e1bd447f43ab87560b2a543c6ad21dd2a161dd83ec95071bec90e844c950308a411c810894ff29f46828a5f077529de1f082ab1a0a29dc14e4a7d87da475c64e48978f02225a1bec37d056129e6452844e83b329cc3ad81d894ef0ddc1584a758b561cda537c63b044e29ba539c10501fa08f2538c63b25aa48fc12b8a6f990e175439b4a6d8bde04fa535c6f709ed29a61bd826b0e55299ea0a823c94cb1bcc1bd81be94c71bf42a94a618a422d340124a5f8c8229763a185e6943f4a5c0058081020e287a52dcd3d0df2179a514c5cf0bfa) (ReplayFast.packedGroup 6 0x42e40118645090649dc1a7837713820a4c23582950046273c47f446b812a0a140258023136602dc46c86e91046277a108d0ab04223e0c74485ef119111461d480a3055608b400e80e90d023cd42358d03232a3ebc06d84bd084e44a41328450890339f479c89f91e6d11ae79a8fb91d263ec42f7802d11910ea61ac822d0146007485c80e90c560a8488a86911a0649dc91189070752189456b8257084e42b42408f3b08d63cda240c2d31f0a11ac7c043a99e6a3dbc74984851f5d0e764d9831304ae02dc48786e886b308b4051801d2172008c15882a70c5e18ac3488d030d1e1a244ed922327a649dc48383590eb20c6456b43598d224f4c34789db0d12340c0118fb51f5e0d644f48c4b0c8612021acd3eb0633488c142804b04ae4ba45a1422d8146043434882b106ee028c00e82d7021a1a4415582870d0203a400e80a3021a1a4425e82ab232a08b4540869325aa42e40118ad7136632e44b4422d9e6a3b5c7dc8fb11d2617bc01488c88147007401180a3045a0e2c3198103279e18fc337896f12861c3a116c0a307160074051863300ee008c154822d279e50cc917896f274e2b7c2fe86ab002108b605186330552007416b864507261ee403d80770046041c07f89c106b2277439582910dda1bc2051c07b00ee0074051839d045a0c6414f911524ee42ac68190b90d02097c1d488310c4a34144248c251059212607d810121a63a949628b0722b120b69c783cd17c50ea679a8f6f13563eba18cc39d014608b4681889701f6040403d8077003a42e401182a9050a012c18c89fb075220248ac8ad710910ea68b282850096225c635431990ae0c621a6c3d7162e2bd41b68b02845b0e7407d8101014601ec03b807f003a42e4011862b054a0a8c88a92771a060d341fe880907524564060822d120e2124312882d175230949c88371271d21267da8faf090311ac7d9434d873a0a8c88a9277054a028c00e84810c4a20b44188c25069920c66cd82d31add0d3685c807f07520d32416cf3305a63df2312cf3d05a63e1a240cd031f6a36ec79a8f6f1f5e0c1440a87c707524bc48568fb109023eca1d4c97d21a50e761ce8377003a028c49b82d707520e74322807f217220b415482910c9e321c7528e8d0c490ea6151911512c50e7600e82d701460ea4152829f10610b5e940839d05b20b5c7964831a22a097c322864f190e043c12b90b90e2226cc2ae8fb48753028c498801d00460ea43c0878d0c82225c815862b0bce1a94271c6b306690ea600e807f105a028c8e58023075203649cd90c3199e095c2718ea5249621241db83131155138e85c825f069a26cc7da43a9814601dc41883a901460074498807f2172008c31782a30af6138c8698ea5092e190c4ab4831803a028c8e580770c8a474c4c983a98552097c4d140a38206028c1c9d2991061028e00e90b900fe028c14f9115020612fc1d4839311e2155494088a3136523c608193650c9e0afa1c9c10326ca12f41c943a9803a42e403f80a3053e445408186930d1603fc08384bf075227ec2aa928115ae228e0838103004624ac95243a980fe2cda051c01d0d261a2c34880ff020e12fc03d807700fe008c15482850096028c8b29145052a0a444e083a90cba173c19d83350de2048c1d7879e905b3e7476a82d91e651bc619d89d706690ea6349868b0046194c46a8a2481470074081869105520a1402584bd232a4d94349868b097e01dc03f802307520a641d586f1107e13dc32e882d0aaa028c2a99383219920b61548285009603fc083807f0046282c53346f180fe298a1d5c6510ca6235453543a9850a012c14e89771a0a0e4e39e835d8d420afa0c8c7610c821972078c36b1819007600e863301e201fc1c982b081e300743199349003a03c4081819109c103c600e8633269203c4418801d06ba4f3c1c587910c66281c4b7435d80ee03c44189165003a0e2c1acc7b90c6609fc1548aff0e2e20fc4e040f1803a1ee4319864501e204349179135279e01dc9bd87910cde505c14e92c881e3007431980f126910a1e92b8a7081e31a2c1d49299003a1ee403b810701fe08f40788381053e44541d5927509ee006c378818681e34a6400e80770d1612fc32282770f7218cc154835d1382296414894651442287a00ec0f100fe4e64078801d0c56212c52e40f181e20074143916511460ac4155835924464f4c12f82850096247c682931e86b303c445182ab04ea00741439165097e03f408286930d1620b4682835905624a4c53b91d6905b0a14025882c882f2e0c20b48a3803a340c078869114220c9c61280f1003a1a2447885528eb327a462585678c860dca1acc0b503f602dc4f240f1850e00740788359070601ec00e930f050e03c41ac8103112e03ec0808077184a159c34a87890f662e1c4fa8b1e8acf040c33884e1a15a340c1b94359820603ec080807b00ee09fc64e82a9050a012c44b9165261e08f427087b31a0a0a741ac8a8489c30a14025889722ca1a5433a880906b2159a078cc25054a0a8c506807b003a4c3c344868f054a327431780fb02060404078865d0c82190c7528a4f1b6e0d346e840f18d120074681862b0ed21d642a9855501e20804270401d850e459400e807f2352043406b86910d260aac158837f0ce9007600e810d0d2612fc25e86911502458497e828722ca)) (q (ReplayFast.packedGroup 6 0x740e781670522198a0b3c221222a0a441108167039e44549cd867322ca0a2464e801d05460a4c2a98287099d059e11091150522073c1109115050a03649cd87130512327400e82e509461554149886900d21c3c0b38380850f036438983ff04ae0a1c8a6894c82cf092c4ce84a300d2041c081807b080e059c4a58bcd173e4a941de82e085cb073c110939b0512327400e862f039e08849cd82890aa6155444b9165193a00747528d19224a133a0e7c63304421ee488a86730e260ffc1448695228a27044ee94650e5e445406c916507fe0a2414982b1020e01ec0e788028443309400e8289193a0d1c4a382e50d220d1c144801d0e22212411082e50512327400e938521a60c642138257120d0c661519333092d08861a38289003a2b9411084a30771059e0b392fe84430b9411086130631088600e8289193a0d1c172862115ca198c4828069177a08845cc490585120a9a110c221120a2eba18cc2a3063226bc14e486985120ac23a5cae507732ee45de89c717310b96144834705ca0ee425e84bf0d261a2c1588d05232a0a140258059053a38e42a9938d0dfa4dcc3a543b985120ac461283470512327400e89470e220d1c144801d077221267a28ff10aaa13ec75943b985ca01ec1dc8297050a012c13a8289193a00749c280db1012241a1dcc89705ca0a141a38289193a0074424810d244649dc5728bab177e2ef45cc82e1077a0f0c1dc8ba490930b9403b89a28e1f21245714381803a2b921a3c633068d0df608380ff04790d1e1a382751a0a1ee4142804b05121c3c14e805905610d1e31982e585120aa20b3c16722610a261c48383051108b63d98285009609d411642a194b613da144c37705120e2c25f84a306d20074172428985120a140258347070209742d5829f05420dfc8949223112e03644bb92370e6d0d1e14487c104c60a7c150837d20be488c1a391cc8b570a140258059244601821c0c289050a012c1b4801d053e0a84086922327a6225c43487b321961a542d5891f0ce20a741c08ae517222eac5da8bbd0496451c3d4926890d30a241508897053e488c142804b10d209949cd87bf06ee29d2434c289053e0da400e8377071621a496b92e9099d21a600e90d30c5f4e1417244e19d4a4824213943722b50a261c48288864f0ff43d983aa85130a2488a8369003a0c9c94a82a506ee0e2c2708c25244619440868e35167228449e9891f0c5e18ac94a801d10d22bac5cf8bcd175e0d0c4a88b2c90d3488c328810d1c6a2ce4310801d15ca09344344951a7a6488c08683eb016a02dc01180250bce053418b8a2e90d34a5400e8bab12d20b945c5943727090c9e1bb8369003a0e2c1c1832709c3128c25f82e585ca2ee2193c28907160e0c152801d064e133e5728bbd17322eac4be8342864f30942aa810d0c5e02dc81c922314224f4c38a8327099d0b965728bbd1732254412687a7077a0b92257c3c9095d0a26155828904c60994083825704be0da400e890685130ddc14444a5894a007a144c289071612fc251836909c201a400e9295177a2eac3d489e489c312fc25e801d094601a41b4838309c22b444348407880e05ac5cf8b9726ba2e8a434cae315d6264c434440783321fe4430840710932e5c5d98b27175d101e4ce93391356101a270cb87020631642aa42898512138403d80771d4a19c48ac8695286e1e24682884885130e2c03d810f24120354917801d0d021c4468d89f5235a30ec7e9846f0aba3ddc2f782890c4d27d6843920b0d2a1ecc5c38d05121e4a2436e49e595ca2e649888bb8851347a414449df92e24b524d5c9ab175d24a64948bb893b70cdc1f0831c920f2efc5dc89070b222cca4ebc0b5016e00924e7c5871781272e2a985550a2a0f524e1c18315b526be949810c86330a8c18c4869935e270c43446e996760f3c5e9416782ce05ac3748b951745270e2528ae6935f163457749aba70e2f3a4d0c14d02ba00924cec7a90f462f4a267c25702c2133a4c9caef079e2b324becbbf079e2cca202c7a90809250e0ac814b0049200e378823d10064d02377c9430dde06fa4b4cbab177a2abc5cc4963809616aa4a8cbab25fe2ee2494c01f1755246e30a8a78922f144448b4907975637c45dc45878b0e4cea478c5eb133923260118209041600fc4a548a383a215b242bc2311251133e01184cf040d10e6186843887630ec4097831c906346ec968436787fa2304012823d025e0d9a416c64f0b661a82411cec31e9211ec7a5475983a2525a335c0d30cd51c3e379883f14d1042e085943880231ee484380110bfa1caa37cc12302c91bc62db89c28d570c349d0463f8f522d7a312c3711805121623e84791c99120637c861e88d73b947a182d51f15114676c8f3705aa3e021ddc3ed061a0eea1d4c3ed063e2a2a1cec60120710d6645289af04790b4e12e8925220d073e04e82cf059a073c3398950845b0a641d54211842231a41e38c2e84230f341df8c448147055448d401d814600743199348803b11441d480a305560a14025822d003a42e407486811a060b4c91193d3112e0d641dc8ad70422095c30e901686b3225c85c8023090649dc1db90cb07390b4e11683a91a06114405182ab003a03a434084bd232a0d64108d0ab09020b4c108435981460ea411682ab0d26041407e868b08a20a140258359003a) (ReplayFast.packedGroup 6 0x7ae0f481eb1d791dc63ae87630ee12ed639b82aa975f4b5439b45afa03212d42588abe82a7054c2d74bad9f863f2427f8fc496e3452468c8fec94ff3c644adc3850a02308a2d3c277052a0bc42d3470f92b612c461b457d91be11042fe8d37278e12821cccb710afa0e6202fd149232a1c3c02f82f68acb148415f856514fd2ea614882aa97472e8c8ae8fd897474cdc76c84771db92e86142804a973f4bfc62e4b9598ca32bc1e78b6a971301742504b878aa6145422385368cff19fc27b498181be26025c1d16d0d812df602e849e96e7127c06f8c1e96bf00a43aa4b4982561e7a3a8c7830ea12d168de86a0967711142404b378cce466a33fc5ab0cfd2cd60098c1e965f23543b54b2b83ca3bea594c84f0be617bc8044af596522bd45954b2da3d62ff2595cf4f1ea92ca67b38f611ea10e665b88398964f3c341a2457d8afa16545be4b1f839a15b2583c009290d2c061d885aa8acb04c42b24af58a1213f47b14aef815603ca573d04d00a52b8e3c587910f260a8256fc643292d055e0ab90f8959b192c851496b83fa25aa1d9c64d075e0ecc3cf4923924632a2522cbb718ba2ae46498a4518f52ad6117823912352abe642836d180d2ab65a2836d16d91de60bd87788e934afc3a48c20954f09841404aa5914a08f404c802481db3b5c7da80ed1d25285637b918c9203026448045d38ba6285254eca8b0c9e3a82506c52f141926ce7cf8ed508fa3ea24bec9b312f927c64f88e0a95332e6456b8bbd155e2eaa10ac215089e004c0718c1f209d2a3660d836b18d92a161b78371180120ee295883a9503032c4224a7f891608f253ecba115c9138e2718a5694f314ec274925494ef02445a44a719e7a29be6f48fc0938f2a345538aa5138e2a72535d40318c5299e56183711525297e54f8aa706e22a324a7c227129e0812496c09b04792436496890c94bb053c0fc88a50049139e273910c93b7276c19d46db8d9a1b6c2f344f18d5a13c252dc6a51815295e19a92df0675293e004844e949b02c40568a98889346542244a45819a47fa51cc01d098528be3088a7882b3056411e4a259d223e92510c6eb0bcd1126999844921aa18641b24a1f8cbe24b217fc67d05fd285e00e80be85ff039417f4a15a3ca179a509cde91cf926664cc8f9e941b13dc30a86fe8d8f04ac18e412382464eaa360c6c70b861b02505c921093125064a0840b18e63312503c4b10b1a32ba4fdd11d0ed50e661cc8b7293b327645e28bad079e2cd24fcc7630eba25b24facd1920a9279605882da937f008c1009490935f16f42b749ab83fe07ec11e417d87fa04ac0be412f99e204ae095812e934f007432d499d91fe196a4cccde91e65265636f833a8e5717f441f91c88c8f00d423141a99e2e13f478e41598352056201cc7b10e5500d63238a38806300c401c80351d75264e30492c50cf20b8a4c5cedd1f9a11d47ec49858b1e2dba4bec97d175515766478b0d17ce30242ae8c5c93071ec43b5496d87fa29aa4b4cffb1df2079479449639d823cdc2398f3a92ab45248728fec882b1bcc20a4951867626fc19b42878c9a498414382ce929b34641c88d288d6f1e3435b89208ad713942b5493d8b222b5248fcfad1e26143c7cf43e99f3e0fa4789491187261c9c16b4907a52e45aa0efc33b03be0cca482c90b05f900c676c80311e2d23fe2fe8763142d1c4e3898f3091e73b547d184751f51237e2ee8cfc91af0ae4393486d9f923f542398ee490d33e8c76a84731f3d21263178910908b0f2c4ca4835894e26122cdc5810b35200e317896c8abb092c2ae44e1812213823ccc02312a9028e1c480a285df0bbc537474b803a284a389c03910d916d63d485b486231bf4188470f8c5e23ca374c24721691ace3da8c2687631acc1d8462f8e26005a30fc6530ca2007400b85e68b570a144b1441d883a478a2aec66711ad1386009879883eb00740fa44cf8796237a25fc3e1108910569e08414897b144c96144a59e023c4416a8eba88df15742378fcd08e63b72213c6e917650ede18d83b6880f0d8c9e088c0877332c458c837118d10eae1b58c16870331bc591836b183904be097823c868f1ee439542d39f3e11e476a4289956a0ce2143c3af0671073e356856a82cf01ec455865f0bca14da0acc5e51069052e7228d3a803b00740b38289029500761448159193a00740e78221977a2eac1b68b9882b3088434882868297097403f828102f20ff49ec80a302b2052c060890f2351028e03f93d901450a1e144816700fe4f6412e825fa252035406b89251239088600e816700fe0974144827f055e088425f8427193a2eac5dc84a5176908860b3825d051244a49e985ab01aa0b4a0e7c63302ce0a2403f82b082cf0a2464e801d039e251c11081cf04be059c1448c9d003a18ac344822d064e4ccc011893d134e4f644c58999077a38f2110c1cf051200741108c2502ce097c34481cf0c560a2464e801d15ca0a1c1c093851c020d1a1c0c25f0d12073c315816709c2154c1148318850f008c4c189a713160ef41a1425f82ce0a24143825f097a09fc1fe87b30ca6194434583ab0dee08b415793330c12187a12fc25f02cd0d1e2a983198ca61ecc47f88d51a790b9611b8536850f073c0b38289003a097c110c4a3097e1d2a0e7c28902ce18cc13f86ee82cf088488a8289193a))) (q (q (ReplayFast.packedGroup 6 0x4161328108818300744bc8105014627fc011834f04ae03021a7c0a300860ddc00e865b0572007497182ab1d364faa060c04327a604444f780c0820b028c00e810512f20aaa082c10501fa0ddc00e8971069e196c97193bb0e6d27fe19580a381461ca405189b5803a25e20c3c1db0e2502be03f801d162a12c458940a3815e04340518d03030d19fe63183cb16d1061e03f80e9121a19fa051c0af06ee007497182650186028a031c063030d24361c589ff149519fe743884f14250eb67ed8f3d1d2e30ac7e540af803a4b8c1cf82ab134e0ae44da833906ee19fc26083ad13520a74a218013002a307c32780ae875b00741cf82ab1512269c15c89b506720ddc149916b075a0124610801b06264a5a1d6c9a7057245ac15582930cfe007426080db136a0ce41bb807f020a120c1d6890d14e62a2433f92a714952a264da833906ee00742ff83750c8200746a892e3073e0aac8a2829d0012005418e8c0d259e4b524dac37715da007415589b500124b5ca2e884f01d22a22576c01d0cb645141ba867f0716235c03f8a52936b4e9c14e861b17c519fe00e84bb0cfe2bb4914865b0f6a4b8c1328377067226d45d782aa936b03f415589b516912bb600e867f01b209945d4865b067204ac88e89048cff007425d865b0ece1d84971826515da4c3400e82ab25aa19fc1ab873695db007432d82ab15da1d9c1bb83eb252619d2576c01d0cb60f8415c848322d511b62368a8a95133a1c509cc4b142646646f48c2b1f790b865de8b9917560b84572442795ca109c7c4934f16624d1c5cb4a4195ca2ef45cc8343175528be00e870e91e300ac4784a118a5a290238dc71b1511249620d805126a5210e03f8554877f2edc62e8c39077e09f2051d223176901fe051807e8c2b2ccc5dd8b91233e2eaa2b4c615089d09f6647827d18b90e36025878f046215bc1cc8e071bee394c72d833f1085097e250809f0ad208ca12ec4ed0ad906865cf8c8c81ab036c0d0407f80fe03520d0c01d0981035612e80d504be06840888a1127a60e3449241a184be2bb431687250e3228bc06a854b0a8609741538285009606840f0825d003a31e4260867d18e642244aa4aed856228be1c6825e924b247402180c084bf09741c493d904be035407e8389145e0974153828500962494887854d15da25c4822492587120a9c142804b01aa097449281a180860682492d399003a0e2415386130c6a17e406a8a2f2552188412e910720a20cec19b817b077a13d46028b5c836f0b745b140d584ba042406b80d525fa0e240db93d912492d7662e8c0916c62d746484cb798ba30241b68c90982732c4634836d182509f613e8c7a968f4d9c19d427584ea019401245918b222d1a65ad39f2612248264ecc6515b2329a64dc09f08cd31e6142804b0502440c39b49cf8cca46722c3c587139d15a62b48468947717dc26090972772128246ac02311aa260a494c22112510eb604e812b075a28ea63bcae30a6d31ce0708b7094d32dac2588b68945f01fc0ad8389220e4f4c0ad83890a92151c29e9103170209745178a689327040c96289930bb6087a534c01d04ba130415882a70c2629a431a914912aa17e49934c6da6321282635c01d094642dc387472b8f161e043954a2f945e07841564c5996d2318c3628c9e965f196c9718b2e981b196c1cf8d51181931467718f4098973d046f48fc6890b4b8c1cf93b90dfe1c9a23bc4851a7611dc6974bcf98963f12509ca131d29161e2c38593179d313606e864325a6119a4b5c0bf008625aa389c7131e6e3c5c75a8f988e2737a43898f42989737a479f4c4588ca15b261dc50909fa3f82551c0cb01a62a8a4f3c9d10dfe279a27cc4f90a4128363208a0d107d1c4e6f487131e0119fe41f867e97e72fcc50a4c358b560a725f9c9e918692f1e7ef85031fc52cee46985ef1a1900163ec800500e129a61518bf28fd31fa453449658ca22592225d2cd089510561bd8414920b1ed43b5462f8c5e2412519c679167519263d1945685df08bc17742f38c920bca4aec27912b9289e13b8a269433005c00e8a329403151450c49fd8f062f1a4f5c01d13d503e601080f88deb1e0c37a49c184aa27f20ecc10503b126ee13a89c08c7709d44dd434f8c760d3a14dc0b5053526d61fd89b4901301ec50045798b3e15e21fec3fd10112fce5c08bf2986f007462841ed8f8207b2534c6f314d1259613a896493d309e44f4419386d6064a618c01d1ccd0be617e82f9045e43ca612c44111be200a0afc94b0411053e0af814f004925a60f48fb4831b06344b444f9840e071c0e684f89847191499791d29843447447b439196e20e444aa4c1b9b5202fc900831c93eb0ecc27b42ff93ea0bfa496c92d143a307a56fc7b51e190bce1798c86925b2b7c4968c1e982f0a4499947f78fee3ed2571c78315c5303659c831c96eb122441d4b59968e2dd41b68b5891bb05e437bc6f711b92ad611c8797209d215e1138ab4839f175c42b81ce980f413c24d8679089d300e3da8b2e831b07ac0c64c019fbe3c7c2838fe297c71c9c2204bd3801a3a2a594d3210aa1213e594884f1eaa17ac7a941598a5a14ac0ac4bcd806630c25e2c981093d2a9604e8aa4978317bc68e444b802e362410f40e5a5ae017e8a4805e81c34fec07080e50895017e02f91950b964cb252ec1fd14b9) (ReplayFast.packedGroup 6 0x1c841d4892107620c5c24a43b1804224843c8807f0a9e13bc18b86b6875326d449883910042006c17183a90bba1f943a08468875324c417189610c961f921c8c9b50c5a18c41c888ab08c224fc498801d126619521c8c5e1003a19621aeca5515ee17dca278957226d0d5e9b48aea86ab18c46a8434f803a425c177810325760afa17cc72113690bbe00e86b30cb508ae2fc822a85c301ec48788ab012a44ca079d03701e50b165948080833f18ac01186911a6e0dca031c53100c5061e96b8b7d0539058e5d1805d82c6061c1c3805d00960a141c48a950555061e02e804b050a061c9b282aa830f01740c3832b045208c410289f10115061e02e818587f608a411883f904122b5c6dd405d80ba058e348838b12f1017602e818500ba0e0c0b183770946061c196838b033e0a7c0da92e5249e49d4162418782c6017400b818709860a7c0da838b0aa628cc265868b0631061e02e8163033e0b849b281b525ca0a7c9279275149613ec427837709460bbc18f8187149613ec1c183a9082e2f3a177d27507060e2c16242e1836a4b9414f924f24ea0e2c1c1837709460cac162c2d71251067e261816380ba058c0c2c03d070e26c20b1c05d002e06d42dc85bb17a64b941c58163111607340c283eb285a082c46483450aa20cbc3a8932082c701749b2801702c64b8c1cf819f1a6e0afa0cfc05d26ca06d4972829f058a493c93a838302c606143a6838b17a616ec2dc83770946005c17081b700623a1c1de83e105de154415f8b750c2a29340cf8ec085df2f4c2dd853927c21592170c32b0642176456f8c52858b058c26241b793f60ce20c2c65b02c712e402e9365036a4b9441741058a52120204cc3870bfa131432d92e311fe4ee42f884a080bb017404c838906ee292c83e86d10556132c349868b0bfa005c682865d0986289c69b8641229203945c48976813301742fe832f065a005c39185b907120ddc04c86df0d9e1d742a882ab12ca16ac9dc84c50cb223fc69b8a0d0a56061204cc5b90bfa0414210868b0dc2341404c41058bfa115c9e38441013314e44f3406181822dba02ec05d070e02fc08284cb09861a4c03083df0906452415583770ce901861bb805d017e026408284cb0d161a4c261833913a20e241c582ab1496154c030816324ee0ecc8928b70820b026402e8d03017e076c06e831f1d0e213c38940dd817e16ec92685b91b52081c19c8377063a0ec43b58e3880c30e1c8a48c1b1345017604c82ab00ba1a4c345806107120ddc1c58a4b020a012406e81b7002e130c2908b8f169a2dc44c08675166a12820dbc3891219037604c82ab00ba1a4c345806106ee041406e41859fda12841178227046a2dec53a4163933e017c29789f4820b005c2ff945d02c6130c004800d13a20ce407a9149030a0ec408240dd84163a1c4f88ed91bd23b02030c05d0d161a4c15580990b7612e41bb838b036e0b1415f89ed01ba018433a42c581320aac02e8377071606dc25c868b0d2617fca2e842d0a22064400584fb0a7216ac27b8d1b0dfe38e43a683eb1cbe24e44f8819e836f12e43458693002e0b140db82bf0512037441642c5867227442ff945d085a03d40068539030a2c044f3405d899602641c4837707160e0c02e85b90cb60e7c97184c50ec20f8416282e109ee122415f42e189461bfc29585390a5e30144aa855c858b196c2ff842d0a72121202ec5b90b760ce400b865b25c613145978c750ed61d442e683b300b906de1058e87036d09a6519831884bf0fd41f88bfe833f3b943aa8ede814f3ac40538e62830b0ce44e8831d0ba643a468241638bfe0644a2e84c30012002c4bb8c19229103d6513861b13e9026604c804311c202941958137094625ac05e80bf264a0e1c11a819f02c247140b186930d1603d42618b550a9d03d611a914b26de1a0453d80f506f614fc50e40f5909e08d411283690aa206140ac82ab050a0a7430180f52156189c465881d04be302462e8b0d04961fec648425f95ea0c145d640f595ca2e445508b99177a2a8c07a4163846a131432d92e318ea31b20a8d47f082d02660a884cb065616e40b1876b0c821d4463a80990b7605441bb84c525c60176155914901ca0a7439b805d04bd02662dc85bb108206b4190832b0c8a4a8c0b18c750ed6308c39f8b77059e004c9f48099140208f41aa82f882c7196c0a8c3210656128c162815102c60b5c1bb838b070624a20b1c4c30ca2194c34580171846058c927806512a62c920a8c2c50656128c0a882d7035a0ddc1c583830556292c1428161084e0b820a8c38b02a1058e261834f0722321a0a8c2c5035a15540b1815102c2154c34583210656005c1bb8383055609a41778357069f0d3c261435784ea14c4552434f89420e444a642c590820cac25c82c515be0d72162c8410d1612e468283770556313415f41f58b76018450041718716028a084c0d91e9a125431740a3936a028a082c4f706ae25da060c5990b022d9a051c0a30656008c0608105029a0574162410581460c841bb80c100fe007408293e9160e196c97182b905564b5414e8171120d041605180c10656007432d875102a2008c0b1890f020a0424971837705560a7497e81510656008c0b1890f00fe2e1c0fa4109803a196c15c92e3073e0544195802302c6243c190884922d64b540b890e5057d)) (q (ReplayFast.packedGroup 6 0x4f3c2fb868f003a005c19381570aa61544472922b0a3225420abd07313d24cca07ac5610c563f642fb86890d1e007400b834901ea2fcc0bc8327017222448b3947f02ae105a07ac5610d124f3c95d903f123a2e04344868f01ea4eb42ae8c3281eb0a9c2fb86890d1e1abc07a8cf5077d15861bb838907063f6481f8d0303d61a249e78a4083d70ef40f5820b1665157628c8a5a8ab718ac1e945598bae42644f6856a877f452c1df829c8a634dcc0f083608a5b09cc473418183020d7a28bc7b915fd130660e836b18dd05260a482c5814a21046788dbf058a35bc01d8de31b6a37642848cdf103211c44668dc9074251ac3a78dba846f00743cb8789046e1a5402e804b050a0abc1c392da846f18ac319801d00960a1411b879704721e2411487930086212c9928949209e16fc2aa85530a2a14dc1c390ec858b012c14284c1065e145c26087210a3a0cbc2fc804b050a1e4c02182a7035613bc162855501ba4b0a28bc021054d130619784c089df010c0b28bd30042040407d812309832e84154449b8a36488224ac299142909e62fe82790ee112160d58bd3152a15549d5805700aa096c484406d8bee110403644818f7e44d223fc0e125090bce24c82f3093511863db8410885f05c4158441184c610420cec12b0f3e067437843c7833a43a203ad17b00ea1e9433383c70e6a10bc3828560885f1cd43d29143119e23bc34187090ea510b650e8900884f1a747324425957231ec2548a44842b0854210cb730d410fd61e9876b0cb90f4e32089f6877f18ac1584073909a063c03943b3808a0f4a1d8c69d023a1c74466917102861b0c3ce818f084901ce4768072875f00ac3aa43078c5221e45ce9251060e38b21d4c03f035639e201cc6f300710e4604f8990871b03742aa40ef849e03ba1aec3eb0d19005600b800d002a36a44c74355885a10bc2e58a4e868b14bc48d42099d1e082218bc6df062d0b962dd803d020625ca06ec3eb01b908265fb820481bb082490985bb0416081c11881c9256a0b9400e865101ba26ec02e82a685cb484c104820b0b76081c0e492b504620d54172817106750b96104820b24260d5468193630b76081c0e58b85038e08c404c82e527621ed43ae88ff08461b7c03f83450aa21bf41ae836914fe0efa1aec35d069a0efa1aec34d07d10d5690984c50133082490985bb07d6081c118822f041612ec2ad82e50132037606e833a85cb082490985bb0c8640841cd420985ca484c32190210b760d54856820886ab156c1cf82e52426122c2ad87b502120d543c7885886ab0b949098643204205842dd823d142240bc968820987d608221a7cbad18762f1a18bc6d50aa10b960aa816105ca0fac90983170aa21b544c189dd0e76335218bc16102aa0e2c2a842e5a7620fac90985bb26fa0d3c011815d0f6a0c5c172832f06aa1dac3a88b2f0976243c3c783990a6e08f483b89de85cb0c5c29f93b107d6484c2dd937d069e008c0ae8155108243c41c884bb121e0e341ae83a90f260b921d4c399047a25c41a688688733008c4e1902286bb484c25d853f0a6246541ae92e325120ab21c8c3eb062e2e1429f802302ba484c2dd937d098a260425084450a62111c91e815f12d64b64a2782ae862f4ec41f592130b764df41a7801d0ab60d5418b838d88920f5218bc01d06aa0fac011815d242616ec0aa87b50d161944329869115c611fc1c68209046208cc18b84e2871b007405e92e505610d5602e9212869f1ed428a8517164d0c5e28e875d0542108c2a840eb843203ac0f942f985ae0b7616e8b328507295c19a8313075e23da13cc7b30bf21d74328868913722882133c67d20aa346417d425d9472130210fc6510ca61bda0a5c71f0fd104be12586e506e2389a093cca71be23192084c643114d008603d89b50c6240e401040f9974e221a010c01d212e00744da86310c5a03e4010806da78e1564036402181f200741a7802101fe26d43d88bcb1476478441f40f9936a18c400e876f003a0d3c01084c10f2e510c24b80f9020608c46df89b5101214ec084825d0732052a084c02102060534a1c40f9803a0d544da40638212153a010c34f054a007401080630e1e3e92031c2a505460d3c4da802100c648bc2d8879b01f203c40e9807f14f903c603f801d237e4ff41b5866d00fe007407891be81f326d403189310c6218b400e8277144e1bb449988de80c726d43908063014a00844da86310c5a0d3c15280f9066e09e404587190e4a27aa07cca2f00fe01ec73c807f01f604046e8812309f61c0473a8fdd1e7a3f041418fd680c726d415282f9016a040407d80a500ee01ec03f841500c61a9c0fd808b066e08f413c8a1e80c7008c19d8335024e22aa01acb83124d00864da8721062e02944da807f00ee008401a8797156a022ca4e821f137e14ec24b403580fe0a9415189b50c5a0c5c010803527a2040406d807700f64aac01280230e322be498789ab0de2018c2968267220a0ed201ac101014a09e467892ab1155008618b8101014a036c09780db00ee0c5c080801b014a03e44da807b0c6200841c8949d092e197c29d91e105c600d4495814d026900d64da872500ee036c080801b014a03e4380834f054a00d41c68dbe806b01dc080802100f608f401a875887231e4449a86b6862f26d4318834f00ee01ec1c8801b0042) (q (ReplayFast.packedGroup 6 0x284114829f01460a441788063020e01dc03d825d01460ffc1118645073e0a0c3b0876717ee0f84393834512a908a603181d30145028632d80a10145074e927825c80c7028c116865b00c6025451b80a187fe088c322817105620a9c2fb863a80c7028c03182c30142492c517898a80c7043405191cb0cb60364111864500c6172c2ff81d3250a099c963905a83a7119c237406384ee0434455929700ee01ec91791cb01b20ffc03f864502b6074c4e986dd0b4e08a418d8cc700c5074e39f83ff0cfa074c39383b71005028e32d8d5123a60f8405185ff0446474c39f864f24ee31d4611876b0f6a01fc190890d2886097423740a38b96028c32282cd0042474c009823118460c3414e82a884630f848e940a3a3a61cfc11180a307c2260a051c23104461914166801325322f2c971829d01460ab2118c645059a02749aa91d282b72b8c0ad422d84ae196c116927723a60f8c873422d8cb60fac06c865b04ae088c3228277254631d4241829b05f908a606c862e844717f46a8421f8bfe0af210dc02d006e39ca10acb13152612dc58a41ff83fe1e9c3d48c6283ff32a43d78c6683d719e424c861103fe0e2c33c8499088a07ac6f38679093218440ffc61d055107b619d894324b107ae2e58679209e089c2ea8cd883a7493c30e9284839f0ddc19b40998cb613142658099017d06e624390ac833f067c2cc858d16d1067e4c28caa82a3181c59d40ed81da194c8b380ad003a0ac402e916705560ac481c80090f66007400b86950436432c36693a706a2245a076c15101da063600e8162830f007400b826882b724fc2a94151815a0544345815b0ec21d7439f82a9045a138a0adc1510d161ecc056801d05620aa414285ab0096187c43984e882af16ac0c3415181da2e8a082c20b05f103b60768237003a02fc1188229073503b600e80bf0ca619443d980ed0cde0852076c01d017e0fac076801d0f6602fc0dc8d031c3a0e1c3298651015a005c10389e30396252c241803d229604144fc875d1451041610381cb002e179c29084f9020a0a6414440ed9a06007470e80bf1b521ecc0ff80ed0da63c3453c40ed803a02fc12a8227002e194432987b30372340c70e80dd015a154c150875d1062270425084c3115d02b6076800b0bee40e43158691003a005c05685670bcd02b6348868901da002c2fb9039003a005c31583d302a238e434785dd12da02b43198dd1063215ec2a9854d02b627f20a8c01d002e17dc31583d301da002c81c801b002602b434486911966088ca3c8bc51c72087c59240ed815a18ac2fb86890d221a3c00e801701da0f4c11981510bba38e40cf815708d2063465981ed209e3abc5718856831b1774234801d017e1a444c541578d1e17dc31581510bba08cc71c819f01da02b431986890d22007400b81cf213215642728b8d02ae08bc118849f092207aa0a8c233003a03b405f80170bee18ac1e980ad0c661a4434785e7144e187c32182231fb2074c20b815116662e3c8bc8515031a0e3c1f64233803a005c2fb862b07a603b40568233144e187c11f8223986e08e4111423f803a02fc3488fd903a6161a119c68f015a18cc448854d003a03b405f80170bee18ac1e986890d2234f410fc4771b7d03b605686330c5617dc344868f003a005c1e980ed0a9a224410f89ad1a7a08ca10fc0ad0c664b2c076c161043e03b4119c01d002e17dc31585e70c861a441b942238af6007400b862b0bee179c32186910d1e30dc659822f044e0d1475740ed8bee18ac51380ad1a0603b461b80f5845e089c10240ed9a061a440e980f501d9087e2fb862b0d1e177471c821587d6067a0abc5150b7a15642b78157045e2b8c24f855303c225220f6c6890d221c9c2348ab483d707b45ea8520833f007400b86db07e902b6319862b0bee1a24348868f003a005c1a485bf045202b42a88319057a1a44915801d017e1a44056889108dd02b6348868f0b7e08a41118b4f245618ac344801d09f614e4056819f03d61ab4352821f0e9a08540dc82331fbe3b847f18e9916be3cfa119d2bb08dd087e348868f0b7e08a49158b4f044614e40cf8e3903d718cc31585f70d1e007400b85e70c3e08cc41f419f8d221a3c2df82290c5617dc344801d002e067c3528c031c71067e056862b0c3e08fc7db40ad815a07ac28c86d1033d07ae00e80170c661a4434785bf045207ac3c580ad043e38e429c81eb015a007400b86330d2248ac31585f70bce1bfc05f864326b640fc237423f8d222d3c915897c843f09e448240ad8c5602b410ac5390d221a3c2df82230bee1a2400e80170c86179c84c8214815b07ac29c86910d1e16fc1118b4f245618cc31585f7015a08ca0dccd031c3a13a2056c53903d60c9c348868f0b7e089411f8b4f245618cc310801d002e087c61883e11532262c05681b8864f1a4434785bf0f16088c2b883bd0dc6089411f8b4f24560d24319862b0bee188400e80170466087c5478ab3260a2a6c2c18ac684671e2c71c8d5707761bfa0f5c01d002e1a3c34885bf04521a2427b85f70ab5055e2de82332131054631585f7003a005c2f3861f02a103b63158689279e17dc347801d1a0615847ec81eb02ae0c9c4e385550a224aec00e8017144a03b41ab8663214243f41f38223135e2cf2193c8e52456198c5998eeb03ce3c8a0abc62b0d12) (ReplayFast.packedGroup 6 0x4422091c17106310406129820d17ce030c0e980d900ee01ec0808123249e3d3499f936b103e28bc49a839511563dc47ee8f9b1f960454185882103ed048e080836701b201fc0af807b0b4a030c2de8401053e05bc010807f229a19f44b78a2f010a0682061c1d302be16f406c8401003a44cc06182e102ce0a7c091888504f9048e03f8265024605be2ec88aa82cf030c03b802101b244cc132807f1e9a4cfc40f879102ce05bc2a8436781b20a447a6881f0f220d9a170c15f03a610041b480c300f6008406c913300fe361474d82e112de48c404241d382be16f4200807f003a128c0e984bb0be2181c51f861504960dac41a8c148c2b2b544e78b1a8c0f0da414883188be3074c2de84bb0802007413e41d38b7a17c40b8829f03a517c620084a30342128c03f855f0bcb01fc60b854e8bc32e6c1b58ae88ba703742a7415f8ba6057a2ecc12b066d174e06c801d00c60bec3c885590cb5157e56c83aa82bf095c06c855f0526057a2dec55f077a036414985bd04ae057e2e9800b016a057a2e9c9a10ba60cec49581708ba7095c4d08975067204ac01245bd880227642c8c0632775157e06c82f780c60bda18cc0d91e9a0c6417b436780ee01ec1b344c18802157c1b585910981157e49e8b2287570eac58e44af877e1cf42af440d879a4bba106cc5d041a098c1c190e3221e42ec2068b4117de2fc41ec84af17b916c606c829106ee4d5c7a682f70042240a13cc769004609e21acc5bb06b113fe60085b11e3a13fc79045b7966609141218a9e88ab349401684548b633004280850d1fc116ae15589a90561012e02586c68b4f012c9af45a580961be2216c04b0859161e0258990890b012c242442f809610ba036c04b00d909e60258278830f012c0c3439180960e42172c04b05c90e6602583988ad3012c2b441238096048a0b8c04b02e116060258a108afb012c38d457b809624b20acc04b02b115e60258b74847f012c11f457180962d2211cc04b047115ae025877889e3012c278456780962a1a095c04b025508ce02582328acb012c3954561809626aa2afc04b0c8d1576025899c8ab7012c39345598096235a0b3c04b02cd0a8602582a086b3012c1ac41d980960762296c04b168514860258a828a2b012c53941a58096069227cc04b164913de02586fa89d3012c4b244e5809626ea271c04b11491386025888a8847012c21144c3809620fa0d9c04b0365124602587de8907012c3cf4477809651f2233c04b0ef91116025875a883b012c3a2441780961cda1ffc04b0e290fee02586ea87f3012c2f243f5809616da1f1c04b11b10f1e02585a4877f012c27b423d809608f21d9c04b14850b3625b8ad884ef09dc166829504d50ec615887211c2a302c115801d1d1e39ac05f43a1977602a45b54185809609543ad81848727092c69f438f921645aa1a3c04b0fc9028e051870e8687012c51583468633007433e92eb1206008415442f38f82088a15dc04b04aa257a0e1c26120a1061612a8798819f4a1432782f281430084086408b9fb618147e54085810a2a145864085951a2c82041cc3d1d51012e0418de3011610cc042804b050a0aaa042c3bf1b6e020c6f1808b07660cb40c240839ade0f1c6a680370be602146ef88d3103223340508dd5258236d434f8083019e1b0a041c3c71a9a020c067c50d1bb1020e38083c71a9a012c6b780851bbe00dc4698815022602846ea92c11b6a39dc92d869f0236022c2888819119a207430385f304de0ffc1fc83a107de491c3a683c90686283c5f0881301060aec6cd40a19ade02146ef83c71a9a00dc469881b0fe22054446869d0a0e1d5426d906b0b0a3762042cd6f078e35342f98037077e36dc0258621054a249c6738815103240ec44688cd010a36d49608dd50d3a04742838755084e1364923879d0762028402940859ade0f1c6a689271032233440d87f1102a2234089903b00960efc6db82a519ce013c31085f3006e333408d869f1cee02146ea85070eaa0c6426d91a120d6109c923879d03860ec4120838f019e07da042c04b077e36dc1528ce7009e35bc1e38d4d124e205404585fb0be600dc1fd83ff0a224aa481e8d150726002420e92171b923714694841b010a366a1e3c84101150efe0458369077e377c025828525760a9a1dfc04b0c420da491242c580f201f4012408b858a0efc04542c5858a34541dfcdbf08fa37620b2cbd302c90eee35490f4876f14a43eb439b873607a40f38ef087372cac7fe438f999223a499e437d848a387a1abc1e903ca3bf210dc21b1e0a00ac74042db847632f416d4351981e0c0c62042ed8cce0bb21a2c5550aa2443c839834c800b00dc4939247000a206a193c2c516b50c6e01183c68633107c29642f98bda21e2178c37911b90b0e162896a857b0b14270419d8b12067214dc8e100c70074031428d83fa0b144844269a1222502133c7930de908fe0218a5c847320ec5434237960a15f2119c25715b508c63d08578824b007403181251ef2195a116cae71aed08a625a84a91905088e056869483eb4f0c617419d849a157a0afc02302bd028e00e8cb2814341748be40638cb6028c14680630146088c1ff8645179610bc03b807b25c603641cf88490f6a0994116807f04ee0bc414f82911d36043c1418bf70e4e0df40fa85330df206749d640638cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x8240d98cee841300a42d185a100a249442218e290c0608162fc8721040702b431a41f780520ca46f541d380520404194851f1bd504060c980291cd23562001c00309fa14140e98121111e21dc08041d383a6353a04fc09f0051074e01483291bf1027e19487aa8007000c43587c7111a51cc08040038b3e168404f84d709aa000c2e1842a813f223c43b809f020310ec01a8193005204040e98721054600846a3851d0909074e0c98d6d0f9a36640d9c10310e50406080817700da1fd204fc88f10ee040404f81b30fea01b468041b3813e223c43b803503661eec15187cc8367027c44a881d00da363c2fa91e680db01b401441939a2e064c23e8dda80db1c84348827900d9069e2829472832706cc0c98d170b46167c2d0859d034e325464b8c7d09762aec0558b65039307342e441a78326057c6ac81b31a2e00a42d1859f0b4216740e48e2503ce2d845b48b6712ce12ec25c84751c2e11742fe92bd0ec61cf40d341c982be06cc68b85a30b3a38940e481f703a632020fbc15f1c4a06cc0c98d170b46167c12d8205039a31fc0e9c48708ea385a0e4c1b3032600a42d1859f0392037412d8205045e073463f84b9046d07260c990b30052168c2cf859d193e32045168b0b039a4d8410282270bfa256449085d5094231dc28985550ac6108a0d9c029107a201a0c9c1931b81069e26584c501ba12241508b648327147c01441778876040468041218d46048426e415f907a00a204fc09f225d026632083c680af010c992405580ae01541464033812e025401940358b46168455540339b4e18f470b40298052372c01980991a2e11cc6e04033805202646f2815f02ee00d40198de50132057c01481771ed2064c6c78691034e33520c9c92703261a446f041939032233440a8875230e13ec2ff83750cb635443a686c10e022bdc724863d1b6500d63438d410d22335444887731a1e2bdc27d874d0e0200d20bbc1771082342a0bbc5ff0b46167c21888271ada35846a2869119aa021c2f98d510c6e352c22d82d5179a220a0afc8411a9e379404c802902be461ca2e800f001600242ff91671ed205dc0d981931b0211d46c541b399ee11d467f41938b3e349440a888d0d2e06cc2cf8815111a1a5c23a85111ca905de2d18d2b1a1e337469288150f8e21d45ce863d1a4e344c3228d51059e197439f84f882bf1a1c019c61708ea1f22014c80b0c8602646f28cd5005217fc1608d171bc235c46e08dc70066057c0bb40298c86196432e8d170e9a072467480291b8221048c385111a9e35c427d83af1bad00a6014801d0b3e16842ce89f110de03746eb8c9f192e137c27681928393007400b86930d16190c2d0859d01ce307c68d873d09720a8464b41b38a22390a0d3c641068e2bda0c9c68b0d2608e20bbc203013f41e421d4099901605dc04f90970132040c21741779a0637046e584711bb5057e2848dda8133027c04c880a813f027c00e880b1b3a02fc1c3815f002a037425c8a951a0a42b4674844d1b96371c31e88810201057e2cf859d193e202c04f801d1bca057c6de86911bc21a4c2ce8f0d0b66313c02e8db928ca1c24654415f803a02fc1008d4f1bb6340c6e08d710a1a37a204fcde500c602544db829b1b8235c402188ad1a9d026e95884870136027c1ac825c8203168c2d0843c81cf026c1c8401583a6064c03f81d3098a00540d3825502aa452c322868d249a082200ac17702aa074c12a815f0416005403f85470a8216e407380dd02020cb427f842482ef05540af90b304aa08140d380792205057e0af81fb0392074c0aa92b5071244020afc1a703a600540aa82550b7203740d281b3123208f41538177249a057a0d3c15503a609541178205046a0b941c490f881cf119c278848f098a19cc073401583a616e40aa85410a8e095403f81cd26c207dc10681a70366111411580150acd08ae2b6848b188908360e9815526c207dc2a38255039a16e42a0854b01ba01fc1728da90502159c2b7856d171a2b3424184b9066e08ac15841f78f1a4a748bf41d3a456059a073c79501ce13ca0d0c7091afe234a0c9c4b902cf037432d415f882e433c61a4123849e1fba080c7c3069501e603f801700fa01e415d40f180fe005c246805b0575030e3388222814308341298be7014203c406186b900fe00746478b0d0f5a15d4430884711c616c4080872318122c3464892b727be0b1a080c0c301e216c4604801d191e01fc586857510c2238c42387ad0d72040464892b7245a0b1a080c1010cf619dc135410180c645aa078c5b100d2030c03f801d020203c46048193161904065e18ae91736092c8d7857481e30f342c88c928187100403f80c30b62178404283cd0daa0e02061c0f102024c3413280c2820316c41b4840100fe021436586d70daa0ec41c740f181b2100403f85b1010a03c4365853f0dae09941c7842d0c5e242c13b864d084503c607884a300fe157a078c0c301b2100403f801d21860d9c04286d70daa3092061c36900fe095c47584010756021493786d502cd02865f3820d080201fc12985bd02be074c06180f1014204041b485e50756021467690f7037e1302080c0d905ee043414f8fa502de28ba078c253041a2f9c08085bd03a6030c091829102e205bc00e80f1225a3e92078c40100fe03c42af416f80c645220b3c8650982) (ReplayFast.packedGroup 6 0x1ba039c07300af127c24c8057203d01ce15482b100ca48f202ac02f00e60152025c16100e636bc017804b01ba131c91483eb0d1a2f643a884af06e501ce019802f015a019e15488730561012e01983eb18ea1d44919868d005e005c19d8335127605340ae911d05fa0bec4c1876b052a0a4c14187b31342173c97293cc808b1ecc339822280670fac0198067041500ce033802f07d60ddc019806707d60ce41bb802f00e60114025407380e60ddc1c483eb0716019c01780dd00ba1554144873f25162434067901b14e101ce06e84fb149501be056897880cf03740b08a4a80ab0374265404b85360e7c60d40338f6636a40db402fa182037400e8257005e00cc08180b7016a03f41f5937d0046275c02a898919963fdc0e6806f00ce0ce43a8839f116a012a033c07f003a1b3c36a86df2276474403980a105be1244033804b010a334c7d48c470aee3122033c29700ce05dc157406f87d60154019825726fa00bc08180dd00de05c436f884280e7256c0d4838480df1ec436a837b036d015601983eb005e07e428a825701fa0e640b0807f0ba500ce019923f005e037406a403384ae01dc1f588c8805f095c017810f07d6407a017c07301b202dc00e8731121e00bc9438313275d00be03980b7003a00cc02a8731121e045407d80d700de41048768093005d023e97185f7289e0f4c1a3402f81d23e1c7e58fc11d2e09c40178fcd011e2492049c01d212d01be03980d700aa01bc226861d01f60aaa037c07301f600cc06e8d031fb63f2c7e08e97005e17b4028807f01d2227403784fb0a46153a039c257022202d400e873112560c9c1f58cca80ab095c00e80db02221cc402a403384ae007406e80290066036c0888def00a901b62588a1880ab01b40fd807701b602d405b825711560f8c1fc8c0720b60152036c0b500460c9c4958cca80ab426c1da85d5258900ce06e8a2e8053043c06d8a2e804b1a2c3c2801b0c8619c49fb90a3003a087c0738689003a058c158401b8c86007400b8653044619c447e846327ee326c8519099001640f45d1400d908a0864267400389861972000c80b00da00040c98029000600346168e12801b00040018029001a006c1978d5c803700040018d7d1c6e142c6f4400d8002000c71b8001000637fc71d80251afa00346ae850b17f1003600080030052003428981931b56082423880571c5d003600080031afa02ec719400380361f34012815f100e1b642f7800d0f0e064c01480330bc60eec02a8827022a063c039813f01d2000a019c175104e027c18288930241006e04980330036376c6eb80bb89fa37a2049c033003600940c980290b46167c2d08d8f1b0e362c0ba84fd1a8a010c28e8c7b144632246458447090e228a019c02500d2003401940558a260eda00dc00d004a01a40af8e2500363884019c43f0559006e0af8e29004a35e42f7800d1bfa006c014815f1ab2147471480251af2349440a888d0242074a00dc18f023a1404923400d8126003436c801b104e37a428587c880370cbc014400d801a39640c9847103723922006c029065e1c8c012800d1bae05d46b484fd036500360c980290b4616842898529076e31f42a68551001a006c25d801501750096019802500aa00046e3880b0326040c0fb81af0346111407840258066009402ac7f5000233cc67f819308e206e467b4025832600f40128033000200a402a85a90db2016c0a08827109a205444681a70bc6144c9638529076e1824096813103d6124c23b81a5010105060c980290a3a06ac91e89bf09de02d419340558002064c014822b0282357428e92db035601545834141804a0004019822b1afa064c0818035109a206c3f881410a1638da0a0c193020600f405d81db028206249c0422b8456064a012c0330002064c71d87cd1a02363c02d8103007a17d472c92db0102005c01a8d6d03120094285948a806700040c98029046e10cc4038e131af2016c01992db1106356440e884d1c5108de0c98029185a33ba115c103041b00d407841758a0a51dc20c40f18206005c0fb803d01e100ce40381930206005c0fb803d006603c60ba9267002a03c412e42098252010c03f940f137e07e40fe89d7121e060c11e41f780b62a520d9c029083221ac44681210646354a0bbc5f92661040602a9258813302643b481010046244a04ccb0508820262080c2790eba0f1a04cc9130bf2513c04c85e681ef00d405e400383b63622000c0010006375a049c15f1b81000e0af8dc11016064c001809182064ad401ac0910126161a001c00301ee05dc43e881d006903de036880a806b0c146c7400381ee10ec3e388c50c0a000c01485130d52202c21b8193007a040c00b803481ef10ec43e881d01ee470467140f788761f1c435887d103a106469280f71a8a142c6c540f7887621f440e8d25005e1f6c2f680290a261684194832f1aea03dc3808e2d03120d1201ac2f921c21a0438084cb098a4b0c06e892114ee02ea001c5fd005100060c98001008a0e740144001800600040d98d588003040400188070326168ca398895111e1fcc43b81f7000238a40818b9d19dd00062d185a103ee38a401a86050312000422141f780da201a01ac0351b2a064c2d18e29173a33bc14f93808203000c27d81b30202140471241b38006201c0c981f70242223c43b80351b2a)) (q (ReplayFast.packedGroup 6 0x3e94025802f0022196a025c115056210a406b827f007e0ea402583730c86018208ac4291745012e21480d700960aa206bc15f1e35012e0f0852f0c3a4c6402d803f247a018c072804b057a2e8a068cde91e79026676e81e5065a3ed2029cfd71f82271479e403b8076013c7e08fd70a0a04dc042404f815a026201dc2a51f4a04dc02785f9040a1c8428985d50c1a183c25e802f274600ec7ec93ed01ae25a45ac404f9e7a3f041528fa51c1a3f2c09b8305009e20542e585d50bae184c81d8f71022e014c7cd833d0266276c32e404f9e7a3f04182881b0fe208147ee850f02d23f5c02781891cba045408d8f9b0d6a05340c0404f9f823cf47d282051fba0c1440a888d01a23f2c0b48fd72076008409b82a317a63dc402780ad00a61ad419e89db0cb505a61828819119a17d421387010301034624b8e0d0a4603447eb415f9e7a04dc9f68a6e809f013c7b882a31fb63cf47e08305103621c409b93ed225d01c67168fca809f3e6c08d833f02d23a5c015818f009e057c3e9807082d33e6c19f828506d2046c1548f3d006e34847ee8433022f0cfc7e08305102a40ec089805306123f2c7068fd6821f027c41c82ea80671d7408740078706018c0108377071601a41b48033000e4914625403398ca2c540198c0e800f0a7c976800716262c0c57989e116a5001e1bb838b00d20da40038c67182200ce4f0826922a20e4a003c38b03fe0ddc03483690c46001c5ff8c6327fa4c42003c1ff13c2065c134813710c2217401987f9215e06641c9821d02d2045c5eb89c9139a0bb4333828f05d6209415b800683270ddc1c5806906d22b945dc8b99177a465c3fc838310c242445d541818bee080a060c01d0bee4ee40604099813237ec36488de82575004a2741198ab6196a07dc613040903061a383fb0405029e56e8b92812f08a455b84a7158102263c085be810b3f647eb8fdd1e7a03ec78d40618896426c081806100ee0742030c56f0ada1e3404b949d08c9017e05a88c10ac1013619d833902560d4c18e400b8016160c030400b81823292004cd03030217fc9b290390012002c0268a4900be16aa026c7670ec215a427b852f0ab619c49dc400b834621049b28e5f230e13ec0c081a7107a002c026808501121d3c3aa40899e420d5c08e81450e3a206462a88d305b23bfa042c83d108206049b281a3034e002c026918709f63c5408e80851de640040f385ef07dd021627d80fa809b02140268ec308ea208c6758f46810b3b2423d84751ebe33ac7ad404d9cbe01347848eb90bd611ec23a808919d63c0a026c8f50bd63b1c23d84751eba33ac7ac400b883e17fc81c800b1cbe461c27d80a7009a3b147a58f071ece3d946af811d0d3a17ac3f5888d0d2e13642ab8523183e07847ab8f2b010e11640c9404d9cbe10dc0268f151ffe3ff408e89270eaa1a742f988151032491c44688cd0d2e1364213873317fa1c1c8a08898809b013479090111dfa04745e0404d9cbe10dc2f98085023a013468e871d1df62064692408584163afc16c82dc809b1a7420f811d20d6357c08c81430736078c69c818b1a4a0ebc40a83d1111a1ac434b84d90aae2ff460f88a11dee013404241a3834e3f7c0d181a71dbd068e0d3847b08ea068a0c0c1811121069e294851106a9068e7e78ceb1fad022610d8f0511ea3d22026c04d011209ea02bc89f00ad064e1378810830317ec30890410406002429d91f282ef00bc32d41758bee0ac20afd03b02263694932415d845e253a0a6c5490a8643ba0a4c6110409043e3b183be81ef01fc00b85cb0baa1252013c729081d00461b490fd0022009c4a34081803a2a5415840278102043c05680271f7603dc0878027015a05240a6935723a611aa013c0ad029205349ab91d3004e1c2462880ad0102009c3848fb901ef0da4158801d01ed020608780ad06d20ef400e80670675009e056814906d2043c0a69357003a0aa4158829724b2020454a92e5004e010416484a508a23144235850f0b8905360a4810f06d20f7c829414980220da487e834c821f0da487e8011069a043c056836905520a64158801d002e00bc71c8d3726ca0afa087c0ad003a0da4a1140118022007400b8369015a173c2ee85d713e50046008802f1a090046056801d002e0da4008868b06861c5c37981490f720ac419d8bd3021d05261b480ad003a019a0a0c297030104fe05682ac82474a441ef8438813b02ac091401382821914165873f24ea0274009806326aa30d409f414787c226520a0c64519a904fe02e864524ea02746438587055d00162f58004826302b4155412d9f4a3a5c78d8fc1028e3f5a079c0f3285104860a4810182023632087c33707be120a07dc03701f503f62a883490a9903ee493881b0fe2205444687550d2e161483540f7a5ca00f454a931311720fd2078cbb916662e948d58bbe81b300f407b4035806a499a06bc31105e2154206ac35b0551033e00e801711f902ee15482b100b230d203cd1011fee278c03c40018002480a050c0012409027e000880e812700043e7408580022032039c0010efd01be00088f880af00044614055800222fa01dc7650ebe0efa017c02f0dbe00bc36a835d071900ce0198a471e6d00ce01d80371e2d00be019802f07d60cea025c95d080d00be1f58c75009600cc017805500ae01cc2fb861111aa) (ReplayFast.packedGroup 6 0x4d20a6c5cd0bba190c50541139b0a076201ec07f0f161e0c01e852f083a044c2a940c18c1e060201ec78b0f06053401e80c105624d9408189b2807b1e44359949d0079053636f875102a2517c35984bb077a01fc017801d07c20534a04415f995a0dc4632414d80c60534251807f02be251c5ab8c5b185e0ad405882da82bf199c5a5919f02b2233c5998213049642bc17582b5159d056633392ee82a301fc3c185530dfa4bd41a6414d80fe0d34918898682970f7c660830d27860a6480e87470295007e00d801e829316644cd412186e205ac0e285b507264adc4788ea880870f948648259039a12ac0218206820304dc1de83a2817b0f9c8644095802a318a021c161012a05542a880430e46080401180b5064e05c2021c155012a010c05e82c306f6287204ac201004607e404a8121016a0ffc4d04095812a00bc1bb82c30306268c0aa81010262052204ac0430402008c0fc81fd127608f432f8095229605261c581551c3a059c2aa41458b5e0012024c555009229820a1c015017d014e25180528053128c0144121844a048207bc37f01ed04fe0118b2e82731e442be41338f16099a096c30d0a6103ae12180ea824308d41cc411f80b6264a08dc1590765045e186835e822b0fb41d3833682231c24235406d803a005c377806d1a3619c40c380ed027e15340d884b923a901b600e80e7054d006e2d6801b003a045c00d806d023616b405180db022a128c0e68257023e117c096949d0f1a139c0908077022104b608a85ad0146128c00d80db023e117c0e685a704ae046c271812d0e7a40bc27385350bb60482096c01b003a281a08fd04f0f1a45fa08dc01b022a16b405184a302360734017811f293a0b8c22f812d147a164c511412d84ae138c03f812d0a9d04864eb8120825b169c06d817f0466048208fc5ad022a006c08d81cd00fe1e34886811f09d6153a090c25709c2507a08fc2570146036c2c085a68237006c00e85ad022f163c534401b822a16b405184a30b5e045c39e867124861ecc00d4117896616345624115896612c42bb8abd003a3282089c4bb0d6503ee1e582cc81af1d640d240d1a21e330c26540b98946028ca4e85ae81670544766403d945e001201ac03d22b200d40598103003a196c15c82e30d661c3a059c10300090266322921b05950236065824f0f5a20cc07c885d0c4242bc0e082ac810b1324042408b81460012043c57907a9021680d800480e3132c002405780960012029d49d145d012e25185af1d5e32ca020cbc9067500ee3d487a5176100de1c583770dfd00b62fc82028057199c065902d23720baa002c037000a3f7401582b1015a1c842fc93e28057014c06b80051fba00ec28980531e363f64191832d1f363ed408d81e911223cf478d803b006e3f6c15585ef087e01041f740058096014c78d8f3d124e205c3e588150f8e17cc7ec850d006e3a5c015803b099a373c0388fcb010a3f6c016800519ca49445ce88790d361a643838acb0cca015a042c0b9007501c6004804a80a7014c01d803705620aac1978321087e3f747cd869f0059014e01b80ad00a63f7439085f9065e4f8a029d03f00973f047ec850914e1010678d8fdb1e7a17bc13680371d2e3f2c028841b005600ec2668dcf1a4a0eb422a88151036205c124813903161f1c3ec87cb0f8a0c1c063808d010e0282016c0371d2e3f6c79e8d25102e1f2c40d87d9102a1f1c2f7802d04da00ec2668dcf1f96022c1d6841b0c522e7443c88bd060e1c0c38386690c72000201dc03b00823f7428e851900a63c6a020c03b00823cf4025851b124e3c6a025c03b09f629c2020c819119a3f5c79e804100a63c6c7ec8ba306e6348ca358fb4808317cc01b8e97005a2064466881b0fe220544468fd70d3a00ec27d851b1e36047c7ec403b9fae00dc74b803b1fba1a7479e802d0be6010478d811d0a0e012c40a881b103222343f888cd09b605148b885851fb1012e0208f1b1e7a00ec4938fdc808300dc74b8f3d00823f6c69280411fb600ec7ee8fd7006e3a5c40d8871108237d47e040419fae00ec7ee903f1f82140c81f8a70807700ec7d28fd71e7a010478d804b207e3f041948f9b060a20540898309067e03ec7b8404b8096147c7e04041806e3a5c79e802d00763e9409b818f025a22447ed884d10361f6471680091f9500ee01d8fd7006e3a5c1978f1b0056141408e8fc10c022244196843506463f6c76e8099126e3e6c79e8d3504e629b42f7881510360a2c3ee83950fee02cc7e690471a520024942403b80763c6c28f8a7080773f5c08e80371d2e00ac01d8fa5031e050c3f6871d0faa20640208fdb1a4a3cf2020c037029201c474b403b9fae03447e0803b11223f6a01dc0d11f823cf430083231f361a8c01b8e971a4a17bc40a938b111a026489c8fd91c223f3201bc04114e201047e0803b036a045478d84fb0a1e3f74391855100763cf408a8f1b006e0a947ed80411f82234c40a87c70a0a3f5c14f8f710a4614a483f8fca80830104a3a8041262e04542198084807700ec95d803b08663f7479e85f3022a3c6c7d280411fb621343848819119a109c98b8fd68077045478d803b022d045601f8115004204847ee849b1f8204cc2848fd88267126c5384121865e0e7408bc04b1f81045624d81211745018615e832680970ac421480d70356))) (q (q (ReplayFast.packedGroup 6 0xc2518009014619c400e804b0842005c0a680070ca61ecc39e8091015a0efc036815a8007002400e8017000e019433880050d221a4c25c80030ca61944377801101da016c2a6856b030e05ec15084e918ee1cf40c890ff0e920ce2008c065000a000c348801d002e001c37784b901da1552001c065000a12e434986910ce2002400380111fda128407180411a0a000c3c582a9053a1cbc531400380b2002403280110ce2128411380051a0a0134020800f0d26001c85080e301be12e4348801d002e0efc00183430bfa15540118049022a07b202cc065000a341402086710012004425080e31fda12e400e8007247a0a9c14e817513961bcc001404d8082019400280070ce2002400884a101c61a440404041800a002403280111fda001c34886710942037c071801d002e250c48e807d00821054682940a8083019433880090022128406f801d002e001c0718943123a0b1403e8005046a08bc7f684b90d223414a058743061e04d42a685130bbd00460328671000a1a4c321865d0bfa0074003817501ce11a4007869100ce12e400b848b055201640208a5923760efc5e980971a0a38e4008804d168d010603e80d68023122c33880110081025e00286430d220074003800f0cba17f40338e87133102460049285003a005c0a686710ca61cf44b6815680cb019400e9365000a024405982be80cb0014003887a80b7001c07b8bf28013001c02d9195054e016c00489a480b7007403280d900ca016c9b28ba280b7040c33880650d26025c07e81e10a5e130c00e820d091a026c25180ad288e4d9430e843f00b648f400480070006139419b833b074a433458f83ed01a24b94143845101a9040e03280fd03c214bc34984c30ce2025c246809b0c3a10fc00e805b247a0024003800309ca0cdc19d83a5219a040c58f8bc88207002433880650d2603f40f0852f003a016c91e80070c3a005c00184c309ca17a4056834326ca0834018809b288e1a04068855509f621a44b18fd310da17040d040fd815a001c1544097877e14bc0c140038d26000a032c0ad012d002600e8017000e194c004867101fa0a9c032895309f103f600486710f66194c00e8017000e016c05680ed09f21bbc4a981870a9a12e407e400980121ecc00e8017000e465415392f100b60364377923d0a4203b409984f720e211243048cbb0eba12bc2948869180a32da07fd479256503c629e8c5e81cb30bc621836d17e903560788aa0819f1e0c29585668177001c09540b98066001201ec01b21ed00ee3d6803b176500ce01e8033000e4f6400e808e807b025c019c0ff00c600cc010803d071625bc17d89dd134e29943d880ba807b007432d807b01fe041c03f802f057202e400380cf0b4a035401e855a81ab040c03182d6819f00cc19d806327760ae4010855b0ec21d9c15493ad06b602ea05cc06327764a5401784a300fe00745dd80cf131a02e45c8894715ae2cda067d295175502e6031892f167100ce003807700f603fc083802100c6269c15c87690ec60c6c01980b901aa15c205cc107134e00bc03d80ff00fe1b7c2d293ac8167039c68d400fa6ca001c1589041015a003c0474097800e0ac2045c94501562ab45ab4089845e089c044856e80e705fc153405d80d22a9a028c7f91136238c027c167230601440274057856a07549a881bb078a1db43fe404f8f460fc45f28bfd025e1b942f588790c0a1aec46287cb0f8e22f420988c70cd201ca026c35b039d00de76180b31de1008e07180f501be053a003c0371a06008c0178d05009a001c00e804f07120ddc0c68a95053a04c2027c007003a0e1c01b404d809a008c00380ad003a01740c688970902013c8a4905508fe191484d91251495013e003801d00ba02b4240808a809b340c01bc007031a17fc67a8007003a0e240c69323026217fc1bb8023005e005c6828e39230e355c14e80cf02ba0bea011c007004603b48c380368047001c00e805d004500de0c68a17000d008e003801d017e001c0c68007015a421c01187bf098626f2011c377043e17fc003801d26ca355c09880e500ad001e0118007028a001c01184ca800f00dc2fe80070046097406d807f021215942ae93b90272128201bc00700c601fc011817126ca040c32d819307160ae416b89110656294a003c00702e2013c15585fd00c6008c1bb874b01ca02e4002400780fe008c38880070325008e011865b01ba00dc05f85ff02c500de01185fd0cb617fc3da85cf0b9605c415c8097009a15646138037020614ac5a282be812f037424e915b2831013604b80230bfa05c403b807b00c6196c18d838b0b9e172c94482b904ca01fc06e87b5184e1d4407f8551023616940268536812f008c2fe865b15be05c42ff837704ca01fc9e58539020615ec15f4023831204fc32d8097064604949dc865900464b8c1e98d510f6a309c03f83bf01ba0c5c299852b28fe044c0824189812e196c06e80bf1aa204fc082c32f020904fe32d80970f6a04fa04bc65b0cb24ee43da864303121acc2df8227209e025c00241898cb2190c196805d02e24d94584418380b615a20c0c73b0e7225844ee414380fe050a0bfc021002e023e2fb93b9011d05a69998169231a0d942a78551044a0b9a0b4c7830de603f2054c59701524dfa0b3c24b165a387a0a8c865011a1f9c9244135861e) (ReplayFast.packedGroup 6 0xbc634402b806e0114001807f002205e400c83950082012401882b5004a2b6402681c3002a01a45b58a97049e00aa026c02500060da455f8ca7011a093c034802a80632cfc00a803117d1012603f800300220da40248beb17be2aa401293ff1aaa03ec0348aa717d1012603f800300923194560802527fe2a02024c07f00922acc25a8c708093199c15a8369004a09148ba80f910ba188485782a9050a0ba2022c03700220da44c389470096199c0228049077200bc026804100aa00941b88afb15a631c456c8a6714d600cc3594055867a2c0c5ab8241185e0ad40dd80550602335c4298855113620e4174823b050a08b49998bfd18bd015615a90730282317c0b6805518b601640658ab300660ae4a4e81e1089e18641b0405987ee043a02ac3f701a6286c41c809e809b01241dc8001006e0044186883707c20262024c04b006e251c02287a5130e199c1fb800100220da43a6807500922c0c6179373061a4f0c62f8b5712fa1b940b6804d18c21ccc2c2914100dd01364a380450dca2a7454584cd0566149444c882b13c901260258037008a261c03a8011004a0dc41e6919f15f64f0c5694045930e012c3338c67162e00941258045081a0ee2022cc67004a012c4c3802f16da0f2c8cf4001806e00441b4878b0e5a1e340248987128e01149b9830d0e7e04b41b18361077208d4142804b0002319c58b802504960f340ac404b80065022000c79d000200941e6868504260562000c66707ee317c372866b0002316c251849e808b261c1fb89470e5a000c0088369008a0104025815f06e2199c3d28c2f056a01d41dc873d18c2464c42a8851107201bc48a86e5050a4ccc62f404980061594001801102f200641b480488097319c6568bed041e310a024c78b231a3a8c3c68118808b2c0c58a820f15f5010656b802f04210066001836900820124022894700c60084019836904fe0014030801905ae3144633833102210126022801106d2012492c829720c20304154404980060da4020404580060da40d5804181760ac201bc36900220a44001807326ae0042018c03100220a442d680030b62493c0424031930e2f7c0128ad9077a1a345ef8b3f07962e42012c00b003201fc00185ae8033002c535801906e200940018ac8804b00749394019801602bc00580030429002e005802506e200640018b148033002c00c802500620dc425a8a9280630dc458c801106d2007413285b1162a261c333803115f64dcc1868b0f128e1b941e6803718ae072c5bc8122806f1ea41b883f10812217402a873308da2c42018c371003a2c5400885b1130e2a444a3402580160064251801119620094561801d0b6232b44c384a7190a00c46218a91177900c606d80110b622c5c125836926e60c340a08947180e0f34327928f1516328a012c00b162e12d4001815e801701fc00c800b004a2b0a005c01100321ea400a807f00162b1454b83cf23b209142cc885f11b6000c56087570ae61ddc3848e22801700541b480370062005413081790946002c1a491d50a8e05a43c18785045215040f08363093e13d40444037896a000c5b54031802a25f412787a9002a01fc1b4840910ca20143f380eb13e2066c077813700b90096658801516da171c0018cac8033128c00c80250d66299a012c7b5069100663da84a300060d2400c402399421b145dd4019896a5022008c34d00fe25140088019004a128c01189230f6a12d42548bd101862aba011c4b700450096012801900220d3403f894506ba2ab401883bd07c2458c11080e51246003473f87b527fe2abc25c8348806300941a6801906ba01fc0458011155a088405f83cb1ddd009600c8011069a00941ae8aac804b0d342c785951246151c65b4019869a01fc4a280111826006455685c70047000c5e84019869a004403f8945002a248c11083cd042d00460118af1069a0da4008815507d601e2008c01117be0d3403f89450032128c25a804518c900661a6807f01162d5c4a2800900222f7c5ff8a0514120f5c12f802518c609843da85470a8232dc62f859502e600dc05080c5019a00c462d8aef0cfa1f8c3f083b30442226c3ff915f003230bc630873f03ae15ba01bc1bd0376318461783e1132d00c610c80c70192410c1f9813b09a207bc5708340804b2ffc6338a0514120d3403f894507ae1e9c2c7942901e6054c4598219018e0324821889b21020fcc09d811d196e0d0407840118022008e0018c6480230d343338011012a008c0178c61069a01fc4a2825118ce2ffc373825f0462304a011c34d00fe2514128866712fe1c2c6094011869a01fc4a280090cce319c3d280cb072e0882004c243049e2d5a001c0ad001e000c25180090f7e004434a801d017e000c01284a308dd00460048003094648aa004c0030946002400e8017000e028c0258671029a4a1424f842101c6004471c8d05185234dc0118031003a002400184a3014619c424f8235000e4cd40aa80ff01e900c600e80170012000c25180a3029a00446148e390096341469b8671093e038c06f9285001e02fc4f8804100620a744a1800309460bcc00389508063000c251801d002e1a0400382a7247a0bcc162803112fa4d0c01b4041802238e400e80030012012c00b8d051a6e128c051814d185219c424f80e308424a14003802385520a7428b938c8023)) (q (ReplayFast.packedGroup 6 0x10c00a8b6b003e319488b8bba803f329c0218009000e00643de801f195e0f9c36a802705a1007e00487bd162a0064647801516d604f42c5824d000e067445887ff222231041ec841115822eec1e880a8802b0024a258019191e00bc65785890012001c50c8c65265643dc1e1814b188100260048cad003e31943d4801516d6001c00c8c8f162a012c09e862501063c4c64c816b181e4dcc8398c410fa20c9419483c1095a011c7f485091fdd002600a8b6b003e0024632401fa8be007c00a8b6b195a00646478ca700622c5409e836f181e0c0c62081bb22160f145dd40318032323c656801516d6329c003887f195e1afc2bf81f11881007e00c801f195e00c443f85548063007c6578025800e02f200fc007221e32b400c8c8f0d7e00545b58ca7048e07742bf931b0dc6155462086ab181d0056656801f002a009401a80310037006c65340358032323c00a8ca700fe2b041de8a510081009600f8015000e00f465790f118ca009464e83bd006900f600c8c8f195a007c00a8ca700fe2b042c48035077a25ec87b873518ca0f6c6204035803e0004018c00717f5007e65680070032323c58a802f195e1afc00f804b06de303c1f2830321922eec62091ed194d007e6568019191e001c58a802f195e1afc2a8855500624324632824b1c4e007c37383c3181e4dcc62040318032001c2aa802f195e32b41de801f0047443c632401f8032323c35f8b15080a092c713885f0eea236c2c984d28037319400f81268033001c018802328d22eec0bb8b6b195e0f4400d8ca70f4200c400c802319422bf41d0877b158100c61de8019194205dc5b581bd00362dfc0118ca7007a00cc01080b904c631ac0528e6f006232b43698034808701fc01b4041805e32ba011c01b004600de2d780708047006400d8c65006e2dac65387af004500de05c80210066006c65380191942095c0518c6b076a02dc05a8bbb006e071c0e5827518820bfc93d8bea806f006c05c802104ae28640198c6b016a006405183b5047e332c1de8036807b006c0a2801b099500d6010803518ca42941c18beb08c22eec1ee8057188100d603f840121ee37c41de83c106d24cac620875127dd006e00d8caf0f6a00f46138034807b00cc01acac10a8a32b401a8b6b28be319400d854700960df443088e311361fe442e8b15048a006465081bd27fe0fc427d8539193205b409781672306114c5f2809300d6033435e401ba8be319401a8b6b003232842c2801a806b517c6328015162a092c00c8ca101ba32bc2a2804b0b362eea00dc245079e149a00cc01b0a8a010400c801b006a32bc06e804501d2012c00380bf001e26ca01ac045003614e464c8019006a151401e804318c900f658a8cad0f3a05b42008371007a04040414035808a2c54020803518c901162a3801a8083517c00d403d995a1e7458a8249146228d4632804b1066218443380508037006465384b301d201c200ccac1006600f46328019195e1acc00d403da52a196a00ccac100fe2c5405c802100662864125802d04ae07340b0810b040e40d45dd83bd1176192401b801910c2151460787f9108e238c0908cac803702e4653873d252a319401e83bd1152009400d8126807b4a546328037817200f4653403596d600b412587a30e9a10045ca840910ca02e40a48ac0805b092c3d1874d08022e542048865100a22dc5b5802d006e323c01a86e9194d00de2cb937e806b10043a6824b0f462e54204886111c6226c3fc8867146228d429c8c990a8a32b40af804e805b02942518b6b015600b45604031994e2dac4448cae805b008408640298e62023a010c007006600140188029005a008400e8a2f00a637bc65a40318052008400e91e1140500b6019802904ca0b9a014c029005700cc1774029805600a49b28033000a00bc01a82d2805700a485d8000805302e401480530f0a00cc517940d26ca008403b807b01b601fc13f934500023e7c2a984791daa08cc8ac402980ee01ec05c8a2f01b60084019807f04fe00ac1fe802d04c600a42e881e102fa047a016c00112fa154c7ce937307d900ae05c8a2f00420aa40b792d68053098c8878028803302dc02f4011923e1f5c1f4400b8006196a004c07f0012329c2d7800b0c150026004800b87962eea004c00b27fe01fc56080ab234a423c5f580cd0012320a005d3ff195a100400582451c3e2184471807f158202ac2a38541191e32642ca86e50c7e23ec3868c41195e1ae439f83e112090026200803700fe2b049ff800904320042004c07f1582002473d924e8023151c6478595099e2eea004d28509460272000c037000600441b4804500fe05e41bc801900022e445dd8aa1175600ec07b802500120ef49ad8333005a0c3418782a905622e2c162829700fa0612004c24f019605442044001808a01fc01b80030002076c0158c6717be319455987a50cce032c0048396805700040158011008a05e400c807f006e000c1b4802527fe03dc0188bdb15022ac2018d3ff048a0f2c204886311a20c34199833707c200b415880691aaa2b045549075158900060158011008a05e403f8001006e000c1b48031008200949ff804916d62a5c5a88117050a42f2024c041002a00bc9e18c3f04222b62020c1f516ad00ae008804502f2006401b8003072a010402480310056319c6328b5700ea) (q (ReplayFast.packedGroup 5 0x3a1c9208129064a00dc2ad836305620a9c17a852c802300340048bb70012461c3b480251d0d000e0068003000e443c06e8021001200148c385bb0ed20ef425187b5001e0d3c08d866125de2eaa007cbb7001315140068003000e02f401d80dd1666005c2a380050f6a14e40078019001226cc0538d49003900260158c7303ae00b2002c005001a002425a801a801b003400f800a801b00440118029004a0034003803f007a0cda006c02f001a0c7c00094891b6223ca006c025004e150401782d70a8e152c322803300621ed40098027001a00642fe8adf18e500c601780308067001c0ef4031801e2e8a017c143004d008e2a58026803f00bc00780171746001c007802f002e26cc013910f003e1514000401f801e00bc00b82bf013600cc01a80070062009c01782b10046007c020803913b501063da802f0562007c00c85510046021c4ed4035805e005c0078035057d000e0018bba8033000c00c40118006151c0084025835a009472b401587161b543d880150ed500ee340803a807f001c9d6403d8006115a01bc791019d00d600181088067000c84b403180060e7a016c4bf028d008e01f8022805703844aa4029a8be009e0018010804b000c0144011802200da00ac0150301008e0088164804300442db401f80222f4a00ec01114bd006e0088aa0803300442624017802202fa00ac0170023001c01580b90066008405180db25ce002403f801100562b4400e80b927fa4bec051802109621eb433f8b6918b21024058886510ba217c40290af10562794159914917d2199c4148e23187e18842d982ad050a0bb410c81f307c2067a008d0bb0015003600186588013000c50c8019191e001c004801b162a007c6578bbb002200345b5944b18ca4cac12583cd0296310439a8593239d003600a800703b600340114011803e32bc00d8b15002a00240038019191e00445b5813d0482165c0068c6521920f64620911110021fe4012400d803e32bc00c8c8f16d6165c5dd801b162a1e8c01680b9001a2b02008c027026e006c58a800928963194125801f195e1e8c205886510b6005412d80070032323c92682e70a7e31040198c99062a32840e491c51b520042013c01b162a0024a258c650496007c65787a3081621843fc8015004b14fc0ca816d1931007e5dd801f002a03744ea8c6500362c545b582410012001c00c8c8f0b2a02c49bf87ff10be100c99586f3005206fa00fc0250029006e00a854b001100560218009000e0064676801b002a32bc1f38027037d005600a8019194e2c5400d801f16d6323c3d093bf1cc20f240b58350803f512c004401b803600566538019191e) (ReplayFast.packedGroup 1 0x13800b0012461c00180dd002e431c00a8001000e26ca001c003046a08bc00680070022003c0048005230e16ec3b480dd069e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31507 : (runProg 6 (evenMask 217) (s31507,get4 s31507 0) p31507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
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
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h82 h84 h86 h88 h90 h100 h102 h108 h110 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z7731,(R u1 Z3 1)⟩,⟨Z714,Z4506,Z714,Z714⟩,⟨Z1606,Z5601,Z1606,Z1606⟩,⟨(R u113 Z2575 113),Z6466,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3663,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z888 u20 20) u26 26),Z4720,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1978,(R (R Z5764 u36 36) u100 100),Z1978,Z1978⟩,⟨Z2859,(R Z6757 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z390,Z3885,Z390,Z390⟩,⟨Z1235,Z5001,Z1235,Z1235⟩,⟨Z2143,Z6019,Z2143,Z2143⟩,⟨Z3071,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),(R Z4256 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1429 84),Z5185,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u38 Z2356 38),(R Z6203 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3248 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z741 15),(R (R Z4560 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5640,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z6547,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3724,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1005 84),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2029,(R (R Z5780 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u49 Z2929 49),Z6838,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4012 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1317 90),Z5040,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2187 u110 110),Z6062,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u108 Z3111 108),(R (R Z7094 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4298 u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1470,(R Z5350 u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6303,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3555,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z759 15),Z4624,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1789 u36 36),(R (R Z5669 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6604,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3773,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1048,(R (R Z4865 u36 36) u100 100),Z1048,Z1048⟩,⟨(R (R Z2077 u100 100) u102 102),Z5864,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2988 u26 26),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),Z4072,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1344,Z5095,Z1344,Z1344⟩,⟨(R u108 Z2275 108),Z6091,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3162 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4422,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1503,(R Z5399 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2509 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z791 79),Z4680,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1913,(R (R Z5712 u36 36) u100 100),Z1913,Z1913⟩,⟨Z2806,Z6720,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3858,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1141,(R Z4940 u86 86),Z1141,Z1141⟩,⟨Z2112,(R Z5962 u82 82),Z2112,Z2112⟩,⟨Z3012,(R (R (R Z6955 u24 24) u88 88) u110 110),Z3012,Z3012⟩⟩,⟨⟨(R u90 Z504 90),Z4140,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1389,(R (R Z5149 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2319,Z6139,Z2319,Z2319⟩,⟨(R u118 Z3212 118),(R (R Z7279 u82 82) u110 110),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z682,Z4464,Z682,Z682⟩,⟨(R u90 Z1533 90),Z5457,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2536 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3393,(R (R Z7556 u24 24) u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,Z7767,(R u65 Z19 65)⟩,⟨(R Z721 u110 110),(R (R Z4515 u36 36) u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1630 u24 24),(R (R Z5610 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2607 49),Z6494,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3684,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z935,Z4730,Z935,Z935⟩,⟨Z2006,(R (R Z5768 u36 36) u100 100),Z2006,Z2006⟩,⟨(R u118 Z2886 118),(R (R Z6779 u24 24) u88 88),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R Z400 u88 88),Z3974,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1259 u26 26),Z5010,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2153,Z6030,Z2153,Z2153⟩,⟨Z3086,(R Z7050 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z565,(R Z4268 u86 86),Z565,Z565⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5189,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2360,(R (R Z6218 u82 82) u110 110),Z2360,Z2360⟩,⟨(R u127 Z3252 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z745 79),(R (R Z4570 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z5648,Z1712,Z1712⟩,⟨(R (R Z2671 u20 20) u36 36),Z6559,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨Z261,Z3739,Z261,Z261⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R Z4803 u36 36) u100 100),(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨(R u38 Z2034 38),(R (R Z5784 u36 36) u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2946 113),(R Z6852 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4026,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1324 90),Z5050,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2217 108),Z6070,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3117 108),(R Z7154 u110 110),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z602,(R Z4308 u86 86),Z602,Z602⟩,⟨Z1481,(R Z5361 u86 86),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6314,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),(R (R (R Z7508 u24 24) u88 88) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3578,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z763 15),Z4636,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1812 u100 100),Z5689,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),Z6619,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3799,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1070 u86 86),Z4899,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2081 u100 100),Z5879,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2992,(R Z6916 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z486,(R (R Z4082 u36 36) u100 100),Z486,Z486⟩,⟨Z1361,Z5122,Z1361,Z1361⟩,⟨(R u108 Z2284 108),Z6110,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3166 127),(R Z7241 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4429 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R Z5411 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R (R Z7530 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨Z810,Z4694,Z810,Z810⟩,⟨(R Z1922 u102 102),(R (R Z5716 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2820 63),(R (R Z6734 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,⟨(R Z1151 u24 24),(R Z4945 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2119,(R (R Z5975 u24 24) u88 88),Z2119,Z2119⟩,⟨(R u63 Z3030 63),Z6971,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4152 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1394,(R (R Z5153 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2341,(R Z6155 u110 110),Z2341,Z2341⟩,⟨(R u118 Z3221 118),(R Z7291 u82 82),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z690,(R (R Z4474 u36 36) u100 100),Z690,Z690⟩,⟨Z1542,(R (R Z5469 u36 36) u100 100),Z1542,Z1542⟩,⟨Z2541,Z6410,Z2541,Z2541⟩,⟨Z3399,Z7633,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R Z7850 u110 110),(R u65 Z23 65)⟩,⟨(R u15 Z727 15),Z4528,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1655,(R (R Z5615 u36 36) u100 100),Z1655,Z1655⟩,⟨(R u113 Z2623 113),Z6534,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3703,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z948 84),Z4740,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2015,(R (R Z5772 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u118 Z2897 118),(R (R Z6794 u24 24) u88 88),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R Z404 u88 88),(R Z3986 u86 86),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1265 90),(R (R Z5016 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2164 108),Z6042,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3096 u44 44),(R (R Z7068 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z582,(R Z4282 u86 86),Z582,Z582⟩,⟨Z1439,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1439,Z1439⟩,⟨Z2364,Z6235,Z2364,Z2364⟩,⟨(R u127 Z3257 127),Z7455,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3533,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z749 79),(R (R Z4577 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5656,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u84 Z2688 84),Z6575,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u38 Z267 38),Z3759,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R Z4839 u36 36) u100 100),(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨(R u38 Z2044 38),(R (R Z5788 u36 36) u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2955 113),(R Z6870 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4034,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1333 90),(R Z5075 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2224 108),Z6075,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3126 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4330 u36 36) u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1492,(R Z5370 u86 86),Z1492,Z1492⟩,⟨(R Z2476 u44 44),(R Z6334 u110 110),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3291 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z767 15),Z4652,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,Z5699,Z1871,Z1871⟩,⟨(R u118 Z2781 118),Z6643,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3829,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1075,Z4910,Z1075,Z1075⟩,⟨Z2087,Z5907,Z2087,Z2087⟩,⟨(R u90 Z3001 90),Z6933,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4098,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1369,(R (R Z5128 u36 36) u100 100),Z1369,Z1369⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6118,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R Z3198 u54 54),(R (R Z7253 u82 82) u110 110),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z657 79),Z4440,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R Z5415 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2528 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3335,(R (R (R Z7542 u24 24) u88 88) u110 110),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3639,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4706,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1929 38),Z5738,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2840 127),Z6740,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z375,Z3874,Z375,Z375⟩,⟨Z1168,Z4955,Z1168,Z1168⟩,⟨Z2130,Z5994,Z2130,Z2130⟩,⟨(R u127 Z3050 127),Z6989,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4168,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1413,Z5173,Z1413,Z1413⟩,⟨(R Z2345 u110 110),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3234 63),(R (R Z7313 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,Z4488,Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5493,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z6422,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,Z7645,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z732 15),Z4546,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5635,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6540,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3718,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z952 84),Z4761,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2024,(R (R Z5776 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u49 Z2914 49),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4002,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1273,(R (R Z5020 u36 36) u100 100),Z1273,Z1273⟩,⟨(R u108 Z2176 108),Z6050,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3105 108),(R (R Z7087 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4290 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1456,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1456,Z1456⟩,⟨(R u38 Z2368 38),Z6283,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3263 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z754 79),(R (R Z4582 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1785,(R (R Z5665 u36 36) u100 100),Z1785,Z1785⟩,⟨(R u49 Z2717 49),Z6590,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3763,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1027,(R (R Z4861 u36 36) u100 100),Z1027,Z1027⟩,⟨Z2064,Z5855,Z2064,Z2064⟩,⟨Z2965,(R Z6884 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z463,Z4046,Z463,Z463⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5084 u86 86),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u108 Z2269 108),(R Z6085 u110 110),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3151 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,Z4348,Z618,Z618⟩,⟨Z1497,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1497,Z1497⟩,⟨(R u108 Z2497 108),(R (R Z6355 u24 24) u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3295 127),(R (R Z7519 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3602,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z787 79),Z4664,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1879 38),Z5707,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),(R Z6691 u110 110),(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3842,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1093,Z4919,Z1093,Z1093⟩,⟨Z2107,(R Z5939 u110 110),Z2107,Z2107⟩,⟨(R u90 Z3007 90),(R (R Z6949 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4114,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1381,Z5141,Z1381,Z1381⟩,⟨Z2300,Z6131,Z2300,Z2300⟩,⟨(R Z3202 u54 54),(R Z7269 u82 82),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z669,Z4456,Z669,Z669⟩,⟨(R u90 Z1527 90),Z5436,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2532 113),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R (R (R Z7548 u24 24) u88 88) u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3647,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4712,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1937 38),Z5750,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2849 127),Z6747,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3880,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1177 u88 88),Z4991,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z6003,Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z7018 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4178,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1423 90),Z5178,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2351,(R Z6195 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3239 63),Z7387,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z702,Z4496,Z702,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5593,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6435 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3434,(R Z7708 u110 110),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,(R Z7744 u110 110),(R u1 Z5 1)⟩,⟨Z718,Z4510,Z718,Z718⟩,⟨(R Z1627 u24 24),Z5603,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,Z6467,Z2594,Z2594⟩⟩,⟨⟨Z194,Z3670,Z194,Z194⟩,⟨(R Z889 u26 26),Z4722,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2001,(R (R Z5765 u36 36) u100 100),Z2001,Z2001⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z6760 u82 82) u110 110),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z392,Z3886,Z392,Z392⟩,⟨Z1247,(R (R Z5002 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2144,Z6025,Z2144,Z2144⟩,⟨Z3073,(R Z7045 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z556 79),(R Z4262 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5186,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u38 Z2357 38),(R Z6207 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3249 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z742 79),(R (R Z4562 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5643,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R Z6554 u110 110),Z2652,Z2652⟩⟩,⟨⟨Z244,Z3733,Z244,Z244⟩,⟨(R u84 Z1006 84),(R Z4791 u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2030,(R (R Z5781 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u49 Z2932 49),Z6842,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4018,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1318 90),Z5041,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2189,Z6063,Z2189,Z2189⟩,⟨(R u108 Z3113 108),Z7111,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z599,(R Z4300 u86 86),Z599,Z599⟩,⟨Z1471,(R Z5351 u86 86),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6307,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3561,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z760 15),Z4628,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,(R (R Z5670 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6607,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3774,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1063,(R (R Z4866 u36 36) u100 100),Z1063,Z1063⟩,⟨(R (R Z2078 u100 100) u102 102),Z5868,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2989 u26 26),(R Z6906 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),Z4074,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1349,Z5115,Z1349,Z1349⟩,⟨(R u108 Z2278 108),(R Z6102 u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3163 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4424,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1504,(R Z5400 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2511 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3300 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u79 Z792 79),Z4682,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1918 u102 102),(R (R Z5713 u36 36) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2808 63),(R Z6727 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3860,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1142,(R Z4941 u86 86),Z1142,Z1142⟩,⟨Z2113,(R Z5963 u82 82),Z2113,Z2113⟩,⟨Z3018,(R (R Z6956 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z505 90),Z4142,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1390,(R (R Z5150 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2338,Z6142,Z2338,Z2338⟩,⟨(R u118 Z3214 118),(R Z7282 u82 82),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z683,Z4466,Z683,Z683⟩,⟨Z1536,Z5462,Z1536,Z1536⟩,⟨(R u113 Z2537 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,(R (R (R Z7563 u24 24) u88 88) u110 110),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R Z7799 u110 110),(R u65 Z20 65)⟩,⟨(R Z722 u110 110),(R (R Z4516 u36 36) u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1631 u24 24),(R (R Z5612 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),Z6495,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3686,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z939 u20 20),Z4732,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2007,(R (R Z5769 u36 36) u100 100),Z2007,Z2007⟩,⟨(R u118 Z2888 118),Z6783,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z401,Z3976,Z401,Z401⟩,⟨(R Z1260 u26 26),(R (R Z5013 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2154,Z6031,Z2154,Z2154⟩,⟨Z3093,Z7058,Z3093,Z3093⟩⟩,⟨⟨Z567,(R Z4270 u86 86),Z567,Z567⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5190,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2361,(R (R Z6219 u82 82) u110 110),Z2361,Z2361⟩,⟨(R u127 Z3253 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z746 79),(R (R Z4572 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1736 u36 36),Z5650,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u84 Z2680 84),Z6566,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u38 Z262 38),Z3741,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),Z4827,(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2038,(R (R Z5785 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u113 Z2947 113),Z6855,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4028,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1326 90),Z5051,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 Z2218 108),Z6071,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3119,(R (R Z7184 u82 82) u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u108 Z606 108),(R Z4310 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1482,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6318,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z88,Z3579,Z88,Z88⟩,⟨(R u15 Z764 15),Z4638,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1813 u100 100),Z5691,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),Z6631,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1071 u86 86),Z4901,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5883,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u90 Z2995 90),Z6917,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4084 u36 36) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1364,Z5124,Z1364,Z1364⟩,⟨(R u108 Z2287 108),Z6111,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3175,(R (R Z7244 u82 82) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4430 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1514,(R Z5412 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2525 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R (R Z7532 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z146,Z3632,Z146,Z146⟩,⟨Z811,Z4696,Z811,Z811⟩,⟨(R u38 Z1925 38),Z5735,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2826 63),Z6737,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z357,Z3866,Z357,Z357⟩,⟨(R Z1153 u24 24),(R Z4948 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,Z5978,Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z6975,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4158,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1400,(R (R Z5154 u36 36) u100 100),Z1400,Z1400⟩,⟨(R Z2342 u110 110),Z6158,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3226 u110 110),Z7294,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z691,(R (R Z4476 u36 36) u100 100),Z691,Z691⟩,⟨(R u90 Z1545 90),(R (R Z5470 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2543 49),Z6411,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,Z7635,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z728 15),Z4534,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1656 u88 88),(R (R Z5616 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2624 113),Z6535,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3704,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z949 84),(R (R Z4741 u36 36) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2016,(R (R Z5773 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u118 Z2899 118),(R (R Z6795 u24 24) u88 88),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R Z405 u88 88),Z3992,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1267 90),(R (R Z5017 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2165 108),Z6043,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3097 u44 44),(R (R Z7083 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4284 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u84 Z1440 84),(R Z5325 u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u38 Z2365 38),(R (R Z6238 u24 24) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3259 127),Z7460,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z750 79),(R (R Z4578 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1762 u100 100),Z5659,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u84 Z2691 84),Z6579,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z268,Z3760,Z268,Z268⟩,⟨Z1023,(R (R Z4849 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u38 Z2045 38),Z5835,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2956 113),Z6873,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4038,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u108 Z2225 108),Z6076,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3127 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4332 u36 36) u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1494,(R Z5371 u86 86),Z1494,Z1494⟩,⟨(R Z2477 u44 44),Z6339,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3292 127),(R (R Z7514 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u15 Z768 15),Z4656,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1873 38),Z5700,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 Z2790 118),(R Z6658 u110 110),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1081,(R (R Z4911 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2095,Z5915,Z2095,Z2095⟩,⟨Z3003,Z6939,Z3003,Z3003⟩⟩,⟨⟨Z496,Z4100,Z496,Z496⟩,⟨Z1370,Z5134,Z1370,Z1370⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6119,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R Z3199 u54 54),(R Z7254 u82 82),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z658 79),Z4444,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1521 u26 26),(R Z5417 u86 86),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2529 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,(R (R Z7543 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3641,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4708,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1931 38),Z5747,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2841 127),Z6741,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3875,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1171,(R (R Z4956 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2131,Z5995,Z2131,Z2131⟩,⟨(R u127 Z3051 127),Z6991,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4170,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5174,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2347,(R Z6182 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3235 63),Z7356,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,Z4490,Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5503,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),Z6423,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,(R Z7663 u110 110),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z734 15),Z4548,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5636,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6543,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z960,Z4766,Z960,Z960⟩,⟨Z2025,(R (R Z5777 u36 36) u100 100),Z2025,Z2025⟩,⟨(R u49 Z2917 49),(R Z6814 u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4004,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,Z5029,Z1280,Z1280⟩,⟨(R u108 Z2177 108),Z6054,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3107 108),(R (R Z7088 u24 24) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4292 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1464,(R Z5345 u86 86),Z1464,Z1464⟩,⟨Z2401,(R (R Z6294 u24 24) u88 88),Z2401,Z2401⟩,⟨Z3264,(R (R Z7494 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3542,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z755 79),(R (R Z4584 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1786 u36 36),(R (R Z5666 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2718 49),Z6591,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3764,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1038,(R (R Z4862 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2065,Z5856,Z2065,Z2065⟩,⟨Z2966,(R (R Z6887 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z466,Z4048,Z466,Z466⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5086 u86 86),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u108 Z2271 108),(R Z6086 u110 110),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3152 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4352,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1499,Z1499⟩,⟨(R u108 Z2498 108),(R (R Z6358 u24 24) u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3296 127),(R (R Z7521 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z788 79),Z4668,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1897,(R (R Z5709 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),(R Z6698 u110 110),(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3847,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4920,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2108,Z5954,Z2108,Z2108⟩,⟨Z3008,(R (R Z6951 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u90 Z501 90),Z4116,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1382,Z5144,Z1382,Z1382⟩,⟨Z2301,Z6134,Z2301,Z2301⟩,⟨(R Z3203 u54 54),(R Z7271 u82 82),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z671,Z4458,Z671,Z671⟩,⟨Z1529,(R (R Z5444 u36 36) u100 100),Z1529,Z1529⟩,⟨(R u113 Z2533 113),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,(R (R Z7549 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3649,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z885 u20 20) u26 26),Z4714,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u38 Z1939 38),(R (R Z5761 u36 36) u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2850 127),(R Z6749 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z380,Z3881,Z380,Z380⟩,⟨(R Z1179 u88 88),(R (R Z4992 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,Z6007,Z2136,Z2136⟩,⟨(R u127 Z3062 127),(R Z7031 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4182,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1424 90),Z5179,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2352,(R Z6198 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3242 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z705,Z4498,Z705,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5596,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z6438,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3437,(R Z7714 u110 110),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R Z7755 u110 110),(R u1 Z9 1)⟩,⟨(R Z719 u110 110),(R (R Z4513 u36 36) u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1628 u24 24),Z5605,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),Z6470,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z917,Z4724,Z917,Z917⟩,⟨Z2002,(R (R Z5766 u36 36) u100 100),Z2002,Z2002⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6763 u82 82),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z394,Z3895,Z394,Z394⟩,⟨(R Z1256 u26 26),Z5007,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2145,Z6026,Z2145,Z2145⟩,⟨Z3080,(R Z7046 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z557 79),(R Z4264 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1432 90),Z5187,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2358,(R Z6210 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z743 79),(R (R Z4564 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5646,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2669 u20 20),(R Z6555 u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨(R u84 Z1016 84),(R Z4795 u86 86),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u38 Z2032 38),(R (R Z5782 u36 36) u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2940 113),Z6847,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4020,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1320 90),Z5042,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2212 u44 44),Z6066,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3114 108),Z7121,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4302 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1478,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6310,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7505 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z761 15),Z4632,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,(R (R Z5671 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6614 u110 110),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨Z1064,(R (R Z4867 u36 36) u100 100),Z1064,Z1064⟩,⟨(R (R Z2079 u100 100) u102 102),Z5869,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2990 u26 26),(R (R Z6913 u82 82) u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4078,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1355,(R (R Z5117 u36 36) u100 100),Z1355,Z1355⟩,⟨(R u108 Z2280 108),(R Z6103 u82 82),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3164 127),(R Z7231 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4426,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,(R Z5402 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2515 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R (R (R Z7527 u24 24) u88 88) u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 Z793 79),Z4684,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1919 u102 102),(R (R Z5714 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6731 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3861,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1145,(R (R (R Z4942 u36 36) u86 86) u100 100),Z1145,Z1145⟩,⟨Z2115,Z5970,Z2115,Z2115⟩,⟨(R u63 Z3024 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z507,Z4146,Z507,Z507⟩,⟨Z1392,(R (R Z5151 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2339,Z6143,Z2339,Z2339⟩,⟨Z3216,(R (R Z7287 u82 82) u110 110),Z3216,Z3216⟩⟩,⟨⟨Z688,Z4468,Z688,Z688⟩,⟨(R u90 Z1538 90),Z5463,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2538 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z7582,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R Z7804 u110 110),(R u65 Z21 65)⟩,⟨(R Z723 u110 110),Z4522,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1653 u88 88),(R (R Z5613 u36 36) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2621 113),Z6498,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3697,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z940 u20 20),(R Z4735 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2010,(R (R Z5770 u36 36) u100 100),Z2010,Z2010⟩,⟨Z2891,(R Z6789 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R Z402 u88 88),Z3978,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1262 90),(R (R Z5014 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2155,(R Z6034 u82 82),Z2155,Z2155⟩,⟨(R Z3094 u44 44),Z7062,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z573,(R (R (R Z4274 u36 36) u86 86) u100 100),Z573,Z573⟩,⟨(R u90 Z1436 90),Z5192,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u38 Z2362 38),(R Z6222 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3254 127),Z7411,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3530,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z747 79),(R (R Z4574 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5652,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u84 Z2682 84),Z6570,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u38 Z263 38),Z3756,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4828 u36 36) u100 100),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2039,(R (R Z5786 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R Z6859 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4030,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1327 90),Z5052,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2219 108),Z6072,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3124,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u108 Z607 108),Z4320,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1490,(R Z5366 u86 86),Z1490,Z1490⟩,⟨Z2454,Z6323,Z2454,Z2454⟩,⟨(R u63 Z3273 63),(R (R Z7511 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u15 Z765 15),Z4640,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1814 u100 100),Z5693,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),(R Z6638 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1072 u86 86),(R Z4905 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,(R (R Z5899 u24 24) u88 88),Z2083,Z2083⟩,⟨Z2997,Z6921,Z2997,Z2997⟩⟩,⟨⟨(R u90 Z491 90),Z4092,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1366,Z5125,Z1366,Z1366⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6114 u24 24) u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3177,(R Z7249 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4431 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1515,(R Z5413 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2526 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R (R Z7539 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z152,Z3633,Z152,Z152⟩,⟨(R u49 (R u1 Z821 1) 49),Z4698,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1926 38),Z5736,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2834 127),Z6738,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z366,Z3868,Z366,Z366⟩,⟨(R Z1154 u24 24),(R Z4950 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2122,Z5990,Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z6985,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4160,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1401,(R (R Z5155 u36 36) u100 100),Z1401,Z1401⟩,⟨(R Z2343 u110 110),Z6159,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3232 63),Z7295,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z692,Z4482,Z692,Z692⟩,⟨(R Z1550 u86 86),(R (R Z5471 u36 36) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2544 49),Z6414,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3413,Z7637,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z730 15),Z4538,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1657 u88 88),Z5625,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2632 113),Z6538,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3706,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z950 84),Z4749,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2019,(R (R Z5774 u36 36) u100 100),Z2019,Z2019⟩,⟨(R Z2910 u88 88),(R (R Z6796 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z406,Z3998,Z406,Z406⟩,⟨(R u90 Z1268 90),(R (R Z5018 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2166 108),(R (R Z6046 u24 24) u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3099,(R (R Z7084 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R Z588 u44 44),(R Z4286 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1447,(R Z5340 u86 86),Z1447,Z1447⟩,⟨(R u38 Z2366 38),Z6255,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3260 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z751 79),(R (R Z4579 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1763 u102 102),Z5660,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2694 u100 100),(R Z6586 u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z275,Z3761,Z275,Z275⟩,⟨Z1025,Z4857,Z1025,Z1025⟩,⟨(R u38 Z2046 38),Z5843,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2958 113),(R Z6880 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5081 u86 86),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2230,Z6078,Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4340,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1495,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1495,Z1495⟩,⟨Z2478,(R (R Z6350 u24 24) u88 88),Z2478,Z2478⟩,⟨(R u127 Z3293 127),(R (R Z7515 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3594,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z785 79),Z4658,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1874 38),Z5703,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6659 u110 110),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3831,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1082,Z4914,Z1082,Z1082⟩,⟨Z2104,Z5919,Z2104,Z2104⟩,⟨(R u90 Z3004 90),(R (R Z6947 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z497 90),Z4104,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1375,Z5136,Z1375,Z1375⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6127,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3200,(R Z7256 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),Z4452,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1525 u26 26),Z5432,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2530 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R (R Z7545 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3642,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4710,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1933 38),Z5748,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2846 127),Z6742,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3878,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1174,(R (R Z4981 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2133,Z5998,Z2133,Z2133⟩,⟨(R u127 Z3056 127),(R Z6997 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4172,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1421 90),Z5176,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2349,(R Z6187 u82 82),Z2349,Z2349⟩,⟨(R u63 Z3237 63),Z7361,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z696,Z4492,Z696,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5588 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),Z6426,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3432,(R Z7674 u110 110),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z735 15),Z4550,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5637,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6544,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3721,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z969,(R Z4786 u86 86),Z969,Z969⟩,⟨Z2027,(R (R Z5778 u36 36) u100 100),Z2027,Z2027⟩,⟨(R u49 Z2920 49),Z6817,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4006,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1287,Z5038,Z1287,Z1287⟩,⟨(R u108 Z2178 108),Z6058,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3108,(R (R Z7089 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z593,(R Z4294 u86 86),Z593,Z593⟩,⟨Z1465,(R Z5347 u86 86),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6295 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7501 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3543,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z757 79),(R (R Z4586 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u36 36),(R (R Z5667 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2719 49),Z6598,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3765,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1045,(R (R Z4863 u36 36) u100 100),Z1045,Z1045⟩,⟨Z2066,Z5859,Z2066,Z2066⟩,⟨Z2968,Z6894,Z2968,Z2968⟩⟩,⟨⟨Z472,(R Z4058 u86 86),Z472,Z472⟩,⟨Z1341,(R Z5087 u86 86),Z1341,Z1341⟩,⟨(R u108 Z2272 108),(R Z6087 u110 110),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3153 127),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4356,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1500,Z1500⟩,⟨(R u108 Z2499 108),(R (R Z6359 u24 24) u88 88),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3297 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z789 79),Z4672,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1911,(R (R Z5710 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z6713,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3848,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z4937 u86 86),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2109,Z5955,Z2109,Z2109⟩,⟨(R u90 Z3009 90),(R (R Z6952 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4118,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1387,Z5145,Z1387,Z1387⟩,⟨Z2315,Z6135,Z2315,Z2315⟩,⟨(R u118 Z3208 118),(R Z7275 u82 82),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z676,Z4460,Z676,Z676⟩,⟨Z1530,Z5447,Z1530,Z1530⟩,⟨(R u113 Z2534 113),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R (R Z7551 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3651,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z886 u20 20) u26 26),Z4716,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u38 Z1942 38),(R (R Z5762 u36 36) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2852 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z383,Z3882,Z383,Z383⟩,⟨(R Z1180 u88 88),Z4997,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2141,(R Z6014 u110 110),Z2141,Z2141⟩,⟨(R u127 Z3063 127),(R Z7033 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4186,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1425 84),Z5183,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u38 Z2353 38),(R Z6199 u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3244 63),(R (R Z7399 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z708,Z4500,Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5597,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6455,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3451,(R Z7727 u110 110),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R Z7765 u110 110),(R u1 Z18 1)⟩,⟨(R Z720 u110 110),(R (R Z4514 u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1629,(R (R Z5609 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z6478 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3682,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z934,Z4726,Z934,Z934⟩,⟨Z2004,(R (R Z5767 u36 36) u100 100),Z2004,Z2004⟩,⟨(R Z2884 u24 24),Z6778,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z397,(R (R Z3934 u36 36) u100 100),Z397,Z397⟩,⟨(R Z1257 u26 26),Z5008,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2146,Z6027,Z2146,Z2146⟩,⟨Z3082,(R (R Z7049 u82 82) u110 110),Z3082,Z3082⟩⟩,⟨⟨Z562,(R Z4266 u86 86),Z562,Z562⟩,⟨(R u90 Z1433 90),Z5188,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u38 Z2359 38),(R Z6211 u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3251 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨(R u79 Z744 79),(R (R Z4568 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5647,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6558,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u38 Z256 38),Z3738,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R Z4797 u86 86),(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨(R u38 Z2033 38),(R (R Z5783 u36 36) u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2943 113),Z6848,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4024,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1321 90),Z5047,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2214 u44 44),Z6067,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3116 108),(R Z7148 u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4306 u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1480,(R Z5359 u86 86),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6311,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z762 15),Z4634,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,Z5688,Z1809,Z1809⟩,⟨(R u113 Z2738 113),(R Z6615 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3794,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1065,Z4896,Z1065,Z1065⟩,⟨(R Z2080 u102 102),Z5871,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2991 u26 26),(R Z6914 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),Z4080,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1356,Z5120,Z1356,Z1356⟩,⟨(R u108 Z2281 108),Z6107,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3165 127),(R Z7240 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4428,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,(R Z5404 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2518 49),(R (R Z6367 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R (R Z7528 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3619,Z139,Z139⟩,⟨(R u79 Z794 79),Z4692,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1920 u102 102),(R (R Z5715 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),Z6733,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3863,Z349,Z349⟩,⟨(R Z1150 u24 24),(R Z4944 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2116,(R (R Z5974 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u63 Z3025 63),Z6960,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,(R (R Z4150 u36 36) u100 100),Z512,Z512⟩,⟨Z1393,(R (R Z5152 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2340,(R Z6154 u110 110),Z2340,Z2340⟩,⟨(R u118 Z3218 118),(R (R Z7289 u82 82) u110 110),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z689,Z4470,Z689,Z689⟩,⟨(R u90 Z1539 90),(R (R Z5466 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2540 113),Z6406,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z7584 u110 110),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R Z7814 u110 110),(R u65 Z22 65)⟩,⟨(R u15 Z726 15),Z4527,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1654 u88 88),(R (R Z5614 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2622 113),(R Z6519 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3699,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z941 u20 20),Z4738,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2013,(R (R Z5771 u36 36) u100 100),Z2013,Z2013⟩,⟨(R u118 Z2896 118),Z6792,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z403 u88 88),Z3980,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1264 90),(R (R Z5015 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2156,(R Z6035 u82 82),Z2156,Z2156⟩,⟨(R Z3095 u44 44),Z7067,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z579,(R (R (R Z4276 u36 36) u86 86) u100 100),Z579,Z579⟩,⟨(R u84 Z1437 84),(R Z5316 u86 86),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u38 Z2363 38),(R Z6223 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3256 127),Z7444,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z748 79),(R (R Z4576 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5653 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u84 Z2686 84),Z6571,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨Z264,Z3758,Z264,Z264⟩,⟨(R (R u84 Z1021 84) u88 88),Z4836,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2040,(R (R Z5787 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u113 Z2953 113),Z6862,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4032,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1330 90),Z5056,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2223 108),Z6074,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3125 63),(R Z7195 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z608,Z4324,Z608,Z608⟩,⟨Z1491,(R Z5369 u86 86),Z1491,Z1491⟩,⟨(R Z2475 u44 44),Z6326,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3274 63),(R (R Z7512 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z766 15),Z4648,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),Z5694,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),(R Z6639 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3826,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1074 u86 86),Z4909,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,Z5903,Z2084,Z2084⟩,⟨(R u90 Z2998 90),(R (R Z6932 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z492,Z4096,Z492,Z492⟩,⟨Z1367,Z5126,Z1367,Z1367⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z6115 u24 24) u88 88),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3196,(R Z7251 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4432 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,(R Z5414 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2527 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R (R Z7540 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3637,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4700,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1928 38),Z5737,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2837 127),Z6739,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3873,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1167,(R Z4951 u86 86),Z1167,Z1167⟩,⟨Z2125,Z5991,Z2125,Z2125⟩,⟨(R u127 Z3049 127),(R Z6988 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4164,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1404,(R (R Z5156 u36 36) u100 100),Z1404,Z1404⟩,⟨(R Z2344 u110 110),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3233 63),(R (R Z7309 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z693,Z4484,Z693,Z693⟩,⟨Z1553,Z5490,Z1553,Z1553⟩,⟨(R u49 Z2545 49),Z6418,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,Z7642,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),Z4542,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1659,Z5634,Z1659,Z1659⟩,⟨(R u113 Z2633 113),Z6539,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z951 84),(R (R Z4758 u36 36) u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2022,(R (R Z5775 u36 36) u100 100),Z2022,Z2022⟩,⟨Z2912,(R (R Z6799 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z408 1),Z4000,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1271 90),(R (R Z5019 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2172,(R (R Z6047 u24 24) u88 88),Z2172,Z2172⟩,⟨(R u108 Z3100 108),(R (R Z7085 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4288 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1452,(R Z5341 u86 86),Z1452,Z1452⟩,⟨Z2367,Z6267,Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3539,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z752 79),(R (R Z4580 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨Z2700,(R Z6587 u110 110),Z2700,Z2700⟩⟩,⟨⟨Z284,Z3762,Z284,Z284⟩,⟨Z1026,(R (R Z4860 u36 36) u100 100),Z1026,Z1026⟩,⟨Z2050,Z5852,Z2050,Z2050⟩,⟨Z2961,Z6882,Z2961,Z2961⟩⟩,⟨⟨Z459,Z4042,Z459,Z459⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5083 u86 86),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2241,Z6079,Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z612,Z4344,Z612,Z612⟩,⟨Z1496,(R (R (R Z5375 u36 36) u86 86) u100 100),Z1496,Z1496⟩,⟨(R Z2479 u44 44),(R (R Z6354 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3294 127),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z786 79),Z4660,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1875 38),Z5704,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u118 (R Z2801 u86 86) 118),Z6670,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3832,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1084,Z4917,Z1084,Z1084⟩,⟨Z2105,Z5931,Z2105,Z2105⟩,⟨(R u90 Z3006 90),(R (R Z6948 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z498,Z4110,Z498,Z498⟩,⟨Z1376,(R (R Z5138 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2295,Z6130,Z2295,Z2295⟩,⟨(R Z3201 u54 54),(R (R Z7268 u82 82) u110 110),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z660 79),Z4454,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1526 u26 26),(R (R Z5433 u36 36) u100 100),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2531 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,(R (R Z7546 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3644,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4711,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1935 38),Z5749,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2847 127),(R Z6744 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3879,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1176 u88 88),Z4986,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,Z5999,Z2134,Z2134⟩,⟨(R u127 Z3057 127),(R Z7012 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4174,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5177,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u38 Z2350 38),(R Z6194 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3238 63),Z7363,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z697,Z4494,Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5591,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6434 u110 110),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3433,(R Z7693 u110 110),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z737 15),(R (R Z4558 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5638,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,Z6546,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z238 65),Z3722,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u84 Z1004 84),(R Z4788 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2028,(R (R Z5779 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u49 Z2921 49),(R Z6835 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4010 u36 36) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1315 90),Z5039,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2182,Z6059,Z2182,Z2182⟩,⟨(R u108 Z3109 108),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z594,(R Z4296 u86 86),Z594,Z594⟩,⟨Z1468,(R Z5348 u86 86),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6299,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z758,(R (R Z4588 u36 36) u100 100),Z758,Z758⟩,⟨(R Z1788 u36 36),(R (R Z5668 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6603,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3767,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1046,(R (R Z4864 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2076,Z5860,Z2076,Z2076⟩,⟨Z2977,(R Z6897 u110 110),Z2977,Z2977⟩⟩,⟨⟨(R Z480 u26 26),Z4070,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1343,(R (R Z5092 u36 36) u100 100),Z1343,Z1343⟩,⟨(R u108 Z2274 108),Z6090,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3154 127),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4368,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1502,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1502,Z1502⟩,⟨(R Z2504 u110 110),(R (R Z6362 u24 24) u88 88),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3298 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u79 Z790 79),Z4676,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1912,(R (R Z5711 u36 36) u100 100),Z1912,Z1912⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),(R Z6714 u82 82),(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3849,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1129,(R Z4939 u86 86),Z1129,Z1129⟩,⟨Z2110,Z5958,Z2110,Z2110⟩,⟨(R u90 Z3010 90),(R (R Z6953 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z503,(R Z4126 u86 86),Z503,Z503⟩,⟨Z1388,Z5146,Z1388,Z1388⟩,⟨Z2318,Z6138,Z2318,Z2318⟩,⟨Z3210,(R Z7277 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z677,Z4462,Z677,Z677⟩,⟨(R u90 Z1532 90),(R (R Z5454 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2535 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,(R (R (R Z7553 u24 24) u88 88) u110 110),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3661,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z887 u20 20),Z4718,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1977,(R (R Z5763 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2855,(R Z6756 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z386,Z3883,Z386,Z386⟩,⟨Z1181,Z5000,Z1181,Z1181⟩,⟨Z2142,(R Z6015 u110 110),Z2142,Z2142⟩,⟨Z3068,Z7035,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),Z4188,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1428 84),Z5184,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2354,(R Z6202 u82 82),Z2354,Z2354⟩,⟨(R u63 Z3247 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z711,Z4502,Z711,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5598 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6459,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3452,(R Z7729 u110 110),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31507 ok31507)
