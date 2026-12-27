import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s25601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100059853537304) (lf 57349) (lf 57349)) (node (lf 31339638579221) (lf 9298122896727891165262) (lf 31339638579221) (lf 31339638579221)) (node (lf 958485) (lf 765702099425329164) (lf 958485) (lf 958485)) (node (lf 114852675792889672658288700) (lf 945857082321141816) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13624500363) (lf 85769423683612) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558581) (lf 1099000914557960212) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103322218701) (lf 7748371182666264117268) (lf 139103322218701) (lf 139103322218701)) (lf 3326221)) (node (node (lf 6107389979) (lf 138553498501160) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 122609103142986) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 6567788577942053109796) (lf 16577781959) (lf 16577781959)) (lf 3490139)) (node (node (lf 88255274414891845003001860) (lf 123157516648502) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132727140427) (lf 9002749773083725561864) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846315699) (lf 7969822193439333613606) (lf 16846315699) (lf 16846315699)) (lf 123157785894970))) (node (node (node (lf 1335435) (lf 138546787123224) (lf 1335435) (lf 1335435)) (node (lf 64325524299797) (lf 891787499385962504) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777753) (lf 1062940778772611084) (lf 1777753) (lf 1777753)) (node (lf 139104127525053) (lf 8707755018878469062716) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013707411) (lf 963856089681149980) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 1099000915631702052) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 765693305882492948) (lf 1827023) (lf 1827023)) (lf 3195173)) (node (node (lf 85837127663781805736280084) (lf 123157785034796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 1004423677276291154) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 6789203550022498926628) (lf 16846250187) (lf 16846250187)) (lf 3506545)) (node (node (lf 22542605918217) (lf 7896125300132025040954) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315496973) (lf 9002812823478508863496) (lf 7315496973) (lf 7315496973)) (node (lf 2023667) (lf 9003001991155533185062) (lf 2023667) (lf 2023667)) (lf 927853684363739212))) (node (node (node (lf 10000343173) (lf 117655261069336) (lf 10000343173) (lf 10000343173)) (node (lf 101716973625493) (lf 14965932044) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733439179) (lf 990893079265738764) (lf 121510733439179) (lf 121510733439179)) (node (lf 909375) (lf 1062958370958999622) (lf 909375) (lf 909375))) (node (node (lf 85771907383428) (lf 918833285130780712) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738222026805) (lf 1004418177570586674) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876163) (lf 7748461254658811691028) (lf 1876163) (lf 1876163)) (lf 3424567)) (node (node (lf 270359) (lf 123159127375916) (lf 270359) (lf 270359)) (node (lf 5973352521) (lf 666607512983797768) (lf 5973352521) (lf 5973352521)) (node (lf 139104127639757) (lf 8117414159328276348964) (lf 139104127639757) (lf 139104127639757)) (lf 117658683621400)) (node (node (lf 59926403964965) (lf 981902372551442496) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523156041) (lf 891787498379329544) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248985305) (lf 990885382684540970) (lf 17248985305) (lf 17248985305)) (lf 837755296490422296))) (node (node (node (lf 40133852209159) (lf 900805692213264412) (lf 40133852209159) (lf 40133852209159)) (node (lf 93694038668630720082395158) (lf 1004403881905946644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241869901) (lf 118753162035212) (lf 6241869901) (lf 6241869901)) (node (lf 8657969217) (lf 1098999263142838352) (lf 8657969217) (lf 8657969217))) (node (node (lf 31337759285257) (lf 138546787123240) (lf 31337759285257) (lf 31337759285257)) (node (lf 33538661785629) (lf 1004418178241675324) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852564517) (lf 8707773011286746021908) (lf 7852564517) (lf 7852564517)) (lf 3162439)) (node (node (lf 4362346521) (lf 1135006070465888308) (lf 4362346521) (lf 4362346521)) (node (lf 120410416455883) (lf 7453151213295266594824) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200723052) (lf 9002956954059747770404) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 102265520603180)) (node (node (lf 92487031319405306755432466) (lf 963880278936961096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241853523) (lf 9003074032256896827400) (lf 6241853523) (lf 6241853523)) (node (lf 16980599003) (lf 8117540267814424346674) (lf 16980599003) (lf 16980599003)) (lf 138546786926616)))) (node (node (node (node (lf 155659) (lf 100063074762776) (lf 155659) (lf 155659)) (node (lf 64325524299827) (lf 1008926177660452950) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441748167) (lf 909817289648668684) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245757) (lf 1098979471933440056) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 9887652997285959254020) (lf 7896107269240841109532) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737953558553) (lf 846766896274964516) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135030266232520908) (lf 9002749779680795328532) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3424537)) (node (node (lf 14698127515) (lf 98960341893164) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 1099000918181838922) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876169) (lf 747687703466000420) (lf 1876169) (lf 1876169)) (lf 3162467)) (node (node (lf 125355399856260) (lf 900819988549009462) (lf 125355399856260) (lf 125355399856260)) (node (lf 7315497035) (lf 7748380183268449107976) (lf 7315497035) (lf 7315497035)) (node (lf 8389566565) (lf 846767994779959334) (lf 8389566565) (lf 8389566565)) (lf 113262784528448))) (node (node (node (lf 7158066364012550996100) (lf 109958679560216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716973740197) (lf 972852292678778888) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973286937) (lf 891806189405683724) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513899808129212) (lf 8707773033276978577468) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12013756563) (lf 98959536521256) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 1099000915765919782) (lf 138001394393259) (lf 138001394393259)) (node (lf 9445746397716005191840) (lf 6936777493816350752788) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326245)) (node (node (lf 121506572230805) (lf 112155286831148) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489772093634) (lf 1099000918718709842) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 9002812838871671652388) (lf 1941613) (lf 1941613)) (lf 3252619)) (node (node (lf 1333096278779019272) (lf 1135030263882940474) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14765629642) (lf 7969822176946659196936) (lf 14765629642) (lf 14765629642)) (node (lf 16577880279) (lf 828755795293700138) (lf 16577880279) (lf 16577880279)) (lf 123158993854540))) (node (node (node (lf 1105927) (lf 138553498501144) (lf 1105927) (lf 1105927)) (node (lf 134702859460773) (lf 122610042732556) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510733373595) (lf 103359462211596) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 1062960569982255178) (lf 2105583) (lf 2105583))) (node (node (lf 98966516703364) (lf 900819985864507432) (lf 98966516703364) (lf 98966516703364)) (node (lf 33539064504365) (lf 1099000916571226162) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892547) (lf 9002839851673342902292) (lf 1892547) (lf 1892547)) (lf 3408193)) (node (node (lf 778263) (lf 123159932780588) (lf 778263) (lf 778263)) (node (lf 14564270279) (lf 828737101985054728) (lf 14564270279) (lf 14564270279)) (node (lf 130307833233612) (lf 7969885242734605287460) (lf 130307833233612) (lf 130307833233612)) (lf 89620667007004)) (node (node (lf 33538124849165) (lf 119854284357696) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513254010252525640) (lf 8707773004689676255240) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16443449529) (lf 6936804531906789441586) (lf 16443449529) (lf 16443449529)) (lf 123155771523096))) (node (node (node (lf 79791760605869319544422404) (lf 1134992876326191132) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107957911) (lf 909808494965243924) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398229021) (lf 1098993765584617484) (lf 51133398229021) (lf 51133398229021)) (node (lf 3162371) (lf 9003002015344788996178) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233353) (lf 109958679560232) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916399665309) (lf 909835982755938374) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876133) (lf 990873288056635412) (lf 1876133) (lf 1876133)) (lf 3195211)) (node (node (lf 303139) (lf 9298059832039456702516) (lf 303139) (lf 303139)) (node (lf 120410282221707) (lf 8117233999950018412552) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200706640) (lf 9003001990056021557284) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 112163272884268)) (node (node (lf 102816485367955) (lf 123158725001288) (lf 102816485367955) (lf 102816485367955)) (node (lf 761939) (lf 801722100888010764) (lf 761939) (lf 761939)) (node (lf 16846250203) (lf 7305757431078695960632) (lf 16846250203) (lf 16846250203)) (lf 109955994976280)))) (node (node (node (node (lf 1204357) (lf 963872580610506776) (lf 1204357) (lf 1204357)) (node (lf 33538930286629) (lf 1135030265761988694) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 1062939679260966924) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719085) (lf 8117540271112959230008) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 81000834017453136196747268) (lf 7896125283639350624284) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339638497305) (lf 90166329475108) (lf 31339638497305) (lf 31339638497305)) (node (lf 1135030266232406172) (lf 747678907372978196) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3391773)) (node (node (lf 14698111115) (lf 98963563118636) (lf 14698111115) (lf 14698111115)) (node (lf 630857) (lf 122610042732624) (lf 630857) (lf 630857)) (node (lf 7315742763) (lf 6789167521225479897124) (lf 7315742763) (lf 7315742763)) (lf 3244397)) (node (node (lf 56628540153895) (lf 1008926175512969270) (lf 56628540153895) (lf 56628540153895)) (node (lf 6241787981) (lf 9002758780282980319240) (lf 6241787981) (lf 6241787981)) (node (lf 16443662517) (lf 891803991053746214) (lf 16443662517) (lf 16443662517)) (lf 15033720896))) (node (node (node (lf 2483101701) (lf 123158993141784) (lf 2483101701) (lf 2483101701)) (node (lf 103915996995733) (lf 1099000913752653832) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272265) (lf 1062942977795899404) (lf 15101272265) (lf 15101272265)) (node (lf 1056879) (lf 1098981670956695612) (lf 1056879) (lf 1056879))) (node (node (lf 1220629) (lf 112155286667304) (lf 1220629) (lf 1220629)) (node (lf 138001260109979) (lf 1098971775352168490) (lf 138001260109979) (lf 138001260109979)) (node (lf 876645) (lf 7748434233061047418900) (lf 876645) (lf 876645)) (lf 3457321)) (node (node (lf 121508719730837) (lf 138546787123244) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466157489704943750) (lf 1062972122102333528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930637) (lf 828752496758816804) (lf 68727060930637) (lf 68727060930637)) (lf 3391869)) (node (node (lf 10994736873683535806474) (lf 1135017065582231616) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15839494349) (lf 7305757404690416893960) (lf 15839494349) (lf 15839494349)) (node (lf 16577650871) (lf 9002839863767970807850) (lf 16577650871) (lf 16577650871)) (lf 123159128334414))) (node (node (node (lf 10134560903) (lf 900805692213231644) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759972) (lf 134148203995148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138003407855771) (lf 1098981670956531724) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056415) (lf 8707854105766852788298) (lf 2056415) (lf 2056415))) (node (node (lf 5838921751) (lf 1135007169977434152) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860077) (lf 1004421476508172344) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925283) (lf 8707709960891962720276) (lf 1925283) (lf 1925283)) (lf 3522881)) (node (node (lf 1826977) (lf 138546787516460) (lf 1826977) (lf 1826977)) (node (lf 118760746303624) (lf 1062924286097981448) (lf 118760746303624) (lf 118760746303624)) (node (lf 1957999) (lf 9002920925262728740900) (lf 1957999) (lf 1957999)) (lf 107212853215260)) (node (node (lf 11068532865973856059428) (lf 7896125307828606435400) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12470512453668972421138) (lf 990866690986868744) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1777849) (lf 9002839868166017318962) (lf 1777849) (lf 1777849)) (lf 98959536488472))) (node (node (node (lf 1138699) (lf 810733702350274588) (lf 1138699) (lf 1138699)) (node (lf 100617327796375) (lf 1004418175557320724) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369885) (lf 1062970465587003404) (lf 8389369885) (lf 8389369885)) (lf 3178761)) (node (node (lf 84628054144109948558278664) (lf 1135019264605519912) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103916332548252) (lf 1004418178912763974) (lf 103916332548252) (lf 103916332548252)) (node (lf 1892455) (lf 8117513229723985657876) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 1351843) (lf 1008919578308886580) (lf 1351843) (lf 1351843)) (node (lf 129207314768011) (lf 6789140484234552836104) (lf 129207314768011) (lf 129207314768011)) (node (lf 7718199347) (lf 765703201487142950) (lf 7718199347) (lf 7718199347)) (lf 15033983020)) (node (node (lf 6863008549520194945170) (lf 1008919579919499340) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 761945) (lf 909808493555515404) (lf 761945) (lf 761945)) (node (lf 2072701) (lf 8117414170323392626744) (lf 2072701) (lf 2072701)) (lf 7516553240)))) (node (node (node (node (lf 1204359) (lf 112155286831128) (lf 1204359) (lf 1204359)) (node (lf 64325255864357) (lf 138553498501232) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 846767993437601804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224522429) (lf 9003002001051137835064) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3422724115) (lf 1008919576698273820) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 1004421475165995044) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 9002758786880050085908) (lf 778319) (lf 778319)) (lf 3522845)) (node (node (lf 33537050976269) (lf 123157516566572) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854519879) (lf 134155384815696) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15906726091) (lf 7969759141945038684196) (lf 15906726091) (lf 15906726091)) (lf 3285391)) (node (node (lf 12282290311) (lf 123157785083962) (lf 12282290311) (lf 12282290311)) (node (lf 51132727140365) (lf 7969759126551875895304) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443547829) (lf 1098969576328790054) (lf 16443547829) (lf 16443547829)) (lf 918844286085726280))) (node (node (node (lf 106501) (lf 123159127375896) (lf 106501) (lf 106501)) (node (lf 134702322573461) (lf 108858027065356) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357961290) (lf 846777889042399244) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007727) (lf 8707836083671761879100) (lf 1007727) (lf 1007727))) (node (node (lf 3556974613) (lf 138546786959400) (lf 3556974613) (lf 3556974613)) (node (lf 1126003273486450842) (lf 1004411580500721714) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13060808272824844976162) (lf 6936804515414115024916) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3391789)) (node (node (lf 990895282853224602) (lf 927853678659469356) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4899528713) (lf 1098999263142862940) (lf 4899528713) (lf 4899528713)) (node (lf 110016382146554406048989228) (lf 8707691955289546227748) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3383707)) (node (node (lf 15771984011) (lf 1135019264605519936) (lf 15771984011) (lf 15771984011)) (node (lf 1071978770998051014) (lf 7969840191345168711688) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023641) (lf 8707709972986590625834) (lf 2023641) (lf 2023641)) (lf 15033720944))) (node (node (node (lf 13355901063) (lf 1134992876326158364) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 1004393986301149204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029675162) (lf 972888576092618764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058960071049438) (lf 990910671452045392) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14429642887) (lf 109955995140136) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311925) (lf 1099000916973879352) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852630117) (lf 9002902902068126203924) (lf 7852630117) (lf 7852630117)) (lf 3227973)) (node (node (lf 122056529363094) (lf 9297996781644673400884) (lf 122056529363094) (lf 122056529363094)) (node (lf 12175328519692063703115) (lf 6567707497755597504520) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16040911055) (lf 1062939679261327396) (lf 16040911055) (lf 16040911055)) (lf 15033720872)) (node (node (lf 15973302438) (lf 7896134315027861192776) (lf 15973302438) (lf 15973302438)) (node (lf 981902380672499858) (lf 9002956938666584981512) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615675) (lf 9002902918560800620594) (lf 8389615675) (lf 8389615675)) (lf 112155286634520))) (node (node (node (lf 5033271307) (lf 9297996768450533867548) (lf 5033271307) (lf 5033271307)) (node (lf 1107986675685277846) (lf 1062930883168428052) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123709890977949) (lf 6567779561946705330196) (lf 123709890977949) (lf 123709890977949)) (lf 3326217)) (node (node (lf 84628054252200188107194376) (lf 117655261069352) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138551150149788) (lf 1062958370959122502) (lf 138551150149788) (lf 138551150149788)) (node (lf 1892551) (lf 9002983966861419020308) (lf 1892551) (lf 1892551)) (lf 3359063)) (node (node (lf 1351717) (lf 1135030263480287284) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 7748371176069194350600) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662515) (lf 9002812839971183280166) (lf 16443662515) (lf 16443662515)) (lf 123157383241780)) (node (node (lf 8929061901273685835922) (lf 1008926176989364300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852466197) (lf 990873288056143884) (lf 7852466197) (lf 7852466197)) (node (lf 68727329235005) (lf 7969885253729721565240) (lf 68727329235005) (lf 68727329235005)) (lf 900818886352863256))))) (node (node (node (node (node (lf 90117) (lf 900819985864507416) (lf 90117) (lf 90117)) (node (lf 64325255864371) (lf 1008926177123582030) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 828752495148040204) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672121417788) (lf 972878680488017976) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 111062084173963) (lf 1134992876326354972) (lf 111062084173963) (lf 111062084173963)) (node (lf 31339772813353) (lf 1004393987374891044) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890863261) (lf 7969732111551181389844) (lf 123709890863261) (lf 123709890863261)) (lf 3326229)) (node (node (lf 10537361555) (lf 138546787516456) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 1004418179181199434) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 6789149506826970382372) (lf 16577781927) (lf 16577781927)) (lf 3539291)) (node (node (lf 88255274414894044026257412) (lf 100063074844726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928820162635) (lf 6272640657369000624136) (lf 59928820162635) (lf 59928820162635)) (node (lf 16309182643) (lf 8117396146029278461990) (lf 16309182643) (lf 16309182643)) (lf 109964249595968))) (node (node (node (lf 1597579) (lf 918844280247222296) (lf 1597579) (lf 1597579)) (node (lf 64324987297813) (lf 74773166686216) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 1098969576328445964) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345131228) (lf 909830484191166524) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161191059) (lf 1008926173768138780) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648923) (lf 1004418176765280294) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345474265) (lf 8707628896098669903892) (lf 141302345474265) (lf 141302345474265)) (lf 3227941)) (node (node (lf 85837127663781805736280076) (lf 102262098051116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 1062964968028889170) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 6936777502612443775012) (lf 16846250155) (lf 16846250155)) (lf 3539313)) (node (node (lf 31338833174537) (lf 1008919578711539770) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625468941) (lf 6936804508817045258248) (lf 59929625468941) (lf 59929625468941)) (node (lf 2023655) (lf 9003074048749571244070) (lf 2023655) (lf 2023655)) (lf 963882481382768716))) (node (node (node (lf 11074084997) (lf 1135024762163740696) (lf 11074084997) (lf 11074084997)) (node (lf 134702591025317) (lf 115455096930316) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003542139091) (lf 1062950674377408524) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138689183988937637950) (lf 1098987168514834502) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 98966516703378) (lf 123157382332456) (lf 98966516703378) (lf 98966516703378)) (node (lf 35738222026797) (lf 972875382422962226) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876131) (lf 7969822183543728963604) (lf 1876131) (lf 1876131)) (lf 3391803)) (node (node (lf 778273) (lf 113257214492716) (lf 778273) (lf 778273)) (node (lf 5436416009) (lf 738665108095467528) (lf 5436416009) (lf 5436416009)) (node (lf 139104127590605) (lf 8707709969688055742500) (lf 139104127590605) (lf 139104127590605)) (lf 117660831105048)) (node (node (lf 33538124898317) (lf 123159664312384) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434573) (lf 7969885227341442498568) (lf 62127843434573) (lf 62127843434573)) (node (lf 17248985273) (lf 1062942977796210730) (lf 17248985273) (lf 17248985273)) (lf 85766202163224))) (node (node (node (lf 40134926082057) (lf 963856087935975452) (lf 40134926082057) (lf 40134926082057)) (node (lf 93696104730989123407855638) (lf 1004406080929234964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 120952453726220) (lf 8389369947) (lf 8389369947)) (node (lf 2105597) (lf 1099008059235991632) (lf 2105597) (lf 2105597))) (node (node (lf 48929945329673) (lf 918844280247222312) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570810925) (lf 1004421476776607804) (lf 68723570810925) (lf 68723570810925)) (node (lf 827429) (lf 9002920916466635718676) (lf 827429) (lf 827429)) (lf 3227975)) (node (node (lf 1319069) (lf 7527172400960118521908) (lf 1319069) (lf 1319069)) (node (lf 129206509478091) (lf 666607517010395144) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792662171728) (lf 8117540260117842952228) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 10939269164)) (node (node (lf 102816619602099) (lf 9298122893429356281928) (lf 102816619602099) (lf 102816619602099)) (node (lf 729171) (lf 738671705165299724) (lf 729171) (lf 729171)) (node (lf 16980598971) (lf 9002983983354093436978) (lf 16980598971) (lf 16980598971)) (lf 98959536521240)))) (node (node (node (node (lf 9518673074317735018500) (lf 1135007169977434136) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 29140480991253) (lf 981902374027870294) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415315) (lf 90165322481676) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067180253) (lf 7969939296925250109496) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9887797112474035109892) (lf 1008916278163341340) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339772715033) (lf 1004406082002976804) (lf 31339772715033) (lf 31339772715033)) (node (lf 1008927827197264028) (lf 6272640663966070390804) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3490073)) (node (node (lf 12550627475) (lf 900818886352863276) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 115455096930384) (lf 1630403) (lf 1630403)) (node (lf 15436906696) (lf 7969741127546529169444) (lf 15436906696) (lf 15436906696)) (lf 3309923)) (node (node (lf 1026919682161262724) (lf 7896134305132256542774) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5167996941) (lf 7969741112153366380552) (lf 5167996941) (lf 5167996941)) (node (lf 8389566517) (lf 7969840207837843128358) (lf 8389566517) (lf 8389566517)) (lf 117658683621440))) (node (node (node (lf 1089541) (lf 927853678659469336) (lf 1089541) (lf 1089541)) (node (lf 101716973740181) (lf 1004421473286946824) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 93463857414156) (lf 123709622509769) (lf 123709622509769)) (node (lf 9335178535360133824700) (lf 972880879511273532) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14161240211) (lf 100059182366760) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393243) (lf 1004400584847409194) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564941984) (lf 7305712375291212873748) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162407)) (node (node (lf 121508719730843) (lf 117653516058668) (lf 121508719730843) (lf 121508719730843)) (node (lf 7896134315035445444742) (lf 990910671653404760) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722712109) (lf 6936804524210208047140) (lf 62129722712109) (lf 62129722712109)) (lf 3449251)) (node (node (lf 1333096278779002888) (lf 918844280247222336) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 15839371466) (lf 8117396129536604045320) (lf 15839371466) (lf 15839371466)) (node (lf 16577880247) (lf 7969822195638356869162) (lf 16577880247) (lf 16577880247)) (lf 123158994116684))) (node (node (node (lf 2617319431) (lf 85764860084252) (lf 2617319431) (lf 2617319431)) (node (lf 134702859460757) (lf 120952655151116) (lf 134702859460757) (lf 134702859460757)) (node (lf 138003542139035) (lf 972880879511109644) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105567) (lf 8117540281008563880010) (lf 2105567) (lf 2105567))) (node (node (lf 1237015) (lf 918834384642424872) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 1004406083345154104) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 846758099175309332) (lf 1892515) (lf 1892515)) (lf 3440961)) (node (node (lf 86441664369572614215221262) (lf 119854284357676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 119310502125705) (lf 846751500762972168) (lf 119310502125705) (lf 119310502125705)) (node (lf 138554371817676) (lf 8707755005684329529380) (lf 138554371817676) (lf 138554371817676)) (lf 107212853051420)) (node (node (lf 59927477723173) (lf 15033303104) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 9002920909869565952008) (lf 1728595) (lf 1728595)) (node (lf 2105561) (lf 828760193340211250) (lf 2105561) (lf 2105561)) (lf 85769423388696))) (node (node (node (lf 13490004103) (lf 6862999529118679597084) (lf 13490004103) (lf 13490004103)) (node (lf 135802102669491) (lf 81370236452884) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 990910671452045324) (lf 68725718605853) (lf 68725718605853)) (node (lf 3187075) (lf 9003074072938827055186) (lf 3187075) (lf 3187075))) (node (node (lf 48932092911641) (lf 927853678659469352) (lf 48932092911641) (lf 48932092911641)) (node (lf 139100906021045) (lf 108858027147334) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443613413) (lf 1062930883168305172) (lf 16443613413) (lf 16443613413)) (lf 3244363)) (node (node (lf 319523) (lf 7896125296833490157620) (lf 319523) (lf 319523)) (node (lf 129206375243915) (lf 8707529810309797806088) (lf 129206375243915) (lf 129206375243915)) (node (lf 1990771) (lf 9003074047650059616292) (lf 1990771) (lf 1990771)) (lf 113262784528428)) (node (node (lf 133603213615283) (lf 1135030264822464584) (lf 133603213615283) (lf 133603213615283)) (node (lf 958547) (lf 828743699054886924) (lf 958547) (lf 958547)) (node (lf 16846250171) (lf 846777890384609336) (lf 16846250171) (lf 16846250171)) (lf 112155286667288)))) (node (node (node (node (lf 1335429) (lf 123157785034776) (lf 1335429) (lf 1335429)) (node (lf 33538930286613) (lf 1135024762163953750) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 1098968476816801804) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719037) (lf 8707836081472738623544) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9887797121271134789636) (lf 1008918477186629660) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 35737953443865) (lf 945846088077295652) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 7748380189865518874644) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 14698373275) (lf 1135006070465789996) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259950292996) (lf 120952655151184) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7181262891) (lf 6936741473815424745508) (lf 7181262891) (lf 7181262891)) (lf 3260781)) (node (node (lf 10846928731713944436742) (lf 123157517041718) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7315529805) (lf 6789167505832317108232) (lf 7315529805) (lf 7315529805)) (node (lf 139104664576181) (lf 945847186716491814) (lf 139104664576181) (lf 139104664576181)) (lf 15033983040))) (node (node (node (lf 73733) (lf 112157702848536) (lf 73733) (lf 73733)) (node (lf 134702859460787) (lf 122605478772748) (lf 134702859460787) (lf 134702859460787)) (node (lf 123159866687688) (lf 1098971775351734284) (lf 123159866687688) (lf 123159866687688)) (node (lf 1056863) (lf 7969939299124273365052) (lf 1056863) (lf 1056863))) (node (node (lf 1946329107) (lf 117653515894824) (lf 1946329107) (lf 1946329107)) (node (lf 138001260044443) (lf 1099000916034355242) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 7969795161945964691476) (lf 876647) (lf 876647)) (lf 3162411)) (node (node (lf 846764701413228692) (lf 918844280247222316) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1646665) (lf 1098997064119607384) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 7748461263454904713252) (lf 68727060930605) (lf 68727060930605)) (lf 3416479)) (node (node (lf 90068884532266470469812234) (lf 927853678659469376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 7453331357280361742344) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 846770193803214890) (lf 2023669) (lf 2023669)) (lf 123159664943190))) (node (node (node (lf 11208302727) (lf 918820090991149084) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759956) (lf 134155384815628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 138003407790235) (lf 108857020432396) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023663) (lf 972892974139195472) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 102258876825640) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 990893079467360312) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 9002857866071852417044) (lf 1990851) (lf 1990851)) (lf 3547567)) (node (node (lf 1269911) (lf 819754092523339828) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 1098953083653816328) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 945846087204864036) (lf 7584211023) (lf 7584211023)) (lf 123156242333724)) (node (node (lf 1400999) (lf 8043699260418551283784) (lf 1400999) (lf 1400999)) (node (lf 133605361377491) (lf 1062924286098538504) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153056760913395896) (lf 846774591849726002) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 100059182333976))) (node (node (node (lf 1006739467) (lf 9297969746852769595420) (lf 1006739467) (lf 1006739467)) (node (lf 135801968418983) (lf 972858889748545556) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718491165) (lf 1099008059235991564) (lf 68725718491165) (lf 68725718491165)) (lf 3211529)) (node (node (lf 84628054252200188107210772) (lf 123159127375912) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138551150198964) (lf 972886377539240006) (lf 138551150198964) (lf 138551150198964)) (node (lf 6912794663) (lf 9002956945263654748180) (lf 6912794663) (lf 6912794663)) (lf 3211601)) (node (node (lf 1368227) (lf 1008923976355463220) (lf 1368227) (lf 1368227)) (node (lf 8634058124478226456770) (lf 6936714436824497684488) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577896691) (lf 7969759143044550311974) (lf 16577896691) (lf 16577896691)) (lf 138551552344108)) (node (node (lf 8929061901273753084066) (lf 8043744298613848326220) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7852499033) (lf 81369229328396) (lf 7852499033) (lf 7852499033)) (node (lf 68727732084845) (lf 8707709980683172020280) (lf 68727732084845) (lf 68727732084845)) (lf 138546786959384)))) (node (node (node (node (lf 1335431) (lf 117653516058648) (lf 1335431) (lf 1335431)) (node (lf 64325255864341) (lf 1004384089891045384) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 891803990382395404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664527069) (lf 9003074058645175894072) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5570453523) (lf 927827292662120476) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 1062939679261450276) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 6789167512429386874900) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 51129237020685) (lf 100063074762796) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027664488512367419398) (lf 972892974609006674) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15906726059) (lf 8117333094534983532580) (lf 15906726059) (lf 15906726059)) (lf 3408241)) (node (node (lf 15503646887) (lf 1135009369000771642) (lf 15503646887) (lf 15503646887)) (node (lf 59928820162573) (lf 8707628889501600137224) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104664461493) (lf 9002956955159259398182) (lf 139104664461493) (lf 139104664461493)) (lf 963880284506996808))) (node (node (node (lf 2483200005) (lf 113257214492696) (lf 2483200005) (lf 2483200005)) (node (lf 103916265447589) (lf 111057050353676) (lf 103916265447589) (lf 103916265447589)) (node (lf 104575551798932480008470554) (lf 909828284765110284) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007711) (lf 9002983988851651575868) (lf 1007711) (lf 1007711))) (node (node (lf 3557007381) (lf 819754091852234792) (lf 3557007381) (lf 3557007381)) (node (lf 1126003273486385306) (lf 1004413779524010034) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1892581) (lf 7305739396888977145876) (lf 1892581) (lf 1892581)) (lf 3162419)) (node (node (lf 990895282651873428) (lf 963882476215304236) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933703852103) (lf 1099000919389798492) (lf 48933703852103) (lf 48933703852103)) (node (lf 110016824881924623630434348) (lf 9002839860469435924516) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3539327)) (node (node (lf 1053944578863022218) (lf 963883575726948416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 122059683872966) (lf 8117414143935113560072) (lf 122059683872966) (lf 122059683872966)) (node (lf 2023609) (lf 9002857878166480322602) (lf 2023609) (lf 2023609)) (lf 15033983088))) (node (node (node (lf 13356032135) (lf 810733698323677212) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 1004396185324437524) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 990902974870536204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105473) (lf 1062968266563715152) (lf 2105473) (lf 2105473))) (node (node (lf 14429905047) (lf 112155286831144) (lf 14429905047) (lf 14429905047)) (node (lf 35738221912093) (lf 1004411581171810364) (lf 35738221912093) (lf 35738221912093)) (node (lf 893029) (lf 909808493958610964) (lf 893029) (lf 893029)) (lf 3260741)) (node (node (lf 1318945) (lf 900818886352961588) (lf 1318945) (lf 1318945)) (node (lf 12175256455500821782538) (lf 6789068426640514777096) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1958119) (lf 1098968476817162276) (lf 1958119) (lf 1958119)) (lf 15033983016)) (node (node (lf 1466419) (lf 1008919579651063880) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 8707836055084459556872) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255135803) (lf 9002920932959310135346) (lf 8255135803) (lf 8255135803)) (lf 117653515862040))) (node (node (node (lf 5033517067) (lf 900805692213428252) (lf 5033517067) (lf 5033517067)) (node (lf 1107986675685179542) (lf 1062972117538930708) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103053766861) (lf 6789140490831622602772) (lf 139103053766861) (lf 139103053766861)) (lf 3178765)) (node (node (lf 1946378259) (lf 123159932780584) (lf 1946378259) (lf 1946378259)) (node (lf 532543) (lf 1098987168514957382) (lf 532543) (lf 532543)) (node (lf 1892519) (lf 9003001981259928535060) (lf 1892519) (lf 1892519)) (lf 3424599)) (node (node (lf 29140078370853) (lf 1008908583326662710) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478159274122) (lf 7969732104954111623176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 6936804525309719674918) (lf 16577880275) (lf 16577880275)) (lf 123158390030390)) (node (node (lf 1482805) (lf 123158993436748) (lf 1482805) (lf 1482805)) (node (lf 958557) (lf 1062930883167813644) (lf 958557) (lf 958557)) (node (lf 68726792364093) (lf 909828285167910968) (lf 68726792364093) (lf 68726792364093)) (lf 918833285130780696))))) (node (node (node (node (node (lf 155653) (lf 918834384642424856) (lf 155653) (lf 155653)) (node (lf 33538661834789) (lf 123159127654478) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215151126) (lf 846766893925957644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067245805) (lf 990893079265935416) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 24740957888523) (lf 7527172387765978988572) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339772813337) (lf 1004400584444756004) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218653) (lf 8117306064141126238228) (lf 139103322218653) (lf 139103322218653)) (lf 3375385)) (node (node (lf 10537361547) (lf 819754091852234796) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 972888576562495562) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 6936723459416915230756) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 98967120789636) (lf 1135007169977516086) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535388921869) (lf 6936723444023752441864) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056519836713138) (lf 8707691956389057855526) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 112161125400640))) (node (node (node (lf 1335443) (lf 963880277192015896) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593222676) (lf 122604673957896) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401625) (lf 828755793682972684) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345131196) (lf 7969903270327254335548) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013723795) (lf 123155772211228) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 1004421475300212774) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890961569) (lf 9002776801278559600660) (lf 123709890961569) (lf 123709890961569)) (lf 3260709)) (node (node (lf 85837127663780156267462668) (lf 1135009369000722476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023109831) (lf 1062972121699680338) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 801730898994544676) (lf 15772246187) (lf 15772246187)) (lf 3277173)) (node (node (lf 31338833158153) (lf 1008923976758116410) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960629963) (lf 828737103596027912) (lf 130306960629963) (lf 130306960629963)) (node (lf 2023639) (lf 9002812842170206535722) (lf 2023639) (lf 2023639)) (lf 963882483530252364))) (node (node (node (lf 11074183301) (lf 123159932780568) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025301) (lf 122609640030220) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439131) (lf 1098979471933243404) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 972888576092667978) (lf 2105595) (lf 2105595))) (node (node (lf 98966046916740) (lf 98963563118632) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738222026781) (lf 1004421476105519154) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 8117396136133673811988) (lf 1925351) (lf 1925351)) (lf 3506491)) (node (node (lf 221207) (lf 123159664312364) (lf 221207) (lf 221207)) (node (lf 5973286921) (lf 747672307484426248) (lf 5973286921) (lf 5973286921)) (node (lf 1135037413930598604) (lf 9002857874867945439268) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 15033720856)) (node (node (lf 59927477723179) (lf 117655261069376) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434569) (lf 9002902895471056437256) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007257) (lf 8707836073776157229098) (lf 2007257) (lf 2007257)) (lf 900805692213133336))) (node (node (node (lf 9740205143286557491204) (lf 123155771654172) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93696104730989123407757334) (lf 891794096455729172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869853) (lf 129749620490252) (lf 6241869853) (lf 6241869853)) (node (lf 17249050849) (lf 8707836095766389784658) (lf 17249050849) (lf 17249050849))) (node (node (lf 48932092846101) (lf 927851479636181032) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570810909) (lf 1062952873400983612) (lf 68723570810909) (lf 68723570810909)) (node (lf 1941733) (lf 945837291111841812) (lf 1941733) (lf 1941733)) (lf 3293511)) (node (node (lf 15100813469) (lf 1008916279773954100) (lf 15100813469) (lf 15100813469)) (node (lf 113813212455051) (lf 7748299118475156291592) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323242064) (lf 8707836070477622345764) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 13086752812)) (node (node (lf 100617462112403) (lf 1008926176720928840) (lf 100617462112403) (lf 100617462112403)) (node (lf 7852466259) (lf 747678904554258444) (lf 7852466259) (lf 7852466259)) (node (lf 16846315739) (lf 9003001997752602951730) (lf 16846315739) (lf 16846315739)) (lf 100059182366744)))) (node (node (node (node (lf 1106053) (lf 102258876825624) (lf 1106053) (lf 1106053)) (node (lf 64324987412517) (lf 9298140915524447191126) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 972867685371379724) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067180221) (lf 8117513249515194957880) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 9887797121270128132100) (lf 900805694897848348) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737953542185) (lf 891802892548751396) (lf 35737953542185) (lf 35737953542185)) (node (lf 1135030266232520860) (lf 6789149498030877360148) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3522841)) (node (node (lf 14698111123) (lf 918833285130780716) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 122609640030288) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 8707610890496253411364) (lf 1925227) (lf 1925227)) (lf 3342691)) (node (node (lf 1026919682161262724) (lf 1008919578443104310) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132458688525) (lf 8117315064743311228936) (lf 51132458688525) (lf 51132458688525)) (node (lf 13724936101522781798452) (lf 8707709970787567370278) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 117660831105088))) (node (node (node (lf 872488965) (lf 963882476215304216) (lf 872488965) (lf 872488965)) (node (lf 134702591025331) (lf 1062924286098661384) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101272279) (lf 972870983906312204) (lf 15101272279) (lf 15101272279)) (node (lf 9445872510601273245884) (lf 990895278289190972) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14161436819) (lf 4295327784) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 93464864358442) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564909216) (lf 7453286327881157722132) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3309863)) (node (node (lf 121506840682645) (lf 15032909868) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 1004423677678944344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792478765) (lf 7305739405685070168100) (lf 68726792478765) (lf 68726792478765)) (lf 3187075)) (node (node (lf 1400875) (lf 123158724673600) (lf 1400875) (lf 1400875)) (node (lf 129757137707210) (lf 8707691939896383438856) (lf 129757137707210) (lf 129757137707210)) (node (lf 16577781975) (lf 8117396148228301717546) (lf 16577781975) (lf 16577781975)) (lf 112161125695564))) (node (node (node (lf 4764803079) (lf 837755296490520604) (lf 4764803079) (lf 4764803079)) (node (lf 134702322458773) (lf 129749620613132) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003407855819) (lf 990895278289027084) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 8707836091368343273546) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 123157516566568) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 1004418177973239864) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 7748479269057321205780) (lf 1990891) (lf 1990891)) (lf 3473729)) (node (node (lf 1319067) (lf 15033303084) (lf 1319067) (lf 1319067)) (node (lf 13490512009) (lf 74772159496200) (lf 13490512009) (lf 13490512009)) (node (lf 1135037413930598604) (lf 7969903257133114802212) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 837759151358033948)) (node (node (lf 59926403915789) (lf 138553498501184) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 945830694042075144) (lf 6107619411) (lf 6107619411)) (node (lf 2105529) (lf 7969822200036403380274) (lf 2105529) (lf 2105529)) (lf 1134992876326060056))) (node (node (node (lf 13490004101) (lf 810733699129049116) (lf 13490004101) (lf 13490004101)) (node (lf 101717107859607) (lf 122605479264276) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 1062968266563715084) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 9003002018643323879512) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846089) (lf 123158993141800) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100906021021) (lf 122608834707526) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676901) (lf 1098959680724140052) (lf 15906676901) (lf 15906676901)) (lf 3293515)) (node (node (lf 352291) (lf 1008918478797242420) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 9002677715489687502856) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 6789167522324991524902) (lf 7852679251) (lf 7852679251)) (lf 119859854393388)) (node (node (lf 102816619585683) (lf 1135017065582559304) (lf 102816619585683) (lf 102816619585683)) (node (lf 679957) (lf 846758097832804364) (lf 679957) (lf 679957)) (node (lf 16846119099) (lf 7748479288848530505784) (lf 16846119099) (lf 16846119099)) (lf 113254932512792)))) (node (node (node (node (lf 1597573) (lf 1135009369000722456) (lf 1597573) (lf 1597573)) (node (lf 64325524332597) (lf 123159932960858) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164759) (lf 765703198936973324) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224653533) (lf 9002983986652628320312) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319049) (lf 918820093407363100) (lf 1319049) (lf 1319049)) (node (lf 12416639157) (lf 1004418176631062564) (lf 12416639157) (lf 12416639157)) (node (lf 778331) (lf 7969741118750436147220) (lf 778331) (lf 778331)) (lf 3473693)) (node (node (lf 8043618171440365453450) (lf 100059853537324) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 129749620613200) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 7305676355290286866468) (lf 16040960235) (lf 16040960235)) (lf 3309933)) (node (node (lf 10847144904496058220550) (lf 1135030263614505014) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436448781) (lf 6936741458422261956616) (lf 5436448781) (lf 5436448781)) (node (lf 16980549861) (lf 972868784883367974) (lf 16980549861) (lf 16980549861)) (lf 13087146048))) (node (node (node (lf 1409392645) (lf 1135019264605519896) (lf 1409392645) (lf 1409392645)) (node (lf 99517816152213) (lf 122606552645644) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 97861903990796) (lf 1794139) (lf 1794139)) (node (lf 1056831) (lf 9002956967253887303740) (lf 1056831) (lf 1056831))) (node (node (lf 29139004497941) (lf 15032746024) (lf 29139004497941) (lf 29139004497941)) (node (lf 846779546229620890) (lf 1004403883919212594) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 942183) (lf 8117369114535909539860) (lf 942183) (lf 942183)) (lf 3244331)) (node (node (lf 990879889489084564) (lf 123158724673580) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5436416071) (lf 1099000919121363032) (lf 5436416071) (lf 5436416071)) (node (lf 62129722466349) (lf 7969822192339821985828) (lf 62129722466349) (lf 62129722466349)) (lf 3506557)) (node (node (lf 12550758539) (lf 123158993141824) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139655) (lf 846751502105542664) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896665) (lf 7969840210036866383914) (lf 16577896665) (lf 16577896665)) (lf 123159665205334))) (node (node (node (lf 13355786375) (lf 123155771621404) (lf 13355786375) (lf 13355786375)) (node (lf 9002839869819446395028) (lf 738671709124853780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675210) (lf 1062958370958917644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 990907372917112912) (lf 2023647) (lf 2023647))) (node (node (lf 14429642899) (lf 123157785034792) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977645) (lf 1062972119954849848) (lf 35738221977645) (lf 35738221977645)) (node (lf 8929278100447367282850) (lf 891794095449096212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821)) (node (node (lf 1826971) (lf 837768491032854580) (lf 1826971) (lf 1826971)) (node (lf 50033081294923) (lf 6051198663690790535176) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 972867685371740196) (lf 16040943823) (lf 16040943823)) (lf 123158389817372)) (node (node (lf 1958059) (lf 1008918480139419720) (lf 1958059) (lf 1958059)) (node (lf 120410953375891) (lf 1098953083654373384) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 9002857882564526833714) (lf 2056315) (lf 2056315)) (lf 4295295000))) (node (node (node (lf 1812045835) (lf 837755296893321244) (lf 1812045835) (lf 1812045835)) (node (lf 828762948696850582) (lf 1004421474092253204) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123709890977997) (lf 6125057704176870785044) (lf 123709890977997) (lf 123709890977997)) (lf 3227913)) (node (node (lf 84628054252196339615170568) (lf 981902372551442472) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1135011022429913244) (lf 1004421477447696454) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1958119) (lf 8117540251321749930004) (lf 1958119) (lf 1958119)) (lf 3244369)) (node (node (lf 1400995) (lf 1008926175378751540) (lf 1400995) (lf 1400995)) (node (lf 8043708269824413548682) (lf 7305649318299359805448) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846332147) (lf 8707628905994274553894) (lf 16846332147) (lf 16846332147)) (lf 819754099167117364)) (node (node (lf 8929043885775664726162) (lf 1008923977966075980) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 958553) (lf 945837291111350284) (lf 958553) (lf 958553)) (node (lf 68727329366109) (lf 9002857885863061717048) (lf 68727329366109) (lf 68727329366109)) (lf 819754091852234776)))) (node (node (node (node (lf 1597575) (lf 15032909848) (lf 1597575) (lf 1597575)) (node (lf 33538661720085) (lf 1004392885984198664) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 91264834125836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664527037) (lf 891816085681651772) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10134659219) (lf 8043744272225569259548) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 1062972118612672548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 6936741465019331723284) (lf 1827035) (lf 1827035)) (lf 3440927)) (node (node (lf 51131384569877) (lf 102258876825644) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736546106405347334) (lf 1004421478253002834) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040943819) (lf 8707628904894762926116) (lf 16040943819) (lf 16040943819)) (lf 3457393)) (node (node (lf 1035927981061849222) (lf 1008916280176607290) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315628109) (lf 9002776794681489833992) (lf 7315628109) (lf 7315628109)) (node (lf 1135041812513980596) (lf 8707836071577133973542) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 123158725419080))) (node (node (node (lf 172037) (lf 981902372551442456) (lf 172037) (lf 172037)) (node (lf 103916265447573) (lf 122609103093772) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608357357961242) (lf 101160438923276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 972886377069412422) (lf 974959) (lf 974959))) (node (node (lf 83417800140907063963435012) (lf 98960341893160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126002723126591642) (lf 97862910869554) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925349) (lf 7453313349478921994260) (lf 1925349) (lf 1925349)) (lf 3326259)) (node (node (lf 990895282853224596) (lf 123158993141804) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 44535120453641) (lf 1099008059235991647) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016824868412175078228012) (lf 846766895268331556) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 13086752792)) (node (node (lf 33538124898341) (lf 123159127375936) (lf 33538124898341) (lf 33538124898341)) (node (lf 130856783569098) (lf 8707709954294892953608) (lf 130856783569098) (lf 130856783569098)) (node (lf 16577667257) (lf 8707755008982864412714) (lf 16577667257) (lf 16577667257)) (lf 138553498820732))) (node (node (node (lf 1122313) (lf 837755296490553372) (lf 1122313) (lf 1122313)) (node (lf 31339772796967) (lf 1004400583371014164) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1062960569982205964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 1098997064119550032) (lf 8658067569) (lf 8658067569))) (node (node (lf 963870385950048390) (lf 15032909864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311917) (lf 103360469008444) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693605) (lf 7748542319452104507412) (lf 7315693605) (lf 7315693605)) (lf 3293509)) (node (node (lf 2214830105) (lf 918833285130879028) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094859710474) (lf 6936642379230459625480) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1958095) (lf 7969939285930133831716) (lf 1958095) (lf 1958095)) (lf 10939662376)) (node (node (lf 92487031319406406334308386) (lf 8043744296414825070664) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1089990970752647314) (lf 9002983960264349253640) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599027) (lf 1098976173398556722) (lf 16980599027) (lf 16980599027)) (lf 15032713240))) (node (node (node (lf 11476885643) (lf 918820090991345692) (lf 11476885643) (lf 11476885643)) (node (lf 1107986125593821334) (lf 1098959680724000788) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733389981) (lf 6936714443421567451156) (lf 121510733389981) (lf 121510733389981)) (lf 3244301)) (node (node (lf 3959660571) (lf 119854284357672) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 1099000917913403462) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 9003074038853966594068) (lf 16040911047) (lf 16040911047)) (lf 3359067)) (node (node (lf 88253503491431971867082756) (lf 900819985864589366) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679437) (lf 8117306057544056471560) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 828753596270444582) (lf 16577880243) (lf 16577880243)) (lf 102265520652346)) (node (node (lf 33538930286643) (lf 1135030265090900044) (lf 33538930286643) (lf 33538930286643)) (node (lf 761877) (lf 1098959680723648524) (lf 761877) (lf 761877)) (node (lf 114852675792889672658419804) (lf 7969903268128231079992) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 123157382332440))))) (node (node (node (node (node (lf 90119) (lf 123157516566552) (lf 90119) (lf 90119)) (node (lf 33538661834773) (lf 1135030265225117774) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215052822) (lf 891802890870751244) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067245789) (lf 1062950674377605176) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 42334217805837) (lf 7600959364060951412764) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953558569) (lf 1004403882979688484) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053652125) (lf 8707601874500905631764) (lf 139103053652125) (lf 139103053652125)) (lf 3408153)) (node (node (lf 12550643867) (lf 837768490630152236) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 1098989367538212938) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892553) (lf 7305658340891777351716) (lf 1892553) (lf 1892553)) (lf 3514795)) (node (node (lf 125356406513826) (lf 1008916279908171830) (lf 125356406513826) (lf 125356406513826)) (node (lf 6241755211) (lf 747672310303211528) (lf 6241755211) (lf 6241755211)) (node (lf 2007157) (lf 9002839861568947552294) (lf 2007157) (lf 2007157)) (lf 112163272884288))) (node (node (node (lf 1597587) (lf 123158724673560) (lf 1597587) (lf 1597587)) (node (lf 103916265447603) (lf 945830694914506760) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106505241) (lf 846770192460890124) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513900345000124) (lf 8117477222917199183932) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161207443) (lf 1135030261869674524) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 1098969576328912934) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564942040) (lf 6789203541226405904404) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309861)) (node (node (lf 85837127663781805736230924) (lf 109955995140140) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393151111) (lf 1098993765584724050) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 7969795170742057713700) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309941)) (node (node (lf 1333096278779019300) (lf 123157785477178) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 129757137707210) (lf 7748461248061741924360) (lf 129757137707210) (lf 129757137707210)) (node (lf 2023607) (lf 6936804527508742930474) (lf 2023607) (lf 2023607)) (lf 981896882039767116))) (node (node (node (lf 90169886703749) (lf 15033303064) (lf 90169886703749) (lf 90169886703749)) (node (lf 103915996881045) (lf 118753631862796) (lf 103915996881045) (lf 103915996881045)) (node (lf 138003542139083) (lf 909830483788398604) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 990902974870585418) (lf 2105591) (lf 2105591))) (node (node (lf 810733704834072708) (lf 100059853537320) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723839311931) (lf 1062972119552196658) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 8707691946493453205524) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 778267) (lf 117655261069356) (lf 778267) (lf 778267)) (node (lf 48933703852041) (lf 765686706262343688) (lf 48933703852041) (lf 48933703852041)) (node (lf 138554371817700) (lf 891802891542118436) (lf 138554371817700) (lf 138554371817700)) (lf 15033983000)) (node (node (lf 59926403964941) (lf 123159932780608) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843418185) (lf 909801896888844296) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007225) (lf 9002983978956046925866) (lf 2007225) (lf 2007225)) (lf 918820090991050776))) (node (node (node (lf 9740205152082650513412) (lf 85769423519772) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107957927) (lf 1004411578487455764) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605901) (lf 134148203872268) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105569) (lf 9002984000946279481426) (lf 2105569) (lf 2105569))) (node (node (lf 31338296188937) (lf 123158724673576) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723570745373) (lf 1099000917242314812) (lf 68723570745373) (lf 68723570745373)) (node (lf 2007269) (lf 972858889278717972) (lf 2007269) (lf 2007269)) (lf 3162443)) (node (node (lf 1843361) (lf 900818889037381684) (lf 1843361) (lf 1843361)) (node (lf 129207314784459) (lf 7969660047360073564168) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200723024) (lf 9002983975657512042532) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 112161125400620)) (node (node (lf 133602945179827) (lf 981894677446475848) (lf 133602945179827) (lf 133602945179827)) (node (lf 5973368853) (lf 765693303332175884) (lf 5973368853) (lf 5973368853)) (node (lf 16846315707) (lf 9003074055346641010738) (lf 16846315707) (lf 16846315707)) (lf 4295327768)))) (node (node (node (node (lf 1138821) (lf 918836583665713176) (lf 1138821) (lf 1138821)) (node (lf 64324987412501) (lf 123159664525398) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415303) (lf 990882084149297164) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067049149) (lf 9002956965054864048184) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 9887797121271134789642) (lf 7600977378459460927516) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 35737953542169) (lf 1004411579561197604) (lf 35737953542169) (lf 35737953542169)) (node (lf 1135028616763637916) (lf 6936723450620822208532) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3375389)) (node (node (lf 12550627467) (lf 123157382332460) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 118753631862864) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 9002758795676143108132) (lf 7315742795) (lf 7315742795)) (lf 3178861)) (node (node (lf 1368103) (lf 1008923976489680950) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 8707610875103090622472) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980549875) (lf 9002857875967457067046) (lf 16980549875) (lf 16980549875)) (lf 119859854393408))) (node (node (node (lf 1409359877) (lf 981896874993221656) (lf 1409359877) (lf 1409359877)) (node (lf 103915996995749) (lf 1098953083654496264) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 990885382684229644) (lf 14564384969) (lf 14564384969)) (node (lf 1056887) (lf 1062952873400860732) (lf 1056887) (lf 1056887))) (node (node (lf 7748434236364146507923) (lf 109955994976296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 1004418177033715754) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 801722102901522452) (lf 843877) (lf 843877)) (lf 3424553)) (node (node (lf 121508719763613) (lf 7516717100) (lf 121508719763613) (lf 121508719763613)) (node (lf 8486466154191170060422) (lf 1062968266563772504) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722662957) (lf 7453313358275015016484) (lf 62129722662957) (lf 62129722662957)) (lf 3219847)) (node (node (lf 10994520700901422022666) (lf 109958679560256) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 129757137707210) (lf 9002839845076273135624) (lf 129757137707210) (lf 129757137707210)) (node (lf 16577781943) (lf 8707691958588081111082) (lf 16577781943) (lf 16577781943)) (lf 123159128072270))) (node (node (node (lf 4765048839) (lf 85766202261532) (lf 4765048839) (lf 4765048839)) (node (lf 6936804533563976614036) (lf 129757338238988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 120410684874907) (lf 1062952873400696844) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 9002983996548232970314) (lf 2056431) (lf 2056431))) (node (node (lf 5838675991) (lf 100063074762792) (lf 5838675991) (lf 5838675991)) (node (lf 33539064438813) (lf 972878680957845560) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 7969840197942238478356) (lf 1925315) (lf 1925315)) (lf 3506497)) (node (node (lf 1319063) (lf 138553498501164) (lf 1319063) (lf 1319063)) (node (lf 14564270217) (lf 972852292208394248) (lf 14564270217) (lf 14564270217)) (node (lf 138554371768524) (lf 8707773020082839044132) (lf 138554371768524) (lf 138554371768524)) (lf 89620667170844)) (node (node (lf 59927477723149) (lf 138546787516480) (lf 59927477723149) (lf 59927477723149)) (node (lf 63228026216531) (lf 972852292208951304) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248755897) (lf 8707691962986127622194) (lf 17248755897) (lf 17248755897)) (lf 2953117720))) (node (node (node (lf 109960357789828) (lf 7379508363183486566428) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669479) (lf 945837291984273428) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 1098997064119549964) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 9003074076237361938520) (lf 3318163) (lf 3318163))) (node (node (lf 84626873552489231146975240) (lf 112157702848552) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100905971869) (lf 945864779774967878) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443547813) (lf 7969939277134040809492) (lf 16443547813) (lf 16443547813)) (lf 3342667)) (node (node (lf 417827) (lf 9298077846437966217268) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 6272631650169745866760) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 7305676356389798494246) (lf 7852679219) (lf 7852679219)) (lf 15033720876)) (node (node (lf 133603213631667) (lf 7896134317226884448332) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852417045) (lf 891794094777597964) (lf 7852417045) (lf 7852417045)) (node (lf 9298289549712696230074) (lf 7969840217733447778360) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 15032746008)))) (node (node (node (node (lf 1138823) (lf 109955995140120) (lf 1138823) (lf 1138823)) (node (lf 31339638464533) (lf 1135030266030424154) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 828753594659684364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224653501) (lf 8707854095871248138296) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1310856) (lf 7896134290838605381660) (lf 1310856) (lf 1310856)) (node (lf 12416630964) (lf 972867685841567780) (lf 12416630964) (lf 12416630964)) (node (lf 778327) (lf 8707610881700160389140) (lf 778327) (lf 778327)) (lf 3490077)) (node (node (lf 1286173) (lf 963870381587218476) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 134148203995216) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846266603) (lf 765702101975515172) (lf 16846266603) (lf 16846266603)) (lf 3342701)) (node (node (lf 88859811120682653817520134) (lf 963872580610555962) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625501773) (lf 765686708812726280) (lf 59929625501773) (lf 59929625501773)) (node (lf 16980549813) (lf 1062940778772955174) (lf 16980549813) (lf 16980549813)) (lf 138551552344128))) (node (node (node (lf 2483134469) (lf 963883575726948376) (lf 2483134469) (lf 2483134469)) (node (lf 134702322573477) (lf 122607894986764) (lf 134702322573477) (lf 134702322573477)) (node (lf 51133398278219) (lf 1098976173398310924) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 8117540273311982485564) (lf 1007735) (lf 1007735))) (node (node (lf 1946361877) (lf 7516553256) (lf 1946361877) (lf 1946361877)) (node (lf 1126003273486450858) (lf 1004406082942500914) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 942187) (lf 9002812830075578630164) (lf 942187) (lf 942187)) (lf 3309867)) (node (node (lf 8117414157133615939732) (lf 109958679560236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5973286983) (lf 1062970465587028060) (lf 5973286983) (lf 5973286983)) (node (lf 68726792233005) (lf 8117396144929766834212) (lf 68726792233005) (lf 68726792233005)) (lf 3539325)) (node (node (lf 15772115115) (lf 112157702848576) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717255) (lf 7748479262460251439112) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896633) (lf 8117414162626811232298) (lf 16577896633) (lf 16577896633)) (lf 123159933378650))) (node (node (node (lf 11208417415) (lf 85769423487004) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 1004392886789505044) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191345281055680184474) (lf 111056043720716) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 1098993765584617552) (lf 1958111) (lf 1958111))) (node (node (lf 12282159239) (lf 1135009369000722472) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977629) (lf 1098979471933562936) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 7969885233938512265236) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 1826967) (lf 1008908583192444980) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 6124985639985762959368) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958123) (lf 990882084149657636) (lf 1958123) (lf 1958123)) (lf 10939269160)) (node (node (lf 1958055) (lf 918844282663174216) (lf 1958055) (lf 1958055)) (node (lf 1089990970954113218) (lf 8117513223126915891208) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615707) (lf 891810588123512882) (lf 8389615707) (lf 8389615707)) (lf 109955994943512))) (node (node (node (lf 2885787659) (lf 1008908581581832220) (lf 2885787659) (lf 2885787659)) (node (lf 1107986675685277862) (lf 1004423673115541524) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 139103322218715) (lf 6272631656766815633428) (lf 139103322218715) (lf 139103322218715)) (lf 3293449)) (node (node (lf 84628054252200188107210760) (lf 123159664312360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138551150198940) (lf 990900776048754758) (lf 138551150198940) (lf 138551150198940)) (node (lf 2023655) (lf 8707836061681529323540) (lf 2023655) (lf 2023655)) (lf 3227987)) (node (node (lf 1466531) (lf 123157382823988) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 738665111048454152) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662547) (lf 9002776811174164250662) (lf 16443662547) (lf 16443662547)) (lf 918841538447507508)) (node (node (lf 8929061900174174208146) (lf 9298122895628379537484) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729109) (lf 972858889278226444) (lf 729109) (lf 729109)) (node (lf 68727329366077) (lf 891813886658396216) (lf 68727329366077) (lf 68727329366077)) (lf 98960341893144)))) (node (node (node (node (lf 1204363) (lf 7516717080) (lf 1204363) (lf 1204363)) (node (lf 64325524299813) (lf 1004403881100640264) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798001593970114710) (lf 972868784883023884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664395965) (lf 7969885255928744820796) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10403094675) (lf 1008923974744850460) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 1098968476817285156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 7453250299084138692628) (lf 1827031) (lf 1827031)) (lf 3178789)) (node (node (lf 51131384569869) (lf 918836583665713196) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504451858438) (lf 990907373118521426) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040943787) (lf 9002776810074652622884) (lf 16040943787) (lf 16040943787)) (lf 3482023)) (node (node (lf 31338833174565) (lf 900822187572265018) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241755149) (lf 6936777487219280986120) (lf 6241755149) (lf 6241755149)) (node (lf 7986667575) (lf 9002983976757023670310) (lf 7986667575) (lf 7986667575)) (lf 109962102440008))) (node (node (node (lf 303109) (lf 123159664312344) (lf 303109) (lf 303109)) (node (lf 134702859493557) (lf 6375997452) (lf 134702859493557) (lf 134702859493557)) (node (lf 104576584825608357357895706) (lf 972878680487821324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 990900775847329862) (lf 909407) (lf 909407))) (node (node (lf 810733704834072708) (lf 900818886352863272) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548349) (lf 122607492530226) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 828743700665794580) (lf 1990885) (lf 1990885)) (lf 3424565)) (node (node (lf 270363) (lf 112157702848556) (lf 270363) (lf 270363)) (node (lf 48933166964745) (lf 1099008066416705644) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016824881924623227781164) (lf 7969840206738331500580) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 109964249595928)) (node (node (lf 24741897609229) (lf 113257214492736) (lf 24741897609229) (lf 24741897609229)) (node (lf 130856783569094) (lf 9002857859474782650376) (lf 130856783569094) (lf 130856783569094)) (node (lf 2105589) (lf 972870983906623530) (lf 2105589) (lf 2105589)) (lf 85764859985944))) (node (node (node (lf 22541666164743) (lf 85766202294300) (lf 22541666164743) (lf 22541666164743)) (node (lf 65424633258023) (lf 828743701672427540) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 115454224498700) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 1062970465587003472) (lf 8658067521) (lf 8658067521))) (node (node (lf 31337759301641) (lf 7516717096) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723839311901) (lf 945859282216828988) (lf 68723839311901) (lf 68723839311901)) (node (lf 958565) (lf 7969903248337021779988) (lf 958565) (lf 958565)) (lf 3342661)) (node (node (lf 4362346525) (lf 123157382430772) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691929477130) (lf 7305577260705321746440) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 70926084186193) (lf 8117513238520078680100) (lf 70926084186193) (lf 70926084186193)) (lf 107214463729708)) (node (node (lf 92487031301390908245950482) (lf 1008923977697640520) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 9003001974662858768392) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 9002956961756329164850) (lf 16980599019) (lf 16980599019)) (lf 7516520472))) (node (node (node (lf 13624369291) (lf 123155771818012) (lf 13624369291) (lf 13624369291)) (node (lf 1515577) (lf 1098959680724262932) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 738671708118220820) (lf 139103053766813) (lf 139103053766813)) (lf 3293453)) (node (node (lf 6107144219) (lf 15033303080) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 111057050402890) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 6272640672762163413028) (lf 16040911015) (lf 16040911015)) (lf 3391835)) (node (node (lf 88255274378863047984037892) (lf 918834384642506806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436448843) (lf 8707601867903835865096) (lf 5436448843) (lf 5436448843)) (node (lf 16846315731) (lf 7748461264554416341030) (lf 16846315731) (lf 16846315731)) (lf 107214866481210)) (node (node (lf 31339638579237) (lf 1008923978100293710) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852498965) (lf 747687700647411724) (lf 7852498965) (lf 7852498965)) (node (lf 114852675792889672658419772) (lf 8707773031077955321912) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 98963563118616))))))
set_option maxRecDepth 524288 in
private def p25601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cb425c42fd8e5a0bf2321c73b0c8512e638484b88d371c3425c466d8e1612e20a5c69d029519a634d814a801719b400542fd8cd2002a14ec2fd05390a7e17e829e887b125421e4405892e1012203c497080d39d61e38e749e3b05cc78e4f2582ea3c92791c30f1e453b462828ed09df3144c77c43df8b060f7a756c4dd1d5903260b880c89d0b11fc7424185808a06120c3c171030d115624e845486f70c341bd4375861a0dd21b9c30d06e53a060bb8e80877712841dd43b989420ee21dfc4a1077d0f5e18783d6833b05cc0ce41bb82ea06ea0f8c17703e107d60bb81f487b30c3c1ec432f86160cba20fc49f083d107624f841c8837127c20d41f982ee07e20f9c17703e507de0bb81f686630c2c198432d86160cb2194c30b06510cae185832a86ef0c341bb4379861a0de21eec30f07b9105e24f84168833127c20c44a9893612a222ec49d08b9116624e845888af127422b445b893a116a253c49b094d12ae24d84aa9e670c2c7994f1b861e3c6a785c1751e15062e277818a9d47127c751413d82ee04f229fc1730a7d3ce609880c28d131cac3444f37880234ea79ac4fb0339366e7978c9907ee367a357c72b0d5d1b0639586c08e4f1b743934c939926366a799c05b0a0a0cc2798c1770bc617740fc497d802a13040c448c987ea0fac2008cee900725f440187d705122322401c293100525f640b897d051623621edc30f07b53cbe1fa84011929324e1f5840119253cb60b884fb1d1a00340ce4f2b82be0b1407e81209e5304440ac46998da61a624e2c9c5079a2722734ccfb07da39a21edc58307b5366e64c83ed1b353c9e66983ed1c690f6e05683da9e4b0c3429284d49e47028c1ee4f2189fe3c7278fc3e907e2357278ec05303393c6e24e849f07ad13fe28184ff0cb1077e0b781de9e330c3c05183da9e2f178c15c4c859e2e32041f48c849e2f0ff41f68d5e9e2b0c3c1ed480390060a1c40b4f1389da062233bc7050ced3c46020806e9e1b058c17684871e193c3e2f182ba9e1b041c09c4f0b8a4a02040dd4f099dfe3c120d7c16d00ee06ba783c55b0aae1352782c16d00ee06ca781cf0301da038c5f54f03987e03845fb4c5b98b63c0c1c48c709e070e1c62dcc5d073a316a780c51102da01dc77281b31dff3a4433d4efd9726326c0718daa9df715d42bc82bc9df305b403d81b28dbb1c1436e46838d8e1a0a5ebcbd707d62f7a77bc4bd097e17ba741c5051d053bd605d81209de7139427d8eca9de3193c0cd81d8877b126c1de4eef8e3e1c742b34eed8cba175c29884670c061594775c7310e661c6a774c65f0609062e0b8824d03153b9e1c984db06253b9603b8eb09dc71374288816d00ee3ab40d88ee19d221a7a76fcecb0cc6196276ec5bb0b9a196276dc07b03611aee39686ba9db33b64299853513f93b6649e8531129d3b5e0b88241031701140c543df815a0f7a131c2ff04c53b56019831300ca19ce33986d69da700cc1894ed184ce3a0a767c3a118c13b3624f854f0052040c0ac46918e661a42765c5df0bba1352741c1731d05315e62b838b0712319262bce490742315a764c52106ee0dcc01085e509a93b1e0d08d58978f2f4c1c48bc69d8b178423f86288c5b12843164ec397a60e845a64ec1873a0e7c6324e5f98c60e8472f4ebf89ca14642a44ebd893a17b432c413d8b0602b40fa413b8276053409e4eaf89723abc29e497f85260a2c4bf431f89e6013c18f4ebb83423ae60bf8eb780ce1a8635086738e5e19ca335c4e909ce1394709866b187d3ad637386a29d671be439c86849d6300b41cd808c9d5f1c3c39687089d5b05a401b81cd03051c46189853d0db21b9e39487108d670e4c701466b9a6a073401b8e1502d2135c26184bf07421b9c7568ea50306373466181fb043e02840fb8def05320a846d580770a2206cc359866b0e1e162c29e46e78742130425f869f0cd61b9c20083fb07d6330c7088e0b01460f7421a84411bfa01e4287835e9d5b05bc26b84e909ce34d470a81cd041a060a755c5b101b609e2754c6e70e5a1b52753c1cd187d3a96270822303053a8e2d880db08353a862d985bf0cb1032627481868187032400880c2895b126c2564e9f8b723a762e586589d330c3474c453f89f609b402b819c8a7714fc258853a9d37027405f4e998a4a02041bb4e979d2e334c1218cb89d2f092411d8cc8813f09241178cb6813b027c04e81588c5b15741de462b8c5619143164e7f82ee08e473f4e9589420ef2372c7050dc93a4e39686e68dc319ac3704e918e5a1aca0c2c17104820612747c53d0ddb1b9c396870e8cdf19bc376418982e20622355c72d0d553a360b884e903113a2e5f18c05047a300a35ac7290d6906360b8818c9d1305c4274818c9d0f058c09a454f81aa0364014454b8a9e12f42a540d781ae034c0144e858bc2042422c4e8380b60672183c2fb060d3a0611580a103e939fe050857903e937fe1c583a11bfd39e608381051cf139f61fd83e91c1d05fe0b4817e9b9339dc6e48e7d1a8a07fc6ea4e779cee08540fe82111a5139f610182191a4539ee21b87a69b9339dc6e44e79814200a426981f69cef39dc104821f1a4139de69d82051ba137266958dc9041a37d273ac3c513e139ce1e383c313b539c67388e73005a00c45f14e739ce22d5401b8b409ce300bc01a803b1685) (q (ReplayFast.packedGroup 6 0x10ca838c04120df014c037506d893e12845548f3315f941ae24d849d08ca27e2834c51b0a8d0636124818ca013138c8045067874a40ea832c243030d418e02784f306394186125859ca0bf1274250905d810214941bd505b8af207da82cc61f0919415e2f8848ca0ab127c24e83dea0a70a84178505181420312827c629047e188a826ceef05fd412e33083029ddf3bbc36650499ebe1802823c3e3148a410e24f849d208541161f58a449e3715dc78d504381460f621efc30f07bd41063108131091940fe0218f12a07b088c0c04f6f89da091c7b7503b893a128481cc51906e50cae02a832a8953199424284a8a06f17b408982ba901b0b7c169880c9ec7197c2eb8f629e87016c7a1503585d63c5a819c0ab1e2940c60a68096a05f199c771502d853206ea815c04f0329404e27d9012a05306fc5cd502780f23f42812c4f90659408e1508f0aa043178422a501f8a36152280ec5ad09a9406e2928378a0330e6c049501780f20e3c0464489891204242485015841a32ba808c0790a1e4042782c511038e3c12809c267033940461c7835ca01f0e84189500d8c9a191c805c59b0c493ec62d88fb0a01300fc0c14e8f80f2143c1c78e8f06b9401e2bb900588823c8a091c15f0245400e273859ca003186c7ffc4eb0b393ff61c4850f0a793fee00481e08d7b0b1c484469b83c21af434d4ff985be24927fbc0a301813fd635581949fe707340bf4ff183023fbe7ad83129fdb15dc26a46e58dca19b27f5c13101813fa625d84c50a9122ee22083d68fa31f4445d4fe780ee02327f2c51306b93f8e33f808c80d303b40344fe188123f7e02a832e9fbb01ec289835e9fb701e47584fd985a624727ebc6f50b193f56056858303f13f4e28c854482fb05f47e8c6a301193f3e0228e8c92b30b144ac4fcd8536144478246a38cfa1a8a7e5c86d10d60b1c4394fc988123c627e3c409069213e41974fc58082028c06248bd8aee3c8a3e8c7d1050e0a2c3fb47d18fa20a2445e45819eb605fa2bec5810af9180e2ec86029f8732fc70482231a613f060b181388d4300c40d284e1043201a435081809f7f044c2f684589eff19947bf429d81fa176414e44a982ca12a27dec16709593eee2cf80d104c93ee63f085330fbd3ede2a985609f6b2eb40718cc69db33ed476c894c9f6b3b6450c853713f53ece08e811f17ed3ec606d841e922f033406789169f5f13140dd4103820604ca728cc5b07160e8472840ab8156029c0ac4fad820e0ba40994fab82c20b6432f828f06093ea608381589f4f04241b3845a9f4b15741df426381a2098a361c0dd02b10a7e14f86c30d913dd61768f749f47041c78b4fa181fe119477a4f9f8a4606ea7cec5d70c053d3e7a781268d8b1b1409041f1814207c27cdc0db08393e66187830d08ad098e2cf82629f2f0da4088845a9f2b0d843248e948d8b1a5c362414b8d12052a34cc6990c013e4e0468f918d021b7a772cee506253e3e09d8139012e01040358f7a9f1b010439d80289f1738ec2008cce9f131a2436582fe9f0f01040624f85821211e409c4f8382260ae27c0c4ef030d3dfe24084aa82470c1c0918f7d8d2e1b3a76dc6651db53dee081810500513de62bb8f189eef056413881d89eeb041c7874f738a7a3dc634087168afb15f432c4f6f808a06327b6c03901213dae2f084770c513da607e82c502453d2616f8f489ecf194c0ec4f658cbe3d8e1838f618c063d7e38486c89e8304247a04f518cc23d427aec66509023b8a7adc6a90dbd3d66182868b01ed3d5e06b827a9eab17b422e4f53816e03ca7a8cf351dd2159221fc5310cba11cc07f85d706aa180c39a843e9e9f1a4c34480f28d331a6439b4f4d839a30aa7a5cc2d039a37127a4c65f060d1a1e34380f09e8f13b40c34f458212116a7a1c505065d1cd636387349e830d8422d4f3f89ba3ad60e68ead1d6a14f279ec3610c593cee0b2848309551c0e08985ed08b51a3605b81208c630c841df8653083915a634687028ac715a431885629e6b057c794c661060d3c8623c84aa9db7121476d4f018d920c1a779c0fd02453ba636887229dcb0bf436a4ee382ce12aa343c6910d0d3b6e0b284aa8d171a2c3674ec9879a10f2760c4fb1e393aee2eb843c9d4b01147444e7987620eac1b0848c9cbf033c079473b80a2056239cc0431d111cce056858303ed1cc60068019018d1cbe0b98f348e5b05cc790472b80623aea394cec11cbd1c960bb8e788e3f1274794471d838e3c0238cc1731de51c3617d8ee88e0f073477147058a263b6a380c1c71dc91b4e01d8ea486130c34764409f848e027a0bec16902f90bfe17d8308836705b40d941b182da06c2132c2ff04c9065e0b58196832b05ac0ca419382d6064a130c2ff04c106060b48180830705a40c141e182de07820eec16f03b90c1617d830486070bec181430185f60c0221dc495087510fe24a843e8873125421c46d18da61b42346c6d30d191a5e38386968d8f1c1c380468b8e0e1a2a354c6c70d511a0636386808cf31b1c33c46bd8d8e1af2005c705001519fe382867e8e171c7c38e46b18e3e1ac235fc72b0d7d1bee39586fa8e131ccc39846ff8e661bfa361c7330d851ae639986b88cd31ce433446fd8e721bf237cc7390df11bd638c87248de71ca437a46eb8e521baa33ec7290cf91a7639786f28973) (ReplayFast.packedGroup 6 0x2482886c1bf2219465e0a780969c4f0e441bf8e26a32b0c2c1a8518582c2057c3e44e519ca20b1c16f88769ca326a416288a698b746140fc45938b263c1a0cbc38b1bf503ee62d839f1ca1002e07d800a809f013c0cb468d88e21a32166c2cb059a220a8c9c21d19d9464628a8544a31f02b41ee518d88ee188a721ce4306722f528c5c14d095546265bd833d1a9145e65e791791c0544f632786532279461e41383c51071461632b80a52239460e43f899905a627328c0cddd040a356a6e9cd3d1ba608347184261819a09828bfc3c3113145f60268eb980623ae271ecbc3179e0ce471e517b88ca271a8bcc0e119cd45de00f81f6a2eb13f4194513fa28a44fa8b9c2c105ae0b6443c5171903a057443f4473939626f41e189b488d711cc23589f8a2df136c339516d8a3a0dda314c623049218a2049c0b708de024a724c3c306aa39224b7c5330a6a25ba8b5c15d1ea53e8616b8fa0a2d313d42854485890a0bbc314414582ba05141825167816e058416f84710e1a051636586cf0d121a5c0a25165829e106a7c1c1eb1f05217642e885b058a241a42ec2d7058221720a5c0cf0295458e327865303de457e8af827c8d3705bc34d516188623ef28afc1530579457628a8546a2b705cc0bb8276828b051407951598c9e19241778624a2af08bc31246c588e20a7614e82d301fa1b128aac5150a9142b62ac90aca2a7038463f515190ce0b7c4a850e3a1c638a28a7c657013a0302846c28921194536172885ea297044c17b46b38d66384a8a4c2430c49451e11e862481b3106c20b80d906594516187830b082d450e0bb830f0b0613523b8c76f0ee213528a0c1e704f110f61078d268203176c080843ca26b44d43f180bb0f7d44fe2a7841ca25b10748968416a27b11740a9841e8fdb1fb41e087eaa27724d44a083c1127944e616f8864824b02dc0924f4588fe3d1289bc0db04f90346068840490e302dc05c8870a26b02dc05c885aa02b40546ad8c7f041e3492899c3cd080944c60b190b0a25f0f141e38938a25b03541ee512b816e1d0a779c2cf1de544a63458742a24f0334079512588ee116a891c70d1ebe3e72890c09d01b9447e1e289bc8297052c079511d8152056288dc3c5128137fe6ff8c43071230ea88cc5fb0bee386288bc11302160f7288ac0db04f5444e01f81808b0300fc2c0502b89e640aa888cba5067237da887c43b0dff1bfc36445818b02434a886c0370d463f9a885c037011e1a8e351817ea21302d4077500b869e01ba093c2a104a90496092813f024d05060ed826281f3193c324900a81eb03e40a080f4828b0514090405780ae0672467c7df11be0a244674f5982c23d626a7cc110716353a028c051083d441e1c98395182126e629989b8a20b11ec3115103a2060d041a28b76a2072dec1a18d54a203044c15e50f380ae43ca478c5330a6a23c287fc04b0ce543c68788b76a1fb0164208832e832b13cc0ca8066a1f7003c00b806ea1f3356c1018d24a1ef0a3c45650f587123b4a879c26d033943c619c8d46a1df4334876ceff1fcd43ae15381baa1d3244c298890ca1cf14c44984f4f814207d2049c15d1e9d023e0498003011d19ce0198672a1cb0d3402a90248ce7019c3398ed2924b439416c82c11249439648e82cd1261311e1c48c4698130e841c48c08a1c70e2c62750e182c604ca86fc8b711de14dc48150dd80aa0cb286dc8e105ce213a86cc8b910960b7c45650278706409a388c4db0e2140660169018a18313d48604ff3806e3fca84dc03b2135424e27590929ffb136c7fe4fcd838a3f32869c4e321a543360e390cca1af0b6c79a506b88de41aa14ec2d305393c860b28f209f4f11f47d34f4982be3d227c2c1651f093d0623e8f408e0b05b438246d382d21b4a86ac0431d193a1624e8e84a1a700fc18950d185e60be4867c107057931d6687840118e9433603b85110361432e2208378811301e404450c9808a04c412380c69f1f058c7c750c780aa0d2c7884f9b8b623e6a862c4f509ee196222cc10908b12e9e5d783eb174d2f0e1a183351785430e28e837aa183145427284d4a17f11f41ee50bd89fa0cb285dc9eb0852212285cd0b91966081464150b9843a081c69350b7818a04d285acb97169a2f4c3838b76a02b405410582231bb9405680a8ceca16715f40fb50b1894205623a1c16101e51d063a0874309a942be85780bb016e1fda857c7c3017221b2856c55509a93e5623a83611f2a12ac0a6845b0c9e3a52855c5330cba1592854c6490c9e188a853c163012d3da60af8f68a14b2c2482f8ab2a147088c1078a84a14313bc1248186a13f13ac84ec51b2125426e10b8180a1334264542821d156d4266105820715153b860b486d31dc21c1284bc3c311e541962779064a12b04cc2465077893e128483b50938c3a151a816c6bb02de12e40f0850d205906560ca86ab0ce1424684881ff04222ada848cacb040a2ad2847c28f211b03cc34583048d37026c2b8869aa11701140c45089803e003c060472b80961caa843c6df0d023f9a842c1fb0185420e1da90629f233e440485081847a030a82bc11720ad093612682470c494166098849b093a416283fc045048e3a2283ec23d05f1410624d849d208141ee28d81baa0f30114789507795063ccc54750018af208e480050759f220c4a839c49b093e))) (q (q (ReplayFast.packedGroup 6 0x15242cb91c706fa075404b89c902b6058c02f81711e2608ec76b8229235a3c1c01583a50ad6060c0d7c1af16da0fdc5ee41af88020fd45b3418383061c9c3ab8b6903863f9c33d8e910e0a06bc14d8dda96d3371c1fb8ca48eaf31bc1fb8bfc83071c9c66983f71c75017e28a854906fa07ec32786491b0e017c31383a50eae3c1c0c18b6917020fd45bd4b6996d22f647ad4b6997720fd45df41838ad617c40fd818316d22df401987271aa2347c60990ed0e092df63938d1f0386304a5b4c7271a89060e2b585f103f600fc0d08c85030607240de8c148eaf004c8ee405f8a5217c40fd82bf0c42089c11e805f1ce23c1c2b5875716fa2da46c7818389c63fbc0c14d8f87f647b26c3c5290aa223fc7a891fa9adf312c69f81bf1b692f660e48b47837a2d1a5c6c3fb07d22f625c4c65720652de62cb81d72062465c19985150c9e194c2e8827b16f2156c0ea81711e2625f42768045012e272426a854902b6059c0b1856b085e2e245c6862108f6094c1ef8b64971b2da41fd83fd16d92da65b4840117bd2e2628a84ed0a920df429485f103f615445c4862108f6094c1ef8b8d1ade3d446c1c1a3192535be8fe81a3190b1c9c6c74b8d8e4e47a46644b898be207ec32786490aa2189c15f822f17122e348fe81a30e4e0ff464c4b8d8e4e33ec6d08de50346038412e87d2971307ec5c4872707fa3a5a5c4c7271c312de632981d7232e174413d9031066614542f881fb0c9e075404b89c902b6059c0b18b8d0c42096412880a1018207e400a856b097e160c2a4837d069232146b788b517122e041f58b7897132e9c0cf8b9107d62e226b7cd6f23e22dca6b7cff11a01321664288b50e4e4804687c1a50342361a642cc8523f235bc0d187271a1d35be7a891f6990b47cc6b74b8d8c9e192431383330a2a17c40fd842f09ca0d242a483a9061a32146c18b7d23ea067c5c883fb171947d65d583fb175d3fc68fa819f170606fc5a24d838a2a13942a4837d1a022df65be83fb1701340601f84e31fe1321628a84e50a920df415f81fb23ee32140d081a51b0e0fec6c14c8583f6321411892030346343c680856f0e4d480e69d8d210ade47e2642c25507b63212900d1f923ff068c68751f3834206948f951f78a2a13942a4837d0a5215443ac90c10ad647dc6b791f923fb233c8fdd19d11b947e63938d3a9adf138c6b751f7915a467445b51f5969206fc5c951f3982e06fc6b651f1968647be0e18b6ea3db2d4c0df8b9c9adf3adc8e58c1b009a06fc6b751eb9a3e100463b51af99920fac6604f5ba0123d6c8694bc984b2099c12b4bc78c9e195c3298029235e3c1a3aecbc706fe0e4c5e447578e4e47b427191cb0eb9017e2a8875700be47ac8f683fb16f947ae86984e30db61bd48f58bdd07e22f7a8f5c58d07f60fd42b78de080bf017c8f591ed09be1c9c76a856f1a4e038c63c51ed9ace0fc46b4472789be16343938ed2a3d70684797875d9b3e0fc46d0405f80be1d123abc75d233a1d5a8f4c40107da383a5b2d1e916ca0fac5b651e988020fb45ec51e787da35828e5c1a1239547961c9916ea3c73aa41ae51c5834247128c7c5d1231e10ca8f0c4f523bf139428551dd804a05dc8edc0c104ad47665d48d35034236028ebc8ff078a23ca8d9d1b313a93d4646e8855058a23526bec7a9078e1ee2472cbcf1aaa06846ca488191ca2202474c9ab0526208a472c8e51ea22dda472c1a3034a3422440cd7d1a6206845d2483b91c623a4457853511c920ae41d83c7078a26cc149882a907722041498833078220ea7a8c19f170d23ae7a883c7078a23aa7a8c31111dd39ce4ea8935135a27a44458e7305b63d428eac51523a713942a448e591b223a447288e3115e0f0c2b287230da2435c4738edb10a147465a381c11685473e8e291cd83823052814cb5120522dfa8e5c04b1d6d3d2e0e08f4aa39347348e58c0d239234628e5d1c5239547365a791c91731471602591c4a39735cc8868c1ea39344347b9802d16f5471e3248653233d471626e8eb6a387320c0708d349d6f00c475b81809cd706f471c4e659cca0f8c1fa8e6a9ccb39bc1f58e64a2eb42f48ba801907b9306e026804b183546f601c8f72a31f107c791918f2379470626f8672a37f160c8c7417d80ee06fc0be424d8c9e192412651bb968e46ec5a151bd849e187c12a4f738a22071c03b8f73011946ee0e085809b7336e443f4d0789b600cc769916f0dbe013402586a90302341a8c2c04d009636422c9c653228a461420b40f98c9e192431280f90b2546161e98f06a2e346148b846298c9e1924314504f8c9e19248274eef939626d41e389ac913719847778f34911f226c1e383c5111d226e44a83c1113536e64cc82cf1259313e0a984330916111420f49c985d60aea4e2cc4f1b7206fc6a149bf98ca38bc0e18dc2910326dc4df89c9138a22041aa8cdca373195c8dbc0ab07b146d626e872a890b193c3248484a2eb194c27e80d922e946ce73989e8a36305843a24cf187d633c2440c81f016e220288fc9ad223e272a8d7c0ab0b0946b632786490476090c31351ab8cc20bfa8d4c4e30b01159633085649327264c1448846a34f1d4c3c087b9058a46728d2c48720623f028ccd19910ee0b0c43251a38cc215828d0c0e31971467e2cb85d2a33b19842b0919b9dd23ca28ccc2db058a) (ReplayFast.packedGroup 6 0x24e3f7894d10ca024c49645698ad2478268fc013003601ba5e3c055217915a602f903f0a2a13d402f856909ca152430d862100da121c8ee8d1f0c923ef48b88bc71a3e19247de852904fe193c2a881d5056e07ac860879313921eea666c8c907ee0f8c6794bc78c923ef402f80951aee095c8a18b69199915a6324864f0ad21a962cb86268ad3017c036806b1a3e19247de85150a5209fc02e864f0aa20afc17582ef0c3a089c8b884e5069a152404a83a9061a0d4c2b48da3178e3e5c352919d114a119450a459399ce100472e45698c9e15443298da3178e3c1c7cb8585237210ee32984170796107406591710aa2368c2c9843b114a272c4d38a15060203f4887443ba2e2272443f89c7103a03fc21d80b70ad203ba6d1d171234e1e426c7cf0b075127ee73a83c113f535ee1e388fe9aef01048a743c19cea0f045024d7581ee1a2c180488f89fa0edc86e4887911e221a68fd1e11a0f0d3c02f4cdd837e36ca666cccd1e4d320664091e7191132061f58401190133361f584011999325e3308f58991723fc611d09711d930560df8ee096fb35d45be4bd98c9e19241229146973305f46e14887910e22341e1888497070f3466e49c9939246aa4c1c9810516207240fc9830516207a5a2cd7b1746068469546a5a2f621fa0a2c42511ed024e330814480bf017c049862989ea03e6274850a80bf1d5c07c80930c52017c0eb855d11962202126c6490c9e165c31186530499017e07c862909ea024c28584d700be17c40eb81d5171e361c3528b991a22071c6014629916a157404988e723ae07540be80f903aa075c02f8d771b41093623d918e81f31d5c02f80930c52193c32485970c4a08f415f80f904fe07ec0eb81d50aba17445a2824d1196239461190b4968b024c02f80f90b2e193c32486250c5207542e8823d04fe347c49a48cb926a446c4a6462980be03e404985d10c923ef40ea88e7116a09366c38d75068e05f60be81c11e9905f660581c71a2d03e602f864f0c92075c0ea809702b6059c2cb8625047a03e42e88c1481f3193c32485970c4a0afc5ec409381262d1402f897d02e205f407c82490aba3a2c32981d704ee18a4126864f012e059c8e3842f0a123a3478380110b0a0f64220847b1196201c40e847318ae25fa403c293050e201a465c8cf116a14d42afc7d911b60a244654093968a017c4be817102fa03e412482ef057e15740ea862908be3a2c12685f10c9e194c04b816709d23a3478380110056471c217858508420f64220847b1bfe024c61e8da909b63dca049c4730126224c2af8831028b02dc0a246a58346069467f8bff00661a925a2c24d02fa0ccc2f881fb0ca6465c0eb81d504f6025c0b38c8b238e0d2426d8c971102341c5a2839316de46f45a14b45833e2e0c3838b449a0f068c0d28cff16f22ffa64bc8cf116a14d46838d8699170ccc0fd8c8b1102325c5b88b490e0e2e4a64bcc97238a35b45bc8c1699170ccc0fd88b51b0e322c6c78c979a222de4601424d83aa39c402f817112fa05f41268e8b01f209240eb83331d6a373c64b81a317c32dac2008be0992f325c2008da29b9f310c7038bad1b5e36146638dcf1c3600b40b6807700960e5404c84df1dc93ad6738805f02e225f40be80f90492075c1998d771886381c5d68d851c36012c1ca91c09d17193c324823722ad39c60ea817d00be075c7458eb5171f2e3c69c8e7116fd2e3e7638e71033e2e3a763cbad0342361275ac09702ce22d2745c17d00be075c8148da11ce235de04b815b02ce35da738c1a5034634326d0cd731a7135de329919704f6017c32786490aa2165c31282bf23f935ce62181bf1b5d347e327864900be189415f8d751b0e075c6b94c139aa2304a5ccc1cd1731322e0e691ce990b193c324823b22911c9e0e381cf1a251a961d08f7282fb09fc199805f0be207ec327864903ae17447de85970c4a142415f823b047a07547388727182a05f461190b5190a0e6c3528b8116de13647b946a589ba1c1c7568eb5173a1a9425b8fd6984707ec6118c8b1a3e2de463f83f91ab5322e0d0870719160fe46bb4c239826068461183f917c9361e6c391d09ae735cc0e381cd1a3f31dc1fc8d1e9ae72e64609ce8b07f2304a5ccc1a1239905f6472817d169e2dec3838b9882fb36841cd817d09b23dcc6b991c51a31368660f91c5181935d67a58d19038e303260ac64f0c92189415f91590aa230546ba8da09b73365c7638bd29b4345c4496919d129935d68148da11aea321c1fc8d6a9b4330840d08c109aeb06840df8d74982b2f6c6ce81a11ac91c9e32786490c4a08f411d82bf22b245c482783330be207ec5ec8c150e4e42d445a8d8f9b1e071c0e68d169b1f473c605472783f6465419988ff0e4e22d26c3c1c7039a2dba642cb5307f22d02393c52f190a15742f8853511da11ec86180211e0e15ac6a88727237535460e381cd23d51c9e8e7872707ee3222642c3ab072623b260ac8b511fe14bc29a91c897b315448fd88fe96fb371463681bf1ac90e0e1cd838318b12de63808eff2199024e507884713f62294067839b01252da68cc8db893933ba48d1475782ce025a2b2c5651e511c1603180f680bf017c8f045659dd215920c1c07b1fc905f66cf8d6718de371c0d0817c80bf075c5bc9195206219247de83330a2a17c40fd864f09ca)) (q (ReplayFast.packedGroup 6 0x126424a849714120c8450146d78b52407234ec32921ba28a42048a2689af0064060435b9d1e162c75640038dc61b8437586d506b6000c1894445892a11fc76d89f88793126424a86e880030c6422284bf0932125c1fa840107d6135c1c98f7107921bc434e86e10dae3b9c000831b09d22a3452a8a931f922a5a26bc4d709321bcc5108ee1062528861ca84e514991bce01f84e509d22a6a278c5690181111619984bf0976124c1a18341066a13c43798a2915e60fac58d805908020fec5398f23165601042228159025a3fda379c4bf09761bcc51083eb144e10241978a2d80323c52379c4e90de62a3451683eb15dd28b601f84bf147207345169009204e0fec2008ae915ee40145324a2d83f6088c7e28a648de712ec7ef840907d610048638a6e89e3139425d8af9145a2cbc7ef840906b30fac59143199ed2294453f831907ee2cca18cc35914a229fc01e8a2f0932125c2788313095e0d2457d83190dc61bcc1e444f186b228bc24c84970daa1b841a4834f1f050d665288a7f007a28bc2788b3306b2135c18986df0d5213942748b3d153e174456b909b033e085c553900903a6070455844f194a20fdc53f435994a229fc1ac83fd16710d665288a7f145e0fb45938495092e0d6436a86e11f4613c457d840913be11d44ee44f18932125c18c84f10a151ba603c835a86b3294453f8a2f007a126424a8ee706262cf42588fa3074a2c1c1ac8f970dd13e8e24b89d5085a2742517ca5114fe0ccc1a18341066a28bc5998afb09f23f7c20483ed164d3e7e021806e9f0728bc57d804d063529467b48a51153e3e0c51783431ee13e0e7c18f6914a22a7c7b8c4991ee13e5e34e83c89ee3434c770cee1079129467b88a509f070d0419a8b33218e2bea7b8cf7121aa28ba7b8c039072a011424c834307921a7436b8ee71e262cf27b4c39514a13d662b881de805b00b40334f518b1e16548564f4d8b4e19627a5c17b0a6634e27a2c08120353ca602d8505065910762d6841c9e4f0aa47cf4eff8afe15ec32c4d5f87d6357a772c23b01913b8637986d88ae715d42b986589daf178c15e4ec78bae118c2fe4eb585ba0c1a759c2b9015e17b42f383d695a32b440ac4405816e10940798eb308093a2e09086910d920c0273ac5a30b421352627c55d189e18b2345c68b235518be31782fe9ce7141c2848eca9ce3198c311453b8a763dc40474e5182c6438431081349c97373470a820d1a6901662098059065d35de2d2841c9ae7199c21884a6992f14641bd4c5d8a02196262dc17303b1313e78581d893633d9c13e49699362256c16e896893630b5417189b0920f12ec26285468d7b241c35e8912973314841b949b38a2e151a4d5c667095923ae27c834d0a15234e28b8edc909b0b1c426448989124384248489b909e238416988d2910f39448c1483b8bc24492415c5ab2281203e2f68f828caf13747f9459b8cce4582242c5e11e890bb62d89114849b17a47d3409385da3e8a044c02d0111014602a805080bf024c02f91c681ef1574861405f98b62e64049805f00ba17c432786570c9215442108095049a3d742428ee308be11dc27a90d50b2e142c0ea8625085a135c2ae82bf05d643ec2b48d77237245b408a8c5702b2032c2cd80f711d220ac36187eb0fdb0a4c49440f790761fb407b89b7078a26ca3f6ce4b1c0d03de443815f06021b2c36786890d5e1a5c07b81ab0fda203c6b981cd1ed120ee41189ab192e275a2cdc83b11de23ac429889b11b5093602f809518b62e64049865721f6347c2b484f521aa142c25f84c10aba2f1c12681531f1a166c06d8432849b193c32485970c46456432b865302b209346274c5b973247822cdc4bf0b36096412a82eb18b52e6602f80931731315e62b839318b9392e61e91bd1b51341e6838da387260e8461e4d51838e36a2683ce07072a310a642c1cd1a2130ce635838b1c95304e843831297b304247e04b99869e471a5c4c39f072230f22b4c011003201ba21dc7271389024e2ae85970c9215a402f809303aa02542ad904f17b2321413f85d11f7a142c14a84bf098610ea361c17d173231940df8d588877193c324862522b243ec17582bf178e195c2a886530d8601bc89f80190e762e2408a847b089210ec6668b7c8d87193c324862505d60afc8ac86570aa2003400886c3182603740ac811508f6112421d4c138aa2194c20b912d08f6110421dd13b129a315c21d89288d8700345be86c316fa193c3248625057e45642a88653225a11ec6098e7313f60cdc72040938aba024a613c3c30f5d024e3248d071f7a017c036806b066615a48278bd9190a09fc02e864f0aa2171c1a6862522b20afc14a8509012a07540498c2702fa2534496843b91362192049c64f0c92189417582bf22b2117c21d80930d86117c049917103f6194c8a28417083a3544220848b06fa304c45a892d06021b2c3578f5b0355304e60981c1039a2f9c2008c329aa3054c1d5808308e6322c2a783010ede1b2c6a886af035607041fa8c3281272df4049443b88be15447388da308761b0e3618ccc8877194c20e843b227e054c1a980829ce339bc2008cf6980306a435786ca8e4f30043934dcf8a3a0dca62ec39506fe3172613ce63080233aa361c657015646e422286c29803073c0e281cb18011c9e3938c050382309a393c1cd0e4d) (ReplayFast.packedGroup 6 0x125c24c89ff0f621ebc1ac854f02a60c6400080f1029203647cd83d307aa11041d38a070b12141c26a8057000611f44f88c570a36020a001c4991072036419980f10632125c44c80c10f4602dc7978a6914ca000c18f43a782921264206435981e2125c24c8d7713fd0c6e1b3847b0a820e9a06cc0f109320c6c4ed869109f2126418d89db092e27fc07883590b4a03621acc3cb06820d0c34e431b8292000418d830f06b20f4c1e0879d081e0c9426a836d0c590f0607883c10d230d0419a8af287830c6c0a4835907a60c3c000832507820d841b6869109a90d661ac81488637052418d835987820d841ac469186221ea218dc0f10d0e0c9418d4687882e194c1df4483935616948b243059ec20c12240cf7d0609107e2d2841a82930524208c0f1053b199c7de414989321254501849714120a74192814906370004285429d892a052424c8a03000245a41df4149892a126450186e31f4903c624c8495053a03c40a4862d1405052614e814907760d2418d43c188223a5218dc0f108660a740a48e950002052414e831b083e193c22e814d11d6025a18dc29d01e205241dd84090865052624b849901e227fc2178149053a12644ed83a913f5052624c80f1092e27fc21780010926052422185cb218a142a0a4c45f093203c424b89ff0636281c41c842f13b60a7421083c108fa226405b84570292268a22bc1131ea905260a3814302920b4c09083430d0d0f060788499092e27fc21789db078227c218dc49901e20a7418d840d88f60ef63d189f08637178422a8497093227fc1e9840b0bc21ec43d784930b96188c860865881e30a742168431063603c441d8499092e278c5008f9513ee0f1c50940f18cce0c6c790842d053a108424c849701e205340a784a508b6115c326864f07b6174474a8279106e225c4dd898b0512459a078c31b0862199c2168497095611d4078882d104a0f1c42040f1885a10c4333831b1e4212ac23a80f1092e224444483c7114103c618d84750632162c216829d092e03c43d1896a81e30004218831b08ea10b414e84210932125c07882bf05a60b7c4cb878b13761e3440790ad077903c605b81470286052424b868d0d261a2407883430f46274218dc431085a12540a381430c66125c4ee883d081a27cc18d84830902227450689c105be1a343488f009077199441d440d892e1254206483b88ee462c41d47a3872a0dfc51d441fa27a0ee21b2c5e50bd2135214ec7a3085a107c14e831911ea12641b289f1092a27e43d487a3061a000420483d3081d23d61f583fb163d107e1c8829d083d1e8e1b2829d092e1e8c4fa8391083f0e545254365892e12641b28361083e27fc3d1c29d205d107e216836506c20d9c14e80010632126424987af0b96107c3d183eb163d1e8e186844d07a629421b2c29d0636125421689c7053a0c6c24a842d0ba2211420f836515a5107e1fd831886cb0a4c47d431b892a125c8178a08853b125424b8365053a0c6c504848309022274506883d016e125424b8a09107a10c44ee84210286052447a806301e21a243658f4913810c6e24c849708ea0d844ff429d853a107c220834f06920ccc24c84970f46289c5778033009a0c6c37086d51dce3afc59147a387d60c6220fc29d06ca125424b843114110a761b28495092e0d6414e89f313ba10361e38a0a86b3125c20f89f4853b111c220840d06ca117c00083190932125c23b8479053a0d6418889d886b30d94206844100020c6422f844708ee11e414e836d0a8a0e4c1ac429d861a126424b89ef0f4627dc448836d0b1625ac73a882d016e0a74207d0ad077d0a760a184970b0a076c0f5829d134110361b28495092e10344fa840f13e510361b28497081a103c20fc9df078e283a207c4490926129427c90fd02b10ca627c8328881b0d9424b849514121d5c1b7c4f91fbd0d96216836f144210341b2807f06f6103c20483bf085e10460009168881f0dbc510840d06ca01fc1bd8153061a000418c8411077e103c19284950f6e124c20f840107d604a4537440d86de0c34000831909321254249814f094a1edc501840d08220efc207832508020fac537812d083f3b7c24644118ca60edc20f440d80020dbc24c8495094a280c20483bf085e45a21b2c365081a124c0ac436586de0c641b283eb092a124c5218411072a2bbc4fc83350856274a1b2ca2906de2884186800109321254249842d0f6e280c36b83650822107c2a78041232d1046208815886df10b41b74a298632111620083eb14dd0dbe517836f063200045108a55088e110420083eb14de11145918393061a1ea436b8a3906420d3c5144a398f52124c51c89d500820d0c5134445861a124c52183950f521b5c2a28615088a196402f80c2945f0c640008a2114aa1104517839507d6290a52ac44708820c3424c8493074a11d423d83610f5e281c20083eb0b162c8c53789710dae17dc2e58adf218a08c42c284d494a3431426a4a4d9afa1e7251cc30d0dae153c20f83b71d3928a68cb841e94431464510844106ce0db45148393145f126421689f094530d6418c4a218a3228a4510842d092a27e41ca8a4c9453126424a8363085a280a510c499092a10b45018363072627e2001c499092a000a379c0a308f60f62378c51909a91ba601c83c91d520c4a1a5c34b1fc108d611a90508dc7)))) (q (q (ReplayFast.packedGroup 6 0xc342a4848707511a661868487075d1a4e34c869293ff09bc0ce477b86160c3c06680cf0ef63ec43da46038a66180a4fbc4c113e7132428549ef804e005406249e396962d1c5a149dd861a0c3c81049d98b4a45124e9c30d07550ee62ae830b061a0ee24e8c1091f3127060f183d4824f049c12c49bd9812353a4ddc2df0d0d2566343917312b126867048d5b042238c208ac011001e04ac08a4997932e087c3494997932e32241048c78932f081c1108d289317196422686f092d71854305865892570e9474a48f599da0fb472b48c7851e0a14463432386160c8c7f6841e90e3145428b86588fff33e4641820d19651f2e43887cb01761ffa450c441091902b60568ea2913b35741f68c82912f035420f48898aee0f72420c58f0b2a135241ecf8b10770fdc1fa8cd2907301fc0ac42e585ca266a41bc83719ee0fd467e483787ee100473748258262031a280c5010b4a0cc2407c39500720c4a3d9c07901191ebe3d7837f071631823d7ce45072a31620d9c29b1ff606ca3d1c3a51fa506c601c8077011a19ec3408e910dbe06c425883128f17312466e8d3c8f0b199c2168fbc8b6316c489b4737888246fa386c321077d08de12182371d5501a602581a300d11bde290844706f11bc677f83dc8dd7111c5cc46e38aee1a7622083dc8d33083410f822319511a4e349820b043a3752349ccd3040a32da348c4bd099a1672343cfcb22e60b3443a463f899a0f7231dc57d03f118c68cb8630831b13ac0c64633908e20c41e188388bfb054c15c429f858a3cd407e829e897712ec263859c8b5b47a48d745758aea31cc1c98c668b131e1c3c280288b0305847c4409b81363d622bac3950742398a253d12102b1065e0cb8c3d06fe30ea0cbc395032d125e60881bd186112561d48c9707610ef61c983bc8927073c6014483872a0e846ac445b9c160fb4661445987263b3a1c1c459070639141c78c6088b3396c63683851c99111670f8e2b076a389220dcf1d03b110460ba8c5a881f05944d5440d81a644741eac5a704f10f467bd8132878300d408c8090877b1ca41ca839118e10e9e288853c86db40fc04b414982922cec78d8b2107c61714596414988020fac0a48a76864b3e4c769431986fe478c8694149a0862c820a3c51b028713942a34137826e32dc1f58cb0826f10041f68dde8223138c1a2858081e304240b28479026d03662ad8658800708cc7554001863200044d58167000303c4000849901b220e424c88990b0e18ec0a381430c6602dc2e388f30006281c2cb897101860a4452f400380060c92086c111021903660788499092a280c06c847d13e211fc503845f0002161c31f863b0c6626f450285310bfa3bac8d140d9800203c424c849514060e9c08480d90f621ebc1de89f106da05242628fc10c3a15321dec00101e2126424a8a03074e03643d887af092e27fc24983b107a2268c1e0813b0c3a0ef21e0c5ed074e093426a85ad02120f0415c82390b3a18441ea43d1892e126407889ff0f5e000424a8a03074e03643d8824d09aa16b42948493137a0f4450386110bc20f56783865887a300042c3863b028618cc16383b70bfd0f061d3861d20c10ef6174859c82930d940a4845a81e303c400086490c8a124c75043a78aea15dc22c4371822617b415c40f186e203c424b83a7107d0ede39b86d1060d0e9e0788371092a125c5048001074e227c1de897301720f045088e851ef20eda1e0c49706e203c400083bd12e60f041718944878317c424b837101e200041de897301720e9c44f8495141203642ce85750aee0f047a08459232227d4507853114f204c457243c1892615ca1dec497092a28242c3863b028618cc2cb8a1113860ef41e087370da21c341e4c29311ed0f0630085ff08be11b429489f506c20eb21dec49714220b744a243a7892e0e9c4e143b7892e1ecc3da84951412124c2f08f511e9a19644c785b7050a297a1d3c0b7022e125c3d987b5092a282431d8493028e050c31983a7142217847a8859712e6030c1478a5f0b6e19621d3c587064a0b7c173892a86e30c647de436d87220e4c59b432588e21a6434640f181e20c662e2800081e3000424a849701e20c9432983190ad615e42bb868708360c841db814f095a279450a8845078e10a45828b1b1586026c1e886f70dd60f2452343198ca64514000831909ce42b2192c0f10002124c74a83bf0ae60c9418c84e700020c3424984d50a423a8218cc4951f7a1eda0a4c30d09d61bc2078c0010926157474a83bf061a0d841b68321064a03642b984d5149a129c220848281b3139c000c411029203c418c800101b218b21acc4850185043608680288637169420b4001829203c418c800101b30fd41f583fb16361104595400189320c64078863f028600045038a0511e620e406c827f137a2724299894081b312644de829307ea2b3a001c2e71281000624b849913fe05241ac87af0f620364078800306a213e400083d309aa0c6c1de4359893200040788149000603641a884f9092e27fc3d787b106ca11740a9841e80070c6400080f10292036424c87b10f5e125c4ff849321ca0e9c0018419082e11140a9814f01aa1b5c22e83711f19000e06c806d0002052406c8499074e125c4ff83d30f621ebc1ac81530a9e000c22d83710a0e13521d3c4990f621ebc28383648007) (q (ReplayFast.packedGroup 6 0x1b4c02f847b0eb60bc431385870f22104432986d302ee05cc3dc822504fe0a3414382770ee908963a486d320961b2c35f87450ede1de40bd82248e8b1b4c3a98779016a1d123adc47b0822017c3ad4761a3463ba4825475b82c604243bb474d8da61e44208864f0e9a1d843b380210d161d6c22f84948eef009400990b68ecf05dc0ba90ce8eb71d343b0875b0da61edc3c085db0ece1ef48d88f648ecf1a2c010848709291d6e36982bf0eb61dbc16187808ec31b4c3a487610ece1ee40af84110ee715448ce47678da61d4a3b0c6d30f211d36294802109a21a2c3a646d38d16130c01084d10da63d742a384110c923b8c3a7c4750e9b0dec1d54749857e1d6c3a487630e9e0b3c3be47498e9a1d2416287608e9b0b0c16d874c8ecb05dc0b98175029e26c239fc17702ea053439f82bc8eb705dc0ba82b70e7f193c20844cb8986132c28546d38e7e1b4a3aacc17180606845a447478cce12aa39fc68b09a2130c2a4802106ee315a369c68b0f421eb435683c50b361e62356c171098613440ba85490d861d9a345c55d082119de66e8c488b83178431345b58cba14cc2ff435582260d522a2c55703b107b60f682bc8a2715748b6404f867200cc025825d009e1ab433b806689a710247a1430f8aa60c3a267c5b50b821962242c8c908561212181c65f20920c0a264ce3d068a0d0419b8bc0898311942388a1687730b4c4b0435582ee05d42f682bc861f1984826430b89ca1512011d0310265005626089f309a6008c00a84310da5008e01189f708620c2c3bd875b0e7e134c18783b90b8a47a41aa844582c21a2c3a143b98ba2008a186cd2d1a5e0ed4698430b8046130426487470862142a011c023099e0c2c0dd84c1099e1d942a4877309a625f41868513075218846b7430b8982133c3b285490ee6134c185830d07720d547868f5d075218843aa87b105b611123b9c4c1099e151c3b2c4d30eca0c3404a89ab07061dca3adc9f70b361eea068c59f01a11cfe39f833313ed1cfe3ad87770b361cfa3bbc7470eb71d6c2cd89f68ee70eac3d5475b86aa0a4c3ad47719b0e40a23b6c64f0c4d1dae2d3827a8ed31934313475f82c246aa3a8c75118bd03461e680d08ea30fac633474b9b561d060df8c3e8e4b078c12946b787ea0f8c70744d389a61adc269859b084a108c39f44d3884227643da84d30982133c26487410852166c3cd46d389a6130426784c90ee11ade21287468cdf34ec6d881bf1889180632f83028b13175c32f86008a27005428981c9037a30b2289c97d002a30340e18d188953055432c4457839a34fa21bc62102850f3e2719112804f169c13b401d866a0ed44078ea9202100564be802706661d9400e801500dd009e013830d0f5d0ebe4dd895880f71dfc61940278ed21dac26984c1099e132403d802709521dc2013c4d3098216740138015079d01ee3b584d3004e130400a80c700f616742c4407b8ed6005401380c70b1201ec186861d0c3e0eba1abcdcd041a385203dc07b0ed60d5c86986df0d5210dc22b8513061e38cc0138015018e0fb46674513861e38cc26984c10b3a121c1f48e3688af009c00a8e3b0da603146674437a1a61b64373830f1c6610dc1f58e3a886f134c260859d061e38cc1868e250be23ff471c861b1c6e277473d43578ed61d7c1ab874b05ae0d521abc07b0ed6009c00a830d086e0d5c86986df0d52402410e80c519bd10de0138015061e434c36f86a9201208740628cee86af01ec3b584d3004e130400a843706ae1ddc243859d079f03142c4435782d2134c013830b061a0c3c108821f043a144c4f790b91986335c27190d303ee07d436a86dd08ae3ec413386e10f4e1e9464a83cf09e6418c1ab866c8a27134c01384c1002a121c2ce80c519f110de4e88513086e1db2289c01d002a434c36f86a92012081410e8de119ea1c947e0407b8ed6008c267830d061e35346ae878300f634642898d3f0ebe1da40dd835508ae0b6416b876d0ee61d2c21b84871ac5144e3b58027002a0c3c78f889d018e04c46b1407b8f060c3c1868d4d0ed6134c013807b0d6e3be414c81f71a4e0a6c69f8f1f1ac61d4444e407b861a3534289807b06163524337835d076a35523c1c30d1a9a0dfc6aa476b83f60c2c18687831a9a35246aa83b507761daa3c1c30d20121a9c36e87af21a51dfe1c3839f18b114e628783890a7117f60f1827704ea19342fe4765a32a27da3a8c027002a209239ec4db21e91c6e32686450ba51a66331919e809f13cc0274589861e2324242ccf907da399a21fc64d0c4910ae2108ccc86ab0d542428797087e10ac3ca83b90f121304267830b061a1d9417b85470a66388471483b51c5d10fe2158355090a1e5c3ca83b90f121d44013801d0982008c2678015061a0c3c22b878f087e16242a383aa885712141aa87970ea20b9c3b24355890a1d441dc8789004e0054186830f0f263d7433287870d321e3c1aa871b1f7a10ac39e80c10f1a02dc5c1471b8f0e0c443c1469988ee2772301c2e11de912163b284850f2e1e541dc87890982133c2a3830d061e180c22b878f13a61e1c299830d1c91180e3b287970f2a19742a9877f05a21a643c383c321563bb438d878f0e12274422f86028d33133c260854713a5121618684850f1e1d941dc87890f2a280434c87870a6a3922500c4c1099e) (ReplayFast.packedGroup 6 0x192c0f88a210432069451841f183f604d40a484c10c9607c455082151e722a2a0f8c4c10c96080c05081f103f60864108906d15ce04d40a48131093612747c39041091628c459f8a5306fa073419c91a88407080c46c8ac88983171409a814904fe07ec0ab8655098209e42bc87db0162287c30f90028fb707c413f865502ae130413c813502923c6c24f87db15322a5452b907720b240042018a8b153a28d40e788b28fb7127c250827f0caa055c260827b1e6609e42bc81fb0422400c09a81491e3607ec24f861f143e2b8c56d8ae10806227406144c183e23c6c24f84a103fa08047998ec1098229d45388a671436100c07687da898307c40fe82011d8209fc78d849f042e2a6454a90770982100c3ed420194b2085c54141f184fe07ec09a814903e2287c325861f0402085c0ff899514b9080613f81f1143e04d40a4864b0c3e07ec52b8201150a26562bc90028c97192c550821b14ad192e10b8219150107c613f865502ae063c13d816b03f604d40a4849b093a07f4101864b132a288c10c821115922bf457380a103e213cc2718131208207d4150848d09162cfc2b58ab30be20df428881c11d5d288e0fe8a21a0862a541f58aa08c9709fc32a8157031e09ec0fe864b0ba507f613f8135029239fc82c9091150a07f45454a1f943e2884530821114c5288610b821d1595287e5438a5704262a2a40bc49f0942205a46cc2191509080e10181ff1541205e27c83308faf1f5c148828d102d1f5e3eb828f11b1285654c821714e9282e5058a2b067a2c42509c3df15e102fe02080be940b281457382051591283627d850a94170cfc19d8a2494132a9451581a123512816106821f156d280e24e849f073e0f7c5008a70938f100c4ef4995893e12841a483289323127c24e8abb07be2c0a4bac49f093a2b1c1ef8b24908b062c54344c181c6039450f43e1836e0bc21c0cabb157e0ed455c4135826a3c6c1f483f10b8a2c7209ac13508be1944325849f093a12843118381192e007c1ec83fb07d22ca209ac1350936127426083e108c6229a1f0c49d0936130445143818702117c1d4413587c204d2406c00f003e0312352c4e507610f861f083e9101a410c1c0845f07f62ca430e83b087c32644821849b07c21a944bc8a0b159a21141fd8b28908b410c0c59003152a15e40ff8ac087c312744c8849b08c625d440682bf138e281432f849d0936118c4ba858b2086265442283e11405211624f849d0936282405889c5108926560ab815102aa2b3456c83e10b8a2b424c8d0430162203415f81570936127c32a849d05de08f41188279132a118c50489c7108a264432f8161084a033c846499589361a944e68849132a0a24566413588be05440aa81349417171c2e88b2907e62c72502c28d11f5280e2e38b28938b05844e2480d82aa117c0a881388d4b126c24f849d14220f3450b43818d4a0e0424d849d140627e2352c80d08be0e04328864b093624f44da8a0512da0bbc3524a05893620c40b0849f13ea0b543dd4a0388c627f2500cb2904462a521cfc39f1502295c1068a5c873f428c564820b15410e3626684bf0a910e061cf8a01071a0e04520439fa0760e7a500cb01073228f21cfc39d073e293a406c49b093a41ac44984611145156623b8ee28aab194c32485590aaa27bc2e947c1901a1f0416387c2800708fc00149f7893a017c2cb86630bc2188c32c89f38a82150c3d849ef8b32164426a49dd83f207d411390368b5316a406a841893b3088c65349d38bc244124e8c5a50ba52716067908e9383199c79d46ed874e1bb47ee49bb88fa042474349b18fde10944a249978a12141c26a497d822617b47df83db057125663db813491ef35141078d22913b3b6c47b48418cbe14dc16e91228e4b0ba439245a9882e3e6c2d481f48dcb1b9418e482597b60d0c72d47bd8bc218923ddc0b9051e1094067912906011ee627d817309ce16fc75085730a46135227ec4fd18b9005600a884086cb00541b246d7802a1b5a086c01502190f4600a83d08f6f00547bd47b5802a39ca3d8c0151ce91ebe00a8f568f5b005485647ab802a3e3a3d4c01521811e9e00a8f068f4b00547c64719802a1c623d0c0151dbd1e6e00a8ecc8f33005476540d7802a035a2a7c0150a9d00a600a802889ab005426a4025874a40e2009c025002603123cbc3490a151d6e18086cf0d2e1d6a3cac4db1da91e4e5ff81c719fd1e460b08d748ea71d4c1d5460185ba180200ec4db00391e3e15f89968dd30e2c37441ed821607b23c6c295138100060008a6a8f130004511478780022c4a3c1c00115211dfe0008a3e8efb000458a477b80022bfa3bbc00116151dd60008b168ecf0004575476380022c3a346c9fb23650b360ae868c85830b04166475b82be3e823a9c3b108fa0dea00dc01b0026402a3a6cd7103422e5a3a4c6651ed51d160008aac8da7000455e46bf80022b72356c1a31a151a2e0bb8173004d089611286d30eb1104676b82f0844b089420886d30f521b4c3dc86d30d16309a208c22509a21a2c010837709a2130c2a48c570d590d566928d31040231fa112c6d3098613443a682250a8e1ee436983550ede1b4c29987bc86ab10442a883550d7e1d2423e8bd886ab0d5417b847d07611afe0b8817302ea350c6c6819f0ec227143b142258e9a0d54208864f0c92))) (q (q (ReplayFast.packedGroup 6 0x21c60e081cd18512116290837a88a311442544843839620e60e48c6c903704341b48082902f1ffc111820b1bc52046408821703fe32ba408ccbf0416372a3edcc071a96071c68a47b9821e042c01440af81a602ba3d2c16306b91a4e34988f718f91e8647f88e7078a0efc479475b9e4a146c1d547359f3a1cd475d473b8f4e0762396c033072a0c92378c2ad02910f0e1e1894082ab01040aa46598cb20fa41fd8cf28cb333c467d465582be0a3c88446518e320c2a31dc4e50e3226ca2bec57d0c37186c07680e318f5186e5b880e516a915f68e18b7a804b00943dc44fd804a13f2267c025099d15ce012883889ff009443844c1804a262a25ac0250de1129e012896a89430094253449f804a3a7a24ec0250c75036601280d8881b0094206449b804a46da240c025216510de0128efe880700942b943df804a234a1cfc0251e990e0601290c486ff00942be435d804a3ea2055c0250155081e01287a4840700947bb41f1804a1cea0efc02509fd0636012872c8307009476e4159804a1e820abc0251d4105560128e9a813b009404e4151804a19620a4c02502b105160af82c509023caa09ac15f05ae1d6a063c1450fb90016004800501190096012843702ae031a05fc4b306b900962508151004a060c8728155072a00e405f81350292138c0c68a67066a0c4c36f86a920123ab40df81c914f6296c1018a62831b04d40a4904309c605540c18395007202fc0ab81df06261b7c35490091d5a07240c6905915c60f8c57041df894205448728155066a0d0457a418d82ae04d40a49043040e39948208ae282af054424d849f02ad060e0128a332086411c8228a490b8a294a0abc34f0865031e012839f07c62a62012c3ed080200942e283f709810096063803d080605540128ee70daa10040c18b091652055c0f840c7807a100c0aa80251dce1b54748840106a6031c85290cd14a5031e82f803d080605540128ee70dbe1aa43408401030602fc78d8aaf148a01dc0e38ead07822a548508ae0804b100409a8149004a19440638f1b20ce2c92012c4010306100c0a880251652415456481570daa434c86a8aa082af02640aa8401094205448728afd076a100c05f86e10d763a4c841818d15520dfc0ef40258802060c250815121ca100c0aa8f1b15e22c941da81570daa1b84749818d004a0e04560418d896e12d43ed4157826a052430d8f1b0802060c20180b102a2434c54a8043031a055a1c0c099094205448728af10806055405f86e10d76420c0ef8aa306ff096c760418382aa0e4c1bf8655018f194478d8b02804b3a4c37084a102a243942018155026a052424f849d03b60f7c4ba8af1004a26440c19083018e074c551418382aa127c24e899103060e041da8a128fb70d74003831c818f031c557465582aa0e541c981350292419c5274651826a052424e84a1167e009458444c1966a3c6c58e4437a1aa0542201c15502a2127c2508333066a0d041958af50b8a100457e415582aa2c4421b815520e62c420aac4c102aa100c5868f1b20862c642008a6c8983054425090e515d9055626081350292081c1f183f71e3629c482c824515c2055456644c1817e126c24f8972886f0d3c0a843c99d5a00dc7e84201898e12fc2854155826a052482c8651093e05541e48201103608e42cb82b910860b1c40843c98936127c1e489c287cb0e5476a439f952a410c52b420787ee0fd454083e320862ca2101c51b086d05460a88096840302fc24d87fc83fb08ec17c415782a204d40a4849b02aa127484a40c7a0aa2aaa05fc15703fa3b94260839f03fa07ec09a8149017e3ce450140bf87c602fc0fe8157040207ec09a8149093612745628a990caa29d409880a12082122c0638b3106fa292400681cd102e404c57a8a0b141102fe0fe820103f604d40a4820704062b1453a80a1026202fa101c207073e080c50183e51501080e10181fc840f19541cf820707ce280232ac39f166a088c54c464b839a0e848d441fd83fa0e7e2e3815683fb07f41cf84c107c62cd2260c5d102ad0e7e1f581fd83fa081c54a8b29043e2b82103c3cb1e36410c50141f1a0aa2b220abc1f103f6055c56c82071596087c1108a871d4a2982103c1f102ae2b640fe8a870446080c5304205803e06ea0abc1f1093a127c1008ab507be2b341028a6102aa055c0a8864a840b07c41008ab5026a05240ab849b093e05440aa900103162b545438a37039a17144d88ad0840307c41008209040e08141cf85c7108a29821cfc4c1150108060ed81fb04020e7c0649098873f080410781f102ae05440aa839f15b23c6c566864b8b8a0f9c568439f84023b9405881db073d08060ed81f10402080c5308ee5073f171c1cf44c195b206145504203826a05240989084840307c45658a63040228140c28a8a840307c42e38aca83e307c40fec1fb019107c610181f10b8a080450a41f1840608040f8828d052209fc09a814902ae19540fe905904f240042e28a4915c62cc40e787e6840304d40a482031e3607c413f8157093e195425084c10c961f6c100821103fa4164570827b08063ccc56d420184063c6c26081f10c961f6c10b849f094208047998a710806299a325c4a10346067c54a8a1d0806439454744c183e20a34148849f1035080e0fd864b040602847c384c08fb72a5420190768983) (ReplayFast.packedGroup 6 0xe461c888e0917f1f5c45f47afa2b61eba470ce07073a381246bc0150ba5234670b83931c09205605481488f830a4c3e08814803b37e461f8e131c0600746fe485990320a1c402433786820cdc6fb484d90b22132410c8e1104120561498a151029226e46887e090b3226c16f82c511ad213642c884d109d2bee8b389fc860b197c1824af9884e27d257bc7c90852222a1dcc3b912a90b96157825685830b041724af5815612d250ac2c5142924965e880e119d1244e434890e90b7244c42d89088d7b249435e486990d245344984af39b1234f40d08bb495cf2b9c4964235808a08d21bac07f06e91fce3f987e694cf042453347a585f21e941794af188423e6c574435d85f20bcc868826906b92ba649a8ae90fdd2bbe14982870fc92bb63f7842912692bae1628ff890b70b7c42d4ae9884e2512573d139129d248616389209403058c035806d14011fce3f982df0f7d299e254810714cd21a616c82d710d12b967ad8b7295c72b8c0d281a31a092b8e5b9819f17092b865ae8c8f034231f2250c15312d6128412b441188220be213dd19704f51ee63db87b895bf465c3b544f1808213c2456c8ad0f9e0a244554add93de055c29083aa95b706940cf8b8a95a72b4c3f780cd12311eee0b087ba95b3126c242493b8fd624ec0678ad495af01fc0144ad58fd61e444944ad38f221fba568c65f0bfe3d7c7d541ef83d607bc14b4acf969606fc5ca4acd981e070c68d4acb839206f4617487382a6020c06b486d85c621b416e8872959301fc50542cf859e21b2435c3db09090b0e16182db10d52b1e6db8c4d037e35021c3c38713f21ffa562c0d700520524054827c958735bc5618c2d037a3032561c1c3039234624c2c2571f5a07e2470c8e105162612560d0311d0d23363ee88dd0512233255dc07f157600a255fc2ab05ee042477b4a0b83e2282a4fcc9f908ca224a3a0cdab0e8234d255ecb891c0a0e546204abb8f6e042c17b4ab9891a125255bcbbf08022d72556cb7f155a2e6a277c17109de27bc0c34ab585ee0be40f182bc892f125c5b781c516e5125e0e081cb172910ee21d84970386072468e4ab398ca35640e48e2e908730344218c4a8f731ee417b4ab19816072c6244aaf984a071461c433f86f611241d8433b8676351c6aa833f16ed2aae1a18aaa955b06f45de4aa386862a8a555c4e3034243fa554ce6b1b8900ee01d8cea954f0be417b82270bd92a960e28d2a9547012c0d091e4933714842f747718d860d0c3b848e990f210ea471c8e911c51f6e36183350fb50cee8c4834706762dd2441cb77039a2d3243cc99b10f221d4168888295432a840e781c518552a8662481c71b651e4e5428771034a068c3c98b8e86330ed403c8318953f2f6c0d28d64907338e441c8d64953b355472d81cd18c12a6e5e981a51ab12a665a48b71039a2eb254bc1c918852a560e581cd18712a4e6988c3d039a381a548c3a1188d2a3e03e8028951b0a840ab818304a92a2e54581cf038636ba545cdf3038e369a543cb7b039a2d3a542cda1150a071c6424a85980607046124a839c263a9c69a4a51845e08ec13c487985860b7443c4a158f821f324cdc2db05ce0b3c4cd42e385aa0b84171888291ef285447b821919d9291e5288a46950301f48754a6d85f229b417b45eb80fa06ea2f3c5eb0bce265a53dc4e514d129e626f84e309b635aa53bc3f719f529d628d9069213a1ec430b85d294e703846754a7183c60bda537c6530c92174a517ca2f175902b60568eaa883b13e420e4825904a0d141a08bd28897179c15e41158556112c08a4a6d844e0af2535ccbf08023822534c4ff0a8d17b62f6910094cf13fc2f74a6581b60522531c3ab07620d9c2464a6194b20e7a52fc5430a8216aa261c4d10986151a06ec01701b9297621b8f1494b71934152827c9493183c5244a598c9a0a9413c4a5785ee017c178420f9a7634841078c7a94ab198c1cf48d1851223420efc1df0339205e13781508b5304f42d4465987fa19623ffc659080239a221ec7ff102e10f46b34a53880231ba4e1c81d084a270a510ca2116d603945ed4a519e062d040728b4e949f110482e43ed87da10046344a4d81563c52525cbfd07d62fd2524c61902a1291e7818b48948b0e2c6704a4397f60e245f84a419f4a417251fc49111420eaa51ec3fd080238622d7c3fb198916ae2d785ab09a928ee29081508b8716dc2e1815081bb007c06e4a3986fe3a0251bc2a700fa41ea51ac60d0c2e0542519c5bd0b9e0542502ca0506860cd45d84a3185ce2082517c3431c0d28ae1128799143528a602f915c944f13fc2a3805f144515362a685dd09a9289674c8c5693ff140c4ff4a239406151a510c0ed01c233da50fcbb901c2333a50ecba3234237ba50dc5971433198c31244af8066012c2574a1591ee31fa509d0db05b60b7442c44af80ce19cc33884af1fe9282e06e8148941337d41118cb8870f389c1c348d391a638c21c3ce2d070e388a502ce1d06722ed2501c7b102b1086e10d8d4494031edc0a449959e123f9a4c8c36b0105262e3d8897580be05624b5c0a501b923de10b821b1ab500ee270803b2079236626e84e119f91a8e01b86a30f6700dc3d943c9839a0f22469c223199522ce1bf81f4913b0f1450c4899878a2262438c96512e20f144bb47db8fb621c462a81bf1b79)) (q (ReplayFast.packedGroup 6 0x52406e82e585ca060a250c1d502ea2a043dc85df0305122e44f84250f9102be03680af02a6020c24582250a9d122e0578153052a01f411e862700d6025450580ab075619642cd84910c32017c30781df03b102be1a680af01a710bc6bb40af80d601b4313807d0b3602540a483ab047a02bc112810d005202ac2458658815f025438f862700fa166c1d5823d012a122c24d865880fb01b40358095044a02bc03e82970b4e2a3c37f814901ae020403e829700da089404a806b015e169c54786ff0292034c5ec84a08dff054c0e9827c894301ac057809500da089403e8297151e0554349859b0c4e0eac62b896c88af073c22b407d80da01ac04a80af044a2e6c014807d02920d3414a84a1085e0c6c2e7c1d50372173421dc437132d0eb65598ab1039a073c69e40af80da01ac04a80af07a20274062822500d601b405787b7012a0f4411582b50c4e0e1c04e802901060d4c3d5845f069a3e9413f859b052a2b2460a8c0906360f2c2208373090e043a1c3c7270875043e3c7892d1292253c4a685d708721bfc82540af8c4e0894057810b8cc61ed431240af875a0a5c2d3859b012a05541a686271f4a0894036806b021610bc2e780af0052206c0878573171609a481b8693122d043e248822510e6020c38f810f110e126c1c3410b875a166c04a8155052e189c112806d00d60d3413f805d1f3602bc01489dd0216020c08788e913620e0c489893a821701fc2b982690d260ad448b40af8b36055405280ab0d2602bc085891693bb0894014881b903612341d8491791d2243a1d6c0951736189c0368295075a2c448ed43ad8b3602545cd862700da01ac1d6842f182a03041d5825709120f6c32c43ad852a166c04a8b9b069a189c036806b075a030412b89170b4a2fd44ee912c922f0a541128b9b005209fc02e8a0b1592043c47487ef1362245c1c1888715a930262628f1d0a890eb61128b9b0052030412b881b237e123418d8ac90759189e1128c090c4d303e15482f28c4f189c6078225140201ac03682250f6e0254613829701a609b40ec864f06ba03147284c2785de0a544838f1d0a8a050a607cc0f0a3607541128c06981f01b40358225012a189c1e8809d00521eac3db8c0f010530966a983eb1ab530562178ac8981f0e9475f46278c4e08946078c098a363022608c64f04da0762607c22507be13940a189970a0e16ec603897503ae295c8b1829698130754603c4e50a0e288a313cb23069e0d34112806d012a142428383df0b9a16ec0a184d5144e288c3da8bf502aa189c23d91b909092fd618d8f9b1fee160c12b82969593089414a8b9b159200a25ecc0c507a10a8e8af8269054605225d8c69312d92e6e04e80a504ad24862cb8a688f1f253c490892c8d271e3c34949f593ea10944184483a20e120a5ccc1b501ad2b1623d905c8f1721e43c54a8f84d202945478148948b318c6ab8ce91c8e370460a8e60829f054c0a7412f825e04ac0a44815821a11723ffc5a71589029605288148fa72ca42a546598cb21ffa140c7d305021f52521c2a302560bd2463c291118d28ee52183a1148913ae27584ff0c0a151a4aeca3b12b92e2e28e837288a3114457a4b8992121f8c14988a892bb1fec149895c970b14741bc47e785220a343f3480185220a3414188008907120c6054b8388ea40ba5b7c4e523c223ac1df4b6b802a123258cca6f163128ee148828d1031147628e8a3a8c7f18fc1bd4b47908a430c1cf40f5a23e21c41bd89bb22e2213416b83010d961a2407a8a33a30e211a07ac0b501e9148628e852114650f6622083d893f727ec4ea48e1a1ee1f3a45fc209043e34923ebc8bf0fae23844ad4b3f94aa0a5a0efc39f03bd2cf6112815892c30b9c16d896092e710944b94b3b921a22c414887ea9673169c27f4b37963e0c2a59ac6391ec92cce3d8869896632c7c8e94b2f8cc6189a405c293050e202a596cfa514492cae635811919e92ca602f84a6964f45b4592c6f702a12c8e1ef91d29137226c410491583762a0410381268fdb1fac3f688b0915b24544564b218fe20a4c45b453b8bf6047c29d4b1f898a12f42854af995f220c258ec82b132d2c6e31984730526322a58cc34d077d2c5e4e18807018d2bbe7d28e98922b2bbc48a828b0fcd2c5612c8a7104a90b962918f2705ca06ea507c847084a283a589c29d149d2c467988a1a961f1fc42128946861f05841874a6799ce318408c8e2a949f28fc1d848998756293c1d8474f8e9e0ec242cc163027604cc2538a66909b222c44c88a48abf21642af47c18f822132586cf5b1a7d2c2e25f854696133d6c6aa4b078f5a0efa4b7c05f146921a610f8f5a829f053c099472d86861cb21f2c34307c92106233884087a308941e8440582ba101242ec96f21d10b0e161885c85c70b8c43442c385aa0b0a328c5170ca11566332855886df0d341b74b0585263a2a191c3231aed0c9601983249607042c7594405819e10121efc51507bd1eae11287aa9603452c55a4aff9d56066c8a1421d843a087c6644a2586fa289222cc45918da0e5472d4a7787e229da468ca3f0922161453184d487230e444684a7787ea29da57ec3e307ee330247bc8f71f8525fe718840119950cfe19f83aa90b325fc42c4a15942a20744af829111b9285650a828f051a1f7250ac7fd0526230a470c2930ff1) (ReplayFast.packedGroup 6 0x34d46f7821f1c290d7605281f6865f2e243f388e0827b032409e832f163e474c3158aed187e34d46f78e111c2a384c359821f10ba14ea197cb1f23a60cae08687ec855730e469581cd1be504f606482ab04da2c7c8e9838703a6080409e8d070ff6258c03188c0827b0d4c6e48d07054e0bb40fa813d112d0b9647890de8557032458f91d3070e074c56f855f01f63d147858fbf027a0dc2153caf913a909b65b88ba303922d220c6cb7117462ebc10f890e81ef435402a40af9e1618b202ac5c700a901f61d883ab088e211202ac72900fa15a407b8f87052e43ec0c680af054e01541b08a550bba177c2f085e307ba06ec77881d9065e09b42e8841e854f3e9415582e5054e45b462b89fb03aa1862153c5a714aa29242ee85e1054d0b9633189d3168e0eaa155c6630c4a1ef42ee85e3168e07dc1d58c57176102be0c6807d0ad203dc7c38297012a43ec0578361055617b41728489021a24f41d689fb0c5a3c2c7a2897d02262992172c3b107563c2c29282e51e7a1234083c10721c10b96195833f14c90aae14b81d91da209b43d283870d26243a057cf8700ba3e940578b2d055627ec17287a504d210ea172c3ad12790aae1d883ab113241747d8847d08660f2a057c0af0f4a30441ae40af9f4a0e1c57880af091203d6086893c815f0e1c13f83ab015e15143a980f5121e244c08740af87620eac136826702921a4c19f844910e2148431f80ae831b03dc14b807d21f6063417282aa86c315745e342e5a0f607542f18a54855747840c1871903b1063603e856901ee3e1c14b80950a96063417c87a51376036c24d84330909063603e84570a96241c2b480f71f0e063486e855d1e7a24ac153c3dd0cb1063603e84570a9615a407b8f8721f63e940c68ab9054e11fc83d42a7a06e07dc34988710f16243a0c6c2970b4e15a47c3813b137642fc7d88433070503de03e80950ad243ec14a82e506c20dcc14e8667085a16f47718a0b0e3e04ac17b82ab02260a9c0c6848f01ee0eaa1b9c2e506e601f402f90fb0bda0a542e7437386c20b9414a807d21f612841b98e8309e218b42ae80f70bdb3c9c0c144f1a1ca0dce1728361094208f414a807d21f63e942788aa718122ae42468373021a27e44fd8a44894308f414a807d012a3eb42f68e83189e43ec86e8faf094117b603e90fb1f4a1284278cf2703aa060a250d0fb18121d4c1bb8c57127a27ec361436185ca0a5403e90fb09421ca41b044a180be198c175860d20f606340ec43618a960d841d48519028503de0ec8aa701ed0d86172807d052a089c11e836105ee12340a385ec86c3241c78e809521f63eb483d91e103b10b9639484a100fa02542b490fb1a3e0b9412b8041040e13c4014812900aa0ec40868fa5127a27ec1d642e589420a5403e856921f608ac58883610912043449e82e5070d0d8603e90fb0ad2025414a84a104562c443cd83b1075612341b090e500fa0a5425090fb0ad202541158b110f360ec451f83ab091a112450585a50ba2105a3cdcfad130a438409d84c7099a122478e81bb067e189e2ae81d8894301f431384a10e53174414e4627852a02542b490fb1a3e017c3138257040e41c427881d9020e41ea313c6631e6212740c6815103b216941568a0a894301f404a856921f6347c2a584a104ae010410384f10052042409480551f4a1252250c07d08ae0a5448380950ad243ec115898503f211fc5b790dc88ff152c7d28ab9028e40da22bc4cd161510ee80a896c87972c4c24243bd946602d44264383853a43ec10091e116de173459b885915710d4e41c845710850a8e3a98a4e80fb171c03e41ed843e464a087c8d31a7904361de8728815f339c72e83ef1ca501f61a6809500d601b4313807d015e043c14b822506a60a8c7d2810d029209b413481d90a8a07b43278dcf05e60bc423f8e7083db17b40f683730c9e0efa151c09500d601b403e80af021e0a5c11283530b4e189c1d883831492183c24381d705460bc21c1c6270762043c04a806b00da01f40578297044a0d4c1c187a5182243421c1c269148605221a9c08103a61ffa0f6c2bd03da2b5a087c07d047a02bc1a982bf0c4e01b40358095069a09fc02e859b052a08941c1842f0b4a0c6c6bb913f0796054c040878f09420ba44ac845f088210ec08783f7106e0fd465281c119111e3e2d2805f0cc61ed40a844a185ee179c5364383844a3e9414a823d00da01ac04a878f07060ba4500895908fa3c2c06e84a08f1f089474c810d1812052406e83768e3f017c5244383852a166c036806b012a0e0c175805f1e16173e76081d8870708947d28295044e2aec17b81491416037405583831f7e4174250cc0906f50e0e28485070b76179c468410d821a0dd2057c07d057e189c036834d015e0a5c11284a10b9e0e0c37fc42f1f350e0e1a7827f00ba0e0c3da8183075607545be893a8b9f166c2108f9b0756315c4fa44a18f4a0bcc5cc8872815f0d34036806b012a02bc11287b7094210bc18d879b0b9e020a250c0af00fa08f41128a0101960a542cd834d057e189c13f80dd09420b960ea82e489430eec02e83ab18ae128430cc6c312791286239863313ea1e4221dcb7d15a624b2057c07d00da0d34057817503aa128421785a5063644fc0da81b905ee198c21d44a1815e01f40ea8295047a01b403580950942))))) (q (q (q (ReplayFast.packedGroup 6 0x11f6834915d08ae130c20ec3cb06a2076402d8330808b10640a1850920d2115c2a586b71e4609347fb804507ea19ba20cc281027a1a642d285a708320a2c212898e883304f434c85a5141e19342cb83611ce2286c22f82ef05d6270c330814501c60fe45d74145884a122c0a289a486c304f434c85a50b4208944cb85410a32065c4fa43578aa62722141c62d1e650a063ee82810852239a140c2810fba03ac47f813d018e1694318869911e624042a985330cba158439186d11d6a2372140c47d11fe0a04476853505050c862aa83be850723fc09e8351018e169419086991846152c70342818a120ccc09e81fb06fa0a046808b71031201141fb8b5a85031f74071837d0a120ccc09e8281031201148cb8a47095e323479681d30b4e3bf452881c314390a061a8837d0eb21f74199813d050615f414084af1a063a0c79991970f1a1e3c75590a7110e08c4695428386fa0ccc0fd8d00850318c406341f7843e37aa09ec1f7118607dc20e813c84db231c140413d850609b409e85070a1203240fb88c31a6a10642df866306c20d5c17982a10e95106669a84190b662a0c53484ff044a005220cc71b14de1062141c1f705061074461428383ee0a0c46144a19b52381c0e08d3085070a0c2d9858704da04f4283850903ee1f743ac88ff11ba130425089008983058416a853315a218e44e4428d9c120834698428383ee1f740fb88c303ee0a0c33184eb0ba50a0e13681f711ba23fc48082d502c246ac29986c913921c2431c858b0b6909b645a81f783ee09b4141828d070720041c187f7050e1fd21c1c2930516254a146c5a703ee0324136813d05060c8c0b985070a12074c0eb828d02b216fc0ab8a690bce2a7c1798497034a0d1e68c81c51a7d0a36537871b14aa0c8c0e9834715850a0e06491d91a6a074c3a5426d851a09b4146813d0a0e142406481f723b205cc02b81d707c2385469a892d129a1984141428d827a07dc197828c86472b6c1c1428d8192476414685a722b6141c28481d702ae05642f382f30d7a37ba146c71b14de29540e9834706c2243a141c90f0fde24b44a2821f04462712136c28304da1f8a0fbc1f70b660a3409e85070a121dbc19184a18b1e1e9c0ac4323851a04f43b781f70a1226c43489197064507de146890f051a07dc33185d30b4a26c20fbc1f7051a0cbc09e8507019226c402b894f0b16123e5d784039a1e34ea0fbc28d027a07dc20189b087971eb474a41f787961a2c09e85090a0e169c53781590e360a34603906908ae152c4d88eab015a3a8c0fb91bf206e093458043cb8d1604f428485070b4e29bc0ac871b051a0cbc4d882ed1d563a8c57f8733237e06dc81b8b010a4e093439b839112790d1e86882710f490a361a383cb051a0d1a21dc05703423232201c5090d160bb475580ad1d462bfc82d85570bce055a1a3c403068e04f44af848f12f218043648709087625da247c7790b1e16543da84898f4e055a21dc6610b0e25e429982dd0bfe18e43b04403868e100c3fe86630ba616944b94403868e1ff409e8a6f068e257c4bb897902c214cc4b989c90e1a154c4b840579d06015c6bb434782f60d1c112813d0a0e14247c083e10c9e07542ab87a71a2200540a185791a72434455243e18b7e16cc2014347819204f42838509068e05ec1128a6f0e36207442382d5209634ac36586c90d5e1ae40d3818f03b206b453a81d11e9614d44248831140639c424383e0868f05ec064861b050b429c061413d827a22d41a3813d065e19ac0c38284868f2bb409ec347118604f41a3841d89121f721a3c13d068e0f2e21d87fc868f04f4146c291051a207209ec13d0cd6061c24783470942230c3359169030e34d420e836106ae198c17982a107962a12247c13d0cd6061c1a388e6883b19ac0c38d3522d2123c38d84199c2a0d5c1cf822306fe07d40508cc2868f19ac142ca0d23b104f61a3828502790d1e09e80c9068d04f6473813d12c90d664e48639060904f641380c902f604f430d817b019226b416a8f391a550cee7518e83082e10642818056827b04f42738f810a420d64457833b0a1613ec29d43598a420cec09e8f81091e139c8b482010a1613ec47384f10a8e209c27c8d2d0c360d647bc89c71a650d6627c85b30b7e139c20e831b01aa22f42ce84c106b1151e0e687548a4304f4273852106763e0428584fb116a14ee57691d88a4304f419d84a089d7169406344a19f02123c1428f81068f12840bd8346891f16cc2df84e71a6a45a40ab8ea709d6384a201c1590806400a19dc13d091e3e04290833b0fad148629d852115b514ee5bd81a31a1614862738a0c86770cbc19d84a089e3139c2df85b322d2142c0a884fb09d62e3a250c4290ff90cee7c0817b09ce142c27c833a891f11f409e832f0b6616fc273916902a213ac1008f810b3a18241a94489851e23721a3cb71068e34c223fc4f90a1511f6473828588521f72141c28505220a0c3f242858f9e0a1445543838d5a2dea09ec13d14de0f2c1c1443b8526257a1e5cb1f09ca151c28584f714690e0e38d8e71027a0dce8cb87a484db0a2c482418d941234aa09ec13d019209b40c683730fc622a4031890a86e70324576836084db04f458f871b165e050c0648353055609b44b48347075904f63eb8b1f14de04f411284c9076213e42728a2286c3) (q (ReplayFast.packedGroup 6 0xd84537871b01d6000c0ec818f004a05e4796839f0cb6429c3f7917101e9009609e8025005603ac1b08a6f03b21394001822506b20ccc38d81fb06a240c404b8e8302c6295455a854b06fa2b9c586402580560094789800d1f9e05e4272813d000608941ac8a29180e133428c83cb06c21c6c075850706a240c42808699144e196c853841903b245c41404025827a00ac00184e5044a0d640758a2903b2301c266851907960d8429483511e663a0c3c7825b214e45c458a88b501621fbc4a6802512820a4c1ab4057834a22d2015c02b015a000c1128057027a0c8427c850b0cd601ec3f74123852624b202bc0570006048c7018bcf22f23f3c6aa81a5115e132479481450651048e0018935116a2f0c0318f29065205145d4405780061f3c3f48a331c062f3c0d18d951e521322015c0571d1a00ac2748fcf0666000c11280ad027a0d4422c84f90246155411b9179148e3a5419188ad05561fb2191c1fb1752384c5bc84db06260c946d586d500123c2c79286bb053207ac2b581e11b9908de00187ee8247015c1a884f9015a1164746800f001a05e40018225027a0cc428082370d32174c32d9031232e052420f815b0fde24f415188990a8a063c07ac12300f724b414988b480af01ec02b833300060894056813d03f60d4407a8f331d0618b415584590fd90aae8cb8363163901ee00180ad00f503d669a86b31eb5015e00180ad0a0e1424155805706763aac57f91bf01ea116449e42ab800601ee03d88b481eb0d9c1d540ad80062bb409e80031362169434c8507015a3f3c1559197012e107c0b18a3f01e908de2748591046e27bc741828b0e750aae09e80031362169434c90a70762298c51f84ef08550a0615d818f02461fbc07680e516ba1f044964123916a069c35886cd05fe24b2056c00315da048c28485070006089409e83510502074c74181d713623aac19d80ad03ce46fc57f83650a4e1a741b3832a8503048c00189b1028b0bb445641238a12141c001813d028a048c45a414586a214242838003044a074c74181d71a0e26c4755833b15fe46fc1b2852706ce24f2091c33303f62e3c44084db07263d6c5b88ed30daa1b7c35d86810eaa1cb4380800500f234446978f0b1e4a0a642b581eb03c23482075c36114de13940ba841280f70c8c8ec4003828a000c09e84e506c21c6c537847d02e6074c1ac8c07099a146403d8f2d1f9e03ac0f18a55045e429c43c8f8a80f7051409e84e508fa05cc1ac800306c229bc6038519099a13ec0e9871b0e822b0c03d82810462048a03dc5190a82188452a807b0abd0a06272817306b2429c1b08a6f180e146426684fb03a605cc53782ab00b60a0420e447d827a05141b08a6f09ca08940ec841386b2146c6034145827a05140e9800316fa122c124871b14de104a0a2c003027a11f40a284c11f9e09241178027119a130c0d18b6708022f72261cc950802367a260c13d000611f419184c1104a2a1c1a18a9c898307ec260414586a605142618fcf09ae38e451087e105ba1f5226bc4d71f7111f67098c3f1506073c7e78def08fa330a26bca47039e287a261c4c309ae073c5ed81a31b39135e5dc81a31b15130e5a781a3183d130626084c317b6367427191ca8987073426e8b4f2396307a260cb7b1aca303468584db074243fa249ca5317ed122e24584931b8a070c71c4493839e071c6da448b985a31b40e28c4a88fb09242008e14868f0d1c55481cb038236d21a3c3471ac910ee43582548847003426b41f98ed607e220cc1d908273cb42d38a5514a2429c0a98ab487e729bc0ec4065806601921eec1c9159d0d8627385b30b7e24821accb1f1666050a168c3f507ee3322155cb150e5d0a2e28f852302ad03ae283817109ca03ac79642818dfe015a126ca8b155e310a022c04505562a5c69c41459436193434c412386a203ac74140fd937226da075ceab083903a629989ea808b0aac54a84928007000c07e8849108e14cc85387c905ce11c440e9171166a4672001c0fd050204f40018b1f028603a414980ed05160112074c0fd000642ec0758533163e050c1408fb501d2062c27840e981d614cc07440eb885227a2074cbad1c36018c07489e9135a0fcc16e8358800703f4140813d00060a4c07580ed01ca0a2c0128045808a27344e589810a663aac0f18a21046226641688bbc808b0a4c4e140258a96115c0a189cd1386260475581e503c63a8c0ed89990d8a0f74126887e8007141c07e8281027a01140918587004a3ed40a290a706c214cc45282e7016e287474b8b5b000610ec2be4361914e02dc57e83f1147e3312012c13d024616fc2d980450a0e03f4140818b049608944f7851d004a0eac76c40259a722e3c6f981bd1b5e147c0124145941e14cc2128a108247011407e86b702463b648538b1282470fd470d40458a1203f44d9915d02ae011207ec13d0d3216940a2883f01fa108c41340fd828a04f434c85a7050203f4403881c81fb04f434c85a5028a211c2d0864d0b2e198c1b08e711436117c15f82ef05d61f24409881d01fa198409180871062274c1eb86b6828b04f434c85a70b4a168c32685970832283c28584e5201a39c417782eb08be2bdc58b89c30cc202dc0a240458832050c28c85090a0e0114834915d027a11f42d68351214e07642098e831d561e3453888871075) (ReplayFast.packedGroup 6 0x43ec01083a90762146407b81430a0e19b2013c02b13763e9404a80f7004e040c7608f9b15b204160eb84fb02e6139c1f041039376040c1128133029e0b24082812909ce1a4425d83e122ba1d4a094cd7715b1040e4dd810302520ec41d5861f025641741798efb200504a684f85452125040e4dd810309ca29bc0ec8a371ca241a2081c3ab20ba0fca013c0f7005626ec7d280951f5a43541128027044a435404a8ec103a613ec0eb810309f6014c04a825907a2139c036850a82070554095820304aa0d8456e402782060554177812b025207642a281430ea6007c0138a6e82533c2c0a383aa804f02544448233004e17ea081cfad0206053c12c824f0af207e2060d0fb163e0dea04ec03920ea3db2040ce090a4e3112015c0f7012a027409480411d1a089435b81e709ca28a4156806b0052030419f8ec11416076401586d70102105c834433f89ca089419f8555010241a42d58417894e0ea219fc20306c20942060c22500821edc060412382461fba156c4e5145208940208e8d012a027487d906f06c2081c0ec8251055a41ea0f3c6b7044a025404e80411f4a0eac35981e721f60cfc10341e7808208941d586b31d1a03dc094834f00d600a40408507132e27bc1288a6f03ce106a19dc33b1ece105a35bc2250082025404e81291fd60552359cb1f06d601ac014415587520ec42728a290a32050c4f98a3482533e9404a8225101a02740aa8207021204a424a46b197ce2fec0e08be28d5b26d40b088308cdb198c4f9854111ad17ee18d8a0a8b83447c5198289132617044c34571988a073470d453789ca280a1eec0ab0dc505fe01b817e86db17ec29e409b8ae2026c0c8866c85cb3d1c789800f20f608a42769069206a05341b642c9890e04ea161c9e307ba0b2207ec0fd0a6e0b0a11bc2e5046d04e6243862a825b058c096813885970b2c49a411b82363ecc595411b999e312c08d8e368d270eb4087890e8d17012c01643c7935a0b6c445402382c6008a165c93d078e2532161c535139d0ac68a8892e843b0b0c15882cb043905161bf814502a11a1e7ec89308cef0fec67445db839a365a2decb1f099613948f08b370f62129a235c6490c9e189222dcafd08b508462ed82111bfd0ade23581a5056d12a62de88ec83d307a458143c99c0e30f41e48d3088a701fc22984a88cdf324c0cf8c808c7f06344874631960e1a32057c0af03d9186e6f683eb1be918064a7847110c917fe6d68d370382385a2fcc1cf16e5114e22983788bdf075c40b45eda2fe22922d1c33919a90b8e17185a28bbb177443082d7124d177616a82e110f5168e2d1885a86ab20441aa437588920dd2165c91d0596217a2edca9121c50ac6158821c8b9f222c4f489e5135a26742ed829e88ab3efc78581bb0bd211522e0c3c5131916f66bd88e687470e8c7b943c3927a0f0c4a645b59d7a09ac1b845af954226fa2d4cf9b0b51168e4b0886c892f0b747b24469892e2402041c0831aed036600a87b101b1119e2348893114e119c451459d9c7638cc1f78cce8a4f203c1ca85268afb201c4c14555899a155220ec41d21e115860af8b048aab13143ad454f88f627da2a3c34323c914c62988c508a77075407645319b7606fc6a242cf831a3d3c6e44217842e2b34563408382a6020a08fc4ef22b9047610a811f023a2faa0f5c1eb0e750b268f78b7285630b8416182c910e908860ea8150842b32e46f8811b187107d67ad8d3081db08140a840e581ca03b45b141f38aba0ac2054c1f503e602a478741bd842a06f433b421d8586255416789088437199423b85c0842f2b2c56341bd839206f461542159816345c0e18d3c84271304704418d831a085c109821b18f9084e10a8213191106360c6821d1a76088463d452780723e420fbc1f71342085410c8d3c809f068c02741f7934207dc6984217842e084410c8cd288d72e345eb446988d611a21fcc3e707f238d2290c6651dc511a64fe8469142d140e2f382b88a032fcc1c58cda87af0f5c24244f1818620f2251c4a316490ee6096842281af10241ed40c5901a031406b80a104f90ac615884a902910ebe4d789ed05be2232160c3b90d0e0ebc16043b9875e0ee434344ef8c921db2275c6470ed1130e6ed838b186d0abe1578dd28607139423f412d825a04a40a440838106153a163c2c706050d7672c83fb1cb90ac60a482b106b90ade26182b689af10dc78c42b79abe35a215ad037237e0adc15a857f222d132672a83eb1cc1130e1fd83e91ac10abe45f918083db3e947418626821f043c0f68d5b044231fa102c523055e081424e43ed87da292a260c3eb1c01125e238885489172b9c24589cd05ce21fa245c2dd05b6229a23ec03d00662d72215c7990c49107619a834316e910660508480870710641c187c288330b6c5184415866a2d7a209cd8316c90f2e88c8e1b0bf2385a1acc3590fdd0e0e16e87cc828b0abc0a24359925a0a2448c4357892e2ab2195c33517890ca651e85af19910c8e2f182f0861b25ac37842ab861a418a146c02704db0e0c13687d0850334446b681a11725000e14e800284b70a4c4934237916e22e429888b083732084405889a828b148c2f7413d882a293207acc9d17da071c66840eb851a372a056c175051627bc1f0407b8052264426a402b83720762012cd7f034234ca001c13d0056))) (q (q (ReplayFast.packedGroup 6 0x107a00dc0950042006c01389ab014a08940218f9b01ee007410082a71c0619ac318401d81ee4354035806d0086169c00d8f9b004202941128095135600ac013805d081a00a403880510792007458c85d31916196c356847305fe1b2c35781a9031e27d402a401d80d600840528043012a00ac01385090a0e006c7cd89ab003901460358021014a010c04a85090a0e006c7cd89ab0056009c028801d8b7e27d402a801d03ae077c7d2830880a301ac01080a5044a01b40218095081a00a401580270036014402a801d1c9609c42b94051812a006c4d580431f36008405289f4808700840528095003626ac04189f501ee020c86a805103f600840528225012a006c4d58d7701aa16a40a9808109ce014c583804321f61a341038354808716fc2d28225132e0a2c0214081803635dc06590d500a207ec2d485a50106009c07b8337004202941128095135600ac02e8a7914de03ac73b83bf191618cc34686ad08e601b4180913f0d9601c434486af01de19540d582230ae20202041d0d51d82029401580270036008407b80559a6a384c6c08e03187e37e400e84db0072073419a880f0daa1b7c370868120c63f9c1d9808280a300840528095003626ac4b6805101ee00840528225012a006c4d5802b004e0c8402a8a851526006c013802b01ee0084577801d057e029404a89ab00ba1a34284850719161ab4239830103aa1b2c05686af03560fd42b840558786380c19b81f480a300840528225012a006c4d5802b004e02ac02a8045064201441e1833303e902ae052802b004e008407b804512190296015802701ee341a041ce991b5500ae010903f004e006c041802b1d7e2cc48e98b231bfa0ccc2868e03187e37e418c8d3481073afc5918196805700ac3318095003626ac01091d309fe16944fa402b8042152a013c021004e139480f854b23a6198c59c8c08804f0084013801b012a26ac01589f51f36157a015c27f0036020c013802121aa157c3f6802b1f36169c5be835303a609dc118843a8107009c13f801b0042025486a855f0fda00ac7cd85a7135627d45be835303a608cc13b40538aee0c6c4fa4043803601b44cb851d0105009e00d8021012a009c62b810d04fe3e9459683dd06ea0cec0a486eb044a139c2d985bf02ae2c9c0eb87a701ba15e413b402798ae043413f801b004202547d28b2d21aa1bac1ba8149135629bc58d81d90d863b04138832f14aa094412a81311569006e1a78b1f21f60084013830b0086006c62b83770b72172c08686f70aba0542021c34f21f616e42e5805300fe435458f8021004e0c2c2e88d07150a3e94021407f9e4e088200dc053069e2c7c01080270616171486a85d10036025487d85690fda00ac47189150fb5014e86a834f163e0084013830b0b8a174487d8fa506ee315c028855f0fda00ac1c3825103c606ea028c045008724e449f87eb126624a41e2830e8057257446d87d9051e2302013cfa5004e0d3c2e585c50ba22c7c87d802106ee315c86a802b0c4a11ac2f181bb03b20e1c029893f12663c448978259008500ae04a8021069e43ec2e285cb004e2c7c1bb8c5721aa00ac2dc85d1040215a4524805f03aa3e1c021868d0f0a3c542d688e30fb62cea021c6c311ee2432015c4ab0c4618ac3468f270c31009e1a78b1f23a600867d28021069e43ec2e285b90b96009c01591e1093e129c2f0849480570eac4e980c0804f00841a785b90b8a174458f90fb00563e94013807d0e9e0a8c21980511f623e7c24f81d50b5a170436188ac804f00841a78b1f028500861128095135600841d584e500860364013807f163e47843d884a7091901fe04a89ab00420eac02180d9004e141c24680f70cd9008602180d9004e3e9404a83a50182008403f89ab0a0e0294085848c814b2dac2d985bf0a3901fe0528fa50086008406080d9004e02544d585090a0e02ac00f836b00fe265c3d88b6b0292282c246849b14921ed42c2826914dd02ae04a8fa500860304035802100da00ac86188450052055c0558484814b3e9402180c100420364013809513560292010c4d100420dea052c5070a1235dc18d80a70dc616947cd848d149225d414b8a6e8087036402180a508820c6a052c04301b211ec1d584e5028641a42688b1f00da020a021c12b01b211ec04a80430756050c26684d1163e2934036806b1029010e04a80d9089205240f8804321aa04ac23d8027005603dc17c8225014a139c0ab85910f4d029612a8b1512d5010e86a80f7008604ac06c847b08ea117c013802b1f4a02941d280c7044a35dc18d815307a61ea40ab82590b520ae4443883c818f14a48b880951386283c06381490226221c8ce86390aa63d9450340c7812a054c22e84571499029607b80430256036423d8475004e00ac51f831b018e26c41c3804503a607540ab866e8087025406c837d1f4a00ac013847508f604ac09983ab089207c41b38369147e089407b8123206e0dc40e980a50052010c03683530206080418d830d0bfa400c0c68870824703dc86a81bb068e22d4091845a826740fc272814320d245741ef8ac302ae096431f412b81b211ec22383ab09ca26ca081ce0318c236546aa8a6709c6067c88540d987520ec428c814307520ec408180f70a32178411289f30cc6089427280d90ba5040e7d2810282533d6c69b4103892a) (ReplayFast.packedGroup 6 0x2db41a28095011633f426d8bfd07420c4c36f867900d2332400481cf1dca334a004c0311932006c5b6806719f202541a2808b19fa136c5fe83a106261b7c33c806901923a5c0188c9900362db40338cf9012a0d140458cfd09b62ff41d083130dbe19e40348cc9019208a401a81fb1d1a003c01e8ca50d021b5404d84b3096e40b40048eb119d9026e0188c9900362db40338cf9012a0d140458cfd09b62ff41d083130dbe19e40348cc9019208a401a81fb1d1a003c274803d194a1b6437386810daa1aec36e804b02d61c440608cfb018e026c6799017000a023c67182d30a4a11040f0837b0ad63e9427c8f24818f0d148b740318036019c0188002807b022c67e851100ce33e400d8b6d068a025426d8bfd0742071c03b803d0e22027466985f1022e07f2033cced011633f40aa801b16da019c644809f829e0522033c09f19da022c67e8155012a3b9c36a8e9300ce338c09b8e8d17fa336400690110692031a04fc06719c6022c67e8ced0726055426d801b16da3b4c36f86811fb62ff2033c08b19fa33b41c9815500ce0d2427c85d1021603e464491a91992022c67e839302aa322468081c1013d019e0458cfd19da0e4c26d815519b2006c5b68ed30dbe1a0433c86d50dc20134019842114fe29f40b68bfd07ca1c04758901900ce3294039807502ba074c64c81a302960c7a0b6cced02da322409bc08b19fa0e4c26d815500362db476986df0d0219e4026803309d2061c5fe8701039e019c6528e9703a604da0b6c01b16da022c67e839302aa053c0c091a8829f06840d28c9900623322085c01b16da042c28584e91911042e0d285d11991022e5fe816d0116006c5b6814f1e8e042c6648003032e334c0c68ca503a632640d184ae832f045430682ef05d6295c24f418d838606c2085c08b1e8e006c5b6814f02da00cc13f82291d2e0b9401a8ca5053601dc0e1810b064905b600d8b6d06660ce41818cd8829f022c276837d0716152428c8ce28117006c6768c8909c62db40c68cc9034a053c5fe808b221a05b464c418d96da33b40aa84e300623264591804b03420df43394031831a0a6429f801b16da074c0eb8ca5032e00d414d8cd3003a33f47728c89006223640d481fb0e0e2ff20d4c2f105e604bc2f88bfd074633ea00ec4fb02e600720c6c1d3194a2ff40eb84fb044a006c5b6801d031a33f20cbc267202600642e6849c831b1c746764181839a2ff20b6c1d3194905561a1801b16d9054e24f81830005027e0c681ff194a408c01a403d807a0e8404f414f872a2ff20a4c64b17f904f60ff8034826f068c64c40bf9d261b8402683b5017e0c72099c1331cfa3862099ce7d07d63832098c3411dcd04ae27183450e55049e1e58df51be217d46f941238c92194c53d411b886a46fa08ac5cb0b7229ea089c113039a072c60c41139b1a07246104037806e06fc7f3410b89622652081c4e914190376323826b1165036e03181610cc2300401540919d5a1a9c33f869f1d2600dc287807906be3cfc048843520ad036628b854c81ab13840188219034a0602045c395155500d60458d7900362e8402580351a5206846ee84e3068619cc6ee8395186d031e1d9902481830e741b64069868a01a2016c04d067200b2059c343101d022e06080b302e6075c27d801d1bce022c61b401d89ca0072059cc370166030600d8ba08167075c02e8003093e022c31d8de681570a541ea40a58cfe3ac201ac0350191027e18980a50db100d6274809f186e43545d080351bce02ac6e884db0166422c65b40b381c20f946ee40ad89d211fa04fd0d5174230dc01a8de7009635e4045cddd16f2074c6d240658096151a01acc37015a369406081c31baa027c81f8ba10156374407080351ede01dc0b684ed07fa379431087a31bba130c1a1813707ee378c06380650ce219d417e867d0166022a063c04d009637646bc84090505030627680ab1ba240fc83c8ba1000632dc0708a290f9e068c6bc863b1e5a172c1cf40ad8a3613b40568dd515023c4c007907b206a41a2056c0ab057e41e412940ab8192090465b83f70ba2378a052c0770d6a19f43738f0501220b4c1d3403d807a025601c8bfc810708444de40818c8e10fa038c225021501be11287b5143501b689683d680d7018c3f140598376131428f815880ab04f40a44053925a26d4043887e80a304ec08d8026808703fc764404188862bd2013c7bf004e2192015c29305fd009e42f81610f0a218c433884b05261d7c3658689004e00a606784270e09009e2cd886080432f542008b62803b0f7c511401b81ee006c1a690e506de0c9c037804111d6139c58f90fb0606008400e810d18ae15d486586f7111e127c464401d804e008400e855e804f006c1a690e506de0c9c037804111d6139c27c82d10cd60d2c2d64021803a006c1a690e506de0c9c037804111d6139c7cf878504020c0c27c802113a2198c7418627015e049c136866b004e016424240278f4a0b3c34980450682242a010c01b069a0c0c1d5888f1d0613e4872809521fa189c057849f056642c200ec01b069a43941b7832700de010447584e71f3e16943c28b1f040243ec2b48303012a0bb406d8eab0aba18b40e990b1003a0ec401085cb093e07cc08a825880433aac75189d1217e198c58a8a43031a0e1c487401d8b4a0de4229844f0b96)) (q (ReplayFast.packedGroup 6 0x1a046e3818918de393c0e78088813309041218005030e063404e80f5005e060424280991c9e06246e380bd0daa04667738e5c817b3a447e68492813300140c6809903f60904121809d01ea00bc39e86df0d0602f408c8492813b001486a823b048602742008bbe82ab0e4c5da409d834e001486a82430802064486a8243048208ec0028187031a069c04e8401173a0a6c0e28b65056a247a04ec00521aa090c04e840107fa2f7a04ec1a7030e001486a8243048206a45a98b6503122f2c1d081cf0232136c03c83c1013a19ec3408e930e2e40440aa83c517a9069e121817521aa069a0d4c4010009069e1208be083230e4c5ea418d800a08a41218401006906262208f44830f061c27c85d109d243540ba823b0452090c120850b00de008c818883d02920a74443418789d2062400790d50ba2061c0ba835100fa18a40c14187877e0d448b44181880229dc1fe8e6c800b00140bac4e9052a0b9479680b394520762053c10303b100161218241000a174441b401180220d0c2d14011882a2d8a002c243048200241fa80b319ce05d405982430482002407a818107d60fec1d08005002208ec11481fb19d23394657840902de0f6465080a703d23c2a0bac0b303020e8400280f50022090c1208009047608a40fd8caf02de05ec65040b384860904004818107ea0e8426c80b302ea43542e88b66816707ec1218241001203d42fb80b309b23f5c36d41818482090c00483f50ba22fda0bdcf0b06e22902059c4b70022090c120800909b203d42fb82290ade2fa41d0853d0e2a1b742b68cb10ad6001401c83fb07ea0c4c65a8cb3066622ec34e8409003232ac7cf80b2800b090c120800901ea17dc00884d90a5208a451d8005096e15bc29e8be9195a1c5403c80391fc502ce19c8b58800b09042948a3b0486002407a85f70022136411481fb02f62fc46568cdb02de327c05986d50dbe1b6434086e70a7a12cc746800f000a40b2059c0b300362d820bdc2410486002407a85f7002213640fd8ffd1fae1c4a0b7c5f709b214441d3870f1d221aec0b7417586863b4a0b7c56f036503d611d82410486174441e401184860904004823b045207ec07a80111952074c64790d51d1a2d7423e8bed001e07540b681bb0532332c1d0856f02de13641a18ee7095e1b5436d86bb0dea07740c884b90a5a16320b6c523030500460e782430482002411480110ade2fa2008c241039e08a45f48243048200240b683fb02de03d40e981cf09b22f945fc8e8d0096003400881d507ea0fb40ba8bf71f8e11045f78bf117e60cf427983b50a1e1b920bac3ed0b9a12d20b6c1cf048243545a040f5848208ec29480f5038a073c5f34147839a2d2a077cb430bf22dfa065c5a515d102d6409887701de032c0fd80b511aa05ec14880c3019231ea065c0ef10ee2da406589a71332435c365868910262354149801b00062e8c0a38063019e267421789a4828f0a4c210912a8197255c077881310ee05745b489a713320bdc86b85970cc61b2c3448147133a032c4bd80cd05123d4c210842713a22692065c5a70d32108446a829300c6036c3c8818f01961daa0a3c9a71026006c0018421085e269405b80cf088a0a4c46a40ef902621dc0ae8b69134e1e0413f899923561b2c36486c10d7205b44ab829512f62354066814714ae0bdc0ba899d01de06040c78191034207643c781ad134a07442cf82630a5614bc34d840483031e047dd878f134903be409815d134e46ac365868901dd05d6409897b019a23540ae89a723561b2c344806301df02dc077414792ae03dc14a881302ba09fc4d3899923561b2c3448175028e0604832883b12f6033413f916a830302dc63e414790260a544bd80cd11aa09fc4d3899923561b2c35786890da2198417d80b1030a08ac12280ef1512348c6a28063133a02bc4d18553034e097c32187610b9a142428385f30a52051c4d441759026255c14a897b019a23540ae827f134e46ac36586c10d121e040ba80b101de018c0d0899d1f7609944d2863d0f1e1d8429989a882eb05e44ab829512f6235413f85c704ae076c130818f016e2b820b6c8d503f60bc44098877016a2da40bd816d018631f20b6cf471d12061c0c2800f097a06ec07a416b852a1daa0aac4db0a7100ae0b0802a80871194021409b8cca026a06ec65301b9053e3a782a2829b0aa454640c582ee07aa009c0130189052e0a68450829308942814147844a10aa09bc3830fe5042e8d48c02813717848c6401f8036139404d810b20d204dc51481470a3605d414a87b10306198c59485e3040a17ac83d82e51f82003c00f91da8217042c00141478a3605d40ea84e520d21ec451a4137826e042c14b8002826f04dc0ba814714be465c0ea81d304fa198c52a85e320f6007c240410b8216051c0ea80c1035a05d433181371eba27cc0a885d50bc6237442a88ff053e235209bc51b23a5042e2e8814703aa074c00d849f0c1a042c83d800f1e26030428d91d31eba2da408ecae31689042e0a381d50bc6127a063c11d042a310408c8cc48183058c04fc01b012d026e28d817502860256302861107020052045c4e51646474c8aa8517093e01a600d800280cf141c4c54031806227aa01ec3bd10e100c644e8a0680130024644806719f2022c67e801b16da0d1404f4009806232640338cf90036) (ReplayFast.packedGroup 6 0x401478c8bb30eba2d2c0f98090820b04140eb823902ea13ec119423b83a60d5a119c4e7044a15e426a85c502ae2ee42f491bf07ce2eda114c1a509f608a411281fb043207fc5df8b9f0b8a15e43368ffe845b0fec1f88bbf0b8a2ee2114c37d09ca477c0ed833320d20b0c57241db83b6019e034860b00ce475424f406789ca088c112860b0a8202f424f806703ae1dac136422380d2076c305849f086208a42a8852900be45c40618223006908a6272848722a9076e30a860b03b5088e85789c90f95088689a80c30069086e2f485e5132d08461a490fc837b06f472141c5818605d20dfc1c50d62321c0df8ca2841f0de437b844d08aa07620fcc151054a12020e0c8ed08da24020d8c2311e9d04f610c813c8237284c86c407997e60e8467540778756315c0144035997e00d4663801b16b6046c63d8beb00ee01e208dc035198e006c5f5811b00063d1c0cb8cb9038601e208dc035198e006c5ad8beb072a0d0c0d88079803e326a01ac39300362d6c1a184db1da61b7c34086d50a5200d463d8e8d09d207e40078beb04161c0465d8c9b00f23e940ea8cbd15de01f40a9403596b600d465c81cb10d20854004407780ee138c0df872c806b088c01a8c9b043605e40198221198e08440e086df0d524024107811a8443086c02e8003022a18841944035843605e40e98c8d0342088c1108cc709ca41a480f862106fa363c68082a10069088e1a18cbe8443192c5f5421b80ba08562e280028423136c189820f872632fa08dcc7b0382002427080350b5a0ca408d87371979046e2c585ad02361bb20a0c1410319082e27c879682df16dc0b7858f0b2a1e9a0c5c039006600fc5a141818302062c3e241bd86860caa0bfc1bd003e0eb2052c1d31569001e26e817f1d721a9c00380a4818f031c01442098afa2332103c82f01a220b2102c0cf2265005e006801703321eba015c05f077d00a6449889510a621f433087c700561b2c344829302c2166c44280290f0a2242101c533092d07e686a8002831702dc05d87f8830302dc05c886e82f72d445a181cb169504ee64184011acd041e2108fbc815317b44494059845a041c2bc85950b6e198c0bb80a904ce024c1cf81d90bc645dc02c40a98a7602a2028c35300a1041e2ca86090af205dc2444083810618140ab858f0b2a024a041c58f0b2a024c041860902ad024e11287a68107020c0498f750bc6041c73f81d514a9041e0838083810603ee2e38068810716542c780830276181c11287a7099d020e0c585b30cc63b1411285950b2e3b6c4068059070e020c1d88597101a198c5c280fb1279020e2ca82250b66165c4068059070e171c3318ec51db6121c5c2893d0106243a000c0010cd105be309860902a103667f484e501b2127a051ca770302062467a40018efe05bc3be82030002028c0fc818b02f507e605182030002081c803877707c608120b7c1f902de1dda0fcc203040e089405180010aee22f422181f882df0f8c0b742078f0e028c1f882058b8a1d8a101c0a30b8a0fdc3b1417b8ef61e0c1c7817a83f31ea40ab417b893240443778681039a1eca0b7c7630b8a028e3bf877504061dd40fc877d07d61ddc1fa876302de1e0c0e683a108020004051817b0ef61cdc1ec86d3081208343b382071eb505ee24c820482df1dd4200877503f21df41f5877707ea1d8c26c84990002028c10586bf039e17dc747877b0e6e0f643698409074208240b7817b0e89082e05190c8840b404437786a909b207341ad420387f61e1a0fec43709ae3c8c205844302a107e63ba83fb0f0e07f400082030efe1dd426f83eb0dd208143bb81f90416081c3b3420b9f9210243798456840f0ce400d878883f31dd4101877f07d61ddc1c5820503f212642a5838d0c423c8c7e4821b077627c2102c77507ea1d8a101c1f90ef507f6200877483f31dd428c83fb0f0e0e948e941f3885a199c4e841f18072136c80741eb903e0a4c1438808817f46a45b8401594de145400a919080f301e41c280be83d305d41fc859c83cf001414b41e182c2033c01484270d0a1a2437c86cb0c5e101a0efc11317fd07760bd838683b70e048ef41d18c560c8c31141c58d62071c0e68c76806b083c0e28009041600d20e2c20d13b106ce1c382ca83130ff40c441ab90f2009c575868681cb03948bc418381c205d20a2c15d224d03b606e80f703a60a5c2dd919704f9004e11e81d30b76173403f800f00260a5a06ec0a1045603742e681d503a603b40c18419028a09a452d41458b9a08ac0c184190bc608ac05080dd147210642da81448353057c40c41a78aba155c4cb868c83230fd41fb8008831b095c002825283130fec0044187867245f20bac17519a2061c665839b17d9061e665817519a2136c0c3801b16ba3b4c36f868117da1c0464e81d3191e2a8c0258c7d0ce6068c0178cb8830f0d0c00d8b5c82eb332c5f6839500362d741a1817519722d740018115030e12bc647863b03ae127a0c3c1a5034631f46478f2d0c76075c52a41758ba2171c41e41198f8a208c04387e881eb1774485895b05b621ba05ec01b232d02762c087428133138c1d0910c8113001439c402f819200160d485d102ea090c1208837013a090c002834506863972002c00507ee02641208243000a061c0c6809d01ea00bc0c08485016e046436a86df017a)))) (q (q (ReplayFast.packedGroup 6 0x4ec08081a10ba2006c0d74101831e040209dc1910ba204ea0c8cf37006904ee0c8813a82030a3414d801b053204040cf840116ad0a6614c829b834a068c63a429982020a3e0cf8b90851b00d400d8401091d017602e8003094a017404b428b803a1394075411180ba138c8d4811106ba06241458105099106261f483fb0312395c7e481bc8517355c0c38e3e807300e4609428986862a62143cd31187a381c6fd81cd0d4507060e08d38830306040ba407f836a01fa014c165016e00a2065c42101961a62142d19b0ac50a0e45a8533120103a6074893484fb3f3c0c6427785d62cfa139c28f006909c607d8a7882670adc09940db82ca24a445880db126509ae86390a684d303ec633408981122d32133cbb5034636220f2c0fb03c9099663f81a11921098e54d8e0683cb356c5ea81a51c11061627b84f5146a241a044c1e5011200140c28f81004109862008bd483cb007407b8b77039a2f4a03dc19b03ca01ea12fc25f07360e6470b425f98860e5c62042579a0e0ccc55e837d0b7906ee0c8843c82db05b40dd42538e5e14ec0ec424fa3fe100a122c5250a89090e22c8b08842f220c5e940fb8b8a03ea063c391018d07865398bd283973d6c68081cb15e507065d6872b1b0906ae200801082bb0b8401541578322164a079caed179d03661f58bcc803b036400f801d03b1036603391e0819f0aec0d5406989ca455406c404391be23fc0b386670fbe12ac02188ef1e763dfc23a8857120606a447e404386fa01a42cd8667085a010c46785a70fbe0a3c462816709561d5c3e990fb18ae144c251404382ce12ac3ef88f90842058402188571e763b6c79088ef120623f442088b680d3055c0344043819e058405b916701e6240c34284770df21bf402188fc82af1ca447f41438b42161209ec409145a3f1a091c39521fd04065aa8401170103ae506888081173a0c0ec406780ce171c03383df0286022c03385d10c42030484080a28117040403383df0286019c13f84e50a52022c28385bb167a154406180eb02ea1f2c3b090ae81d7006c045801f20623c3c10e408b80ce006c8d28b2280cf03ac045806702021eac06180eb0116019c29087ab22e2007c00d90311e1e040410e852902ea048c3028157215e1dcc3e54123811603ac00f801b20623c3c08080670f5608740ba80c9226a14c41ff8216811703ac091801f003640c476b86170c1a0e0430e810101a2019c272808b0cb214648a1412381d60404068806700362b04178410181d6017c272801b0a0e054c3268b3c81170ea404540f188460962075c123003613944d9815281a3006c142408189d6076c04040b9827a24fc1888936805703ac4a387f10172045c49780d112222534212859b126e22dc14981e122ce0c5418b89510056250a068c2430f7502e64978b210fe20584013813d127e03ac4a380cf0202254432f80d105fe253436786c90d8e1c24587846d013a02c405c891102ba248c17480f11296175c1e68ec7071210e20aec5d9058d04060138edb129903462c387f102c2009c0758947019e197c17f86cb0d9e1bec363894d02ba2c3c22f84790b1602744a5891101620fbc08080d11246246c14a872482bb0914013413d929a27047ae8951004e24bc158813d1706252a09ec65f0fe2057418386cf0d8e1b2c37d80eb0086251a084c6450c92006c0a940eb8f0a2532041c0eb027a43e202ac37d040a070476d845f08c2237447d85e102123a140b188ff0fba22d429a816100aa198c0418151165e15442ae82bf191615920e0c37d0382117c102824582c61d1a102c46f08be21546b9831110a1010e02186370409090e16b82d5004d081621282048083191402040db8526036a020c64f0081090613f828c825b04b487040558af601520f1c1e304e907e6459827303f108ee8f081150b7228d211cc1d50376177c0a8420780361d5a0d4c0ff1e920b7c7be82cc82cb041c418413f802a2dca083c833020e20d43f58533027e00a41738471103206a48ce8639040504fe40c8165020e20d43f582dd106614cc32e8667095612b4790845f085a20bc41683cd1ec604fc39a41079062041c22f8520820f3b6c014810701fe156441741078fd620644198edb0052435c36786970352199430187fb020e1e1402f882d0fd620644198edb0052435c36786c70d961bec3328559105e081c02188050baa0e7a0f7c1ef089508ce02686a082f70efc34640ef82f603bc0e681c9177908b627084dd1cc505b628f816c827b04f407542298cc627cc0a84211865a10bc19841ff91da20c414989b482ab197c1db858880d701ac48541479f92131c10883b91f8d041620483491f8e006478a84bf0afe45a424f409189f2084200ac17904fe2b8c00a80910452000c31d81150b8a2cba048c01506fa05e457181a5177a051c04884e7141a0ccc0828ae4812309fc0bc8bbf04321004572822d02ea0ccc1f58bbb040202445db4147828e2ef200ac17915c6069413f8155002a04160ff8105173d00561128015177a05e411d90090d4e1b7401f85c5177204c45da401589ce13ec32885c5002a055a0aac1a502f22b8c13f8bbf0432055432891d502a505565de8ab702f208cc199823b02aa2b92119cbbd0402051c11941f387f62eea048d0051e322ecc0f9838901222d2a119cbbd177e0fec1f58bbb176e) (q (ReplayFast.packedGroup 6 0xb402780570a6a020c05e81db040a249202bc8e300ae157a027c8ad00ae096c457402d802e013400880c1003601e4033802d0fda009c197846f00be01bc492860f14aa22b2016c04d00f2019c01640178036000c2e28011009a01e400d80030012005c0238099065d011e33189d300be096412a85b9149246fc32c40178036000c033801f0a82076c2a18225012a08ec0b940118036000c08a8079009a029c0418011044a0024026801b214e013c456832f0b4e465c8188047162a20ac0b5801704f2074c2cc807a809f013403c802d80120262008c2370526004407e87ec802314d48734009805a05c403c804d0036000c7e780090206075c033849f0b36020c3da8ed88013006c00185c509d2082c7e7804d015a2d8c66a8009192200448c284df0346013c3398caf0a0201ac39b8676815b006c00185c5009a038403c402d80f2013400d80ad01b6038c27480031f9e082c2e28083232e04bc1d581f10dbe19e4072802d01c30384130402d809a006c5b18cd51922068c01640e589d203240b8801b09f63cb40eb815310561e341b2899a81c7020406dc1710192017c06d85410a6e061400640db801a032402f8079009a006c12380e50173127c30783b0815b006c07d8fcf09d2000c105813a80f3006c05c80790666036c853813701c602b450240db81b603e47ae881c81b7030403c80eb0f9203dc16d8079009a03ac05c801b04121f7450a91970b4e294406d40f980f20c440b240f780f21fbc075cf5d0622041a040c067120e03e203cc08100f20304071c01b0172465c064804d05ee1d5c3c68208810301e406080b901f63f3c09b897e80f302e403c800d82e2006c07d8e8d1f9e03242748081001a465c02f818d0cc6056412984fb0ed5036e026801b04ce0324274810309f6019c51540798172428483f806b00f2059400d80031d1a0324082800f032e017c1df807d093d01e605c90a120fe03041be812f0232019c03c84010ae902e600d87570fba02f444081d30d861fba050cfc71b250266041801b025e085c0e691528107006c0f0404d809a020c00f801b000603ec11d811509ca088c0b9408381722a4c00d800301f6382410080830132444405084d3098102860c880fb1c0e34c426e801b174a341c1438a6b022240141094099803602b488840838036000c0418e8d09d203e431485cb1a0e003c1058381077e01f44994083915e006c00180eb03ca064420084e7013200d40fd81f70106172c05081d703f1013607d8e090666019c02680b9013207ec47b81f71e720fec70240b981f6036c704404d80362e9400183491bee013407d80671c0e0ccc70480a70a6a45bc05c80db9f9e100401a40b9833e128204cce071b4607d2044c099025d01b61498eee80af006c8cb876b003613ec3ab833323be040c0c780fb03ae074c00187710b9602e416580db00da42d412b8057090501a610388b4804301a400d80a70112019c5e980e3174a09b445685350a66008403781b881c701a400d808900ce2f4c05382970b3607ec0028b771a0214d445a4089803622bc04480690036200c5d24069803601a4071811b01ee008208dc069176a0544060811a82a3038c457806700dd03de45780671d85038e0718bb501ee2f4c0e7812e81ef007c5cb81c3025d038e053802106fa14d45e9854b0b4e25ba010c1fb1a022ddc1248247004101a600d806901c622bc3eb80f681c7038c2cd88b481c7019c0718151214e414a0a8c1d3048203de0448ba481c72f4c5cb81c7025d01a600d8225176a03245bb80fb17aa087c68083f506fa3b0c0348bce814f00ac0538177003a1b0c0bb801d014e010c015812f075a03dc0e98db9042e05442e8801307420734132804b11ca440c071879482ef029c021802b02ee1b0c0cfc1d3032105de02180a7003602f6033828a814f02f4033801f09da3d1c51480a6817b006c021802f01f603240019197012e058c05e866300be05dc74681530b72003c2f1823882ef04bc01585af02ee08bc1ea81ea817b00bc0158043025e067c2d781d3034207ac05e876a8343381c0e78dea833f0324021802f20fe0bdc0cf81eb14d5067e05e878c8323006c44041779aa2381a0b9c4eb09de08940ac84fb03b101ae03588f482af100463f403b9ab2398c6dc803a82a3176c684414b9cb635540e688b481db055c076823d03f6090c1fa8e631ab615d40e5412f81f604bc63083f518cd04be09785c5020a1d42097cc530296302c09785c50ba2319c61e815100362d320a8c3390465052e1348fcf029504be00d812f169a054461e80e117e630f463085c518ce172c0b98c350ea20fec6318c6102ee172c2c183db01ae1cdc0fe87a9085e10b462983ab18ae0ce44ea41738b8a319c1fd875118c6051c0fe8c53009e075c60e4151825e1744630414b88022fca097c3f504d104060ea823f0202182459f4101847e075460785c280db07ec47b808303ee02840fc406b88020fac6724041949204bc246401981ee04046cd80410b9a006413781d700d900662e684850e5e075c00c806d0b4a2972020c5cd0a0a074c0eb90f300b627fc7418ed1035e05cc24280a302a2052c221804100d62f24524812f1f7a1232035c1bb003a20dc0c8816300d6104439341918f6a179c0b182c105ea20f2036c485014610dc0a8844300d904ee0d581bc8203) (ReplayFast.packedGroup 6 0x2e0c44689d7010e00aa010c0210066007c27280b2806707ec010802d007a012400d80ef000209c41a1801b01de00cc8e581128067011400d80ef090600cc5c790ff1a1900ce00d80ef039e077c0d18032809300f400d9197206204b43ab848b004200b401e804900361d5c03789348093006c8cb9031025a009c3ab87ef016e012401583330036465c3ab87ef16d2122c49681e30196198448c80cd013900f60168021003600f408e806880931dac1ac403d805a0084022803b8036025c0b391970ed60822016c01d005a0e1c0ea80fb00760a5400d9197206204b411285bb0b9a054c29d85e7007a063201dc01d003600b41c382950042465c818812d00761d5c2ae80af0c5a06dc0da8153041e178c73c403b803a006c0168387052a465c818812d000203ec0ea81530b761734103853b0d1a0634844807c805b0a54000801b007601240168757119501262dd85cd0a7607b2016c02d007608ac07d829500420124025404d816e1fba025c5d103d101267ea85bb0b9a142429d80c48077006c07d8295003a00848cb9031025a00040c68207007602bc46583c300de142401e81d90a8a193c04981432112053a01ed08902d900ee0a48f17119639e4165402d8036465c818812d005a08ac1038b691e2e122a016c01b01f6465c818812d052a00840c685bb0b9a14ec0ec864f00be033a010c0211d060a5400d919700423a0c41590310a0a016c09680010f1a074c00181d70eae084474a83490006016c2828211044a2da4269802d09aa27bc30d84e5070e22d400a813f1a26350c5bc8c04805b14641b181b28043006c8cb9031025a00b401080fb01e21cba010c021141a0894010801b232e00b44158b07040e000403384fb09aa074c00181090b7214741c383ab078500b600d87570036465c818812d003a074c1c38027005609fc010800103ae3e9446587ef005a066c48c80d3019a26c405b8445125900b6000801d070e232c00d9197206204b4112806f02a60a5406985d106ca0674246842313620142010c4e500361d5c010800103a60e1c7d288ca804312fc25e8225132d004e0918d0280230084796802103ce032404f81630042004c008824700be0bac05781d91e1628941d580770abe059405b80348043032400d9197045e02aa009c01b0042465c8188013045e025c0b182f7005a29640528274805b006c3ab8209005900ce0328000805b0084008801b20fe025c3ab816305ee003c1d584910e06119c76c8e16801f006c00184e904163e94746800f01f6465c072824506ee053c2d64021800a004e00d8372802302047b7801d0036076c5608f6f09da05c400880c90c2e1834276817114520efc74a84fd0a32280a008c01d03b61484306806700021a3488f8009145208a2004c0011466002413988708017006c5d690ff1b09002601e8001800200bc00480010b8e356c005801102fe004c0ab4017844e414a008c00b03a6006c00480010b8e00742e8910301d9002e0048001003a120c097801b16ee00cc6ac86c321de345a004c00906fa000400d827f014e04bc1d085630e461d5c04b86d102b6058c8d58052801300fc000801b003a171c116817900120c4c36f86810d5204bc01b800b002207ec11e8ead1b86074c01d40118036000404b8163232e171c0bc801d052e1e9417885bb0b9a17440e8860f00fe36fc2f786c3172e04ac6b8400b800200742e3822d007e0c4c36f8681025e00dc00d817902fe023c8d48f5b022e07ec08782af0e620374809874c8013000400d85d1053a0074412812f039a00243f7801b00020074412812f039a0ccc03180f2801307340008179003a052c21487ce8003000400581d309f6477c00b800900361d5c36188b4801700040e9801b00060d240338333001600b42718017001204bc361864b030e3902005c01700420ccc000802d003628340e984e5172e02245e94001805a005c008801b000601340008b8700162f440248bd504320f3c34f86ab009640ac5e0404b8036051c06c404980360852005c001002e008400d80030b8a006c0278002800300b4026801b0002012400185c5037a035434f86ab06660804025833900f2018400b80110012465c3b5800b1bae06c40bf88ac801709740c94001809201e402680df01ce00b401f80170022006c00180a704d6030c09781fb079e1a9c33f83110016023403a80730002171400d8003002209ac0138079009a039c00b80b10012013c09082bf04a2035c264805d11690006347869500021c2c31a86410acd002e00b802d0036000c008826b025e030c0fd83cf0d4e01e40248061009a039c01f81690162002405381c9039a05fc2b1828504961c8434b804f109e02140058120809f0ccc00d82010311012e02483390036000c6c885c5020a36641f58d92809300b427180170036000c026804b0b8a366410c8eb707d601240509184809700b42718011239607ec068402d8012006c00185c5002e00440168d0900960d241008fc91849012e004801b16ee012c019841d032a351a016c01b0012000c2e28d5b0022075c1fd8c251aae172c0fe40178012006c05e888104c6074c0be80790012006c00b8b7700c6000c2e28881009a0a4c00881d7124e172c21784d71849005e00d8009110202f40268079052206940e990b48023002403c804d014e006c00880c1002e))) (q (q (ReplayFast.packedGroup 6 0x2264012400b80120ccc00f8d070036062c00185c514f2001c18986df0d5219e40058a99069200042a3804b183500a601480318012007c000820719160eac00d91970006025c46687650b72172c01f83d50a3a075c1bf89968053001c00d800300120d2400f82070002089458d85b90b960eac28e8997005207741c381d506fd00a600d80030012007c00385cb0b72089401485e700fe054c0eb879280530024283822501820bc4004801b00060bdc2dc850912e9002e00d80030b8a007c53c8b8f0015001e06080090036000c01483490666007c01b8207000208840fd800707860efc02f8491072204a2003c0090036000c014822103f6141c28485b90666007c01b820706fa04a41128975091a086c0a981d503ae001a014c0090036000c456832f0b721424283915b12ea030400d919700421e3417b40098036000c0008207006200a416590a70012007c2e288ad065e465c1ea878d007208c402382f6807300c4014800900420cba018c0090036000c10384e90c52082c02440298012081c0008031146600a402740318076002401c8031003e081c0e9800100361dc40368826807700e401880090036000c2dc801f0b8a081c79e81d30aba01240f6819901223f1c0998041070d00e61038031000212a400d90a7000616e400f81d30aba0ec473c8a49070d00c601d8009808a004400f80370036081c00080090062054c2ea80391466013c465911f02c2080c4f48063153100c62ae80090036000c2108207000228cc88f90a722ce2132004c045003e006c00185c5040e000401c80310d1a447c02890a900be121c79c800880a3006c001801f017100e602280110036000c2dc801f006e081c01c8051126a15740a98e951492178c78585fe80a3006c00180450b7200dc028855d14910146000801b06862eaa01cc01b0006132c01c80450b963e94048855d02a62afc89882f705522984045404580a60144022405380a6014400f801b040e000400a8de91be60cf402a405380a2007c00d82070002014c00a8df30686015607489e880a7006c001820b09d2030401082e280a3006c0018201003e17141038a190bc6014409e861b214e2da2028c01b0006171400f8a190bc617842358037040e00040bd83bf0f4204e4519884d1196447c02b9171060200546f986cf016a018c34b8ef3038e173a00fc01b000604540ed801e806f006c00185c5040e117c02982bf006e014403384e50606047c024405180a6006c00185c5057e117c3158045840e0304245403780a60afc22f801b0006007c01b8055214e0114274908b0762031a01bc053057e117c00d80030b8a007c093862b040e000401887ab00a200da02bc20716d1014e029845f00ae081c000805500a20f0a02ac01b0006015c1a483bf00aa117c2e290a9040e006c853860080af015422f820700020ec416540558036000c103800100ce139426580391195013e02788e680a7117c00d800300a6007c02a8051021a059402b805b0022422c00a87ab0306031a02dc01b00060d2419982070002062c1388fa516362a140e98e9906262e3c3aa86d5039a1b8468182ab1a59015e28480558036000c22f801f040e000402a84e9076204344ea81ff0511015600d8003003e081c000820b22d20ec40bd401f8b8a019c00f823b022a13940b9405388be015400d8003040e1d64476805111ce013c352803880a3019c1d8404fa3ae0002024c00100920efc51940398402082c5834007800e00e2025c01b0096195c5d6868b1b09012e00d8b710d16340a01cc01b1692310c60191b5182d00de0338207000200dc248825e806f108400080a908e62bec3194007803609c46838037000e00e4140404980021e841df80298526447a009cdff005200d2003c001003602fc0858007002500fe00d827a806f006c51781c08017006c517800a804b00dc1f580fb004a2e9a01bc0fb006e2ebc1478b80806f343c1274015806e00545b980fb04fa032201bc01516e608d407d8ab6802b2ed40258bbd072600545d185c7177e07cc5da804b177a0e4c00a8ba30b8e2efc0bc80ef080205d401b8b9f041a3d6c1fa83eb140a013c5dc4037976a012c5de8393002a2e8c2e38bbf080205d45a5803f0dbe1a0406e8037172900fe5da804b177a0e4c00a8ba30b8e2efc5a584e3007e203c0988a0517720fac06b8bb6802b012400a82191a020fd41fd83eb080228145dc8bbb176e051c0ba404b803a2e8c00a8179176a2d2c1ca80fb00962efc1618401235205d41a08a0507f60fac5dc8bbb009f051c5db404b803a139407d9069177e076c0f9404981f62efa01ec0c3030100ce2128e5e805727a401585d1081d00ae01589af057e09fc446815f06021b2c3448033052a20a44c480b7028a108414e4033911a00ac4d7801d04fe1e7c4b382f9026a279c0b7809a805700ac4f689e91db6223400e874913ce03fc2328829016e00cc2cb8a19135e010c2f18561058a267a015c9e9135e20a4015827f02c2197c17f86cb0d821a24207882900660a544c480cd04fe10842e4842d0e8627840588140806700cc4468967105226bc024803d13d9012676d89e8807b05842c582d913d23e1476d89e713da118c0aa403392ce05744b380bb022e0712015c1610cbe17c41d783070d9e1a5c446802b08e20492015c88d005606a44f3402b93d2) (ReplayFast.packedGroup 4 0x1e001823d004100162e3827f0031000600185c70006007400580050012000400d821d002a01c41a18006800b0014001400b8006002452b82f1047e08f42e880030b7629240514009803640c41038003003a00042f18009012e1cfc3318a19002209dc2ae81d50ab6155c0f784d50016069c28489d3000e232c8ba87da8017174400140098bc6006c818800300b23c5c08082bc800f000c01580030e52000400388cb0006000400380090182213413f911f146605848d586cb0d1202dc01989df000228cc34680c1109a02dc00183c70f3a007400d90310016004484081bf035a074c00b80030b620a5c2a790350b9d002e001803d000b00140164009800e0004001911f0cc209fc5198161235603a4366870b1f6e276a003c00700060014016855d047a0a54057814d03d9001e00d90a701ea00f400d90a700060be417885e30aba2cfa001c00b0036000c2e28007002213a4845802300120d247d29197003e081c0008031001a2c6c1d583b111420394209400b800e0044274801b2116008c00f8207006a002c126804d004d002e00d8003000e13a400483491f4a422c00f800b07560ec4562800e8017001c00884e90036422c011800900060d2400f8aef0025001e004801b00060d247d280070012007c00d8029150a341c0e9800b00b6)) (q (ReplayFast.packedGroup 1 0x140038a13040e45c4021827f0506237448087610c7211a4182400780d2001600185d1000600bc00185c700020014003907d05c613c2002c0050005) (ReplayFast.packedGroup 0 0x6c85380010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25601 : (runProg 6 (evenMask 217) (s25601,get4 s25601 0) p25601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h34 h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h116 h120 h124
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u87 := (R (R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96) u120 120)
  have u72 := (R (R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96) u120 120)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1129 87)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s25601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4980 u76 76) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1291,Z5827,Z1291,Z1291⟩,⟨(R u42 (R u34 Z2156 34) 42),(R Z6902 u70 70),(R u42 (R u34 Z2156 34) 42),(R u42 (R u34 Z2156 34) 42)⟩,⟨Z3200,(R Z7667 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5145 u96 96) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1395,Z6168,Z1395,Z1395⟩,⟨Z2388,Z7047,Z2388,Z2388⟩,Z3380⟩,⟨⟨(R u15 Z634 15),(R (R Z5309 u48 48) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),(R Z6604 u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),Z7175,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3739⟩,⟨⟨Z888,(R (R Z5604 u48 48) u96 96),Z888,Z888⟩,⟨Z1926,Z6763,Z1926,Z1926⟩,⟨(R u113 Z2956 113),Z7338,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4498 u48 48)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5011 u76 76) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1307,Z5995,Z1307,Z1307⟩,⟨Z2242,(R Z6930 u70 70),Z2242,Z2242⟩,⟨Z3223,Z7703,Z3223,Z3223⟩⟩,⟨⟨(R u65 Z440 65),(R Z5180 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1478,Z6232,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7075 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3489⟩,⟨⟨Z694,(R (R Z5359 u48 48) u86 86),Z694,Z694⟩,⟨Z1796,Z6660,Z1796,Z1796⟩,⟨(R u113 Z2743 113),Z7215,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3831⟩,⟨⟨Z973,Z5674,Z973,Z973⟩,⟨(R u34 Z1943 34),Z6817,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7394,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4590⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5044 u76 76) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1328,(R (R Z6076 u70 70) u104 104),Z1328,Z1328⟩,⟨Z2326,(R Z6978 u70 70),Z2326,Z2326⟩,⟨(R u63 Z3245 63),(R Z7780 u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5226 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1501,Z6428,Z1501,Z1501⟩,⟨(R u113 Z2528 113),Z7112,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3575⟩,⟨⟨(R u15 Z727 15),(R (R Z5393 u48 48) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u34 Z1829 34),(R Z6713 u70 70),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨Z2787,Z7244,Z2787,Z2787⟩,(R Z4098 u76 76)⟩,⟨⟨Z1083,(R Z5738 u96 96),Z1083,Z1083⟩,⟨Z2031,(R Z6849 u104 104),Z2031,Z2031⟩,⟨(R u124 Z3109 124),(R Z7470 u104 104),(R u124 Z3109 124),(R u124 Z3109 124)⟩,(R Z4909 u76 76)⟩⟩,⟨⟨⟨Z150,(R Z5078 u86 86),Z150,Z150⟩,⟨Z1362,Z6124,Z1362,Z1362⟩,⟨(R u42 Z2353 42),(R (R Z7017 u70 70) u104 104),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3273 63),(R Z7829 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z579,(R (R Z5267 u84 84) u96 96),Z579,Z579⟩,⟨Z1517,Z6512,Z1517,Z1517⟩,⟨(R u49 Z2550 49),Z7150,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3642⟩,⟨⟨(R u15 Z764 15),(R Z5541 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1899,Z6740,Z1899,Z1899⟩,⟨(R (R Z2881 u24 24) u52 52),Z7282,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,(R Z4266 u86 86)⟩,⟨⟨Z1260,(R Z5776 u120 120),Z1260,Z1260⟩,⟨(R u42 Z2137 42),Z6883,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3153 127),Z7623,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4936 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4988 u76 76) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1295,(R Z5853 u48 48),Z1295,Z1295⟩,⟨Z2217,(R Z6909 u70 70),Z2217,Z2217⟩,⟨Z3210,(R Z7672 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R Z268 u8 8),Z5151,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1400,Z6191,Z1400,Z1400⟩,⟨(R Z2395 u106 106),Z7052,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3434⟩,⟨⟨(R u79 Z648 79),(R (R Z5329 u86 86) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),Z6628,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u124 (R u116 Z2687 116) 124),(R Z7181 u104 104),(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩,Z3765⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5614 u120 120),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u34 Z1930 34),Z6773,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u42 Z2982 42),(R Z7346 u104 104),(R u42 Z2982 42),(R u42 Z2982 42)⟩,(R Z4524 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5018 u76 76) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1316,Z6011,Z1316,Z1316⟩,⟨(R u42 Z2257 42),(R Z6937 u70 70),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3227,Z7710,Z3227,Z3227⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5194 u84 84) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1482,Z6292,Z1482,Z1482⟩,⟨Z2503,Z7096,Z2503,Z2503⟩,Z3496⟩,⟨⟨Z704,(R (R Z5364 u86 86) u96 96),Z704,Z704⟩,⟨Z1812,Z6672,Z1812,Z1812⟩,⟨Z2753,Z7226,Z2753,Z2753⟩,Z3854⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R Z5704 u48 48),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z6824,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z3056 127),(R Z7427 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4606 u48 48)⟩⟩,⟨⟨⟨Z88,(R (R Z5053 u48 48) u76 76),Z88,Z88⟩,⟨Z1332,(R Z6084 u70 70),Z1332,Z1332⟩,⟨Z2330,(R (R Z6985 u70 70) u104 104),Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R Z7801 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5237 u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1505,Z6448,Z1505,Z1505⟩,⟨(R u113 Z2532 113),Z7117,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3615⟩,⟨⟨(R u15 Z737 15),(R (R Z5408 u48 48) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u116 Z1852 116),(R Z6719 u70 70),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2802 u86 86) u120 120),Z7260,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,(R Z4126 u86 86)⟩,⟨⟨Z1093,(R (R Z5744 u96 96) u120 120),Z1093,Z1093⟩,⟨(R (R Z2052 u8 8) u48 48),Z6861,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u124 Z3113 124),Z7567,(R u124 Z3113 124),(R u124 Z3113 124)⟩,(R (R Z4917 u48 48) u76 76)⟩⟩,⟨⟨⟨Z165,(R Z5087 u86 86),Z165,Z165⟩,⟨Z1370,Z6139,Z1370,Z1370⟩,⟨Z2357,(R Z7026 u70 70),Z2357,Z2357⟩,⟨Z3317,Z7839,Z3317,Z3317⟩⟩,⟨⟨Z583,(R (R Z5274 u84 84) u120 120),Z583,Z583⟩,⟨Z1532,Z6571,Z1532,Z1532⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z7154 u104 104),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3663⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5550,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1906,Z6744,Z1906,Z1906⟩,⟨(R (R Z2885 u24 24) u52 52),Z7289,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,(R Z4280 u86 86)⟩,⟨⟨Z1267,(R (R Z5783 u48 48) u120 120),Z1267,Z1267⟩,⟨(R u42 (R u34 Z2141 34) 42),(R Z6888 u70 70),(R u42 (R u34 Z2141 34) 42),(R u42 (R u34 Z2141 34) 42)⟩,⟨(R u127 Z3164 127),Z7634,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4942 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4996 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1299,(R Z5859 u48 48),Z1299,Z1299⟩,⟨Z2224,(R Z6915 u70 70),Z2224,Z2224⟩,⟨Z3214,Z7678,Z3214,Z3214⟩⟩,⟨⟨Z272,Z5159,Z272,Z272⟩,⟨Z1408,(R Z6207 u104 104),Z1408,Z1408⟩,⟨(R Z2400 u106 106),(R Z7061 u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3452⟩,⟨⟨(R u79 Z659 79),(R (R Z5337 u86 86) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u42 (R u34 Z1723 34) 42),(R Z6636 u104 104),(R u42 (R u34 Z1723 34) 42),(R u42 (R u34 Z1723 34) 42)⟩,⟨(R u49 Z2707 49),Z7190,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3813⟩,⟨⟨Z926,(R Z5643 u48 48),Z926,Z926⟩,⟨(R u34 Z1935 34),Z6778,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u124 Z2995 124),(R Z7363 u104 104),(R u124 Z2995 124),(R u124 Z2995 124)⟩,(R (R Z4538 u48 48) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5025 u48 48) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1320,Z6028,Z1320,Z1320⟩,⟨(R u124 Z2285 124),(R Z6944 u70 70),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u63 Z3234 63),(R Z7717 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z459,(R (R Z5199 u84 84) u86 86),Z459,Z459⟩,⟨Z1492,Z6347,Z1492,Z1492⟩,⟨(R u49 Z2510 49),Z7101,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3512⟩,⟨⟨Z716,(R (R Z5372 u86 86) u96 96),Z716,Z716⟩,⟨Z1817,Z6684,Z1817,Z1817⟩,⟨Z2767,(R Z7231 u104 104),Z2767,Z2767⟩,Z3874⟩,⟨⟨(R Z1046 u23 23),(R Z5716 u96 96),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),Z6830,(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z3063 127),Z7433,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4636 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5063 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1336,(R Z6099 u70 70),Z1336,Z1336⟩,⟨Z2340,(R Z6991 u70 70),Z2340,Z2340⟩,⟨(R u127 Z3255 127),Z7813,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5246 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1509,Z6476,Z1509,Z1509⟩,⟨(R u113 Z2536 113),Z7126,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3619⟩,⟨⟨(R u79 Z746 79),(R (R Z5416 u86 86) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6729 u70 70),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2806,Z7271,Z2806,Z2806⟩,(R Z4148 u96 96)⟩,⟨⟨(R Z1098 u24 24),Z5755,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2109 u33 33),(R Z6865 u104 104),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u124 (R u116 Z3117 116) 124),Z7577,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,(R (R Z4923 u76 76) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z5112 u120 120),Z194,Z194⟩,⟨Z1381,Z6148,Z1381,Z1381⟩,⟨(R u42 Z2367 42),(R Z7032 u70 70),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3351⟩,⟨⟨Z587,(R Z5284 u84 84),Z587,Z587⟩,⟨(R (R Z1547 u86 86) u96 96),Z6580,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2594,Z7159,Z2594,Z2594⟩,Z3689⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5562 u48 48),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1917,Z6752,Z1917,Z1917⟩,⟨(R u49 Z2932 49),(R Z7300 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4300 u48 48) u86 86)⟩,⟨⟨Z1282,(R Z5792 u48 48),Z1282,Z1282⟩,⟨(R u42 (R u34 Z2147 34) 42),(R Z6893 u70 70),(R u42 (R u34 Z2147 34) 42),(R u42 (R u34 Z2147 34) 42)⟩,⟨Z3177,Z7639,Z3177,Z3177⟩,(R (R (R Z4949 u76 76) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5003 u76 76) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1303,(R (R Z5870 u48 48) u120 120),Z1303,Z1303⟩,⟨Z2237,(R Z6921 u70 70),Z2237,Z2237⟩,⟨Z3219,Z7684,Z3219,Z3219⟩⟩,⟨⟨(R u1 Z414 1),(R Z5168 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z6216,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7067,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3458⟩,⟨⟨Z688,(R (R Z5348 u48 48) u86 86),Z688,Z688⟩,⟨(R Z1786 u33 33),(R Z6652 u104 104),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2732 113),Z7197,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3823⟩,⟨⟨(R u87 Z960 87),(R (R Z5659 u48 48) u96 96),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1939,Z6788,Z1939,Z1939⟩,⟨(R u124 Z3006 124),(R Z7382 u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩,Z4554⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z5032 u48 48) u76 76),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1324,(R Z6067 u70 70),Z1324,Z1324⟩,⟨Z2316,(R Z6971 u70 70),Z2316,Z2316⟩,⟨(R u63 Z3238 63),Z7725,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z5207 u84 84) u86 86),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R Z1496 u95 95),Z6416,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z7107,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3528⟩,⟨⟨(R Z721 u70 70),(R Z5382 u86 86),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u34 Z1822 34),Z6699,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2776,Z7236,Z2776,Z2776⟩,Z3881⟩,⟨⟨(R u87 Z1065 87),(R Z5724 u96 96),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R Z2024 u104 104),Z6834,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7442,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,(R (R Z4710 u48 48) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5072 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1340,Z6108,Z1340,Z1340⟩,⟨Z2344,(R Z7011 u70 70),Z2344,Z2344⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7823 u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5258 u84 84) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1513,Z6492,Z1513,Z1513⟩,⟨(R u49 Z2546 49),Z7144,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3635⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u95 95),Z5531,(R (R u79 (R Z757 u71 71) 79) u95 95),(R (R u79 (R Z757 u71 71) 79) u95 95)⟩,⟨(R Z1892 u33 33),Z6735,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u127 Z2849 127),(R Z7276 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4238 u48 48) u84 84)⟩,⟨⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),Z5762,(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R u87 (R Z1181 u71 71) 87) u95 95)⟩,⟨(R Z2131 u106 106),Z6873,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3128 63),Z7604,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4928 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5137,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1390 u95 95),Z6163,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2378,Z7040,Z2378,Z2378⟩,Z3359⟩,⟨⟨Z591,(R (R Z5300 u84 84) u120 120),Z591,Z591⟩,⟨(R (R Z1552 u86 86) u96 96),Z6595,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7166,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3716⟩,⟨⟨Z864,(R Z5583 u48 48),Z864,Z864⟩,⟨Z1922,Z6758,Z1922,Z1922⟩,⟨(R u113 Z2947 113),Z7331,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4406 u48 48)⟩,⟨⟨Z1287,(R Z5807 u48 48),Z1287,Z1287⟩,⟨(R u42 Z2152 42),(R Z6897 u70 70),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3196,Z7655,Z3196,Z3196⟩,(R Z4969 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4981 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1292,(R Z5828 u48 48),Z1292,Z1292⟩,⟨Z2191,(R Z6905 u70 70),Z2191,Z2191⟩,⟨Z3201,(R Z7668 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R (R Z244 u70 70) u71 71),(R Z5147 u96 96),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1396,Z6172,Z1396,Z1396⟩,⟨Z2389,Z7048,Z2389,Z2389⟩,Z3420⟩,⟨⟨(R u79 Z645 79),(R (R Z5311 u84 84) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),Z6608,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),Z7176,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3741⟩,⟨⟨Z889,(R (R Z5605 u96 96) u120 120),Z889,Z889⟩,⟨Z1927,Z6764,Z1927,Z1927⟩,⟨(R u113 Z2958 113),Z7339,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5012 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1308,(R Z6003 u104 104),Z1308,Z1308⟩,⟨(R u42 Z2244 42),(R Z6931 u70 70),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3224,(R Z7705 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z441 65),(R Z5183 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1479,Z6272,Z1479,Z1479⟩,⟨Z2492,Z7080,Z2492,Z2492⟩,Z3491⟩,⟨⟨Z695,(R (R Z5360 u86 86) u120 120),Z695,Z695⟩,⟨Z1799,Z6667,Z1799,Z1799⟩,⟨(R u113 Z2744 113),Z7216,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3832⟩,⟨⟨Z978,(R Z5683 u48 48),Z978,Z978⟩,⟨Z1944,Z6818,Z1944,Z1944⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7397,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4598⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5046 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1329,(R Z6079 u70 70),Z1329,Z1329⟩,⟨Z2327,(R Z6980 u70 70),Z2327,Z2327⟩,⟨(R u63 Z3247 63),(R Z7781 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5231 u48 48) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1502,Z6431,Z1502,Z1502⟩,⟨(R u113 Z2529 113),Z7113,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3591⟩,⟨⟨(R u15 Z730 15),(R (R Z5394 u86 86) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u34 Z1831 34),(R Z6714 u70 70),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2796,Z7246,Z2796,Z2796⟩,(R Z4100 u76 76)⟩,⟨⟨Z1084,(R (R Z5739 u48 48) u96 96),Z1084,Z1084⟩,⟨Z2033,Z6851,Z2033,Z2033⟩,⟨(R u124 Z3110 124),(R Z7472 u104 104),(R u124 Z3110 124),(R u124 Z3110 124)⟩,(R (R Z4910 u76 76) u96 96)⟩⟩,⟨⟨⟨Z161,(R Z5082 u86 86),Z161,Z161⟩,⟨Z1364,Z6128,Z1364,Z1364⟩,⟨(R u42 Z2354 42),(R (R Z7018 u70 70) u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7832 u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z580,(R Z5268 u84 84),Z580,Z580⟩,⟨Z1518,Z6516,Z1518,Z1518⟩,⟨(R u49 (R u34 Z2551 34) 49),Z7151,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3645⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5542,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1900,(R Z6741 u104 104),Z1900,Z1900⟩,⟨(R (R Z2882 u24 24) u52 52),Z7283,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,(R (R Z4270 u86 86) u96 96)⟩,⟨⟨Z1262,Z5778,Z1262,Z1262⟩,⟨(R u42 (R u34 Z2138 34) 42),(R Z6884 u70 70),(R u42 (R u34 Z2138 34) 42),(R u42 (R u34 Z2138 34) 42)⟩,⟨(R u127 Z3154 127),Z7626,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4938 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4990 u76 76),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1296,(R Z5854 u120 120),Z1296,Z1296⟩,⟨Z2218,(R (R Z6910 u70 70) u104 104),Z2218,Z2218⟩,⟨Z3211,Z7673,Z3211,Z3211⟩⟩,⟨⟨(R Z269 u8 8),(R Z5153 u48 48),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1402,Z6192,Z1402,Z1402⟩,⟨(R Z2396 u106 106),Z7053,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3437⟩,⟨⟨(R u79 Z656 79),(R Z5330 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6631 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u116 (R Z2696 u84 84) 116) u120 120),Z7183,(R (R u116 (R Z2696 u84 84) 116) u120 120),(R (R u116 (R Z2696 u84 84) 116) u120 120)⟩,Z3773⟩,⟨⟨(R Z914 u84 84),Z5626,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u34 Z1931 34),Z6774,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u42 Z2984 42),Z7348,(R u42 Z2984 42),(R u42 Z2984 42)⟩,(R Z4530 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5021 u76 76),Z35,Z35⟩,⟨Z1317,Z6012,Z1317,Z1317⟩,⟨Z2273,(R (R Z6939 u70 70) u104 104),Z2273,Z2273⟩,⟨Z3228,(R Z7713 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5195 u84 84) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1483,Z6300,Z1483,Z1483⟩,⟨(R Z2504 u104 104),Z7098,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3498⟩,⟨⟨Z707,(R (R Z5367 u86 86) u96 96),Z707,Z707⟩,⟨Z1813,Z6675,Z1813,Z1813⟩,⟨Z2757,Z7227,Z2757,Z2757⟩,Z3861⟩,⟨⟨(R (R Z996 u24 24) u52 52),(R Z5708 u96 96),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),Z6825,(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z3057 127),Z7429,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4608 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5057 u84 84) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1333,(R Z6087 u70 70),Z1333,Z1333⟩,⟨Z2331,(R Z6987 u70 70),Z2331,Z2331⟩,⟨(R u127 Z3251 127),Z7808,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z512,(R Z5238 u84 84),Z512,Z512⟩,⟨Z1506,Z6452,Z1506,Z1506⟩,⟨(R u113 Z2533 113),(R Z7121 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3616⟩,⟨⟨(R u15 Z741 15),(R (R Z5409 u86 86) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1853,(R Z6720 u70 70),Z1853,Z1853⟩,⟨(R (R Z2803 u86 86) u120 120),Z7263,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,(R Z4128 u86 86)⟩,⟨⟨Z1094,(R (R (R Z5747 u48 48) u96 96) u120 120),Z1094,Z1094⟩,⟨Z2083,Z6862,Z2083,Z2083⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z7571 u104 104),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,(R (R Z4918 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5103,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1371,(R Z6143 u104 104),Z1371,Z1371⟩,⟨Z2358,(R Z7027 u70 70),Z2358,Z2358⟩,⟨Z3318,Z7842,Z3318,Z3318⟩⟩,⟨⟨Z584,(R Z5277 u84 84),Z584,Z584⟩,⟨Z1533,(R Z6575 u104 104),Z1533,Z1533⟩,⟨(R u113 Z2572 113),(R Z7156 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5553,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1907,Z6746,Z1907,Z1907⟩,⟨Z2912,Z7292,Z2912,Z2912⟩,(R Z4284 u86 86)⟩,⟨⟨Z1268,(R Z5785 u48 48),Z1268,Z1268⟩,⟨(R u42 (R u34 Z2144 34) 42),(R Z6889 u70 70),(R u42 (R u34 Z2144 34) 42),(R u42 (R u34 Z2144 34) 42)⟩,⟨(R u127 Z3165 127),(R Z7636 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4943 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4998 u48 48) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1300,(R Z5861 u120 120),Z1300,Z1300⟩,⟨Z2230,(R Z6916 u70 70),Z2230,Z2230⟩,⟨Z3216,Z7680,Z3216,Z3216⟩⟩,⟨⟨(R Z273 u8 8),(R Z5161 u48 48),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1411,Z6211,Z1411,Z1411⟩,⟨Z2401,Z7062,Z2401,Z2401⟩,Z3454⟩,⟨⟨(R u79 Z660 79),(R Z5339 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z6639 u104 104),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2719 49),Z7191,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3814⟩,⟨⟨(R Z938 u23 23),(R (R Z5647 u48 48) u120 120),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u34 Z1936 34),Z6781,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2998,(R Z7377 u104 104),Z2998,Z2998⟩,(R (R Z4540 u48 48) u96 96)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z5026 u76 76) u120 120),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1321,(R Z6032 u70 70),Z1321,Z1321⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6945 u70 70),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3235 63),Z7718,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z5202 u84 84) u86 86),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1493,Z6348,Z1493,Z1493⟩,⟨(R u49 Z2514 49),Z7102,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3517⟩,⟨⟨(R Z718 u70 70),(R Z5373 u86 86),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1818,Z6687,Z1818,Z1818⟩,⟨Z2768,Z7232,Z2768,Z2768⟩,Z3875⟩,⟨⟨Z1048,(R Z5717 u96 96),Z1048,Z1048⟩,⟨Z1977,Z6831,Z1977,Z1977⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z7437 u104 104),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,(R Z4678 u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5064 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1337,(R Z6100 u70 70),Z1337,Z1337⟩,⟨Z2341,(R (R Z7002 u70 70) u104 104),Z2341,Z2341⟩,⟨(R u127 Z3257 127),(R Z7818 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5247 u84 84) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,Z6479,Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z7127,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3620⟩,⟨⟨(R u79 Z747 79),(R Z5510 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R Z6730 u70 70),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z7272 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4174 u48 48)⟩,⟨⟨(R u88 (R u87 Z1156 87) 88),Z5756,(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨Z2121,(R Z6867 u104 104),Z2121,Z2121⟩,⟨(R u124 Z3120 124),(R Z7581 u104 104),(R u124 Z3120 124),(R u124 Z3120 124)⟩,(R (R Z4924 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5114,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1382,Z6151,Z1382,Z1382⟩,⟨Z2368,(R Z7036 u70 70),Z2368,Z2368⟩,Z3352⟩,⟨⟨Z588,(R (R Z5288 u48 48) u84 84),Z588,Z588⟩,⟨(R (R Z1548 u86 86) u96 96),Z6583,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2610 49),Z7162,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3690⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5573 u48 48),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1918,Z6753,Z1918,Z1918⟩,⟨(R u113 Z2940 113),Z7302,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4312 u86 86)⟩,⟨⟨Z1283,Z5802,Z1283,Z1283⟩,⟨(R u42 Z2148 42),(R (R Z6894 u70 70) u104 104),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3182,Z7641,Z3182,Z3182⟩,(R (R Z4951 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5006 u76 76) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1304,Z5960,Z1304,Z1304⟩,⟨Z2238,(R Z6923 u70 70),Z2238,Z2238⟩,⟨Z3220,Z7687,Z3220,Z3220⟩⟩,⟨⟨(R u1 Z426 1),(R Z5169 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,Z6227,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7070,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3460⟩,⟨⟨Z689,(R (R Z5349 u86 86) u120 120),Z689,Z689⟩,⟨(R Z1787 u33 33),Z6655,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2733 113),Z7198,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3827⟩,⟨⟨(R u87 Z961 87),(R Z5662 u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1940,Z6791,Z1940,Z1940⟩,⟨Z3009,Z7387,Z3009,Z3009⟩,Z4568⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5033 u76 76) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1325,(R Z6071 u70 70),Z1325,Z1325⟩,⟨Z2317,(R Z6974 u70 70),Z2317,Z2317⟩,⟨(R u63 Z3239 63),Z7726,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u42 Z478 42),(R Z5222 u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R Z1497 u95 95),Z6420,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2525 113),Z7109,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3553⟩,⟨⟨(R Z722 u70 70),(R Z5384 u86 86),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1823,Z6700,Z1823,Z1823⟩,⟨Z2777,Z7237,Z2777,Z2777⟩,Z3886⟩,⟨⟨(R Z1074 u86 86),(R Z5726 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2025 u71 71) u104 104),Z6835,(R (R Z2025 u71 71) u104 104),(R (R Z2025 u71 71) u104 104)⟩,⟨(R u124 (R u116 Z3106 116) 124),Z7443,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R (R Z4712 u48 48) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5074 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,Z6112,Z1341,Z1341⟩,⟨Z2345,(R Z7012 u70 70),Z2345,Z2345⟩,⟨Z3264,(R Z7825 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5259 u84 84) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1514,Z6500,Z1514,Z1514⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z7145 u104 104),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3637⟩,⟨⟨Z758,(R Z5532 u96 96),Z758,Z758⟩,⟨(R Z1893 u33 33),Z6736,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z7277 u104 104),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,(R (R Z4240 u48 48) u84 84)⟩,⟨⟨Z1235,(R Z5764 u48 48),Z1235,Z1235⟩,⟨(R Z2133 u106 106),Z6876,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3140 63),Z7611,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4931 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5138 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1392 u95 95),Z6164,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2382,Z7041,Z2382,Z2382⟩,Z3372⟩,⟨⟨(R u15 Z619 15),(R (R Z5303 u48 48) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6599,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7169,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3719⟩,⟨⟨Z875,(R Z5594 u48 48),Z875,Z875⟩,⟨Z1923,Z6759,Z1923,Z1923⟩,⟨(R u113 Z2952 113),Z7332,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4456 u48 48)⟩,⟨⟨Z1288,(R (R Z5811 u48 48) u120 120),Z1288,Z1288⟩,⟨(R u42 (R u34 Z2153 34) 42),(R Z6899 u70 70),(R u42 (R u34 Z2153 34) 42),(R u42 (R u34 Z2153 34) 42)⟩,⟨Z3197,(R Z7660 u104 104),Z3197,Z3197⟩,(R Z4970 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4982 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1293,(R (R Z5832 u48 48) u120 120),Z1293,Z1293⟩,⟨Z2212,(R Z6906 u70 70),Z2212,Z2212⟩,⟨Z3208,(R Z7669 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z255,Z5148,Z255,Z255⟩,⟨Z1397,Z6184,Z1397,Z1397⟩,⟨Z2390,Z7049,Z2390,Z2390⟩,Z3432⟩,⟨⟨(R u79 Z646 79),(R Z5327 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,Z6611,Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z7177,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3756⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5607 u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1928,Z6768,Z1928,Z1928⟩,⟨Z2961,Z7341,Z2961,Z2961⟩,(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5015 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1314,(R Z6004 u104 104),Z1314,Z1314⟩,⟨(R u42 Z2246 42),(R Z6934 u70 70),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3225,Z7707,Z3225,Z3225⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5187 u48 48) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1480,Z6276,Z1480,Z1480⟩,⟨Z2493,Z7081,Z2493,Z2493⟩,Z3493⟩,⟨⟨Z696,(R Z5362 u86 86),Z696,Z696⟩,⟨Z1808,Z6668,Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R Z7220 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3847⟩,⟨⟨Z984,(R Z5694 u48 48),Z984,Z984⟩,⟨Z1958,(R Z6822 u104 104),Z1958,Z1958⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7422,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,Z4600⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5047 u48 48) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1330,(R Z6080 u70 70),Z1330,Z1330⟩,⟨Z2328,(R Z6981 u70 70),Z2328,Z2328⟩,⟨(R u127 Z3248 127),(R Z7798 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5232 u84 84) u120 120),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1503,Z6432,Z1503,Z1503⟩,⟨(R u113 Z2530 113),Z7114,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3595⟩,⟨⟨(R u15 Z731 15),(R (R Z5404 u48 48) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u34 Z1833 34),(R Z6715 u70 70),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R Z2800 u120 120),Z7247,(R Z2800 u120 120),(R Z2800 u120 120)⟩,(R (R Z4106 u48 48) u76 76)⟩,⟨⟨Z1085,(R (R Z5740 u96 96) u120 120),Z1085,Z1085⟩,⟨Z2036,Z6855,Z2036,Z2036⟩,⟨(R u124 (R u116 Z3111 116) 124),Z7481,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩,(R Z4911 u76 76)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5084 u48 48) u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1366,Z6135,Z1366,Z1366⟩,⟨(R u42 Z2355 42),(R (R Z7020 u70 70) u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3293 127),Z7835,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z581,(R Z5269 u84 84),Z581,Z581⟩,⟨Z1519,Z6527,Z1519,Z1519⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z7152 u104 104),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3649⟩,⟨⟨(R u79 Z788 79),(R Z5547 u48 48),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1901,Z6742,Z1901,Z1901⟩,⟨(R Z2883 u24 24),Z7285,(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R (R Z4272 u86 86) u96 96)⟩,⟨⟨Z1264,(R Z5779 u48 48),Z1264,Z1264⟩,⟨(R u42 Z2139 42),(R Z6885 u70 70),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3162 127),Z7629,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4939 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4991 u76 76) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1297,Z5856,Z1297,Z1297⟩,⟨Z2219,(R Z6912 u70 70),Z2219,Z2219⟩,⟨Z3212,Z7674,Z3212,Z3212⟩⟩,⟨⟨(R Z270 u8 8),(R Z5154 u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1405,Z6199,Z1405,Z1405⟩,⟨(R Z2397 u106 106),Z7056,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3439⟩,⟨⟨(R u79 Z657 79),(R Z5331 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6632 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z7186,Z2700,Z2700⟩,Z3774⟩,⟨⟨(R Z915 u86 86),(R Z5628 u48 48),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1933,Z6775,Z1933,Z1933⟩,⟨(R Z2987 u60 60),Z7351,(R Z2987 u60 60),(R Z2987 u60 60)⟩,(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5023 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1318,Z6023,Z1318,Z1318⟩,⟨(R u124 Z2274 124),(R Z6941 u70 70),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3229,(R Z7714 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,(R Z6323 u104 104),Z1490,Z1490⟩,⟨(R Z2505 u104 104),Z7099,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3505⟩,⟨⟨Z710,(R (R (R Z5369 u48 48) u86 86) u96 96),Z710,Z710⟩,⟨Z1814,Z6676,Z1814,Z1814⟩,⟨Z2762,Z7229,Z2762,Z2762⟩,Z3866⟩,⟨⟨Z1023,(R (R Z5713 u48 48) u96 96),Z1023,Z1023⟩,⟨(R (R Z1974 u70 70) u104 104),Z6827,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u127 Z3061 127),Z7430,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5061 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1334,(R Z6095 u70 70),Z1334,Z1334⟩,⟨Z2338,(R Z6988 u70 70),Z2338,Z2338⟩,⟨(R u127 Z3253 127),Z7810,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5243 u48 48) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1507,Z6472,Z1507,Z1507⟩,⟨(R u113 Z2534 113),Z7122,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3617⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5412 u48 48) u86 86) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u116 Z1854 116),(R (R Z6724 u70 70) u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2804 u86 86),Z7267,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z4142⟩,⟨⟨Z1095,(R (R Z5749 u48 48) u96 96),Z1095,Z1095⟩,⟨(R u42 Z2084 42),(R Z6863 u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u124 (R u116 Z3115 116) 124),Z7573,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5104 u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1375,(R Z6144 u104 104),Z1375,Z1375⟩,⟨(R u42 Z2365 42),(R Z7029 u70 70),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3325,Z7845,Z3325,Z3325⟩⟩,⟨⟨Z585,(R (R Z5281 u48 48) u84 84),Z585,Z585⟩,⟨Z1536,(R Z6576 u104 104),Z1536,Z1536⟩,⟨(R u113 Z2574 113),(R Z7157 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5555 u48 48),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,Z6747,Z1911,Z1911⟩,⟨(R u49 Z2920 49),Z7295,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4296 u86 86)⟩,⟨⟨Z1273,(R Z5787 u120 120),Z1273,Z1273⟩,⟨(R u42 (R u34 Z2145 34) 42),(R Z6890 u70 70),(R u42 (R u34 Z2145 34) 42),(R u42 (R u34 Z2145 34) 42)⟩,⟨(R u127 Z3166 127),Z7637,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4944 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5001 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1301,(R (R Z5863 u48 48) u120 120),Z1301,Z1301⟩,⟨Z2231,(R Z6917 u70 70),Z2231,Z2231⟩,⟨Z3217,Z7681,Z3217,Z3217⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R Z5162 u120 120),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u124 Z1424 124),Z6212,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7063,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3455⟩,⟨⟨Z669,(R (R Z5341 u86 86) u96 96),Z669,Z669⟩,⟨Z1765,(R Z6647 u104 104),Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z7193,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3816⟩,⟨⟨(R Z940 u23 23),(R Z5649 u48 48),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u34 Z1937 34),Z6782,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u124 Z3002 124),(R Z7378 u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩,(R (R Z4544 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5028 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1322,(R Z6036 u70 70),Z1322,Z1322⟩,⟨Z2295,(R (R Z6964 u70 70) u104 104),Z2295,Z2295⟩,⟨(R u63 Z3236 63),Z7722,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z471,(R (R (R Z5204 u48 48) u84 84) u86 86),Z471,Z471⟩,⟨(R Z1494 u95 95),Z6404,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2515 49),Z7103,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3521⟩,⟨⟨(R Z719 u70 70),(R (R Z5378 u48 48) u86 86),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u34 Z1819 34),Z6688,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2769,Z7233,Z2769,Z2769⟩,Z3878⟩,⟨⟨(R u87 Z1063 87),(R (R Z5721 u48 48) u96 96),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1978,(R Z6832 u104 104),Z1978,Z1978⟩,⟨(R u124 Z3100 124),Z7439,(R u124 Z3100 124),(R u124 Z3100 124)⟩,(R Z4680 u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5069 u48 48) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1338,Z6103,Z1338,Z1338⟩,⟨Z2342,(R Z7007 u70 70),Z2342,Z2342⟩,⟨(R u127 Z3258 127),(R Z7819 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5254 u48 48) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1511,Z6488,Z1511,Z1511⟩,⟨(R u113 Z2540 113),(R Z7138 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3632⟩,⟨⟨(R u79 Z750 79),(R Z5521 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1873,Z6731,Z1873,Z1873⟩,⟨(R u127 Z2846 127),(R Z7273 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4176 u48 48)⟩,⟨⟨(R u88 (R u87 Z1159 87) 88),(R Z5757 u48 48),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨Z2122,(R Z6868 u104 104),Z2122,Z2122⟩,⟨Z3124,Z7587,Z3124,Z3124⟩,(R (R (R Z4926 u76 76) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5127 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1388 u95 95),Z6152,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2376,Z7037,Z2376,Z2376⟩,Z3353⟩,⟨⟨Z589,(R Z5298 u84 84),Z589,Z589⟩,⟨(R Z1549 u96 96),Z6584,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7163,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5577 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1919,Z6755,Z1919,Z1919⟩,⟨(R u113 Z2943 113),Z7305,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4370⟩,⟨⟨Z1285,(R Z5803 u48 48),Z1285,Z1285⟩,⟨(R u42 (R u34 Z2150 34) 42),(R Z6895 u70 70),(R u42 (R u34 Z2150 34) 42),(R u42 (R u34 Z2150 34) 42)⟩,⟨Z3194,Z7642,Z3194,Z3194⟩,(R Z4966 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5008 u48 48) u76 76) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1305,Z5964,Z1305,Z1305⟩,⟨Z2240,(R (R Z6925 u70 70) u104 104),Z2240,Z2240⟩,⟨Z3221,(R Z7698 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z434 65),Z5178,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,Z6228,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7071,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3463⟩,⟨⟨Z690,(R (R Z5352 u86 86) u96 96),Z690,Z690⟩,⟨(R Z1788 u33 33),Z6656,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2738 113),Z7200,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3829⟩,⟨⟨(R Z967 u84 84),(R Z5668 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u34 Z1941 34),Z6792,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R Z3016 u106 106),Z7390,(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4574 u48 48)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z5042 u76 76),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1326,(R Z6072 u70 70),Z1326,Z1326⟩,⟨Z2318,(R (R Z6975 u70 70) u104 104),Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R Z7777 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z480,(R (R Z5224 u84 84) u96 96),Z480,Z480⟩,⟨(R Z1499 u95 95),(R Z6423 u104 104),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2526 113),Z7110,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3561⟩,⟨⟨(R Z723 u70 70),(R (R Z5386 u48 48) u86 86),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1825,Z6711,Z1825,Z1825⟩,⟨Z2778,(R Z7241 u104 104),Z2778,Z2778⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨Z1081,(R (R Z5728 u48 48) u96 96),Z1081,Z1081⟩,⟨(R (R Z2027 u71 71) u104 104),Z6837,(R (R Z2027 u71 71) u104 104),(R (R Z2027 u71 71) u104 104)⟩,⟨(R u124 Z3107 124),Z7459,(R u124 Z3107 124),(R u124 Z3107 124)⟩,(R Z4718 u48 48)⟩⟩,⟨⟨⟨Z141,(R Z5076 u86 86),Z141,Z141⟩,⟨Z1343,Z6120,Z1343,Z1343⟩,⟨Z2347,(R Z7014 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R Z7826 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5264 u48 48) u84 84) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1515,(R Z6507 u104 104),Z1515,Z1515⟩,⟨(R u49 Z2548 49),Z7146,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3639⟩,⟨⟨(R u15 Z759 15),(R Z5533 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u33 33),Z6737,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u127 (R u87 Z2852 87) 127),Z7278,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,(R (R Z4242 u84 84) u120 120)⟩,⟨⟨Z1257,Z5774,Z1257,Z1257⟩,⟨(R Z2134 u106 106),Z6877,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3151 127),(R Z7617 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R (R Z4933 u48 48) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5139 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1393 u95 95),Z6165,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2383,Z7042,Z2383,Z2383⟩,Z3375⟩,⟨⟨(R u15 Z621 15),(R (R Z5304 u84 84) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6600,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z7172,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3733⟩,⟨⟨Z885,(R Z5598 u96 96),Z885,Z885⟩,⟨Z1924,Z6760,Z1924,Z1924⟩,⟨(R u113 Z2953 113),(R Z7336 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4470 u96 96)⟩,⟨⟨Z1289,(R Z5813 u48 48),Z1289,Z1289⟩,⟨(R u42 (R u34 Z2154 34) 42),(R Z6900 u70 70),(R u42 (R u34 Z2154 34) 42),(R u42 (R u34 Z2154 34) 42)⟩,⟨Z3198,Z7662,Z3198,Z3198⟩,(R (R Z4975 u48 48) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4987 u48 48) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1294,(R Z5834 u48 48),Z1294,Z1294⟩,⟨Z2214,(R Z6908 u70 70),Z2214,Z2214⟩,⟨Z3209,(R Z7671 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z267,Z5149,Z267,Z267⟩,⟨Z1399,Z6188,Z1399,Z1399⟩,⟨Z2394,Z7051,Z2394,Z2394⟩,Z3433⟩,⟨⟨(R u79 Z647 79),(R Z5328 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),Z6627,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u124 (R u116 Z2681 116) 124),Z7179,(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,Z3763⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5613 u48 48),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u34 Z1929 34),(R Z6772 u104 104),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2965,Z7342,Z2965,Z2965⟩,(R Z4520 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5017 u48 48) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1315,Z6007,Z1315,Z1315⟩,⟨Z2251,(R Z6935 u70 70),Z2251,Z2251⟩,⟨Z3226,Z7708,Z3226,Z3226⟩⟩,⟨⟨(R u65 Z447 65),(R Z5189 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1481,Z6291,Z1481,Z1481⟩,⟨(R Z2501 u104 104),Z7095,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3495⟩,⟨⟨Z697,(R (R Z5363 u86 86) u96 96),Z697,Z697⟩,⟨Z1809,Z6671,Z1809,Z1809⟩,⟨Z2750,Z7222,Z2750,Z2750⟩,Z3848⟩,⟨⟨(R (R Z992 u24 24) u52 52),(R (R Z5702 u48 48) u120 120),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R (R Z1971 u98 98) u104 104),Z6823,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7423,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,Z4604⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R (R (R Z5051 u48 48) u76 76) u120 120),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1331,(R Z6083 u70 70),Z1331,Z1331⟩,⟨Z2329,(R Z6984 u70 70),Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R Z7799 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5236 u84 84) u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1504,Z6444,Z1504,Z1504⟩,⟨(R u113 Z2531 113),Z7116,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3613⟩,⟨⟨(R u15 Z734 15),(R (R Z5405 u86 86) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1836,(R Z6716 u70 70),Z1836,Z1836⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7258 u104 104),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,(R (R Z4108 u48 48) u76 76)⟩,⟨⟨Z1086,(R (R Z5743 u48 48) u96 96),Z1086,Z1086⟩,⟨Z2042,(R Z6856 u104 104),Z2042,Z2042⟩,⟨(R u124 (R u116 Z3112 116) 124),Z7482,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩,(R Z4912 u76 76)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5085 u86 86) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1369,Z6136,Z1369,Z1369⟩,⟨Z2356,(R (R Z7021 u70 70) u104 104),Z2356,Z2356⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7836,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z582,(R (R Z5273 u48 48) u84 84),Z582,Z582⟩,⟨Z1520,Z6532,Z1520,Z1520⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z7153 u104 104),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3661⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z5548 u120 120),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨Z1905,Z6743,Z1905,Z1905⟩,⟨(R (R Z2884 u24 24) u52 52),Z7286,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,(R Z4278 u86 86)⟩,⟨⟨Z1265,(R Z5780 u120 120),Z1265,Z1265⟩,⟨(R u42 Z2140 42),(R Z6886 u70 70),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3163 127),Z7632,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R (R Z4941 u76 76) u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4993 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1298,(R (R Z5857 u48 48) u120 120),Z1298,Z1298⟩,⟨Z2223,(R Z6913 u70 70),Z2223,Z2223⟩,⟨Z3213,Z7677,Z3213,Z3213⟩⟩,⟨⟨(R Z271 u8 8),Z5157,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1406,Z6200,Z1406,Z1406⟩,⟨(R Z2399 u106 106),Z7057,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3451⟩,⟨⟨(R u79 Z658 79),(R (R Z5336 u48 48) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6635 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z7187,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3810⟩,⟨⟨Z917,(R Z5639 u48 48),Z917,Z917⟩,⟨Z1934,Z6777,Z1934,Z1934⟩,⟨(R u124 Z2992 124),Z7352,(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R Z4536 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5024 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1319,Z6027,Z1319,Z1319⟩,⟨(R u124 Z2276 124),(R Z6942 u70 70),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u63 Z3233 63),(R Z7716 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z455,(R (R Z5198 u84 84) u86 86),Z455,Z455⟩,⟨Z1491,Z6328,Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R Z7100 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3510⟩,⟨⟨Z713,(R (R (R Z5370 u86 86) u96 96) u120 120),Z713,Z713⟩,⟨Z1815,Z6683,Z1815,Z1815⟩,⟨Z2766,Z7230,Z2766,Z2766⟩,Z3868⟩,⟨⟨(R Z1044 u23 23),(R (R Z5714 u96 96) u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R Z1975 u70 70) u98 98),Z6828,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R u127 Z3062 127),Z7432,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4634 u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5062 u84 84) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1335,(R Z6096 u70 70),Z1335,Z1335⟩,⟨Z2339,(R Z6990 u70 70),Z2339,Z2339⟩,⟨(R u127 Z3254 127),Z7811,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5244 u84 84) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1508,Z6475,Z1508,Z1508⟩,⟨(R u113 Z2535 113),Z7123,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3618⟩,⟨⟨(R u79 Z743 79),(R (R Z5414 u48 48) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u116 Z1864 116),(R Z6726 u70 70),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7270,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,(R Z4146 u96 96)⟩,⟨⟨Z1096,(R (R Z5751 u96 96) u120 120),Z1096,Z1096⟩,⟨Z2095,(R Z6864 u104 104),Z2095,Z2095⟩,⟨(R u124 Z3116 124),Z7576,(R u124 Z3116 124),(R u124 Z3116 124)⟩,(R (R (R Z4921 u76 76) u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5105,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1376,Z6147,Z1376,Z1376⟩,⟨(R u42 Z2366 42),(R Z7030 u70 70),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3326,Z7848,Z3326,Z3326⟩⟩,⟨⟨Z586,(R (R Z5282 u84 84) u120 120),Z586,Z586⟩,⟨Z1545,Z6579,Z1545,Z1545⟩,⟨(R u113 Z2576 113),Z7158,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3670⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5558,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,Z6749,Z1912,Z1912⟩,⟨(R u49 Z2921 49),Z7298,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4298 u48 48) u86 86)⟩,⟨⟨Z1274,Z5790,Z1274,Z1274⟩,⟨(R u42 Z2146 42),(R Z6892 u70 70),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3175,Z7638,Z3175,Z3175⟩,(R (R (R Z4948 u48 48) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5002 u76 76) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1302,(R Z5865 u48 48),Z1302,Z1302⟩,⟨Z2236,(R Z6920 u70 70),Z2236,Z2236⟩,⟨Z3218,Z7683,Z3218,Z3218⟩⟩,⟨⟨(R (R u72 (R (R Z401 u70 70) u71 71) 72) u104 104),Z5166,(R (R u72 (R (R Z401 u70 70) u71 71) 72) u104 104),(R (R u72 (R (R Z401 u70 70) u71 71) 72) u104 104)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6215,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7066,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3456⟩,⟨⟨Z671,(R Z5346 u86 86),Z671,Z671⟩,⟨Z1770,(R Z6651 u104 104),Z1770,Z1770⟩,⟨(R u113 Z2731 113),(R Z7195 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3817⟩,⟨⟨Z941,(R Z5657 u96 96),Z941,Z941⟩,⟨Z1938,(R Z6786 u104 104),Z1938,Z1938⟩,⟨(R u124 Z3004 124),(R Z7381 u104 104),(R u124 Z3004 124),(R u124 Z3004 124)⟩,(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5030 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1323,(R Z6056 u70 70),Z1323,Z1323⟩,⟨Z2300,(R Z6970 u70 70),Z2300,Z2300⟩,⟨(R u63 Z3237 63),Z7723,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u42 Z472 42),(R (R (R Z5205 u84 84) u86 86) u120 120),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1495 u95 95),Z6408,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2518 49),Z7106,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3524⟩,⟨⟨Z720,(R (R Z5379 u86 86) u120 120),Z720,Z720⟩,⟨(R u34 Z1820 34),Z6695,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2773,Z7234,Z2773,Z2773⟩,Z3879⟩,⟨⟨(R u87 Z1064 87),(R (R Z5722 u96 96) u120 120),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2015,Z6833,Z2015,Z2015⟩,⟨(R u124 Z3101 124),Z7440,(R u124 Z3101 124),(R u124 Z3101 124)⟩,(R Z4694 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5070 u84 84) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1339,Z6104,Z1339,Z1339⟩,⟨Z2343,(R (R Z7009 u70 70) u104 104),Z2343,Z2343⟩,⟨(R u127 Z3260 127),(R Z7822 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5257 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1512,Z6491,Z1512,Z1512⟩,⟨Z2541,Z7140,Z2541,Z2541⟩,Z3633⟩,⟨⟨(R u79 Z753 79),(R Z5528 u48 48),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,Z6732,Z1885,Z1885⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z7274 u104 104),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,(R (R Z4210 u84 84) u96 96)⟩,⟨⟨(R u88 (R u87 Z1162 87) 88),(R Z5758 u120 120),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨(R Z2130 u106 106),Z6870,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3127 63),(R Z7598 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4927 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5134 u48 48),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1389 u95 95),Z6156,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2377,Z7038,Z2377,Z2377⟩,Z3357⟩,⟨⟨Z590,(R (R Z5299 u48 48) u84 84),Z590,Z590⟩,⟨(R (R Z1550 u86 86) u96 96),Z6587,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7165,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3701⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5581 u48 48) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1920,(R Z6757 u104 104),Z1920,Z1920⟩,⟨(R u113 Z2946 113),Z7306,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4388⟩,⟨⟨Z1286,Z5806,Z1286,Z1286⟩,⟨(R u42 (R u34 Z2151 34) 42),(R Z6896 u70 70),(R u42 (R u34 Z2151 34) 42),(R u42 (R u34 Z2151 34) 42)⟩,⟨Z3195,(R Z7653 u104 104),Z3195,Z3195⟩,(R (R Z4968 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5009 u76 76) u96 96) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1306,Z5984,Z1306,Z1306⟩,⟨Z2241,(R Z6927 u70 70),Z2241,Z2241⟩,⟨Z3222,Z7700,Z3222,Z3222⟩⟩,⟨⟨(R u65 Z437 65),(R Z5179 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,Z6231,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7074,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3488⟩,⟨⟨Z691,(R Z5354 u86 86),Z691,Z691⟩,⟨(R Z1789 u33 33),Z6659,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2739 113),Z7201,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3830⟩,⟨⟨Z972,(R Z5669 u120 120),Z972,Z972⟩,⟨(R u34 Z1942 34),Z6807,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u63 Z3037 63),Z7391,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z5043 u48 48) u76 76),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1327,(R (R Z6075 u70 70) u104 104),Z1327,Z1327⟩,⟨Z2319,(R Z6977 u70 70),Z2319,Z2319⟩,⟨(R u63 Z3244 63),(R Z7778 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z5225 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1500,(R Z6424 u104 104),Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R Z7111 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3566⟩,⟨⟨(R u15 Z726 15),(R (R Z5387 u86 86) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1827,Z6712,Z1827,Z1827⟩,⟨Z2779,Z7243,Z2779,Z2779⟩,(R Z4084 u76 76)⟩,⟨⟨Z1082,(R (R Z5729 u96 96) u120 120),Z1082,Z1082⟩,⟨(R (R Z2028 u71 71) u104 104),Z6838,(R (R Z2028 u71 71) u104 104),(R (R Z2028 u71 71) u104 104)⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z7469 u104 104),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩,(R (R Z4905 u76 76) u86 86)⟩⟩,⟨⟨⟨Z149,(R (R Z5077 u86 86) u96 96),Z149,Z149⟩,⟨Z1356,Z6123,Z1356,Z1356⟩,⟨Z2348,(R (R Z7016 u70 70) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3268 63),(R Z7828 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z573,(R (R (R Z5265 u84 84) u96 96) u120 120),Z573,Z573⟩,⟨Z1516,Z6511,Z1516,Z1516⟩,⟨(R u49 (R u34 Z2549 34) 49),Z7147,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3641⟩,⟨⟨(R u15 Z761 15),(R (R Z5538 u48 48) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u33 33),Z6739,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2873,Z7279,Z2873,Z2873⟩,(R Z4260 u86 86)⟩,⟨⟨Z1259,(R Z5775 u48 48),Z1259,Z1259⟩,⟨Z2135,Z6880,Z2135,Z2135⟩,⟨(R u127 Z3152 127),Z7622,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R (R Z4934 u76 76) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5144 u48 48) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1394,Z6167,Z1394,Z1394⟩,⟨Z2384,(R Z7046 u104 104),Z2384,Z2384⟩,Z3378⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5307 u48 48) u84 84) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6603 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z7173,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3735⟩,⟨⟨Z887,(R Z5599 u96 96),Z887,Z887⟩,⟨(R u34 Z1925 34),Z6762,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2955 113),Z7337,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4472 u96 96)⟩,⟨⟨Z1290,(R Z5824 u48 48),Z1290,Z1290⟩,⟨(R u42 Z2155 42),(R Z6901 u70 70),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3199,Z7665,Z3199,Z3199⟩,(R (R Z4976 u76 76) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25601 ok25601)
