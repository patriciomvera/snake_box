import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s35294 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260681) (lf 909835989198389318) (lf 90117)) (node (lf 86441664369572614215221262) (lf 102265520652346) (lf 8560172056890246201400) (lf 86441664369572614215221262)) (node (lf 680003) (lf 136351119769646) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 1004384089891045384) (lf 1876131) (lf 1876131))) (node (node (lf 9740205138888510980100) (lf 3375425) (lf 7305541231908302716936) (lf 9740205138888510980100)) (node (lf 1400875) (lf 138548129792016) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 138553498501216) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 1004418175020449804) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222791) (lf 3228003) (lf 6789068428839538032652) (lf 11745222791)) (node (lf 92487031319406406334308386) (lf 100059853537304) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 63228026183699) (lf 900818886352961588) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980582643) (lf 1004411579561197604) (lf 16980582643) (lf 16980582643))) (node (node (lf 12282159239) (lf 10469269532) (lf 6789167521225479897124) (lf 12282159239)) (node (lf 35737953542169) (lf 7379508363183486566428) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029675162) (lf 123151745450048) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 122606955888682) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335435) (lf 3326229) (lf 945866985240674378) (lf 1335435)) (node (lf 1318945) (lf 1008916280780783688) (lf 1044936275868319800) (lf 1318945)) (node (lf 56630687948871) (lf 109963377180726) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 1004410478170505224) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3293511) (lf 972867688592605192) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 7896134284241535614992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 819749694476828716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630630956) (lf 860278798225293332) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10805715081) (lf 3457393) (lf 8117333081340843999244) (lf 10805715081)) (node (lf 1482805) (lf 927851479636181016) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 981883680853753908) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896951) (lf 105014367191076) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269787) (lf 11544059948) (lf 8560172045895129923620) (lf 1269787)) (node (lf 8254873651) (lf 9150422815860589019164) (lf 8254873651) (lf 8254873651)) (node (lf 12839492374438441861148) (lf 963880277192114248) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974943) (lf 1004423675128807474) (lf 974943) (lf 974943)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 118761349439570) (lf 10000343173)) (node (lf 352291) (lf 981902379597906006) (lf 8560235114981610897478) (lf 352291)) (node (lf 8486466157489772093634) (lf 138550948364346) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577798375) (lf 1044940126038065160) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997286160605194) (lf 3195219) (lf 7231952413996934955016) (lf 9887652997286160605194)) (node (lf 95119165653132) (lf 11677319192) (lf 95119165653132) (lf 95119165653132)) (node (lf 13893198023) (lf 900814489111822380) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 1004411578487455764) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013756563) (lf 3359103) (lf 1044953870201847820) (lf 12013756563)) (node (lf 12148170901) (lf 1117015860944044056) (lf 12148170901) (lf 12148170901)) (node (lf 8191327264458147414166) (lf 1080963973643763766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264484920) (lf 945860936248999974) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12550627467) (lf 13826023502) (lf 828753598149492774) (lf 12550627467)) (node (lf 3959791645) (lf 963856087936303132) (lf 3959791645) (lf 3959791645)) (node (lf 778331) (lf 1008923970718318676) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 118760075100216) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9597689991) (lf 3506479) (lf 14496399455) (lf 9597689991)) (node (lf 1026915284114751620) (lf 1008885487810838544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 138551887888456) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 1004396184787566604) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171471) (lf 3539291) (lf 972886380290555912) (lf 1171471)) (node (lf 11745468561) (lf 900814488306286616) (lf 11745468561) (lf 11745468561)) (node (lf 1646737) (lf 927837185984954414) (lf 1646737) (lf 1646737)) (node (lf 1974505) (lf 105013293449236) (lf 1974505) (lf 1974505))) (node (node (lf 99516339626131) (lf 981891930814890000) (lf 8560117993903508357140) (lf 99516339626131)) (node (lf 101717107957911) (lf 138548935098396) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978131) (lf 8265069188806141919290) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615731) (lf 882810541734133802) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506572181645) (lf 878301994572759086) (lf 972888581595545642) (lf 121506572181645)) (node (lf 11658900736126092673052) (lf 109962706092076) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15101272225) (lf 105014367084580) (lf 15101272225) (lf 15101272225)) (node (lf 17249018097) (lf 1004413780731969604) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 286727) (lf 3244301) (lf 1004418178912763974) (lf 286727)) (node (lf 1564833) (lf 981891933633462330) (lf 891813888537444408) (lf 1564833)) (node (lf 1728707) (lf 12080119860) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 860278797419986952) (lf 1892515) (lf 1892515))) (node (node (lf 900799099506311300) (lf 3522881) (lf 630578721870413832) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 6641611572038928285712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033081278475) (lf 6641611587432091074604) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 990896930777956364) (lf 7181262891) (lf 7181262891))) (node (node (lf 9346855575561) (lf 3211625) (lf 6789140486433576091660) (lf 9346855575561)) (node (lf 100617462112403) (lf 1116992771199516696) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020455122562727954) (lf 1008905279020466228) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980582581) (lf 945860936114782244) (lf 16980582581) (lf 16980582581))) (node (node (lf 13745439023113) (lf 837759151358033948) (lf 8117333094534983532580) (lf 13745439023113)) (node (lf 11511056563710617616408) (lf 9297969746852769595420) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 53332555817045) (lf 1008926169741606976) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067565) (lf 882803389875388466) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 1089541) (lf 3490073) (lf 118760812568650) (lf 1089541)) (node (lf 6509830173) (lf 963883583041880142) (lf 8560181070686570725444) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 123157516910646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 909832137216704520) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3162443) (lf 6789149491433807593480) (lf 11476787339)) (node (lf 59926403964965) (lf 1134986279256752144) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832722117) (lf 8043618180232095678508) (lf 14832722117) (lf 14832722117)) (node (lf 13429788193594314358828) (lf 765693306889125908) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 3422724115) (lf 3252619) (lf 972878683977482252) (lf 3422724115)) (node (lf 3557187621) (lf 981897974504865816) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 8265123228703135580212) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 860285396503117862) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959644179) (lf 12080021539) (lf 8560181053094384680996) (lf 3959644179)) (node (lf 138001260044443) (lf 85767544635420) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218715) (lf 8265105225299742343240) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 105015306715186) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 1044950575089516626) (lf 11074117765)) (node (lf 1400995) (lf 1008926174237950042) (lf 8560280150977884684358) (lf 1400995)) (node (lf 8486466157489704943750) (lf 14362001472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 74774039224328) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 3342675) (lf 972878683709046792) (lf 95118293049483)) (node (lf 11142328850567594852390) (lf 524312) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8781650092016033906830) (lf 981879282807242796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 945860935041040404) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 3539327) (lf 6567779561946705330196) (lf 1220629)) (node (lf 12148056213) (lf 98966515908636) (lf 12148056213) (lf 12148056213)) (node (lf 123709622509769) (lf 9150512902146787754038) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130777) (lf 122610043371558) (lf 16712130777) (lf 16712130777))) (node (node (lf 1286173) (lf 15033983072) (lf 118758396756006) (lf 1286173)) (node (lf 4362510365) (lf 1134992876326518812) (lf 4362510365) (lf 4362510365)) (node (lf 1827035) (lf 1135026961187029076) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 990893079467360312) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 1044957723861254236) (lf 11208351879)) (node (lf 30239724199943) (lf 702640711002193936) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906183) (lf 136353267253326) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803303) (lf 860288693293219852) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301739535) (lf 3293533) (lf 8117477194329896861704) (lf 5301739535)) (node (lf 11678351504) (lf 1135001672419213336) (lf 11678351504) (lf 11678351504)) (node (lf 16175079625) (lf 819754092523339828) (lf 16175079625) (lf 16175079625)) (node (lf 8255332435) (lf 1004393987374891044) (lf 8255332435) (lf 8255332435))) (node (node (lf 98966516703378) (lf 1597464) (lf 8560172037099036901396) (lf 98966516703378)) (node (lf 7010591510958326464662) (lf 774704902110019612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 9298167921729048674362) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 1004411579963850794) (lf 8255332411) (lf 8255332411))) (node (node (lf 990879889489084556) (lf 1008913530592428078) (lf 972878686527619122) (lf 990879889489084556)) (node (lf 516151) (lf 123156845821996) (lf 516151) (lf 516151)) (node (lf 942181) (lf 107764958093380) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 118760410701892) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3440913) (lf 990900776048754758) (lf 1138821)) (node (lf 1564827) (lf 1135009371618508858) (lf 8560199078488010473528) (lf 1564827)) (node (lf 11953940559313576148996) (lf 117659824472116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990851) (lf 860285394489851912) (lf 1990851) (lf 1990851))) (node (node (lf 109960827576452) (lf 3227973) (lf 7305577260705321746440) (lf 109960827576452)) (node (lf 129204361732267) (lf 810727103401459728) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175328519691862294538) (lf 6862999537914772619308) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 1044912086343999500) (lf 16846250155) (lf 16846250155))) (node (node (lf 1224996691971784712) (lf 3195245) (lf 8117306059743079727116) (lf 1224996691971784712)) (node (lf 102816619585683) (lf 113254932676632) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970954113218) (lf 7600959377255090946100) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138555110080692) (lf 118758262431780) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 31338296188949) (lf 927848736091652124) (lf 7231952429390097743908) (lf 31338296188949)) (node (lf 12416630964) (lf 9297978754052024352796) (lf 12416630964) (lf 12416630964)) (node (lf 51133398294557) (lf 1135030259721961536) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050845) (lf 1004411580500721714) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 1004423676739420234) (lf 4630585349)) (node (lf 4362346513) (lf 1117005970372755534) (lf 990910678431400004) (lf 4362346513)) (node (lf 127007486189767) (lf 12482773050) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369543845) (lf 945830694914506760) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3293515) (lf 7305676339897124077576) (lf 7453250302387237781643)) (node (lf 3020201997) (lf 774704900767711256) (lf 3020201997) (lf 3020201997)) (node (lf 1810573) (lf 900814488306450476) (lf 1810573) (lf 1810573)) (node (lf 7584211023) (lf 1004400583371014164) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570256915) (lf 3506553) (lf 7305793435686459179020) (lf 5570256915)) (node (lf 3825639445) (lf 119852807913496) (lf 3825639445) (lf 3825639445)) (node (lf 12618104422856248672278) (lf 9298239976024551850036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 882810541465698342) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 12483584058) (lf 990910676283916324) (lf 6107389979)) (node (lf 1126004372998013082) (lf 1134992876326354972) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103053766813) (lf 1135020364117213262) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 1004410481391730744) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 115455969452114) (lf 13221798021)) (node (lf 10773348927599370608674) (lf 1080987068958376032) (lf 990910679370924114) (lf 10773348927599370608674)) (node (lf 57729259986953) (lf 16643981376) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 1004384090159480844) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293082253) (lf 3408215) (lf 7453367386077380771848) (lf 95118293082253)) (node (lf 11745452199) (lf 14362001432) (lf 11745452199) (lf 11745452199)) (node (lf 1695889) (lf 8265123224305089069100) (lf 1695889) (lf 1695889)) (node (lf 1657386792662171752) (lf 118757188689940) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 46730922074117) (lf 13087408144) (lf 6789167512429386874900) (lf 46730922074117)) (node (lf 65424767508531) (lf 109961632350236) (lf 65424767508531) (lf 65424767508531)) (node (lf 1117015867454570696) (lf 927843783054721082) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17249018041) (lf 1044940128051331110) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129237020685) (lf 16912769148) (lf 8560118005998136262698) (lf 51129237020685)) (node (lf 8389140509) (lf 8855446047466539712540) (lf 8389140509) (lf 8389140509)) (node (lf 1585337444088922204) (lf 9298167937122211463254) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658034785) (lf 1044957721445335096) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 127556167499880) (lf 13356032135)) (node (lf 100617059360903) (lf 100065222246416) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012101) (lf 16643981396) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 1004410478438940684) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5301723143) (lf 3408225) (lf 8560235080896750436360) (lf 5301723143)) (node (lf 16107536528) (lf 927840484519739416) (lf 16107536528) (lf 16107536528)) (node (lf 1728595) (lf 9297978767246163886132) (lf 1728595) (lf 1728595)) (node (lf 2056435) (lf 1004400584444756004) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 113262784528408) (lf 972888580119150612) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9150359765465805717532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 1117002666804314176) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 118760074985514) (lf 16980599027) (lf 16980599027))) (node (node (lf 270351) (lf 878304194132918326) (lf 8560172053591711318066) (lf 270351)) (node (lf 1564847) (lf 98967723868206) (lf 1564847) (lf 1564847)) (node (lf 843811) (lf 122610311200831) (lf 843811) (lf 843811)) (node (lf 3227907) (lf 990899676537126980) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 1044957722384859206) (lf 1138823)) (node (lf 1826967) (lf 927851487487967304) (lf 990910677626093624) (lf 1826967)) (node (lf 15369543813) (lf 136351522422836) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 828737104602660872) (lf 1876069) (lf 1876069))) (node (node (lf 5033271307) (lf 3162439) (lf 6272631650169745866760) (lf 5033271307)) (node (lf 6862972516324592599178) (lf 79170474868752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197963) (lf 810742496564248620) (lf 13893197963) (lf 13893197963)) (node (lf 62129722712109) (lf 122604942622732) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9731940489) (lf 3342701) (lf 6789167508031340363788) (lf 9731940489)) (node (lf 8929061901273753084066) (lf 123151745286168) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8929206034056095482002) (lf 927840484922605620) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 1004423674189283364) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345598996) (lf 981891931620196380) (lf 8560118002699601379364) (lf 10330428900450345598996)) (node (lf 16644513974) (lf 837755298235498524) (lf 16644513974) (lf 16644513974)) (node (lf 68725987057693) (lf 7896134315027861192776) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 118759201955890) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 111063493083210) (lf 2483200005)) (node (lf 15100813469) (lf 123158389325908) (lf 1044942872938086468) (lf 15100813469)) (node (lf 127008023109831) (lf 117660227125306) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 122610043125768) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 3457359) (lf 7231925392399170682888) (lf 24740957921293)) (node (lf 11611234469) (lf 1008892084880637976) (lf 11611234469) (lf 11611234469)) (node (lf 61028197556295) (lf 1080958476085624876) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 882786897200971796) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 3391869) (lf 972886380558991372) (lf 12013707411)) (node (lf 101716973740181) (lf 1008923970718318616) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 9297996782744185028662) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295481) (lf 1004411579695415334) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550643867) (lf 548928) (lf 990882085223497764) (lf 12550643867)) (node (lf 8389140539) (lf 927827290783072284) (lf 8389140539) (lf 8389140539)) (node (lf 16980353181) (lf 9298140911126400680014) (lf 16980353181) (lf 16980353181)) (node (lf 2023663) (lf 909828286174543928) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 122610312216668) (lf 2617319431)) (node (lf 99517413499013) (lf 702640708586242064) (lf 1044956074325377116) (lf 99517413499013)) (node (lf 1477237857281671176) (lf 117661166649416) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 66528037642341) (lf 860278797688422412) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10537246853) (lf 3539287) (lf 8560172030501967134728) (lf 10537246853)) (node (lf 16040452263) (lf 16643981336) (lf 16040452263) (lf 16040452263)) (node (lf 16175079631) (lf 6715425586424339398702) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 1004423673115541524) (lf 16175194345) (lf 16175194345))) (node (node (lf 83418980732527781374738436) (lf 900827137522073616) (lf 7305739396888977145876) (lf 83418980732527781374738436)) (node (lf 93694038668630720082395158) (lf 119857237147676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1117015867454570696) (lf 1080966172667019322) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141303956054201) (lf 122606687453222) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 86322065875085) (lf 1008900885470511148) (lf 8560172049193664806954) (lf 86322065875085)) (node (lf 8388976669) (lf 98967589650476) (lf 8388976669) (lf 8388976669)) (node (lf 1585337444088922144) (lf 9150666047623862812768) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657838145) (lf 891820484734795844) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 40133315338247) (lf 3277113) (lf 6051162634893771505672) (lf 40133315338247)) (node (lf 1035927981531652258) (lf 9664364560) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595131529) (lf 123159932829786) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 909832137485139980) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11745239183) (lf 3514795) (lf 8560280116893024223240) (lf 11745239183)) (node (lf 32439284424723) (lf 1008905279020367896) (lf 32439284424723) (lf 32439284424723)) (node (lf 63228026200147) (lf 837768492375031860) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 882795693293994020) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175955) (lf 119859854393368) (lf 118757188796436) (lf 3691175955)) (node (lf 66524279136309) (lf 7600842270470639566876) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855771) (lf 1117005965339246656) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 1004423674591936554) (lf 16846315739) (lf 16846315739))) (node (node (lf 516123) (lf 981891933365026870) (lf 7453367412465659838520) (lf 516123)) (node (lf 1597507) (lf 109962840309806) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 630578720997998600) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 1044957722250641476) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 909835982755938374) (lf 155653)) (node (lf 1319067) (lf 900827140340645946) (lf 882806689282687032) (lf 1319067)) (node (lf 1614019) (lf 138550143057966) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 860277697908342792) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143286557491204) (lf 3440961) (lf 972854494452875272) (lf 9740205143286557491204)) (node (lf 58827831894059) (lf 6641602564839673528336) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560262138234951729288) (lf 136355548954736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8255283307) (lf 118760074739724) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892968591) (lf 3309923) (lf 972858892767887372) (lf 13892968591)) (node (lf 92487031301390908245950482) (lf 927841584031383576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020456222141603906) (lf 927840484519837748) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712097973) (lf 909832139095752740) (lf 16712097973) (lf 16712097973))) (node (node (lf 14429642887) (lf 10940022812) (lf 7231889378995314442276) (lf 14429642887)) (node (lf 66524816023605) (lf 810733700471226396) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029609626) (lf 131948912214080) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 860288695843356722) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597579) (lf 3375385) (lf 945866978798223434) (lf 1597579)) (node (lf 2214830105) (lf 1080973874818842696) (lf 7453376426261984362564) (lf 2214830105)) (node (lf 47834057990151) (lf 113261912113206) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693605) (lf 891817738707189768) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403029131) (lf 3342663) (lf 8117306057544056471560) (lf 10403029131)) (node (lf 1417261) (lf 8043708236831480463376) (lf 1417261) (lf 1417261)) (node (lf 1663173) (lf 7379517379178834346028) (lf 1663173) (lf 1663173)) (node (lf 13429734148749317144620) (lf 747678908379611156) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1187977) (lf 3482023) (lf 765688909715030028) (lf 1187977)) (node (lf 3825639475) (lf 109956800512024) (lf 3825639475) (lf 3825639475)) (node (lf 12544200348022960848916) (lf 1008905279020630068) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986667575) (lf 90167202013220) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378251) (lf 13087637548) (lf 882795694166409252) (lf 1946378251)) (node (lf 102816351084699) (lf 9297996768450533867548) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492372788973043740) (lf 981894675970031688) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 909407) (lf 1044940128856637490) (lf 909407) (lf 909407)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 122610043732050) (lf 11074084997)) (node (lf 417827) (lf 1008923977362178134) (lf 990910678565617734) (lf 417827)) (node (lf 7896134315035445444742) (lf 13422362688) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257863) (lf 1044909887320743944) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887652997285959254020) (lf 3227987) (lf 7305739390291907379208) (lf 9887652997285959254020)) (node (lf 1433647) (lf 12080021528) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 8265042159511796252716) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 909832138022010900) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 3383707) (lf 118756651925516) (lf 14161240211)) (node (lf 101716973625493) (lf 1135030259721961496) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 1116992771199598646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259417144) (lf 1004418176765280294) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698111115) (lf 1597524) (lf 7453367402570055188518) (lf 14698111115)) (node (lf 8389091373) (lf 981870486714220572) (lf 8389091373) (lf 8389091373)) (node (lf 778327) (lf 1135024762163740756) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 118759604609080) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10134560903) (lf 3522863) (lf 14967046252) (lf 10134560903)) (node (lf 1026919682161262724) (lf 85771570872336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270279) (lf 13825114190) (lf 14564270279) (lf 14564270279)) (node (lf 13282196222757368004680) (lf 860285394758287372) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1140973579) (lf 3178845) (lf 8117459179931387346952) (lf 1140973579)) (node (lf 16174669997) (lf 927836086473162776) (lf 16174669997) (lf 16174669997)) (node (lf 1974497) (lf 95663149285422) (lf 1974497) (lf 1974497)) (node (lf 2105585) (lf 81371108990996) (lf 2105585) (lf 2105585))) (node (node (lf 99516339626117) (lf 1008913528579162128) (lf 828743702544842772) (lf 99516339626117)) (node (lf 135802102669491) (lf 6641602571436743295004) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278171) (lf 9298086856935755857978) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615707) (lf 882798991828877354) (lf 8389615707) (lf 8389615707))) (node (node (lf 720662262378037388) (lf 107214061338670) (lf 118758665191466) (lf 720662262378037388)) (node (lf 1564735) (lf 113261241024556) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191840) (lf 122606687084582) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249018081) (lf 945863686705791044) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 118760544133190) (lf 155659)) (node (lf 1826977) (lf 1008913531397734458) (lf 7748542339243313807416) (lf 1826977)) (node (lf 1613893) (lf 109963242962996) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 747672311309844488) (lf 1990891) (lf 1990891))) (node (node (lf 900799099506311300) (lf 3547567) (lf 6051198663690790535176) (lf 900799099506311300)) (node (lf 90068884532266470469812234) (lf 6715425569931664982032) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12175328519692063694914) (lf 6715398563727063498796) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 990868890211549196) (lf 16040943819) (lf 16040943819))) (node (node (lf 18143082815497) (lf 3309929) (lf 7231862344203410636812) (lf 18143082815497)) (node (lf 133602945179827) (lf 102258876825624) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438020456222074355730) (lf 1080962874132135988) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16711983285) (lf 945846088077295652) (lf 16711983285) (lf 16711983285))) (node (node (lf 31337759301653) (lf 878304192388087836) (lf 765702103854563364) (lf 31337759301653)) (node (lf 11511308769138242404404) (lf 6863008536317934354460) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 68725987057755) (lf 1135026961187029056) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389501021) (lf 1004410480989077554) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 872488965) (lf 3522841) (lf 122610043666506) (lf 872488965)) (node (lf 2214797329) (lf 981897981551394894) (lf 891820485607211076) (lf 2214797329)) (node (lf 98531217821732469624815622) (lf 131953610063926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 909801897895477256) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 3195211) (lf 972868788104249352) (lf 11476885643)) (node (lf 3020251149) (lf 8265123208911926280208) (lf 3020251149) (lf 3020251149)) (node (lf 14832722061) (lf 8264979109117012951084) (lf 14832722061) (lf 14832722061)) (node (lf 1957999) (lf 1004396185324437524) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3375481) (lf 8117396131735627300876) (lf 5570207763)) (node (lf 3557187605) (lf 1008919572671741976) (lf 3557187605) (lf 3557187605)) (node (lf 65426781003847) (lf 9298140896832749518900) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 1004400584578973734) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107127827) (lf 12080144436) (lf 891802893421166628) (lf 6107127827)) (node (lf 855786745484361882) (lf 1008892084880932892) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890977949) (lf 8265123239698251857992) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 122607492759602) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 1044950569250971730) (lf 13221601413)) (node (lf 1466531) (lf 1008926176385433690) (lf 1044943972449714246) (lf 1466531)) (node (lf 1646665) (lf 14630469696) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 122604674187272) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537246859) (lf 3391829) (lf 8117396129536604045320) (lf 10537246859)) (node (lf 11142328850567594852366) (lf 13422362648) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1695945) (lf 1008900880974118956) (lf 1695945) (lf 1695945)) (node (lf 1974385) (lf 945837291984273428) (lf 1974385) (lf 1974385))) (node (node (lf 46730922074131) (lf 119859854393379) (lf 6789140490831622602772) (lf 46730922074131)) (node (lf 828761849185206420) (lf 100066027552796) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136904298930391) (lf 1116992771199762486) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130745) (lf 990896932522786854) (lf 16712130745) (lf 16712130745))) (node (node (lf 1946378261) (lf 16107724912) (lf 7231952432688632627242) (lf 1946378261)) (node (lf 8389140533) (lf 8265105201110486532124) (lf 8389140533) (lf 8389140533)) (node (lf 1827031) (lf 1135030259721961556) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 1004423675531460664) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 120959097733212) (lf 13355835527)) (node (lf 56628540203047) (lf 702640712344371216) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502125705) (lf 138552290541646) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835915977) (lf 1004403881369075724) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3154239499) (lf 3342685) (lf 8560199052099731406856) (lf 3154239499)) (node (lf 16107552940) (lf 819754091852234776) (lf 16107552940) (lf 16107552940)) (node (lf 16174882961) (lf 819754093865517108) (lf 16174882961) (lf 16174882961)) (node (lf 8255332403) (lf 860280998322323492) (lf 8255332403) (lf 8255332403))) (node (node (lf 98966046916740) (lf 107214597963800) (lf 972886381095862292) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 7379472334386467536924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 9298239979323086733370) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266907) (lf 909832139498405930) (lf 8255266907) (lf 8255266907))) (node (node (lf 990878240020267148) (lf 1116999921649516590) (lf 8560118010396182773810) (lf 990878240020267148)) (node (lf 516143) (lf 131952938975276) (lf 516143) (lf 516143)) (node (lf 876647) (lf 122608834625599) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 118760409915460) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 1004423676470984774) (lf 1204357)) (node (lf 1826971) (lf 5637668899) (lf 972892980581646392) (lf 1826971)) (node (lf 97926681115941660810297348) (lf 119858847760436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 801715506838388744) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3260741) (lf 7748299118475156291592) (lf 1138699)) (node (lf 102815948431499) (lf 9297969740255699828752) (lf 102815948431499) (lf 102815948431499)) (node (lf 99740291233317385788735498) (lf 810742495222071340) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 1044957718492545036) (lf 15772246187) (lf 15772246187))) (node (node (lf 1224996691971768328) (lf 3244397) (lf 8560027917512914272268) (lf 1224996691971768328)) (node (lf 133602945163411) (lf 5637668888) (lf 133602945163411) (lf 133602945163411)) (node (lf 981902380672499858) (lf 8265042163909842763828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136355684057268) (lf 122610043355172) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 31337759285257) (lf 85767544397852) (lf 7305739405685070168100) (lf 31337759285257)) (node (lf 136351858475188) (lf 837755296893321244) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725718605853) (lf 1117024657037197376) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468946140) (lf 909832140035276850) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 1044946177043005514) (lf 1409392645)) (node (lf 6509830161) (lf 117660831105108) (lf 1044953873959944260) (lf 6509830161)) (node (lf 127008023060679) (lf 109963645616186) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1004418174752014344) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3342667) (lf 8560054936911655288840) (lf 1155085)) (node (lf 7315234853) (lf 810733698323546136) (lf 7315234853) (lf 7315234853)) (node (lf 14832672909) (lf 94563637657644) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 860288693830090772) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570453523) (lf 3539321) (lf 972885281047347212) (lf 5570453523)) (node (lf 31339638464533) (lf 123151745450008) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248573974) (lf 837769590544482358) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781943) (lf 882796792805621798) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957988797898440714) (lf 13087752250) (lf 1044953871812460580) (lf 85232590957988797898440714)) (node (lf 4362559541) (lf 7600959364060951412764) (lf 4362559541) (lf 4362559541)) (node (lf 16980386013) (lf 8043744299713359953998) (lf 16980386013) (lf 16980386013)) (node (lf 2056431) (lf 891813887665029176) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7231862348606289805445) (lf 3162411) (lf 122609640243282) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 1117015865977405536) (lf 1044953874899468370) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 16912449600) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 860277698176778252) (lf 1908841) (lf 1908841))) (node (node (lf 10537279629) (lf 3424599) (lf 7748515291257270468616) (lf 10537279629)) (node (lf 11745452175) (lf 14630469656) (lf 11745452175) (lf 11745452175)) (node (lf 15101190345) (lf 9298140892434703007788) (lf 15101190345) (lf 15101190345)) (node (lf 1657395039200723052) (lf 122610043224084) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 46732801155093) (lf 878297594512916496) (lf 972870987932844052) (lf 46732801155093)) (node (lf 31339772698647) (lf 113260167282716) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687688) (lf 102260219052090) (lf 123159866687688) (lf 123159866687688)) (node (lf 16712016089) (lf 1044926379995160614) (lf 16712016089) (lf 16712016089))) (node (node (lf 6241361941) (lf 16913031292) (lf 828755797172748330) (lf 6241361941)) (node (lf 3557138461) (lf 9298167905236374257692) (lf 3557138461) (lf 3557138461)) (node (lf 1585320401457348640) (lf 8855446081551400173658) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658034753) (lf 105015709368376) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 127550597431391) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 102264245534736) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 16912449620) (lf 13490495625) (lf 13490495625)) (node (lf 9150666052579048063176) (lf 891817738975625228) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301985295) (lf 3440993) (lf 990910674404868104) (lf 5301985295)) (node (lf 1466419) (lf 98961684070424) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 837768491032854580) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990867) (lf 860288694903832612) (lf 1990867) (lf 1990867))) (node (node (lf 1677910035) (lf 5637431320) (lf 972892978165727252) (lf 1677910035)) (node (lf 1515577) (lf 9297933718055750565916) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 1135017065582231616) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 122610043404330) (lf 16980599019) (lf 16980599019))) (node (node (lf 778273) (lf 900827140072210486) (lf 8560181060790966075442) (lf 778273)) (node (lf 4362543137) (lf 100067235512366) (lf 4362543137) (lf 4362543137)) (node (lf 942187) (lf 127558314950719) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 1004423676336767044) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 108864469827654) (lf 1204359)) (node (lf 1564815) (lf 109962102210632) (lf 1044953873154637880) (lf 1564815)) (node (lf 1026930679425286276) (lf 138550545711156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 1004403881100640264) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885902347) (lf 3211591) (lf 6789140484234552836104) (lf 2885902347)) (node (lf 8633913991695816810658) (lf 1008885487811166224) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15772377291) (lf 7896017206044386557996) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930661) (lf 860277698713649172) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940489) (lf 3285391) (lf 7231889365801174908940) (lf 9731940489)) (node (lf 8929043885775664726162) (lf 131948912050200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51132995625029) (lf 7896134304032744914996) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 1044940127917113380) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428896601853558792) (lf 1008913529384468508) (lf 828752498637864996) (lf 10330428896601853558792)) (node (lf 16644513972) (lf 8043618171436002656284) (lf 16644513972) (lf 16644513972)) (node (lf 68725718556701) (lf 8043708267617806041160) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 122610043469874) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 111057922941002) (lf 4630683653)) (node (lf 123156108116112) (lf 131954482479188) (lf 972888583474593862) (lf 123156108116112)) (node (lf 118211393151111) (lf 123157785346106) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 990896930509520904) (lf 7047274535) (lf 7047274535))) (node (node (lf 80999653353768227677749252) (lf 3490127) (lf 7305712368694143107080) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 1116978477548142616) (lf 11611234445) (lf 11611234445)) (node (lf 43435743043599) (lf 1116987273641459756) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 1004410478975811604) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161191059) (lf 3416479) (lf 8560181039900245147660) (lf 14161191059)) (node (lf 12416622771) (lf 1080981565829988376) (lf 12416622771) (lf 12416622771)) (node (lf 119311441649815) (lf 927841584031465526) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621024313) (lf 909832139229970470) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14698127515) (lf 1597504) (lf 1044925280752042020) (lf 14698127515)) (node (lf 3959857197) (lf 8043708243428550230044) (lf 3959857197) (lf 3959857197)) (node (lf 1135030266232520860) (lf 9150593980134220103758) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023647) (lf 945860937456959544) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 127557845188703) (lf 4764803079)) (node (lf 125906229502117) (lf 9663873040) (lf 127557845221480) (lf 125906229502117)) (node (lf 13490512069) (lf 123158724870216) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 747674510333100044) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11610988677) (lf 3359067) (lf 882780301003620360) (lf 11610988677)) (node (lf 16040452239) (lf 16912449560) (lf 16040452239) (lf 16040452239)) (node (lf 16174932113) (lf 6863008546213539004462) (lf 16174932113) (lf 16174932113)) (node (lf 16175194345) (lf 1044940126843371540) (lf 16175194345) (lf 16175194345))) (node (node (lf 83418980840614172431630340) (lf 927848735286345744) (lf 7453313349478921994260) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 123155772080156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354476007624) (lf 1116994970222854202) (lf 136354476007624) (lf 136354476007624)) (node (lf 136904835801273) (lf 860285396771553322) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506572230805) (lf 1008913530458210348) (lf 882798992701292586) (lf 121506572230805)) (node (lf 11658630516849915559964) (lf 100067101294636) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15101305049) (lf 9298276037806919712880) (lf 15101305049) (lf 15101305049)) (node (lf 17249050873) (lf 1004411581708681284) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13745036271621) (lf 3178813) (lf 6272523563778688778248) (lf 13745036271621)) (node (lf 1035923583015338118) (lf 123154966773776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 136354072559706) (lf 15638143177) (lf 15638143177)) (node (lf 1117024664621465800) (lf 909804096918732812) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13892722831) (lf 3539297) (lf 990866692060708872) (lf 13892722831)) (node (lf 63225878470707) (lf 1116991671687872536) (lf 63225878470707) (lf 63225878470707)) (node (lf 63228026216531) (lf 7896044232040197341236) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 1004410480049553444) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 123158389325848) (lf 8560280123490093989908) (lf 5838921751)) (node (lf 35737953558553) (lf 6715425576528734748700) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407790235) (lf 1135020364117164096) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 1044940128319766570) (lf 16846315707) (lf 16846315707))) (node (node (lf 188431) (lf 1008913531129298998) (lf 7748515317645549535288) (lf 188431)) (node (lf 565315) (lf 113261375242286) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1004379691844468744) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 107764958199876) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 1004413780866187334) (lf 90119)) (node (lf 1319063) (lf 107214866645050) (lf 972886383511781432) (lf 1319063)) (node (lf 1630403) (lf 100067638165556) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 738665112055087112) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499207) (lf 3473729) (lf 8117197971152999383048) (lf 110510650499207)) (node (lf 90067113590792198824411146) (lf 774698305040252944) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 138554572243056) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 118756651819020) (lf 7315742795) (lf 7315742795))) (node (node (lf 7600842263877932630150) (lf 3342691) (lf 666609717912698892) (lf 7600842263877932630150)) (node (lf 92487031319405306755432466) (lf 100061195714584) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102157552558725185994768402) (lf 98961684168756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980533429) (lf 909817291058266148) (lf 16980533429) (lf 16980533429))) (node (node (lf 14429905047) (lf 10469531676) (lf 7305676355290286866468) (lf 14429905047)) (node (lf 66524279119897) (lf 8043591149838238384156) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 136347495596096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 1004403883919212594) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3424537) (lf 1004418179181199434) (lf 1335443)) (node (lf 2214830097) (lf 1117002671837872200) (lf 972886384317087812) (lf 2214830097)) (node (lf 98531217821735768226848834) (lf 12214501430) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 891787499385962504) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3375433) (lf 8560027915313891016712) (lf 11476770955)) (node (lf 3020251173) (lf 8265069165716397735952) (lf 3020251173) (lf 3020251173)) (node (lf 1810635) (lf 837764092986343468) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314407980) (lf 1004393986301149204) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1319057) (lf 3506545) (lf 7231952416195958210572) (lf 1319057)) (node (lf 31339638579237) (lf 113255335444504) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531274456545771540) (lf 1135006070466052148) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16712130803) (lf 122606553235492) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 11678277678) (lf 972886382169604132) (lf 3959660571)) (node (lf 138001260109995) (lf 900805692213428252) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492374438441811996) (lf 1008916274136907848) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138689183988937637950) (lf 1044932977064927282) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 990907373118521426) (lf 13221568645)) (node (lf 1351843) (lf 1080981571400237142) (lf 1044953874094161990) (lf 1351843)) (node (lf 8486430125394151096454) (lf 13825065024) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 1044957718224109576) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652997286160605188) (lf 3277139) (lf 7453313342881852227592) (lf 9887652997286160605188)) (node (lf 25841409253391) (lf 12214255640) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040714439) (lf 9298059827641410191404) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 909808494965243924) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161436819) (lf 3441023) (lf 990868891083964428) (lf 14161436819)) (node (lf 12416622757) (lf 94568469331996) (lf 12416622757) (lf 12416622757)) (node (lf 9076798002144061472918) (lf 1135007169977516086) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693423836756508728) (lf 118760074952742) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 14698373275) (lf 14362894422) (lf 972885282792177702) (lf 14698373275)) (node (lf 8389091357) (lf 1008892084881096732) (lf 8389091357) (lf 8389091357)) (node (lf 778319) (lf 1008926169741606996) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 122610043519032) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 1044956072647655516) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 6641530507245635469328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012103) (lf 123159127523406) (lf 15638012103) (lf 15638012103)) (node (lf 13282196226605860044872) (lf 801717705861644300) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1140973575) (lf 3244381) (lf 891787500258377736) (lf 1140973575)) (node (lf 16174669969) (lf 1008900880973791256) (lf 16174669969) (lf 16174669969)) (node (lf 1843345) (lf 9298086850338686091310) (lf 1843345) (lf 1843345)) (node (lf 1990771) (lf 122605479493652) (lf 1990771) (lf 1990771))) (node (node (lf 810733704834072708) (lf 1080971122617221136) (lf 7305793440084505690132) (lf 810733704834072708)) (node (lf 101717107859607) (lf 6715389547731715719196) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 1008908577555513402) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 1004410480452206634) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117288054694580748428) (lf 963877534318641198) (lf 990885383758381098) (lf 8117288054694580748428)) (node (lf 532543) (lf 11543412780) (lf 532543) (lf 532543)) (node (lf 843877) (lf 105014501302310) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 945863680263340100) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 122610043633734) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 1080971125435793466) (lf 972888582535069752) (lf 1269911)) (node (lf 11953940565910847266882) (lf 113261777895476) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925315) (lf 1004393985495842824) (lf 1925315) (lf 1925315))) (node (node (lf 109960357789828) (lf 3178821) (lf 6789068426640514777096) (lf 109960357789828)) (node (lf 102816082665643) (lf 6862999522521609830416) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175256455500754599946) (lf 783720897457799212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 1004423672578670604) (lf 16040943787) (lf 16040943787))) (node (node (lf 1224988445433233416) (lf 3342697) (lf 7305649320498383061004) (lf 1224988445433233416)) (node (lf 102816485367955) (lf 1135009369000722456) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410953375891) (lf 1116991671687970868) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980418741) (lf 1004418176631062564) (lf 16980418741) (lf 16980418741))) (node (node (lf 31337759301641) (lf 89620667170844) (lf 6789203550022498926628) (lf 31337759301641)) (node (lf 11511308765289750364184) (lf 819740898383806492) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332555816989) (lf 1080987063388209216) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 891817741525762098) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 1409359877) (lf 3277083) (lf 990902981514461258) (lf 1409359877)) (node (lf 4362346521) (lf 1008919579315667022) (lf 972888583340376132) (lf 4362346521)) (node (lf 98531217821735768159698950) (lf 136351656640566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876165) (lf 1004413776705437704) (lf 1876165) (lf 1876165))) (node (node (lf 13624369291) (lf 3244363) (lf 6789167505832317108232) (lf 13624369291)) (node (lf 7315234859) (lf 9298140877041540218896) (lf 7315234859) (lf 7315234859)) (node (lf 1810629) (lf 9150422824656682041388) (lf 1810629) (lf 1810629)) (node (lf 7584211051) (lf 860285395295158292) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422740499) (lf 3424633) (lf 8560117989505461846028) (lf 3422740499)) (node (lf 29140480991253) (lf 1117005965339246616) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 8855446060660679245876) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 860288695038050342) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959644171) (lf 13087703092) (lf 972888581192892452) (lf 3959644171)) (node (lf 1126004372998078634) (lf 1080949679992602652) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353243) (lf 981897974504915022) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 882810542673657912) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 1044957723190165586) (lf 11074183301)) (node (lf 1351717) (lf 1080983770423492698) (lf 990910678834053194) (lf 1351717)) (node (lf 57729259987013) (lf 15033172032) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 860268902083624972) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988683) (lf 3424597) (lf 8560117987306438590472) (lf 11610988683)) (node (lf 11142328850567594819598) (lf 13825064984) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843407) (lf 1135001672419541036) (lf 1843407) (lf 1843407)) (node (lf 62129856946281) (lf 1004418175557320724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004497941) (lf 136352529055779) (lf 972867689397911572) (lf 29139004497941)) (node (lf 1499191) (lf 102265050841116) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 1135007169977679926) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249018089) (lf 990883183862710310) (lf 17249018089) (lf 17249018089))) (node (node (lf 2214830101) (lf 16644333688) (lf 7305739408983605051434) (lf 2214830101)) (node (lf 4362444829) (lf 8265123215508996046876) (lf 4362444829) (lf 4362444829)) (node (lf 1827023) (lf 1135039055815114836) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 1044940129259290680) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208417415) (lf 3309875) (lf 120953527591004) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 94567664025616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595147913) (lf 15033172052) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 882810539720867852) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301723147) (lf 3318163) (lf 972892977360420872) (lf 5301723147)) (node (lf 131953073684624) (lf 837768490630152216) (lf 131953073684624) (lf 131953073684624)) (node (lf 16175079569) (lf 8264961099116549947444) (lf 16175079569) (lf 16175079569)) (node (lf 7718199347) (lf 1004396186398179364) (lf 7718199347) (lf 7718199347))) (node (node (lf 810733704834072708) (lf 107214866432024) (lf 8117459186528457113620) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 774704903452196892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825607806998102042) (lf 927851479636181056) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255266875) (lf 909820589593149482) (lf 8255266875) (lf 8255266875))) (node (node (lf 990879889489035404) (lf 981883680853491747) (lf 7305793456577180106802) (lf 990879889489035404)) (node (lf 1564859) (lf 136350985551916) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 14967046207) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 122610043617348) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 1044943978019749958) (lf 1335429)) (node (lf 1237135) (lf 5637693504) (lf 8117513249515194957880) (lf 1237135)) (node (lf 11953940565910645915652) (lf 123157382692916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1597603) (lf 1004400582565707784) (lf 1597603) (lf 1597603))) (node (node (lf 1812045835) (lf 3293509) (lf 972858892499451912) (lf 1812045835)) (node (lf 129205167038635) (lf 837748699823554576) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698537163) (lf 7379508371979579588652) (lf 14698537163) (lf 14698537163)) (node (lf 1126030764498567338) (lf 105012756578316) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9731956877) (lf 3260781) (lf 738667311950757900) (lf 9731956877)) (node (lf 133603213598867) (lf 117653516058648) (lf 133603213598867) (lf 133603213598867)) (node (lf 1089988771729391762) (lf 8855337974269622157364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138554707312820) (lf 990896932388569124) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 84626873552489231146975240) (lf 85767544659996) (lf 972878685588095012) (lf 84626873552489231146975240)) (node (lf 136351858475188) (lf 7379535384781250838556) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725987057749) (lf 1135039055815114816) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 1004418177570586674) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 1044946171204460618) (lf 2483134469)) (node (lf 6510092321) (lf 119852807913507) (lf 118760410021956) (lf 6510092321)) (node (lf 118210990497927) (lf 113262180548666) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 118760074706952) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559947) (lf 3359055) (lf 765686710691774472) (lf 15944059559947)) (node (lf 59926403915789) (lf 837755296490422296) (lf 59926403915789) (lf 59926403915789)) (node (lf 120959836651660) (lf 981879282807078956) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449731119) (lf 1004403881905946644) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 3187075) (lf 8560172032700990390284) (lf 10134659219)) (node (lf 3557072917) (lf 138546787287064) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748167) (lf 837769591886659638) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 1004410480183771174) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 524323) (lf 118758262538276) (lf 10537361555)) (node (lf 4362559533) (lf 8265042150715703230492) (lf 4362559533) (lf 4362559533)) (node (lf 15101304989) (lf 8265105228598277226574) (lf 15101304989) (lf 15101304989)) (node (lf 2056415) (lf 1004411580903374904) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1105927) (lf 3244331) (lf 120960776134748) (lf 1105927)) (node (lf 10773348927598900822020) (lf 1117024662070427760) (lf 118761349546066) (lf 10773348927598900822020)) (node (lf 1477220814650114056) (lf 113263120072776) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 66528037642343) (lf 738667311078342668) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11611021453) (lf 3473751) (lf 972885280778911752) (lf 11611021453)) (node (lf 16040452267) (lf 15033171992) (lf 16040452267) (lf 16040452267)) (node (lf 16174932169) (lf 9150593961442522431532) (lf 16174932169) (lf 16174932169)) (node (lf 1657395039200723048) (lf 990896931314827284) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 46732801187861) (lf 878301992559493136) (lf 972875385979420692) (lf 46732801187861)) (node (lf 30239992635415) (lf 10469670940) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007638) (lf 981886979388473402) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712016057) (lf 105014501408806) (lf 16712016057) (lf 16712016057))) (node (node (lf 6241361933) (lf 810742495423397932) (lf 7305793452179133595690) (lf 6241361933)) (node (lf 8389042221) (lf 9298239962830412316700) (lf 8389042221) (lf 8389042221)) (node (lf 12987084341976450695200) (lf 9150593986731289870426) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 122607895412792) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1122313) (lf 3473719) (lf 127558314983528) (lf 1122313)) (node (lf 127005875298439) (lf 9664200720) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906181) (lf 123159664394326) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621465828) (lf 891789698409218060) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731956875) (lf 3473761) (lf 1044953869933412360) (lf 9731956875)) (node (lf 32439284441139) (lf 963869282075574296) (lf 32439284441139) (lf 32439284441139)) (node (lf 63227757764691) (lf 7379535397975390371892) (lf 63227757764691) (lf 63227757764691)) (node (lf 1990835) (lf 1004403882979688484) (lf 1990835) (lf 1990835))) (node (node (lf 3691192343) (lf 117658683621400) (lf 990910675210174484) (lf 3691192343)) (node (lf 35737953558581) (lf 6641611578635998052380) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855819) (lf 1008919572671742016) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 990896932791222314) (lf 16980599003) (lf 16980599003))) (node (node (lf 221207) (lf 927848737836482614) (lf 1044953872751984690) (lf 221207)) (node (lf 8657575993) (lf 102266258800686) (lf 8657575993) (lf 8657575993)) (node (lf 942115) (lf 127556167467103) (lf 942115) (lf 942115)) (node (lf 3293443) (lf 1044942878508122180) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 108858899685446) (lf 1597575)) (node (lf 1826959) (lf 981894683016511560) (lf 118759604715576) (lf 1826959)) (node (lf 1630279) (lf 102266795671606) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 882810539452432392) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033385995) (lf 3227975) (lf 7231862342004387381256) (lf 5033385995)) (node (lf 8633859947400709554314) (lf 1134986279256588304) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 8264952087519248678956) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 738671709124853780) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10805715085) (lf 3375473) (lf 7305676342096147333132) (lf 10805715085)) (node (lf 8929061900174174208146) (lf 136347495432216) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995624981) (lf 8265069185507607035956) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1044925280483532836) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598984) (lf 1116999920441557020) (lf 7305793448880598712356) (lf 10330428900450345598984)) (node (lf 1531963) (lf 8264979100320919928860) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 8265069196502723313736) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007727) (lf 990896933328093234) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 122609103372362) (lf 4630814725)) (node (lf 303139) (lf 136352529055828) (lf 8560199086184591867974) (lf 303139)) (node (lf 127007486173319) (lf 131953878499386) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 990866691188293640) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887580933094851559428) (lf 3539279) (lf 972875385174114312) (lf 9887580933094851559428)) (node (lf 95119232770189) (lf 1134992876326060056) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920488879339945998) (lf 1135001672419377196) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194287) (lf 891817739512496148) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 3441021) (lf 891789699281633292) (lf 12013723795)) (node (lf 99517816152213) (lf 1008926169741606936) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 100061195796534) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693423836756623464) (lf 909818390569893926) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 12550627475) (lf 13422362659) (lf 7231889380094826070054) (lf 12550627475)) (node (lf 3959857181) (lf 8265069172313467502620) (lf 3959857181) (lf 3959857181)) (node (lf 1826911) (lf 9298167932724164952142) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 1004418177973239864) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 127558315868264) (lf 4764917767)) (node (lf 810742502000967812) (lf 79169132363792) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 119310502125765) (lf 131954818023496) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807751488355205487820872) (lf 1004393985764278284) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11611119757) (lf 3391835) (lf 7453376393276635529224) (lf 11611119757)) (node (lf 131403384971431) (lf 810742494416699416) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843401) (lf 837765192497971246) (lf 1843401) (lf 1843401)) (node (lf 1974511) (lf 1044916484390510612) (lf 1974511) (lf 1974511))) (node (node (lf 83418980840616371454885892) (lf 107212048072720) (lf 972878684514353172) (lf 83418980840616371454885892)) (node (lf 93696104730989123407757334) (lf 131951865233436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 1135009369000771642) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 1004400584847409194) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 88521223348365) (lf 1116987276527599660) (lf 8560181056392919564330) (lf 88521223348365)) (node (lf 11658900736126495391788) (lf 102266124582956) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15101304993) (lf 105012756471820) (lf 15101304993) (lf 15101304993)) (node (lf 17249050865) (lf 909834889686761540) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 40133852274697) (lf 3277117) (lf 6789032397843495747592) (lf 40133852274697)) (node (lf 1035927981061849222) (lf 131951059927056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270217) (lf 131956428636256) (lf 14564270217) (lf 14564270217)) (node (lf 1117024664621449416) (lf 945860934504169484) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11745222795) (lf 3162467) (lf 1044909887589253128) (lf 11745222795)) (node (lf 63225878437907) (lf 1135006070465789976) (lf 63225878437907) (lf 63225878437907)) (node (lf 50033618214931) (lf 8264979113515059462196) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 891817740586237988) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 131954482479128) (lf 990873289130475540) (lf 12282159251)) (node (lf 66524816023607) (lf 6862999529118679597084) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 117653516222528) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 1044957720505810986) (lf 16846250203) (lf 16846250203))) (node (node (lf 778263) (lf 1080971125167358006) (lf 972885284000137272) (lf 778263)) (node (lf 581699) (lf 11677630510) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 860268901815189512) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 107759388057668) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155655) (lf 3178765) (lf 945864779774967878) (lf 155655)) (node (lf 1319055) (lf 963877535123947578) (lf 8560181064089500958776) (lf 1319055)) (node (lf 1663171) (lf 102266661453876) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1004392885984198664) (lf 1892547) (lf 1892547))) (node (node (lf 79174032212100) (lf 3506497) (lf 8559919828922833928200) (lf 79174032212100)) (node (lf 90068884532267570048622626) (lf 8264916043329066860560) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 58829979639883) (lf 138555109113976) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 122610043158540) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3178857) (lf 6272631652368769122316) (lf 1187857)) (node (lf 102816619602099) (lf 1008906378532012056) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438002440724053245970) (lf 981883680853590068) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980582629) (lf 1004413778584485924) (lf 16980582629) (lf 16980582629))) (node (node (lf 963870385950048390) (lf 13087506460) (lf 972870989006585892) (lf 963870385950048390)) (node (lf 66524816023577) (lf 8264952078723155656732) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 138546787287104) (lf 1810525) (lf 1810525)) (node (lf 8389615725) (lf 882810542271004722) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 7158066364012550996100) (lf 3473689) (lf 118760813355082) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 113262784577614) (lf 8117459212916736180292) (lf 4362346525)) (node (lf 98530627489893313900199942) (lf 117659958689846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908965) (lf 1004411577682149384) (lf 1908965) (lf 1908965))) (node (node (lf 13624254603) (lf 3424585) (lf 738665112927502344) (lf 13624254603)) (node (lf 24741897609229) (lf 981863889644453904) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663117) (lf 837764094328520748) (lf 1663117) (lf 1663117)) (node (lf 13429788191944845590572) (lf 860280997248581652) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1204243) (lf 3539313) (lf 7305739392490930634764) (lf 1204243)) (node (lf 31339638579221) (lf 963883575726948376) (lf 31339638579221) (lf 31339638579221)) (node (lf 1531274456545656852) (lf 8043744285419708792884) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 16712130791) (lf 860280998456541222) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 13087653934) (lf 8117459195324550135844) (lf 6107144219)) (node (lf 138001260109979) (lf 927827290380304412) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101305051) (lf 8043744296414825070664) (lf 15101305051) (lf 15101305051)) (node (lf 2105595) (lf 1044957721042681906) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 1004423677276291154) (lf 10000375941)) (node (lf 1368227) (lf 1117010368419266646) (lf 118760544239686) (lf 1368227)) (node (lf 8486466154191170060422) (lf 688192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 105012488142856) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743115) (lf 3293523) (lf 7748461248061741924360) (lf 95117487743115)) (node (lf 61026049810471) (lf 12482723864) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893165199) (lf 8043708252224643252268) (lf 13893165199) (lf 13893165199)) (node (lf 16040714415) (lf 1004413777510744084) (lf 16040714415) (lf 16040714415))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 1044912086612508684) (lf 7748434236364146507923)) (node (lf 12416622741) (lf 95667980976156) (lf 12416622741) (lf 12416622741)) (node (lf 9076798001593970114710) (lf 8265069186607118663734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130793) (lf 118758396649510) (lf 16712130793) (lf 16712130793))) (node (node (lf 8043618171440365453450) (lf 14631329882) (lf 972886382303821862) (lf 8043618171440365453450)) (node (lf 4362510381) (lf 1080949679992766492) (lf 4362510381) (lf 4362510381)) (node (lf 1843423) (lf 1080983764853276756) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 990896933730746424) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3195187) (lf 1044956066809110620) (lf 13355786375)) (node (lf 1368103) (lf 6862891436130552741904) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 131955220676686) (lf 13490512009) (lf 13490512009)) (node (lf 13282196226605860028488) (lf 1004400582834143244) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 3154255887) (lf 3277149) (lf 972888579313844232) (lf 3154255887)) (node (lf 16174653585) (lf 1080958476085461016) (lf 16174653585) (lf 16174653585)) (node (lf 1974417) (lf 6863008549512073887796) (lf 1974417) (lf 1974417)) (node (lf 7986896947) (lf 860278799299035172) (lf 7986896947) (lf 7986896947))) (node (node (lf 85771907383428) (lf 1116999919636250640) (lf 972885281584218132) (lf 85771907383428)) (node (lf 135801968418983) (lf 6862963500321660567580) (lf 135801968418983) (lf 135801968418983)) (node (lf 50033349713947) (lf 9298140900131284402234) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255332443) (lf 891817740988891178) (lf 8255332443) (lf 8255332443))) (node (node (lf 990879889489084564) (lf 981891932828155950) (lf 1044928579286925354) (lf 990879889489084564)) (node (lf 516155) (lf 117659287601196) (lf 516155) (lf 516155)) (node (lf 876645) (lf 122608700391487) (lf 876645) (lf 876645)) (node (lf 1157563659344281824) (lf 1004418178778546244) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 990900782491205702) (lf 1106053)) (node (lf 1269903) (lf 1116999922454822970) (lf 8117477220718175928376) (lf 1269903)) (node (lf 11953868501719538221060) (lf 12080283700) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925283) (lf 860280996443275272) (lf 1925283) (lf 1925283))) (node (node (lf 109960827576454) (lf 3195205) (lf 7231790284410349322248) (lf 109960827576454)) (node (lf 96218878664843) (lf 7379508356586416799760) (lf 96218878664843) (lf 96218878664843)) (node (lf 12175328513094792527882) (lf 6715425585324827770924) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 1044940126306500620) (lf 16846250187) (lf 16846250187))) (node (node (lf 1224996691971784716) (lf 3178861) (lf 972867688861040652) (lf 1224996691971784716)) (node (lf 133603213615283) (lf 109955995140120) (lf 133603213615283) (lf 133603213615283)) (node (lf 133605092909203) (lf 1135006070465888308) (lf 133605092909203) (lf 133605092909203)) (node (lf 138555110080740) (lf 118760074936356) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 18143619751945) (lf 85766403784732) (lf 972875387053162532) (lf 18143619751945)) (node (lf 136901614297269) (lf 9150404801462079504412) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605909) (lf 1117015860944044096) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599005) (lf 891810589130145842) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 990902975072010314) (lf 2483101701)) (node (lf 6509830169) (lf 1080977173353726030) (lf 972892981386952772) (lf 6509830169)) (node (lf 118211393167559) (lf 138550679928886) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876133) (lf 945860934235734024) (lf 1876133) (lf 1876133))) (node (node (lf 13624500363) (lf 3260747) (lf 7231889363602151653384) (lf 13624500363)) (node (lf 59926403964941) (lf 10469212184) (lf 59926403964941) (lf 59926403964941)) (node (lf 1613965) (lf 9297996777246626889772) (lf 1613965) (lf 1613965)) (node (lf 7584211047) (lf 801722103908155412) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422773267) (lf 3449251) (lf 828739304498331660) (lf 3422773267)) (node (lf 3825639461) (lf 117653516222488) (lf 3825639461) (lf 3825639461)) (node (lf 12617996332616565440534) (lf 9298167918430513791028) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880247) (lf 1004403883113906214) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107127819) (lf 13087719478) (lf 972892979239469092) (lf 6107127819)) (node (lf 1126004372998078618) (lf 1116978477548437532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853149) (lf 1008919572671791182) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 882806688410271800) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 115461539594322) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 1117012567442522202) (lf 1044953874362597450) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 16107044928) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 666609717040283660) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 3359063) (lf 828737105475076104) (lf 95117487743109)) (node (lf 91277957943849737030778894) (lf 688152) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1974479) (lf 8265105209906579554348) (lf 1974479) (lf 1974479)) (node (lf 70926084186217) (lf 118760074805268) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46731190542357) (lf 107212047581200) (lf 6789149498030877360148) (lf 46731190542357)) (node (lf 31339772796967) (lf 10469507100) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930377) (lf 900822184887844922) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018073) (lf 1004423674323501094) (lf 17249018073) (lf 17249018073))) (node (node (lf 1946329101) (lf 16644595832) (lf 972878685990748202) (lf 1946329101)) (node (lf 8389140525) (lf 9298140883638609985564) (lf 8389140525) (lf 8389140525)) (node (lf 1843297) (lf 8265123247394833252438) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 1044936275599810616) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355901063) (lf 3326259) (lf 122610311331932) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 98965710602256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564270277) (lf 16107044948) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899593) (lf 882782499154460684) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3154239495) (lf 3375457) (lf 8117513223126915891208) (lf 3154239495)) (node (lf 16107552912) (lf 98960341893144) (lf 16107552912) (lf 16107552912)) (node (lf 1080987069697294480) (lf 9150404814656219037748) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2023667) (lf 860285396368900132) (lf 2023667) (lf 2023667))) (node (node (lf 98966516703364) (lf 109964249595928) (lf 8560181044298291658772) (lf 98966516703364)) (node (lf 9076653869361651826838) (lf 8264916049926136627228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 109956800512064) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 1004418177033715754) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 1008913530995081268) (lf 972885283597484082) (lf 270359)) (node (lf 1564855) (lf 138550008840236) (lf 1564855) (lf 1564855)) (node (lf 843843) (lf 14497079391) (lf 843843) (lf 843843)) (node (lf 3219847) (lf 990899682979577924) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3522833) (lf 1044943972181205062) (lf 1597573)) (node (lf 1564823) (lf 138549404860480) (lf 8560235107285029503032) (lf 1564823)) (node (lf 15369576645) (lf 131953475846196) (lf 15369576645) (lf 15369576645)) (node (lf 8929278100447367282850) (lf 860288693024784392) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 3342661) (lf 8559955857719852957704) (lf 2885787659)) (node (lf 129205167055019) (lf 8043618164838932889616) (lf 129205167055019) (lf 129205167055019)) (node (lf 15772278987) (lf 7600869300864496861228) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 76973062479884) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1187983) (lf 3309933) (lf 972868788372684812) (lf 1187983)) (node (lf 6863008549520194945170) (lf 119852807749656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089990970752647314) (lf 9298059832039456702516) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138555109966004) (lf 990882084351082532) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 10330320810210796666888) (lf 107212853379100) (lf 8117396144929766834212) (lf 10330320810210796666888)) (node (lf 136351858475188) (lf 7600896313666168111132) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332555767837) (lf 927851480038883400) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 118760075051058) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 1044957722653294666) (lf 4630618117)) (node (lf 10805813393) (lf 119859854393428) (lf 8560280149878373056580) (lf 10805813393)) (node (lf 127007083520135) (lf 12482936890) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986815079) (lf 118756383383560) (lf 7986815079) (lf 7986815079))) (node (node (lf 15944059559941) (lf 3440975) (lf 6789203534629336137736) (lf 15944059559941)) (node (lf 7315234829) (lf 85766202163224) (lf 7315234829) (lf 7315234829)) (node (lf 1695823) (lf 1008900880973955116) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 882810540257738772) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403094675) (lf 3219847) (lf 882782500026875916) (lf 10403094675)) (node (lf 101716973740197) (lf 981902372551442456) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 9150422830154240180278) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 891817740720455718) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 1335360) (lf 8560280132286187012132) (lf 10537361547)) (node (lf 4362559517) (lf 9298059818845317169180) (lf 4362559517) (lf 4362559517)) (node (lf 139103322218653) (lf 8265123242996786741326) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056383) (lf 909832140437930040) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1543577607) (lf 3260715) (lf 120960775348316) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 1135043458626453624) (lf 8560280157574954451026) (lf 88255274414894044026257412)) (node (lf 1477237857281687560) (lf 13422461000) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 62129454243913) (lf 1004392886252634124) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95118293049477) (lf 3490135) (lf 8117450172732132589576) (lf 95118293049477)) (node (lf 11745419407) (lf 16107044888) (lf 11745419407) (lf 11745419407)) (node (lf 13893181585) (lf 9298167914032467279916) (lf 13893181585) (lf 13893181585)) (node (lf 1657395039200706664) (lf 990873288258060308) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 83417800140907063963435012) (lf 878304191582781456) (lf 7231952420594004721684) (lf 83417800140907063963435012)) (node (lf 65424633258023) (lf 117658213859356) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354006221000) (lf 1008908577555349562) (lf 136354006221000) (lf 136354006221000)) (node (lf 16711884985) (lf 91266713640998) (lf 16711884985) (lf 16711884985))) (node (node (lf 85837127537679366701088780) (lf 94568939257900) (lf 972885283060613162) (lf 85837127537679366701088780)) (node (lf 8389042205) (lf 95669054717996) (lf 8389042205) (lf 8389042205)) (node (lf 12987084341976450695200) (lf 9298167939321234718810) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969217) (lf 891820491177246788) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13745036271623) (lf 3506487) (lf 5460866824533992112136) (lf 13745036271623)) (node (lf 819750800901554310) (lf 109960827043856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502109321) (lf 138552827412566) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 1004411577950584844) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956871) (lf 3490145) (lf 118756383490056) (lf 9731956871)) (node (lf 63225610018867) (lf 981883680853491736) (lf 63225610018867) (lf 63225610018867)) (node (lf 47834460741651) (lf 7600896326860307644468) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880275) (lf 882810541331480612) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838675991) (lf 117660831105048) (lf 1044953870738718740) (lf 5838675991)) (node (lf 31339772813337) (lf 783712101364776988) (lf 31339772813337) (lf 31339772813337)) (node (lf 120410684874907) (lf 1080977167783411776) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 990885382885965866) (lf 16980598971) (lf 16980598971))) (node (node (lf 221199) (lf 107214598209590) (lf 7305793459875714990136) (lf 221199)) (node (lf 11806492703664705568800) (lf 11677466670) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 106994141370981130044981282) (lf 860264503768612872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 1044942872669577284) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3293461) (lf 122608834936902) (lf 1204363)) (node (lf 8191210140627507527822) (lf 1008916278633300040) (lf 8560280143281303289912) (lf 8191210140627507527822)) (node (lf 47834058006599) (lf 12214337590) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 882780300131205128) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033517067) (lf 3260743) (lf 7305649318299359805448) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 900799095949033488) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410416439435) (lf 9297969755648862617644) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 1004392886789505044) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187981) (lf 3441009) (lf 972870987395973132) (lf 1187981)) (node (lf 8929061901273685835922) (lf 138546787123224) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 9298086853637220974644) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896983) (lf 1044957720103157796) (lf 7986896983) (lf 7986896983))) (node (node (lf 10330428900450345582600) (lf 1134996726765027356) (lf 972885282657959972) (lf 10330428900450345582600)) (node (lf 3959840811) (lf 8855274910680699322396) (lf 3959840811) (lf 3959840811)) (node (lf 12839366271999406669852) (lf 9150512912042392404040) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974959) (lf 990889780932476978) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 118761350226002) (lf 9463472261)) (node (lf 319523) (lf 138551552344148) (lf 8117513257211776352326) (lf 319523)) (node (lf 127008023044231) (lf 136351925076026) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 1004423672310235144) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652990688889487364) (lf 3162451) (lf 8560090965708674318344) (lf 9887652990688889487364)) (node (lf 11611185293) (lf 11543085080) (lf 11611185293) (lf 11611185293)) (node (lf 12322920488879339913230) (lf 7600959372857044434988) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 891794096455729172) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 3506557) (lf 990910674673303564) (lf 14161207443)) (node (lf 12148170917) (lf 1135026961187029016) (lf 12148170917) (lf 12148170917)) (node (lf 9076798002144061571270) (lf 1008906378532094006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693423836756623416) (lf 1004413778718703654) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14698111123) (lf 13423370312) (lf 972878685722312742) (lf 14698111123)) (node (lf 8389091381) (lf 9298086840443081441308) (lf 8389091381) (lf 8389091381)) (node (lf 794719) (lf 981902372551442516) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 118759604346936) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 14497079404) (lf 4765048839)) (node (lf 1026919682631049378) (lf 963849490866044944) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128106595147973) (lf 136352864600136) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044900) (lf 860280996711710732) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 6346382602072256233604) (lf 3490139) (lf 7748524298456525225992) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 94562295316504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974473) (lf 9150422825756193669166) (lf 1974473) (lf 1974473)) (node (lf 17248952553) (lf 1044957719029415956) (lf 17248952553) (lf 17248952553))) (node (node (lf 83418980840616371656237060) (lf 963877532305375248) (lf 8117396136133673811988) (lf 83418980840616371656237060)) (node (lf 101717107957927) (lf 136349911810076) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 9298059835337991585850) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 860288695306485802) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682645) (lf 1116999921515298860) (lf 891806191956049962) (lf 121506840682645)) (node (lf 11658900732827557789724) (lf 11543248940) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 17248821465) (lf 105013293342740) (lf 17248821465) (lf 17248821465)) (node (lf 17249050849) (lf 909834883244310596) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9739988966106397196292) (lf 3350935) (lf 7231754255613330292744) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 136349106503696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012041) (lf 136354475212896) (lf 15638012041) (lf 15638012041)) (node (lf 1925227) (lf 945832893937762316) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3195235) (lf 6051198665889813790732) (lf 13892706443)) (node (lf 92484965266054652776169490) (lf 837769590141796376) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 63227757748243) (lf 9297996781644673400884) (lf 63227757748243) (lf 63227757748243)) (node (lf 16309182643) (lf 891802892548751396) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642899) (lf 136352529055768) (lf 972868789983297572) (lf 14429642899)) (node (lf 66524279136281) (lf 810733699129049116) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 119852807913536) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 105014769844266) (lf 16846250171) (lf 16846250171))) (node (node (lf 778255) (lf 1116999922186387510) (lf 8117450199120411656248) (lf 778255)) (node (lf 614467) (lf 131953073193006) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 666607518017028104) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 122608700719172) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p35294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a9a9c5cb0b8e15529a8c7ab0f254d3e032827ca69b17242e58510a697193432487c28607090c18153498a3e43526adc3c1079a356a9a3c409027614529a2c777075d4bd63ee92f4a687102428a53418c72016c3318083267f242c401c8ed10054cf6020808ca547091c322827890bb1b54951885ca677039c1665339846e16e499a43b187da0ec299bc3ed0eee0ec299ac1b903d14cce34980af053d4cc630e8662a65f1b143608616881f0fec20753258482025c1455245890613142244cef99de48cc22892249a1b0abc9924cef88a6113c9224b09a252064c8814afb88a6187420944c389861282575cb0915d62bec674838719dd2bee1bd837f1a192bae5848afb15d60df4577532d8f621e9c3ae528f87fe1a249479328a65700dc99353298482027c14553278c421052992c6210d0e0fec1208097006e0a2c4298414912b23b444a53238c620144131481f91da207a36fc6df0db61f0a12ec04904b909960248264a643225c410c87f10412c7602882609203180c302878290ab193c58e484d8f6e1ecc3d8827306e2085416f48138b162b4a0bcc2330faa16fc35983eb01ce0e7447788f51286248c418885d1282204c490931f059a043c08886d30daa0a0431d8059012e00ac343861b0516216442a88ed12521fd4480884d001a17dc13781790e4208043d281a10ebe0ec298fc6b307d6039c16545d78b7e1f542eb5311848a0d24988531d8c461a1c120809725b60a2498dd29b10794c6698287db0f854c5e20285cd0b96112298ac09f0511219649a8864a62709141a19311809a098a987c1450a310d6e1f4835a8fff1ffc44752f987ca4be2986c03108214c2e202806b02061122189c02724d60c4c1b65309857a4bea983c94310b920be49d882ea60b1dcc3b8861684f7091c13d4b1d848e2c72981c7750b621e4a980c88711ef23e447b52ff8c564bf615f92fb8092098297cc23507ed4bde1f6877f25eb1adc3e152f38b920fb43c087c2a5e31bfc0a2831a83db1bbc30b87270e2507ae0f5820303d94b762fb92dd0d4d4bbe094815ca5db187c12a52eb8c7a017c21552e9a1fe4b260408937907e1ffe49b87fe8243048496452e7856e44a2972c7770f854b8e3fb8840a5c3226444652df8bfe17e42338444a5bb243c49a88fca5b708f401a82b504ad4b6634286a2a5af1a1c15786a2a5a7048c04352cf8236021a962c0df03b2077410f491388221a9c454c8910fef24a448941218c3218bc316919523fa0fec01e8121115221143fb8895082122a631791950c5a47f401e8619115243fa429d2c510a522a63178253a32a0acc90e4121915218bc8ca862d23fa00f411e921d0c3217fc2fc844b089a114c90290c900ce1114260920d0d0a04841598252a5870aa487f48a98c5e465431691fd007a0fec30c88a90822112c96748a98c5e465490e92c30c5a47f401e86190fd722543fb884521fd048642287f7112a18bc8ca862d23fa00f41fd86190fd64574208862d23fa189c90d86010bfe17e47e08fc50896113422992052192019c2228041098e009c94e812101111fae42287f7112a20f43f588a90c5e465431691fd007a0fec313921b0c3217fc2fc92d3241a1044225844d08a648148648067088a12dc247809922524b5601f92bca5a718b48fe92d30a42129490c52d38c5e465431691fd007a0fec313921b0c3217fc2fc8413089611342299205219213040338444a5a31cd40c2836ca59f4b2400c801108a64324966c12301154b2e41e90fea593189c90d52c791524b1649a888ca5870aa415a91cf014a44a2960c8a9126a20f295fc03704820a9c3128252a57b046c04452bb8dfa1e0418e52b98e6a06142a152b7845208042ea8831128623ba95ac15d2567210c40ec91b103920ce2b5820111ba24ec41952b1915224d440352af8e8e1d343e152ad8e864aae41488f912611aa6240808e82df18ac12f416982de004c0b44091814a037a047c091001e023a352c6a90bce1a92954c6850d4d05960b2801f253a047406f529d826e04d410f48498cc64a7442452a78b9a1b1c2645265855a4622428c24b068249923fdc7fb10a1228647688a0a50f4a1c42952a58f4a1b544a092a392862472950c935115122663f58898a53f04e40b5529d926a241a94dc93510a52316190816c8fe71fcc46249098c7210a23f7c7ef12114a6609d8166a52f007c0b3486b8fe621aa44dc7ef11354a56122834304b94a4e3158260a523100c20d528f891e22c442c528d880611c420d528b8d4e4a264549287926a243a942c7c90da9212e49b884aa5071b8433b5281848a097293fc13902d922c63fb88b0a4fb1f3c39f4261848a098293dc935109149e643492779252215293ac24504c949ce3e587d50d3d49c647a926f9246204a936c17f0306009a935c18102fa009a934c775037616026aac0e702212c76038827c8e2f02a416982a08e231c5c2fe871096132c2458e838506f22c0258ecb091a860ddc58e4b0987060dd41c08b08996b32d41e383b3195232ac2c48ca6996b49a46aa83bb196a162465b4d559aae16246aa526999660eec6a95267a3fa146c909526582721bd418d5263840a08340f45261840e083c0f4525f889a114c87050ff847a094a845c04702d941de92e9077005600bc87f5077a4ba422c01a9076a4bb00b4019803920f1) (ReplayFast.packedGroup 6 0x9ea9e3c64504f54f160dd8582a787193c22353c18ec615aa9dfc4950b054ef631193bb856a4b6c9dcd2e30d4d4ece9d984bc8933126405848e1838a1e042c1482b8f72151236bc19710562382368c6d70f321b429dbc815110d4ed60218262a767121425a53b191ee21829d7c0e909794eb69378110a7571f54358939f0da94ea63138678a74f246c36a53a58eea160a493c889124d4e8e3f4888ca743010c986539fa71a1762414c829110d4e7620f8456a73713cc2b45399a72a4e3647b8924a6fb22d4407537b8246023a9b4c6b505994d063f98892a6771d8c2b45327a70e4c769388110a62b004c9a1530d8c56098a97ac7f911dd4bb60308063043d4ba63fa8836a58b08044814817821e1b4c40b8926a56f0064043528f81d204426adc7cb0b324e526aac1450dfe0c720bcc3ed02f1059602381649743011c9624afb880e356a261c40709850c4e1f78312939f16fc95b491387f6244a4a4c71b26f9251e2289340928b00bc97445d58fa217524a1c3ed271925062e0937a927700c457d49398ee64bd249ac09f251d24be9b489ce87d70fac99d4929a6d62e82491c3fb264d248615a931c92130fec98648f98d124c52476c3fd1211237e11e92ec85ff090c17f424f847a093a1fbc3e507ed0b2e1f582ca850f0904143428b84820a2a144c2410511124e1ff8492911708c46aa442587fa1092215c3fd08550d761f4835c84df08fc137426d847e09b2166c3eb0599123e1ff848e86b30fa41ac42cf87d60b3a164c3eb0591095611e825484a308f4128428584820a1212bc23d04ad0c1612183048603090c180441187f61042206c3fb081910561fd84148a0f1004283442787fa109a214c3fd085110b61fe842c8a071004281450b8802142a282c4010a0915ae2e0856a897b171425e4831911620c2444c88b1111218e44588629057222c41548179116205a100c8f9040122ee47c88ba90ff23e446f481591f22052414c8f91051003643f800c908f21fc423480d90fe2032402c87f100921be43f886e8feb23b43fa48e991da23a2405c8ed1015231e47688c69237248c49048b9924622e242fc92310bd233649788cc91a724bc46948a7925e229a482c93b1271237649d88dc919724ec46548fd928623f23fcc9430ff1236e4a188da919f250c46748b5928622d2438c94310e106ce48d81b291cf246c473487d923621f243cc91b10f1239649488e4915b24a445648099252202241dc93510751fa649a87e8917f24d445f47a592921e92481c9470f4923fe4a287a491fb25043d245f791fe17da41dc8fd0bed20e648285f6906f240c2fb42019072080241ac837040120c641d8200905b20d410047f9906208020d9c82d036500363fc800c8feb1fd400647f18fe200323f6c7ed00191fa63f4800ca72f1304250456d8b8215b22b4c5c10ad114c62e185308a5f170c29745338b8614ca25fc5c5097d12361ff848c89230ffc248448b87fe122a284c4010a114e562df85d48ba316fc2e845d38b7e174a9c0c23527014de61f693788837100c20d53518f664d429a7c247269d4d161f69344a673034c99c535b88124d6a132c24504c90976122825ca70f08cc2eb52f98fb24be2994c68926514c3e37f930ea5b7188c96d52df80ce4b7a95dc24b257505be122816ea5d70ff497552698b6249a294ac04d25290b7e1f882de84c70914131425f848a097a264c5cd09910a661248298853b092414e429b84920a6a2bec5c90af9128620384a086d70fbc1b5436f87de0dba1b8c3ef06e114462048510875b0fb41d643ab87da0eaa13ec24704f909e6123827884ff091c13f429f84920a7a38bc2490e2d0c5e12583168637092c18d451988121462289c4090a2509de1238276888f101422345478b96151a2a2c5cb0a89150e2e5854286d30fbc1b4436d87de0db218fc24b063d0c661258318863b092c18e42a184920a82224c405089111162028444888310142204443880a110a28bc4090a2d14fe2e5853e8a83172c2a045e38b8e178a2c2c5c90b0916062e485808aff17242bf45838b92160a9afc405270d4d36204934ca667092499946158c2a4d7a988c62f26214c8e1229322a573172c95c52f184964bc2968c3ef25a14e4e0cc939191e620964978824a71f00ec20948d791f2235a439c92f10e54e3614683aaa71706e40f1538984ee09e400785f904c54e1e038864f089103f608080fd004d104e1fd8412a70b005c2ff8260a707181c00e827aa70316fc3ec85d4a6ff310c565837b184114562048514a6fb1f442e1937b09e6236c46e8943127623bc46885d503de14c20ebc2b703ad4dee0d8876f09e615a29bcc777075917662df85d88837011420d53778b96171c2a853758c8a19e29b9d23322ee148492c53718d721adc30b536f91e624b6497892ca6db16fc11485970ba94dae9b58ac906fa2b129b5c38706fe307a9b4c96926cf0e1c4dd536581a207aa9b1c6450ce932b60328041010d2c763188b1c985b0fec01d815b2642104a28ac6ff0a292e866168ad896e332b45d78ba1076a2dc29b0c1b70192078a219c5cb0e6210cc2a24515828a14526adc48309821122656cd5b19760edc656535f8c0e007413e43af87da0eba9aec04300ca021a42dc87f10b530b6628837b18594d6e09d8516a6b3005c00e8086a6af01040b393558036)) (q (ReplayFast.packedGroup 6 0x545c5b28ee7007208f419383211bca0fb41f183ef07e2056c0ae82231b0e354c6718d3d142a1c240d281751b0a521c43b820101de03ac3fa44758f0a546c7a294c72a3e3cc43138b651dce0c9c190803904ae211440583ed07e21d4c23a870f2522182c008804b05423964a8e94f71e4d547e313851f1e8a3d043a986f30e1d547672c81cf298d546e5b28ee7064e0c84a63803904ae211440f951702ba0fb4a8cc3c51aa5545e09581291e823ca4a8ac3ed07de544e0a286ff063d531ea638ea0aa23176c2ad54c7a98e3ca41a08326a9eb1a1ca7a8f26aa1f1fdc3505503a9d602faa63d50b298e540aa86c00100060a2c93c8304aa172d94773950985663d52a81cb651dce382401783270642540ca6a82bb1e4e3d541cf862304ae20f4421929b10fa4ca41ee8f3b0f1612ac7a555039c123964a81950587da30c2a81cb651dce00bc1cf8f2729fa041c7aa8b651dce0c9c190862325b653d4422884110161fdc0629501878a1a9aa7ec3f12989218e35982c98592218c3d254d587da32945b894d496cb54045b254e18c5e09825b8c3ed07e253825b2ce592a063cb4a7e832707da082410883ef2a0a0d2475081e3039e2d945b38b6906fa0ee45b8870916e5541e0e78b44aa0b0adc7aa5503868a0c9aa80d4fd07e253fe08f82e8a9fb0c9c12d92fd29fa3a8472c820904220ae40f18f27039e0c9c1f68b4d073e0cfc79454fd86920c9aa7dc2bf04c953e61db8cfea9ef025c06154f587da0fc433f8685054202bc79d54f3857249d2a78c7850e2953be1cf8687264953b61cf8304a9d7202442054e987de539e3ab8394a9cb078484554e396fe2df41dc8b88a9c3029414c52b382b64acc46f54df88a218e402d842aa9bb00e40ad92b304a9536e22686392661536629a9346a97718b423b841aa9730104316847725210c9e19394b31e510c9e1938ee707de52e4a5d83ef19d20fb467387b70f5e0ee41db8cf116f6535e2dc8792864f52ec1f683ef29a63ca4317832704be339c15c94d5873e3c9aa69c3ed07de0c6418b85fd29a3004c13154cf9dce188c7aa54cb88f2532aa5dc3ef072252eaa66c107285952eea5d94bf1e59532e314841aa9933d4470494c787e2048ca62c6e105dd530e379935aa98349c4a4a54bf95860dec60454bd87de0e42a5cc325297152eea598f29064e0ca47734327a9663ca41f793111d420c9ca5cc3911e5952de02194b58c5e098aa59c3ed07de52c637a8318a95f0fbc1f8806504ed52b635986d28ecb0f9c3b288fca95752ac68083b919e952ae1df83cb1a9d143e30284450a1e151a37cc6fd0df1517e01c824ea81303cca0448d5846603a4a2f85d89173034c11b81e88f3303a446a88cf117223bc25f8799292952a6041893704a9529e02c803101061ffc20754a5845e528e0cc882511e61762a50c1c50f02160207ac0f501ee009aa4fc7e329314ede9db83f6a93b1ccc1b8549b8f96162c9ca54998472178aa4bc233285d525611985d8a92705dc38d8530a923211c41c548f95b61a7456b548d8b3231caa45d26b004e0c241b654898d621b4aa43c37f02ea1c741ae54858cb631f2881c1d303aa440aa41c1850a8d520638d873ea8ff06d40f1413f828604fc10f404588e60114046547d88fe19eaa3dc7d127c308bc9f054798b261242a3bc3ed0372087aa3ac1b9076151ce0dd849b0b05508603e9420893306dc07f8498a8e3013c0b5546fa88e10429e5c76f27954efe2d693bea8db06e49a2546b8dea1c4a33ec88107ed19ee33d85f90cf950960dc9424906b20d4087546984664f6408852f58b7e05dc97a85d8a8cf0164137546580fa06726adc2291ab5518e0208088a8c305f41b4545f897a517645c88f4a8b7037499a545982720c5aa2bc1850a894fa620484070afd22de9f488b6917b20c445e5455837e087aa29d37d022120b6412882ca8a3016431d92e8a89f011c06f45f78fde17da9ffc4bf097a18e49ff8490a89b02fca25c80d112d51263fa8858a88f198ca22c7ef111d510e3bf82950761510602092eda5da021aa1fc0f305020b2aa1ec82511060fdaa0dc229029e506c9b6543b837616ac0f454398bf6182c38954378c5e097aa13c293284d50d646988f2a867189c389543191ba23c2a17c0e9021d50b636582eea8574f742095429809a098aa13c311004d50961469336a84706d40db8026a84305d40ce541f8de64d1a41ad26f106950760dc9336a8374e440cf54078d66039c47788f5260e49bc48d931f280e043aa0cc7a90f621e4aa0bc80d1231505606e81eb266a07a43c981b70ee64c44a09c2a1058150463ef940f8eee1e4aa06c13b02d5502e39687c2a8131ad425e46f98df21f0a165c6b50595501e15786d2a80b198ca01c7ef107d500644388f70bb14ffe4588836a7fb00dc06153fb8d220a829fcc7750b521e4a9fbc7e9107a095a22bc8f3114e115a9fac0e7021d4fce3dc82dea7e31f2c9ca53ef8eee1f7c9f6c5b30f254fae3169290a7d3234c29953e780fa04429dfc77503764efa9f2c149032d4e7e9cf86d2a7c708cc03e93e18bb24e440ce53df904a20429eec847112d4f6e03e811327b349c42ec53d7a60e203a9ead26b06dd4f4e07984bea7a31e042c240c7819e031c01353cf883e1c8c0bd8532a75f1ac49d753cd81d212fc22886d4a79706c42b553c980ca) (q (ReplayFast.packedGroup 6 0x549607794af16ca0fb41f783f10c3a388c2088897101a09dc13c8055003217e430186330542549479b92fd0546550c36582ef020e55aca3c8df72aca03bc79b83f107de09e42fc92fd0822225c40682a30d960bbc08394791cd254e4077556b8c3a104444b880d1cbe383c0629565039e3d7c9898ea6aa8703bc1f883ef04ee0fb413c860300320a8431980550c3a2d94a578e230822550c70795652a723d7aaa1c3f101de0fbc13c863316ca52bc711861d0822223c3f7865d0e6e550c0778f3705460fc41f782790bf24bf4a848411111a4a6cab5956f2ae24c4c7c194ef1fa555c677094ef1d5955be72693131cd155ae12080ef1e6e0a8c1f883ef04ee0154a848411112e20341fd956b0252003404b8e692adb0fbc1cc556b9cc655a60e794f6aa4b0fb41f880ef07de09e4301827700320a84319861d16ca52bc7118411111e1fbc44b880d1dd6559c365865d0e6e5492ab3c3f105d60bbc151810701aa51e47295565911e1fbc44b880507de551c0419331070e307aab1c47501de2d94229844f202955863799342aa7b1a14a9e555f8f160c9aaaec39f1ec1556e12a9559a7ba1042aabc03d0062380aaaac7530ce5554e1f683ef2aa31bd418f554f8ffe104aaa6c09701323d847a08fdcaa9700c420987ff010155269b59330aa8f00c444b888f100a1fbc041837f266155164298410aa870fbc9b54f3787de0fc479b4e23889a114c71155418c5e0d2493a4f379e6e0fbc1f88277001e0982a9fc2bf1d1d54f636586a2aa770ae41c5c3ed07de0fc414d838b053154dea9b8ff50c4241c2a9cc24707de0fc41a29388aa6f186c30e8ffaaa6b54d430f861d1ded54d67fa86251e3554ce1528f60aa6352bc077552f87da0fbc09c831eaa5b046ca95c0412a5311f4044552782ee5204955d2ab033154961f7892907323bcaa5fc56f0a213016a5f8c04aa2f00f4a8b8254aa47016c04154a98072064ca5454e9a9d23c3aa90c00f2a3f006c0b5551da95e3842a66c845107e200c3f78081299a1982a8dd4030cbd545e41f87ef29b5542ea158254aa130fb41f783f104ee006c18f860504f154167a58254a9eb016c0c98082a5872d941f783f11f0e3e347778fa904ee53d4301803d07da0fc400c8065054238447ad8f4b258553d61f783f104f153561f683ef07e2533e18c83170c0a006c13f54c987da0fbca588f86a567113422992b2a98f02941505479812e02faa02d4af1c394acea578e229eab52bc7074f51823e0bba7a5c451108a22544844f458652237a7a0c3ed07e23cee34980af05413cde2fc82788bef17dc331447588ea03ba798c81f02b93cb61f789289d7b39cc75e81d1201d3ca630f940511bd3b9e49b90fe9d43226c3f648c7918e211272cc7f510892d961f783f10c9e01c413f447587de0fc495143e180720ccc0c992b28717180c00c827e864f188c12b92e3255103be1c58f3101de3d2c5b28ee707c2396401a8327107a211442092a110161fdc2518f551e76188ca7a82b52552106e04c947901850c9e5b28ee707c23964193832125b63d521f0c38b095e3cc21c5cb651dce00f431280ef1e960f84750832706420e2c28d8f451e821bcca6c950b1e6e095c4228895082211d422794c887172d94773803d0c4a0c9c1908415112e211c1c540efaa1603bc5b28ee7064e0c8425684b1094a3cc47aa8e591e76189401e94f525b60264422884110161fdc20d80c29e4f189c9414e09813221146f2c80b0185263e384855a90ef019c96648638c72109223ac3e11d4211342298f371c1253643028de487c311d4a8b8b651dce00e41938321131e218c7a585211e620f84422881f02ae07442578e5890c7263ca8b8b651dce00e407783270642542c1f0883d108a219440f815710c60cec79483b707a20c142f488769bcb112c2268f370a6a019c223486388ea05245b28327095a218a4c7c98f1e89338e04c80c2931f263c1f787570731263e23a814916ca0c9c79681931c123d14a5d88639e62147c7a09515069518d62ed855288eb545c1f0832706422d947738039108a207c0ae8ce31eaa53d442087f72a1603bc20dc3d10d4d0f865b28ee7064e0c84a85945e87431d541cc438baa16095a1a8c62d08e6106a164c067257903be0778f2906a2052410482110716078c1f68e59039e2e4c1cf83a107de2e3417d8b651dce11d47a8861f064e0c84a85803904ae210c43e83e1131e0fc45bb883d047a37941f18f5529ea1e2441d86350c6e0b221c5c0ef1e52542ca6a838b073e218a1c5cb6506a20c9c77384751ea2187c190950b0072095c421887d07da0f6c6a9814f161503bea8a8f41071603bca82486385763c9a1c5c351029208241088e5903c6073c5a740ef96ca3b9c23a8f510c3e0c9c190950b06a200e412b8845103e545c077815d0a3e147479884b31e9503be5b28ee708ea3d4430f83270642542c1a8803904ae21140e983c51e9603bc28f84b31e610d461938ea1068e0fbc796936b07e254145fb832706823ca4796832116ca3b9c23a8f512a16187c128884310f20e2c1a883a1073e0c9c5b28ee70642542c23a8f510c3e094442087f71bca0f8c7aa94f50d461b3c431447596ca3b9ca848ce308e936160f184b303cd338e5b294ce88eb531c23a887796ca3b9c19383210072095c42087f71eaa53d435340ef903e) (ReplayFast.packedGroup 6 0xa8c5b8953285fb03bc31d883f0fde39b417e865f0d96047c13f42fd87de0cec9b58fac84ff0fc417740ef81de0bf41f5861f1c4600bc13f8b650716535419088df108a2254a988e6d2a6e15921c5c27f07160bf41f5861f049a4b0c0774b6584fe388c1c582fd07d6187c0778b651e8a4acc7a08b911f1a3e1c7ad8f4b257d2e467a292b31e8209fc17e8e23005e01d41f5861f047a03bc5b2951529aa0c8446f883d108a226444a95311fae2e44ab7954d1ff63f8c7b083fd0c7210ac3fa86871d794ace13f82fd1c4600bc1c583eb0c3e03bc7ee8f9308a62424a6a88970642211c46f4f4584fe0bf4711802f07160fac30f80ef16ca02647a28f8d1f523e1c7a5900f856a43fa7a2c3ff04fe0bf4711802f00ea0fac30f823d01de2d94a8a94d50642237c41e884511322254a988fd7172255bc7fd8fe30c7210ac3f486851d7b13fc41d427f85fa388c017838b07d6187c25784a3095a09fc7d48e631f263e7415a8685013243fc41e884510824a8440587f7256509fe25684a3095e0bf4711802f07d608f40778b6507da0fbc1f8951529aa0c8446f883d108a4a8440586f52a5e0c7c093801f003609fc30182a1201e501415a8f4507fe02643fa80c300b63af27a2c2fd095e128c25695151c4600bc1f580ef29aa0c8446f883d25420fb41f786f5063e007c1f8801b04fe180c150900f280a0ad4a97884510163dac8168f451d855016827903920d63dfc04c86891ea1403e74a8e7d1cf23a2472f8685013e3d462af84909e8b0744a7b4e7388a61042711c0ef07165474a8480ee88eb094420dd2e30d450e2e23a84af1c460e2c23a8f5105fa0fac30f80ef16ca128c25690ff1e8a20f442288411ce6400480792a110161fdc20d52b389223d56061859325513d1607794af1c460e2c7a882fd07d6187c87f8f451bee21043fb8845101620f49508475095a128c1c58f5105fa0fac30f8e3b1c52106e954868508353d161c582fd1ea20fac30f90ff107e1fbc42087f7107a226431c8475095a128c711845100b6198c21587370a523d1482a90270f164aa27a2c47508de155a711c38b1ea20bf41f5861f01de2d941f8901b0c7252bc723845100b6533487f438b85fa03bc151838b1c463d1415382b51efd3d1607782a307160bf472f82a91d29388e257847581de388c9598f4508ea03bc151838b05fa0a9c7aa4f4585fa388c95980ef05460e2ca0283eb0c3e3d14a9854059cda0a9c7b052b39c463d4417e83eb0c3e08f40778b6507c64acc03a90ff107a211441f8899100622543f795311bd23f5c7368b912ade0ff431c95232a9a10ac0408663045605dc3f48109025e04cc41888d929254ace7a882fd07d6187ca9d8f5105fa0fac30f80ef16ca211444a92b3280a03ba711cf5101de388ca9c94050acb0fac0778b651fae18e46f480b305fa187c1f1845100b643fc41e884511324a84401842b0852548c040822b02ee03a425384b11ff63f747f788350d0a159404e8490aa73388c7a882fd07d6187ca9c953b8652095aa9cc2fd07d6187c0778b65108a2254959d2b30821388e07794af1ea254dc07782fd07d6187c5b28e2308223d1644b88471ea20bf47a283eaaa6f03bc151838b2a660bf27a8c0ef295e0bf40178035007a38742578df688eb52bc6fb43eb81de52bc23a907105fa11d407783eb05460aa4a9b43eb88ea39041f595392a763fd4a9888910fee54941f886a30d963d42a9dc4af07d554e617e84750c4641c21f5c47507d641c2a9bc38b1ef554c617e802f2a6d0fae23a8e8f05fa39040178623056a54941f59033013254c441e884510824a8440588950fee124406186a70b2641942568ff52a6f558c208553185fa0ad4311885d805e43fa1f5c4751d1e3d047bd847505fa390401782b50c46549487f8097107a2114420929b10161fdc14480bf0d461a9c35987c910ba0faaa92c6870d0a3dec7a0903285fb03bca57952505fa54c4701802b1ca554c617e95252a6200b401593111c9954c617e95251bee00cc9888dfcaa4b54dca9882fd2aae12bc77b50159cbe3d0473c4f678c72198279bc0652a552e4670e805b1fad0bf61f683f101de0fbc13c860304ee0064150901517223bac02a84751e362d9477e8ef7295e380c22884af1ca6025ca848eef04860ff43198f210c361a1c15782fd0d96137c35195432a710bf612183f105de559c270880705fa54e25c8c0ef1e6e549415f83ed07e203bc1f782790c0609dc00c82a11ec23cdc1f683f101de0fbc13c860304ee00641508e5f2a123d6c1218b651ece0ff423a8f7b054618cc3db87af041208447bf861b095a128c7ba879303d23dac0ea878b0d0a2e8c5c882fb25b9549607794af16ca54eca92956b2adf38742288fd6aad703bc22583f107de09e42fc82772acb003c948553fa9de216440594f6aa7703bca8495372a7e137ca9d839f2a71550e17e890eaa771edc3d78209042254eaa9fc0ef2a121edc3d7820904220fc417784e12a720e7ca9dcf871cc63ea4256879303d23e740ea878b176d0bf63f482fd107554e61f68c32aa6f03bc15f8f36aa4b03bc79b84751fea54fc077950908ea3e8c79b82a320e253bc42c880b095a53dc0ea9064a02b11d40778b65081652bca9290151e36390422795371e6e2424a9d950905460afc4468f7b1f4641c4747929b29dd)))) (q (q (ReplayFast.packedGroup 6 0x1e2411692c499b341ac255903895ff38bc29084b11ee92a461908625007a37da49ac56504ad057e1f6893502be3ab41948cf9073e2bfa0afc625007a0fb41048211066a33e468283b5076e0ee412b8c991706349442281e701a216dc40f88951522348c0af841304621f649ed4935926a3ab4653c52109623e725c7c6870d4d2a2e3c286a6926b189401e80ef07da082410883ef07e20ca449a8aff0252147c2908b8f069e33646738ce916f609541da83b707720fd40f38845191e33c440f80d10b6e055c5458ced0326039ca344b8f8c4a00f41f68cdb194e0acc342825710821fdc5c786a7192234d61dc8c92994f3f4c827905f1efe1bcc3ab8ca71d792e3e3428b8e99b7336c7a08ebd204e3edc2fd860b19bb1d5c3894cdb9eea12ac7b54ca78bf61c4a5c7c6a70f0a0aec7af8f71160b1d5c3884aff8c4a00f47538b711d7a0a8c770867f0bf6182c12b88410fee53c4353493586520fb442c4933911224ca0e5c07f1dee394c58281cb29d23bca436cd671ad216345d14859873e301a0e5cef303960d1c74d41cb86423bcc7778209042205240e581c910b2079a434c6ed29d92166787875710b20a8c5b88b8f1dd521664348785257e3c84310803b02520fec077823f073e21b438785f909563c0c04f9329126a216425b88950fea104402a805f0896111477e486f860a21bc41c486d807604a437286f3060a3c24436851f1e6121a679088690cfe1a1c69a48698c4200ec57f41cb80763bcc434851f0a423c2478a8f0f0de61d5c65382a303963bac75e8f210cfe17ec310870f0f0a2bfe489844b2a21072e1f6839f169a0e7c07783ed07de0fc40a781cd03962bfc66d8cdd19be0d5c69bc7d30e7e24cc44483f695ff378407783ed07de0b1457f80ef07c60d54100888707da30c461f8ceb8fa60fda653c3ed16e23bac1cf8bdd171f0ab4790486987da21a45b88eeb073e2e3c5cc83cd1aa52e3e1f68ca690d304a419088690be617a479082a3257921a6190812905462e3c775839f00760c144368869103e49dc0ae932903a63c0c2558f14971f3af4790867f0c424af2582ce53160a2e3c77780ef069e0dcc1f683ef1a960d2c7178eeb073e34e45c581e11e2a1e2c7904b8f99d63bbc077834f06e60fb41f78d4b069635143848f091a6e350c28d83b71e2a07845c74d4b864603bc1a783ed07de339c674839f076a3bac15d8c8e9a8b3bbc6a6834a99d73bbc19187371dde03bc1a783ed07de352c67583871a663fa46a28d4d1e12146c1e28f1503c22e327f4cf211dde1e141cf8d4d1dd63c247f486ed0266243c432830299d71cdc6a58eef01de0d3c7908d4d1e121bb4099851b06063c5443481e10fee33ac5c5839f257f3bac75e85fb0c161c3a5c5c3ed07de34cc69c83d1171533ae1f683ef0f0a3fa46758eea9fd318845b88ebd054619fc3534b7b87da0fbc6738ce9076e2dea6a6cf210f6e1ebc108813b0de6145c2588f150b063d04775879307da0fbc3c5839f1a71352e77780ef069e0dcc1f683ef1d36147c78486f30696339c389839f0bf634d675e8eea99d70e7c57f4b059dde03bc1a783ed07de0c8c5828ceb1a7a34d41c38d4b0e120ee46a64b0581de0d3c1f78b048ff711f404742fd8ff6225a03fd51500fe0bf47c68ef71ca63c24a59832106823a6c7f4851f1d3638bc7758f210d0e0ab495ec03b07da105444b889110421fdc0ae86a707a25462959c7e910314126232867287d7064c1f54f8d87da0fbc37a833f06313d1615e8b709c3b0cdca694b65a4f609b21f5c45318590bf603f82fd0c420fb41f786f506320cfc79042fd85e63bdc19f94c880ff01fc31286231ff501fe1f58f4505fa01fc7c694fd2a2a412428f812b007a0fb41f786f51c3a0c7c7e68b650026006c12a8845103e22540ad84130326112c0448e409feb1a1c3514fef8c0a17f433c4fd7882a22a43514fbb87a230c27c6d4fd1db501fe7a2807f023e393203fcf8d07d60bf47eb80ef007a041c1998255108a200c03f8fba9fd3049caa94fbb82320fbc7208fbb1c693f5e7478e8307de3eee3a989289f1b047c7348e1d87da0fbc37a833b06310fae7a282fd05e63fd47368eb707d63e3408382f307d600e407794c906763eb412a8845100601fc08c8e1c80ff01640c9807e9f1b3fec01c95151fc60bcc1f683ef0566095c41e884510824a6c40f87f729921bd419d831f1f5a004c00f801b1f1a07240e98fef09563f747dd80df05763d827ddc6870d4e0f149944f8d8256055c0c98fe91c3a12040444f4587de214275ec3ed07e2531a6fbc56504a90bf61f7885105fa00f41f683ef1bee393437a831f0632004c00d83210676237c7598845107e22543f78f451d7a37f27a2c0ef0c760fbc22995489bef0bf45b28df6859300fc1644e2380ce02226fbc03d11be211444a83fb2a2a0fb41f78e231cfa147c37a893b08260c7c6fb844b0026006c9664e2f85762dc2711c03d01de237ca8a83ed07de388caa9801300361bd418c833b1f763d14717805908a652a27a2c845112a3af6208844b2579388e42288951723147c20a4b6587da0fbc19094b08acb211444a841485fb0bcc17e83eb8642532217ed5151fc61004077863b047e0fb41f783f105fa0c5ca2c8319003e3adc372860b00720a8446f8f61107a20ec1c5c6871ff50bf673682fd04a2) (ReplayFast.packedGroup 6 0x3b42b185070bda1b94376842b1f4e2cbc374805d10652cbe2e585870b1616346e18bc10e12507418e8139165d158e20084fb2a1912ae2b184ab20d153b6a769036aa5f1734631551d88c653c2a8cc5c718d954362e485cd084610843f4883b0126122433f84a1206d53c62e385cb29e153f62e385cb089653c62a9905c8acf171c2e5846f0aa512ae2b381b1206e2cd42558f7d20ea343474954ed966a3df2a74c099206d539e9b78742a9ab4e4c9ca54cd80ce4c5aa59c62d009e11bc94854af8b961734033846108852d0e059820b042617240a481d103ca157c28e8bc2967f182c28c4b398b8e17245e48dc90b1a372a59ac5c90b9a297e0578693094125ce37a831c8a5b1e142dd44b98a5a14ac25d84b92589204e00c80de81e341742e385cb0aa6204c81b80f108c64062409c4a5102503c652f904f209a2cd47fc80f11d26171c2e5905d0aa6112c83a8099006e100431086850822223444a92a119d2124421084f309f625cc41b4b35895a204a078c4b1102503b607680f10fd1204e59a90690b92204c83485c70b922ce459e4b35a0d2171c2e48b3b167e2cd45a14fbb8b9617247dd54838b9617242e684410886180c00c84a0a8d700f43f5841496771ed43d687929673163c5994b358b122cd259bc6f50e292cbe105821303cd0b2e07982ca94bf2cbc52f90690b8e172c2e48b370b122ce252fc5c70b96161c82e855309be172c2e38b390b9a2c9c59d86b109c24c6c52f5405809a55029e1c46b1f6d2cbe2e58b2ea74f08a49c6d30f27294dae28f904f20994d363eb86b104624b0e96183f6a6371f549c3930fa71a1b52972c8090fe14b0e9d38884a57f019495ec04125a54ad6485889508214a2e2e585c9202942d639b9352a0d7147c740904f8de64d3280ac13b0a253fa639b85549faf1d5c2aa4fbb88124c3a73bce7726be39727dbc06708853dfe3ef85b729313dd62c58bc29ed71e040e283b09ea30f441e28b0a9e8318847eb4f3180e24f0a775c5bf0b2a1754770d36f0e7d3b263f0875c9d871f749724ebd8c3a13bc365840d1d2b51143304e4d80be09b26fbc0991ea137d615390b49bdf0c1493c8ce69bc317cc2844ddf8c8611126b3c2b11acd37763ba857c9acf0cd40e792b504ad353603b80ba9a9712dc6744d45813202fa098c401026202543f44d438ab61ca42a94ce9813233a269cc63908a2016c2144ce98d0a123a673c687055e4c9266fc451248d336e1af827c99b318eca334ca98c7211443314ca786aa43fa3f6c84b0fd92e6e1af831a96f71cd4a414aff812e0a9c145931b152f00f412b4a9181321a14945848e951700d4017907e90b30a4c0e083aa907304cc1948305071a095a1eec8390bd2094441e929b10ca0f7241cc3012a1a21ac421824e8f130d04a3541cd9cc60ca40e646a1a68210521aac84b107d07361aa81cd007a189412b883d253621943509015254249ec0778e69069e20e418185f30bda1b94376826f1cfa00143c4483981de002c003813304de39f42f586f30f134d6c2ae84908d4303bc1cf83dd069e39a41aac34706a915b6379856f26b50f7618082ff0be6002c14543db807a189420a438d90ca20f21abc01f0541072e4498414836704cc376850882bf072c03f82090422057c7368e631c9a078c01e86250652073412b883d108a210c4208847103e22543fb835706960e3474a886502520c1437285f305fe4a6c1fd8ddd01de08fc1f683f10366397c80a92a908221a8c3c28e830eae1c3c2fd862705423a3c049865b0fd209a466f438d82520fec1f783f1073e397c80a83db1d2a4aa41dc8b77071a2e321edc39f202a0f149548e94871b0bec135c0ef047e0fb41f8826a86af03bc5bd834f06aa39a2135c26b04d220e43f4867f01260a821aac3ef29ce3a0a0e6c2b31d29057e0e5807f02be073403f8f8706520fb471788591ec10a1e1a7838c839b3adc01c8f87065237a41a58ffb0c460acc12a883d108a210c420929b10ca207c3fb8357036721f41b9812901de0f8c1cf8687039a0c1417f828705161e243c386e706aa0b1c162809b1206339c100822303650d5e7178f60839b04a407783e3073e1a1c143828b060a0f741ef82ff0d420b1c162809b0dce1bac3eb81cd06aa4b120afc03d0c4a057c190834b04aa211444a83571d5a329c20a4357807a1894190825510821fdc421887d107a219494d884715222a2c1ab82a3054a2dc4753435786ae38bc7534357873e0d5c14382850be6002c1824357873e0fec770868706ae0a2c00582fe86af03bc135835706aa0b14163839f1bbe08fc1f18687051620e404d86eb07b61a841ee83df0fae089c96243db873e2bfc1ed87cd01de09ac1ab8355058a0b1c1cf93291d86377c11f83ed07c61a1c3c58787051620e476a890301361bb443f82011d9215b4118856f173632a40688a9695ff0fb47dd41b3873e21f41ed822d0f9a0fdc4438881040223f4097809b0ec606ca545c03d0c4a0c8412a883f0fde21043fb884310fa211440f883d10ca4a6c1b980ef07da0f8c094852115fe0a941cf82ff26520c141aa83570be617b437286eb050e0a2c16382c50136336466d8a8b0e1e189c620878919ce053c1ed822d07ee220c4438825125a08040ce873f1bea114c3314ce786420fb47dd815699b70fb41f187090eae31046188ac71bde)) (q (ReplayFast.packedGroup 6 0xcf418e85fd04c521be81e855f20a513de0d98e51009218bc13081b3057e39421a1c1330dda21ba0d9c34300ba392c0d98d0d166a3aac30d84a91d7600dc76084f70821343602e8e4b03660d0c59a8eab1db24e7c34382af0c3600dc760878b122506ce7258aff06862cd402e93111dda129478c81b309463bea0d9c687055e025c30d83fb006e4a2c786851b26563434446889711220e7445f880d0fee37cc06186a71de2164c0d954ed8b2616646e25483876237ca27bc687055e025c01b84f6a88b51149984e4b9dca2bfc9888f2495ff0d0c02e8aff0c3e2cd4a768e4b006a43fc42288950822128c7ff52cb8c3e4b2a725c44b2906407c2288e4b1bda418aa7ec0b305814e7e2518eba9d834e7c2268ec095ff53f41a18b3529da00d402e861f15fe0724a7b880b108a403a57fc34329fa1a1c59a94ed00ba187c12680b30f6a1eb410982c10762128c25287932a3a0754a8c8ff30d4e0f5c1e28afeaa3b00d4a7b8b6716e6202c1df884525b5546648789192536211c67383bd25b553f61a18b3500ba3aac59a84a509463de47c080350c3e3d94a7e8845112a105428d928b1edd53f601a9530a9e3019496954ed856a0a9c7c04ec78b8e1724a784e7390ca0c02716c685013213de2e385c92a310d0e27b8ec729da54741a1805d0c3639cc71680990d0a5434a9984ad1df653f47038ded1e2554362e385c9108a2104405950caa6701741a18e732a63186c807552f80824d540b54e2d9ce601741a1861b1e0e403c02e952f1c5a37b4815552f908a225430d84ad1fc2547e2298908aa3b4c447635519912e2244406950d8fee030c353852d839214b26f7c39f1bdd53f602e94ed09ee3b1c1a18685013239cc30d85c70b92114c4848913112e1e1440694f1818607242dd4fa78c7601641364e73806a00dc98884ad1df50d0e81e83431ce600dc01a8fff26463c92739cfa71c9653c481e834301320ffc02e8e73111a225c4068847257a3c9402694fd02da072406154fd824e04e43f482431f5539ce7d38e4b207a0d0c02e93111e4a187c73992caa9e753cc1d84e73a9e202641ff823d0c3e1fa4093816b009e39cc7ff4fa79f4e40f295ec61f21fd3e9e02083432a3e4af21a1c09907fe4a2c829805d06423e9c1a183391e4a3eac11e80351d2604cc41e87e900aa53c495e8e4aa9e3172c2e6805b00b2407c9af8f589f4f0c84945905300ba08643dd8fd506920d04792836d1f5608f430f80351d2604cc3768839107a1fa41cf886500aa3e04181834f1f4e3d62a76cec705460adc15894051e4953a62299546a8970a8c58e541d8c7618e49ffcee926be3c029e1c2350fb20fdc9809380a6d7512c2084ec789ee3b1c9b584ad1d7600dc02e861d089a1044772809911221fdc2e385c927fe07242dd878527854ffe7728ebb006e017430e844d0822225c40682b701854dae27b93ff26d514063f4850110754ffe27b8ec71d82017405985c70416084c2e4861d006e4e7c2088ee527fe1e140f185baa7ff22443fb861d27870adc954539f8b96173422584530886019c700536b895a3aea752c5cb0b9a18ec31c8ea526be3b02939c5c70b96154a83ac47d26f522f645e84bca0d3108c3f4505d8b9617349e1504d81d251a281bc5c70b96406639b847d0ab13fe62e585cd0c7618e47e8cf3526be3f6a7d3c2d104ed3df671c805b0c72113430e85c70b9a3af4083954a9ee7172c2e68f4926be40327aac13906393c7e09184ee9dbf159c82c4bc39e9e4d7c80944f7978613dc51a4ecd80aa172c2e6935f08863d3c23380591c7d37b62e385cb1b8f11f42a94dbf8896154a5e0c7d5273d28d605984b489ef0174316804f2522112c237847308b6138426f902b209e0ffc04c9059208628d48318e39201a186c342802b00b618e46fb8bc11166227421584f7001a08f41208f131b863dca5e0c8ad10122f0251ac0990b8e172c2e485cd0abe37146d68a351b7e2a9c6e3823301d21ac43ea900d07fe16f42958ded20c6176430d868511de22d447e86e927fd2f0e82780b30416084c2e48ed91d8e0794766855f1dbe2f0c28d8ebb0ace3b4a76fc1d51db13a4e30f803504ad39162af81b297831fdc5e04df38dea04e41a0831c9b870ae4a024bc181321a146fb849117820a8c15a8c25a80a3c325e0c0991ea92cbe1af88509067189454b44bba9ee512c49144b9845e49cc25c405da0ba01742b38ff880bb017478f8625007a41742e385cb0aaa1d5c7e894fd065e41d4159955904ad0176827904d00ba146c834936b1dbe53f4a02804d06920a8c0b58169027207240f08fa71d2641d401b8621082254fc44b8f7d101a2cd4a7480c280bb12ec02e8037007600f47498edf1e3e158e15f94048977188483a44ab988e0dec612405da9fa413c82685c70b96104c44b884720ba15543ab8fd100ba049c09581331dbe3e9c1a0816b009a3c7c078c32f04a9017682e94fd29e2104c44695192a3a40642e5904f209a10042e485cd00ba36b451a8dbf01da108c3f480f101360274a7640f18b92172c6df80f1045e37cc97a87d509be371a02ed05d29fa104c446951d2032413c826952f095603c4a789519045e171c2e585550eae3f44827904d1be616f402e855f0976174c23e88ef1c8a06343fc405d81e208bc45f8899209e41342008df30b7a40dc59a8f7d0482) (q (ReplayFast.packedGroup 6 0x185419a861507c2022c2e385cb1bc623647f68fd71b7d236682780390c3e171c2e5851f20863f5c46c4de3a09e185430f808b0b8e172c6f1851f20864064a8b4de38c2a00e430f83e11fda095481b883f0fde187c02b85c70b9a198c32f844b0d963c7a30acde307c20524045821d0432084c3dd904f1fce3c347a1861d0076148422682450c5e410c8238def11b2010c0328e0d04c2051c1b6861504ee009c14792fd094a02c246ccfbd11b238ca6f7d04f0a42411c821862f007617242e6834519ba098c12f860b002201241519053094241ac8128e2d0821378e1f081490116082c109851f02563bec79a8fed0c5e144c6df834519ba098c37a80491f160cac73881e3039e2d226dfcdbf0c363ffa66ec62f068a33726dfce21005a3ec446cd35303261cdc4a345138c5e0914278821904261eec02180651a323834a5b826106da3e2c0a383210c2a09dc3768027051e4bf47b28e711bde3ffa1f0c4ad0ace0f8223bc8a110890f8682790590a3a410a0c8c01f0941022e329819107c213dc045847711b2144a045c19107c2022c23bc63100a24a442378f728117144c7b983fb0116389c49d888f0fde11dc9a94cdb868a098a23bc08b1c4e114c02b873726610f862e585cd27fd0646329819110da0f84945847695ff19fc34280a71e7d0f8620081910ca606cc73b83e1095e144a1f0c19107c2194c436808b1c4e00bc30f893b112e211c12a92bd15fe0acc7ac45138b9617347e843e18ca606cc73b886d0b961734945847707c24d7c2898fdb0a3612c480945138ca6144a1f0c65310da4a2c23b81b31cee011c1f08f350a3612c47a743e19e7218b4948845d1ee506460458e27005e187c2e585cd1ee6064482784770a3e14741f0935f1e6a1174592c62d2aca110a1f0cfdb202612cc2548e77200a407c15a900f01321a14a86419183223dcc0458e2707c23bb47da4191825604a46f184770dfe0642045cb251b7e3c040458cdb1ced36fe5928f39165f048c9ae4aff86520cbc0c88b2f1f69022e592808b0c0a194c30f8aff1bc600e46b3904f08ee147c6df8fda9bc7172c2e481270256146423b4b2588ce3b92045d4cd011606445928e0d1e012c960458191164a3ed419794cd1e7201943298de3036621b473b952d1ee5378ea66808b0322187c7dd84770072095442288951b7e2e447ed4dbfa9763dca045d4cd1e72019410c87bb05e6022c1b6827c8117533479c934f2792022c7808d19868a52da045c08b00720cb430f82c31e72336c73b82d11ed20a9c04b8257107a4a6c43282890be6378a66dcf39166301942f8c03f259d022e79c8653036621b474c8e7680af194c319863b0c72022c02b8e27299a17c427b939f16620ca40c84b318c6618ec31c80571c4e53342f88b251d4a3ed2592d4cd1a3117c631d863900ae389c04583210c663ce42f894b7273d17c619683330322336c7da425d857e09720c8c5cb0b9a064202bc6390c763dcc77686390c763ed402b8ea48bdf214479540578c7218ec7da81930c7218ec7b985671ff2114c0188dbf0bca17bc2f885c70b921734827935308ee1cdc28f812b08262ccc5928b31111a225c44780ed104220143f781590106199c0d3858d00ae1f544e74ea58116194c27b832f273d37ae1a2932291b3147c46c4de3869a0d7c7c88129060536fe2e585cd1bd64d7c6f1408b8c7218ec7b98eed0115346679c8cdb80ca336a46cd04f08ed144e0d984af1ced1426069816887d707840b4408b8c7218ec0458f7283233e449af8f2a811718ec31c8fb50bca144c7dd808b1c4e064423b83eb0ace3fe21f5c12b0a3e0faa23bc5cb0b9a3d0c9af90088323194ca5c886c8117144c7dd863920ba4024a5c8ea508ee022c31d8fb50bca171c2e594bb1ff2064442288951b7e104a0c8cfbb0c7241748048477011604ac6f586370bca17b42f785f10b7a49cc2258413185a223444b8191031622fc41085090a0e057429981a711b220c40768d19067e09549cf4d198b9a3462706c62f067e4ed223bc51f29763fe2045c08b00724e7a045c0290c7618e482e8f3900ca194c27b8033007639dc7fc8477163a035404545138c7618e47da94b91d4a144c79c82190f760db4319934f0b8e172c2a9863b0c723ed4a5c8ea51c4e064c2898acf0c72413c804851f08de3fe2289c63b0bca18cc2e585c90b9a4d7c220931720ba3cac706844b08ba006c09481931ff230b428f85131e85389e2e585cd1c4e4d7c70654b98c7618e4329814909ee4e7c0d98e770b8e172c2a9951d007a00bc7fc845d2972389aa8ec44b0bca095442288952a3a12bc7fc551d8bca10427dac5cb0b9a3ed49af8f2e9cef172c2e68e7686730ce494f5519a4f61ff2a85c04702d5507601e950aa73f172c2e6941ca07b4a2c776832f1f793bb63ab93529dcb172c2e68fb69d830cbc1948f849d5720144514e99823232b2436c86d1dc9394601e841090db06cc728805d10da3b0474c862d1d75029e2e485cd014e128274cc44b1d823aec725c04b252121b627b8e9f0366394402e886d095e3aea436c61f007a104444b8847056643fa27bc4f7096221b2686c44d1fd921b60d993111ca113de3da87ad0f2613dc0d9886d0ac63a343c58e9890db13dc02681b32a8201343da85c70416084c2e482bf05723a341d88e6103d221b41cf8e670272) (ReplayFast.packedGroup 6 0x4554194914c9bc30cd4195918e9b7f05ac0f241cd839a39b25a1c6f9063925de116819892eb25d44bb861694b3089c118822d14b12c4e5a18dbf1a0a05345894dbf82aa053c5774b43956e2dfc0a98ba8952f428419490bc93db1ac40748887110a205445d891b279a044249ac6bf0c2d236607486b1097d21a601e89348dd3029414f45ef8b9251520adc6b1263503c64a094310ba503b63e89480814f11349c740098012029c82780ed1d0e410c2568653036641645a184a3205503b625780a78012022c1fe80570ca634340ad861d01da06cc27b886d251603c47438f1320c6410c7cd823d007a1bb4053883b1b7d029e33f8685014e40aa078c65301da21b4004808b1a1a13dc0ad85ef10a20d7c30e8f131f8a00f42088897108e03c227ac33b063512e609581291f2903b62f784b90b96172407686f30a32004ca7840ed8972056c1f080090116343430e803b0826223c3f7888d117e17bc821812b0dd203b428386ed1f36383427a46e980ae198227acf131662359c74340ed8012410c09584b902b613d41f0808b1a1a187401d8413111a17bc1fe9059025601d40a485c70416084c2e68b3102463a1c0f281d113262ee45e28a6b01da144e3ea946889eb12e40ad83e10012022c686861d0076104c44692a10bde0ff459881231d0e4d7478984a5047a40ac8318ce9013241a225cc15b0012022c20e865309060f840048f7d0115056e7f680098012159c7ff800902b6159c77d861f047a413c7f3808b07fa12e41f0812b00720acc87f883d09ea3d942898e71094e3f8404f87e900aa016c7108615807e2362289c0090ace022c1fe815b1df6187c25c83e109ea3d9401c904f1fce0acc87f883d025608f42e385cb012e1fa402d8dc71c4113d601c904f1fce0acc87f88410fee2114405881f107a22fc950812b166a3f8434284f51ce2378404c86a71fe61e1476344f58072413c7f3812b066a05740e984b11fe512e630f823d209e3f9c6f38653036639c42538ded1fc2388401784b905664af225cc05b08a21a141fe80570b8e16f42e4883d108a210444c883b10061fdc69c842b09ea1ba427f84fb2a461fd46e2809d0971056e2b3865309ee0f840a48009209e17bc0458fe70256144c7108451005a18547d8819329ea200440e833102b5185627b8aff009239c40a4820b0426078c0e78b5480132a5c30a80090116113430e86531c4e093427b862f07c200ec0958e2d0826223444b8821101a21a4706804313da0982434c8691bf5389e54b86150012022c30e86531cba06cc6f68e571c4e00f419795049cbb022c226861d07c200ec0958413112e20844238d271cae21a619888689c5b00c4045844d0c3a0f84aa794f49c4f022c226861d0ca637ec70381b30066349c1f0942a952f3bb454b4de38c5e0d1412f49ed825600ec6f18e5713da21a26f1c2a310ca0ae4095803b1bc61bb4195830502ba0e7c0e78e609bc700ec73395691eb92a5e30a80090116113430e87b50426194c73581b300660f840958413112e208454b8ef50c5e073c0ae83210656098c12f8f8500261bd418e8cdb85720ec254bc653001239ac0d980330c3a0f8430a812b1acd21a60e7815c8c2b0024045844d0c3a413c2f786531d0206cc01983e10826223444b929b108e21a47de86530366187482786151e1a0cd41588a968c2b18bc1a2825f0546185415c8f9520a653bc7b748698ca606cc019808b089a18741f08413112e211c4028821006653d47198d271e1a52dc70683211f2a073c97740098116113430e904f001221a41f0803b0826225c4238cdb081a3c34693c33304a9336e045800910d200ec226861d07c2104c44b88470bde413c7de840d1e1a0954190832d0c2a3e52434c61d0b8e172c32984f710da4a2c786903d19b50026045800910d23bb47928fd5065e18742e385cb1e4a336e7f4951690d30024045844d0c3a194c27b862f07c200ec0958413111a219412e8321067e4c247d588691f012bfe3178cda80133bb400449ed86560cd477846158f6a084c37a835f06360c6400d861491b30464a9440098012103631792fc8013022c226861d00ae171c2e6865300121034436803b0826225c402884711b23bd408f8ebd08fa53d470348d9866a0952206c44d0c3a1034a0e88d9006237b470348d9889a187402b8413111e1fbc85a8662881b113430e805711b23bd42068897111e20143f78663070a37b470380312a452366190844d0c3a015c3da87ad007a2bfc209888f0fde198c39b87930e210026045865307c2146c43688d9001227b457f832f1f952bfe190804703c249fc76049ed8642011c77a8f1903c205b419181391de123662e385c9007a3c649a981e10b761c240b44009889a18741fe80570b922bfc6df889911b220ec004823d048610ac77884f3068227b246cc61d0b96172427a84f90dda349c1a088d91de136fe446841095ff187433f8685014e3c1c46cd0b52a2d17be04583fd00ae08643dd86531e92378c0d984f710da3974774928b047a187c7a185ef1dda0dbc4288f2b0dda36fc79a88d904aa3d6441e8aff107517be10c87bb1dda3cbc1b783250bdd37be3848c0e9bc70f840458dbf1e6a113432988d90c3a104c44787ef1e924d4c39b94da9bc3157c6f08df69b7f159c7a448d9807600f427b8ee88c2b09dc16883b087c3))))) (q (q (q (ReplayFast.packedGroup 6 0x299c54e47bf8f821efc34682a12b3202a410f474192661d0254acd5516f509be02f826e94d31ecc3d594d6914b01f432d871b02ee2292533ca6714d20f1454a55b98866185aadbc3bd077e2ec243ac85f10e9299e1dc83d114cd56d6116822314d156ce11a85d8920b24143c655b18e0a1c349b855af828a145aad6d58b0a8d560e1839583075d4fb63d987ab27d94f2602f93c8ab5700fc0444ee79dce020aad4c16103c50b3e07982ceab4f481490d844d23f9353e1de8d4eab4b0c1c42c559981565662ad1c03d0072459aad0cbab1aae0f146c84d63876e358a1acc17506b1567e3238448ab3b1bd418d4d8d8fa21f4c6c640f781ee01ca8e3c05b00b2471aacdc235045208bc55b55998d1a0a8249ac6271269565e00f831cab2b191c2204d5981ee06040394bad9b2a2eb41e28d58ab27490c92c845121e51e5e4ee879697470ecc1e483cb1745564658c82231755491692286470905563e32d90f92b1b492422792368147028c050821eab1701ac22255898d1a0a72ac3c51f1275561655c815515f14d1618393452b0708341b6558188a6420aab8d571104555fe0d38200aafb16340d389ceaaf70e14aa15579829e303a815c30f20553f8675288711fc155de1258370a9ab1f2ca6a5573883e55cc2ec55758c7e19daab9d45d27a5539609c94e4aae3069c3fc556f8c0a182c36452ab82ea1c74955556b870230625b3cb6716c60edc6484b6787920ecc5b3556986da0dac0c0827aaacf118c2a3556582ea4e4aab1c54b1e010d0e1218342a9ab08bc0a9859529a93bae1178eeaaab306e418383aeaaaf091c125836aaaa74dbc3a0554f8c7e19d249ac63f0ce51b0e3618934aa93165c0a785d327234e440cb554787ae2da2aa1c153255555062dd84b4a16b05d41178377216954e602381669947150c29f81830889277e658837b1945277620484050a7d276e4ee89df0c2d27664ec89db0c2d4e4e117814f27264db2a9bc76f036215a28d4d1a9089e4682a99c65b17d51e5e93685448e8b1bcc38947418e8a1e5c3a0523d883a3a02911d0dd247a114c91155318376145aa94c105043d51ce2a294730a7d547e1068546aa3b054c5aa5519845e05d4a8248b781e605ec20f8723116d545e07987cb045e3a029e2c1bb0b5e160a2d8c5b127894b9697280c2a5574aac39f550f8fa21762a86c01f00360412a82d3930ba553d618392d0a9e306141b854ef82f614c2a73c22f045629eaa6dc7d119053aae02d94df1d560202a66c8a11c9952e63e58595272922de45b84bea95313cc29854a38a923c02a39c17f0a2d36fe00f81b71b7d515e0ba93e0a8ab05dc20f943b8e3614ca92fc7d50bb133be677925ea857114c228919ca8431c741bf8742a7ff20b40cc53f58fb24f829edc141043d4f361c0837b191d4f2631e842ca76b07140de8516994f329c72653b3805e3d24228805b25914e7e0c2836ea73b152c3ae538f803602229c4c02f006a4222925d0fd2472113c92547eb807a1faa9c0d50f1081393631e8e4ca6bb23dc45d85d10bb2161c0f893b28fd71fac72852c1806a0304a7590fe8eb748d4227924683df1d6c33d419fa58212420cdc19f03de066a9a7c06d04f94cf656b8c4f06f630aa995d221219e114c90153179aaa0dc2829c7d120a54c26038827aa5eb1d5c1cd52ad8e3a4ab47da525fa1ea497c86a52ef80de14ec2234ee1845e1c743e88ee10bb14b3e38e817525894ace3e8927f845e1762409c00f102549a61c08bdea4570e145ec48a1909e228497550bda142467c22791a4914b107c9ce8533119e229285ac14d294541ae20f8532a0d31144229922aa0bb11f42ed84ee81bf007c06f5053a9ce1762062c7570ab503060628001018140de018903688db11b40338ddea07b11fc047503781021ffe3ff8908a05706e41d7491f925a247a16ec2dd0d9132be81583cb076632ba815cca5077e32f2812cbdf17de0ee45ee501fa566057280cc03108a601647d395190101403e11b81e2a013314c1e18c30a00b05dc9f04e959d2a104217ecf2f05fa3e9a7fccc5307b22d3a7f4cbef168a0f445ef4fe192561cfa1a1c401068511d6311847490731bb441c4fdb856e54fa7eac22f25e93f4611593da89871a2c26143138c220c4a489c6211225073603f81cc81e316240784b9180762e426b3c0351acd3bae3e38eea9e9718847a54fcb866652a27dac22b284121a631288689f0300d48074d278072349a053c61d014d3b0e1f68ec29efb0d1ca5e4f73806e10527b7c62125513da615694ee9eb308c49fa4f4f848a4e222eac5bf0ba939463128e5085130abc1444f49805e4af2545c03d15153d0e2d794729e7f08e4a1d4f3987f64caa49dc3fb127523e612088f89e6b010c9494a11829213da4cfc5c924d1262679a898914220edc4cf498987720f444c44f359402285c1e2898c9e5f1874a8f4289812e1a1c1444d4d87fe02646a687e89e5716249c04f25808205aa235c06708d64cf278fc61d1e0f00f412a4f018e6a515a774c6270ea612049ba4ec78c7e19043e14ebd8dea0cec3894287864a0a1a752c71d06b53a661468f6a9d034e54a2e84be9cef493c92c855f24a539860dd85809cbb181c2ff86729c5b01bc2214e27841a08140f2450f803605fc2874e0d8d1612826fdc5af0a2d37b632384449bcf01ac10f4de19bc2) (ReplayFast.packedGroup 6 0x4a3471f8e8d006a59e431290ff108a225420a85c7209e411c28f81b320b212043a9855aa89b5134484528da51a2f0e2e585cd00b2016c5e1528d9d1a1ed4109928d20622cd47bc80970fd63fcc827904708025a047dd813329063b62946ce8d07fe02643f58ff32d023eec9465483a9063e82b40c0352cf208f42e385cd0fea1fc442288091e9202fc083805d0dc211c4277528d8c5a3a3476c81b3009e4a323f5d6790c4a59ec3f5567f82460bb2b3ec6e109dd59ee22585cb0b9a114c227805d0386404ab3cc2b320dd3eee09581291f423eec82356778c3e3d24a018ca8a60358a498095be9e5716247959431128159d603e8196ace71ca429f567191ba2342ab8d571033159be11b80d103d1070e3218440837f070c0df566d867e0ebab35c14d1a4559a6b2c8617093a160ab33c6f10de63982b32c1c50f020ebab31d0510a3e3ff2b30c6270e1d597e7fe94bb1c9106fe0df8026a55b0dfc956466d8cda1f0ab2ec0412531596e1078584a7a307149e856598ef21df430b5657809e4a42b2ac8471f0136b62e285c11b594a5e00892969b5f17142df8daeaca70b44984565185c24c22246c5c50b821232b27d63f03a222bc473859eac9b00dcb1f92c708214a7e29a9002867b0cf494f469f8d0a5904944869eac97006c0b356498b8216fc2d785b51b55591e23b8862891b227444c88ad111a12340008410ac7f17142e0963eac8b010c046564380364d0ab20c5c50b821a1424548638b8a170c431563f813212329a0d3412c7558f60e8859eac7717042e1812b0a0958e624692a111c556e609d8026882f100c20b95b8ac6f016c21354e9908e3d2204dd29b01360a2c0d487e886071bb418154678d0a1242a1ac63b00b22234a74927b28cd50ae3588597274d14ce92f94350a6539ce1a7824f07ba20f42f98e72a3b31c0438386c2a3ab0fbc39587c2a35301c4b1b50afa3aa476422890aea14b4294a1591a8ac6f193c22250a5a14a4274226909eac6b1cc42a246798c0617ec33c46f78df61bdc3e1472d8e5a1f0c37d8546ac67191413e56318de21bbc3e1562f8c5e1c523c6c7630b1e1e329b4c16102c603f27e2c0f326d13f067e28fc1043d50063ec9400ac5b1f5ca0047258e4e1c9430b562b87ee07ec441882528c94ede11893b6923f247cae146718ce23b229dbd3b7022134de38d8d36a87705dca1d546584565192414c8292b7d58a63ea9494893f127c2644e2388ce388ab13c7cf292a23cc47a892d12361cf4b12c79f0da9588e1c392f8ac431ca42a2561f809658763149290ac37058c06c81eaac3317e42fe8ca328e6145c00d8444ab2b1104aca96178c961f0ab0ac5f904c5357ea558d5e8c6318c494856138cb6305ab08c24705bd4fce9f983709abf35cc1d98d5eab871f3cae1560fa76e043ab06c6f30a21582e3028672998b582c64a8cb107963312b05d60b1a020f3c68b560b878e0f546b94d35841e079a648cc911a6a327aae2c7cf2b894c5e0c28f0125724c2498b56098e6e0e5ab03c39b25a158163e99401846a5002336c66d0cd24c12430c2cb281222ec430560380120172aaac6250a3e04aca6e4e599cb2093a9d3c7d5274d18fe31f9554a7230ee45a64d7b880a4e426a8cba71aa20f146bd5601969e314cad0c3c518612f561dc8bd4953b2a74ad055ff8faa1f2c6ca55fd98f232042c98b5aabbf165caef49498b12252216ec68d05b9576e31295daab6b08acada4d8d8f9e36329e9c6b527a5143e396850ea82b00bc46f4f818c463e02815c77b205516c63ba85b0a73f1cd49cf53098c9e4c227a1c77d1e8535360158d4c8a03100428048bd8b8a22f2922c5b928292e765ce9244abab18fc38695d4ab8f571c92f53dd898a37b29c8c6470c2d479e9ee92daa30708bc9c8511ba2360ad41579182a237446c154910aa28f46ec8f39146a20f0adc15682b3220d57ee31f86c8abf310bc78048e5882a16744728890aab7189401e955aabef13842ad53998faa4e6436955f5839e3f6aaf9c4e1131d57c65fb9409188957be60e83b7169557b66778c5f9886317c1c38aca924f249cadf55eb8ab633ba324c30726f10b7632482dcabd318fcaf3c62b0ced579662193c318b5095630f845100b60952af1c5870f2542665ef8abf070e2fb280cd0cf2382480c80c9220a0f741ec15782b5213154161179504abc341f422991249907320c627838715ad421e272855aa10342042269086924f249cadd55df8b122d62aeec12b0a3e30b2419c83327ba3942aedc6210c3a46ea91cc61f0c46189491c55d98c9209eaaebc36f125157563848678aba731345ad83b718754e363ea938ca0f741ec154907896070df458151e7854e479a6fad0891bea429aae6d5cd206e467aae8c61b0c4248caae7c6230c3646caae6c62304a94b268a681932329095601792c904a9572e6f695c10036145a9dcc2b5277156be37f95aeab9300e484755918c46095255ccab92b21571e3ea930e9a770dfc69d52ab86fe4aaaacdc22d070e56faac8d59b2b211d063e9874107ed571692f865b261d570e32d86d4ab831ee43238ca32b2956fe3eb83f6ab7b18943f555bb8fae1b4aa00d40125f1566609c8166a277113c89d4cc195c2053c6604b9d880a100c2414ab9ab3608b41138ab8953b2a741dc83d117392a766b483b717a5299e14694749267)) (q (ReplayFast.packedGroup 6 0x40fa71ac3f107da3cec813840b1d9e04a41958e3501663d140af4e358c420fec077823f1d060adc04c81cf0186201c406880b0fd2225c422805500b2104412b8e35089659147874e1d869e2e2a6f8c5cb281537a637c831e83e308dc0f34113808256e2086c10d03e2044a6f2c7cf11062214496891b2c4a1d0a6b3c3e902ea20c269bc20d075d232e9ca8527119623c2650c231191b03a4a2988d88ad74e54a18856a991717e43028714991316e40f54bf58eea1e4a5ebd3d70221275635988b78faa4c3cb1448658faa501cb14481b8ae214423f6c6030c160c74ab446e7ab5e2dea318c4f32925066e0cd822d28790c0e0998302871b04cc1c6830287c708b469b41cd839a394a1eed115054a448a1d0c249048a0b021c5c2b7221102ee01a825729d602ea180c6030bf619d217dc6090c0219d217cc6030bf619ca163c2492c210b167809309273d0a6e1f7817d27b60a16395836c84d7508c0f14269a236476c8d182a7226d04be3f6826c825b09ac190812f054604b477b80ef07da0fc41348f611e760aec7ee8ffb1cda1a1431192db2a9a00d49dd88450f0a202c40c80c31d6e07241e2834706822e2c3188fac84d304bc140812d04d20e7c7c394fd00fd09a61f783ed05363e1ca898fe3080204b477b807f006a55341358321025e0a8c077823f049e20f4422929b050a0b1413487f5024e5542162c3ed07de307214dc26b064204bc151812d1dee03bc162829b1f5a0d3c12885e707b90a6e162826b025a3bdc163803505350b1e1358321025e0a8c0968ef707de095c1d09534858b09ac190812f054604b477b80ef107a219416382c51f590b1e1a78e7300060bfa162c83d07164a6c135812f054604b4992829b868e057a135c12d1dee0fb4a64826b0652301a135d4c9025a3bdc14d8e6d006a0ca4135429b825e0aecaae426ba99204bc151812d1dee0fb41f8839f1ec23cec15d8fdd1ff639b4342862325b655349dd8845078a3792097c12d1dee0b14097826b0536553401a82fb1d6e532407783ef065a0b1c17c8c8e85f704b477b829b006a5534097826b058a03bc1f683ef28b23e1c16382f9191e0c947be8fac85f308fc17c82f504d2275472c42c787de0fc464482f519150a6e1628e6d00fe2dc4aae8f8684d70b141638f8704d639b45b8955c84d70fbc1358ca107e20c84162812d1dee0fb417d8f6105363fec33f862307724eea17dc2c71f0e0e7c162426b858e3e1c19082c505f60be40968ef707da0fc41cf8f6126662dc414d8fdd1ff639b433f83ff0c464b6c01a93bb107a211c1dc826b19190b1e16383411d6d0b1e1f7832117b60fbc1f695131fc610040968ef701de01fc01a954d025608fc1f8824f107a1fa41348bd6858b0fb45ee812f825a3bdc1598ffa825b3e347c388b71bd203bc1f683e307de0fc459a8fad069e2f0c7368bf50572206c7fd8f611a660c8c7b483f307ea0b1c162885710d60bfc180812f025a1bac37392c497eb3e347c380ef166a3eb41a783ed07de307460f83b517b52f0e15f94fe966b0d14a5e4a6185d6139c1744a3587da2d3245bc8b7146a38747c34a3587da0fc45fa83f110362fdc1da8bd6916f03bc1f783f11f5a3e347c3834f17e5206e15c955c903300cc0e780c28fd7188c20d8f808c630d3c7c345bd8ea64ea223cd179246a147c92a42bd845a08c453042838d6a22da05fd41729ed0276026929281233b7c7f9863100ba0244b3d84791c7d024604880bf1e3218c427b8edf1fe6147c6b340919dbe3fcc318805d0c3a02fc78c84f70076104444887f7112e2034446809d1c7e0a0c81887eb1d1a046c0488f79013e16f2048c0bf1e32010c508820b04260af40f380908fd73b7c7f9863100ba187405f8f1909ee00ec208888d112e203444887f7050628d22decedf1fe602fc78c863109ee00ec7dd83fb04821fa4766901300be580a141d29b1dbe3fcc05f8f190c6213dc01d805d0c3a2cd425387eb1ef23a348378ce705120a0ca8094f6813b3b7c7f9863100ba187405f8f1909ee00ec208888d1f760fec5e1809d20622cd42538f791d1a063e12080970fd102765e18edf1fe618c402e861d017e3c6427b803b0822223493d8fbb00ae0fec6f885bd2c0608fca53826d0fd240dc0c4818f01ce026404e88348fd72cd42538f791d1a0abc83746318fd63b7c05f8f190c6218ac131804909691fae76f8ff3017e3c6431893a11c7e00c4b3d8bc30c560fec59a84a71ef23a348378241012e1884484888d0fd23eeca148ed88c633b7c7f980bf1e3218c43f59031166a129c7bc8e8d012e20623f5cedf1fe618c405f8f190fd63a3404c881990320d2476c48199dca0fec7dd8321017e3c6419f8fa10486073c0ae881910361fa44048bc3018638fc1518f349dcb02fc78c8349209e3b6428f90469acf413c82347eb817e4bfc78c4631817e3c643158edf1fe600dc97e8e8c87c3014431840bf87c23fcc25780be87c30f843f58e3e87c3189401e967907c2017487f8845112a104423cc44b089a3b9480943e1817e171c2e6811b08fe59f205fd0591fe602fc2519030817f02fc311906e817f3a3404c928d1c7e41647f994af20260ff401a9679047a43fc422884110161fdc05f8fbb0fea017c6b383e12996017205fc0990b8e17340d98479017e041c277953d20dd359e7dd8d66a0b3) (q (ReplayFast.packedGroup 6 0xf431286a0932f100c2048997204e1474290922e932f100c203840922ce45c48b991750abe146c4cb46a18d423912783c373109624ba433c6251e0d212e395836a86070d3c1818867109609ba182c133073e0c1493c9328a51b06e41d552898b861704285438987d20f941c442878e6e0a1a884c23d006a02649fb4fe3847a188c342949104ad28fe312946a932f101c2048a3722124fa47f1857d147e080c3d385e3132d3e86917851d22cd2e8e7d08ba2a50f1f2cabe52838d9612dc277526588fe19da92bd257024648a292bd359245149560178623083643fa928c9c5083e2702914d2290bfe100c303840524a24a0c6774d37860e0dac1b487b11a6d445e15b9116a4a348a44df4741845a1d02924c621121148fe35986b1146241644f552398c420abc35188a912111ffe3ff8082a4531374202840309061b844e589c90faa48a4ad989baa4531f5420284030906194c47a891b0daa1ac426589c084df18f4137522789c20bc28f2c233021d16a62d49108a3b7100c20380d30b7212d28d1c23327314686202840902ea05dc8bdc9fb16f6290a4aac95516f6257a4a7d2b3129d247e4b289590cb6256c3588405081245b420f895f16f625544ac865b0f9e253c48f9420a2db100c2028409249248a428d924094a3294452987d514a929463e787d114a144de30885ff0e1d448e1a3816aa237498416f511584564b3a884c40708123772877c6b11781265e4cb859b0b3228e24cbc9970b2a266a869c2b7292d2776394854b13b9424e2af90f0a0df101c20487750b5a15f282fc5af1fc5416636390588f33107c3cc93cea0b31014203810309914156106820503cd411e2028409208e113491f851f22d9411e92b851f22f540fe90f8453219540c620284070d761322809d01324ca46e2813c40308124944918851f22e9404e15282b323c93fee5bd85529fe7100c204909321de14848694fe383764fa27eec451244d3eee08192a69f5b0c1c1424fa187a216025d1c581174653e27cbc38f29e93e1e3ba85169ef3577cafe4f718f8615d451a4f618fb6154c3ae4f45815a128279acbf727a6311278cc38106ee307a787c0a32a5137361c28c089b0731446b5cc3f0772321a5e3cbc71b060f446e64bd5868e0e6a5d6c7db0eb92e7e5d68bd5173e0f446b54bd5876e2f5277bc14525713a0e8cf91af0a3e45320bfc17f1d053b9637985168f571ee43d5875c9dbf48e4aed91a30c36468276cc7010e0e185a767cb1f077e2c2a766c3d71ab93ade0bf85429d2b1ca439a83969d1b18bc1a487149d071ca42a14e7380761042736c0371cb3187431d8e949c7f1894a0e4569834e15a222bc45724bd38d6119950e9c5f2f84536807d157d387639a94f09b87114ca228f2e8adf15bcad74d85868a0cfc96844ff80b6100444c87e909fe537a5e1c62b26252a5626091a8946b1bdc28b486b8c0a17f433948578dc219ea25ec62d0e2902d6074822707ca1714adf934d110e55fc442891b110e22ec40a87d70462522435880e90c3612f40878685017202d4353928928cd20e62cb93c28db30ab43539287265119b654a92d08ad308a42c685d7286215a217fc7db0db219b210bc5fb0c161c5203fc07f025a082410882ff1d9e361410b81cf03a63a0c2599054842f085c5a482ff1d9e0cd41958f0f1f1a3e5a2c0d4e3174656dc5c942ff842e01fc09682ff26463c3a17fc3ed042e0fbca2c8f9700fe04b417f9055096612a482f8e83204e188c01a8e3e85ff01fc096862d07da085c1f794591f2e0ca43db87af041208442c385e30ada0bfc3c5905e8adb1edc3d7879285ff161c38a8d251a5e1bcc2c485811a55085e10b8f9705fe0d0476742ff842e3e5c17f8f8d1e1d0bfe10b8f972a2a40fc2b690550a3a074c09583210072057440e884305fe517a2b6c07f095a04b210bc56d1e1e0d242b68f0f10723b3c74181cf041208440f1856d1e1e03bc10b83ed04360fbc1a28fc1069e57bc5c6456d8ada215c435824d00fe04b425982c090d728d44358bc3006a3a0a51ad0550412215c7b8839f04223b3c0f381d314692f0e42b8f71073e15b407782170f6e086c3d7820904220d1c3c98fc101ba3872435c20910ae3dc41cf856d05460c8407782170436084473983471f81215e2b68857006a0aec741485787e20fb479d902720be15b415183210c46557c12b9055108a202c311807f025a12cc7418099103238fc767456d864201fc09683ed07e20bfc2b68f711e762dc482f90271d0600d4aaf84ad20a915b617f83ed073e2f7217fc2b320bd01fe82f840b07da0fbc17f8f971f1a545403f8df30dea3c3c81f8ecf06320ad428f832110d10bfe6e18f711c5e15b442b886b17863c3c17f832104b90bfe1cf80ef042e086c104821104ba0d241a28ecf1f8204a41a782fe978715b494d883d1b863dc4310803d055254ea2b6ce2f0ada3c3c41cc3f1178515b66e18f710552188401e832904ae21043fb8e2f0166102c126815f171e0aa41cf878b10724ca482a903f0ada409a717cdc31ee23a0c7178f0f1ed20ca494d883d25b538be74180371b863dc47ed81cf26223b3a6e1cdc3006e00f47418f451e1d370e1f883ed1e76409c3108e351c5e3a0c71f8dc31e1d394e22990369c7f026415b868506524b6c9dd883d108a4a844058491018615741e294c31072) (ReplayFast.packedGroup 6 0x506c0b88075245215542a387190e7d181e4dd88230c0e258c93c8969045644dc8378a4b0362282c3bb91a109fa25949628a390fa60e1caa189ef10ca266caac89fb10e219f2432c5c110c9181e411913720de292c2e0896923424b140d88a0b147213f430885ff0c1a181c2689339145a266c111814f034e26ec1c393ff01e627a41e682e113b11ffe01887fe90cb053cab84823a26e06c427e801d002e13942d984e309ba39740449411140a280c506895712da01f4411482da70626cc1838f068f4b16549e141f589e614c40fa933a8ed31c743b4476f8e3a0df439f476d880a10245038b7b13e11da61bf8eea87f3176c25a41b18c2217fc387906f07f213941fc84dd0362007400b855712e906c61fc83e70ed21dbc3b684e309ba39742d981b10b8213f4202840916f61e94432882d09fa257451d89f70f9e196c9564865944625644f987cf0d6203a488a482d803a005c04484b707ce247c074822b00fa208c4fe817506fe20b47da482388061014204865b2b1e436428d90f08f4b170427e897d12d625bc3e786b10cb64a923b6c3f909ca1db426684fd1322256c26e8f7f09c6155c4b88a19145e14a43e7865b255a27d23b6c76907f213f400e8403080a101c204876d144e16442d984e309ba28bc72e8a190cb6563c73b92372a56411a3b6c4cd07f11da627e8769149a1f3c51b83f9080a102427285b309ba13344b08e5d143a28ac32d916d083e29045bd89f9255a25e23b4c4e307f3208c4e58a510f0a0f9c27e83f90f4a28dc4a58a4b114a16fc45e8a2b20b213444f389610d6608ccb14886513aa23bc5e086550cb223f43b4876d25b922f62df88a507ce1ac445e88fd0ed21db4358894b0f0a26ecad988f5123608d41fc8bc10daa0ed432a89038cb24b7245ec8ef26da58a44cc91db12c11e9652883e709fa101420485c10ede06c445e896514724a4c48188d70f4a27ec5bd8a4309e6524c4bd47a58b82294494984fd12ca23f448e87a5252625342708946929b258c93c897b0456359a4a4c4f329dd251eae18a20917b294427e88bd128e13444a686b1144e25242c489bb13ea0df49e1494d938629443b785c107ce13f44a485890ba223bc47e871d2741251e3b785c107ce13f44ae894912aa1c744a388fd11de253a4a3c6b10d66256c82c8952917b06c43b785c107ce13f4119962911de22f438d80f1128d22f6b1488ef0b8213f42028409117a28cc5bd89f70e3a251e47e86b10d66278c51348bdac5223bc2e08589117a251c38e88fd0d621acc514905913c9251eb1488ef0466253447e931b0e724c044dd48bdac5223ec4778233080a102445e894d11fa1c642a381711062039c0748946929b1ac4359894793ea41644f048bd846626ec1be9300914b1014204871b0e3a4c3a27ed2c509fa294c2df894d07f2229452a8a51247e25fc47788f5260e22d4937891b133a23f445e89eb13b6259c119931f295a039c4ea868724ae044430d86370ab6112c26586631462241c9e9889910761c7ca6f48bd929a28f427e8a53114a2954528923f117a293c4bf88f3119a23bc45a88f524de246c47d888913764164518894712ce276e27e95f724ad251e11a85892b7e56eca4b80e911b2235498d81110c72121c244861b0056114402d8663128e370c48381930a02148a4cec97f11ea246c93788ef116a13f45298a3d117a293c2c488a514aa48fc4a683f90ec61dac3b389ff20b226ec518899d12ce56eca4b88d926360adc31c861b25b926764ff89bb117a293c3b78a0f0ec6295c30885ff0c1a181c99c899d079a0b844ed49ff917a293c3b78a0f0ed61d8c4bf88f5123623bc45a930709fa294c4528a55247e25344f589bb046a4a9c5e0861b13fe259c2688a3128121b6416549ff87f221940bc497f89fa294c51e88bd149e16244528a510ba122f645e905f133922f68378a570812101c9e883c5141d229627e882389be156c92b45a989be156a27ec4e309ba18442ff870f099a28c427e85db24ad13f62d48e5d144a295491f801d002e101420484e509fa02244ff8b7b114913f64bf8a25003a100c00b840509ca259c044807d09fa157e86b90e3089a43e227ec4e512ce08ac074817507d216a452785c1147a504450781b1117a1fe42af882327ca3fca210c42109fa4ba2438c96324f2170496288710ff2424c75281b105e651b4505509393364b144b181a724f21fe24bac08924512196119886492d718442ff860d0c0e1014204871b0e3a25d45bd896a948f0c1c1a54a458d6a55ca4b2c40508121c6c38e917a92bf25c40bb8a28914b100c20284092446257c20f88a5148a424c03e8965148e259a849c403080a10244bf897d148f196cac7855f24812916202840921c6157c86f48a592c229344bc88a5149d257e30885ff0c1a100c3038405081225d4523895f148a290403e865b2126563a911c6110bfe183430384072446107c4ba8a4712be291403e865b21d5488e2018405080e488a93cc0e901ce49e24fac405081227d45bd8a2892ab10142048954a75306ac99d49e1880a10244f08b7b13c94e862028409138a2dec4d75325ac4626ea989c0dd03d54c3e5208b7b13f1241648288f0860b1bb418240fb81f61322967c7cd276d4b161f289baa54f1f5c36a52938d621acc93cca2d20b227a24f1d05913c5409e10987c28d43)))) (q (q (ReplayFast.packedGroup 6 0x335c1598c2493b3171c2e48cd11bae0f3c6c449d78b8e084c2c3820b03d2037466583cf1b01274e2e385cb0b9237446eb84f31b95274655385951559272e2c38b3a8117016402d808a939316d4a4f493f8f964f8a49ecf51156a0ee455b41f5927e21fc49e88d303e9271e39194ee938b004495b49c3807e4bb24e0c70b0e06185a4dfd3091e0126ee09c834102d526de3ea86d483e316bc0dd81f09367189c38a49b180de379a337c66f0cd6185a4d7c4d1099e0bc24d6c96111f62224b1149a7852a269638686168ad7069c114856a934708cc99349a1a6660b8c79d46b58c1219143218073004d0b3e35a82ce8cdb19b48d4939e933b185c49c86729337013ca0648a1914209ba4ccc645048e189c3a692af2c621a4430b49978c8a49924c8c33f0ccf53444b946658cce1794332498d8c8e585a45ec8bd0ba9005e00b8ed88227005c089498b802e59a24c4c0172cb106fe00b81be84d7005c1354987802e508a392c0170e49260e00b936892ff005c9ea497d802e47624bdc0172b6125e600b94268d87005c36140f5802e03d24bbc017291525d600b932e818f005c0634971802e4dc24b7c017263107b600b81ec92db005c982496b802e49aa4b4c01724d9009e00b80268c2f005c30b4025804a00540b549678422409a4b2c5af0f051a8628d86a08c7f08d498046138c4e18fa189c6130625258e1c78fac92c31f64ad9481b8df6206a4afc61f1a4d0af611a82bc92bb010c130495b8fb257fa07ec01705860b1c07e492f84465522307c4511d550c4e39783128c030eccadb43a1836a56a2174c3851dc10b9e2c593c080430b9c49782e90b7222e40dd80d30042183c26884e1094224bc17385b90c02005494884b485d30b1c16182e9074224ba4aac7df27f124be125824905ce4de44db8983076e26c236cc2290bad0b9e4e882e70546092c12483cf07b224bc946898c85cf1b644d082e712a91b6636c82c705860ba41d0898892b3047c1604957837616bcb374955858e0b0c1228249129f0b0406a82ee8db3253c4e846898d121b624a9c4e509c60bba4a7c24b04920eac0dc894e92a300dca7b494f936e0f444c1494d89c60bb2163c9a5058e26da4a5ce1d0aa90b1e16389b1076a0ee41db89a113a2260c12382490b7229a406e911a929303a49db49278d62249a4a3c4e305e1250611895be925f275c50b83c314010b1e125824907560eb410787b3058d247e00a86012521247610a82de917b59c44a043a181ba0e82452c0dd1e7d222e06e82c090e31b8433a4865849609249bc46c18d820b7a17fc01705fd20b620f88b5119e12fc3cf906a904f14d479842eb85a20baa411c7490e9e1f0a3b6c5210a3e485233ec7270ca118361038d3489db00fc16044038062244a14ec5910b36165c6eb41b1878a343a046cb55188e0f4463940898ab63c0200ec7d72585005e20184e5002e26ec3eb829d011213b482c808d12b22864074801d276d02362769059002e26ec3eb808d011206c44b18a2d046227b4adf41b189da41644a881b113ba005c4dd87d7011208c4adf888313da20944af946512e113b6a16801689d7151c2a944db845a20a44bb4409a32a487415491ce880b1f54a524403811a2722172c45123ed023617289ba80470a3494640178046005c4e589af0806254404689bf12d202240ba94650456209c9378111251e038481889c0880713b44b48175011227249fa89ba85cb0224a0040238046023626f89ca8047007427389ca803b0b944b440178362008c00b801d053a02343ab922885cb26fc03e8950853b26ec0d892570a9e0224a0089c88047272c01181b105ca101c9c19059080a10245bd829c85cb10142048b7b042a40c414ec4df26b20224202896912a226fc928867c8047008c17389a2804713ac202840916f6495c00b801d011a0a8c9c2840509b602240d880230c1a100c3a982e5053a26fc92890a5023e473415391268cfb01f48614631a18611348664611889e114c90345d58e462522044c9690baa139404445d58c621754914840508123fec308463189c202222eac12301134d6491480890362153c2a685d5081226ec4d989c5138627241db8f2b130e271c4cf83b913a518464dd837b135d02264dd808927060dcc0d8837b05de4e844a889bf134e26bc294807d080e085481889c124a24f4c9be888a8113007400b80890baa41644dd837b13824e844a889bf083e01f465089cb05c6008c3068405053e4e144d190b1213e0aa48724607a0f637d22ffc45323b917564dd837b135e06c439589bb07020dcc2ea89ad1f5a0c1c9a2820d13a60f3c4a189a28bab26ec1c0839d105a26b227ec4e50aa5101e395836e836313f44b493670c62261c4e181b1226e51b417987770812101c9e889690c0e08bc27e867d0bfe55643b689f9110e162447b85d48bff18442ff87128edb181c4b4932509f919f63e8871d02ea3f820d8c63112d2181c11784fd0fa2208c89b81b1140a262c432906f0b7228242c485d511e62094496892f033205244cb85550a521db438e873e8c6313f430387d112d244dc0d8867d140a4db483788f31412234c432939306fe18c43b6486592d206c40ba81770ed919f6204840727a213f44b489bb070e19f427e8969070e181c51b858d278519f627e86070fa225a4411840508124db4479892d2726) (ReplayFast.packedGroup 6 0x2234447927b0fde580c2598f131a323f04998837f04dd024614e8091036612c47434567897211f400444f793e2017225cd37b001112ce045818f1c7d0e4ea818e9286fb0ac405d4353a5b600d4a8140eb8c0a17f433b408b93fe00242e385cb1b8e3fb2004c08b06fa00240c789ff2ab63882045c009031e27fc04583532ab63fb2045c29d012212c404580eb13fe05244e589d3036639c2075c29d01220df425680ea86fb171c2e5844b0aa60d4a075c009031e556c004808b1fda3aec4e5819301d500260048f130012381c045935306fa064c2b3839309650df69a980091d3e0df4259c75300b90df60048e070116194c14e8091029206cc72b84b313a63bea045c37d01161d5c9a9837c8727063c77d861d08a657748278f0c86fb0d4c71c80091e2600bc0c7829d01220df431284b108223a1c8f3906286fb0a741be8090871320fc3f78f6686a738e414e809106a60174229837d895a3fb21a9c9ff0f75070e16882c0834717f433a408b8416086410e8213011649cc7e0408b84160864045821d04263f042378fb1139612e402e408b80123bd470d821d0432171c2e5820b04263f04045855481d7063c02e96030cce5052045c7370ea600bc0c7829d012201740d980571cd63ca425984531f610026004805d1396022c8278393208603ac98889d881d7063c2e585c915e62bdc2798af48117002402e904f07260d244e58ed3208603ac22589ff1fda147c04540eb8726002402e89cb13b2413c8218ed303860f844eb8fed0a3e2c8a045c18f1da627640958c2d0c42418a004c3930ca613dc25c829d0122280c1c9865309ee12e40d187b5053a02448278009095a3f9a004c0090ca613dc0c9808b005a020c3fe927b19b20d3c13380eb0c363eac19f89fa8347171c2e5844b07c2154c7f640eb825610040c98009011600b411f8057031e0a742e380830ffa2004402927b0fd2207443c890d19b23e9c07581570712198c1a9837d03461cec4e78b188f6b0e4c32984f709720a7404884ad1c4112e60048057209e171c2e5803b0c3a12e47198e390a3e154c2aa844b10d912e601d80570b8e172c04584530972155439b93311216200c44a80831276064c28f8fbc8973087410c820b04263f0482194352b0d0e4e7768a0913ce37ac4fb839309ee0d14827862f15fe097c00780130546282c3da84b905722814500818f13c6073c7434a059f163ffc7388f65039e54fa3dac62f0f6a084c4b98a050761282e2e585cd0896110c6774a09853a12c404849f5a6c60dc21c9c345072527ce23d867a8f77112c0e189d6872718ac3da821302de098c007801305720ec43aa8393278e0b8c9b1439384321eec4b98371072527ae302871293af27ac8064937856a56f2333c9370ccd21b639b94470825063e4f989f513ae0c8414e8091031e0cd40d9886d1dda3e6ca728e86831f063c4fa85c70b963f5c78949f38c4e27d43aa89d71d7a3bb47cd4667805e0164041418fa09e27d44eb83210cce3e5468c862f1c2a063c02e960313e64c8c7c549f38f760864133837100ae27d44f389d71d620c8430e851f08a624ec44787ef2c12198a0c7c9f513ce275c758802d02561004190932302de098c7c582a3001e01244f98e671f22073c02d818f05723d720c7c18f100e2542333c7b5042628241d883210c5e199a504c3210c5e2812503c61d1721281615c825e940712b47d849f9803e0a7a4fac9f913ae3e1410c87bb1406580c133836f10a227d44fc89d71f0a1bd419087bb0432280cb01826706de0c6c00983190c5e49d43da821319b5280e4fc8213043a086410589cb1f81275e4fc832106560ca450189d71d69280e4fe829d012213dc43681b307d6395a500c51f208527fe14e84ad012127f63aa86272866181443849f986460c844fc89fd0c56098c00987b50426097c15c83b112e64c441988eb093fb27e419884f693f718bc3dd821906de1ed410986f506360c6400994f293f327e4b0189cb065e3c4a4fcc37313f227d225dc2af097527e61b987bb0432099c1b7837310a23b041918ef093ef27dc01d80311c0127de75d802d1c4127d64fa8335065e3ad24facef506623a7a4f9c5cb0b9a190c22449f1824640f24f7c3771a7d27b656583811885276610e82190416084c4ec49eb9c72113c7f649e98c8a19da4f3cbc31421279659f84a08387172c2e681c293c700ec0ae9321081d278632d8b5e93bb187401d841493b7047c17649d99f8238e40c98ed293af4c4477a47ad801e592a14ec7b5053a1eb4af149d380ba580c437d4351e5d0a76437829d13a62ce214ec5c70b920a744eb85890b1e2f4a4ebc5c90b8e0a745e785951799274e43785c70b92274c7ba8bc493a7171c2e494ec93a3137c17849cb8ea611ec9bb486f8b0e082c10985c903d203744e5886f13a2274c666858b1991274e2ca858919a527461098587041607a44e5886f016622e42e485cd13a616542c48db913a208cc07489d913ae17624ecc7d91b15274e1098587139621bc45c89d30b162aa42e68db101d2084c10581e90166361c4b089d791ea49bc8f249d38b9237241e78d7e90df084c2c3820b03d2037443789d30b8e172c2e48ccf19a213cc66549d3939621bc4e983cf13b2163c4eb49d98b8e17246c4486f9396161c105821303ce4a2c0f480dd0b8e2764253886f0f16)) (q (ReplayFast.packedGroup 6 0xdb4aab896a859f4c1c45a82cf28120a0424286949e1b0e1c5a74f0798e2311c1c38ace9df7313463f838715a927b64f68c0a99db34241eb8baa960f2f4c6c883c91a5d1bfe37f93b51aa925feaab897e928b4814864805b243a47f48649195240a188c227894493df27bc6768af906ea2c1a676c37b070233b218ac021062a0ec277bc14101210c3e18783ac895712ac5674a119422098a07ac02101e93bd65a88c6107a2310a778c3a506953bb67788eec94af295c56d4ef1ac020f441db8c409ddb2d849c88b4e8a1f0c341d54317862e143c18c4eeb99023134766c3d116b536066e58d650772360218ac295062a0eba0d8c1b119e518063008ecc9dc325a42a14ed9a4b246c492193b321e53b4e05582a09d8f2e0468083d11a2d1be609f86f89d872b241e88aae920b1f2c48293949d831ca45d64ebb87962fba75ac55b00fd3ac610f80169d5740fc8ff4e9f8dea55a2528ca51031d2d8e64f8b63192532466578c9096e72dccaa38cbc9d0f1f743c94e77a14a0cd451d4e71998650046584e6b936209ea558cab115bd399e2e5943296c70f445b14cd5a802335272ed40115c9395e0b08163004d38fe032867c95632ba41e88ab096e70f2c1e48b72872700d41c94bdb97be2afc1bd8bda9c731adc35c89c09c67099c13c821d81de087270dce2d1c35388670e930916f5386e984949d088138561ff8fe2937f26fc70e4e0798c2316c2cc8b509c0306fc2bf42a585620a948904b55a91a2d526fac20d016225aa6f8cb9b16fe0f3c5c443c187822dfa6f5d43b189137a61d38141063d2df61da83cd16f928061d881bd14020eb20e6c1cd02bd379e1f7896b004e02440a0837098432b2c6308c211816316c62b817529a9197630e92b50cb93746a8d88de9b932b54626837b1851371e0d981669b73165c2ca8b609b63321c56d8c5318ee0f8e1c383e28dbf1b7cb1a86169b171cc4328433786de0dc419b839a9b1300f472c4d87a9761d726bfc3210e2135264b5839887bb0f7415582b12315279e4f3910e9a7f0ab488c4d358bf218143874d0d854a478a66dc2a523a5334e348818e93c7278c8da4cd1a0fa426c15a90ce999f0ac48974ccb9886500462d4cc99816310c1ba8c209947441c8a34a178012285c0484a2f873628ba650c2b70556474a616ca55056e28b2612d1a9088238b4a4e4bcf9c3a46a47804bcd95862b241c18ad884ab43dc92d91b504aa491a5e4d0a5145a0ad452a4bc3830a1cd41838370976324f455e4ba180e6261a5cdc3c707a60f545d84b9194c601f45a84b6581560a7a5a1c77f0ef619ba3a1c7cf0e852cfe2e587129677064caaa4a539dee4b42105c3ed031e082c5294b238f622c8a59cd203219e113c9044b238d2a28e2584c6510c2d29c6538837714b52bde2e6934295eb26c413b4af39472063a52aca552102114c89d4aada1ee48d4229925a95531f6c2e34a27a502097c0078a26954f296c1bd8a7094af0dec617427d843a09f252ad131226a114483f49ef9a1227bc58c4a538ef6185a528cdf10e62185a527c4d526bd29361178a5c944b289487b4a4b9612420a521c5cd148304fc9a14a3d8f86111251dca3b22d2425c227916e947728ec229844d212128ee847845122c928e6399872f0c2d1a3e347818e946f460c93f4a358e961d440c74a33a14246cc229919e94630f6458f4a2fa73e1562516d24b20d2436c22690e48bff42bc51685ff216128b6226844f216528ae8a09581226528a6af0912c944f17e413e4a25832645e2511ca23079e0f345e44a1d8062016450e4a239b0e0f645d44a219ff20f341e78b60943b020481b87fd0bca2d9218ac3150c2d28662e58616942f14ec2214a118026280208ec11d022a02420a3c20f042a051a507c973063205f45024a0d92d2151a505c2950d2928266bc837b1a912816203836f0c8219ca501c7291945067e342819e87470e8c1604a0189720c6a2bdc57b13f527664ec8a01227a0a9c8ef4a0185520ad488e49ff8db655d24fdc68f094115e62bc896693ef26242c143a987520a821a9c09906a5279e15989e38562450a4ecd10d23560abc8c249d7a312444415791b88efb06f4013449d893a1df4b2d84c893a7063c00493dc939f1f7c2d985e2939725d44e1c0fd05bd209e2318826936301b40348090933b051437f8b9a9333114c71f408580c60214030829c931b010ca70496f803e05aa49cc1d9012121b605580908de34b2485046ef8e1e20fc37785678de2159a41fd60b0e1d09463118250801300244d8482380124bb240ec0091385200600489988f8700244c647bb8012267217fc00905fd1ed600488228e770024787472d80123dc237cc00914691bde0048de88537002414d46df80121cb2333c0091685028e00480a28b9b002437b45cb801258c22e4c0092b29171e00491d48b3b0024763456780121b7a27bc0091d8512e600486f889670024a3b413f801204fa1bfc00928810a760048ba0843f002449c421d80124d2a10cc00912dd084e00492ae8417002497b41b380124a720b2c00902c9063e00487c28123002410f408ba31e0d3c8bf405d801226c4222405791ce1672004c56700ae112c045840b0b9a172c0048fb7201a343427b4057811600240c7821d0432082c10984b90ace119c23f900d00ba015c30e904f20860244aee851f014e) (q (ReplayFast.packedGroup 6 0x127467e8be1157e43240908e2f00fa097c27390c917c21c6490d8453095a47f238cc1210cee12b432189448bab50dc24e84b113c514fe29f8f30893b12742ea8fbd1c7e43222eac49d179a175229fd2b910aa14fc2a0864d269d127624e871917c1127624e94370e321e6409090c9232a486c7178453005e3d2408391fd108a128c725880b241a351489447998e3212743cc84e7178d1e663138719093a19dc3218645286e2f645f48abf17d61f548649195237e4814017807d089e47f490e84af0c4644a487f883d258249ec85a826e8e3312742ea4669824243248ca921b08a647f472582b122511756a1b82528acf08642e589b28a670fc4530449d93da3a0ca1b849d17b230545618a6f00fa42842b3932d0a661f843c98dca8a6701f4299456780fa2f64a1b90a10dc214ce60b87d521ee0ad47e8449d9d0600842b387ab265a33f43348ad514b6127456b87e11d92171c3948ac515a21e646c6449d84664cb43d5962911e6234c1ea8adb175a1c1c55487190e521c945678ac515a24f3c4e3817b0a66175456684f1083a12745694669a65a1eac1c08f2507aa314a2b3ce83286e159c7178a708acf1d1c741802100fe19a42b3862700fe55d407582130e2a1ddc1dd8ac694e30cbc85046698e8e008403f943714e2159e3348eb10c4e01fc2b3871494e3189c03f957501d619dc10987150c8a1ddc5078a97109601f45384f2595523c62741ccfd286e047c4f14183858a09dc9848279030658d271fce2f17da2f8427395330cf6486a70ac6b31781376632186769b9730545378c1b18162b0c3e5807d1fa2428415a90f69b1b133c5664d81a1360acc8674d7da1ee35ce15990a0827b04f418e4cfd9f622f625e3ce2f21912edeadf83f71b1a3762584ccfd077234ba499cbb71ae60f5c5d240239a32008c3cbc12307e2023c276c4df05dd008e091808f13a213b41cd83210246023c23e846707323c04151847308962df44e2802113e20dcc26f84dd05de2f5419d956120be24cc011870d0e0a0b0416982d11611008e09182ef00ea1e5c011808c92673a0c7d095a3106612949129233246a48bc91691ef0c721bb470a47979b02256c80244ed80ea048c047847d09da1ca42339047072215140b8820d040a00844e28797008200fc26f84dd09960bbc384837312660cec0f18943153924ce4ad940120d113b6091808f08ce271401089f112661c0438483910e561c1c58382ef0dba13dc10f903f09da38fa583c72b208524ce091808f09ba24cc0918b7d20c63c94047837300ea137c265906f26262f1c5838dcb280241a46be8177159d41be0918933011e137c17784b120de0b02499c123011e13744994ccd8ea2172c666493382462df483195610246023c23e8b7d1e4a11cc74183910546112c03a84df09960bbc4998fa1066a459c8b9851b22e924ce3a8872b06e6161c2588932a0d34f8452e904d162124ce1609069051a2dcc499506f851a30da831c123011e137c17789f10e16119c5be80210e0625d451a90630d220b4433e89c0a00b36045679401200a35f2831d06305813e867a88e8310663e82821c975208541ae16a91069adf521463f4bb787960f245db4d5f9b4a4f0c6b74d579aae0efc6c849e7a956357c68b49e393c60adc4f3505f873200fc59882bb1a92417a834c28d05aa0b443338370a0c700fc59889c2961325d416f829114722c2282fc0fd27e5416607e86c092672a744ad93c31aa24134499504f8082077c0ed8822a08f153478043dda20e0f726b1c3d11ac52de635986b116f1410e7f68218999b1e0c51a4b6da3de48bc916830523ad288e5118ccd19660f445b64dcb8faa1f246e54b73841a2dca81fcf91054140f6623940118d92c8e3dc8b22a0631b9c2aa4ef7863a55bc333413d827a3bda813c6b90ca140360d9816a9fff1ef43d7875c9ff71f8c3ef871086eb2b141ba8ac89ff33ed425a4ff3a2c2466419691ea9fdb09cc33e4fe79812500460a4fe39a2650046804fe18f1e1dd44fd84b49faf1bfc5bd46f98af21be27e0cc192c26302a7decbed24562afa347c7152ade172a345c68b0d1d3ed64fd8e0d0b8d3ec69348abe9b9b08dc9c54bcd979a37347d6c3872ad537366e68c509f572aa41c84f9b86e20e4213ec5c704f90f661ec83cd1a1d3e5638382189f231a443468a349057171c1c846df90561b7a7c5cba728122dda795cf2b189d2bce1f78af29f0f44fc0e7917494af295c6294b9b85222e6a7c2c72b12ed3dd630185fb0ced3dc662494551889125e39987351472125c2244f679e76599452f41a38c0a068a5f9cbf306f62b02611cacd18460dec6224f65877230ea639cac707722b6a61bcc37188e0ee46394f5d8c3e4b0271fc021010e38fc30b4f51a46220cc8d849e193c22d72795c65b18a137a6480821c973709cc30b4b7d80264d525b9c20503c5021600c80848ad716342b541f58b1e07d25b3c7711f0d09ae010826a8edf1dbc5b3477b97362dca3b7c3c716f91afe3e9876e897700dc25d430f8ef60c3a24ec6bf093913d637a84f48dfb1bf46f44f298042185a10ec267043904be11f812e9e2700c4a264f0f87fe44222fac687247113fe2fa84fe8137090404d47eb856a1faa676c735262d25e6125897892ef555c4bb4315837a0c52583cb0719da0f2c1e88b86883f312420f8c448d2b) (ReplayFast.packedGroup 6 0x137c2ad826098e731cc1c38d6a915322a42084cdb842a37d2602cc8117cf50046294be597ca314c1e38c1a96832f9c6028b41163130161c283811b1d2fcea0281ea867b013419e4be7983234241c38af896830e0c5a04be587aa2f761e78c089257302461883bf18a51cf6495873c94e300c401e909a8beb336c53844d98bea1b8426c809d05c62f949848bdd2bd917d626c809d05c64c2437086cb0546569c90d90c9243a47f490280312ba217d48ca8f4b21fd17d615c82bf0be92f963f087ab265a171c7194bdd89b21b8404e848315cf0b8c98444e9863e544c75b44d995ce2f743f086e10eba1ca43d5932d0b8e3ffc04e8be509d213649bf85c919dd2f9625583750e12295c39487e105c637243e585950ba223bc45a8be526fe33bc26785c897cb120c26a841d17c7308c79a93d317e52f7657386e11252137c62f8cef099e19a25d8d1e5292e039c5fd4ae7813a1b84365890d8546486c73690c9243a46fc8fe863b057e57442298661232a53a44864ae380fa2b02556c0d7019225fa529cc731591293e42583748837188c20d825680e301c44bf4a4b94be0b021bac375180928969c090fe8beb47f4864921d225217d48e74a1da3fa56f48ca493d927a2ec458f83b71619276e3168e4a8a5f1a443c142fda40648848e082fd219d027604e84e50a5d19a68d48d728a5f251c04e4459a982525a12fc24915a6270424e418b84e22982039c43500e5027612f809d08b20984334870b0e121c0c5f48abf17d62f945f787d5045e1654a5c88f311a623349138bdf05e2041c9e18bdb0316102c9488e4b1196013c5258193029e43d47ae8b1d0de1062e5f08cef083a276c0c9818b2692053c87990ed0a5e2d145f38a531bf5276e29284f125723cc4729466597d250045ef426188b2027412f83210cd21cdc3f087ab265a1c2c76485c70e4e1ca45ed84e70d964324717844b0cca2c7479282608eb72d145f783c517b919a604e8be9157e2fb44d68bde88b3194c04e86690dc21d6c2058be117d22afc5f5822f0faa17644ed88f3114e11642688e2e8eb728742688a1d023e1b8404e865313b61d6a50ec6e105e1276e5f48beb17c608bc9d5475b95ca2b9c57187d50d621b549ae89248df3465441991fc8cd302743298be9157e08bc3708beb24be23d448d89b70d62132c5f142ab8df2024204ec09d163a0aac4f143558b3a185a155c4af013b027475882ab04be276c1aa809d1d620aac04e8eb125fe1c6204ec9db0e6e0274334875b1f7a2ab23adc9db013a097c1aac70b25f60d52334d0c9243646fc4a291fc813b276c334825f1d061d6c4f18709013a28745128adb079e2b2250ecfa1291d1d6e12f866913b64bfc5278d7d143a40fc2258f7525fe35f401082b3200a1d6a81fc44b1eea008497f90bd200b190c4e04a4f949e467a50eca6105860c84aad917f143a041c1784e83a43a4b9c97f82b32329394e2688d73a73e1104716864b06dd34368778b5293b734348218d73020e3a0c4ed8b1d1ca62ab474189db163a34346b981071ca63ef6ae891171f7a40fc82384532009394e864921b243a47f48df80592ba2394a6b9ce831a1a276c33482ed0586410c58e8d7320be2ab65569062a0bf417c834cfbd207e114c8235063a4b643dc91a91c90c3a401282fd5d11f7a445c81f8fa7109e22544849047856e44ca81fc2b721054016a1a89089f7b0adc8a04fa1856e292a6b9d0c9243647f417e91be9a1b34fc4edc9e31d060d5608f8d0d0cd20bb4161825f13b60c841aa84af1ae50d5692d90f7239246d4a0a83551f4d35ce6b982b3233e46cc437917e93b70c84864919524361024a0a8eb1107a46fc93d8fa70586276a741c6690cf6138433482f0949f0acc91a46c78d8e3ef2334c669163a40144f146699f421b84764872b0e52097c385932d004238e43f0873700fe0c84741827d149e21540078cef04c24dfc3344e839f421b84764872b0e521c9c12f870b200a1b2c4f18261001e3a0c2238cef26fe39b2802c6e11f42097c385900509be392a802cfa11a7e097c764872b0e521c9c39b832109be19a49bf900519dd19a636586690cc93e8681f8fa120873ac41554fa1a07e1b847d084df0d962c747368c5f14560adc5564e6da192486c8fe8453237e486c8948e6d23f940fe69f8fa0855740fc15b82ab23c540fe88f82ad22853e867d08d0d9d621c6638c82b31a191c6638c91b49f433e844f14cdfa4b6337c87b4fa1895e3e827dec10305bd3e8653086bd09be097c3708fbd18be24a4677939f1f420b7c80286031a6e1ba2802c4cf08813ef63348cca9f63296c53f838714e93e869cf821526161ccc1b74f25801e3a0a527ca4f09053c6616f8a609d630b445304e83890613542244e3f94720daa6e5d5692545363634889c09a7f18bc97d4cdb855a0acc8c04ccf8c3a18849104ca1806200ec8464bc78cde2b4e346869104252a5e6508d3f225d04de2999539252e04dc09a811d289d29c666d919a87170e2c667919a938f0bc4530811705bd0e2e159838a9367047c1ee49a38b16526c4d188ef03ee236c99d4165822a05924a2c63b1b85097e12f84df1289199690d90c9232a1994a019414928b489c12f47ed899630321bacf1906e91e6616a95888e330ab48c345d5a78e006c3f6456790aa4d3cb10449d8e9a1d1c2b3425f8baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2942600cac118020e1c5fb4f7986360c5418c4f6596fe0e1c55940b1836e02c24fbd015037627da7a5c013271d0aae29c853705552b8e009831e837f06fc5714f4180ce119c9ee4f259ef22d5278cc44d21753b4e86e90eb089a434270dce1d1c353b3e007930c9d8f058c4b481de9d87260c5d14ebb8f3a4e626dccdb916a91f4600882628e7f1f4439f4eb7847216d4a2d4eab83d24cd47694e838b6a4c4a736cc8118a6321c4d68ada9ca7032406b802699eb33d468083b7170137ee1d98b4c99cb34146a983bd175127de9a390150c0a27da5d1c20f040e078a5bcc96f02d625ac09c8370874f0fbc2208e1b0b9238b4221860500d60e9a586c6b10d6635445bc83d119c9180620e88d88b033b3c1d983cb161906c60d88581174618020d8cba30362160235ec3ab041a1af25cac3b317292db61028dfa860b0c144198b6c97f71acc3588bfa9c7313742aa4dfb94a2150a0efc1df03b602426f4ce1d0dfa4ae24b7c01112dd363e0588968874f02441d3813c9afb25ac1b84d69aa3e15fa6abcde904f535562a7854b088534964e182ee9a433dac77649f5947227d22c5cd250b163482695c5890b2a34aa669c2df05dd2c265848d5707960ecc6b44b5596aa31b258ac5951b612c2e5768afd07722bba584cb091a112c066408f6518991b7e133885501de15143d486de8df73dacad783ad07561bec9da48bd96022c2c58b88bd162932d66228be7845e43ba5f2cc2915aa31f4626817509b5272e0dd857e92972b245a79565183d0c3e4a58398843b542410e430d861e0c344e546fd8dfa56ba0f7c47b03dd2f6e22995bc8dfb3dac6aa421d84f22bd437e821c860b46bc8c391ad060a463a528c7b10f721ef45284af198322bc41c38d02915322a43514bb186460cbc77749f9980e2d241db8c088def1a441d289f90ded2b8e4c48584957b166c5ad4a4b94c21b7416f4a31988631841e78be0928b544c3c095ae92230024048805d01fe009a436c6430b791af642c83ab041e1ad2054c0a910d91ae635292e304a1037e00980de8c631ca49ce420b8c62082c55b4631879a28c2308c6f510950b9617286110c61029627180a48d6f14dc3964317a192363c8fe4261945a17fc15490a4814b1ae413083170e56212c3f080a5080e05f44b9865f0dea1b742e383a50d6e58bc16046b784c20c5c39586b70d73098418b884b014a101c0be8973042a1f8453086dd05be0e942e34317814a0dd40528261062e1cac425840702fa25cc32f86f52c5e1cac425840702fa25cc32f89650e56212c3f086b705820e9436e85c68d6f033406d897e8cbf1adc27b44d99de60ca47c1431784c21cdc370865f062e029401084d9157a1adca1b87490e0e0afc13180110f6a086433e84311fc1197e4a2812c862f1b8413087e1157a1adc76f84d90f0a029436587370d7a137c26782a30e92332c27b8f6126560c5c35289110fde197c2dc80dd2606292c25a465f9fce05a4ae98ff32802197c589863b229d1ade01086b70d72005a35ec4d90a66298435e84df0f6a332c7f387750eee1e3c65a8eaa957b029427384df19963f9c4ef9401183e2b2453a8c53154f05d449f49df989a0f2c640496597ca2f6475d8bde814b09843f080211c72029442584070e561c24183820d040a08541a08eed03c62ab45b88f18814b1b8413080a50e1204b41f68737128a137c9bf84cf09ce295c6e48aa71846294c3e5807d209925160778e17128a3f32218c4310872154a1abc07d04664c7493f420b879e2af2052c2610e161b8401087091c72029417184d90f6a1d241ab896513be0ae412c8a571b921f2c2738aa709be133c9bf85531846082c8268a2980fa294a105c7e10042082c1d588590cfa10fc3be49df89ce1c2452b8dc9154e08cc3e585d911de23d4983926f176202cc160828109be133c9bf8c23251e0b2c571496585c609843848965057e0ae498886e109ce137c665932b13be28a40e4928d14a629cc03e90c1216e42b46508fda94e72a0453a83b914e5259626c86e104c2139c0108e390e061c241a58bdb05821a444e0867d08c6332c2a989df087e10e40b081631ece009c25a829312c92f6e27384df01ba277c665435784c2139c0108e3909b21ed43f08709067e2f6c52b84ab1b922a9c2ca82330ba61f2c47a926f176202cc16083a50d220d5c37b4bb189ce2a9c1198bb1021e1354073937f1fa22b025edc33f0682098426c80211c721ed4381870909ce137c66589df01ba07ac16085af0a5f0e9429749df9dd6334c6be8be685fb277c57040a584c2139c0108e390e1213643da875f014a295c5ed84ab1b922a9c2ca8dfb0466241447a926f21a6133c61140a58cca1b8413080210e1238e426c87b51ca6298416187490e16029469f8a9705fa1a444e0867d08c6332c0c3c2b71451029627380211c721f841c585f516e20e9405282d3041606e41a5867d02c20a7402381dd001225a40c34e539dd6394c5108bda9ca750045108bde954f2a9c53a4e2f80fa2b226fdc23327e137d6343841a9b1f113c902493392663b1a669ca7514c60f445404b7196e2334c3744a87950a500454342e5a4020b94860490d8d0e3d02130c4df04c224a49cf855909b10986370826109be1b2c4864d7da8023b0c3e58c1f00fa515a486c55b121935ce03e89489ad729ec03e8ad484c3) (ReplayFast.packedGroup 6 0x16e41a08349058251b4386870502c2058c078829105c210de79d84b485230b049a8941905a6008409a89a105de0a3c1688291004e185c3288437087a13ba4d0c2c101e2268425a40f181ba322402780dd0b7226ec316929114d2137c25184e12966116c98885b128da03c4160856d28320b4c0108709175a3e4410c90b505a219f2078c2c124c65064177946d0a8a0b4c010813505220b4432883710c2e24a41cc8705232a47a419480f099a7554c959410f821e479454d43f78d66571a15ec2bd07ed1ad615d8cd285a7037431386e11a7a51f437090d11aa609fc1608d3d19120bbc169828f2a9e19d4180802103460d540b1816124c61ad26a9d0d105821b8469e8301046e0b842dc8eaa9a7b1f6c69e823705c2491269ec6e121a209fc3ed93030582322485e8021026a0bbca12829105a20b5439282190c0a190c335935b0e121d543a989f706aa212cb398a4f01e22f946b28d531a7a0bd48f44d65a8020ecc6b250d1a6223222692c2b91a4942f631480dd08e2595c64443558f221e3c2e58354944b00e451241b5841e06d435a50bb8dba16e485d4fffa0ea3ffa85dc2e30ada506410f84f701ba42d60f582c112de0a8209ac4e3026942ce8d480a4944b188c5124a1993d618bc50c4f7f8c5227a22dbc79313d618bc4b641359efe16dc09a931305e13dfe09a85b71e8b047c0f54a518a5e024239dc4cd14bd04d609a8f7f0bc21f7c2db93030f26129c3b981e9099a3d1221fc02114a104d609a8f7f0b6e03748594299853e0a64301868d07e2086214ec66916f504d62d88f7f0b6e04d485941cb91ce00a40e5413589ca133426e8f7f0b6e032c2b69419298604d402380210a9625a42a3829d2b1610fc082898313d504d62db87df0f261dcc7bf856d26a250640ec84e50042133426e85e10aae1c2400b87532a16548409a81b30e76110c16b86509c1300d4704903ea16752cc25a50b1a9ee505c5c750af8246027284fc16300a52d9610781b916c9425e0f58ca31689424e0d3939a927f263404e48ff89ce023a468c7cb11a224fa46ec8f503f64eb2468c1fb28d120b6115807d0fa60e1cb1593b6901f03a4947882d101d07e638d876309e6524c46888d311ba23fc0fc933aa12342443ea94daa12331f43e78c7ea11f555c1b586f50c2d4206343828a949f293c5e6507f806e4dac9fe507b8aa628363948a0c907f189c41f506f8df2418e151809c97cb499c90c4b559b922f9255ecabd16a9417e938810ca0a7023c04e50478a360f6a821c5ab293140fe01a90fe9dcf00bc7734fed8f161a9a377c75308f61bba4f9c6e113e5362e29a8d8a9faf10e42a24f8780fa39727c2d33309693d962ad95670aa93b0e62089d89d7b156c87a4e1ba612386a57cc081267e32a2520ca4115f208b46844cd5846e07a40b0816301e932ee59183709947440c7c34b958f3e414a520c22f046a2bba4ecd25b172a4502307ccd51975181e4ec8ca30c1e181a4f2d1b708a2469a3b7cc93280232722bbd1b1227e0d4c92645398ede15dc4f283c08a5f14e452044b9897214bc0c74df1802649d20d1c1a32865379e6648cca81eb03d40ef4c419882332a5b2cb6505bd379631193b91f0137365d68714972b2e548d94cf589c20f825cac353249d1dee67a877b07922e526dcc011038d16362c68b5e8e874dbc3a14967869627e21d4c34f183902ae05589670d220ea26dac4430882003cb0a4d6f8132519a620cc411e5527864f08b508dcf1b9c9684c99879232625b5c0f716d5353e316965697032e0464a83cd1a01335e8ff876d22bd09a6303826908a6328a4f5c5f913d516163c08584994b3f5c9684585a94212942c24ba589a2297a5c9c62d1d791ea63d4854696d755dc6f3477b9a9e2e921ecc77b07b12da65b18b6b079232c25b1c3c707a62e921ecc3d916c5279665283bd16d102b60a180ac8aef2e4c1e040ad815a15dc4f24cab8cb63792620d4011add2c6615b9112949b0af45264a9b857a2c641158a9a96330af45268b18980f0ed41e78c40923b180c139949d053e24725b7cb6f19ae0f1465543d987b237c2526c233149903c65618c0f1822304c6038c1529ce03c2050c0a102092f9e6068c1517ce2b0a52cca59156d2c0e5818b109abb14748fd4d3b8f621a52695c5bf0b8617146da4abd9b722af464049df8e0619ba13ac27512ed21664ef8c148efb0eac42c877c9a53063c328898893873d9460c414785be051c4e14d23980e306c1dc8c089a1b2e8c058458b8b1634ac697858f1a5132be8cb95bd23fd28266868a089763008476144d997621362362c6c51fd930861c78f8486a70ad41a947e39aba32ba24cc0cb093107be37081ee8c631f8c3184a1181a237322bdc0ad0af510862008420941f332461049f78dea283a4d3d4d314211bbe31386ee90cb21944d3458b8b16348a2c6cc7b0b1a31fa37bc7990ded17f64fb85fd268d28e606e953886170c2c51c836f12ea2472686c3871a75275e5ad8d0d16b90a9615289d69b1f083410a8d8ea02b07540e99100a00b261c0f44b9387a61dbc1dd8b929abb0f1c1dd83d51ab93fce06f908a97572eac1e983c9196d2eae5b783c717553ef606d80529f43336c1b64e5d9cba2b7a37bc6f7031d0e56b03839497430c6c18c8141266d0f063b78cf30782324a528d26124c62e840f447a98f52)) (q (ReplayFast.packedGroup 6 0x38e42ab47e58d0e1e2c4894797a6c60c0471f46f99e1a2d7a338c7e52931182ea0c93510431021e3388f7d0c16021a338c5331efa182c07782670f82086c35a84af0149182e06a8532852f5494838427f8ea620fa043d357010b0104091808f010e09fc2998085052d09fe13f9311058207740ec84d58f2e207213fc041057609fc0919263195a1354276c9bb06d11356091808f09da0aec1a8827f024627c483a808f195a119c22592630546008402083f105aa132c25a8a5f09aa39843d887a7265a34a4494812089ab4c44a0f940d2c420c8449486f8852f010409189c5195a023c13f926106a217ec53084d5052e3e1226ad2610bf60bc426a829f1376599452f84b48bf7292c178427f8bf6048c13f904e8bf74c44273808f138a413c1f887bd07da14cc05782c1054217ec305870f0ce21d4c7ff48499092336249ac5af03d5235e3108fec90133d2cad5855b2a72018c030823912711f8e49a86270de625c21dac7e31012343c64f83b519fd20263c28c9107860f3c679425f8dc22b4c12f84c50f8b0b54afd46a989ce1aa4564474585620ca441942a7806a0a9ca3c414d829a54745a4414d829a55e236bcc0720491aa66278cb518991a06370862b13d116c63938733072d16963b994128b4705dc11185912126053c36b456d85763ac2296d2db108a202c41e92a1006a1a1404c8491277a030c2ae852c8ac3181430189cf0bc6169c3c1453186662cea295c67b26ea0292283c463235110f603292d48863118c54a413191ae080409885308713187c7a48451071110a630f845100b63b9a0b2c1651fe50c4e20881e911210b4e76793c68443091412d8259051e0c4c5cd41ed82461aa20f4c09724ee20243fb8ce701860f145c7411382260f5c0e5c3d11811044e5a483cb169d03c66478c95193e32745418aa715b9035e313875306aa5982060c18f0f6a50e40f640af81ba03c453480af240644bc01b82d3244210f415181c90182035c44b880d108e25448e982b9233616e47a481eb2a5e433a06bca6905a603c40579203199e3f4c91080d7087a008409a8f2f0822433c225844d296e48246a1855b217613bc7a084311f2903069018037199e041c060880d112e048c9958410815f29a421e80f105a60a8c3c281c9015e480430d80dd224a072c15c9191085202bc53480f101ba44940e48785087a0b4c900861b03960ae48c88035217607a422580d7054604d40898845044221020f4c0af14d203c406e912505a6480430d843d05461e140e481cb057207a48c88429820e3d720e5d12505460b048e594b7039642c20f4c43d14d2035c05780dd03d203c489282d32402186c15181350f0a072415c8113217646444228841006a088640587f701861a9c04980990cfe47e42dc84ef1912506493193bf0a0d07a6078912505a6480430d82a30f0a07240f486a7171e1a942f591cb0d9e16e415c847d08c607ac8c890c123ee05247ae8f49021659dc02d883d1dce2264a93842a83d303c489282a30392245c48c880b108e044c16091cb296e53dc0e5c02b2181044e07882a3057240fc8c840af81ba29a41698ccf01ae0a8c09a87850392044c89680371aa6484485891d10b721a4c057941926a2498c0f5921f0396223444b88931122226440688e70fee030c06086a7000a17ac34081e90a0e0b4c90f8785039215744cf93032cce1684a6c87c511aa10a490341e981ae16e40f59263283202bc34982d3026a112c2ad87db2606141a0e5c0371f9a3ce4208851b0896485c2ad94c30eea1ed2089c11321a20b02089ca6905a6333c06b82a30f0a07240f486a7122e225479781131aa641d483e411383d216e406b8a69087a0b4c010813528324d442b6926303d625bc08994c31eca1c1c10c86030a56141c0e5851b2415044e06b843d2a4225bc53480f105a600841518785133e599ca06811329b200a4172891283d31a04342867f0bd629a41698ccf01ae10f40788021054604d43c281c90ac216e4a0c926303d614ac4b795210a36168c283855d133e06ec9819667283e503408981e90f8a53642948029009a0b941108411111a225c44988911132203442388e70fee1684352925f11ea49bc2d2912729be41f22d2d07f01820014071811111aa10b47a491928b4716c4a61920a8ac31a1433f81cb0b7214ae06b8a69087a03c41698021054604d4a0c926303d6483c05785072a42267cb33940d0226536402682e5195d072e53482d3199e035c21e80f1026a161ca0c926303d625bc0e585070969072e3c281c90aba267c2d181cb2819141ea618a5f272e3d9426585471ec1035e534843d01e20a8c3c281c91f8648747df91fd0c42035c06e9129006e354c2dc920d243207aca0f899f24262f9479c84bb111a225c4498891239e22fc40688e70fee297c06180c10b46169435386a50982002cb1485610faa17cc356920511de141c29588fc81af0b4c09080211d82035c1698ec1024216e4a0c92630e8a150a06bc0d7019250e438981ed0de63b826a9c0991ede505c9fe4d3d88c6156a5d6d075014929a6534843d06e92ab667993cb1a0d29a621e8bcd087a008439587070e0229a43bb87730f1e25b45568273175a25bc7aa93110d2a035c85a4aad8e562ab49318406975b07ac9b294fb21760bba534c7db29ad26869d8931e887b16e4148d31301ba) (q (ReplayFast.packedGroup 6 0x2f1a2c9c0592ade17322c1c6e91f0914ce10a95ac8153016405482a08a5b08ac9f344d984e6298213ac64d04e9041602c9521020a403222fcf2b18850fc62688fb487df571432d8b9487db1c144d243df8cb6334a1cfc01306221a521bcc0590d1d0bde2238609004d0a2e3798cdc80030e7c19486230f161a1c1ef887b10fa4a6c421828b0002095a137c059199a1c420bdc6212a8a23e2096c63d00be00f411f862107f639446c4812d2b7a556c44686990552226493d883b11da10ac726826f05960de417b817b10ea3a921d4c07501390e4e02c8e66868718a4321845f0ced0c663a9809c852f0e04658424f96d22e02111c32f06460cc48a4421b87c20d2a108c22b10525192104c63b1091055e8de9329238503be01082bb01b61df2043cacf00ff2abc0aa8ac280b3088c1048211049e079c1278533054638e41a1815700fe021c1f687af07de1ef407782971b0e1d74316821b25222af4009898f0e020c7c1ba8f831de63f3475980591c2d0a5e03f821b1d6903be1a18fc7052e3cb41278ed502ae3c5429982a3068638e404383ed0f5e0fbc3de8d870e1238ec077870106310a5e1f68eec849f01fc6a7808684370fc44a9415780fe0f8404340ef810e18b403f8e4b02ae3d24422880b0c3e00bc1f683f100b23e7473181d129ee38247ad8f3b1f2501667a4883d117e021c02c84a3010e18b403f8e4b1d124a4400987b7042239e42c18ee51cfa1474722405982520cb47a48845103e187c043807f0c5a4a44009802f01de01643db82111e1e086c816858303a23b940ae851d2041055e01780ef010e01fc6a78e39047e0fb41f88edb1f463a3c1968129049e20f4422881f1016088c83281d129ee055c6a68f7b1e7640ca111c4ad010d086e251808683c728245818b2c80ff021c237807e839b088cada8a5882bf1c7439f412d8c3a51ba043c5331c7204b41fd80ef047e0a8c0af81cd20e23904310803100b2021c15f82b91f1a3a3c7bd8fa3012e3f6c0f481c9039e1fc476d8127009a0d240b64087825a41c4310829705460fb41f880871e3602cc1608de51e7601fc3c5903320ca38242ed83d70a5907360af82a3025a03bc13383ed07e2086c04380b305823cec1a180a503c607341778df3020e164c7018e2909b20d4a1a1c3432ad9073630e81cd08a63cbcade88971d363c0c4068099103107367018dfd039a38a21a1c75700fd086e7c68b3505720afc1c982b905460d0c70b8be504350d0e077886f1c1e0d0c70841e381de391c4378fd282bf38e4096815f26223e3468c81e286870e7c1d441e385720afc0f18f7b1d1e41c476d8fa3006e57d20f1c20904220afc0f182b90c3a0e4c01b834305460fb43a28ead1f52073c85887851dd91d161cf83a91fa657d475943a981de0fb41f783a8872703bc1f683ef1cc6397c734834f073e30721a1c0ef07de3d6c7538f5f069e073c5a5415f804601fc0968e392a6a021c1f683ef02be0c84a5884d882bf0fb423e812307de057c37a8f4b063d07360e78e0882bf082410880b305460fc41f682c11e76057c0f1896682bf0fb46f9802302be3f4c8388f2120723ea41978745013211341c9807f2036041c0e6415f80460fb46f980ef09b20d0c0af95251e3640cc7e693bd1c120d3c3c281c9078a2e2a1a1c0411dde3e4c41983531c12112c08381c91e96059a0afc0ef0c7600dc1fd823f02be3c0c04c868502461f04208891320fe22341e292a110760d0ca3386e51e1215749ad47c1889a01fc77e81cd80ce54aa0afc0410e8a112c226815f06a6382408381c90f5a518a0afc8772001021e0e6808702bd086e01b80ef04ce1f0410d8d290d9633ca71cc07f1bc71d4c4f94dcb8de653625d6cae71759370e3228dca9acb14d4ab04d53868a05ba687cd0f220a07548be4401880204ac80f485388f63faa04fd24910a6027a344c6210d11027e156839f013e4202694c4531cb1343e0e981cf228933fe23883e099e70bbc16f8ce785720bc2667c04300ce4b4a65ac4df11fd1af60de86bc95f3114402d8af897832fec5e04c73a0f20adc8534bb789ce2b5a54dc22f07ed29a62ad809c859b1acc16647c592da1e4a0cfc623033d1a3634687c48b2316448494a5d8b2a297249fcde3127d143e1b98a68893f1cc47eb40ff81fe127a0dec1bd0a1d293654d85cf149924e60ee8087127105960438164884731cca00442188461082185c24b06152de697c8bb6893b189c24e45d58baa4a8a583c3ef160d27de31389f6861b092c1864af7aaae3e8236fc2470dbd00960128b788d6f1adc57b48a98c4222a2500c3ed14012cfe3168b3e95630084802420b84162ac2657c6691e01297611793f0844f2374a3d4223844608941138a5c995b145c90941138226314c60d83c916c1327e80a912b039e457a648d0ef1a05192e197955a8a83150c2a0864b0889323e3859290980f3e1c543410f84664f640874be5820e164a5cdc0590062188479784530c76223472c90370ffe370c93d86cf04564aac66c4b3b85723ac2585c68701352a9e15a8a3e8b27114c30e8aa6833f02647c0819f0d0a0ad470485931bc92b4e459884725792a9e81b80051e252a0e01f8e2294bf59544594a4b894a3eea4e7c05b1d42537a2c0c581161527160f58b44933f0d1c0628169026a2c12297c6f30a5d20fe4b487a8903b) (ReplayFast.packedGroup 6 0x2ecc2668bb480bf00b402f85c10b8616fc17a855114921b9426084c704ae3be4122804d069218bc2ee8dab1b5210ec21c81bf027614f40ef816c8bbb0d2402685dd10f51b962e285c10b7e366c2d38d9c84af1b94151805f05ea13047ef8ffd006a17143119641152222cc406884719c60f5c12b4a49805a017c17a8551096a1714461c4c118a91b9602f82f50b8a16fca028ef90562330c2668cbe8aa300b402f82f50dca1544151940505623be22a8c2f508ce387c5b68f490aa11b9617a883d254258fc7ef84c10b8a16fc26e8c6485eb116c6a7405f8b8a17042df805f1fb252cc6a7901d094612b426e84cb08e211cc8018db71a56405c712963f11c23c044598df31ac2351c4238f8f16d20bd477f83491a3914de2e085bf03aa1e2c2d0405f8a6e017c46188a3108e1b947fe48c38b8a170c49c84271c3e01540208a588dcb14dc9888f811df1017e29b86e51ffa3fdc30d93111df200d415a805f257e3cca372c5371fee218c45188471c3e3ff45b48551a6223be229bd4b31a9e128c238847303da2274456963f205107b643189391c8500b60168e4f03da39bc6588d4e8a17190c2328f2682671bb4099928883db3a140f690751bf107b6742802d03da1bbc7488e971e5e2e6c4468e5b11324a8433c96411cea10c473d41ed805a393c3c281ed0a164c4472a450b8b8216fc01e83db178e224c02b8e8a83db3a5c0168e4f0a1607b4313870d1d2214dc73f851b1d1616e40b4450b8b82170c37286f30dea39fc732851b02663a2c28584a51186154473d41ed881600b47278a491d2211ec3a9899f03d929263c28e970c4217142e085bf0a6e39fc28d8e8b094a176c2d6878f1cf629246db869f09961b0c6d5872d0cb6375229bc7851d2e18840168e4f0b8216fca6194d90b5a39d4745844d10c6227c44c88e7111a168448481c92cba37e2016c5371d163a140168e9108f61bbc3a987851d2e239473781c70ab523962e085bf0a4200ec31088e4805b14dc745802d1cea3334737852119a533362e283511bf2128c69c8e971cf61cfe44e8551915a5902016ce850a6e3a2c231802d0a3a148473f8e6f0de614d498a93ea805b15446fc802d1d0a118c39f8e6f09460f8473d8e551d2e59041598ad28e7f114c5ca45519d0a118c29b8e8b0b8616fc1a88e6f0a42277444688bf2c7639fc29a8fb7099a370229bc537095a39ba29bcccd0a3e00ec73f8e850de6176c66a8e9108f6189c37787530f1e1e442a8859d004214dc39f4cd58bb618742528e971cf65904950888d08223cbc225844d1bf239d47a0853510361cb42a84cd3889a029e59680a6999b12b4737803b178f129473d8bc71d2d32c62378e84927317142e1963680c759047ef406180c6018449c4be588c602b25e3d641258e248a5cac5c50b7e36942668d96971717142e193c897030ad45484b35813217142e09639166902b629a84c1088634ac05685e100112db622d84651fed2006400935696d30ad47a44b4d965a294259fcff708a2387a59ac5c10b7e58f2599c5c10b7e38acb278e3c965b4b844314b03889a218a57ac03714a1296623f92cc94a3188420846798b8a170c02d844f084d11de2e28a5f19d1017e31c85c50b86017c87f847708590d5633c8fef0042598431394332baa0d52521c07d0a5a4f7c0cb4a3d86ea0a145e649d38b5e274a50cd0c12b7a426a0d1c1a30e2107b60f6852a8b93286422085c90372240251ac2312c1d09be10b826e94330024221419d80fa08ac47988f5104a49bc0ce8a1783f614b2504c4df05d92816257848293a71b9c2a949b1966659ac5e249a5910e23dc4b0407384e201ca31bc63706b90e4e170809c8347068c3ee839292cf1b843aa867a838f071c26e89670eaa138c33d49678fbe16cc0e384dd0c5a00844b389a50ea6155c9cf86450f8926962d987df0bc6138c10289e91409259e09a85b3038e12bc26e8d4f27de138c4d28375193e259a4d2c7090cf5169600885a4838f071c26e83e0838f12bc43e85b30fbe1e4c3b9895527da4fbc3168021026a0b0438b84dd099a4a440088013038e169477282d111f22c944d28b6d0bc526962f087c092cf2d245a683b3169d251e3538b8f0d0a4782488c5cb0e2523e6a0c86510f8923b609a816890fb13944a3452f98a2500463f405980b214ba12fc05904bd21ee02c900c90ef01646e3480980b22022305c0590c1521d602c8a1881830164060435580b20d5206bc05901ad21be02c8cd48ddf016437740f580b203d225cc0590971212602c8e6a8def016437b42ab80b20aaa414c0591d8d077e02c81de8d6f016435b482380b2244240fc059167d127602c849c827b016409e480180b2413a3f8c0591f211f0e02c8ef68d170164345427d80b209f23e0c059142d1ef602c8a3c8f77016451a47b780b22bd23dac05913611ebe02c89d2823b016408e405d80b20172004c05900111df602c88228ebb0164400474580b21f0a39fc0590f750bfe02c82fe8e5b01643da471d80b21cb2333c0590ccd028e02c80a28b9701642e545c980b217222f7c0590bdd167602c859c827f016409f437f80b20dfa10fc059043d086602c82188427016410941b380b206ca0c7c059031d024602c80908d330164521468f80b22942326c4951f7518f62b884b48c5301640ec8e5703ba00222e6c0590492)))) (q (q (ReplayFast.packedGroup 6 0x3b442e085bf0dde1e140ea85a08083097c020427f8a3e58ea12fc1bf0b4e097c0df85c50b8213342da8bba84bf06fc2ed80170f423b420dfc1bf0b8216fc63c41bf8a9e16b4252801700be00b40df8ec51dc61bfc23b8ed11d3a1bbc76e825f08a63afc6678dfe837f1e8413f854f0b5a129421c802d00be00dc2e285c30b7e2f2c5de81bf178a2f4c28684cf17a21a742ee853d0a3e408a13fc54f0b5a129421c85c50b8616fc278871d0ae22f2c5de81bf178a2f4c28684cf17a216ac13f86e48ae3153c2b885730de616b42528439002e00b42df87a11d8a3b8cb1f847711663a7442d962f067e59b475782b71ed22dbc15c8ea88f43073c016471d8a9e129421c802d089606fc0e786ff802e017c0168ec51dc61884b2641d5802e0754016454f805a017c21c8017081617142df84b5092a2ef40eac1cf03aa3b5a21cc439099e132c0e4805f081617042e185bf0a9e12942d785b92c92373c6e98dd71b8a177428f85ab0dde1b948399663089a14d480e46e5805a017c01b869d0a7a40d4811825f253d16ae016805f006e41842d590288bbb005c016805f006e3b1477185ab8d3a14f22a7c43900be102c2e085bf096a125463c45378e521d3c38e85468a1b005c02f840b1dc6598c28690611aca1bbc80e84a1889a41ca24dc01700be3b8c290906c887317042df85c51b6e24d400bc01700be102c25a84390936153c2df85372cca12845ad454f8b5e12d2250c4390b7e30ec21c849b0b7e16b41e28c808937126c2e085bf087217142658db6893717042df8439167a17146db814903e607f40ff8dab09a2290c55544398b8a170426e84cd09ca10e42ed85a70b6a2ca46cd8aa30f5a01f4a318e368873005c020c05f081612d200bc041099a010421c834909363cfc00b449b8b8a170439d83dd0582331a00bc0172cca01044aa85c51aa2005c02089552cca171424d8d63177d126e00b96650b8a0f441dc8b96887305a425280412a4210e47fd801700be102c2e285c3026a526438882170a96153c4cf86ef164e25bc2508d991a361394b33946315423a34172807d214a0c9470944399ff623b43888d55293205a2219c7dd17e9010602085c50b7e3192020c495029217040f981fd03fe16fc26584d11b562aac5218b3c802f12944288df300820d042e085c31376003c0088017086652842d584391b4d10ce42883410dea1e842e281f303fa1e6c2df9347298615d424a8b951b3a34447fd87bd2ac62c84abd8d9e802f13744288df3137600441a085dd0dea4d1ca6184cb0dca0614219824b0b8a16fc6d78d1d09361bfc00b8d75079636f237fc5bf0b8a34743d081f303fa1e6c6dd957b16551b963d085c503e607f43cd85bf0a9a15246dd8b2b1b5e55ec68e45dd8b82170c2df94a10b56130426985dc808312946f9834110a217042e185bf008252844dd80110b56133426085dd96f6373a2d5c5c50b82170c2df84a11b6e36cca1c854b2571010625294c30aea125402092610a6f0d040b44041868205a44dd804106821bfc42886f5268e0614048844b0b8a16fc45c8239165613bc6ba8aa51a3a01f474383811c6e2c1470c443989822dea12fc02d00be00dc2268b4c80bf00b402f843904be128c29b83510896353c2d58ec51dc611dc1f08e9c8b57112c25685ab16661b942ee83e11e2e2cd478246e5a0da2cd481d45dd8b8216fc23b8b69205e21140e888e90b3d16ae316844b07c24a4400985ab205e3c5c23b906c8b5714742d586e50de64d0c3d485350bba1144b2f84771c551ea6814847720c11b96811847720a1177680e8477200516ae7028f111e16114437993430a6a3bfa29bc44b206a41cc23b83e11e39097e21c84a300be112c21c8d4f005a097c2568ee32076343c019853d05620f84791425f8872017c016862d0896353c256825f07c216aa12fc6e113d23b148178f3d0066074c29b82b711c623ac44c880d171653dc8018f6d0c86097c33945ab8b8a17042df8ce908ee22bc74e8f1711ce07442d087850dde3c4221cc05f005a10e42d58ff71fe21b84313844b13d23ccc7fe853711c623ac44c884717163f643218f812bce3be22d5c4391fe200b47fe861b03aa1e2c15b853711d6239c4238915171e3d8c7c08ef9057250144e2449f8a3a58ea21ccffd005a12947ef84771df210e49888eb88873171467488b3101a026415b881880bf127c26585dd005a017c21c849f0b5617142e085bf126a36da2eec4dd093d16ae75c84dd0b8a16fc26581cf1779127e2e285c30b7e127c6d484cd1b3113262d581bb0472079224fc05f08723ae4016849f09923fc40e881be899317142e084c9099a169c6cd44c9893e16fc21c805f1d7200b40e78bb4893f592421c85c50b7e127c2648d9d0aa3130425a44c980be17142e084c8893f017c2e285c1093e132611c81e5037613346cd449f88723f6402f8e27005a17142e085bf1b56367450f966703760794103849f0c4e18bc7fe8ff71df2591c7c0449f93161b0c301849f09921ea42ad85750e5910e602f84ad03d610e229ed63f2562338a21cc02d0872073c0dfc5c50b7e06fc26e84cb177910e621c84ad0946171476b8ee31d8a58fc455889b12723afc22d81bf172a0f842cd8e9d0c462e0221cc43906a237fa21cc4ad06a238f40e881bf08de38da12bc2b1066a3a4a0dfc5c50b7e) (ReplayFast.packedGroup 6 0x7fc75f952d00c21eb20ffc1ff03e6000c0ac82571dfe00144af8845112a097c29084b12021097e0ac89dd03fd095e0df800483ff000c002905b202e390c23182c882b3000c002805502b252ec0df8fd882b3000c0028e2502b2387a0fec78b11c907ce206800483db147c9a0893a837f046c541415d866a50520acc62d08b6392a042c4af1fb1019e92492c72c81015e2e085c31276223493d88bf0a0a04cc0938eaf09ea0d341af81588077189c3219048805b01bc00d804703b2077441140178c3a00c4209888f0fde225c423888d117e001405987a30b8207cc0ff879b0b863d2400b85050a06001c2f6954b0cc20acc40b401785664142001c017000600b40ae841d19de07b402b802d000a129c01d40638276448a001c063000a00fc02b8017005a000c820905b1da22c0c2b188a31e22211ca0683211e3d018e02b8017005a001482d8cd300bf14840424057805a01560ae8fea802f00b40ae8feb000a129c0168017113a22b4020d0612c8240a201dd029113a22b42e285c1091a179c24540178ca600b433c8b8b002d00b602a80410dde1e1400285c10b7e12c401d806320da3ba40168f571dc62e2c2908057113d00ee00284b10076015422780410dde1e140ea844b0c42017c0338b8b113a22b4b208e2b205e00b44728ec480cf382c7a6802d11ca3a8a02fc7530c4e3ba43228e2b0ce61b2c34f405580821d4c01d844b0c4e057402a88ab11362e2c9ba8f32808300ec020815d00bd01060ea815d00823f7c39f81be8083001401d806703aa112c22690352c8222ac44d8b8b0081019e033844d089e390a033c15d167d018e0ae8ffd0076113c724405f89423ff201dc00302ba00ec7f28049800a07548119051009210347854049ac824b1c728403b82ba00ec0248e1f127222744568055800a129c0318ffc809300ec0ae8005094e3ff47ef96411156226c5c588631e663ba47fb403b80be0014024861d16064bf401d4049800a015444e8899115a2234728806703fa3c7476e8049069250320fec0671ca21bcc3a9943304ae59040fe42579dc60d2479141fd9ca2075478293111d890756253800480cf17142e08e730bce18842458005094e40ea02ac0050b8a170c21380550c2a17142e184250c6607b423d85bc80bf00142e285c30c32189c317803b03da109c23e805525a900ee0028899091a223472884a71e09000e00284af000600ec0338eb88077017c0018feb2c76230444d803b00063fac225885308fa07b201dcb8b1e6606fc313803a837f2e2c79980050b8a3fdc69c8b311c3d017e001806700be14747f8816b89620012033c0031fd600140b581331182226c5c58f33037e019c70f41bf8b8a170c02d893929be10b42258ff70c6616f20b5c1491f1204e405e415d895e00120acccd91d4502f6002805f008e05ac1a084af1f11017e00284af1d71000e00280030a36017c042c4b120ad017e001851b0a3e021409988c11136017a042c0850cf222644468f2f000a02f425890671f3e189c3a98788817b3b7476b847b0ea65442042c159000a02f4002811b08fa3d2c0424159800a12c471e40bd89623b5a053c9bb1f4900b600287530902048c40440038006223444c88bf0cf22e2c581963b014d000e2e085c3005a141428180030bd21052042c005007e267c0428166805b230444d8679171600b458180a7802e017e5818b8b000a017c053875309023ba409188091d45029e0028edd1ea6019e08d8f3680bf2e2c33c8e0b00be390c22681ec805b230444d8b8b0cf2334c00b802d1c86382c02fc62708f600ee3a99374805b00ec460889b0059010621e8f52805b11f45c58005087a248c7ab4017800a38dc7a3905b08fe10f2002c041094a005c0028ed1037e00140ea8017005a1714266805f0992029c5dc405f837e019c0028041005a1cec02f80a783a2415a02fc1d500be00b479c889311ce17042df859f09763dda033d061000b0754016805f006e17042df80a7000a019c0e8859f11c6239c45f8893093e3ce4207844b00824074056905080cf010400b805f1d7e118c54a80671d463b8c6ff8b9b10da3b72002c02d00be005c12f80051dba3b8c79c847711190016016805f006e17142e081f303fa07fc2e185bf03a2167c47188eb11ce2264410880d112619e47b9840f0bca10b40028007017a05740ac8111102220941989464814f075400b805f005a3b5c05380672022334c833850d11322234218406788fa06fc2ef80410982019c9ee92df1aaa1ef42e58dad0eea1c3a053c0171dae075402f802d04ae3c5c053828b208a58ec3f9889308633ce483640a79c7a005c76b81d50082017c7e4843920ce114c49d80a7286a40442188f4c8873095c78b862f00be102c23d87530a55095e00b8ed700be189421c82571a4e3f2221cc1d5005a017c01b856484af095c0f7906684af005c76b82570059075602f81d50a42415c28f90450872404424d825f20cd126e02f81d50a42415c28f90450872404437981bf0bbe010401680370c4e11ec3a987130642126c28688a31132211c44692db14a23c5c22782451c7a1f8c0918f4b0d6d143633c8b8b1c7a3ba47a641d5802e017c76b8ed10a363b2c21c8ebf04be3b740ea88e308ef226433c8b8b1bfe3ba4751443997ca010212fc05f0c3a00b401b844d165a10420eac0171dae)) (q (ReplayFast.packedGroup 6 0x2aec55b83831565075600b872b05fd06fe313859d0ced05ae938962882cb039c087415d898a11020acc1150e250516010897082730b0c1638974826300446df41158fb604542dc940e822b04546448131022a1f6c384896f0b721e4c09c8d4f09c2274209cc9af1fc104c609880ae822b04c409c80af03ba076408a811906fd04560ee80470e1202743a9801705e2045443d413982722cc409880af023e056209cc139026200843808707028a02bc0ac84e714c225d44e341598632005c1784145827204c405781190b7218342fd413980421c1c15d86e90c0616e430541318eaa1d2c3ed80210e021c1c38481310272005c0a2897504322dc41c88273138d05160988a60827304c4530874b00421c0438387090fb625d40c782190f1e07ac6f9896f123a0e42098c74b00421c0438387090fb6037409c8975031e08641c8878f04e604c209cc0dd0e1204cc988896f05821fc4150413381ba3222098c1eb24c637cc1b84003800607e208dc0030261041600192a4817b000c6b340ad80061d92053c00310690216001820080cf000c3fc4063800620c2030c00311f9012e4168cb6809313846a740178fc2139c01087010e121c1c4b880490eae1d2c3dd878f0eea012c00b804702ca25bca61952103ba3b8426f84cf020a21ec22182d711f1005e273870700421c044b880490e96012c38487bb0eae1e3c03082150c1a204c06f84df099e2d9c00b854108850186383870100921d2c025870909ce00844b887e1043213dc5b880170c9e17ea00bc0170431017e6f08fe680971c1c010870112e201243a584f70eae1c2401184df1c96012c67780dd0ef5012e27184e70e121c1c3f080210e0201243ab874b12e20e4427b82e319da137c06e823b099e0e9a024c7090d9601249968777095e012c15182bf05762eb483a80af09be05a43bd85ff214a28ec73b8a2d0d0e00e420d404b8092139c010870712da1c044b8804b16622a0c33e404b8e0e008402484af12da029426c87090e0e1f84010870112e2012425782650eee1ec45b8896d014a193c02581350eea1e1436584df01b2032c02b805f298628347b0405f999217fc8528261147628b43438a2480af0b9402ac5f51ce1012e3bb813709be093c73b83c080931c1c38087e1004225c40c784b12831010686a90f30a42425200bca610d8a0e42005c9e7251a24ca003c34b04ea251450686350aa617840f340058c4e172c30b40038006142c0034003800e000c002900b095e11ec3a98fd9203a002c77f93111d7e07f400b400b8006001c805875308f6002c00bc3552021002e0018005000e12bc7ec803d201640743a986270016401c37981d52cc21c4c801878506420acc193400b8006402c0038005095e3f643a98627208e223445f827f02663afc3c48f8e800f000c0028007010a07cc00180071dfe405c020800508a6002c0248ebf008e12c41a39011281a005c28d9006809307cc00180071dfe405c020816b2022148419a89988017000c0038fb3202e010422981f31dfe556c0f98003000e0cbc77f4007809201040f9800500960154003905b1f863c4482085311da2011c005905703c20facacc83211f32219c463813280174104229851b002d001e02a804b009217140b58057000e419c825851b001640d42608c62801700140208fcf0a623b7402386a1014d001e02b816b08c6015402580490082171422988c3000e40bc033906c800f114c01885c50b82170c02f851b127626644468897111e4a8445f88050fde1414281800b000e17cc2f6808309264cc41c28fb880bf408c033905080af05ac2318055009601040f980050b8a17042e18f1d1e163c5c22981ed0a363a740238d97143636846d1843b0982380202ac04b008207cc2e180551e22015c78e40558096012402085c300aa3f0c7e7805788c614d42298c5880ab012c02080551aca416c229864a80ab012c020813b028a0154433955b1086114c43c905b1dba3e94413805703260a1c7a9405586660c94757404b8092170c02a804b02d63ebc7f8805f1fca14d46b288270a2a3ccca308f89069e309a02fc05500963fdc02081f31df2187c0248faf00be3ae403081391f120c9409988c72829018602a804b00923ebc0f98ef9065e01540258ff7008207cc77c9415107a22fc09980bc80bf0ccc0c9812b0a3a5372024c04103e6012402a875700963fdc77c846302d6267c7f88eb900ae3f9424f88c9108e057202bc16b08c61bcc29a8d65015a144400d8143274a34d4223404b800a012c22e93ea809301040f980050092416c7888057208207b4768834700be146c1f5905680bf114c00b4057800a015c768804700c5015e002805f127626644468321065a49ec7cc92f1133a0d3466c8f4680931d5c231816b133e01248338edd00ae0184825405783e63c7413f87f31126411a024c463133e05ac3ab8041023601240f68ed70a36015a024c04108a6012208dc46300c314d42ab404183e6000c2e085bf02b201040308e371c4a3814231816b133e38f46ff852107b6224c47381d30b3d018612b80050006402c08d87fa8083000c00280411c3206fc7d9404182b207cc00180411c6e3894702816b1c7a07fc422889507b6411c2908e311b9637fa020c15903e6018478880411166211c0ffc32f10cd010600284a700810186001800504ae) (q (ReplayFast.packedGroup 6 0x2b4c24784b702461fac365905c81af0a5c8a582b701ae2f6c8b040d7807e035c252915a81af0a5c8a586e1056e008431080990d0a035c419907f07ae100a06bc03f0896035c8ae4297806e0a8484689f122c20c6414b898c85430adc0108037081600fc03a82a105f2458431586e10cee190c8ac844f052e035c04e42f9856e00dc18c829717c100fe01f910105f2455c01b91630c420adc18942f985fa512c8b1831122c2186c01f910105f242340158313807e44048af82fd193e07ac3c58b4521620ae48a8431199fe0bf618991590622190c17e85bd22b90c4601f9101064a455c188914b22c20c9c5ed908c864f048c17e808e86270bf401f910106220c9418991572296113cade4325807e44048a5915f22c6067c251915a8623452c15a916285fb458c225914b007e440417e893722ad0bf6237915c807f00fc17e84af22ae00fc2259163064a0c448a54325807e457c257915722c634fc22582a3057e0aec8a59151007a1f9201fd15d064a4584206914b023e12bc8ab9163007e423422982ff856656f201fd161007e388c21e9159089a0bfa192c75310ad0c66229844d211a333c8ac4313a6f64232188c621211a242444b88470566217217fd163229e4584096914a85fb11f48ae42f9a2c612b48af84a322b611cc0cf83e122950a86225915719420a5c69f844b22ae32848b18a51111a49ec4488621052e0274846910103d2454459d914f05420b0c53042a19f4e11ec8b0429785460afc15c916322024544145c62106250a1e3a3868b000909fe01b8031007a41e213ec3851af109ee0bb94a884cb22f4567418b822a0dcc2878929179a16e4b0d9419031625dc065926303d60d041b6424b8f1e1e440c7418b801e00640c5897e847705dc115807d101d0876329812305c9082e14682f083ab42549a490ec82db43a487d835321090566026862f06923a340ac816c81df292c27740d9958e0dec60e4071803201c2050cc951a2e1a7468a4087a0be38d202bd6730de651ca016cc0b18c20f2c6214017829a021a003c01700ae32d42578006802f00b425784df00ae1b8465a875719de005c5184007800e0292034c2711841015e06e84df095e00b437080d90e5601a47648057004603ba034c0d900d2036c066802112d60afc06e8757050a56640898a471dd9015e06c86e101ba137c257802d0142015a06cc6e101ba137c257802d09ce036404780ef802e02943ab8cef1de9036636e86e1095e137c27184b1005a015c17182790bf210f43f085cb002e0afc06e82a309ce08ec10e80d90e2a1eb41a540d98eae0e4467783211c0e3d42050c065071e01a43ab8cef126501a601081d480af139c26782e300ae033406d80dd09c61f84010802700d209dc1b2835f047603bc2f781d51aad01a61718017019a036c3f086dd04fa09dc13d87b112ee322a02bc0690141001e26f843d0dc21b7437184e3005a12bc25884a7002e027402b80d9019610f404e856d081a092c53082d70e920084003820b298641ea105d055069656bc27540078e161cb43a485cb139626242bc868f03ba001a02bc72d0e9215b4206801709ce204c09b92d50aa6015c13b86e70f022af4809875a80af154c27382d704760aac5bd8d691e4a015c80982fd168a28ec511814f0415095e64a829715c1092e02b8cc504c233f2078c72b1c65017e3e98a348083006c333402d84ca1d5c25784b1099e138c26f826504fe006c16491a90fc20084365824b04ae00b438589710f760104319844114062624772402d895e133c26f91a904ae005c132874b0fc2092c25884a709c609fc00d801909ce0dcc010962f042e322c38a84412c3223844b98e1d00be0374016829f01e1017e25784b1099e129c27184df04ca09fc00d874b2352095c00b87e104961c5464584412c3223844b9962f06e6422c02f40f18e323784078427f85921b2c6ef84450c661d5c00b8c8b00830dcc39b8321068e0d1476f8ccb207a28cc02093732a365052132c4df099e46a425784e71506029212fc6dd031d095e3aa846d0149094657380a4849f586c55e424b8b961bcc35d95c0841342241599078840700bcae44201a106439c85090f7033e43ca0fec325071a094206bc7530c260be443580d683f31c1c38089751551055e4fc8157169e0ef46184157879237ea009c33b00260e6a0a0cc991965004e19d86f50e0e1d2c0fe839106c208040ab80130282098c08e82c082af0cec10086fd0dea1c1c3a581fd07220d7c3ab8de906c20d340fc87db022a27f4011837304961e144b9839d0eee0ec47b5818f0f26080c10781c10d86161c0ab867f023e0a8c0b487370582098c0078029173a567c67784e51abe11e4ae8891321aa08248e241578d8638342c3834d05461e146bd8b6b005233bc24181690e6e13946af84792ba2251c48789172536225420890d502ae0826104923284030cec37a87070e9607f41c8835f05c204540b487db03f2008c12582b90fe20aec30b805303fe25cc3bb89790e8a35620ffc01f06220a820fec7db049607f41af8a61027203e42e382df0eee565c14c41fd86362e8400f86f683f30cec4fe8b930fb60e440fc8363067618b4948801312e61ddc0fe41f986be0d8c0fc81fd831e12b49a841f98c5a092c3d9878f08b623e20f9d67f013907b68ca9219243a44a40cf920c83cf) (ReplayFast.packedGroup 6 0x1c340d389290c920a5457941a78fb24db447d88890b9e0af205cc4e714fe018c5af8bed017208a42e784cf18d2525c93788f5075216342e9406398a2018c5f681a7079e321a039c18500e5018e0d38c8718a2018c1e58c1880c7018c1de82ef18a2069c6438c710b2a4f0c6c1837112510ef662881a70b9e273411b852f06e62f344948423142206e469b95a50f6a395a031cc51034e321c2e78c710b2a018a1d8c0af17aa4d920d3c5cf031614ba031c063190e31fc1e583d1079e360c60c8b5f17da069c0b193c306e624a418395a51a7655620d3d3c306e624a41838a4705724a32031cc7f0fb20f942738a7f04660ea463d9395278623d447d926f099e31a4074928f03162d7c0d38063031a2b621d4c5ad08650e9e6438c5107a22d7a108c07d259e07ec108438d95ae29f403e8c5c87131f2ca4a437f89f610821b8c1b9060e250a03cc07901ca4eda104c209056231ca1b2c179270d0d8e14082c086c32aec1c08bae86bf1a1420142738bf2180c1398e3e81b30364618435592520b9213fc27f15164274015910a86a7136c65b43518bf218143938dcc85eb05a411b887a85db11142a6844885171cac1838d372b060b846e1932c82db13841ba89290e121394273933d01aa048c083816c84a724bc227852282db2af49bf8dc91572497c47788b517c610745fd837506422f04ae3844d08a205b42dd84ad094a29547698353214a0ae4690416da1ae0f84251816d21450946395897e814f156405342478b26145a09fd50d027d09063e58321048233f40ce4241864233f4120962d17bd09061e58cb909ce2a120cec19d292907460a4858703a2271211fc7ab125108f65918af68443172c25e41ed85662c620acc13b0de605620bdc643048d04a6102821524c621da093c40706e904862ad8044823734744938d2c818705a4589803e813705a401f406584e20882022c09b2192030c0328045243a046c8fe81210136432405380c312ba465401e806502460bb416182d1239e102409392d5094e112c0bd920c824f048404d90c9014e030c4ae812302360bb41688409239e0b0c90e8997243647f48ca803d22520a2494d92ca8237139c053810b89be414a061c0c3232a026c86489f1243648748df810b089611cc23391fd025a4812085c09b2192048c08d40c3814e026c864812112b9029e04d90c90246030c05382a30136432408d844b0216118450e411b8136023c864410b814e0a8c0f695a71439030e04d89f12191029e04d90c913e2487404d90c90242333c97e9129018647f4ad380a68187026c1a890c8814f188401b8a51014e224415181e8814f0ae48e7409b814e026c90d810b2c3e026c90d80a725fe01d412980c30136486c05392ff1439042e04d921b014e4bfc225921d07520a8c15d91cf0d0e042c8fe9195005e029c03a906f12260c8419483350f1647a401f94e52431042e04d921b00ea049a053c09b243601d40938251014e01d40618a1c814f01d4831921d00ea0274894802b0136486c03a82b90186049c8e7828b23f9026e7df921d07520a8c11f81290d9e090422d9205013644a401580a7232a0ae48e7932326220cfc01f95f523d1029e015805b047a3d249d99677085220f4084810b1132537c38d8177023624c4a40409b847e090422d920500b60ff41d482a3243a3efc05982bf057646548e7802f1e924ecc2148687107a08ac44c809b1a72537c0748177014d04a60948241a3fa08fc22583a905460bd450e4129847e0ea4151921d08b648141fe805b0712465425782b92252473c991802b0482025c988833f007e47a47b48129289108fe03a80c3047e0bd41f091fc85eb0ea4151921d0c3600c47978891057e0ae489481e9239d08fe329807507520a8c11f921c84a301d4831423f943a486c04e82a321923efc8ca802f1e9220f444c823f08b648141fe805b276610a469c94df01d208ac0bb825101660aec0538b0b239d094604e82a3232a486c864823f08b648142148f49107a2264a6f81772cee1c6c9d9822b1a7203a41c4805b005e08f47df9129023624c493e41ed895a128c25781ec847f048472584ad094607b2093c09d054643243708343240a016c23884af09463dfc0759129095a48348df802b243248743428126818708fc128835f2252432490d8451240a128c90680990056112c04e82a305ea12b401f921903a2030c40588451e920f848ca423fa19209441af91290056112c04e82a3095a128c90c920d243a1a143708f7f068603ac8df91c7024f08fc04c83ff1a9e00fc0e880c3100e4a843f484911bee049c2ae8cac84a3112c04e90c923fa113c1aa825124090d7e22590c902420d7c8fe845306aa486c003852a86bf112c0908e4a86ab04842278453240a376490d434f99ae1db46ae433384b258ba196c64d09dd091e23492ee83471914123849d03450c9e2518482864b152c4e440ab8f7e02aa18ec9010b390c663e987cd1bb50c4e294941e8233046426a4143828654c201cc03905660cd4aaf4311847e5142154c2a91be90bf67d5839a85f30c7451e42a194423fa214bc6d720124092141c3e907ca0f9c69940d7959a2b2c5608ad105062b1205fc0bf1fe900fe01f80d7095a455a06bd163007e035c258910081af035c84689f101ae423414b914b056e00dc01f916122ba12948ad80990d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x27433580cb0c4e1d1c16182c704321d341b5828505b21d7466d85cb06660b02065c2c3058e1d1c3a6805d0c4e0a1c34582d9211d027e16182c70196027c5a1821305b60b64107837508fd027e4f88de300ba027c3a6809d02060b643ae96330b96006c18f81a3058228e41a541038c4e1d1c16182c7019619ac10c809f0e9a01746f18265042a040c16d82130b9612743af8989020a150c274845c820b0a0c329847f01b2295c0cd8c230f921ac41dc810518921c8c60f426580ba378c065820f04c70dd4022420f85860b1c38189df0b9a1b02065c05d1bc64dec04e862713d227fc04f80cb051a0b7c107847f00ba378c04e894310a20a343138375061a3ef4b0f82c0819701746f1937b0c4e19dc321839313d21d3413180cb13ed098e02e8de326f6189c1c989e90892189c33b86430e9a378c1d480cb8e120c7477690430659027e3a6805d1bc6189c98892ff127e0ae4170809f2bd227a4679820f042a2e8c0ea83ab08fe032c3848eec83ab0cfc4d3409f9bc624fc15c931100ba027c23b821505b6011416182c70cd6189c10989890e9a172c3a38de3127e0174065833f04b2051c288846500ad027e313874705860b1c33582191bc624fc15c82e108e64c443a6805d2c660b642b3800f0036084c2e58287088e262428c847f0956027c23881d4813f4c446f1893f0572189c131847f09560cfc1328471089611e48b8915522ce027c8a9426594ae064c06c83b904c911fe02e844888ef0b0c163805d1bc6189c16f86c10272277c37a83a9008911ce16182c7011e2cbca5b804316fa41644ef42198e0204e410c405d8eaa11a402e84e112cd017637089fd068e0cec4b380210eaa189c9b186752a9e1904011839905de0bc402e821507fe0b7c1478d7d08e2014a236c22b285d11a61a2839a88cf031c16044618576160a1a7c34f007d116e358845a821f03a4087445da9860d2a10fd419043d116e3e786d4889f12ec85644499bc60112053cbcd014d111e5a1932c887708cc93f88dd146d0ec62dc8115076110e611795c688671e543ce86d4886333045a243018a6a0c02216c7590fcd0b5e16b82aa83231adc2ba8190885314e43bb83d88417082c363442798ae29e403e8ace884b109478c90be884b113c22991f2871b18bc19f8b3686c7083c103877c834f278c0d3435d87ba069e5f48abf17b22fbc1208be08337066c0d38c170796313a0d3c1a706ba0bc20d3c1a716ba066c1ae8c4f077230f41b1837105dd0d8e0cd8c4f18de4cf41b187a518f90d8e0cd8c4f077230f40d38eb716b9069e0cd83d1189d066e6278c8506c62d740cd83c9182d066e6428709189e2b5c6378c8506c62d740a7835d0172320c3e981a718fa066c26e838c86c704d463e818b2802313a1aecc4f06ba500464184250b9e31bc63e84e10aa6156c1b18427085208dc5ae4363976e161c1b18b5d07920edc0a78c17187a3e5c615933d2a310d8e2688c6712c223bc98385b9190a0f3c5f582e117fe0d8c7e2940104ce4e7c99e442989ca31f42138b5d085232140c5940088530f3c5f5945b077230f2213c3c9182e1c241e88c84884b2edc1b98381182e1c246428425008a0e0499e83b9182e0a2c61e4425a15e0d8e2728373280231f21aec4e518f90ce6007801904e225fa0a6c6b10faa235203fc14d00fd0c0622084430c0a590a0f0ca970cc904fe09f824682ff20b456a41279ee22b2208ec85f06c64c7a08cc92907320112065c1271799017618089f4804b047c1ae817f019600840ec81dd008e137c26781190c5201748d483970b62009208cc35d09be12bc08e81e10ce20ce40ee81d902320e561b98cef19950d7606e82f082ff04740ee81d902320ce40f0949f000e05fc1ae8a0509dd05fe065811d004207640ee80470c520024a85887b281a131c0bf8449022a322a19cc75506710d7606e84a71f76298219cc0cb03ba07640108047073635240b0809101fa531208ec757023a2072132cacf162e163c132411d8042011c08e80cb12d1047606e81d9008e04740ee8091027603f4530411d808e03740ec811d03ba028c048835d00420ce4506855b072a260c504439586723a542a34339808e076419c81dd014600843148091072a38741c8439585ae4c221aec0470a960ce41ca80dd019600840ec81dd008e25a472b8091023a04044a6412f825e0d72210c5fd1395106e852832f05c9105615b95068217001c27185a904ba0d14273810a88271ddc2588e86881f0f241e38b4483a302cc0e844098efe282a0dac20d036909ce304827286331f5c18c415d8c8e0572038c00f00e1080e01e8202873f007c1cf44038db61a321ffc6b505e1091612285b687d70ff44e742fb85f61e5a001c58f00050a6612288748493092414c41e9855a07a21edc1c50b090f3611989a287831e9c2b041b5836e06d21d4c373149d01961a28064874f21bc80742ab85561a6202cc21500b10da61838368857b2b6c5408c6b047631da05cc06318fe02e409a8b5f18a20edc9f78c3e817331440318c7f190e0e9c1e78d831d6e2fb2031c063074e0ea45f68c510172018c5af82290b9e0af41e089a516f10f061b98bcd12520ef69a286490e661cbc43243a980c62d7c1e68c50857b30fc0318b5f076e314205cc0b909ce1f740318b5f139a314463883b7079230fc60c877712f6) (ReplayFast.packedGroup 6 0x138427280c48053013c1708125022e013c0148321003a134427084e509ce18b4062855b0aa61d3c1bc80af00a201fe3348185194a0242028c4e506ea00fc03f903c809f00a419084e519fa1992014c4af095a07ac014801d09c213945ec898f054100a60148117024a0b8425784ad03d6007426884e109ca139c0628de30ab6154c3a7804f02da0a749cf82dd0555013e0cd81eb193e2d6cb168b4e805312bc160401d89c200744b3801d00520e440df804f095e13841f084ad0052014438481eb0642041425184e5020e06da028c399003900a60df804f09c20f8400e84ad095e128c273810700520c841c781eb194627844ec4029837e106400e84d109ce075401487110ea20b841bc4029854606fc01484e107c2007408284af0946134409181070f0a004c5e78b252b9e014495489171232202c4238d452106443c7a4914083ab06fc02784ad095e075484b405180a246b20eac1bf0832138448f83e1003a041425784d107361d440ea80130e022f3c5928b0714c10756273871506f241ac2e541bf89c24faa0dbcabd0aed0146927923b2766439a00ec045095a048c04e81b700a2013c989839309a2139c00e834302d901460db892906ea1384647401d836e24a42568123013a0dd438484e509c24dfc1c98105095e128c26884e700a2013c9898201037e114400e41b7805e06da0dfd1392476490c0cf91a4836f33d4091809d09c206dc6a7872b09ca13446578f61265a12b425784a3022e049414d95610afa06fc7138f250246027415184e109a219a425681071db106fe14d8d4f050a024437a83a305f2323c9898db8836f1384273867b09c212bc25184e7020e320c62f8bcd01f20c8467a89d8820b18b42709657095a12bc0f58104834738548778ce0820b134427284e71572275c25684af1a1d03e632d80b880d3139c5f58e5d080a0d4a012c025046e298407c811f020a118c8d487c1036e076c0dd8d4f00d10416268802480d312d4034939682071d641c894711ff1009643e846302064a5401283730ab6045423586651462082406394011ad5040e231846b05e2353c05280ff899e141a075c07d0875035e02789ba81ab1a1431c83fd0c3620ec02d83fd25421fa427f93a928cd033e160801927f5032e273819a818f29d47178c42813f4ebca2e938681172b6c1e58ac2810709f45784081874a0b02034c6930d81014e1c08377171900ee4e181e7070a0d82018c4e100d100be0348471089627c402986e10076189c9b1805d1bc60114063803d238e00bc8cf91a5236a188401886f10ffd00c68bf8789231e022c191830311420c4c8d7402f80d2112c6f189f108e2017402280c70dc2189c0299363007600f401791c7019621144018081020e00c4a62403da1aa43dc17f90a0806327c46f1805d0c4e014c3709363008a031c01d806908e20b0c01890d521ee42ac85090e1007a0acc3118ca68063378c02e862700a61b849b18045018e01a42258471006245fc32591c48063189c02986e126c600ec6f191c7058627c402e8045018e01a42258471013e00c493d826d1c9a17948d28fcb22d500c602287fd107a032c378919f0062020a04fc62700a6378c02e80450f12027a065c32f005e219cac89234818f014c5e6833f013f1b84029805d0c4e0bec494406990ae014e370805280af56140a78153170d007655c819b17f62af49c68dc9003a3132029c62700d2031c02982ef00ae138433b80eb0e9a06fc06a809f019e0174b0e8ae30195033eb0e83e10b49032e6a7821b1915027e03482ef0c4e031c02b84e10cee13443a681bf09ca0354329809f096a1e3c18e89570205027e3a6805700d20bbc06380d50c4e13840df84d109ca15ec79d84a5058259bc04f87090fa23f8204fc6530205015e3a68627013e19dc0df877719161d3404f81bf0c4e19dc321874713fe4bcc03482ef0246014c063805d1bc6194c02b80cb05720e941a58d4f09ca1344067937f0089033e18b8dc90336035c5fd84388197189c04f867700d20bbc09180c701961af406782590581032e313809f0e9a27fc03482ef00a6031c0ea8958813f008403482ef00a6031c313866b16860c54109809f0dea56742e6833f129d027e1d684d70805014e03480c70e8e1d3402e955700a619acab486f50b9a19bc04f82ef09ae032ca21820d080e0b4c4a740cb8f8617540be836e818f01746f181f2813f01a43a3805d00a619acab4833f0dea17344a78a6080a701743a395571bc601a43a686270ca64dec4ff89e90cee06fc7ba80eb013a212c1b78643041a06040be809f01960cfc384830706821e0c17780c7201e014c12880ff12a6040e49e8b9f161a10e454e40cb80ba189c4f4867710961d340df89f70eee322a04fc74700ba189c4f4836f02fa06044258de326f602743a681bf2aae01a404f89f726460e9423382ee813f353c02e862713d2212c6f1937b013a1d340df8069067e291cb0e801127f6253a034c7470e9a01746f18627013e040c10985cb00d24dec4f486771eea02741c9884b06de190c102821505be0a344fb87090f060f041964069813e01a4065410382720b64308406980ba378c3a383390be2027433582c3058e036c066897f00d20b6424e40cb813e27c433580cb00ba378c04e810305860b1c31386f50b9a19bc09c82c108122642081c05d1bc6)) (q (ReplayFast.packedGroup 6 0x134406982570cd2325c35883b508724cd432989d319dd024e01484e5192632dc56f8cbd09c2090412b408d993a0e0457240638052018c1ec406980520f62031c125022e047c031802909ca139c1da938b096605240b88069078e0f5458f8d91080a3652034c4e500d1018e08f809300521384272806303de354c0d3406389c200a4273808d0142018c00a8123015230b4092811709a2138400a81230f8241a2054c02907b206e41da409389c200a4273808d0142018c00a8123023e061c0b7838a811b00a42728a4109ce1344046811b1a110236268802909ca290427394011922342a031c02909ca1dba028c07f0aa60d4474f8dcc807b0b947f1402980520b8408f8051068a256402e803d00260dcc38484e109a23d9c046402980a201741a2837300c600f43848029002a139409184e709c2263c620925b22ee047c0f68431082a28aa031c03d0e12005409184e7068e0d041a480630546024c270867b008a04646418c5f069a4b4407c8a33283e496c8fa81fd24a5024e01e84e52be5018e1a38062811b0c8427284e7020e156c761405189c20142044caf5121241f2028c051002a048c273867b011201144948c5f19de1344334408989ca01442ad406389c200f4091809d0e12421a028c709007b024c06587d5007a00a400a84e50246018c55c8089169e02a40468051168e13842688b5116a633bc52294012ca22d5c1b9939f02d902a601480890126032c01e865305c22abc54d8b468113022432980a8811300a47768063005202340448c53012600f4a0083730516295a054c0890052139455c80cb012600f417083f7180502261e884e101262b246218d5b11de22d447988cd11f6166401484e5157200f42688c450112307c1f4817505c22fdc79a95f101e6121494380bd1896069461893d1188e13c40a782528113018c268803d1886024c6ad88ef116a022420f82e11e6902267cb95a080c7024c06584e500c602a456492b311e6234c05580bb06e6138462184d10cd2022409340bb89c2018c56483df188502ae56492b311e624b4494815f183d02a62728e6d0126018c01483d1135a2aba049c4e5189a1394640802909ca3b32028c2e1007b0a84014c03d0052047c1a38c88807b00f411b8029023e0d1c9c5403d807a0a5a014c117023e01440c5803d046e048c04982c307260a5c163938b005212ca028c051007a047c54b84e50cc9014601e8237002a139409184e700a2045c049839305aa0b4423d89f3033619946658f750e122d9460280910d3a05ec59c4093807a2982028c03d002a139409184e7020e066c08f8a6105d6199416190190d3a30141c585b917e5012686790c1089e41f201ec0d1007a07ac2c38a1105c2139427384d107622c04529895b24fe23bc983804906e604a49e1828117ee0b2c62240498246008427083b101a200f450884e709ca2c044ad8a5324fe23bc45a9307046e0b84268819b17f608bc0f58587271a012400a80c104d64d845b98051012603dc13380a9084601bc13a89d319de4cb43d589c117f20b3c62a40a997ee3f146224093883a19a479a806f94ae0ee406c4051802a1394af293c3043a107479a404981a200f45b98a1109c20122014c4e1005100f6017803c8093139c7ba8123002a0344060823705c20e9c05481b52bce253a01ec4e10042045c068823705c21394082803d0092156c0148d430eb20e9c25980aa809300f41b980150246041402482b909c200840688117046e0b840e4832109ca041c02881b70b0e20a404995e514660df4515405186e600540918049057203440608117046e0e8417082a303920c84272810700a2077c6658a3319de28ac03780bb01260bda028c0d1046e06da01ec10501a208dc1708015036e048c08281bf09c203d405780150092052401080d10182045c11b84e503be076c01e82931cae25ac0378cef00a100f62c38123002a0ae413f82e10642139427381071e76065cb28806d109233bcaec80fb1a6a276412a803d0e6e066c5808a5318aa31845fc86cd15f2545a0cbc17106420054272812309ce041c0cd8b0114a6256c2e8822f11e613444128e2d1782065c67791c72b9906fe270810501ea02bc00a812300920ae40a4802101a2045c11b82e10546072427284e7020e0b140db81df105205c41498b0114a6256ca52937f14664b0451541b7a66a10da07ac1230042005406880c1022e08dc1d082e1005212cc07a843682530d14160410585c2139c1a4894e8183096484f408d89c21c2427282a11dda0b840468f970aa5023627284d109ce066c0b6808d1dd658b44ad894a80a34dfc665404f8aea18f2024c3491dbd00a601784e51a86156c3848553030a14ec0b18149023e21440948587094a363c01480490e5a19446c6404989ca139c5aa819b0faa174447a891b11e6209410681710d561ecc4db83af14a630dc1179505032e232c229937e8053083409282d10f6d00560248014803b139c0f18d771af20fbc6b6401599ea007425784d109c2139409184e7020e41dc01482a327d6378c00785530a52005430391a91bda271a00ac029009e005400e84e109ca156c3a793eb002218b415180510e5a172c34887151de20a7a028c2a30f310056272801d09c2156c3a78d4327d60054008862d05460414257898f0e02441c1248777018204e4ac4404f803a) (q (ReplayFast.packedGroup 6 0x1dd415180db019a008c6a480fb19760e62081c203055103ee72591a90ab651cc6778511060903de26f870d1c96008438480f314c2036c0668e87283225b437084cf09c603dc05291a904ea09dc036855b2c6a33bc62f805281ef0b2421e902681eb03cc06e8a6081e71f7407984af000e00841cd841306761c34743821f0f8a1184426839881e70b8c271800709be32d453440d9884a47c48f684512171012e526860f150e3974603804b01a7089c95940d1802229da065cc430196138c62d40cba802032c62f81150e561c2432f877a8197032c62f9400819731842e7872b01960dcc4f686e11d92154c1dc94f51865032e3ec8c612786165436584cf0196365c08389492786165421340cb8336139c54f40c5805e18c2061c39b015d018e0a4818900c5030619f83aa817705d439080610dd60d6a055c3dd0582074200ac621112e22cc48c8af508960052054c3f909dd0286008880081270a7c2fd408d97be58145f440858df22aba03fd4390531018e059810903ca0684042405781660472028c55f2b1a114c7ee404d8c3e3742018c555008900a69688558803b088c01f83350656463200ac01119d24a0c96c401385de004601884e509c2156c01484e1002213940318a0f006201340288117005205a400a811f0026255c00e82c1174a12d40ef853b00c60e4409284e109a2015c0918069805e0b92028c0130052013408b812509c2134402b801109ca01445088b09280224aa028c02900c60e440268117024a1384268805700a1018e018804d0052045c09284e109a2047c008801509ca139c0c2807f012210b40318069036207140e08fb52a8101a6008803109ce13940148125022e013426884e100fe10b400982e1023e28440f8947f0f86091c7104063812225bc0d9816903be06ec081405786e601fc1ba404d89c213f4018c03100ae255c009403180260b84014804d0062060c9cf82628063138401880150246018c67780110052322c268844080c7013401489ed0089013602b803100260b840928117023e0044014801509ca048c1cd83910ea213842688063262201342e4839480c71344009802900ae0b8400884e71422322c10b86c904dd017675d890480af00440148112809b26fc0c28ced07460242008c029009a0e6c00982e1009a1f6c009802900ae12943c987750eee3cec4ac839115fe00441f84057804201343a587010e0e018c12586c3022a00a40b484e5009a0dcc2c380570e96092c3ab870100ba1e1400982a3002a048c27085ad2b9628ec84a916722f20d7c8b8405780ae4f0c5894063802a047c25a404d805201345e68013015e00a4028c4e501065004061404d8e021c1c02681390f72004c057802909ca045c092803100c60dd4aab897d09c20142026c7010fb6004c057802909ca045c0928031009a063c3bb813d00c60dd496884e11ec1018e034940101050136395874904c5007602682f480270074009806306e65002031c063005202340c58bcd06ea29843959557085207e2046c01d2802004a041c16900ae00fa009c4e509c2004c85785530052020c268806309ce04540b4808d00ae00fc4f786690cda4e7c37382dd1ed5015e02b89b0811b00a42708013215e018c2728083022a350c3ed8429031d020e5a08120802700a41cd84d109c2018c014801509ca048c3a580c500260174046808319de46a47cd408d80ba031408a874b0fb60834102808319de10a43d74083822a330c5b18d1280a71564022401d89ca00740148cb700c6005402982370316047c26885b9267204c425a933301062a5c0f884c313f60bf2029c02909ca00745d58d08803b018c014801d15be2bbc029808d07a62ada046c5b91e89020e014850900c6062c99c9333152e4a544d940538052007428484e71636134458886b109c22c3c3ea8adf00c6005409181690b724ce49ae8117096a4ccc49282f5136e01343298268803b00a4273822f003a342c64987d500a62dfc6828169162649fc478882f0b2e139c0148d0b0faa005409184e109a2340468186b1285643bc32981d7147607dc91e405380c6045c0c5823709ce00a400e8d0b0faa08bc682927f11e6209404185891a0e06ec0f880910292014a041c4e70052007468587d524fe23bc46d8063023e062c64980150b724ce425a848526662ab454b82a5252a07c200ec0830039014e0b88198803b014c03187db005200742c384290f2500760658053003a2f7c11780630f0a00a42eb88f311de233498388b508520eec1e9802115522ea44be81f91626149c5d381a316ee3e2c34482ca8107018c08a805389ce066c029822f24be23d448d84e709c213446b88d6d08be116a029c4d1089608bc00e8029002a1394091805306e6020c33486b12b8e194caf54053845e0fbc05c401d845e139c029808d09c2134400e86b108be571a046cd9305d23502029c02907222f7c031805300c600a4034405383160f4c0294069822a030a031c08d00c6134462984e7189e1a7427286a880c70234034806306e600a400a84e50246139c049837b070208b40508d2f1a6233c427084d101a619a468b8d1f0d6243bc21c82b70ca62952050c3cf0119024e046802901260f3c57e4093878e023603180290126023456e83cb15d10236272802900c6024c04684e717d601a411b8373002a048c9e6838109c2) (ReplayFast.packedGroup 6 0x9346c0801520fa00d4012803f01ae12b425190b721964314194955e804b002486080250012430401c84a32189009625690ca802b002425790c08013433c012931108160024012856321360acc51f80250ac6426c1598047002a432c205851b00b20114863847f1b9604ec17280dd118a20ca00ac0370962005201bc025081605642588009a13601a40044015808a102c23f84a5218a41f401b80250c420fec2ed808908960b9415b8015101a338c0e480490f0a2a4425b8507014a04f2024c47f219a431c34280990b760f6c2ae8df328ce42dc95088b104861bb448788370cae4b62004c40b009241f484d80a5004a11fc7c08937219a066c41e844b01f20b949508097008a04f40548d550bc21cec007801b02ce06ec0044089881641f415b8a19262200962058089004a028c205809a81472cec02440258112029423f8025037e012204dc40d0113426c159909b007e430404d907d01122a9a04dd09b218200fc25890cb0a420cd44344059a18211fc012809b0a42146c01f8045218e011c09b86f300b20774a0680a3022d009686090cd0282103484d8a71004a0a8c15d92bd215a210434387f711ae026a012d0a9219a103484d809d017e04dc012812d21850506860840d213605041518a3e8283029406f40bf807e148404dc4b12195025e25b84c119d24312044c04920fa430401b86210a3e148402290c7219611fc37980890822223444c92a1012e14a429a90c325d642a40348b3b2135025e28894bf0aba35bc862408988960b942ed80be809341f48608621215a11fc04b80490a3e148402290c72196176c04d808908960b9405fc53500a6206c0ae872c813700dc310809a8093025c83e81cf0091025e856907d218200dc31080971e72026e0f48890812f430483e90ad055e188404b8807121e25445c7859b017e432c022885b094a176c00a90c4812f00fc83e90ad012e0abc94d809a817f00fc856907d055e025c04dd081073a37cc7b490b680d341f4034802f0d96099c86080370c42026c208888d112e4a6c40680bf005242b205fc2b505120a9c4a880e7059a08945eb409b94be112c1728a952352352c8624069a0fa050466890c10282426c04d90ad006e1884b2980690d4a1a8c3c285eb08fe4334172865d10661cdc6bf4069a182245c44a80691ca1026e01b8621017e243415481c90642055404d4141a18200dc3108b3b215a0abc34392d71152243c225929b05120b0c984868105c904e61f0846f0089045e0a187b50381000e3e3871b04f6000c0fa878d119e1b3439e402b805601dc9724115916e497c3cf8742820b306400bc0170e1204543ed87930eee055a00bc7010e0e005c0a281ee802f1e3c3dd872d008a16b4384811502d21f6c3c7818f0e521c9c39685c70e021c1c00b8331065e0c8c8aa914d06363de46f84017ac1a1c2408a8169020a005c608917309e6304a082c7070e1204543ed820b1bde041408b8ba919ca0f4c0b88140822f080c0b8840e820b082c3ed95e30e021c1c0a2819b02722ff46f78115020a045c4c98995175208c410187d7078e05e49f78bc482f305e49ca41058e021c1c09c814503362ff43848def022a0f241e98a1319ca285408293ef041e31b20b8c5c7031e280414a8170841f05e436c420b8e1204543bb820b170633e41db8d0484171ddc384811519ca080e1d983c9173108061d983c907022ad2096c44d025901ce080807280b3081402c41658b9e05920d2c1a501bd02fe15780be83fb14dcb1041a38616068a000c2ad0001000e3e3800283f301f446841f38dc6097a0cfc4af07c212b425191412366496c92c819f249d05ae0b591e483e3007c4b941ef8272004a049cf4f26460292047c5af2625008619d87090042004a008c011012500a6008808e80430084014404b8022012a054c0110151043e008810e818f004406341ed80220d8a0f3c011041504fe008813e83cb008421041e380420fb20edc0210479075e0088b9083ab004415e40ef802203ba0e8c011065907360108e5282cb00440b24005804200120e2c011039907060108e56837f004467341b7802233ca0dac0110bf506ce0088c068363008441f41a780220ffa0d2c0111a49068e0108e3e834300844114197802229ca0c4c0111f61061e01084968307008420b417b8042261a0b8c0210e4905be00894e682db00844b5415f804225a209ec01109dd04c60088a8c82530044549412780222a3a013c021004d04960088a6c82470044537411f8022298a08ec01114e9046e0088a88822f00445354107802229e2082c0111531040e0088a7a81ef004452d40f580222992079c011150103c65578eb714a5037e00882f0811f0b4417740418fc20274764932d05c603c200ec4b1003900f61c180b880530e6c1cc884d07d9007627384df011e010407b80f501e6137c2738e87043e50643bb94c7005e133c003810509c6029412e802901b603340b480a523521b2c00e94cf0196429451685ff0836040a00ec695003a2bac01e40299026037c04e827712e600a2082c4df13b5010665a84af008103ee3bb8e86808303dc3708007072e1f7426780f309be03ec2fc93511d0e138c3bb80cb2bd611140208e1a81f703dc00387dd26a2244207bc0f309be008419087090e1a1c1407b86e1068a0cec26784e31d0e506453082bb094e)))) (q (q (ReplayFast.packedGroup 6 0x27ac0108035067e004c1398046806b21f43ef8793002e27ac01084dd10ae17e42f18207040a1dcc9a881c70582033406d803504ea1b7c02140218ee60082023c5e10231010e2ab8f3126f657b4022403b80763eb410083b715d900be1468012802b00bc68c8014805f263423e80431a3207b4a5a862f165e0ae4009802f008e1b040d1823e80eb46ac8ce8af5221901b6151801880d7040400940578586004a01cc0571eb1001e0038038806f001c01b4021800e0082014c007005101a600381e680a7001c0cd4051800e04fa027c0070631013600380ee8097001c0e84047800e06da020c00705f500d600381a6805b001c0d24023800e424200fc00708bd00760038fc08037001c09e4013800e004a00cc00701bd00068528a3b00a217fc51680d903a60002005c0170b661f7c12240099906001e26f86e1000e002c0048928800f001c00484e30241002e271800b0032001c00484e300a6133c6574019a6f6006400384cf0cd2006c00484e318be3bec0c58559010a33bc78384ad0b2e564a00dc019099e001c334873503e61dd43734019800e002427184cf0cd200642ad8cae8033002462f84e31df64dec2ac8cef095a3c1c58a95928023096412d82751e51001e00480070731002e004855a800f138c00580cb06e600240038023068a003c10484cf06421b2c02687850ab6428435c90f6801f02e4063940102fe040a005c01b0032001c0078011001600242718a2f13c5006e00580110012138c1cd939f014d006600580cb0012138c67e804a8023002c00484cf00220d9c0f980190e22001c3bb81f11fc1004600d84e300160024008401b899e46a400580cb00324dec37092f519dd006600486dd0dc6207a008d2d1179a014a007c6e126464dec00580cb0022006400784cf088a002c6da818523521cc4004833680334a0400584cf0012138c00c8db52352156c15c8de88033002c065932326f6004600484e32bd5002e004839709c6001c0088aeb00160e2c05c801b0032023400e80750069007605280af095a03ec0ab401b801202e427182e30119002e004839726f6024c171800a80331f740038e3304ee29843bb80ce8023002457584cf09c60134016400b80120e5c9bd8b1d144e0292004c0170016002425680071a9e07ac089400b802e138c04d84e3099e1b8436e937b0016002425680071a9e0f849f5834b03d6003c55e80110886154cac940118fc21ca40c78007054202047764009802e133c271800900170dcc0268cca80134dec370800905c6002c36e84cf09c6001c05291a900821c2c396855300221b9c0278b7a80231f842e5800704f209dc301800f0032006c03681b103fa18f428b400991fe138c0048373199602a4004c6e114c20b0c00583210012133c0038017014a28c48d48eb114aa17fc49082a1052e429419f928c80171b8427180070022002c00f8a6126f6007405282d103c233f403480be803b4dec00e401fa6f6007437082e3002e002c0088009099e001c36582c1050200b4852841b008e30344308bf08017004437084e3000e4dec00f806b05c60ae400b801d0016024c0898cef050a274c931406b802e259200fc0170719007600886e101121d5c6774011899e005c0088c8b0889004626791a926f60294008800f15fd00463f086dd099e46a49bd80a50722025c00b872b003a387403584b9074a1a4438b92bb003e07fc171801080d7138c00382c106b900768d48443184a36d400d806b0cce0e9400e4009a6f6002205fc0cb1991002600486e1099e138c05f80d7014a46a451680cb1bcd035e00486dd0fc2005c11040bf80120224054c373002e133c271804d980a0134a0087cd18ca2b546b98102809b313456481f902390026271800911fe01341b98345214e031ca0080a91995013647f80090dc2138c02680bf01ae0f84516809b8136332a06bd1bb214e466c8d58451013502fe26791a9014a4fac256961a809b138c00b88ff0012133c02691a9014a12b41f08abd2371013637080171dea23fc0048a2d095a28b427183e1157a27948534009a6f6093426784e3000e002402680171902314c0798c6b07ea0fcc2ec845911de0ac49838bef05c60b04a1f8c02809b005c2718c0480131b84267800906e6026c02690b3145901363c284e3095a4fac6a7804d049e43ea026c007018e0f440f581d7155d0026003938906421b84267873709c61b2c66580bf0eae0024910932b08a201349f592090c66003c17640bf800e4e243658cdf24b646a4026863b239102a656a807d0205028e1b995d6813b0754630407f8b9601fc00b962e8137032c9bf409790560e6a044c0cb072101a60038bc880ab0394088401d800e0b040da4007996a1b8400384af00aa137c00e84cf07320e6c0658cef06762f3c612405589be001c271855a803b001c26f84e3003a027425780a50dc2042c53082d100aa317c84c80ff04c1015600e84af014a2984168810b001201542fa81b2803b12bc00e806909be317a034c0a515ce1b8415f82bb05461b2c2ff8a2d214a106c3438474803b12bc01780a515ce0b94171801d1a6a09e426f80ca80b321541aa40499e86060a023c6850566495423a832f004900e600980df05a2222a01bc0df1d32004a01ad37b001100960048015a6f611f40224009a19e002486080150272426a00ac0092182) (q (ReplayFast.packedGroup 6 0x23d448d926f11e621cc119801f08961f3c2b5856909e2132c62280e90d623a0422d9497251e1224243841d00b6196405b850106fe1ff462494cd2a462deca438c1e801b014c08e82330032007c225801b0e6e2b240c580af01a60e64234839b00fa01ec03b832103f605cc0bb816b001a1ac403a404b97aa02ba01bc597188d00ae1408019023a014c146805f17ed007e00d8737023a014c00f802b18a60004b138c4c805700dc015801b0e6e007c42b80c726f643d42ed878b21f100de00d8737003e215c063937b21f900ae626805300361cdc00f96270239006e08e8ac9045602e402980370036137419284cd1886031c622841f1919006e6238c4d006e0724029804d18a61f2400d8c31023a2b2411589b51372297447a926f078600ac62180c701d60d5c7e8805502a2052c022c0e325c900ae6268ac9009a314c52e88f524de0474115802b251e01d2015c053023a26e44da8ac9003630c401b81c9009a314c52e83c300560efc00588fb11de01140748074808b014c0268c530f92006c61883e7023a2b2411580b9017a019c7ea8c1f031a31241c7854d008900ae0fb81a9035a05ac0158512806f006c0268eec806708ac50b9674803700dc08e8053006631343ea804b018e413400d8c448097013462980330095013600b80b880972b24029811d189a311c3ea927f11de236c45a8c4b0b1208ac4da84cb188a027c877904d02b62364244861b00f632a406a8906806700cc5a7806d1d6e2f7a019cc4b188e1374564800118a61d8c1eb800b029e02e4063937b0b4631242a59095068e031200dc0530096031c20e8053023a310c56487d5292a23cc453845508163f44059835701c60394119845701d602e400b8c53136a26e42e7801b0066312c2d78b4f029e311a019c033079a04ac9d18a068097310c08e87d50b9e013405c801718a62b241c4835711de07dc07388db17ee3eec025848505ce312a026c0c7188604742e7873700a2215c4ea8bf700960134625807f188e162483a925880ff43e42c48c4680fb01f408e80c70faa173c087807480fb047403e822f06e61f54623927f294a23cc47788f502a6052c439891b001601fc040838f022a02e2040c07700f60dcc3ea927f294a23cc4778153029624b445a800b068a0e3c05c80ed0102003608480b31886003404c814d00eb132c622400d989226d44dc8c430fea00341f58845112e12fc46f8c452bf210bc237807481031e7c93e407f80ee01ec4da89b904660dcc1cc8c1f0e6e0fa4043810900ce02543fa884f121602044ea807f116d02061f4807700f64c1c3ea819d04660204359805f1c2a0b3405d86870c360c42040c07f0101021e03b807b0faa0674119816b02ca038c3fa884f121601fcae380818da6186c7d386370cc501fe3cf86af025d017e4d0962880b3070c009405788de12d2028c65b00a5011e5658c5508da034200dc5510035010e0dc80c1058100d61c1863e803b4ae469e8b7a8017002c6044015846207dc0d581af146a00ac088400b802a002c0008035008600741e785811d6e2b7200ec00b003a30640218325099a00d46058123079e0ee4023823b19363adc67d40478016325c75b8cf68087002c0008112807703a435887d704620f944438881110a205445d891b251e12fca4480770c721a6c34b85f70cc61d84483806111321c7c21540358016000460d401d9816048c416800b0002022a00ac4dd0017303c00a8bd9182a0074604800b179a4f0a00ec01d1812002c02b8c15002e00ec08d812927860ee401a81308077015c5f8800b182a014c60482350bae23ec4448941003a005c691803586e6299c14683750f621e9c3d9839f0672073403f82c0803b00745a4400b803230542c4859500ae00740298c09001603d45ba8b89170a18fc00b8e990075002e60a80531812258447d8889046a00d4094858b01ba002c2428495029a347a01acc09002e30640c58cea803b007460483d1183500760828123182a014c2cb80210396007432c96268043195435793a6803b305411480530b2e175c4d589a90e6e23d448d926f11de236c45a80152c4e007402180350d4e243c44c92a10fda08a40a688d9251e525c6b794df0042164201ac03500a5010e60a80530faa1ab43698685029a1fb2010c6830ec61d9c96e401580a6048c00a8021182a58a447a926f158601f402190d31819010e2658c0a802b048c00a80171832008460a82b7010d0086010803589962f9a010cc15002a005c010801d024e3064b138c148043005c60c865b0da2249447b8961181100565ee8c1a801716bc0dd81eb0afe266c25a40018b660002002c01526f5000643e80050bc250649a887df0f2625549f784cd09ba071c00b81350aae00d400580cd01b6057c0218013057e02cc00b8557038a1dcca0c935105be41d405180e1000214cc4f58021004a02e402980c72b7e017c65580d08003005c2ab8de326a24a646c583012b5e078c000877a808746a42a382d700a1002e43e81c712aa00d4002801709ba155c6f187df0f261dc43b99351099a0b0425a800b26f6337412c8349067e36140c88013028e24a402c834f18ad001643e8955038e001401ac73b057612d2002c7df0f261dc43b9941926a225549f784cd09ba071c09a803503c63ca4002877b2c3211049bd8cee806b1f7c2f18793002e) (ReplayFast.packedGroup 6 0x21fc40a8883104a05d474c8b5913022614190800d0fae01b49bd8ef503ae14b400e8079021a00940ca801501c602cc1a2925d0156100499d400d8002001c006806d024a3adc0cb400d8006000407983d1023d002e005800f09ba001a005c00709ba002c00c8007047202e4002800300a6566c442891b110e22ec40a8883104a22044168387045a1f5c1f28001137a31842da8eb7186613340238c550d624ebc46c928f001a02b404c807b00c61c6c1f581730331002e05c80050006014cacd88871176220c496882d000e002c5a883e30d7e2d5c5a584d3294618045a9400b80060f4405c80050006014cacd8887117620b4003800118c236c42a484d3023231ac30094a2800f000400280071dd6000c0088381070e0dec00580b900063bb4150802f002e30bc1e88b4a802f0c1c4b1820d07550046001822d00a656fc44388f7003e03cc52e8106800f000c0368001000a014c008810310b22fa458080dd000e25044418873005e4a34a3a82c1037a0bcc18387b304b200b4614826706b1001e0dc944320560dcc0038dc88023006400d8001032e000c00289ad01720374a008373070201bc005872b002e004c5d883390021005e39580130672005a00dc00501ba000ca0083810036002a008c0dd00a60b0412c8c21093202c4242814d18d60ee461a4007ab4a34dc0088006802f0b44147840703822dca000c027000216e414880188003005c001802306e6009c000800500a602e41cc802916b618fc08f402980060dcc0298031000600041f18c750002574c5e1830700524de2011c00500a6008c00b80b90056047cb1488fb1112566c001402b8046005c0158053000600c631f8839020d00ae00280b9070e000a011c027000200145ad801718da053c77d8001002e02e4011800502de00c401f834125564b4461440278006001400b80b9135a001400580030702005c1cd80010106005c0618018804301b45f0400580da2afc0018005002e2b6c529808b07a22abc06e801b80260a340214005817201b455f800300422b5407b8053159e00d431f801b00160dcc002892915b62abc1de83b7158d0086001802100022b6c1e880f0804301b455f401f957a4e1a00ec887102a220c4128231006608440c9814b02a2044408680550089006e1f282330f9652e42ca940100ba589c47787390f0e1b34030400f81a2014c07c80b90006003c07b81890e81003e007805301f202e40018001105a2b6c00d800507a2021200dd34d099a2b32007c44b003602e40288019003e3bec007844b0039007e00189ad2c0a0dcc5e68929010a0f441db8e6d077a2b1a00ec85726f63af200dc0b90896215c028800526f6003c75e400980764d32002c019003a000c01e800b000a0dcc00f80af001224a40c48c5f003603e4010802725a24ae404795ae804f4dec42b8f3119de004c1f084af038500869bd885706d228a487a401f803a0014741855a803b0014001803d00160dcc0b08163125200742ad85570472229439a939f030a1b9c038864f02f6068200ec009000a317c07c8857033e001442b800326f6317c0c489290316013c0a4837319de19a4009801f099a3bec0758a52800b000c01e800b00da4264494802102c2058c00281d9019207740e6816d00d60242002c027000600f4005802102c601b484c892906e600749319261002600140e184ec800b001419e825b0572076c1b693f3008209c40c38326803b009c001803d001600840369099125200741b980a10026058c0b080fd03be06040b6828f058202c419e825b04e621c42548afa804f000c01e800b004224a400e8555004e176c0b1801304722ac423e827108c610fa010c021004f01b406e9098804307ac2da806d2132000c01e800b1252004c1b8818b08463bea00ec37300da4264004892903124b44010854908fa3becb1488f50056009c00e402ba4de24a41b992d106124e7c036909903120024001803900b207340398c00804f56bc19e808e80434b44184939f25723c041628435039a070c19e825900ca07ac013856f1a19007e14680690df614fa00dc17d030207345b9400d8d624a12001c003189a137400f4003800600346298595188d003600185870032006c39b8037169e012c9894003801a014c08e801f0006121404f80748007314c0108c4b00362b240158053023a4e1c47988cd0b9e1cdc62380030ed214946248c1f09e20072010c021169e006400f804d01ba16bc9e2805724c612d40f28779009101360108b4f011e0062015cac900422d3c029811d270e23cc469801f0036016c026802a801b006c0108b4f00a604749c388ef116a08cc0c5800d0229016e0108b4f00a60474119801b0f9e311407486b11d021074015c01b0292173c00c873700a60374099931316e6314c2d78c471896000c3b48c49183e1cd43738545206211a4003830e8043014c08e938711e6233400f81c900563bb40108c4b099616b46238c45013e12146ee84f11592053c2924021805630c4029811d270e23bc46d93cb2a6e0f1447a891b00320a8c00f801b0f9e26d44dc80210996311c622942b09f252242438902809b10742178dea8057014c08e801b003200ac0108f6b18964e1c47a891b054626d44dc804d0f3a1d8c3b3876b0866240c8d1404d80a6047400d8019005600847b58c4b054626e44da8365270e))) (q (ReplayFast.packedGroup 2 0x2c003800300020014029801302263bb4150828d002e00245b08c2f14ae05d405a84cd18d50026005800102263bb41508013051a005c0068737000a000c116805307a226144c08b4b06f656fc007844b099600245a9400f8016000c002822d00a600040898eed0542004c146801707a22d2c1bd95bf110e) (q (ReplayFast.packedGroup 1 0x8475b8c32800b000c00083b9000e0024006800b000a1334192800f1d6e0062007cc39047630d2000c009000e002c00084dd099a0c9404e4009801a) (ReplayFast.packedGroup 0 0x1c26e800300020ee40038009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35294 : (runProg 6 (evenMask 217) (s35294,get4 s35294 0) p35294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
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
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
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
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h30 h44 h76 h84 h88 h94 h96 h102 h104 h106 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35294 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,Z6570,(R u1 Z4 1)⟩,⟨(R u15 Z741 15),(R Z4470 u96 96),Z7649,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5220 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),Z5960,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3614,Z6722,(R Z164 u20 20)⟩,⟨Z1023,(R (R Z4783 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1864,(R (R Z5309 u20 20) u84 84),Z1864,Z1864⟩,⟨(R u49 Z2701 49),Z6080,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3769,Z6889,(R u79 Z343 79)⟩,⟨Z1257,(R (R Z4980 u76 76) u96 96),Z1257,Z1257⟩,⟨Z2102,(R Z5532 u96 96),Z2102,Z2102⟩,⟨(R u122 Z2992 122),Z6200,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4121 u20 20) u84 84),Z7190,(R u79 Z555 79)⟩,⟨Z1406,Z5105,Z1406,Z1406⟩,⟨Z2344,(R (R Z5734 u96 96) u106 106),Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R Z6344 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,Z6606,(R u65 Z29 65)⟩,⟨Z758,Z4576,(R Z7685 u118 118),Z758⟩,⟨Z1782,(R (R Z5237 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u49 Z2547 49),Z5992,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R Z6759 u44 44),(R u65 Z221 65)⟩,⟨Z1075,Z4877,Z1075,Z1075⟩,⟨Z1923,(R Z5341 u96 96),Z1923,Z1923⟩,⟨Z2775,Z6106,Z2775,Z2775⟩⟩,⟨⟨(R u104 Z397 104),Z3829,Z6942,(R u104 Z397 104)⟩,⟨Z1288,(R Z5013 u76 76),Z1288,Z1288⟩,⟨Z2154,(R Z5567 u106 106),Z2154,Z2154⟩,⟨(R u63 Z3031 63),(R Z6226 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z618,(R (R Z4190 u20 20) u84 84),Z7254,Z618⟩,⟨(R u30 Z1454 30),Z5136,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R Z2372 u38 38),(R Z5768 u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3242 63),Z6436,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R Z6655 u44 44),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4676,Z7784,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1812,(R (R Z5257 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2622 113),Z6018,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3699,Z6819,(R Z271 u38 38)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z4922 u20 20) u76 76) u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u104 Z2004 104),(R Z5375 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2847 127),Z6136,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R Z7028 u44 44),(R u65 Z449 65)⟩,⟨(R u122 Z1324 122),(R Z5052 u76 76),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2237,(R Z5605 u96 96),Z2237,Z2237⟩,⟨(R (R Z3095 u44 44) u58 58),Z6270,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4224 u20 20) u84 84),(R Z7341 u118 118),(R u79 Z658 79)⟩,⟨(R u30 Z1508 30),(R Z5172 u106 106),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5839 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6474 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3542,(R (R Z6683 u44 44) u118 118),(R u65 Z115 65)⟩,⟨(R Z913 u84 84),(R Z4747 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1848,(R (R Z5276 u20 20) u84 84),Z1848,Z1848⟩,⟨(R Z2670 u20 20),Z6044,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z300,Z3741,(R Z6851 u44 44),Z300⟩,⟨(R u88 Z1211 88),(R Z4942 u76 76),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5456 u96 96),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6162 u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z491,Z4032,Z7115,Z491⟩,⟨Z1370,(R (R Z5072 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2301,Z5683,Z2301,Z2301⟩,⟨(R u63 Z3125 63),Z6310,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z715,Z4320,(R Z7463 u44 44),Z715⟩,⟨(R u30 Z1526 30),(R (R Z5198 u20 20) u84 84),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u104 Z2498 104),Z5887,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3295 127),Z6540,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3375,Z6580,(R u1 Z10 1)⟩,⟨(R u79 Z745 79),Z4496,(R Z7658 u118 118),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5224 u20 20) u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2533 113),Z5966,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3619,(R Z6729 u118 118),(R Z189 u76 76)⟩,⟨Z1046,Z4799,Z1046,Z1046⟩,⟨Z1886,Z5313,Z1886,Z1886⟩,⟨(R u49 Z2719 49),Z6086,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z354,Z3794,Z6905,Z354⟩,⟨Z1264,(R Z4989 u76 76),Z1264,Z1264⟩,⟨Z2108,(R Z5538 u96 96),Z2108,Z2108⟩,⟨(R u122 Z3004 122),Z6210,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨Z567,Z4142,Z7198,Z567⟩,⟨(R Z1415 u20 20),Z5114,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2349,(R Z5743 u96 96),Z2349,Z2349⟩,⟨(R u30 Z3192 30),Z6411,(R u30 Z3192 30),(R u30 Z3192 30)⟩⟩⟩,⟨⟨⟨Z35,Z3437,(R Z6611 u44 44),Z35⟩,⟨(R u15 Z762 15),Z4628,Z7738,(R u15 Z762 15)⟩,⟨Z1788,(R (R Z5243 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u113 Z2570 113),Z5998,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3661,Z6767,(R u65 Z232 65)⟩,⟨Z1083,(R Z4888 u106 106),Z1083,Z1083⟩,⟨(R u102 Z1955 102),Z5358,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2779 u38 38),Z6111,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R Z6977 u44 44),(R u1 Z414 1)⟩,⟨(R u30 Z1293 30),(R Z5031 u76 76),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2189,Z5577,Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z6242,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4197 u20 20) u84 84),Z7262,(R u15 Z630 15)⟩,⟨Z1493,(R (R Z5141 u96 96) u106 106),Z1493,Z1493⟩,⟨Z2377,Z5775,Z2377,Z2377⟩,⟨(R u127 Z3249 127),(R Z6442 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,Z6662,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4694,Z7791,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R (R (R Z5262 u20 20) u84 84) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2633 113),(R Z6023 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z281,Z3706,(R Z6824 u44 44),Z281⟩,⟨(R Z1151 u24 24),(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2029,(R Z5398 u106 106),Z2029,Z2029⟩,⟨Z2855,Z6146,Z2855,Z2855⟩⟩,⟨⟨Z459,Z3886,Z7040,Z459⟩,⟨(R u122 Z1334 122),(R (R Z5059 u20 20) u84 84),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2273,Z5630,Z2273,Z2273⟩,⟨(R u122 Z3100 122),(R Z6276 u44 44),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨Z671,(R (R Z4240 u20 20) u84 84),(R (R Z7390 u44 44) u118 118),Z671⟩,⟨(R u30 Z1512 30),(R Z5177 u106 106),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z6479,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,Z6692,(R u65 Z126 65)⟩,⟨Z934,(R Z4757 u96 96),Z934,Z934⟩,⟨Z1852,(R (R Z5290 u20 20) u84 84),Z1852,Z1852⟩,⟨Z2678,Z6054,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z309 15),Z3747,Z6859,(R u15 Z309 15)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z4951 u76 76),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R u104 Z2073 104),(R Z5510 u96 96),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2929 49),Z6172,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4056 u20 20) u76 76) u84 84),Z7134,(R (R Z508 u76 76) u106 106)⟩,⟨Z1388,(R Z5077 u96 96),Z1388,Z1388⟩,⟨Z2318,Z5704,Z2318,Z2318⟩,⟨(R u63 Z3137 63),Z6316,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4356,(R Z7573 u44 44),(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5204 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),Z5915,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R Z6550 u44 44),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3394,Z6587,(R u65 Z20 65)⟩,⟨(R u79 Z749 79),Z4510,Z7664,(R u79 Z749 79)⟩,⟨(R Z1735 u38 38),(R (R Z5229 u20 20) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2537 113),Z5978,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3635,Z6739,(R (R Z193 u76 76) u84 84)⟩,⟨Z1053,(R Z4819 u106 106),Z1053,Z1053⟩,⟨(R Z1896 u38 38),Z5328,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z6091,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3811,Z6913,(R (R Z378 u24 24) u40 40)⟩,⟨Z1273,(R (R Z5004 u76 76) u96 96),Z1273,Z1273⟩,⟨(R Z2130 u106 106),Z5543,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 (R Z3014 u106 106) 122),(R Z6215 u44 44),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨Z577,Z4160,Z7228,Z577⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5126,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2355,(R Z5749 u96 96),Z2355,Z2355⟩,⟨(R u122 Z3215 122),Z6416,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z6616,(R u1 Z39 1)⟩,⟨(R u15 Z766 15),Z4644,(R Z7759 u44 44),(R u15 Z766 15)⟩,⟨Z1797,(R (R (R Z5247 u20 20) u84 84) u96 96),Z1797,Z1797⟩,⟨(R u113 Z2577 113),Z6007,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z244,Z3668,Z6784,Z244⟩,⟨(R u30 Z1093 30),(R Z4905 u76 76),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5363 u96 96),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2814 63),Z6120,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3863,Z6992,(R u1 Z424 1)⟩,⟨(R u30 Z1300 30),(R (R Z5037 u76 76) u106 106),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2212 u44 44),Z5585,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3061 127),Z6254,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4206 u20 20) u84 84),(R Z7283 u44 44),(R u15 Z634 15)⟩,⟨(R Z1497 u94 94),(R Z5147 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2384,(R Z5822 u106 106),Z2384,Z2384⟩,⟨(R u127 Z3253 127),Z6456,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,(R Z6667 u118 118),(R u65 Z71 65)⟩,⟨(R Z886 u20 20),Z4712,(R Z7833 u44 44),(R Z886 u20 20)⟩,⟨Z1828,(R (R (R Z5266 u20 20) u84 84) u96 96),Z1828,Z1828⟩,⟨Z2645,Z6032,Z2645,Z2645⟩⟩,⟨⟨Z287,Z3718,Z6840,Z287⟩,⟨(R u88 Z1156 88),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5408,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6151 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z474,(R (R Z3984 u20 20) u84 84),Z7070,Z474⟩,⟨Z1345,(R (R Z5063 u20 20) u84 84),Z1345,Z1345⟩,⟨(R Z2289 u106 106),(R Z5655 u96 96),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u122 Z3110 122),Z6282,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z689,(R (R Z4250 u20 20) u84 84),Z7431,Z689⟩,⟨(R u30 Z1516 30),Z5187,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R (R Z2475 u40 40) u44 44),Z5859,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3270 63),Z6484,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R Z6702 u118 118),(R u65 Z130 65)⟩,⟨Z960,(R (R Z4771 u20 20) u84 84),Z960,Z960⟩,⟨(R u104 Z1856 104),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2690,Z6064,Z2690,Z2690⟩⟩,⟨⟨(R u15 Z318 15),Z3759,Z6871,(R u15 Z318 15)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z4971 u76 76),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2083,Z5520,Z2083,Z2083⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6184,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z512,(R Z4092 u76 76),(R Z7147 u44 44),Z512⟩,⟨Z1393,Z5086,Z1393,Z1393⟩,⟨Z2327,(R Z5715 u96 96),Z2327,Z2327⟩,⟨(R u127 Z3151 127),(R Z6330 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4424,Z7594,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5208 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2517 49),Z5938,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3321,Z6555,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,Z6592,(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z4560,(R Z7678 u44 44),(R u79 Z753 79)⟩,⟨(R u102 Z1757 102),(R (R Z5233 u20 20) u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2541,Z5983,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z201 1),Z3642,Z6749,(R u1 Z201 1)⟩,⟨Z1070,(R (R Z4852 u96 96) u106 106),Z1070,Z1070⟩,⟨(R u102 Z1901 102),(R Z5333 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2757,(R Z6096 u118 118),Z2757,Z2757⟩⟩,⟨⟨(R u88 Z391 88),Z3817,Z6934,(R u88 Z391 88)⟩,⟨Z1283,(R (R Z5008 u76 76) u96 96),Z1283,Z1283⟩,⟨Z2135,(R Z5559 u106 106),Z2135,Z2135⟩,⟨Z3018,Z6220,Z3018,Z3018⟩⟩,⟨⟨(R Z588 u44 44),Z4172,Z7235,(R Z588 u44 44)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5131 u106 106),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2364,Z5762,Z2364,Z2364⟩,⟨(R u63 Z3234 63),(R Z6431 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R Z6622 u118 118),(R u1 Z43 1)⟩,⟨(R u79 Z788 79),(R Z4660 u106 106),(R Z7766 u118 118),(R u79 Z788 79)⟩,⟨Z1808,(R (R Z5252 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R Z6012 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z261,Z3684,Z6808,Z261⟩,⟨(R u88 Z1103 88),(R Z4917 u76 76),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z1989,(R Z5370 u96 96),Z1989,Z1989⟩,⟨(R u127 Z2837 127),Z6131,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R Z7004 u44 44),(R u65 Z440 65)⟩,⟨Z1317,(R Z5043 u76 76),Z1317,Z1317⟩,⟨Z2219,Z5597,Z2219,Z2219⟩,⟨Z3080,Z6260,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4211 u20 20) u84 84) u96 96),(R Z7288 u118 118),(R u79 Z647 79)⟩,⟨(R u30 Z1504 30),(R Z5165 u106 106),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u102 Z2394 102),Z5831,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3257 127),Z6463,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R Z6676 u44 44),(R u1 Z91 1)⟩,⟨Z907,(R Z4733 u76 76),(R Z7843 u44 44),Z907⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5271 u20 20) u84 84),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2658,Z6038,Z2658,Z2658⟩⟩,⟨⟨(R u102 Z291 102),Z3724,Z6845,(R u102 Z291 102)⟩,⟨(R u88 Z1162 88),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2064 104),Z5418,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2891 104),Z6156,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z481,Z4012,Z7109,Z481⟩,⟨Z1362,(R (R Z5068 u20 20) u84 84),Z1362,Z1362⟩,⟨(R Z2293 u76 76),(R Z5660 u96 96),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3116,(R Z6288 u118 118),Z3116,Z3116⟩⟩,⟨⟨Z702,Z4298,Z7450,Z702⟩,⟨(R u30 Z1520 30),(R (R Z5194 u20 20) u84 84),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5869,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3274 63),Z6535,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z148,Z3585,Z6714,Z148⟩,⟨(R Z965 u84 84),(R (R (R Z4777 u20 20) u84 84) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1860,(R (R Z5303 u20 20) u84 84),Z1860,Z1860⟩,⟨(R Z2697 u84 84),Z6070,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u79 Z334 79),Z3763,Z6878,(R u79 Z334 79)⟩,⟨Z1247,(R Z4975 u76 76),Z1247,Z1247⟩,⟨Z2089,(R Z5525 u106 106),Z2089,Z2089⟩,⟨(R u113 Z2953 113),Z6195,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4104 u76 76),(R (R Z7165 u44 44) u118 118),(R u15 Z524 15)⟩,⟨Z1398,Z5094,Z1398,Z1398⟩,⟨Z2340,(R Z5730 u96 96),Z2340,Z2340⟩,⟨(R u127 Z3162 127),Z6336,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4452,Z7644,(R u15 Z733 15)⟩,⟨Z1659,(R (R Z5212 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2525 113),Z5955,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,Z6560,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z6571,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),Z4476,(R Z7650 u118 118),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5221 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),Z5962,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3616,(R Z6726 u44 44),(R Z165 u20 20)⟩,⟨Z1038,Z4785,Z1038,Z1038⟩,⟨Z1868,(R (R Z5310 u20 20) u84 84),Z1868,Z1868⟩,⟨(R u49 Z2705 49),(R Z6082 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3773,(R Z6896 u44 44),(R u79 Z346 79)⟩,⟨Z1259,(R Z4983 u76 76),Z1259,Z1259⟩,⟨Z2104,(R Z5534 u96 96),Z2104,Z2104⟩,⟨(R u122 Z2995 122),Z6202,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4122 u20 20) u84 84),Z7192,(R u79 Z556 79)⟩,⟨Z1407,(R Z5108 u106 106),Z1407,Z1407⟩,⟨Z2345,(R (R Z5735 u96 96) u106 106),Z2345,Z2345⟩,⟨Z3175,Z6402,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,Z6607,(R u65 Z30 65)⟩,⟨(R u15 Z759 15),Z4580,Z7733,(R u15 Z759 15)⟩,⟨Z1783,(R (R Z5239 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u49 Z2548 49),Z5994,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3651,Z6760,(R u65 Z225 65)⟩,⟨Z1076,Z4878,Z1076,Z1076⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5342,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2776 u38 38),Z6107,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3830,(R Z6944 u118 118),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u30 Z1289 30),(R (R Z5014 u76 76) u106 106),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R Z2158 u44 44),(R Z5568 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3037 63),(R Z6227 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4192 u20 20) u84 84),(R Z7255 u118 118),(R u15 Z620 15)⟩,⟨Z1490,Z5137,Z1490,Z1490⟩,⟨(R Z2373 u38 38),(R Z5769 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3244 63),Z6438,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R Z6656 u44 44),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4680,(R Z7787 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1813,(R (R (R Z5258 u20 20) u84 84) u96 96),Z1813,Z1813⟩,⟨(R u113 Z2623 113),Z6019,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3701,Z6820,(R Z272 u38 38)⟩,⟨Z1129,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1129,Z1129⟩,⟨(R u104 Z2006 104),Z5378,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2849 127),Z6138,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R (R Z7029 u44 44) u118 118),(R u65 Z450 65)⟩,⟨Z1328,(R Z5053 u76 76),Z1328,Z1328⟩,⟨Z2238,(R Z5606 u96 96),Z2238,Z2238⟩,⟨(R Z3096 u44 44),Z6272,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4228 u20 20) u84 84) u106 106),Z7354,(R u79 Z659 79)⟩,⟨(R u30 Z1509 30),(R Z5173 u106 106),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5842 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R Z6475 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3543,(R (R Z6684 u44 44) u118 118),(R u65 Z116 65)⟩,⟨(R Z914 u84 84),(R (R Z4751 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z1849 104),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2671 u20 20),Z6050,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u15 Z302 15),Z3742,Z6852,(R u15 Z302 15)⟩,⟨(R u88 Z1212 88),(R Z4944 u76 76),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5457 u96 96) u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6163 u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z502,Z4036,(R Z7116 u118 118),Z502⟩,⟨Z1371,Z5074,Z1371,Z1371⟩,⟨Z2302,Z5686,Z2302,Z2302⟩,⟨(R u63 Z3127 63),Z6311,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4344 u106 106),(R (R Z7481 u44 44) u118 118),(R Z718 u94 94)⟩,⟨Z1553,(R (R Z5200 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2503,Z5890,Z2503,Z2503⟩,⟨(R u127 Z3296 127),Z6546,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R Z6583 u44 44),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z4500,Z7661,(R u79 Z746 79)⟩,⟨Z1712,(R (R Z5225 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2534 113),Z5967,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3620,Z6731,(R Z190 u84 84)⟩,⟨Z1048,Z4813,Z1048,Z1048⟩,⟨(R Z1892 u38 38),Z5314,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z6087,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z364,Z3799,Z6907,Z364⟩,⟨Z1265,(R (R Z4991 u76 76) u96 96),Z1265,Z1265⟩,⟨Z2109,(R Z5539 u96 96),Z2109,Z2109⟩,⟨(R u122 Z3006 122),Z6211,(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨Z568,Z4144,(R Z7200 u118 118),Z568⟩,⟨(R Z1416 u20 20),Z5115,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2351,(R Z5746 u96 96),Z2351,Z2351⟩,⟨(R u30 Z3197 30),Z6412,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R Z6612 u44 44),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),Z4632,(R Z7739 u118 118),(R u15 Z763 15)⟩,⟨Z1789,(R (R Z5244 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2571 113),Z5999,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3663,(R Z6774 u44 44),(R u65 Z237 65)⟩,⟨(R u30 Z1084 30),Z4894,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u102 Z1959 102),Z5359,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2806,Z6112,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),Z3858,Z6978,(R u1 Z415 1)⟩,⟨(R u30 Z1294 30),(R Z5032 u76 76),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2203,Z5580,Z2203,Z2203⟩,⟨(R u127 Z3051 127),Z6244,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4199 u20 20) u84 84),(R Z7263 u118 118),(R u15 Z631 15)⟩,⟨(R Z1494 u94 94),(R Z5144 u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2378,Z5779,Z2378,Z2378⟩,⟨(R u127 Z3250 127),(R Z6444 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z6663,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4696,(R Z7794 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1818,(R (R (R Z5263 u20 20) u84 84) u96 96),Z1818,Z1818⟩,⟨(R u113 Z2634 113),(R Z6024 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3708,Z6825,(R u102 Z282 102)⟩,⟨(R Z1153 u24 24),(R (R (R Z4927 u20 20) u76 76) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5399 u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2859,Z6147,Z2859,Z2859⟩⟩,⟨⟨Z463,Z3954,Z7041,Z463⟩,⟨(R Z1335 u94 94),(R (R Z5060 u20 20) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2274,(R Z5636 u106 106),Z2274,Z2274⟩,⟨(R u122 Z3101 122),Z6278,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4244 u20 20) u84 84),Z7424,(R u30 Z677 30)⟩,⟨(R u30 Z1513 30),Z5179,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5849 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z6480,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,(R Z6694 u118 118),(R u65 Z127 65)⟩,⟨Z935,(R Z4761 u106 106),Z935,Z935⟩,⟨Z1853,(R (R Z5291 u20 20) u84 84),Z1853,Z1853⟩,⟨Z2681,Z6056,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z314 15),Z3749,Z6860,(R u15 Z314 15)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z4966 u76 76),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨(R u104 Z2075 104),(R Z5514 u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u49 Z2930 49),Z6174,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4072 u76 76),(R Z7140 u44 44),(R (R Z509 u76 76) u106 106)⟩,⟨Z1389,Z5078,Z1389,Z1389⟩,⟨Z2319,Z5706,Z2319,Z2319⟩,⟨(R u63 Z3138 63),Z6318,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4364,Z7575,(R Z722 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5205 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),Z5918,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R Z6551 u44 44),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z6588,(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R (R Z4525 u96 96) u106 106),(R Z7673 u44 44),(R u79 Z750 79)⟩,⟨Z1736,(R (R Z5230 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u113 Z2538 113),Z5979,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z194,Z3637,Z6742,Z194⟩,⟨Z1057,Z4825,Z1057,Z1057⟩,⟨Z1897,(R Z5329 u96 96),Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6092,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3813,Z6914,(R (R Z379 u24 24) u40 40)⟩,⟨Z1277,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1277,Z1277⟩,⟨(R Z2131 u106 106),Z5547,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u122 (R Z3015 u106 106) 122),(R Z6216 u44 44),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨Z579,(R Z4161 u106 106),Z7229,Z579⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5127 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2358,(R Z5750 u96 96),Z2358,Z2358⟩,⟨(R (R Z3227 u94 94) u118 118),Z6418,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,Z6618,(R u1 Z40 1)⟩,⟨(R u15 Z767 15),(R Z4652 u106 106),(R Z7760 u44 44),(R u15 Z767 15)⟩,⟨Z1799,(R (R Z5248 u20 20) u84 84),Z1799,Z1799⟩,⟨Z2594,Z6008,Z2594,Z2594⟩⟩,⟨⟨Z247,Z3670,Z6790,Z247⟩,⟨(R u30 Z1094 30),(R Z4907 u76 76),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R u102 Z1968 102),(R (R Z5366 u96 96) u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2815 63),Z6122,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3864,(R Z6996 u44 44),(R u1 Z426 1)⟩,⟨Z1302,(R (R Z5038 u76 76) u106 106),Z1302,Z1302⟩,⟨(R Z2214 u44 44),(R Z5587 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3062 127),Z6255,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z643,(R (R Z4208 u20 20) u84 84),(R Z7284 u44 44),Z643⟩,⟨(R u30 Z1501 30),Z5149,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u102 Z2388 102),Z5823,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3254 127),Z6459,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z87,Z3517,(R Z6668 u118 118),Z87⟩,⟨(R Z887 u20 20),Z4716,(R Z7834 u44 44),(R Z887 u20 20)⟩,⟨Z1834,(R (R (R Z5267 u20 20) u84 84) u96 96),Z1834,Z1834⟩,⟨Z2647,Z6034,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z288 102),Z3719,Z6842,(R u102 Z288 102)⟩,⟨(R u88 Z1158 88),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2061 104),Z5411,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6152 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z475,Z3992,(R Z7077 u44 44),Z475⟩,⟨Z1349,(R (R Z5065 u20 20) u84 84),Z1349,Z1349⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5656 u96 96) u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u122 Z3111 122),Z6283,(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4252 u20 20) u84 84),(R Z7432 u118 118),(R u30 Z690 30)⟩,⟨(R u30 Z1517 30),Z5189,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5863,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3271 63),(R Z6486 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z139,Z3575,(R Z6703 u118 118),Z139⟩,⟨Z961,(R (R Z4772 u20 20) u84 84),Z961,Z961⟩,⟨(R u104 Z1857 104),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2694,Z6066,Z2694,Z2694⟩⟩,⟨⟨(R u15 Z320 15),Z3760,(R Z6874 u44 44),(R u15 Z320 15)⟩,⟨Z1235,(R (R Z4972 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2084,(R Z5521 u96 96),Z2084,Z2084⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6186,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4093 u76 76) u106 106),(R Z7158 u44 44),(R u15 Z513 15)⟩,⟨Z1394,Z5087,Z1394,Z1394⟩,⟨Z2328,(R Z5716 u96 96),Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R Z6332 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4432,Z7602,(R u15 Z730 15)⟩,⟨(R u30 Z1618 30),(R (R Z5209 u20 20) u84 84),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u49 Z2518 49),Z5942,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z6556,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,(R Z6594 u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z754 79),(R Z4562 u106 106),(R Z7679 u44 44),(R u79 Z754 79)⟩,⟨(R Z1762 u106 106),(R (R Z5234 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2542 49),Z5984,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3644,Z6752,(R u1 Z211 1)⟩,⟨Z1071,(R Z4855 u96 96),Z1071,Z1071⟩,⟨(R u102 Z1905 102),Z5334,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2764,Z6102,Z2764,Z2764⟩⟩,⟨⟨(R u104 Z392 104),Z3823,Z6936,(R u104 Z392 104)⟩,⟨Z1285,(R (R Z5009 u76 76) u96 96),Z1285,Z1285⟩,⟨Z2141,Z5560,Z2141,Z2141⟩,⟨(R u63 Z3024 63),Z6222,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4176,(R Z7236 u118 118),(R Z589 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5133,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2367,Z5763,Z2367,Z2367⟩,⟨(R u63 Z3235 63),(R Z6432 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R Z6623 u118 118),(R u1 Z44 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4664 u106 106),(R Z7771 u44 44),(R (R Z810 u76 76) u96 96)⟩,⟨Z1809,(R (R Z5254 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z6014,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z268,Z3686,Z6809,Z268⟩,⟨(R u88 Z1105 88),(R Z4919 u76 76),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z1990,(R Z5371 u96 96),Z1990,Z1990⟩,⟨(R u127 Z2840 127),Z6132,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,Z7006,(R u65 Z441 65)⟩,⟨(R u122 Z1318 122),(R Z5044 u76 76),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2224,(R Z5600 u96 96),Z2224,Z2224⟩,⟨Z3089,Z6262,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4212 u20 20) u84 84) u96 96),(R Z7290 u118 118),(R u79 Z648 79)⟩,⟨(R u30 Z1505 30),Z5167,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2397 u106 106),Z5833,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3258 127),Z6470,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R Z6679 u44 44),(R u1 Z92 1)⟩,⟨Z908,(R (R (R Z4734 u20 20) u76 76) u84 84),(R (R Z7846 u44 44) u118 118),Z908⟩,⟨(R u104 Z1845 104),(R (R Z5273 u20 20) u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2664,Z6039,Z2664,Z2664⟩⟩,⟨⟨(R u102 Z292 102),Z3733,(R Z6846 u118 118),(R u102 Z292 102)⟩,⟨(R u88 Z1165 88),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2066 104),Z5431,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u88 Z2892 88),Z6158,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z483,Z4020,Z7110,Z483⟩,⟨Z1364,(R (R Z5069 u20 20) u84 84),Z1364,Z1364⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5661 u96 96),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3117,Z6298,Z3117,Z3117⟩⟩,⟨⟨Z704,Z4300,(R Z7451 u118 118),Z704⟩,⟨(R u30 Z1521 30),(R (R Z5195 u20 20) u84 84),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u104 Z2491 104),Z5872,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3291 127),Z6536,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z152,Z3598,Z6716,Z152⟩,⟨(R Z966 u84 84),(R (R Z4780 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1861 104),(R (R Z5305 u20 20) u84 84),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2698 u84 84),Z6071,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u79 Z335 79),Z3764,(R Z6879 u118 118),(R u79 Z335 79)⟩,⟨Z1248,(R Z4977 u76 76),Z1248,Z1248⟩,⟨Z2095,Z5526,Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z6196,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4108 u76 76),Z7167,(R u15 Z531 15)⟩,⟨Z1400,Z5102,Z1400,Z1400⟩,⟨Z2341,(R Z5731 u96 96),Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z6338,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4456,Z7646,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5214 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),Z5956,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R Z6562 u118 118),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,Z6572,(R u1 Z8 1)⟩,⟨(R u79 Z743 79),(R Z4488 u106 106),(R Z7655 u44 44),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5222 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),Z5963,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z174,Z3617,Z6727,Z174⟩,⟨Z1044,(R Z4788 u96 96),Z1044,Z1044⟩,⟨Z1871,(R (R Z5311 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R Z6083 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z349,Z3774,(R Z6899 u118 118),Z349⟩,⟨Z1260,(R (R Z4984 u76 76) u106 106),Z1260,Z1260⟩,⟨Z2105,(R (R Z5535 u96 96) u106 106),Z2105,Z2105⟩,⟨(R u122 Z2998 122),Z6203,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4123 u20 20) u84 84),Z7193,(R u79 Z557 79)⟩,⟨Z1410,Z5110,Z1410,Z1410⟩,⟨Z2347,(R (R Z5736 u96 96) u106 106),Z2347,Z2347⟩,⟨Z3177,Z6404,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,Z6608,(R u65 Z31 65)⟩,⟨(R u15 Z760 15),Z4584,(R Z7736 u44 44),(R u15 Z760 15)⟩,⟨Z1786,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1786,Z1786⟩,⟨(R u49 Z2551 49),Z5995,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3652,Z6761,(R u65 Z226 65)⟩,⟨(R u30 Z1081 30),Z4879,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5352 u96 96),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2777 u38 38),Z6108,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3831,Z6972,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1290,(R (R Z5029 u76 76) u106 106),Z1290,Z1290⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z5571 u106 106),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u127 Z3045 127),(R Z6228 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4194 u20 20) u84 84),(R Z7260 u44 44),(R u15 Z621 15)⟩,⟨Z1491,(R Z5138 u96 96),Z1491,Z1491⟩,⟨(R Z2374 u38 38),(R Z5770 u106 106),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3247 63),Z6439,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,Z6659,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4684,(R Z7788 u44 44),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1814,(R (R (R Z5260 u20 20) u84 84) u96 96),Z1814,Z1814⟩,⟨(R u113 Z2624 113),Z6020,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3703,Z6821,(R Z273 u38 38)⟩,⟨Z1141,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1141,Z1141⟩,⟨(R u104 Z2009 104),Z5381,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2850 127),Z6139,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3883,(R Z7032 u118 118),(R u65 Z452 65)⟩,⟨(R u122 Z1329 122),(R (R Z5057 u20 20) u84 84),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2240,(R Z5607 u96 96),Z2240,Z2240⟩,⟨(R (R Z3097 u44 44) u58 58),(R Z6274 u44 44),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4232 u20 20) u84 84),(R Z7357 u44 44),(R u79 Z660 79)⟩,⟨(R u30 Z1510 30),(R Z5174 u106 106),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5843 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R Z6476 u44 44),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,Z6690,(R u65 Z117 65)⟩,⟨Z915,Z4754,Z915,Z915⟩,⟨(R u104 Z1850 104),(R (R Z5288 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2672 u20 20),Z6051,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u15 Z305 15),Z3745,(R Z6854 u118 118),(R u15 Z305 15)⟩,⟨(R u88 Z1218 88),(R Z4948 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5487,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2912,(R Z6164 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R Z506 u76 76),Z4040,Z7128,(R Z506 u76 76)⟩,⟨Z1375,Z5075,Z1375,Z1375⟩,⟨Z2304,(R Z5689 u106 106),Z2304,Z2304⟩,⟨(R u63 Z3128 63),Z6312,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z719,Z4348,(R Z7484 u118 118),Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5201 u20 20) u84 84) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),Z5891,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),Z6547,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R Z6584 u44 44),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4504,(R Z7662 u44 44),(R u79 Z747 79)⟩,⟨(R Z1733 u38 38),(R (R Z5227 u20 20) u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2535 113),Z5968,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3632,Z6736,(R (R Z191 u76 76) u84 84)⟩,⟨Z1051,Z4814,Z1051,Z1051⟩,⟨(R Z1893 u38 38),(R Z5316 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),Z6088,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3800,Z6908,(R (R Z376 u24 24) u40 40)⟩,⟨Z1267,(R Z5001 u76 76),Z1267,Z1267⟩,⟨Z2122,(R Z5540 u96 96),Z2122,Z2122⟩,⟨(R u122 Z3009 122),Z6212,(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨Z573,(R Z4146 u96 96),Z7215,Z573⟩,⟨(R Z1418 u20 20),(R Z5116 u96 96),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2352,(R Z5747 u96 96),Z2352,Z2352⟩,⟨(R Z3198 u58 58),Z6414,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3446,Z6614,(R u1 Z37 1)⟩,⟨(R u15 Z764 15),Z4636,(R Z7743 u44 44),(R u15 Z764 15)⟩,⟨Z1791,(R (R Z5245 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6000,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u65 Z238 65),Z3665,Z6781,(R u65 Z238 65)⟩,⟨(R u30 Z1085 30),Z4897,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5361,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2808 63),Z6118,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3860,Z6979,(R u1 Z420 1)⟩,⟨Z1296,(R Z5034 u76 76),Z1296,Z1296⟩,⟨Z2204,Z5581,Z2204,Z2204⟩,⟨(R u127 Z3056 127),Z6246,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4200 u20 20) u84 84),(R Z7267 u44 44),(R u15 Z632 15)⟩,⟨(R Z1495 u94 94),(R Z5145 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u102 Z2382 102),(R Z5818 u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3251 127),Z6454,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,Z6664,(R u65 Z69 65)⟩,⟨Z864,Z4700,(R Z7808 u44 44),Z864⟩,⟨Z1821,(R (R (R Z5264 u20 20) u84 84) u96 96),Z1821,Z1821⟩,⟨(R u113 Z2635 113),Z6030,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3710,Z6826,(R u102 Z283 102)⟩,⟨(R Z1154 u24 24),(R (R (R Z4929 u20 20) u76 76) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5402 u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2860,Z6148,Z2860,Z2860⟩⟩,⟨⟨Z471,Z3966,(R Z7048 u44 44),Z471⟩,⟨Z1341,(R (R Z5061 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2276,(R Z5637 u106 106),Z2276,Z2276⟩,⟨(R u122 Z3108 122),Z6279,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u30 Z683 30),(R (R Z4246 u20 20) u84 84),Z7425,(R u30 Z683 30)⟩,⟨(R u30 Z1514 30),Z5183,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5851 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z6482,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,(R Z6695 u118 118),(R u65 Z128 65)⟩,⟨(R Z940 u20 20),(R (R Z4768 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1854,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1854,Z1854⟩,⟨Z2684,Z6062,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z315 15),Z3756,(R Z6869 u44 44),(R u15 Z315 15)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z4967 u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u104 Z2076 104),Z5517,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2932 49),Z6176,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4076 u76 76),Z7141,(R Z510 u106 106)⟩,⟨Z1390,(R Z5081 u106 106),Z1390,Z1390⟩,⟨Z2321,(R Z5709 u96 96),Z2321,Z2321⟩,⟨(R u63 Z3139 63),Z6319,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4401,Z7588,(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5206 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),(R Z5934 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,(R Z6552 u44 44),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,Z6590,(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R (R Z4527 u96 96) u106 106),Z7674,(R u79 Z751 79)⟩,⟨(R Z1737 u38 38),(R (R Z5231 u20 20) u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2539 113),Z5980,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3639,(R Z6743 u44 44),(R u1 Z199 1)⟩,⟨Z1058,(R Z4838 u96 96),Z1058,Z1058⟩,⟨(R u102 Z1899 102),Z5330,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2750 u118 118),(R Z6094 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u88 Z382 88),Z3814,(R Z6915 u118 118),(R u88 Z382 88)⟩,⟨Z1280,(R (R Z5006 u76 76) u96 96),Z1280,Z1280⟩,⟨(R Z2133 u106 106),Z5548,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u122 (R Z3016 u106 106) 122),Z6218,(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨Z586,(R Z4163 u106 106),(R Z7233 u44 44),Z586⟩,⟨(R (R Z1443 u76 76) u96 96),Z5128,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2360,(R Z5751 u96 96),Z2360,Z2360⟩,⟨(R u63 Z3232 63),Z6428,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,Z6619,(R u1 Z41 1)⟩,⟨(R u15 Z768 15),(R Z4653 u106 106),(R (R Z7761 u44 44) u118 118),(R u15 Z768 15)⟩,⟨Z1800,(R (R Z5250 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u49 Z2595 49),(R Z6010 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z249,Z3680,(R Z6791 u118 118),Z249⟩,⟨Z1095,(R Z4909 u76 76),Z1095,Z1095⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5368 u96 96),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z2826 63),Z6124,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z6998,(R u65 Z434 65)⟩,⟨(R u30 Z1305 30),(R (R Z5041 u76 76) u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2217,(R Z5591 u106 106),Z2217,Z2217⟩,⟨(R u127 Z3063 127),Z6256,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4209 u20 20) u84 84) u96 96),(R (R Z7285 u44 44) u118 118),(R u79 Z645 79)⟩,⟨(R u30 Z1502 30),Z5153,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u102 Z2389 102),Z5824,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3255 127),Z6460,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z88,Z3521,(R Z6674 u44 44),Z88⟩,⟨(R Z888 u20 20),Z4724,(R (R Z7835 u44 44) u118 118),(R Z888 u20 20)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5269 u20 20) u84 84),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2652,Z6035,Z2652,Z2652⟩⟩,⟨⟨(R u102 Z289 102),Z3721,(R Z6843 u44 44),(R u102 Z289 102)⟩,⟨(R u88 Z1159 88),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2062 104),Z5413,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6154,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z478,Z4000,(R Z7102 u44 44),Z478⟩,⟨Z1355,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1355,Z1355⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5658 u96 96),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u122 Z3112 122),(R Z6286 u118 118),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u30 Z691 30),Z4259,Z7444,(R u30 Z691 30)⟩,⟨(R u30 Z1518 30),Z5191,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2477 u44 44),Z5864,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3272 63),(R Z6488 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z141,Z3577,(R Z6704 u118 118),Z141⟩,⟨Z963,(R (R (R Z4773 u20 20) u84 84) u96 96),Z963,Z963⟩,⟨Z1858,(R (R Z5299 u20 20) u84 84),Z1858,Z1858⟩,⟨(R Z2695 u84 84),Z6067,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z328 79),Z3761,(R Z6875 u44 44),(R u79 Z328 79)⟩,⟨Z1236,(R Z4973 u76 76),Z1236,Z1236⟩,⟨Z2086,Z5522,Z2086,Z2086⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6188,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4098 u76 76),(R Z7163 u44 44),(R u15 Z518 15)⟩,⟨Z1395,Z5088,Z1395,Z1395⟩,⟨Z2338,(R Z5728 u96 96),Z2338,Z2338⟩,⟨(R u127 Z3153 127),Z6334,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4440,(R Z7624 u44 44),(R u15 Z731 15)⟩,⟨(R u30 Z1619 30),(R (R Z5210 u20 20) u84 84),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u49 Z2522 49),Z5943,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3325,Z6558,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R Z6595 u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z755 79),Z4572,(R (R Z7680 u44 44) u118 118),(R u79 Z755 79)⟩,⟨Z1765,(R (R Z5235 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2544 49),Z5990,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3645,Z6754,(R u1 Z212 1)⟩,⟨Z1072,(R Z4858 u96 96),Z1072,Z1072⟩,⟨Z1911,Z5336,Z1911,Z1911⟩,⟨Z2768,Z6103,Z2768,Z2768⟩⟩,⟨⟨(R u88 Z393 88),Z3826,Z6937,(R u88 Z393 88)⟩,⟨Z1286,(R (R Z5010 u76 76) u96 96),Z1286,Z1286⟩,⟨Z2143,Z5562,Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z6223,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4184,Z7248,(R Z590 u44 44)⟩,⟨Z1447,Z5134,Z1447,Z1447⟩,⟨(R Z2369 u38 38),Z5764,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3238 63),Z6434,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z6624 u118 118),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4668 u106 106),Z7773,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1810,(R (R Z5255 u20 20) u84 84),Z1810,Z1810⟩,⟨(R u49 Z2610 49),Z6015,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3688,(R Z6813 u44 44),(R Z269 u38 38)⟩,⟨Z1108,(R Z4920 u76 76),Z1108,Z1108⟩,⟨(R Z2001 u40 40),(R Z5372 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2841 127),Z6134,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R Z7007 u118 118),(R u65 Z446 65)⟩,⟨Z1322,(R Z5047 u76 76),Z1322,Z1322⟩,⟨Z2230,(R (R Z5601 u96 96) u106 106),Z2230,Z2230⟩,⟨(R (R Z3092 u44 44) u58 58),Z6263,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4213 u20 20) u84 84),Z7297,(R u79 Z656 79)⟩,⟨(R u30 Z1506 30),Z5168,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2401,Z5834,Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z6472,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,(R Z6680 u44 44),(R u1 Z103 1)⟩,⟨(R Z911 u84 84),(R (R Z4740 u76 76) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1846,(R (R Z5274 u20 20) u84 84),Z1846,Z1846⟩,⟨Z2668,Z6040,Z2668,Z2668⟩⟩,⟨⟨(R u102 Z293 102),Z3735,Z6848,(R u102 Z293 102)⟩,⟨Z1168,(R Z4938 u76 76),Z1168,Z1168⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5443 u96 96),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6159,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z484,(R Z4024 u106 106),(R Z7113 u44 44),Z484⟩,⟨Z1366,(R (R Z5070 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2295,(R Z5662 u96 96),Z2295,Z2295⟩,⟨Z3122,Z6300,Z3122,Z3122⟩⟩,⟨⟨Z708,Z4306,Z7458,Z708⟩,⟨(R u30 Z1522 30),(R (R Z5196 u20 20) u84 84),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u104 Z2495 104),Z5879,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3292 127),Z6538,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z159,Z3602,Z6719,Z159⟩,⟨(R Z967 u84 84),(R (R Z4781 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1862 104),(R (R Z5307 u20 20) u84 84),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2699 u84 84),Z6078,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3765,(R Z6881 u118 118),(R u79 Z340 79)⟩,⟨Z1254,(R Z4978 u76 76),Z1254,Z1254⟩,⟨Z2096,Z5528,Z2096,Z2096⟩,⟨(R u113 Z2956 113),Z6198,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4112 u76 76),(R Z7168 u118 118),(R u79 Z550 79)⟩,⟨Z1401,Z5103,Z1401,Z1401⟩,⟨Z2342,(R (R Z5732 u96 96) u106 106),Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z6340,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4460,(R Z7647 u44 44),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),Z5958,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R Z6563 u118 118),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3372,Z6579,(R u1 Z9 1)⟩,⟨(R u79 Z744 79),Z4492,Z7657,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5223 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),Z5964,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3618,Z6728,(R (R Z188 u76 76) u84 84)⟩,⟨Z1045,Z4795,Z1045,Z1045⟩,⟨Z1885,(R (R Z5312 u20 20) u84 84),Z1885,Z1885⟩,⟨(R u49 Z2707 49),(R Z6084 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z353,Z3793,Z6902,Z353⟩,⟨Z1262,(R Z4987 u76 76),Z1262,Z1262⟩,⟨Z2107,(R Z5537 u96 96),Z2107,Z2107⟩,⟨(R u122 Z3002 122),Z6204,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4124 u20 20) u84 84),(R Z7197 u44 44),(R Z562 u76 76)⟩,⟨Z1413,Z5111,Z1413,Z1413⟩,⟨Z2348,(R (R Z5737 u96 96) u106 106),Z2348,Z2348⟩,⟨(R u30 Z3186 30),Z6410,(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3436,(R Z6610 u44 44),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),(R Z4624 u106 106),Z7737,(R u15 Z761 15)⟩,⟨Z1787,(R (R Z5241 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u122 (R u113 Z2569 113) 122),Z5996,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨(R u65 Z227 65),Z3654,(R Z6762 u118 118),(R u65 Z227 65)⟩,⟨Z1082,(R Z4884 u106 106),Z1082,Z1082⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5356 u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2778 u38 38),Z6110,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z406,Z3832,Z6973,Z406⟩,⟨Z1291,(R Z5030 u76 76),Z1291,Z1291⟩,⟨(R (R Z2162 u44 44) u58 58),Z5572,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u127 Z3049 127),Z6234,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4196 u20 20) u84 84),Z7261,(R u15 Z622 15)⟩,⟨Z1492,(R Z5140 u96 96),Z1492,Z1492⟩,⟨(R u102 Z2376 102),Z5774,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3248 127),Z6440,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,Z6660,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4688,(R (R Z7789 u44 44) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1815,(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2632 113),(R Z6022 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z276,Z3704,Z6823,Z276⟩,⟨Z1142,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1142,Z1142⟩,⟨(R u104 Z2010 104),Z5392,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2852 127),Z6140,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z455,Z3885,(R Z7034 u118 118),Z455⟩,⟨(R u122 Z1330 122),(R (R Z5058 u20 20) u84 84),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2241,Z5628,Z2241,Z2241⟩,⟨(R u122 Z3099 122),(R Z6275 u44 44),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z669,(R (R Z4236 u20 20) u84 84),(R Z7365 u44 44),Z669⟩,⟨(R u30 Z1511 30),(R Z5175 u106 106),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5844 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z6478,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,Z6691,(R u65 Z118 65)⟩,⟨Z917,Z4756,Z917,Z917⟩,⟨(R u104 Z1851 104),(R (R Z5289 u20 20) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2673 u20 20),Z6052,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u15 Z308 15),Z3746,(R Z6858 u44 44),(R u15 Z308 15)⟩,⟨(R u88 Z1224 88),(R Z4949 u76 76),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5509,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2927 49),Z6170,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4044,(R Z7132 u44 44),(R (R Z507 u76 76) u106 106)⟩,⟨Z1382,Z5076,Z1382,Z1382⟩,⟨Z2313,Z5701,Z2313,Z2313⟩,⟨(R u63 Z3136 63),Z6314,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4352,(R Z7486 u118 118),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5202 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),Z5914,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3316 u96 96),Z6548,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,Z6586,(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4508,Z7663,(R u79 Z748 79)⟩,⟨(R Z1734 u38 38),(R (R (R Z5228 u20 20) u84 84) u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2536 113),Z5970,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3633,Z6738,(R (R Z192 u76 76) u84 84)⟩,⟨Z1052,Z4816,Z1052,Z1052⟩,⟨(R Z1894 u38 38),Z5327,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),Z6090,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3810,(R Z6912 u44 44),(R (R Z377 u24 24) u40 40)⟩,⟨Z1268,(R (R Z5002 u76 76) u96 96),Z1268,Z1268⟩,⟨Z2125,(R Z5541 u96 96),Z2125,Z2125⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6214 u44 44),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨Z576,(R Z4147 u96 96),(R Z7222 u44 44),Z576⟩,⟨Z1424,Z5125,Z1424,Z1424⟩,⟨Z2354,(R Z5748 u96 96),Z2354,Z2354⟩,⟨(R u122 Z3209 122),Z6415,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,Z6615,(R u1 Z38 1)⟩,⟨(R u15 Z765 15),Z4640,(R Z7754 u44 44),(R u15 Z765 15)⟩,⟨Z1796,(R (R Z5246 u20 20) u84 84),Z1796,Z1796⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6006,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R u65 Z239 65),Z3666,Z6783,(R u65 Z239 65)⟩,⟨Z1086,(R (R (R Z4904 u20 20) u76 76) u84 84),Z1086,Z1086⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5362,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2811 63),Z6119,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3861,(R Z6980 u118 118),(R u1 Z423 1)⟩,⟨(R u30 Z1299 30),(R (R Z5036 u76 76) u106 106),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2211 u44 44),Z5583,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3057 127),Z6248,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4204 u20 20) u84 84),(R Z7278 u44 44),(R u15 Z633 15)⟩,⟨(R Z1496 u94 94),(R Z5146 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u102 Z2383 102),(R Z5819 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3252 127),Z6455,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R Z6666 u118 118),(R u65 Z70 65)⟩,⟨(R Z885 u20 20),Z4704,(R Z7809 u44 44),(R Z885 u20 20)⟩,⟨Z1822,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1822,Z1822⟩,⟨(R u113 Z2636 113),Z6031,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z285,Z3716,(R Z6827 u118 118),Z285⟩,⟨Z1155,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z1155,Z1155⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5404,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2870,(R Z6150 u44 44),Z2870,Z2870⟩⟩,⟨⟨Z472,(R Z3976 u76 76),Z7056,Z472⟩,⟨Z1343,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1343,Z1343⟩,⟨Z2285,(R Z5653 u96 96),Z2285,Z2285⟩,⟨(R u122 Z3109 122),Z6280,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4248 u20 20) u84 84),(R Z7429 u44 44),(R u30 Z688 30)⟩,⟨(R u30 Z1515 30),Z5186,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2454,Z5853,Z2454,Z2454⟩,⟨(R u63 Z3269 63),Z6483,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3561,(R Z6696 u118 118),(R u65 Z129 65)⟩,⟨(R Z941 u20 20),(R (R Z4770 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1855 104),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2687,Z6063,Z2687,Z2687⟩⟩,⟨⟨(R u15 Z317 15),Z3758,Z6870,(R u15 Z317 15)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4968 u76 76) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u104 Z2081 104),Z5519,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6182,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4084 u76 76),Z7142,(R (R Z511 u76 76) u106 106)⟩,⟨Z1392,Z5084,Z1392,Z1392⟩,⟨Z2326,(R (R Z5710 u96 96) u106 106),Z2326,Z2326⟩,⟨(R u63 Z3140 63),Z6328,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4408,(R Z7592 u44 44),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5207 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2516 49),(R Z5935 u44 44),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3320,Z6554,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3399,Z6591,(R u65 Z23 65)⟩,⟨(R u79 Z752 79),(R Z4550 u96 96),Z7675,(R u79 Z752 79)⟩,⟨(R u102 Z1750 102),(R (R Z5232 u20 20) u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2540 113),Z5982,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,Z6745,(R u1 Z200 1)⟩,⟨Z1064,Z4844,Z1064,Z1064⟩,⟨(R u102 Z1900 102),Z5332,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2755,(R Z6095 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3816,(R Z6927 u44 44),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1282,(R (R Z5007 u76 76) u96 96),Z1282,Z1282⟩,⟨(R Z2134 u106 106),Z5550,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u122 (R Z3017 u106 106) 122),Z6219,(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4164 u106 106),Z7234,(R Z587 u44 44)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5130,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2361,(R Z5761 u106 106),Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R Z6430 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,Z6620,(R u1 Z42 1)⟩,⟨(R u79 Z786 79),(R Z4656 u106 106),Z7763,(R u79 Z786 79)⟩,⟨Z1801,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1801,Z1801⟩,⟨(R u49 Z2596 49),(R Z6011 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z258,Z3683,Z6806,Z258⟩,⟨(R u30 Z1096 30),(R (R Z4910 u76 76) u96 96),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z1977,(R Z5369 u96 96),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6130,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R Z6999 u118 118),(R u65 Z437 65)⟩,⟨Z1316,(R Z5042 u76 76),Z1316,Z1316⟩,⟨Z2218,Z5596,Z2218,Z2218⟩,⟨Z3071,Z6258,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4210 u20 20) u84 84) u96 96),Z7287,(R u79 Z646 79)⟩,⟨(R u30 Z1503 30),Z5156,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2390,Z5828,Z2390,Z2390⟩,⟨(R u127 Z3256 127),Z6462,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3522,(R Z6675 u44 44),(R u1 Z90 1)⟩,⟨Z889,Z4732,Z7837,Z889⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R (R Z5270 u20 20) u84 84) u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2653,Z6036,Z2653,Z2653⟩⟩,⟨⟨Z290,Z3722,Z6844,Z290⟩,⟨(R u88 Z1161 88),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2063 104),Z5414,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6155,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z480,Z4004,Z7108,Z480⟩,⟨Z1356,(R (R Z5067 u20 20) u84 84),Z1356,Z1356⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5659 u96 96),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u122 Z3113 122),(R Z6287 u118 118),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z693,(R Z4270 u96 96),(R Z7448 u44 44),Z693⟩,⟨(R u30 Z1519 30),(R (R Z5193 u20 20) u84 84),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2478 u40 40),Z5865,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3273 63),Z6534,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z146,Z3578,Z6713,Z146⟩,⟨(R Z964 u84 84),(R (R Z4774 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1859,(R (R Z5302 u20 20) u84 84),Z1859,Z1859⟩,⟨(R Z2696 u84 84),Z6068,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u79 Z331 79),Z3762,(R (R Z6876 u44 44) u118 118),(R u79 Z331 79)⟩,⟨Z1239,(R Z4974 u76 76),Z1239,Z1239⟩,⟨Z2087,Z5524,Z2087,Z2087⟩,⟨(R u113 Z2952 113),Z6194,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4100 u76 76),(R Z7164 u44 44),(R u15 Z519 15)⟩,⟨Z1397,(R Z5091 u96 96),Z1397,Z1397⟩,⟨Z2339,(R Z5729 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z6335,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4444 u106 106),Z7643,(R u15 Z732 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5211 u20 20) u84 84) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2524 49),Z5954,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z6559,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3418,(R Z6596 u118 118),(R u65 Z28 65)⟩,⟨(R u79 Z757 79),Z4574,Z7682,(R u79 Z757 79)⟩,⟨Z1770,(R (R (R Z5236 u20 20) u84 84) u96 96),Z1770,Z1770⟩,⟨(R u49 Z2545 49),Z5991,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3647,Z6755,(R u1 Z213 1)⟩,⟨Z1074,(R Z4861 u106 106),Z1074,Z1074⟩,⟨Z1912,Z5339,Z1912,Z1912⟩,⟨(R Z2774 u38 38),Z6104,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3828,(R Z6941 u44 44),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1287,(R (R Z5011 u76 76) u96 96),Z1287,Z1287⟩,⟨Z2145,Z5565,Z2145,Z2145⟩,⟨(R u63 Z3030 63),Z6224,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4186,(R Z7252 u44 44),(R Z591 u44 44)⟩,⟨(R u30 Z1452 30),Z5135,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R Z2370 u38 38),Z5766,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3241 63),Z6435,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R Z6654 u44 44),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4672 u106 106),Z7783,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1811,(R (R Z5256 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u113 Z2621 113),Z6016,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3697,Z6815,(R Z270 u38 38)⟩,⟨(R u88 Z1114 88),(R (R (R Z4921 u20 20) u76 76) u84 84),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R Z2002 u40 40),Z5374,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2846 127),Z6135,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R Z7027 u44 44),(R u65 Z447 65)⟩,⟨(R u122 Z1323 122),(R Z5050 u76 76),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2236,(R Z5604 u96 96),Z2236,Z2236⟩,⟨(R (R Z3094 u44 44) u58 58),Z6264,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4216 u20 20) u84 84),(R Z7338 u44 44),(R u79 Z657 79)⟩,⟨(R u30 Z1507 30),Z5171,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6473 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,(R (R Z6682 u44 44) u118 118),(R u1 Z104 1)⟩,⟨(R Z912 u84 84),(R Z4745 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1847,(R (R Z5275 u20 20) u84 84),Z1847,Z1847⟩,⟨(R Z2669 u20 20),Z6042,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z294,Z3739,Z6850,Z294⟩,⟨Z1181,(R (R Z4941 u76 76) u96 96),Z1181,Z1181⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5452,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u88 Z2903 88),Z6160,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z485,Z4028,Z7114,Z485⟩,⟨Z1369,(R (R Z5071 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2300,Z5671,Z2300,Z2300⟩,⟨Z3124,Z6302,Z3124,Z3124⟩⟩,⟨⟨Z710,Z4308,(R Z7459 u118 118),Z710⟩,⟨(R u30 Z1525 30),(R (R (R Z5197 u20 20) u84 84) u96 96),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u104 Z2497 104),Z5883,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3293 127),Z6539,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3613,Z6721,(R Z162 u20 20)⟩,⟨Z969,(R (R Z4782 u20 20) u84 84),Z969,Z969⟩,⟨(R u104 Z1863 104),(R (R Z5308 u20 20) u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2700,Z6079,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z341 79),Z3767,Z6884,(R u79 Z341 79)⟩,⟨Z1256,(R Z4979 u76 76),Z1256,Z1256⟩,⟨Z2099,Z5531,Z2099,Z2099⟩,⟨(R u113 Z2958 113),Z6199,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4116 u76 76),(R Z7183 u44 44),(R u79 Z551 79)⟩,⟨Z1404,(R Z5104 u96 96),Z1404,Z1404⟩,⟨Z2343,(R (R Z5733 u96 96) u106 106),Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z6342 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4464,Z7648,(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5219 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),Z5959,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R Z6564 u118 118),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35294 ok35294)
