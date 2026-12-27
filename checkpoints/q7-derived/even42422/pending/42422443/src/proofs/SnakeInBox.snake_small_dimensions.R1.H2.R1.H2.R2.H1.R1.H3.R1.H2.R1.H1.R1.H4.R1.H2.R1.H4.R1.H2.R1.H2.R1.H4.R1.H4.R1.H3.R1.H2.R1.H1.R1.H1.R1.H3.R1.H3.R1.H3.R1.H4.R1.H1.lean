import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s23315 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14630469684) (lf 90117) (lf 90117)) (node (lf 135802102669491) (lf 1004418175020449804) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653250196) (lf 990868891083964428) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8389615675)) (node (node (lf 1207006483456303108) (lf 85767007666204) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1564847) (lf 105015977639996) (lf 1564847) (lf 1564847)) (node (lf 6241853473) (lf 7305757421183091310630) (lf 6241853473) (lf 6241853473)) (lf 17249050817)) (node (node (lf 8043618171440365453450) (lf 1135043453861691432) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 114912455614661) (lf 882782497342062600) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 9002920932959310135346) (lf 132506789388489) (lf 132506789388489)) (lf 3162439)) (node (node (lf 126456052433063) (lf 9298140903429819285568) (lf 126456052433063) (lf 126456052433063)) (node (lf 132505178595529) (lf 1098987168514752520) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577880243) (lf 909834882774548548) (lf 16577880243) (lf 16577880243)) (lf 3391869))) (node (node (node (lf 873778601320824964) (lf 109964048269376) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 66524816023593) (lf 1004411578487455764) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973401673) (lf 8560090972305744085012) (lf 5973401673) (lf 5973401673)) (lf 68727329235005)) (node (node (lf 10403094675) (lf 9150485866255372320796) (lf 10403094675) (lf 10403094675)) (node (lf 1728707) (lf 1044957722250641476) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 909818390100131878) (lf 1876163) (lf 1876163)) (lf 3260681)) (node (node (lf 121506572181645) (lf 1080966172666970164) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173398212802) (lf 765703198936973320) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 7453367412465659838520) (lf 15772246187) (lf 15772246187)) (lf 3244369)) (node (node (lf 12550758539) (lf 981901273039798348) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020455122562727954) (lf 1099005860212703240) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028053) (lf 1044942872669519940) (lf 139104933028053) (lf 139104933028053)) (lf 1135043453861691459))) (node (node (node (lf 4764803079) (lf 14362001484) (lf 4764803079) (lf 4764803079)) (node (lf 9224227824150620029082) (lf 122606687289382) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 882786896731209748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1139548161054572732)) (node (node (lf 10537312389) (lf 109955995041832) (lf 10537312389) (lf 10537312389)) (node (lf 98531217821732469624815622) (lf 1044946177043005514) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007269) (lf 801734199408476202) (lf 2007269) (lf 2007269)) (lf 3162407)) (node (node (lf 1269911) (lf 1135026961187029044) (lf 1269911) (lf 1269911)) (node (lf 44535388872717) (lf 1044928579017981960) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 7305793462074738245692) (lf 16175194319) (lf 16175194319)) (lf 3514795)) (node (node (lf 4362461225) (lf 9150566961834990714964) (lf 4362461225) (lf 4362461225)) (node (lf 64327403610195) (lf 9002812825677532119052) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130743) (lf 8560226109981379395658) (lf 16712130743) (lf 16712130743)) (lf 12482723880))) (node (node (node (lf 5033517067) (lf 138554572243056) (lf 5033517067) (lf 5033517067)) (node (lf 139101174472891) (lf 1044957720505810986) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718556701) (lf 945837292856688660) (lf 68725718556701) (lf 68725718556701)) (lf 2023663)) (node (node (lf 101165808402580) (lf 963875879145439272) (lf 101165808402580) (lf 101165808402580)) (node (lf 48933703852103) (lf 12818677848) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 7231970451485188653106) (lf 15503777959) (lf 15503777959)) (lf 3359035)) (node (node (lf 319523) (lf 1080966172667117626) (lf 319523) (lf 319523)) (node (lf 131405666967755) (lf 990895278289027080) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731804368) (lf 8560235109484052758588) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3285391)) (node (node (lf 1089973376620322962) (lf 122609103093768) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327672045589) (lf 882782500026875916) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643491687329514818043960) (lf 1098993765584666706) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 11677564974)))) (node (node (node (node (lf 90119) (lf 105565330604086) (lf 90119) (lf 90119)) (node (lf 9076653869361651925142) (lf 1044940126306500620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 7231871355800711905300) (lf 48934106488855) (lf 48934106488855)) (lf 16980599003)) (node (node (lf 5301985295) (lf 7379517370382741323804) (lf 5301985295) (lf 5301985295)) (node (lf 141300197728441) (lf 105015977803836) (lf 141300197728441) (lf 141300197728441)) (node (lf 1585337443484827680) (lf 9002857875967457067046) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3162371)) (node (node (lf 51131384569877) (lf 7896071250339426730030) (lf 51131384569877) (lf 51131384569877)) (node (lf 1044949476249747652) (lf 1044912086343319560) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1080992019110461640) (lf 97863783350322) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342663)) (node (node (lf 2751782921) (lf 1117002666804346952) (lf 2751782921) (lf 2751782921)) (node (lf 16107839694) (lf 1044949469739221000) (lf 16107839694) (lf 16107839694)) (node (lf 9224480056519836713138) (lf 9002920942854914785348) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (node (lf 16711688377) (lf 105013293285396) (lf 16711688377) (lf 16711688377)) (node (lf 8120901705) (lf 9002839851673342902292) (lf 8120901705) (lf 8120901705)) (lf 114852675792886373586534460)) (node (node (lf 14161207443) (lf 981870486714155036) (lf 14161207443) (lf 14161207443)) (node (lf 97926681079912863791333380) (lf 1099000917779185732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1089999768121016514) (lf 8560226090190170095654) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3244301)) (node (node (lf 8117288054694580748428) (lf 954868679756480564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058124478159274122) (lf 909818389160312840) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 8560172056890246201400) (lf 68727060930637) (lf 68727060930637)) (lf 3227987)) (node (node (lf 1400973) (lf 1117010363385823308) (lf 1400973) (lf 1400973)) (node (lf 133605361361107) (lf 7453151215494289850380) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863572) (lf 9003002007648207601732) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 102265050841116))) (node (node (node (lf 11208417415) (lf 16912449612) (lf 11208417415) (lf 11208417415)) (node (lf 35738222026805) (lf 122606687453222) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810525) (lf 9002893894868871446548) (lf 1810525) (lf 1810525)) (lf 1007735)) (node (node (lf 5838921751) (lf 119852807651368) (lf 5838921751) (lf 5838921751)) (node (lf 127008023060679) (lf 1099000918181838922) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 7305793452179133595690) (lf 7986815079) (lf 7986815079)) (lf 3195179)) (node (node (lf 1564823) (lf 7822320307239519846454) (lf 1564823) (lf 1564823)) (node (lf 59929625468997) (lf 97863783038984) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911023) (lf 8560172059089269456956) (lf 16040911023) (lf 16040911023)) (lf 3228003)) (node (node (lf 167133283991592) (lf 9150566962934502342742) (lf 167133283991592) (lf 167133283991592)) (node (lf 51132995624981) (lf 8117396131735627300876) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 111057922883658) (lf 16577781943) (lf 16577781943)) (lf 13825065000))) (node (node (node (lf 13624254603) (lf 837755296490520604) (lf 13624254603) (lf 13624254603)) (node (lf 12953559197) (lf 882810542271004722) (lf 12953559197) (lf 12953559197)) (node (lf 139103053717661) (lf 1098959680724205588) (lf 139103053717661) (lf 139103053717661)) (lf 1958079)) (node (node (lf 12349341846) (lf 1135012667535654952) (lf 12349341846) (lf 12349341846)) (node (lf 48933166964745) (lf 1044957723861254236) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 9002857882564526833714) (lf 66528037642313) (lf 66528037642313)) (lf 3375425)) (node (node (lf 1368103) (lf 9298239979323086733370) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 891820483057057800) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731804368) (lf 8560280145480326545468) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3277173)) (node (node (lf 64325524299827) (lf 12818677768) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510330785941) (lf 8117477196528920117260) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775554745) (lf 1098999263142838360) (lf 136905775554745) (lf 136905775554745)) (lf 119858445107246)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131953610063926) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737953558581) (lf 1099000914021089292) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 9002758786880050085908) (lf 118211661586583) (lf 118211661586583)) (lf 16846250203)) (node (node (lf 13892706439) (lf 8855274910680699322396) (lf 13892706439) (lf 13892706439)) (node (lf 1153027620231119008) (lf 1004411581708681284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876647) (lf 7748515307749944885286) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 86322065875085) (lf 9298140893534214635566) (lf 86322065875085) (lf 86322065875085)) (node (lf 127557309112516) (lf 846758097832804360) (lf 127557309112516) (lf 127557309112516)) (node (lf 1925227) (lf 9003056040948131495986) (lf 1925227) (lf 1925227)) (lf 3260747)) (node (node (lf 7046766601) (lf 8043735289215570313288) (lf 7046766601) (lf 7046766601)) (node (lf 50033618231379) (lf 1098993765584617480) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 936856481880997956) (lf 66528305913909) (lf 66528305913909)) (lf 426019))) (node (node (node (lf 10000375941) (lf 138551351017536) (lf 10000375941) (lf 10000375941)) (node (lf 94905178124558541550665754) (lf 105013293449236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398212635) (lf 8117414150532183326740) (lf 51133398212635) (lf 51133398212635)) (lf 141304224719069)) (node (node (lf 1220629) (lf 8043735265026314502172) (lf 1220629) (lf 1220629)) (node (lf 954873085387358340) (lf 1044957722384859206) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047258181) (lf 91266713583654) (lf 7047258181) (lf 7047258181)) (lf 3178773)) (node (node (lf 8117414157133615890572) (lf 1135017065582231604) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 51132458688581) (lf 990883183660941320) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314408012) (lf 909828287046959160) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3359067)) (node (node (lf 1433647) (lf 1135026961187029068) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 7231871351402665394188) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 8560199086184591867974) (lf 2023543) (lf 2023543)) (lf 116558702215196))) (node (node (node (lf 1188972292462395396) (lf 136353669906516) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 68723570860085) (lf 882810541734133802) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241869853) (lf 9002902902068126203924) (lf 6241869853) (lf 6241869853)) (lf 2105591)) (node (node (lf 1761431) (lf 1116992771199516712) (lf 1761431) (lf 1761431)) (node (lf 8486430125394151096454) (lf 1004423677276291154) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 882798992701292586) (lf 16040927463) (lf 16040927463)) (lf 3211569)) (node (node (lf 8191210140627507527822) (lf 864793388137316410) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100344827939109294114947084) (lf 101160975794184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211053) (lf 891816086218522684) (lf 7584211053) (lf 7584211053)) (lf 3211625)) (node (node (lf 92487031301390908245950482) (lf 122608700391487) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076869) (lf 7674692288364302270476) (lf 51133264076869) (lf 51133264076869)) (node (lf 70926621122665) (lf 9003056054142271029322) (lf 70926621122665) (lf 70926621122665)) (lf 16107044904))) (node (node (node (lf 13624369291) (lf 954848888546983964) (lf 13624369291) (lf 13624369291)) (node (lf 1135012671898730652) (lf 105015306551346) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138553297944732) (lf 1098959680724369428) (lf 138553297944732) (lf 138553297944732)) (lf 8658067521)) (node (node (lf 6107144219) (lf 1135017065582231592) (lf 6107144219) (lf 6107144219)) (node (lf 44535120437257) (lf 127556167499880) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820872) (lf 7748515314347014651954) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522881)) (node (node (lf 56628540137479) (lf 954868679756578880) (lf 56628540137479) (lf 56628540137479)) (node (lf 1712209) (lf 107758045659144) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 9003056046445689634876) (lf 7852679219) (lf 7852679219)) (lf 3408249)) (node (node (lf 64325255864341) (lf 860280996711710732) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 936825694213242892) (lf 134705007206597) (lf 134705007206597)) (lf 136905641238713) (lf 12214255668)))) (node (node (node (node (lf 1597573) (lf 116560715481146) (lf 1597573) (lf 1597573)) (node (lf 66524279136297) (lf 1004400583371014164) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553853078) (lf 9002776801278559600660) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2072701)) (node (node (lf 3422724115) (lf 7896071240443822080028) (lf 3422724115) (lf 3422724115)) (node (lf 680003) (lf 945863686705791044) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 882796793678037030) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3383707)) (node (node (lf 88521223348365) (lf 900822184887795764) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291179273090748661770) (lf 945837291111350280) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 846777890921480248) (lf 16040943819) (lf 16040943819)) (lf 3408207)) (node (node (lf 10994736881380117200906) (lf 9150566955237920948296) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 134148203937800) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028083) (lf 8560235113882099269700) (lf 139104933028083) (lf 139104933028083)) (lf 138546787221571))) (node (node (node (lf 13221666949) (lf 131954818023496) (lf 13221666949) (lf 13221666949)) (node (lf 102816351084699) (lf 860285396503117862) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139091) (lf 7305793440084505690132) (lf 138003542139091) (lf 138003542139091)) (lf 1153060609606975708)) (node (node (lf 83418980840616371454885892) (lf 95661001654312) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 47834058006599) (lf 1004418179181199434) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 9003056034351061729318) (lf 16443580645) (lf 16443580645)) (lf 3326229)) (node (node (lf 1319063) (lf 131948912148532) (lf 1319063) (lf 1319063)) (node (lf 51132458688525) (lf 846770192460890120) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 1044936275599753272) (lf 7584210991) (lf 7584210991)) (lf 3408225)) (node (node (lf 855780147877691534) (lf 9298276019115222040654) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 7674611223571009454092) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 990900775847395398) (lf 7986667575) (lf 7986667575)) (lf 138548935098396))) (node (node (node (lf 1188989886728839172) (lf 138552827412566) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 68723839311901) (lf 105014769680426) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241820701) (lf 936830093601931284) (lf 6241820701) (lf 6241820701)) (lf 2056439)) (node (node (lf 14429642887) (lf 954865381221548072) (lf 14429642887) (lf 14429642887)) (node (lf 44535120453701) (lf 120959097602136) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 9002947950159027896362) (lf 16040911047) (lf 16040911047)) (lf 3309875)) (node (node (lf 532513) (lf 7822320309438543102010) (lf 532513) (lf 532513)) (node (lf 43435743043599) (lf 909830483788398600) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584161873) (lf 909830486070214716) (lf 7584161873) (lf 7584161873)) (lf 3244397)) (node (node (lf 102266796662930) (lf 105014769303560) (lf 102266796662930) (lf 102266796662930)) (node (lf 48933972254741) (lf 7674728317161321299980) (lf 48933972254741) (lf 48933972254741)) (node (lf 66527500640313) (lf 1044949470007853136) (lf 66527500640313) (lf 66527500640313)) (lf 100067235512366))) (node (node (node (lf 1206980094170578948) (lf 783712100559470620) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 516143) (lf 1099000916571226162) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 7231925408891845099558) (lf 1827031) (lf 1827031)) (lf 1056881)) (node (node (lf 12550643867) (lf 1080980466318344232) (lf 12550643867) (lf 12550643867)) (node (lf 57730333810761) (lf 666609712007053320) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803303) (lf 882803390747803698) (lf 136905372803303) (lf 136905372803303)) (lf 3227973)) (node (node (lf 88859811120685952352403462) (lf 1116998268757835840) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436448841) (lf 936857579513495560) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 8560181070686570725444) (lf 16846332147) (lf 16846332147)) (lf 3539321)) (node (node (lf 93696104730989123407855638) (lf 1004410478438940684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 9002947933666353479692) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1121531563521933496) (lf 622644))))) (node (node (node (node (node (lf 155653) (lf 16107044916) (lf 155653) (lf 155653)) (node (lf 101717107859607) (lf 105012756414476) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1044912086612508684) (lf 1761367) (lf 1761367)) (lf 8255135803)) (node (node (lf 10537246859) (lf 963856087936040988) (lf 10537246859) (lf 10537246859)) (node (lf 1581121) (lf 990896933999181884) (lf 1581121) (lf 1581121)) (node (lf 1585337443753328720) (lf 7674692302657953431590) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 17249018097)) (node (node (lf 1286173) (lf 837765192095268910) (lf 1286173) (lf 1286173)) (node (lf 128106595147973) (lf 909804095508938760) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 936846586276347954) (lf 136904835899593) (lf 136904835899593)) (lf 3211591)) (node (node (lf 126455515504774) (lf 9150666030031676768320) (lf 126455515504774) (lf 126455515504774)) (node (lf 131955422773448) (lf 1044946171204288520) (lf 131955422773448) (lf 131955422773448)) (node (lf 16846315731) (lf 8117477227315245695044) (lf 16846315731) (lf 16846315731)) (lf 3416479))) (node (node (node (lf 1089541) (lf 12885524544) (lf 1089541) (lf 1089541)) (node (lf 12953526455) (lf 1004413777510744084) (lf 12953526455) (lf 12953526455)) (node (lf 8120901719) (lf 801722104780570644) (lf 8120901719) (lf 8120901719)) (lf 68726792364093)) (node (node (lf 12013707411) (lf 9298059818845317169180) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 107764958199876) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 8560199068592405823526) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 121508719730837) (lf 1135009369000722484) (lf 121508719730837) (lf 121508719730837)) (node (lf 981897982089117834) (lf 828753594659684360) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1126030764498567338) (lf 7674728341350577111096) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342673)) (node (node (lf 15772115115) (lf 1117009263874179148) (lf 15772115115) (lf 15772115115)) (node (lf 120410953392339) (lf 134148204101640) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 107759388000324) (lf 136905641205973) (lf 136905641205973)) (lf 10469310492))) (node (node (node (lf 4765048839) (lf 14630469708) (lf 4765048839) (lf 4765048839)) (node (lf 9224227824150619963546) (lf 1004423674323501094) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 8117450179329202356244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153060609204125884)) (node (node (lf 14295474325) (lf 5100699688) (lf 14295474325) (lf 14295474325)) (node (lf 98531217821735768159698950) (lf 1044957722653294666) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876165) (lf 9002812842170206535722) (lf 1876165) (lf 1876165)) (lf 3211559)) (node (node (lf 1269903) (lf 1135039055815114804) (lf 1269903) (lf 1269903)) (node (lf 59929625501773) (lf 93465736462344) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194287) (lf 7453367414664683094076) (lf 16175194287) (lf 16175194287)) (lf 3539297)) (node (node (lf 7583686697) (lf 9298140914424935563348) (lf 7583686697) (lf 7583686697)) (node (lf 48933972369429) (lf 7231952416195958210572) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880279) (lf 936859780415881290) (lf 16577880279) (lf 16577880279)) (lf 12885426216))) (node (node (node (lf 9597722763) (lf 138555109113976) (lf 9597722763) (lf 9597722763)) (node (lf 12685107357) (lf 105014769844266) (lf 12685107357) (lf 12685107357)) (node (lf 139103053766869) (lf 9002956945263654748180) (lf 139103053766869) (lf 139103053766869)) (lf 2023647)) (node (node (lf 10738647188) (lf 981890277923356712) (lf 10738647188) (lf 10738647188)) (node (lf 57729796874311) (lf 14966161496) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 846774592386596914) (lf 1908841) (lf 1908841)) (lf 3440955)) (node (node (lf 352291) (lf 1116994970222952506) (lf 352291) (lf 352291)) (node (lf 114912858300559) (lf 1044938474622779400) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541480) (lf 1044938474623008828) (lf 140753663541480) (lf 140753663541480)) (lf 3457393)) (node (node (lf 31339638579221) (lf 14965997576) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 9002893890470824935436) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445145505848) (lf 9003002015344788996178) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 113261375242286)))) (node (node (node (node (lf 155655) (lf 109963377180726) (lf 155655) (lf 155655)) (node (lf 9076653869361651826838) (lf 1044957718492545036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713788950) (lf 7748380189865518874644) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16980598971)) (node (node (lf 11745222795) (lf 7084387479601361141788) (lf 11745222795) (lf 11745222795)) (node (lf 869299194305118368) (lf 122608163848252) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 843877) (lf 7305793449980110340134) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 51131384569869) (lf 9150449847353957941294) (lf 51131384569869) (lf 51131384569869)) (node (lf 114362699792580) (lf 76973061799944) (lf 114362699792580) (lf 114362699792580)) (node (lf 1117020816129425608) (lf 1098976173398622258) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162443)) (node (node (lf 7046766631) (lf 1135017065582264392) (lf 7046766631) (lf 7046766631)) (node (lf 131955422773448) (lf 114356457701384) (lf 131955422773448) (lf 131955422773448)) (node (lf 2007157) (lf 936856480538820676) (lf 2007157) (lf 2007157)) (lf 3441023))) (node (node (node (lf 1409392645) (lf 119859653066816) (lf 1409392645) (lf 1409392645)) (node (lf 136352328261814) (lf 122605479329812) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 7231970434992514236436) (lf 1794139) (lf 1794139)) (lf 139105067245789)) (node (node (lf 12013756563) (lf 1116978477548535836) (lf 12013756563) (lf 12013756563)) (node (lf 97926681115941660810297348) (lf 1004413780866187334) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 936839989206581286) (lf 1876069) (lf 1876069)) (lf 3260685)) (node (node (lf 8117414157133615939732) (lf 109956263641140) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535388921925) (lf 936839987327189000) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016824881924623630630988) (lf 882806689282687032) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3277139)) (node (node (lf 12684976269) (lf 1135024762163740748) (lf 12684976269) (lf 12684976269)) (node (lf 120410819158163) (lf 7674512144379207122956) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004498644) (lf 1044942872938086468) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 105563585773596))) (node (node (node (lf 13355901063) (lf 116562057658446) (lf 13355901063) (lf 13355901063)) (node (lf 35738222026781) (lf 1098983323579875366) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869909) (lf 7674737328758622568468) (lf 6241869909) (lf 6241869909)) (lf 974959)) (node (node (lf 1237139) (lf 138546787024936) (lf 1237139) (lf 1237139)) (node (lf 118210990497927) (lf 122609505861712) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 7674728333653995716650) (lf 7047274567) (lf 7047274567)) (lf 3244331)) (node (node (lf 1826967) (lf 9150485880549023481910) (lf 1826967) (lf 1826967)) (node (lf 51132458639373) (lf 1098976173398310920) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 882808888305942588) (lf 16040714415) (lf 16040714415)) (lf 3309923)) (node (node (lf 167133284139054) (lf 9298239996915272777818) (lf 167133284139054) (lf 167133284139054)) (node (lf 64327135158341) (lf 828739304498331660) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 8560280153176907939914) (lf 16577650871) (lf 16577650871)) (lf 14227767336))) (node (node (node (lf 11476787339) (lf 864776894657396764) (lf 11476787339) (lf 11476787339)) (node (lf 16980123837) (lf 1004410480989077554) (lf 16980123837) (lf 16980123837)) (node (lf 138553297944788) (lf 990873289130475540) (lf 138553297944788) (lf 138553297944788)) (lf 9445859000902036996286)) (node (node (lf 12349341844) (lf 963880277192015912) (lf 12349341844) (lf 12349341844)) (node (lf 57729259986953) (lf 122610311331932) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 7305793456577180106802) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)) (node (node (lf 30239724216359) (lf 8855337980866691924032) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297806) (lf 909834881834975240) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140753663492304) (lf 990895279363031100) (lf 140753663492304) (lf 140753663492304)) (lf 3309941)) (node (node (lf 64324987412501) (lf 14966161416) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319301) (lf 8560199054298754662412) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775456441) (lf 127550597431384) (lf 136905775456441) (lf 136905775456441)) (lf 131953073193006)))) (node (node (node (node (lf 1106053) (lf 105565599039546) (lf 1106053) (lf 1106053)) (node (lf 66524279136309) (lf 860278798225293332) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553951430) (lf 6936741465019331723284) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846250171)) (node (node (lf 13892968591) (lf 9297996768450533867548) (lf 13892968591) (lf 13892968591)) (node (lf 565315) (lf 909834889686761540) (lf 565315) (lf 565315)) (node (lf 942183) (lf 882796792335859750) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 121506572230805) (lf 837769590141796404) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 882786895388639240) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 1098976173398786098) (lf 7315742795) (lf 7315742795)) (lf 3293515)) (node (node (lf 1400875) (lf 9150539933640156676168) (lf 1400875) (lf 1400875)) (node (lf 63227757764691) (lf 120952453791752) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727329169461) (lf 9002947964452679057476) (lf 68727329169461) (lf 68727329169461)) (lf 548916))) (node (node (node (lf 1155205) (lf 13422395464) (lf 1155205) (lf 1155205)) (node (lf 94905178124558541550600218) (lf 122605479493652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388745191374874) (lf 8560136008302017871892) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 141304224719037)) (node (node (lf 46732801187861) (lf 9150539909450900865052) (lf 46732801187861) (lf 46732801187861)) (node (lf 1026930679425286276) (lf 122608834936902) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852630117) (lf 8560280133385698639910) (lf 7852630117) (lf 7852630117)) (lf 3195157)) (node (node (lf 221207) (lf 116553870311476) (lf 221207) (lf 221207)) (node (lf 59928551710789) (lf 1044926379994693640) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 936849883469054008) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3391835)) (node (node (lf 3154468903) (lf 1135039055815114828) (lf 3154468903) (lf 3154468903)) (node (lf 8043744303020015894674) (lf 7674593209172499939340) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 936857580050448454) (lf 8121147479) (lf 8121147479)) (lf 117658213859356))) (node (node (node (lf 1188989884648439812) (lf 138552693194836) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 68723570860061) (lf 1004410480452206634) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605853) (lf 8560199058696801173524) (lf 68725718605853) (lf 68725718605853)) (lf 2105583)) (node (node (lf 12282159251) (lf 864793387331960872) (lf 12282159251) (lf 12282159251)) (node (lf 8486466154191170060422) (lf 1044957723190165586) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 7674737340853250474026) (lf 16577798375) (lf 16577798375)) (lf 3326257)) (node (node (lf 1318945) (lf 7822284280641524072506) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 1044936275599491080) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 8560181066288524214332) (lf 62129722695761) (lf 62129722695761)) (lf 3228009)) (node (node (lf 92487031319405306755432466) (lf 105012755791880) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672078421) (lf 8560136003903971360780) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306077785) (lf 1098989367538319434) (lf 66528306077785) (lf 66528306077785)) (lf 16643981352))) (node (node (node (lf 13624500363) (lf 963856087935942684) (lf 13624500363) (lf 13624500363)) (node (lf 532543) (lf 990896933328093234) (lf 532543) (lf 532543)) (node (lf 1135028616763703452) (lf 7674611237864660615206) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658034801)) (node (node (lf 6107389979) (lf 136347495530536) (lf 6107389979) (lf 6107389979)) (node (lf 57730333745221) (lf 127558314983528) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807456308923179341512744) (lf 882803389405626418) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567)) (node (node (lf 88858040197222780681601030) (lf 963875879145537600) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523156041) (lf 1044942872669356040) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986896947) (lf 1098981670956924988) (lf 7986896947) (lf 7986896947)) (lf 3424633)) (node (node (lf 64325524299797) (lf 1004396184787566604) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330671253) (lf 8117504218126684389388) (lf 121510330671253) (lf 121510330671253)) (lf 141303956185273) (lf 12482723892)))) (node (node (node (node (lf 1138823) (lf 117660227125306) (lf 1138823) (lf 1138823)) (node (lf 35737953542185) (lf 1004406080929234964) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798001593970114710) (lf 7231925398996240449556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727732084845)) (node (node (lf 5570207763) (lf 8855301932278463594524) (lf 5570207763) (lf 5570207763)) (node (lf 1614019) (lf 1004418178778546244) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 9002893904764476096550) (lf 1892581) (lf 1892581)) (lf 3178761)) (node (node (lf 121506840682645) (lf 102259682132020) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291233316286277107722) (lf 1044916484389896200) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 8560136028093227171896) (lf 16040943787) (lf 16040943787)) (lf 3440975)) (node (node (lf 12550791339) (lf 9298276015816687157320) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222141603906) (lf 1044956066809085960) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641320661) (lf 945863681135755332) (lf 136905641320661) (lf 136905641320661)) (lf 1080980466318344227))) (node (node (node (lf 1613957) (lf 136352864600136) (lf 1613957) (lf 1613957)) (node (lf 138001260109995) (lf 860288695038050342) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139083) (lf 7453367392674450538516) (lf 138003542139083) (lf 138003542139083)) (lf 1153060609606975676)) (node (node (lf 10537312403) (lf 837765192095219752) (lf 10537312403) (lf 10537312403)) (node (lf 47834057990151) (lf 111063492919370) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241477) (lf 1098969576329019430) (lf 15638241477) (lf 15638241477)) (lf 3391773)) (node (node (lf 1319055) (lf 138546787221556) (lf 1319055) (lf 1319055)) (node (lf 59928551710733) (lf 882798990016725000) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 101162318233656) (lf 7449731119) (lf 7449731119)) (lf 3440993)) (node (node (lf 1071961176664260774) (lf 8043744303011894837332) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 7231925394598193938444) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 1044943972181147718) (lf 16712130803) (lf 16712130803)) (lf 11677319208))) (node (node (node (lf 1138699) (lf 131956025983066) (lf 1138699) (lf 1138699)) (node (lf 68723570810909) (lf 122606955724842) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369933) (lf 9002947938064399990804) (lf 8389369933) (lf 8389369933)) (lf 2056431)) (node (node (lf 14429905047) (lf 900825483422728232) (lf 14429905047) (lf 14429905047)) (node (lf 48933166964805) (lf 122610311200856) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 93465736839210) (lf 16040911015) (lf 16040911015)) (lf 3375413)) (node (node (lf 1319069) (lf 9150485882748046737466) (lf 1319069) (lf 1319069)) (node (lf 12322920481182758551566) (lf 936852081955274760) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 111225898279995991999184976) (lf 936852082492309564) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3260781)) (node (node (lf 133053390700723) (lf 105015306240008) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327403610133) (lf 882782498684698636) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950943320) (lf 1098992666073202768) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 102266258800686))) (node (node (node (lf 1207006482449645572) (lf 837755296490618908) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1581247) (lf 101160975851576) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 8560090982201348735014) (lf 1827023) (lf 1827023)) (lf 1056833)) (node (node (lf 14698127515) (lf 1117009263874179112) (lf 14698127515) (lf 14698127515)) (node (lf 48933703852041) (lf 747674506507681800) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789404873) (lf 9002893911361545863218) (lf 132506789404873) (lf 132506789404873)) (lf 3260741)) (node (node (lf 100617059360903) (lf 1135012667535753280) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965261) (lf 108857557303304) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 891820485607211076) (lf 16443662547) (lf 16443662547)) (lf 3187075)) (node (node (lf 93696104730989123407757334) (lf 1004411577950584844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990909030104334484) (lf 990868890010189836) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153058410315186360) (lf 13825065012))))) (node (node (node (node (node (lf 286725) (lf 16643981364) (lf 286725) (lf 286725)) (node (lf 135802102669479) (lf 122604942458892) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 1098955282677858316) (lf 48934106587207) (lf 48934106587207)) (lf 16980599027)) (node (node (lf 10537246853) (lf 1080949679992504348) (lf 10537246853) (lf 10537246853)) (node (lf 96718788228421268288241696) (lf 1004423675799896124) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1585337443753328672) (lf 8560136018197622521894) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 17249018049)) (node (node (lf 33537050976269) (lf 954858784151732270) (lf 33537050976269) (lf 33537050976269)) (node (lf 128107132035271) (lf 936825693675814920) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 945853785531105330) (lf 136905372803273) (lf 136905372803273)) (lf 3260743)) (node (node (lf 126456052375686) (lf 9298239982621621616704) (lf 126456052375686) (lf 126456052375686)) (node (lf 14027440328) (lf 111057922768904) (lf 14027440328) (lf 14027440328)) (node (lf 16846315699) (lf 8560199085085080240196) (lf 16846315699) (lf 16846315699)) (lf 3506557))) (node (node (node (lf 872488965) (lf 113262583201856) (lf 872488965) (lf 872488965)) (node (lf 136902151184567) (lf 1004417076045676564) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973385289) (lf 9002812830075578630164) (lf 5973385289) (lf 5973385289)) (lf 114852675792889672658288700)) (node (node (lf 14161191059) (lf 954848888547278876) (lf 14161191059) (lf 14161191059)) (node (lf 97926681115943860034904130) (lf 122608700719172) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 909818391442309158) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 121508719730829) (lf 900825483422728244) (lf 121508719730829) (lf 121508719730829)) (node (lf 1053955576127045770) (lf 846767993437601800) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930667) (lf 882806687940509752) (lf 68727060930667) (lf 68727060930667)) (lf 3162451)) (node (node (lf 1053944579064422538) (lf 1135023662652096588) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605092925651) (lf 6936642381429482881036) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664461525) (lf 1098986069003272260) (lf 139104664461525) (lf 139104664461525)) (lf 95667980976156))) (node (node (node (lf 11208351879) (lf 16107044940) (lf 11208351879) (lf 11208351879)) (node (lf 9224227823600260169882) (lf 1044940128051331110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 8560172037099036901396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056891)) (node (node (lf 14295408773) (lf 113254932578344) (lf 14295408773) (lf 14295408773)) (node (lf 118211393167559) (lf 111063493083210) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 828755795830571050) (lf 1892455) (lf 1892455)) (lf 3309863)) (node (node (lf 1826971) (lf 7379562420672666271798) (lf 1826971) (lf 1826971)) (node (lf 51132727140365) (lf 882803388063301640) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943823) (lf 7674728343549600366652) (lf 16040943823) (lf 16040943823)) (lf 3162467)) (node (node (lf 7583834159) (lf 9298239993616737894484) (lf 7583834159) (lf 7583834159)) (node (lf 51132995625029) (lf 7453313345080875483148) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 8560235117180634153034) (lf 16577880247) (lf 16577880247)) (lf 13422362664))) (node (node (node (lf 10403029131) (lf 85765396955164) (lf 10403029131) (lf 10403029131)) (node (lf 16980091067) (lf 122606955888682) (lf 16980091067) (lf 16980091067)) (node (lf 121510733455517) (lf 990873288056700948) (lf 121510733455517) (lf 121510733455517)) (lf 2023615)) (node (node (lf 101165808402580) (lf 1080969471201902632) (lf 101165808402580) (lf 101165808402580)) (node (lf 44535120453641) (lf 134153237332056) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642343) (lf 8560136024794692288562) (lf 66528037642343) (lf 66528037642343)) (lf 3522875)) (node (node (lf 417827) (lf 1135009369000869946) (lf 417827) (lf 417827)) (node (lf 131405666967751) (lf 103361341259784) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507124957392) (lf 103361341489212) (lf 132507124957392) (lf 132507124957392)) (lf 3482023)) (node (node (lf 64325255864371) (lf 122610311200776) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330785989) (lf 7674755338759085572108) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955257345633878072) (lf 1044956066809086040) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 116559910174766)))) (node (node (node (node (lf 155659) (lf 12214435894) (lf 155659) (lf 155659)) (node (lf 9076653868811560468630) (lf 105012756578316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557713690646) (lf 8560036929110215540756) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 16846315739)) (node (node (lf 13892706443) (lf 7379535384781250838556) (lf 13892706443) (lf 13892706443)) (node (lf 1153027620231151800) (lf 1099000917242314812) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876645) (lf 7453367402570055188518) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 85837127663781805736280084) (lf 9150485876150976970798) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1044949476249747652) (lf 747678904554258440) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117024664621465800) (lf 990889781804892210) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3195211)) (node (node (lf 57727112241161) (lf 9150512912042392404040) (lf 57727112241161) (lf 57727112241161)) (node (lf 16107839688) (lf 1098992666072973320) (lf 16107839688) (lf 16107839688)) (node (lf 68727597867093) (lf 8117504248913009967172) (lf 68727597867093) (lf 68727597867093)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 131954281152576) (lf 4630618117) (lf 4630618117)) (node (lf 1531963) (lf 1004423673115541524) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 7453331363877431509012) (lf 51133398278219) (lf 51133398278219)) (lf 139105067245757)) (node (node (lf 14161240211) (lf 1134992876326453276) (lf 14161240211) (lf 14161240211)) (node (lf 97926681115943859833552900) (lf 122608834773062) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 9002956955159259398182) (lf 7315726437) (lf 7315726437)) (lf 3293453)) (node (node (lf 8117414157133615939724) (lf 954873077803057204) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 59928820162635) (lf 945847186716147720) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429788193594314408036) (lf 891813887195267128) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342675)) (node (node (lf 1548429) (lf 1080983764853276748) (lf 1548429) (lf 1548429)) (node (lf 133605361377491) (lf 666609717912698892) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980628) (lf 9003056050843736145988) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 109961632350236))) (node (node (node (lf 13356032135) (lf 117661569302606) (lf 13356032135) (lf 13356032135)) (node (lf 68723839311931) (lf 1099000915765919782) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869901) (lf 8560181044298291658772) (lf 6241869901) (lf 6241869901)) (lf 14093889000144529899582)) (node (node (lf 1237127) (lf 900819985864507432) (lf 1237127) (lf 1237127)) (node (lf 8486466157489772093634) (lf 115461539430482) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 8117450191423830261802) (lf 7047274535) (lf 7047274535)) (lf 3309867)) (node (node (lf 1564815) (lf 9150548930943806783542) (lf 1564815) (lf 1564815)) (node (lf 59928551661581) (lf 846777889042399240) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855513644349823500462) (lf 9002893916859104002108) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342691)) (node (node (lf 1466419) (lf 9298276025712291807322) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 7231970430594467725324) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 990902975944425546) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 14362001448))) (node (node (node (lf 13624270987) (lf 900805692213231644) (lf 13624270987) (lf 13624270987)) (node (lf 139101174472861) (lf 1004413779524010034) (lf 139101174472861) (lf 139101174472861)) (node (lf 121510666338460) (lf 9003001981259928535060) (lf 121510666338460) (lf 121510666338460)) (lf 8658067577)) (node (node (lf 1269787) (lf 1080973869248479272) (lf 1269787) (lf 1269787)) (node (lf 48933703852101) (lf 1098999268176199772) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129453998121) (lf 7453367409167124955186) (lf 62129453998121) (lf 62129453998121)) (lf 3440961)) (node (node (lf 56628540203047) (lf 9150485886046581620800) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125265038) (lf 936856480001851400) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1990771) (lf 9003002003250161090620) (lf 1990771) (lf 1990771)) (lf 3252619)) (node (node (lf 33538930286613) (lf 1004384090159480844) (lf 33538930286613) (lf 33538930286613)) (node (lf 117112149942421) (lf 909804097791148044) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956283625) (lf 1099005860212703320) (lf 141303956283625) (lf 141303956283625)) (lf 136351119769646)))) (node (node (node (node (lf 1138821) (lf 109963645616186) (lf 1138821) (lf 1138821)) (node (lf 35737953558569) (lf 1004393986301149204) (lf 35737953558569) (lf 35737953558569)) (node (lf 999917328870719638) (lf 7674611227969055965204) (lf 999917328870719638) (lf 999917328870719638)) (lf 16846119099)) (node (node (lf 927837190347636870) (lf 7379562406379015110684) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 581699) (lf 1004413780731969604) (lf 581699) (lf 581699)) (node (lf 942187) (lf 8117450189224807006246) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 121506572230797) (lf 963870381587218484) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081294923) (lf 891794094777597960) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 7231970454783723536440) (lf 7315742763) (lf 7315742763)) (lf 3391821)) (node (node (lf 10994520702000933650442) (lf 9298113886230101524552) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 63228026200147) (lf 127550328864776) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187077582389332) (lf 945863679793578052) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 116553870311459))) (node (node (node (lf 13221601413) (lf 116561655005256) (lf 13221601413) (lf 13221601413)) (node (lf 103916399648923) (lf 1098983322371915796) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388745191309338) (lf 846758101054357524) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 141304224522429)) (node (node (lf 10182981046450943836164) (lf 9298113862040845713436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1026937276495052932) (lf 1099000917913403462) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 990883184735125542) (lf 7315693637) (lf 7315693637)) (lf 3277077)) (node (node (lf 10551816850932691550222) (lf 117653516156980) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 42336231399437) (lf 91266713174024) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314358860) (lf 945857082723811384) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3318163)) (node (node (lf 131403384971431) (lf 1135043453861691468) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 8560036924712169029644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 8560226107782356140102) (lf 8121147447) (lf 8121147447)) (lf 131951865233436))) (node (node (node (lf 9740205152082650513412) (lf 119861129461846) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35738221977629) (lf 1004413778987139114) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241820749) (lf 909808495837659156) (lf 6241820749) (lf 6241820749)) (lf 2105567)) (node (node (lf 14429642899) (lf 900822184887795752) (lf 14429642899) (lf 14429642899)) (node (lf 8486466157489704943750) (lf 122609640243282) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 8560181056392919564330) (lf 15638257863) (lf 15638257863)) (lf 3162419)) (node (node (lf 4362346525) (lf 8855301948771138011194) (lf 4362346525) (lf 4362346525)) (node (lf 44535523139655) (lf 882808885621522440) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194665) (lf 891816087560699964) (lf 7584194665) (lf 7584194665)) (lf 3309929)) (node (node (lf 92487031319406406267060242) (lf 122604941836296) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51133264076821) (lf 846753703007846412) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306077753) (lf 114356457766992) (lf 66528306077753) (lf 66528306077753)) (lf 16912449576))) (node (node (node (lf 7453250302387237781643) (lf 1116978477548240924) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516155) (lf 1044957721042681906) (lf 516155) (lf 516155)) (node (lf 138553297895580) (lf 8560054953404329705510) (lf 138553297895580) (lf 138553297895580)) (lf 1056889)) (node (node (lf 10537361555) (lf 138546787221544) (lf 10537361555) (lf 10537361555)) (node (lf 48933166948361) (lf 1099005867393450088) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751456828358694338600) (lf 8117450195821876772914) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821)) (node (node (lf 88859811084653856798556166) (lf 981890277923455040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465229) (lf 107759387836424) (lf 5436465229) (lf 5436465229)) (node (lf 7718199347) (lf 7674737355146901635140) (lf 7718199347) (lf 7718199347)) (lf 3449251)) (node (node (lf 11363716799950966136882) (lf 860290892316508172) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134705007206549) (lf 8560226075896518934540) (lf 134705007206549) (lf 134705007206549)) (lf 1153058410315284712) (lf 12885426228)))) (node (node (node (node (lf 1204359) (lf 131953878499386) (lf 1204359) (lf 1204359)) (node (lf 66524816023605) (lf 882810540257738772) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973401685) (lf 7748434233061047418900) (lf 5973401685) (lf 5973401685)) (lf 68727329366109)) (node (node (lf 5570453523) (lf 9150449837458353291292) (lf 5570453523) (lf 5570453523)) (node (lf 1630403) (lf 122608700555332) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 8560181054193896308774) (lf 1925349) (lf 1925349)) (lf 3211529)) (node (node (lf 121506840682637) (lf 954865381221548084) (lf 121506840682637) (lf 121506840682637)) (node (lf 129207314800843) (lf 81371108376584) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 846777892263657528) (lf 16846250187) (lf 16846250187)) (lf 3457359)) (node (node (lf 11745452171) (lf 954876376337989708) (lf 11745452171) (lf 11745452171)) (node (lf 102157552558725185994768402) (lf 120953527566344) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664576213) (lf 9002956971651933814852) (lf 139104664576213) (lf 139104664576213)) (lf 1117010363385823267))) (node (node (node (lf 1105927) (lf 138551887888456) (lf 1105927) (lf 1105927)) (node (lf 7010609527555859234970) (lf 1004410480183771174) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733373595) (lf 7674728321559367811092) (lf 121510733373595) (lf 121510733373595)) (lf 9445872513900345000124)) (node (node (lf 14295408787) (lf 102258474123304) (lf 14295408787) (lf 14295408787)) (node (lf 98530627489893313900199942) (lf 122609103208522) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908965) (lf 7231925411090868355114) (lf 1908965) (lf 1908965)) (lf 3522845)) (node (node (lf 1564833) (lf 963886874261880884) (lf 1564833) (lf 1564833)) (node (lf 51132727140421) (lf 891806189405683720) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194347) (lf 1098979471933505592) (lf 16175194347) (lf 16175194347)) (lf 3473761)) (node (node (lf 1071961176664260750) (lf 8855401042256591503444) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076883) (lf 7674647252368028483596) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130791) (lf 108858899628102) (lf 16712130791) (lf 16712130791)) (lf 426024))) (node (node (node (lf 2885787659) (lf 138553095848026) (lf 2885787659) (lf 2885787659)) (node (lf 12953559227) (lf 1004423674591936554) (lf 12953559227) (lf 12953559227)) (node (lf 6241755165) (lf 945837291514511380) (lf 6241755165) (lf 6241755165)) (lf 2056415)) (node (node (lf 12416376981) (lf 105558217064488) (lf 12416376981) (lf 12416376981)) (node (lf 57729259987013) (lf 127556167467096) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1098971775352274986) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 12953329821) (lf 9298059835337991585850) (lf 12953329821) (lf 12953329821)) (node (lf 12322920481182758518798) (lf 945859281344233480) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507192074449) (lf 8560226102284798001212) (lf 132507192074449) (lf 132507192074449)) (lf 3309933)) (node (node (lf 133053122240658) (lf 107764957872136) (lf 133053122240658) (lf 133053122240658)) (node (lf 64327672045637) (lf 8117450174931155845132) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950943288) (lf 990907372917162066) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 105564793733166))) (node (node (node (lf 1207006483456303114) (lf 864776894657495068) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 1564859) (lf 882810542942093372) (lf 1564859) (lf 1564859)) (node (lf 6241853521) (lf 828753596807315494) (lf 6241853521) (lf 6241853521)) (lf 17249050873)) (node (node (lf 12550627467) (lf 1135023662652096552) (lf 12550627467) (lf 12550627467)) (node (lf 57729796874249) (lf 765688905285599240) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 891810590002561074) (lf 136904835915977) (lf 136904835915977)) (lf 3293509)) (node (node (lf 127005875364007) (lf 9298113881832055013440) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965257) (lf 1044943972181000200) (lf 7583965257) (lf 7583965257)) (node (lf 16443662515) (lf 9002902928456405270596) (lf 16443662515) (lf 16443662515)) (lf 3219847)) (node (node (lf 101717107957927) (lf 909832137485139980) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 1044912086343942156) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153058410180968632) (lf 14227767348))))) (node (node (node (node (node (lf 548869) (lf 16912449588) (lf 548869) (lf 548869)) (node (lf 7010591510958326464662) (lf 1004423672578670604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 6936723450620822208532) (lf 65426915254343) (lf 65426915254343)) (lf 16980599019)) (node (node (lf 85771370446980) (lf 1134992876326256668) (lf 85771370446980) (lf 85771370446980)) (node (lf 106115557171361) (lf 1044957721713770556) (lf 106115557171361) (lf 106115557171361)) (node (lf 1585337443753263136) (lf 846767996659007526) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 17248952513)) (node (node (lf 51129237020685) (lf 1135002771930906670) (lf 51129237020685) (lf 51129237020685)) (node (lf 128107132035269) (lf 76971719622664) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465828) (lf 9002956961756329164850) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293511)) (node (node (lf 3825541159) (lf 954873077803089992) (lf 3825541159) (lf 3825541159)) (node (lf 131955422773448) (lf 114355115524104) (lf 131955422773448) (lf 131955422773448)) (node (lf 16309182643) (lf 909834884116725828) (lf 16309182643) (lf 16309182643)) (lf 3359103))) (node (node (node (lf 1409359877) (lf 116561118134336) (lf 1409359877) (lf 1409359877)) (node (lf 16711622839) (lf 1004418175557320724) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 828743701202665492) (lf 8120901717) (lf 8120901717)) (lf 114852675792889672121417788)) (node (node (lf 12013723795) (lf 963856087936237596) (lf 12013723795) (lf 12013723795)) (node (lf 97926090784102505085681668) (lf 1098986074036666436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 936839987864404006) (lf 1990891) (lf 1990891)) (lf 3178765)) (node (node (lf 6936696433977169445004) (lf 105558217064500) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053962173196812426) (lf 882796790993436680) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930661) (lf 8117450199120411656248) (lf 68727060930661) (lf 68727060930661)) (lf 3195219)) (node (node (lf 1548459) (lf 981902372551442508) (lf 1548459) (lf 1548459)) (node (lf 118211795902611) (lf 7231790286609372577804) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982863588) (lf 990899677409542212) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 10469408796))) (node (node (node (lf 13355835527) (lf 16643981388) (lf 13355835527) (lf 13355835527)) (node (lf 1548349) (lf 1044957720237375526) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 882786898073387028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056887)) (node (node (lf 954848892909928580) (lf 116553870114856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 113812943986823) (lf 122609103372362) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449944167) (lf 8560136020396645777450) (lf 7449944167) (lf 7449944167)) (lf 3162411)) (node (node (lf 1237135) (lf 900819986133090358) (lf 1237135) (lf 1237135)) (node (lf 59928820162573) (lf 1044932977064558600) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 882808886963765308) (lf 16040943791) (lf 16040943791)) (lf 3195235)) (node (node (lf 7583834153) (lf 9298276022413756923988) (lf 7583834153) (lf 7583834153)) (node (lf 64327672045651) (lf 828739303156154380) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 1044946171204403274) (lf 16577781975) (lf 16577781975)) (lf 622632))) (node (node (node (lf 11476770955) (lf 819740897712603164) (lf 11476770955) (lf 11476770955)) (node (lf 139100906021021) (lf 1099000916034355242) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766813) (lf 81371108933652) (lf 139103053766813) (lf 139103053766813)) (lf 1958111)) (node (node (lf 12349259924) (lf 1116998268757737512) (lf 12349259924) (lf 12349259924)) (node (lf 57730333745223) (lf 134155384815704) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500754985) (lf 846774593728774194) (lf 66527500754985) (lf 66527500754985)) (lf 3350935)) (node (node (lf 1867908) (lf 9298113878533520130106) (lf 1867908) (lf 1867908)) (node (lf 114912858267791) (lf 1098981670956531720) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663541456) (lf 1098981670956761148) (lf 140753663541456) (lf 140753663541456)) (lf 3178869)) (node (node (lf 33538661834773) (lf 127558314950664) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206611) (lf 909804096448970764) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554793) (lf 120953527566424) (lf 136905775554793) (lf 136905775554793)) (lf 117659421818926)))) (node (node (node (node (lf 286739) (lf 116560447045686) (lf 286739) (lf 286739)) (node (lf 1515577) (lf 122604942622732) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 747678909252026388) (lf 135804116164807) (lf 135804116164807)) (lf 16846315707)) (node (node (lf 11745222791) (lf 837755297698627612) (lf 11745222791) (lf 11745222791)) (node (lf 1153027620231151776) (lf 891820491177246788) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942181) (lf 7674728331454972461094) (lf 942181) (lf 942181)) (lf 3252619)) (node (node (lf 85837127663781805736280076) (lf 9298113871936450363438) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127556839325892) (lf 801722100888010760) (lf 127556839325892) (lf 127556839325892)) (node (lf 1117024664621449416) (lf 9003001997752602951730) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3244363)) (node (node (lf 3825541129) (lf 7896161336625625464904) (lf 3825541129) (lf 3825541129)) (node (lf 1728595) (lf 115455969345544) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 8560226106682844512324) (lf 68727597867061) (lf 68727597867061)) (lf 3539327))) (node (node (node (lf 4630683653) (lf 136352327729216) (lf 4630683653) (lf 4630683653)) (node (lf 33539064487979) (lf 1044957719029415956) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626206978123) (lf 846758099712180244) (lf 67626206978123) (lf 67626206978123)) (lf 139105067049149)) (node (node (lf 14161436819) (lf 9150512887853136592924) (lf 14161436819) (lf 14161436819)) (node (lf 1026937276696404162) (lf 1004423676470984774) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852597349) (lf 1044926379995103270) (lf 7852597349) (lf 7852597349)) (lf 3326221)) (node (node (lf 8117414155484147122316) (lf 963880277192015924) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535388921869) (lf 91265370996744) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429734148749317144652) (lf 909828285704781880) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3424599)) (node (node (lf 12617859212) (lf 1117012562409111628) (lf 12617859212) (lf 12617859212)) (node (lf 133605092909203) (lf 9002677717688710758412) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982748884) (lf 1098986069003436100) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 10469605404))) (node (node (node (lf 891803995751956615) (lf 131955623329876) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 33539064504349) (lf 1004406082405629994) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369947) (lf 891794097328144404) (lf 8389369947) (lf 8389369947)) (lf 2105595)) (node (node (lf 1499287) (lf 954863182198259752) (lf 1499287) (lf 1499287)) (node (lf 7896134315035445444742) (lf 122609640079442) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 8560172049193664806954) (lf 6912794663) (lf 6912794663)) (lf 3326251)) (node (node (lf 1826959) (lf 7379562422871689527354) (lf 1826959) (lf 1826959)) (node (lf 59929625468941) (lf 882806686598234120) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974385) (lf 7674737350748855124028) (lf 1974385) (lf 1974385)) (lf 3178857)) (node (node (lf 32439284441139) (lf 9298276037806919712880) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 7453331359479384997900) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 1044946171472969802) (lf 2039929) (lf 2039929)) (lf 14630469672))) (node (node (node (lf 11476885643) (lf 85767007567900) (lf 11476885643) (lf 11476885643)) (node (lf 16980091037) (lf 1004418177570586674) (lf 16980091037) (lf 16980091037)) (node (lf 1135028616763703452) (lf 9003056024455457079316) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1056893)) (node (node (lf 3959660571) (lf 1117002666804314152) (lf 3959660571) (lf 3959660571)) (node (lf 57729796874309) (lf 1099000919389798492) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 7674728338052042227762) (lf 66527500509225) (lf 66527500509225)) (lf 3506497)) (node (node (lf 56628003266567) (lf 9298059838636526469184) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092016033906830) (lf 945863679390810120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 1044938474891575356) (lf 7852679251) (lf 7852679251)) (lf 3375481)) (node (node (lf 64325524332597) (lf 1004393985764278284) (lf 64325524332597) (lf 64325524332597)) (node (lf 134704470319253) (lf 9002920912068589207564) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283577) (lf 134148204101720) (lf 141303956283577) (lf 141303956283577)) (lf 138550143057966)))) (node (node (node (node (lf 1204357) (lf 12482871354) (lf 1204357) (lf 1204357)) (node (lf 66524816023607) (lf 1004396185324437524) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951382) (lf 765693307761541140) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9298289549712696230074)) (node (node (lf 1204243) (lf 864776895462899740) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 936856487451033668) (lf 614467) (lf 614467)) (node (lf 876611) (lf 8560172046994641551398) (lf 876611) (lf 876611)) (lf 3326211)) (node (node (lf 121508719730843) (lf 1135007169977434164) (lf 121508719730843) (lf 121508719730843)) (node (lf 58829979639883) (lf 936830091722391560) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 7453331383668640809016) (lf 7181262891) (lf 7181262891)) (lf 3359055)) (node (node (lf 10994736874783047434250) (lf 9150548940839411433544) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026216531) (lf 7248478216) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676543674628493180980) (lf 8117513256112264724548) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 131948912148547))) (node (node (node (lf 1220741) (lf 117661166649416) (lf 1220741) (lf 1220741)) (node (lf 138001394393267) (lf 1099000914557960212) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439179) (lf 9002857866071852417044) (lf 121510733439179) (lf 121510733439179)) (lf 139104664395965)) (node (node (lf 10182981059645083369476) (lf 9298140883638609985564) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1630279) (lf 1004417079669555274) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1044926380263669798) (lf 7852564549) (lf 7852564549)) (lf 3293461)) (node (node (lf 1319067) (lf 119852807847988) (lf 1319067) (lf 1319067)) (node (lf 59929625469003) (lf 1098969576328445960) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 990893079266000952) (lf 1957999) (lf 1957999)) (lf 3375457)) (node (node (lf 131403384938639) (lf 9150548944137946316878) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206032956583854226) (lf 747674511205515276) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986798647) (lf 9002947965552190685254) (lf 7986798647) (lf 7986798647)) (lf 136349911810076))) (node (node (node (lf 9740205152082650513412) (lf 131955757547606) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 68723839311925) (lf 1004418177033715754) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369941) (lf 9002920916466635718676) (lf 8389369941) (lf 8389369941)) (lf 2105535)) (node (node (lf 12282159239) (lf 102259682132008) (lf 12282159239) (lf 12282159239)) (node (lf 1646665) (lf 1099000918718709842) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 8560199070791429079082) (lf 15638257831) (lf 15638257831)) (lf 3227955)) (node (node (lf 270365) (lf 900822185156345914) (lf 270365) (lf 270365)) (node (lf 61028197556295) (lf 891816085010481160) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194641) (lf 8560199080687033729084) (lf 7584194641) (lf 7584194641)) (lf 3178861)) (node (node (lf 133603213631667) (lf 122605478772744) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610181) (lf 7453367388276404027404) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305946681) (lf 990906274479308880) (lf 66528305946681) (lf 66528305946681)) (lf 11677368366))) (node (node (node (lf 1155085) (lf 1134992876326158364) (lf 1155085) (lf 1155085)) (node (lf 516151) (lf 122607492759602) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 765703203366191142) (lf 1827035) (lf 1827035)) (lf 8658034753)) (node (node (lf 10537361547) (lf 963886874261880872) (lf 10537361547) (lf 10537361547)) (node (lf 57729259970569) (lf 134155384815724) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 8560172053591711318066) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195205)) (node (node (lf 88859811120682653817520134) (lf 1080969471202000960) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465225) (lf 1098986069003108360) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 891820484265033796) (lf 16577896691) (lf 16577896691)) (lf 3506553)) (node (node (lf 1499191) (lf 882810539720867852) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 936825695555420172) (lf 134704470204565) (lf 134704470204565)) (lf 1153058410315284664) (lf 13422362676)))) (node (node (node (node (lf 1204363) (lf 136351925076026) (lf 1204363) (lf 1204363)) (node (lf 66524279119913) (lf 1004410478975811604) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882133) (lf 801722103438393364) (lf 66526426882133) (lf 66526426882133)) (lf 68727329366077)) (node (node (lf 10134659219) (lf 9298023790048298139676) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 1004423676336767044) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 891803992932794406) (lf 1990885) (lf 1990885)) (lf 3227913)) (node (node (lf 121508719763613) (lf 963872580610506804) (lf 121508719763613) (lf 121508719763613)) (node (lf 129206509461643) (lf 1098959680723648520) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 9002857885863061717048) (lf 16846250155) (lf 16846250155)) (lf 3211601)) (node (node (lf 15772016811) (lf 963886874261880908) (lf 15772016811) (lf 15772016811)) (node (lf 102158438002440724053245970) (lf 127550597431304) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028069) (lf 990899676335767620) (lf 139104933028069) (lf 139104933028069)) (lf 1117024657037197347))) (node (node (node (lf 2617319431) (lf 14227767372) (lf 2617319431) (lf 2617319431)) (node (lf 9224227824150620029098) (lf 1004413778718703654) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855819) (lf 7748515297854340235284) (lf 138003407855819) (lf 138003407855819)) (lf 1153060609606779068)) (node (node (lf 117108525670547) (lf 105557411659816) (lf 117108525670547) (lf 117108525670547)) (node (lf 98531217785703672605851654) (lf 1004423676739420234) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 7674647268860702900266) (lf 16443547845) (lf 16443547845)) (lf 3490079)) (node (node (lf 1826977) (lf 1135023662652096564) (lf 1826977) (lf 1826977)) (node (lf 59928820162629) (lf 936842186350477320) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 990893080339775544) (lf 16175194343) (lf 16175194343)) (lf 3490145)) (node (node (lf 1071961176664227982) (lf 9150548947436481200212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972369477) (lf 801717706734059532) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130775) (lf 9003056051943247773766) (lf 16712130775) (lf 16712130775)) (lf 12214255656))) (node (node (node (lf 5033271307) (lf 136355548954736) (lf 5033271307) (lf 5033271307)) (node (lf 106115557187741) (lf 1044940128319766570) (lf 106115557187741) (lf 106115557187741)) (node (lf 8389369885) (lf 8117513229723985657876) (lf 8389369885) (lf 8389369885)) (lf 2056383)) (node (node (lf 12416458901) (lf 954868679756480552) (lf 12416458901) (lf 12416458901)) (node (lf 40136939708425) (lf 127558314950744) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 7231952437086679138354) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 1581217) (lf 963872580610654266) (lf 1581217) (lf 1581217)) (node (lf 114912858300615) (lf 103359999082504) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419314385) (lf 936852083834486844) (lf 141303419314385) (lf 141303419314385)) (lf 3342701)) (node (node (lf 133053390676114) (lf 122608700391432) (lf 133053390676114) (lf 133053390676114)) (node (lf 51132995510293) (lf 8560172032700990390284) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950812216) (lf 115455969394770) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 109962840309806))) (node (node (node (lf 9887797112474035109892) (lf 900805692213329948) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1564855) (lf 1004413780195098684) (lf 1564855) (lf 1564855)) (node (lf 8657805401) (lf 8560118003799113007142) (lf 8657805401) (lf 8657805401)) (lf 17249050865)) (node (node (lf 14698373275) (lf 1117010363385823272) (lf 14698373275) (lf 14698373275)) (node (lf 57730333745161) (lf 846753699786227720) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803301) (lf 8560199075189475590194) (lf 136905372803301) (lf 136905372803301)) (lf 3342661)) (node (node (lf 100067236438150) (lf 9150548936441364922432) (lf 100067236438150) (lf 100067236438150)) (node (lf 12396716465226540220488) (lf 108858899480584) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16577880275) (lf 7674755369545411149892) (lf 16577880275) (lf 16577880275)) (lf 3375485)) (node (node (lf 101717107957911) (lf 1004413776973873164) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 76973062422540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389615707) (lf 14362001460))))))
set_option maxRecDepth 524288 in
private def p23315 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x90a75ac66d0b1e18920dfc281037d3ace13d815d05153ac60dd8eaf8a92151c25442a785260a9a755c16300ba06626ddc311061e0d9416a4be997d236841758d7697d30bdc16f8dba86632fa41988bdd06663002198cbe91d560cc45f04ead85ee12c41554eab866e2fa65f68be906922f5a754c6590c9e17ea4d6c9ad089e26ca5dac19103122ed2753cb3503162e7a752c0d1082d3a8e19c83351b4d3a860168e989d3f04dc0a080e29d3b058c03081989d3716a42bd83fa9d3312d415646c7869a12d428a829302c6017401681990d8e0ab237ec7350df93a5e09b814101d13a56261803b02cd3a4e26085a69d231cd435b4e8f8dfe1ae637386b89d1b0d241a58b0a91a313844684e8b81660432744c6810c7d3a1e1368681051d3a1633882848c87020c321804500413a0e149833f096a0aa2740c4b30c3e14ca73fc57107b6026405b81d11cfb1b543584e7b9afe19f43354e79853a11ec23c82d49cef17ac2f9866a9ceb0f6c05b4e7380c2065a36ac77b0da939c601b816681d7070c0e387dc81cf039c09c80ea9cdf02bc1dc41f984ee07e2734c0290552014c730c5fd0ded395e01482a89ca70a74023809305a9393e0fe88d09c97362c1a68bf09c8701a41914e198e72370e3c186ba9aff181c30284a897ef01a4192429184f61a14112829097e72f946c88bf31afd2f965f2833506662fda5f2cdc3069a2f926ebc51d064218342544d8d84f60a4269ac4b90be2141a613c60908ce18fa5f9c33b06662f6253dc069064d1e663cc8d9106962fda3ccc349069e2f623cbcbf31bae0d346c647598dde1cfe3a0873e8ea309ac31d4701819e057c11180e88d3b180c07982308d3314f4335468f82ce00ec01b84008263161c05781dc825f04bc09b81308d1b126473485328d1707ac1f180990171186e2678043058117f63be869c8bf3150c2b344ab895612f469c45d18062021a2a9c01b010d13de1c783f889572d440c884aa8993182c33544c78bfa19442fc44ab9a7629ec2608d3d16a2130c69282f70e021a2c69783330a260a5c25582a90dee1a343a886f90d1e1d642a98555095613cc27b852b0992131c2e8861d0c3619343c386990e6e120a2a9c4c309c612ac1b88553062213dc295858f12551c0601487008d17390c2608d3d094212743458295053234b469a8d3b064e0c9421b843f06be34dc699861d0686154c3cc8797130f19fc31c468b8d161c062618d248d17390c250849d064e392c69b84c11a7a309c7218b5105ee393c37a868b0e020a8c27184a1093a126c1928e531a660c4419e898707f20e8c70c803d0082398270cc4e30546130469e8e4316a20bdc72786f50d161c04729831106a61bdc346869d1c322d44250849b1a5a0b4c0268c7d031a015a725c4c11a7a309c7218b5105ee393c37b868d0d3a1bd434587251c9610ac21b8d350ade0e8400580529cab00c409080869c97390c250849d064d309e1f183dd0796309c69b8d35014a392a727c4ab0942127415583dd0796393c1934e4396a2130469e84ab003e01a45e380250986349414982f71cae390c1558e551c9634da72bcd3b0df21a3c3548b51098634940348bc7004a016c72b807a9cdb18741a785329cd700941a3807a9cab0d2c1988e549c97128424f83bb0796392a734c7570ef61d12733c5130a5d399628a852e9cc7187c2984e6185a634b235ac15b01c91a4637d86910d6a02d272fc2a91cbb14cc72dc6f91cb31db43ac4e498c3e165a363ce490d8d39467288d249caf0ccc1a68e559a5e01a45e34e5386a60d7c69684cb00820afa728c2f716a1393e69b84371a6939362e580db0411392e69a8437076d1c2e3858e498ef61bd2723c54f070d391604d80b69c870a4c154802916a1390625b802f07c60ab271fc5850c2a077a71ec3cf013602e271dc5cb01b6105a71cc7610d6938de2f385ed0cd538d601a82b29c6715042b34e318a8606fa717c5e30dba1e243b740a1853e0282716c4d70407080c29ac049030914c629a848d0a6115ae06f80dd02a115962b286530ad5388628983370a65028629080730649027e050809f02a11b0671086c09c570a042a581be837b0a040de4dfd88f6152c1b74643822204640418151013e37f2320c6410c9e190a6fec0870042044408c8dfc9c531d3c27a436b88f60daa383c7350e0d385670a86c69c4f1dec3854e258d161c02711c7011c431dec3a7471385361c4a70fc77b0d8d387600280010a2a065a70dc0d102a11cae348872a9c33132c15f4e178d1a1d42709c4bb1c251c0e34687029c2b1dec3ab46c38efa1b0a709c29b060e0aca389c4bf07ee0ad20dcc28103711a5634a87129c231b0c3be86c88daf1dec36046cb8dae1db436540d781aa036401040d381ae034c0104e0f819a032c010428f84f60a3a706c60901f6110a468c04d0309097e12f815d051d1dfe37087890efd16be05181dc8b5316bc24f85a88423084410d88d09c17028c704c57d03b9381e0ad80cf01d134c607b80fb064d34867038d31069a3482703c33b066a34aa6a1c34d1a85381632b86550226046c0a84e0385ba0bdc1798b7a9c03155c2ac8d6e9bff37fc1bd837d106537fe4228379107137f602481509bf707143f64df9806a0ad26fbc031018d37d614983d9054d37ce6f98bff0696379a6f9c34d06922fea6f8c1590509) (q (ReplayFast.packedGroup 6 0x18fa7abc07f0a663d56357875e9ea7170c3354f51862a0d6e29d835a8b0316043354f4f8d0e0a3a7a6c15b02553d2e32981be9e931bbc39f84889e8f147c0d24f458746110c32c84169e87066c79281431d6d3d063438ef89e7f117c33784869e7b1a0477c4f3b8336193c329824302863c9279ccf250cb6090a119c6010465386e23c8e1a9e6f1da43754f35818202ec010440d8e5e1032799c3a31d4910d6301831508693cc60cf85229e5f034c1054f2d81120d72795c615088d3ca62238445074611d2793c0cf041116de2db81d09e4b066c0de4f2381e6180c1194f218276051c0714e999d32121a78fc4d703053c7607d84449e0b13841694edb82b6030c0944ed181fe18542224ecd8162038a761c759090d3aee06780e49d6318242224ead8a8606f2751c54b03790abe25d82ae9d43030c0714e998c4e1b3e3b487388d2f1bf434b46bf8d9e1afa742c0371cff12f40b34135826a1d3273ac2c5083115a62a085689ce706fc71885490a0d1d0e2a181ba8dcb1b943a14e6d815e161c0ef4e69802600740634e5f8a8606ac0dd46438062190a0dbc281036d395e14f8ed09beb058c7664df18526397a6ebc27f1d751e661408eb08f2f059473f478f852639a23c6cc0b1db51e2e0138e748f1312cc73647878f321e5a3c1c27d1e091e0619d8ea28efb0d34750477b80523ab234cc6070d311dd61408ec284e709cc742476d85263a623b2c2931cad1d0628b8e728e6b1a1c2b3468b853e375a160c02f0d1506660b18198832f058c0cb4277852a0b020fdc27703f505de0b0817682eb05840ba417382c205ca0bcc16102f10c6614b8318832b058c0ca41d582ca07520e9c16503a51bce1398df0850b09cc14242a985260aa2378c02f1be90a9614982a4855b0a4c156439f85320e7a15ec29505790afe14a82be85870a54161439b85320e6a1cec29907391b9e37986f08dcb1bcc37241358e8204d2008c6e700211b4e37386d28d5f1b9c35746a58dce1a92349c7350d251ab639a86ac8ec71d943b1471d8eca1c72397c7750e5d1da63c187808e671e0c39947158f061c523a4c7890e911cc63c487308e2f1e2438b46e18f121b8236ec7890db91d863b087688e431db4390470f8eda1c3a354c76d0d511c7e3be871e8da31df436847458ef61d12344c77b0d111c963bd87248c9b1e3c326474d8f1a19323a5c78b0c991d263c3864c89331d2424c47478e8e12623a2c74509311afe3a684988d2f1d2c24c41358d7e04d2008c69700211a4e34980108d131a2400846bb82ae121c39c87830d7603bc08687810c02189439b87890dc207ac1184f1b80720fcc15a423184ea08c2119c27504650c6e14b831a87430a641d04c5d82b231726fcc29b1bf13b2e14d8eca9d4b11e47524ec184fa3b02763c2a11d8d393e2708e4e9d3b145c74e4e43853e390a737c5871cdd29ee14f8a7a9c830a4c720469d84ea1a725fbc29f17ed186e14a861a9c6b0a6c71a4e31850238c2706c4671c1906ee14081ba86df11ec1b74f19853e37e2159c29b0565110623b844085630a6c15842b585360ad2157c29b055d0ca614f832886470a7c1914321853e0c821b6c47b06d9082e13f820a841b09fc106424584fa091211fc27d047d08f613e823c87730a841dc43b385420eca169c29d05a5106e23c841a883311e420c441788f2105a104c27f0411097e13e825e85ab0a7416a42d1853a0b42166c29d05990b3e14e82ce864b0a7c1924327853e0c9a1dbc2a1076d104e23c8412882b11e420a428d84f60a32145c27b0515111e23b8446888711dc221444588ee1112698c29f1a613bc614e8ef09923089c64843b185420ec278bc4c11ce13a1e0ae8e869c7711e471d4e4d84fe3932709c0351c251c4e01c87129e2b12e42d34e7d8132074473e80b89e2723440c284d7061d3c4605280c69e1f00bc1554f0d81723a3c15546b78e6a1adc05b4f0b8972141c25285a69e13034407146df8eea1b7a783c5430ac53c160cd823c9e07033c11580e69e03056c0714eff81f2049a77ec10516153bee0bf81810026126c0b34ed78dfa1daa64dc0991dad30266048c9a9df3057c1474ef79d221daa77ac0451dde060a779c04d061d06de33581b702a13bc602684e105a93bbe047808b00410aae14982aa992309fc2e080cf0411317633d84849817302c1e083db07ae30fa605cc0b079e0f2c6204c0b98ba0f8c6ca43b585420ed2604cc0918160f8c6484c09879e0f2c6044cad81a232b2776c3cf1b2d3bae33a842708b23b84774c1570e86043435ec6f30d793b9e26b850a9dcb14fc29e84a8840f09fc06782069dc71cec3b9c7750ee53b860ab845909093b7e5b18b09020a2c6a76ec4d70a0d2fbe199834d17dd3b6e6248da50786367276ccc6d1b520f346f14ed7852600bc05b8e8f05550ed62c383b49dab03dc04181269da719fc31d4cad88f2171c16484189937304465683cd19350ed605783b49da30c3c188835f05a93b3e14f85210951090613e824081c305040704ecd8a2a017424c81970e9a1b3e37386ce9d9700ec15a4ec982b605040954ec7814a0eda1d8c47708f20ec2762c4df09b619aa761c19b047d07460b281d09d83182c12046998cfe1a6275fc2a1076913d627a80571d7b1d54351c7350d453aee067820a9d73135c0c0424384fa090a75bc27d0c16) (ReplayFast.packedGroup 6 0x41fe24e81668f1329841dd85151e2e2bd43c4875d0dfa1df474a8aa0a0fb41d45178f570cba1954834cf170c713d5e83a8a2f08ee3d5c091907d08da18641dd83f320d22a8283ec47708e13d5e83d8077035d215630c8af3020621547ab507b88ee11ec0398521065141e631b846ea0ef15f40ef507581623c6a839c2f513cd215623b846b08da2bcc32e865510aa2a848388ac30676282c0928fd70c7541c623b847b06460c8400a849d0569215642a8333158541be3b08594a0db11e423b847b059a0b3c251801b065141ae1a582aca0d311dc23d8e4306420c8c50585110946006c5798e7915620a5425a88551cba1df2833c65d0caa048c389863aa0cb279c17a8ade9e37052c09f80e290ab11dc23d8e4314160d34579484d88f6052c23c813f08ee21044268f1b10a9418e1f183cd15ea0ec45694f1b862a11345618ae91c860c84505849d15e60d345508f1b01c54186137863ea0bf056433d85ff089e095c7d98f370c49417621482d708f211ec56f89e305ee0bac54e8aad059e0b34009849b0565416e0d98174a0b311e423b856d0ade280482bc0a507710ece23c847707650ec62bd83b0876702941d950238ae2026415586f50dfe1bec36a86b9204541561508e6e93ab0bdc4ea50538c2a03fc12150518a26406e25a901aa09f057c1148d8c9e0b0134782504d87020db2825c6830bf5132633f84c89edf3dbc2794fe983223fa2824c04302e9411e284850b0a8239da822c4d72059403e02f8339201d410e11681dea0831354168503f9c721aaa05cc0b9074240f639286b08ac31a0c2fa86610ac140ee1cf800b04ed11061c78449088210b419c89a0a073165429484f0a06f128c0c150358a420c9a819c05f067601ea818c46b01f611d2223c0fb088d40be26582eb00820afa71ec1f31c9204143b58e911c7940b60fe8184a05707f40ee5029869a0aa27cfc5cb1f3d409e24e849b06be0b4400d8324a04b068407e823ca0471d840e982c104a6165a810c677050a1b9c2ef4a0d8666283248bc09d0aea0e823bcc00d03a51b9e373877882db07940b0865f0cae09fc140858b0c3e18ec483868d02da245a80fc6b9016d1ade04c802f0d6d407600b801f010d406e15690199cb614ba80bc56d03b540561788ffc9c930f3c2b78e48a02709f413f8f849c8b391456650118a2a1e22807c42d0635388603f84531c413af602a8ebd09e540368068029004a27da806c9dd005a274a805c4cb09e540263ae86ad1fe5401e2bd84a8a00b09fc1408eb8a0073984155500180ba017c5288fed15253ff60148fe7055507967fe81e48d7f39c407145178a2e1afc74e4fff804a01527fec27f05023bea7fdc037018d3fe604e868899370f8c64d4ff7894e169a509c27f04f6284a7fac04100ad3fce02e807a9fe339647e74fef9fce0aa27f6c27d05023fae290807303493fa62aa84f29fcf1bfc35280569fcb14543a243198a2e0c627f1c8230fc207144224fe189460c9277bcef70f153f3613e827f1f993f7e34d80569fbb14142fa4fdb86be02827ecc43714f53f5e25f83f11bf13f5613e827f03c302bc2c381e09fa739642964fd1895a3f3e2aa852e9f9b15f40ed49238496248a7e5c05d00fd3f260908fc780d2021a7e2c6190b593f0e1178fc18a2a3aaa6fbc4b90b5521f60908df690f721f443d824d110d3efe17584cb008209da7dec4d505a53b1e2eb88049497195c33285f6948b186408182708d6f074435b86d89427284c1154a398af63b1a0f2cfbb03ca28e451dc149027a038a51cca4b04fe09ec01b8167097a291450988050456175451d4a138cae19942fa41e58cae09fc332827b1f6e28e47dd8a4b03d607945098a3b1ce208ac25e85f49f77052409e8f1701c53ee626081669f6f09f413f81db03b2127c7dac01702cd3ece12b82728e9309d430087488837106c492824d1231106e1288257129d0ebe25282d1075e106a2c0c5850b01189e30086269ef700847778f7a9f6316742d28eae86b702241ad4faf87120c427d6c6510cc2158a7d5c28102a13dfe22785ff0cde055c79f825b1efd0a2e0af828a9f5339841534f818cde3e027d3c0ef0c0208c275bc2651d6d3e96134828e83f716e406481fa9f47117c08746e38dbe1b8a367c6cf0c513e861f384469f3f036c20d4dcd8bfe3a626c1c5b30bbd02b619887811b060d346e640a9815a02a40a84f9d875611c26e4cdc917fe0cd46d148b788b6117422688b69be737cc6cf48b588b6117422a88b49f3703e41214f998c9e159a7cbc54b01260db238dc0c90e353e5607c8ec08a1f15f42d5450d8a1a126c2874f5b81f23d6a7c9c08f02f606fa7c8c0bd018a00827c7c3a3082d3df62a58f7c9f1b051c1064f8b818604aa7c4c4c31e351c7638e873c9f0f073c34e4f85814607627c1c0db08313e062428f7f8d9e189274cc66f1d313df604981be8e3716e40fc440d881a1c6a35dc45f0d753dee0ce81bc9ef3034473a4f77874638ea79cc25d1e713a8e0498ea29eeb0aa47b9c07b1ee31abc37f4f6f9c2e1bda7b6c65f0c7d3dae6b38c2f07c6351a7b4c6cf09093d9e70780e89ecb127425385aa9ec7056c0934f618cfe17e279ccf3b03360a3c09b813b1e713d7e32d8f249ebb12f42854f5b83363ada119c0ef04651cce06884188467094c11947198e661c627acc6510cb2))) (q (ReplayFast.packedGroup 6 0x11fc218842f0812101c09a4399953a0bfc55485d3095e133427a43178cc601d432a85f50576000c258802d0e2641ac37a8e2507320c5c2e9878913c6063401f905d1ff91e26001847908f62904778830f098a2af44f1902f06aa2b2c23d8384862f1a5418b44c588f211ec5208ef115590e660018399099a132c262439980061c4c56486630caa17d418b839915ce11e423b83f915ae1d2e216842313751c4e1ee83d115cd1a5601684b108ee124c26684cb098a1a541ee83f920d6270437d844f20dd1a56016847908f60ecc1dd906b0df61d842ca861d09ef29247788ab2898b11e423d8a4d1de22ad218bc34b005a12c4149847908ee13145648ae707a241ac37a8e2709ee1a541508e6f076629e40b28745135e11ec18b8451018622ba34ac47707f22b5c21689c08d1f11e423b905689ef11e423b84950ada403c82b8ad6898b00b4258865d0caa11dc1ee906b0df61d841cc83f91382113c2288595138e22cc2b685710ade18f413389e714dd0e6623c8477014a0ee424f8e70857701d423c847705760e6456880a50772127c3474399957e01d415d839909ee000c57784af0caa198c83e8ad10bea2b6c2e984c505fe2792262c12d08f211ec2628405155e3bc452189e509eb00fc0c684f4898b11e423b847b139226dc18a89a8873300944f242bb957e0ecc5688aeb06762bbc00186550cc617d456d83c10ba6268a096c47908f613342658a431de22aba03ac00300ea1a54389874b025a2a7c19a802d000612c41d88ad100be0a5c23c847708f61e244cf89a1133a1e54156839707320c5c37a86890e8a00f415d84c48f130ec456883bf15b504b63a5865d025a12c43c4884d07620f44567484d8762213456a4789878a1102096c339076201dc32e813f028a11dc54d842d0882115c22c89b1115209bc096474b87622ae455f8a95078a0d2c32e865508ee26842278451134a41844524695876201dc09f814508ee28b45118129144e10b434a88b1077a28aa34aca23145a0ec4513865d08b2110203ac075145a288c34a8a328e23385c278469580be0ce41dd8003095a144c34a8a2707d6287c01682ad0dea1bfc37c8e270d5e39643c446958a260ce4001900f1c4e1d5c2898fd080eb0eec03b8003029e05141fb83ef10aa01d44d9874b0a2a1c44505822d1d561b1c3668a9b152a2a7c34a900e8e231454256805d02c60fbc1fb83bb14c20d3c3888ab9152a29b42ba802d055a1bd437f8725145d1c464268a9b085a403c388872b122e29aa426c34f005a0ab437a86ff0df2389c3578e591099298655f8a9f0f0200b4523c55520a113162628e79155d28be1f78ab905322af41dd809d073e0044202803d15560a747c84a0b8afa279e05181de9367294c52a8a5d096200b419a8ab10dea1bfc37c8e270d5e39644268a6490ab0fbc1fb83bb0caa11e433184770e96215454e8a9b152a2a7c21687810a26269c80784230e2226bc39585fb044e245c7058a6a90ab000c2568293069a1df437c8e5910aa2afc2898fce90ab0a4c3be86f91cb21bfc35786f51c4e0d340168003095a213400186670cba19540d3863f14fe158c31185551365213602f85130f130c6c02f8e208e97000c32a84790cc611dc5638aeb15c62b545528335085a12c401689a7055a108c37a89af0e4a17ec11389171c1629da394c47708f6390a387c7730e950afe02184cf057d1c2e77185e280071e245618af30a26419c5508333109a2ba442a8ad3085a0f1438789e715ea15bc1d0800d00060c6c385876c8e1f0ccc28987290e561c3c37d831b00021db24f3c9e71e2e28ba4f3d06715422134574885515a60f143c48ac3085a2bcc1998513005e026c3b686f50dfe389c35c900f063602d45058061021229840d58a8690ab21345748af30f122b0c8338aa1066611e423b82a11cde29d442a8a2f005e0f7c04c876d0dfe1ae405a81070212282c0d68a8690ab21345748af320ce2a8425a878915860ccc28983b307de0eec57a8adf0c3a41cc72e82a4909b1e24561884d00be282c02d885520ea28bc06180c5010d21360a5813f01c61e245618af30a26419c550833320c61bd4713831b10aa21341f48ad315be0e64523802913cd418e42a83bb15e6419c55084b50f122b0c19990650549215657987891586419c5508333109a197432a847708d611b40818855141604840928a2f0c7600bc83183b10eda268456986ff07321ae405a485588ee11b42358af320ce2a8425a87891586144c02f802d10a9419e23b9085210211ac23690671e354206842908315a6420457a8af30f122b0c32e865508ee2ba431c83c7085a18744e15085a1062b4c8408af515e61e24561884d0cba1954331847715be17d478d83f315d218e4216861d08462732841c14b027e41f40715081829604fc38980e295630cd41564a4788f611e4426840515623bc452381610f122b0c14b8689007e279a83ec3ed07651e263c48ad3203f11e423b847b06460c8400f8f57894e0ee24e2d01f0dfd1e2623b847b0f12390c505490f8c32169a3c4c29920f62134333814f0caa04fc0a2847700ee41d45178af31eae2ba483e8789210204b413481bd0ac6243c30e8f1715e9243e48783911302272c488c1c51221243e4be89c5038a243a840d07b053241d45178af31eae2ba43c4803708ee11ec063801f0652) (q (ReplayFast.packedGroup 6 0x28b418b8a2707620fac50f813508fd0c5e03a812d145a0d3c03b813f028a04a4260838f062e0fec01d835908fa28921acc47908ee0acc1808a21080a269c22888a6862f01d41a7812d0982001483d8a170a2a000c19c84ad20e2287c016813508c237c42b68fc4825b000c03a84ad000a41ec23b847b06b204b41cc840907660e5c52983171536058c28a82990e8e1c0c19183210036128c73c8a9105ce101413b804113bd0e5e001800500ea0d6409683b308120e6483d8481072e0efc52b4397a0f60e5c24b8a66893314942784497895a00b41a682f305521bec3b0907b08ee174c2ca861f0c32293c09184708903000c03a84ad005a0d340028359025a102417982a90dfe1abc7f944418d7a19321d9c409073212b483d84950ada0ecc016834d05e60aa437a8e1f088215bc2ba839714f2299c05190431f811106256802d069a41ec52b805d086337c430c843088130e642048acf20f615bc1cb8ae687670e6432e8145153615bc2ba8aa914d60ecc1218a0a88132a7483d8a5b05260e64256907b02c61454567839715ce0f2c3be86f50e8a133426584c4872f01dc1cb43298a2a01741a6802d081104b61ac800320f60ca40968a5b14a600b452e834f095a0bcc1e882a90df61d8422084811e2e299a240c61d0b2911062b6868f14ae3c5c2b78440825b0d64001907b025a15b434784811e2e1106573844115dd04b61948359000612b432e86550cc63c5c31c85f5092e126434a812c89330a4c28a816308c21d145778adb0dea0f5c3be44978a2a058c2568317153e2aa41a7861d0f421a32230c34d005a0a4c28a816309321d1434686a90dea3f2c230877c890314540b184ad09020a4c237812d15a20f2c2b786970ef9120628a8163095a2a6c18b8481153d0ca61ac832889030a641a7861d0ade1a3223fc515069a00b42568df105521bfc357845f1f950ca683d80030652174c52d8a9d15b611be14983dd2022396c3be4329a0f6000c1948a5b153a2b9c016834d08de0b5c16e906d155911be28a85cf095a37c423786190ada3a4a194c5cf000612b483d847f14ba2a7c5778515005a0d3417984c11be20ca4487447f800641ec78b84408653053c83d8667037a11dc23d84a50ada129c194801b030639e423f802d05e611ba23fc4ad15220c5c51e8295036637d2237c51502c612b414982a90dea1be43a28e5909ca14ba220c34f095a2aa4533802d05e60aa428a8ff10df10d662618e7080eb000c03a84b11d2a2a9203ac003000a28cc80f8ad520f6299403a839500ee11dc23d83210a223a54552802d06b21bd415482ab06960f2c5758af7072f0ecc0d7435982c60d621cac47908f6133426584f686b30a6470f87451d5615d42b7822d14ee282c57b407585ae41b455982e715c5001e28a8fce800b01d478d83590006199c32a8563005a008c1cc847f000a11bc54d40059f1212b401680070002001423c8a95062e144c19d85551f9e1d5c7138745063615bc1cb839515520fd44de442f89863b2a1c8c47908ee0e421acc0751e360e640018359085e2b1c56a803715c60f04220847f954a11be1f9847e8883017c25783351ee62ac2218c47708d611c41dd810300ff0ab47b8807e885f01d478d835900062b1c57b805f006e0fd423f8aa5066a27ac25882f71ee90d6678d80750006199c32a856306b210c41dd83f307ea2b242178aa8886311041cc847908ee2ae42aa839086b3199c32a8563000612b403a8f1b073210c42378ab906b20a642b780370aaa11fc54a834d07960ab43cd86f50df21d1472c85150a62295430f81a714fd11fe26182b488df000c220c4ad0a260cec22086af0ebe3f3a220c33b00be11dc03f810308d9102623b86ff0df21abc2044431800601d478d83bb07e610c42568491092e144c54a8abd0aaa1df42e982f30e221bda218c0751e360fcc1dd8003095a0e642188ab9152a0a642aa834d20321df2218c6630b16195403a8f1b0bea0fcc1dd86670ac6000c1cc8297067610bc2568a9b062e2a742b785d31f9e15543ab879f0e8910be19d8a468813396403f8533020618642374407899a00fc0c681748723213c42d839110ad0ece091847707ea41e21ccc3e907650aee0b287450aea15c451383e7146d04d617b89d680eb01dc09f814500ea04d45168a2302520aea19cc47908f613342658a151de2288215dc339146e000c32a8663145617d42e98431085d04d603a82bb026a0e64203833920fa195433184770bea1024220847f085a0ef44e0447f95ae0f4c4d14441885e030c218c451115510be23b89ae88130ce423b8acf085a26ba203c2bb00ea04d41cc833920fa000c20384090ba62b3c21684770cba195406188a908be18e44d8440995ce2b5c216847908ee108c4d3440788f211dc2038ae715ae0ef43a54407800619742e98acf078e11021ccc0031592101c1cc85d31579101e32a86630be90e66564907d15720f1c0018abd20fa2ae41cc840708120bfc4f0440988ee26644c9845101862282203c47908ee0c045558405139211344d44399957a11f455b435988f211ec26684cb147e3bc45554357892a124481d431788f211ec26684cb147a3bc45484135857601d418b8a9500062aa454e85d313a2198c32a85f508f211dc23d89df004a0bfc1cc8a3d1de22a44187898d1332265c1ac83570902) (ReplayFast.packedGroup 6 0x10b464b4a07992a06cc666446788ce3c723b8c7710bbd18a63b88628940b036c10646cf8cea163c367440b8192102a367c45f0d2a096c3674a019dd2121a4ffcb0517ea0bdc5ec440d8cde115c242435d881a0d724fdc45f04b21d624f9c45d13e527e633d89f39d8619723b8c7690ee1269e5f489a687070e0c17149ef815605424f6cd2117962f0c1998bc493d709543ac49e59b660b7c6c549e38e9e1b5c4f0420b81b6082a4f0c4cf2091277e71781fa93af332c66982df167d273621189cc93ab373c60183351b552746055899c84e7055412c8272939b37ac5fe834d1b41272e4e48b9716fe0b6c5ba49c9939235ec1748da293930b7c17a8dbc938f0bd46a5444188821ca24e0c0b31dd51aee33786ba937b0fa443e49bb9de2394c0dc49b985a2023c0dc49b79012084c3fa49b393662d4c0c58b22936706440c48c7e935f39b410640818cea02024d6c0ff04891b06026818280b3398402c44078322133420386c109e526a614286e70bc5269e5ca8e0316e1267e5c08ba105ba2dda4cec23503bd26662aa8d90931b194c33085fa92ef19b42c785de92d338b40a849619de606124a1c6a30d9905d6708817492230564488493985e62e6248bc159085224423accc5d0eb21972488c67b1e921972487c0a9077123de32986610be91c2e0c88ea6810310a403ec70b09110006040800100f922ce0148fee916332e40c48ba0915f32dc0c48b9e90b72f3c1998bcc90ab0cd45ea484d9b5e374c19a8c048f4300a417b803f080e04d402a479f83d6326a3cecf6f05511e6e04c83288f2f00fc7f347958cb63e623c4c1f31c911df62598e3c8ef70ccc828474b895a3fa23a0c44f1b991ca60ab8fa28d77094435d471383d61e5a2bac3d70ae90ec60ab83b0899309f4264471181123d4221ac0f308691bce3438d8c8d7b150482646b384a63e9a34bc2651eb51a560ab8f3e8d1f0a4c3be468d85261dea331c1630e81197633d86f28cab0fbc51c447788ee3832326c05d0a2a065a2fec2f507b20aaa2bac4b705ea0aaa292c437064d145e01b8123018d13de04f80c689eb172c7c144f189a2134c33544e5897638d2262c15d1f4907e62da81f880cf019c03181bc892f121c38e835c8903007c00b811d010d110e07d844288ff056c75044618cc2196c2c48ee4875f0ebc17882e51aed0ebe5bd82d916e1035600e80d5075d10c626c82d085df011c0a842e388fe0b8c23082eb08610b8e23f82ef16da0b8c5b9447f8902118423f843089030bbc5b4447f88c20bf46ba44318862363a230c2f108c111f6266817488c30bdc16f8db488630bf41728d7885df0bbc5c482dd16f10bbe17782d916f910b617b82df1939102678b8e71097a284a1d9c58103bd0ec622884848673108c19c43998a4201cc2338326872f01c421e8326872b194c32d8638872319f42fa435981de093c33a815708a2121439d87370e721dcc3708dc30bca1a740f5810c86af1a1482743398cea360a194c57103a10c5e21188f6857715ec1dc429f8afa169a0a5c1a7037904fe0cd8eb68007052c09f8ecd0005053e2fe86b2828b02c400141358dae1a6a03ac16303661d02002c6a50e11000e09a800300ea00140a78a331fae287c333865d0caa04fc0a2847708f6390c5118333035a06a450d828f0ac6090c2aa897712c2092449c414f826a11ec0028477146e390c51180030caa198c51585f50ba606b45198a370cba195423b847b143618ec30f89b9139a0c544da413580ea0014090847708da01d400283f50caa048432e8477035a18ec238400580ea001400186550cc627b450784ad029e27ec14f8a1120b20aec2fa8a050ba6155409a42bb853e2844001814f13f60e64500865508f2198c2fa8a050ba610141e089be853f283c1cc8a010006199c32a83f5053d053e50783991402000c333865508f211ec77889ef029e0a7e2b185550721053e26684ad0732280414c83bb07e60fd44fc8a05142227542e99059029e1bd43a7876720720a920a7c4cd02c212b43a2812d0a2627cc83d89fe826b132c1cc8a01053211e41dd83f313f228144ea840509e21e743a78e250e4a0d5c3a2412d82c612b47f240758cba195403a906900ea0014096829f035a04d478b814e853f281c507861d1e2e28420a7caf715de188c5464135826a18743108a0f035a2a2a09aca0715d6187c0d68a84825b01d400280030cce197432a813f028a158c09a812d140e2bac0d681a90aaa0a3c5428243130a25a41248942826b199c0a78655027e11dc4e58555141e06b40d4828f037a24444c0412d88f211dc09a8555141e0e540d681a90e522a2c5328ac7025a058c14b82a11cde41f43478a77154a15b411784b10a2d04d623b844d135904b6563842d15a901d65168a33000a27b400186670cba195423b847b1c86288c19b81ad0c7e158c2aa89ac800b04b4515812d00ea0014001865d0caa198c18b8a370bea174c09a8a2d0c720d3c30e89b4826b28dc83d8a170a2a0ce4256829f026a3a541dd847908ee287c1fe82930efa39bc37a82bb143104d683d8a17095a41c450f802d026a0ca41eb82aa862f001483d812d142e000c03a84ad062e0d64513839720e2287c0168135077e0ca41554397a0f6285c28a805d095a0fc450f802d069a04d4218435987ce0ec218bc12d00ea001483d8a170006)))) (q (q (ReplayFast.packedGroup 6 0x159a666c0351f8d3326019816699730b5c159471f801a01e2386c71f0e19327e26182b2993b16fc7524c9b80623f22146c68105193256127824904a21e943ee8e870fdd0c6e289831a98ff19e42434c5f8c3e12cc29649f982b227e262ec27f0b8219aa5f9c07320692fa60268be897db13fc27c84a89677332466782eb16752fa627082d0874f171c20c42a185420e9c7774bd78946127428547198e32284c496858f132525a64b48e309427163450949a381422f3c192457f8b0615fc3354933934a24cc2c789a2979f022c0de4bc5a082135452e804d1c611dfe26b8184846719b430082330efe1892390c7210df115de2bc85770cd5289e2f88a26973313042d64b918d0617e22dec5bd0b7612a24d7c5cb135d2e362df85f4971314148254b8789fa2e1a23dc47b01263eaa5c3c5031afd2dee33e8638872316641c844118822012c1694b718b7e10620e2c1c50fa1286626e866a8b2728642c9495d883625725b7ce9f025107163e181c50f752c8e78281bf0a960b32480c0c101760a04777815101ee3cd22c9c80511f6164c48042bb88020aec1fd495384a2095c4a9495d92de09244ae4b19894a297257bc51d06412bd61358f3c95e7196c327856295df13ec2808d7e95d728e472649af81b613d471d86c1135d2ba632786590be92b6e27f84f91afd2b5e067820c948f01042aa84ad0322132c1758ebc932f026c04c8cf091a721ac474825311a517f601385fc8f1312cc3c4477d80561df24a5c5c3148d03562e180d48aeb00a42ba44678c12119a2f2c5c30bc9082e2e5820a8d831384360426784ce3e520b6c4b302d9248623d904685370a6c490494595ae2b6c20e8996842f085c4a5821904422512475ca5b11d5252e4a5821512d92b9e1b2843086572fcc195833f068e0cb45eb44858cea1212571ce5b05492b7e20883b895b7109c56bc9930846263a197c51906410cae195832f0682361a195cbe106562fb256ac78d18160f641df8c6289b7136c0c04ad39a7206445a84ad187ca10ba10bc8db11de085c46644d189a212f42844acf897a28da18cc2f705be36fa030c0610631250e4a180548f4306343d04acb95962c4c58c83cb163d2b2e56583e3079a2e42565cb77079e2dba548c463152123ae477842311d5296e2148a5a80b31d9401480589593010401f8c9e936f161c4db471d8e3a0d6a516c66109b228b41664ac798be0f2c621429b853a0a6c1874ac3815e0ff255fc19b01f2098c12144338bfe03c422984328dcb1a543728232957b3e3c2384ab9875211d2515c26f184d08c62f28a2a83f32a943d48830826707e40998230955f118c31c4781955e1ed2198c58d084e115c7c040ad866202b43c0834f0696361a373c58f20bd178637385e092ef1b9c4bb4ab79062096c3fa4ab59cda3e7a557caaf0f551ea63d487ab04a6204a44fc24f04a2227a559cd151a3a0ccc68b498593ca26123d4c24d04b21ea2558c15909112a7654e883095372a6c41649f38cf627ca03ec6750b66108c03e4aaf838a1e92556c2c509e92aae411882106e620924dbc0af076d1fc66c98db705be2e32108c211136e20ba108c211043a085c3f842118422201244dc5b5042e226a550c8091542204224bc66f092d2aa62c7859110a52a96552825704b21e9a552c7b904aa201a550c1c50fb12a7e3eb8803038a1fd23a8c65b0ca61d4254ec7ef038a218254aca950fcd2a6e1bd8822952b20a40e28856951b2a3442f4a1f82b2287a548c3b907f92a366fd882e951702941fc4a87858e013a2a9c0130aa528fe32d8653147d27be16e900a933b19a43338661041a05444f7899c950b093c4a7462788be189a4f7c6690cce029c4f742858cee0a1253fc4d905a929e66af85551ab929de19a8c46935314a474c489b8cee26a23a5c4cb0e952216442889a93cb279417982ff16a927966a482f516c526166b18d4705ee2d7a4aac51b03490ebe1d789e5170d0b3626c82cc9137261444d825312a9224e124825504ae224a490cdbb09b20c3a48ac42112fd0e562d28394912316cc48a488591222214125892091230954124889094eb09141384a6f8a320c92536c06500c60542533c7c906ea1f1a532c013002a0252530c0ab046a076252ec04705a1296e21088fe94af15041c24a5583be0832529c429142d1b6e17b8b0683eb1b6c0fa493788b6113c49b4a4f8ca619847ee42b986ee0ae4244871d1e5903260448377019129360aa82550509283e22b8a0e93d708744f54a4986ea1c42523c3a5082d290e09b828e942f19b40ab8a16948303bc1278e8a947f167431c4a3d9dc6178250bc25b142d28e67368e3a942f117c2c78a17090928de268850690ab356442a8d4a946731841df8c46945f34ec692834d178d28ae51584a8945b105c20980d905a128ae150829d0825180e1508587095103ce30180f30865191e2bd85aa8bcb0e9475245e18bca191c2f04a278c6e16a2512c3a51c75288e0ac867b08b63b0c10d8fb2943719bc50d4a21812a054250fc1570f5527ce0ac825513e5286e22d8482943316442c788fc942f1cec39c87730ed2177c3248eb4942b0d3c5ed4719933626542c88930886b26d42c8893a86bb10d438c8710819303241ae4a138b262012314c66d0c521792508c58f0b1a231a313cf690c4d0d7615c85b906b9283e12b87589417) (q (ReplayFast.packedGroup 6 0x1cc0c181bd0aba13420c3c1870585126628e843b064d0b0e1a68e9519ee00f463c833b19da135c0c182c3070d0c6e1af8be8830f0c6c74a834d007a31e40268ceb067633b41a78cf519ee126426b8c1b03020e1c21b818719e10e1e5f98ea306450c6e74a834d007a31e4024833b19da33dc26b81c905860c8c193849d0a3a2f5c490831a85870d3474a833b19da0d3c67a834719de126460d843719e20e141af8ceb030f33cc1e18493168905861b18384807b3a541a68499183600ac1a38cef069e33d419d8ced02c200f403683630e120c940508437094632f44cb8cf114ba017414c8ceb00861c9a01ec34d1d2a05a41c3803d197a0cec676834f19ea14845f9843b072e38ac7f581a7048100f61a683471d2a33bc19d8ced070e0d841a9803d19d6010c267829502c2126460d802b19ee0724535834f19ea01740c3855f02e21b3438386930586025c4cb8403086e1cb20c3c05d069a0d1c74a8cef067633b41c3836106a600f46758043099e0a540b08499183600ac67b81c914d60d3c67a817103661b3436487070d261b0c1618097132e27842018437030e0ee42868cdf0be615fa396c57f07710e1e1a683471d2a33bc01e8ceb070e3a541a6833b19da028465e805d00860a540b08499183600ac67b834719de0724535834f19ea15740b881b30d9a1b2434986c3132e278421b818706422bdc66f8e7717ad00f60b08e95069a126460d802b19ee0d1c677834f19ea0cec6768fdb06be410465e803d003601741918437132e33c414c87278d261b340b8470980da0d8c1914703800a3fd224cc34d1d2a3a1467b439f830a3ae402281bc84ef10ac5f9400f880a132c14a85d3078215bc1cf800f001609dc3828e250e061d843a7874709321652159d02706be0acc00980151fc20b421cfc56f099612cc20285d3073e1c9c3928e170ece40e2249c02b00820ba4202872d092609dc4f287088e5b026c0158041080a0e7c4f2872c94070d7c16840118532010420280110e5a0e7a4f2c6a500a527162bd889f886e0eda158c03b0561222e0a3813b018a038a20fc41f0bc5043e0778253021d21ee55a8e4c8ebb27944d346b98faa071c41845179d36169a0b6c16d1d2a0722237c87b1126227c445416d82da2b82194c4c1199105c60d9864c82db05b47dd8ae482df00fc17b88b282db05bc1e58acd07c628a405283dd15b20eec0b6887d140505b60b783e314520f7456c83cb159a02941dd85171502187c7ea8a71096a0d340b68abb1fda29646d98e151f8505b60b783e314520f7456c83cb159a02941dd851715020d347ea8a7102e215c4149851302d905c60f48a8e82df12d4149827d050205bc52c8feb1576144c0d48a03005a1a3c02f86f50dfe1ae42378a2902e207cc0d38a8082e3144c0f2817114e23f5472241718daa05842b880990e8a1a240b8832888df07940b08037202629c42b88745099a39fc56e416f947611bc566816f069a0ccc1a48a031576326c56c46c7805e2712237c0a508de0d34199834914062aec56c843707d23f6425383b688df11bc3ae8a0288df02947ea8a7108de1b1c56c822f07d22a3e28b8a808ebb12d40f28a8f0eae1d7470f86fd03663874156416f9f6e29c42b884b503ca02740b782ad0d1e280c0d98e1d1c3e1d5c547416f8a2a12d414981e502c21bd437c8e1f0e8a39645478a0300ba19340b7802d0d112a3e28a8e81035a2a0253ec4a5093e142a23cc4791ea529a61358f4e94a31aec402415d82ba356250ec4010a4a0ff205cc48f017128463058e88851b09ac14649f7893612942d6413384a204ca333c65b0cce194c2788d3493bb2844465493393ba30145f1833f17f110d64998a1308690d161a2834317c127764ee8341069a376a4eecdaf068e364a45dc8bb06820d346ec48bb9b560d1c6c7433d867e0cf23bece4b068e0cfc5ed475f8946127428346d19c76234232ac4f50d82082a18dc5c104110a5e77285628393079413e8281052e29446da81c913ee3edc53489dd031206b453e822f117507260f2831b052e29445518db50c9a1b2436886c30d9a1a8c03b81e513c22a3c32a8a930ebe0d1c54b835f13ba403401f805503920b5c723475f852e29445518db50c9a1b34356900100ee403403d4655852e29445518db50c9a1b343568077201a40ca18dc18913b90a5e140827d1fd62a4c55181a913ee0cec28981a714fa0c6c534900d052e40cc55386af0ebe3a0218dc27d04fe07847e6901315322a9c3be8a1c852f0a0413e8feb15262a8c0d489f70676400414b81e502c22774806803f20661a9c71386890636027404c842b1532195450e44f3899a13ca6dac1e50366294219ec2a30f0e0d0419e8c00946728cc6338da3079a377a519ca3307b20f0c6cd4db38a2a14ca452c8a508be26926bdcf71054d327e01d8c9e829f058c02e8688816f02dc0a780569a0f3dcc3b24c1d880a3efa109c213184a0f2c60e421387c60f3468341f5806a021a0bac175032d04ce10981cf0c02163c09981f48dbb1a1c2b141338dba1b8409945a388be055c7c0459b8b46166c2544d77850215243354d5984d23d3a690c0d11e0104a607d815b02510a163128f3705090c7630684a9063a111268ec0ff0c2a090268bc7571cc9184607f8f2a8c1b183430884a89a2b15041b545c389a6170c2544cd38cfe) (ReplayFast.packedGroup 6 0x15a6282856888a7114c3384ad5845216a24c8c54b14dd09b61368e88931f1f4c21187cc862f109c18b4691805e1a423c6c02f01361a4634882aa8d7f26444ac8995131e025c4a443af98161e3456a8af685c30ebc17086bf05da0b6c5bc4cf18ba23c22645c25711592a8e00c860f0c262fb2170c6bf16d20b845b646bf85d20bec17a8d748783051c09d86be877b0f5c1e08d96838b0f4c1e883bd1b3903ae07581c4909f213c55187ca952f208c54b87c6941712dc155453b9e4a050c3c140c98a760322216ca0b085a0bac6454ced8d063f72520c4591481335617b8cd499d719d42414bef8c1609947694be39d66021a426c84d17de362419d8be2866318040ac833086bb0dd41ae4cdf82be29a265ec5410ac504361278451021931e612b821d0cb90ae629d82b8988708844fd40e182b603840934c0385ea2d5a5f3c61108e119c62ff86710c491b2e11781d30d963a72449c4b70966368a331c6630666387c68b47278e4e3492237c46f11252e366e48b8d1b020cec5ed4b8d86660d345f34b458cb2193c2fb4af798d20f346f0435d889a0d72572c12307f912861028184851f193c1474019894200640b34a438d0209845218ec08e831a0c78343cb9bba367c1e58de88d3b056412687408763024c6fe4291844a170410481390521078e24d84a509f20a5a086c0ef02ae19d421183b10e761cdc39c87730dc2370c34e810d03c607ac6c1492391a23df2237c25908dd224e237889312452b860af868704463632198c24d0661253e44a896f0dca253a21fc66b087e2b7255ecabd08e91c86390837e95bf070c3ef497192e2208a56ec57f076d21a61318efe90cf21a443b813310cd2b6646a813311e12b360ab845114012b16578834d14112aee1a6833515892ad622f81571d311b4622d845511f90ffe21f83fe853b0a7416490070da128865368a208e8f1d1c1474aa790061fd40e387bc9547071c4134a99908e109c41f4a8f9efa29bc5474a97838e2112549c49d1fed2a460578e3a951f02840dd4a818af60eda18fc08d063d29e62cc859f095126661348eb28ab329e42ac899894f3363c2ab8daa94e329c43e940e582b624040724a7190be071c4174a6b91a206fa52ecf6b14ba30ac1eb8c3694bb0f641ed8d4c94b3380453c48ff884e107447f4a478cb606ea514cc4907a6310a502ca0518ce0f5c6384a0587b20f8c6f744dd89ba16fc16a447d8366145423e8009032d22ee45d8c03117628145fa49e5867e2792502c8bb067e2f7a4f2c32d1b0927863f281c1104d271623a8471132f10dc1fe49739f3a11d2395c02d1fe50586253816081d703ac39587ea92e307043f04943884e25c23bcc42312e51d1e09d81be8e57070441647279a660cfc69d471b98fa06cc6624707805a12c4266879c8e0b08bc3bc8198863f0c7c1b546e3805a017403d86a70d5e387c37f8197091a0aa2368c5bf082d1b0e2cd8b8c8a4319fc78344d1819e14d2249c5cb14090f0e0af8eba82c3067c3cc409784a2073c7c386e30e3500f61a68e95168a025c361803d069a0d1c74a8cef039229ac1a78cf5067633b40b08cf1086e1c24054830f06be0c8c1908071094e2b7c0a84161869a3a5404b8cf709a23a541a6816119f60a641c78025012e33dc01e82d7068e33bc19d8ced1fb60d7c65e82bd02c6017463c818d007e3f7c34489971e2e306a0b0c299071e0d3474a809719ee12b401e82d7068e33bc19d8ced0ade05846758fdb06be33cc65e85d3057a31e4266818d025a38a215ec6d11de105861a68e95012e061c67b4097807a0b5c1a683471d2a33bc1a78cf5067633b41828b4519e633ac02080970a4201cc0508bf30a4a0d4c2158cf1080a0af4382872b02c23a541a6834719de00f45a28cf3060a33ac19d8ced069e33d404b852100e61494678839b18363c5c67d439b8786124a04bce95069a025c65e41618ade0f041cd40979d2a0d3401e834719de0c146758b450082009416b80531d2a0d3401e82d7068e33bc5a2830519d601043838c7909ae01740b18295004a1b0c0e48a6b069e33d419d8ced0d361a7c70f86890d5205843268fc1012e01e40d8822d0206060c024804502a210f40804707804a1d1a361c03d05ae0d341a38e9519de0d3c67a833b19da1b0c1828b4519d600940208707197a1c9c63c87478312250c0b847278d861c9c396c0151cfd1c9e3618e851d2a0d3419d8ced069e33d41a38cef007a1b0c5a28707197a01740b1830519d60a54020802505ae306c029869b0d3e387c34486a90c9a025c4cb8079036210dc364852502063ae4238846d094e13d45484707860a33ac6798b450272148403980a1093214941c08cf1082a101442b87cd0a52071c0c4818f10b220a463c8cdf0d020a1c26b8d350c751b0e74a834d068e33bc09d803d067633b467b86c318f21c1c1c080a11d5a1b0418747079d2a0d341a38cef007a0cec676830f06be0e22361ce95069a1b0a364c3e7138913460c38cea807b3a541a684d118f200f4361c34719de0cec6768b45007e061c3618ceb1fb632f2361c18b02e206cc36486c308f9134601e833b069a3a54676834719de0c6c675818716890b0e1938387206d061e0128a4682c30cec1a68e9519da006c0398183197a06c4326403d9d2a0d3419d8ced068e33bc01e8c7919ee058426b81870036))) (q (ReplayFast.packedGroup 6 0x3cbe309860f1bbd3cb62788d34981306246044f2b8ce6178a78ec4b90aee169a78dc3d518d939362bb857f07f9243e487866a95232a447264dd989aa0e9a176cdd91e362dd41768b8a9e370bd417d8d90848b183c12249ad8c2a26b2527c53d0b36293a787c14505a93bfe2bf8ebe95d72bac7784ef5828a0b4a47dc01f01290c5e18b88fa9de7161c0bf46358c5e18d2777c5c50cd5335614081bb037a011466a4eeb808a0612774c91111b5394e5cb8da305ee37aa6a7c67d18b9347e2a182810d0616f43354cd580060612626c3df158d171e56383e31db111e623c85c7070d203e42987fd10a2203c099881898730c3c18883811de12ff60a3813b01d12ea63098386974f0a0426c8e529203240407146358c6a19aa53bca7718a92c4e5d38bad06662ea22e4c3e307c2367a1eac3d907b60f546d442dd85ba311458d82df18990b762e482f705ba2c522e4cb1305d630e22e2c5c90b8a0e1a2a4c5490a8e166c47b4bdb8a3a19aa2f7c5e90bde19aa554caa90ff917666a785d916ae0b645aa45d985ca0bc46a045d783221e722eacd1f0baa35c42eb8d628bab17542ec8d66967b195c334856296772cec5ed8cd516792f6e16e82df168127264e489a7173e0b9c5bf46db97fa1b6c5ed4d1f9a3e346c2e98d189dcb02841954ee18cfe2bbc31d44a189be1282766c67d0c753b2e0a1813b02552386473842311c13b1608e811502a138be1ec85fd0d221bfc0058e2e9d87056c70d4ebd86222fa26a7cd4f16b60b7c6a24ebb8b7a33d2759c6810e8d1e3e01f878e8f3b12c43ce4eaf802e39ea755c0a300411ad625486b49d43068c2914e9d8ca219842b34e9b8212188c4434e9982020542497c92f10093a3e2cd88b693bf16d44ef4e8b86ae03aa3efc7df104207043e24e7b8b020772487c60d121d2a8e13e8aa30cd524be214892e9cf309ec34384f09aa32d7c16f8d508e3b1c7434a4a138b9e284c21384571bd1277e0b5821913bd39de13f80cf02a139be6c480868b0f01240228150815f02bc2c3902a9cc300a41a08d069973130c01d8cb8941712dc787479b83d61e6a1fbc3e305823a3c50542b187ee0ac261fc4f702220542563cac71cc2318c1ee8c3e9cc30f141e38c48958f2b1c6364e5d81261af2725c06f02a1168e30082530b4536fe0da8954852309ec1488c5d0b0236fa177c55d0abe19aa0a2c14505dd37260a28dc889b3051426c4c8d828a3232510c145144110fe0a2843e95bb051456e4019828a00626bbc1451aed0ece0a283b2920305144804969828a25a2536c14514d915fe0a2857e8aef05142bb4c5d828a317227bc14509ed13c60a284f0899305142644581828a1602054c145015106de0a281b68d33051434c4643828a190a71bc1451ced33d60a28cf491ff051471b456b828a15aa04fc145013d19ae0a2866a82a305140a848fb91fe23ea724c1c11051243e0a2857f121d22de2de85f685a3051417782d0915322dc4544e4794fa169a566c4a5093e1422497c423125d26fe21089be81e303c4566493d884624f2722c30b09aa141a71ec49f0a0d1e7e25b879e9c5f1a9402b412d8ade04b23cbc4a50b551a360c582f70f2e1a320a2c1451e3538ae74280e29c53398402b4e2783124052710c4d505a908a611482709363135c28441459d0a051230dc4050c3526962cb84951d010ab6258802f05591b1e3638e4092ef056421185b312ed113e424844f108526864ba844f12f5112e4d08457089626c24d0c9a5089e2682454ce21115a113c4544e2188a2117c4d84e1d926e24ea70ac4271dc10ffe21d83fe8b73345c2b3440b8b72102a707c24d0eb11d9e36084f48e0b15c4259861f0a2a165c3b38e1f0daa1c12706c08d0122360214fc4b90be20a7a705c67f0ac537f61d184149bf712a40714df1897216b2177c04b05dd377e28184fd070d3776193851d0c7d000e76284d70005376e048802095ef119457b43a181360e826eccb971b460bc46ea404f89ae135402780209ba70bd47fe4dcd84de04ba6e4c4d7097217b471b85771b7f147c1c34a1989823ed483b4057804e015a26cc4d9143125de10e89771f65039610d89f2803300640724a79803229e20f1c01903c5058600c81608d870064361459b8032166a18ec0190639183600c860c8b8700642e1429780320a5a5c3c019170d2b6e00c8ada8b7b00642de4901803224026ddc0191e5d2bbe00c8aee97db00645f64db780323d9a230c01908c136d600c8fb09b2f00647bd4d8980323cd26c0c0191f2135fe00c8eae9ab3006477a4d1780323b923ccc0190f31190e00c864299eb006473d4bcf803235fa069c01901a512a600c8e0e81af006406b4021803200821c3c01909510cbe0508387065e2f3a679c58308720ee2646c0191c6e147c2cd4c0b86760d3464645698d0615a23c7c4b50f1d2ac615383530e41290601682a68c4f055c313445384b2114a1e9c15714810ef61e983bc88df0a0c2374aaf84ca3d0a395c3410e550cf61b8833c8ccf19a4333467b8c122aba064c421019116ee33d8ab08a8b1a1c2fc43c384460f0a1c8c5bb07210c7e2a2831e85670c041594bbb80323bba500c1571401189e33786268573108415c4a8781222a1a4ddcea3137514ae25a852a96f333e401e8bba888319bc2204af781f6056c7c5467181a22dc2206c4270819) (q (ReplayFast.packedGroup 6 0x39c7d6904b0b4a0c5c06189711ce2126c24e85ed0036154c4f645a5918626cc5fe8fad1bae039c74b8b3d1d4a3b0c05281311ff63eb475280d10aca0e04379837115e63e3c1f483ef130e39c453a849d04820c844698ab310dd063669c818d16a234ec63e84ad03521c6c203459d8b3a16941c34b5393f21f0a5a7cb531a520bfc5a74b5385e60bd45a94bc394da021a5c2cd2b1a4e0d3c5e1409580da025247acdd9070e170c5c248d78a8613b2461ce8501cd21be46188d710de1aec47a4b999aa2351a5b4cc9f1a490dd61ba8822962700cc73f495d935a11c2497c4b517320aaa26fc4f509bd23be4ae88db1182087447749158422195449788eb043e086c48a895c927b2014213893c881f0e8c2078e988c2f147c30b4b0380063dca56cc2ff16d125b60af8db692d7135477a495d9ed625b410f892488273234209493d927a2012498c36d01223c7a383c4f1070d06365a88d391a4a0bdc5178b5118fa34e45e38d25031a1c1a1cfc4d7073d17b6187831107020b522f3c02900a514d6360830a89bf14d420c44138bda179c67a85771be10e9e71d88d10826105426f853481b319540bf86c1030203641d348f1814e077a46ac3411a9520963118fd287a30f441ea478792da13ac4b5441b91e2236c12688d4868b106c4ae8930867b1e1c19e834486eb0dd44124345868a369c1a38bdc958f17d42bf8dde94ef29dc493888104b224ea53bca7712f6096c44b4a7784aa322a472c54b14fd23360a08d9e822f047c08b81508b8f00bc78640a7814e2c0a1f0c8cd15b223ba1e4c5c7158e0f841e444e989d223924f6c32513d92166589881b94ee0cec1a68c3a8f67206c3d986bb10b13a663458320913f1494253889e847327440ef8239035d2f6e1fe8401143a10dc7ab41db8156029c7b381da8a3b09ec143825d1d31146628c851d1c6e1d7a340c6811ed1265e4cb84008d1714645ed420394de1a2a0dbcd77040606da78dc19b04e12b0e0518ac298171ef440181c30fad2ae655c83fc9763147c28d85ee9307302c5d844e989de13a44c148e589d22392777c27f1ddd3b967cb8ee49c7b2a3c71e468b8d1619aa491c9231f2d3bb675f83ae9cc329bc24c866a9943067c6504e3d97e634747f54de1894a38f21e2c3c51bc138be6798e369c4f236446f824d11f9217e42f87d29bd721840e187ee90bf217c0e187ec91cf35fc0df44ed9f26365a274c4ed09d2239a650c17d070d138636084e11375324e6508c931bd6144c4644deb9bd6062c6584c939926062c6d04ca19942062c6e34d9f8272049a683c2f51c5d2a8e3418aa298830bc47304b71807e389a52ac0cf14a91c160f487048f1b0f343c6400f85ce003a2e4c3db0b91293e29f8a4e87ef00bc1fb4161893a05824f3c03713cd2dbe21b83e5093a0c9c00f849f076d000e0b48002853b0a745b84a298052341a007c4af001d25a614089688cc712d4331423384a608ca4bcc15b16dd25c64b887c68efb1df46d18bff068237521e8c3d11dd90f564bc83d5145125e66cf8da507c231023bcc77912f13bb61eb8f1a921727843e548f387fa100423283b88843108410b446f88de23ca484c90900fa242a76cc0d3041136764d6827092df36247b148f3883625ba344c6890dea0aaa46ecd9d11ba08747b588f291bb237410f89789b3b230c7b5892693cf279c626c49f02cd0f261e48c4d1b393abe00d8182854b0d041f182a51ee21caa733cb61032235a2142c66d05092e6672d852c970b15fc20b4a75834e29d25a6c91111b92c0e0558150917322e44fc88da94a325e42c7897a931740cc7aa8e6693131a0c2fb49578afa2e624a3ceaf02cd21b643688f104b2236a495cd1b03222d32450c92b1312255c4c58133128d222644488a0885b10b459340d583b203540ed49b58cda163c2ee4963894e147c2e6866a81af035c20b45239a2e148a451cadb0be23b4a0f1c67f03c6158c29e8f42911322344518133111122ae45589b50d76258a4cdc95b16060ccc585495b869a0cd45c248b593362284528895a883f16cc20f45c79db2171c7768ac6914b22d445243fb87f602a415d49bf928a109421489be99e733cc20048d388de234a7c0c47508720ff235fc6bf12592296452845708b222b223cc4790cd53dee56d8e3698f31a0c0f145e18b1e10a42f08c788c4f094c3134f758cfe18fa26dc54309b53dce2c381829c2b14041c34237846e0eca51ec6750b2228f470a4f6f8aee37da7b5c21b044220127b4c6090cd5356e32d863e85fb2d7c6b182fd1ab52b8e8048e64947f357c5e8834d1a8925fe19f83471799232625a8ae30a5d0e561ca88c8929b05a40c0800383ca000a464ca3f1a2d1d9e3b38492918b3d4c07148b991e2117c436435d918622f446288b906ba2322210c4290842253410a897e95cb11c4572846a9ecf09f40a84f5b94f218ea7a9c04b01a20b52741c09f01520ff2390c06f1c351c361968bea86ab0cfc3908e8280c30d541bf870d00c13206020803f1901350e192832a90b7350c42d4f519ea235ca6a1c33b1a853d466a58c350f3e339a7a4cd4b16ca0bdc6b74cf399e60ff22e6c4d30b993d0e53c88f69e7f2014214892c8f3b1334179879c8de7057c3794e5f89ae397a79ec1471c5a06fa79bcf8d1c613cd62e2820c8d8f0f8c36345238a460e1a55ccab908e1) (ReplayFast.packedGroup 6 0x393427a80cf070e11fc4e28523033e2c4c42e8ab88ea30e0459e88f30ea20ff420084710746258a3d9c7b31155258e2a98381061e0b5424d8cc88ea32cf41c0875111e7056c6908f2118123a0c25288f28ea310e41b283fd080211241b883bb041e11c44e2897307461d44115885d11ae222c61c8e3090bb25c442c884d191607cc42e8cb308461fb40e0882e8ea30dc42a7820f05ae2e3453b8b4d1872324a1b2c3650ea209ac77086dc86cb0d9421cc50516610d9620083fd02ba11c421c868704f6057c111896306ca1b7249ac93510092d3e28a844292ff004c00a80171c422f6c68a48d592fe2352598cfad19d9258e2ae850109f610041fe8e4d138a11c41c385230746258a55ccb8d12e1148e27d85010a45235646a8bd48d0b2e5c0c48cb08a472ae423886850a452c06668805d17c12be60168af894ff050c75649b9937206440c58b3093432dd45b5833b160125064d0845b128127465a78e7a93573d4c23f8abc933b115c3ea495f9d5a3bac0dd489d974e06fa1b4c66903fe27444ce814506d229fa44cc89d084622621b2c30f01c613641b28f5292bb257413848ab991a2012420c4231081229e455842312be229c35d89aa99c7117c22e8848930317c478547b98f5e116c3dc45bd94f216f46bb4941934211344c049379c3a24dc2268940997b2d8c0c48c8495732ae423a4cb39c921f9a470c45d12e121764fc88e0889f21742274c9d82b637ea646c4230ffd322e3de87f503821f5a42ec45b089a2172321c0bb0c8530fe710830a9387113422d89c28d1b00a4346447d831611f2118c479046108de3278236868b11941a2468184f61a02342c6091f010a463428290854b12dc15249479f6e251a4b1c51b12c530ee0188c3e983f01a46ee45e1843a178211bc65b046d28f62138a3c8baf19f47ad436d8052175a163c2c706d9302651d8be99d3e0c3c7848f0e97cf23347804bdd9afe06f2321c16903ca190a23cc65108f119ce72283108ab719cc2ad40a7814e076217dc08700ca018c2b542f985fa0be417d8b62926b108c49a4bcb97ce09c243ac1b51e3d21ce43a842310e5218635c886097933c840de496792ce0e225cdc0a3079517162e2822a970b005c5c0d02b094a40b21b6c08d06d92d3e13e81d89633067458c48918b6a2242591cdeb0fa92b5e3df87c102661f523dbcea30f6d0b3e591808f01260b3a4dccb9b031232ca3dbcad717d2126c4dc45c38b861cca3d9c7b308461eda59bc1451c412a2e545840090cf048451d48639e3e004c73f481f90ce21d23dbc7b710c61aec40f4acb98122b2a58acb151ace31a40f38d0a96332eec0dc49658316064459b448982ae1222456c96511592c5658a81f303d6338a58acc1f03d230ba57ec01502cd177e33a85de91f702146fd44f79cd213dc47d80c695d73c840dc4ad38f8a20e40e3882092df3a8c5f983b0924b40c44b784749233020c042815b1b1237ea43fc919124a092c43f45c58b8a0f2a442c4e115a51ea644287a90d712b5e7518be90f322c640dc4ad38f3212944dd4ab788d23732093c1430276049a4e7c549133f2eec0de497da0a6409419348ad915a09444474967811a0dba4b2c25b049e25924a9c6750cde19e44e7408d811a376a4a8c927112e093c4a8488d849222322c2c99f0f450f2e56b822a8237038c089c11b022605421e3cf850b5e16147cd43bd803a40b20e2c1c507790f164a9897d0492259a0e2c1c5078a0f741e343c5838a0f146d243bf993a38ec11543bd87960ef46d483bf1bc5032e2d781dd0196038a4cfc7d504a61f0249dc93b1102094c48d44798cb21984332847883b7076c0ee43c7878e3652495c7f906f6200a297c335069a373a00cc0cf0031106e20d852e81c324ac07048b99172159218cc99f063235f41758dac93bb164c4ee8804917332f41c2486d90da22e2559c01517ae0c9a2edc6750bb52a960178029162127b604c86c6930f05140a882d1011a0082035c14502a201ac0104945802e077a495c08501061ad236dc06b1c95187636d861d16120bcc580461d85ea0bfc5ef431b87ba187418d42d985b22c522ebc2f70bad24561af83848c2f08ec30b49118d062a8c1d948eb85b22e02221c34d0885234e57d81b315f91db659a81b316850c6e18d876c8c4f1e8c3ea86270f8101ce0398e3c880f06cc203471b92221f0a2f6caa5156e1eaa295c6591b75110e016901a8843145480d441b9cb60aa21d5cb8507560d2c1a68d3e87572f2c1a48bc8868b0eac221431b9cb614aa0c6c6f317fa039c74b834511863eb4825856506e22bcc2f6818d08423c1c756867f033a106c18d8f05134e23ba210c6c1134e1f7a20dcad31a722d4469282f71dd2091c79d841a868b1bcc5fe80e71d2e0d144618fad20962bcc2b285ed031a245478385431d5a3c9433f819d063623ac4f38f2708410d163798bfd01ce3a5c4618b4f1f5a412c57985650bda063438d8f070a863ab4792867f033a0c6c4a288eb018609c41a2431b82d207941d387331d860134468831b1b023c9c79489b68e372d3c3ef4345868a24aa2f6c18d11860c4418783810d8223442a18bfd1e4a2baa0c6c8c31f5a412c3798dd7042206345fe8e3111861bcc3ef85a5969e394469c418d91863eb46eb86f32096084446182d70a9e063446189b30aca0e045fe8e310de6))))) (q (q (q (ReplayFast.packedGroup 6 0xe6453d81ae888f228c0c640f58a8219fc515826f0c8218fc6e684b9179e307c26a8ecb06dd013e0a180f5009d10762cc829688332b6c5794415883210543288659088a2b720e2c3bb1d7e07121dec49f09360ef4815412d853204b2205c46f13f2253a201c9bf1b023c821dacf7d17890d6e51c8492862730fc18842b997c20bd4585426d860a410212fcb871d99066628a8198844b2aec50689fc81db03b46f94043899e010a0f1c6531ab503c61358eb281db1ecc50a8da28193157447f8f6e8113032404487d2819303b43e5867501921f342b283711f5a03447c787cf03c61ef41128f4102be091c784847f016203c43d1422586e21f0c23f87a304aa11445a940ed81da078e10786f310de1f0a076c7bd084e19d42b2837115e616440768ae10f7e16d42ef87770e7e122467587a3089209b44ce40ed8aca0dc47d687c30e3616ec50782470492095439b87d50f821e8c38b867f09921a5c61387c70a821eec3e787110f91022606487cd0aca0dc43418c790ac63c1c29b85410a7a1eec3e486c301121f2c0f1899d0faa19c41ab82b70f86056424b40c981921f4c201856506e2263c07687d50cfe2bd42b18f070f8615043dd85bb0f921cdc38b835b0f8e0c4c18a87cf08ce1e8c22e89eb0f7903b606487d30c32097c36e887e8193100c2b2837115e61a0c2b18f070a821eec3e481e30faa03b433780c90f8a293c3e387cb0da21074241873b0e6e1cbc38b835b14920c4c3e78447071e0ed42058c910f7d03262a087c901920ae43df8159044a1f0a076c1e30f461a0c2b185410f923c1c3dd856506e22bcc3ea81570cde1a5415c871d0e721f141898dc3149e1f1c3e58475062a10743e784451da203b4313858506761ca2112c2250de5097e2a187bb04f2194c29b87d50aca1d3412f87a310ba21523a6c40306e21cfc4c78a1b0f8d097e3e985b30cda1d3430087c104be21fe3e189770f7921563e987c310aa21be10e87bc90bb3d041ab8ae10f7a1f4c12e8ad690ab15941b8827384e61bbc39f86948f670d2c1a48bfe8f2f13541828a028f0f17cc2af850c8e431504669470b8dae416a33dce0305ea0b6c5be45878b0e1282324c70b115d18ee65e819103162c9231cc9c716c9185e7608d1d08e118466ae8d4519061a345ad458997f6379c6f28b93030e36e229ac5810c2e19aa299c8ad127505d60828be0808706cc02181748a5f37846fb45239592083228ec6530cb618ea26cc6490bb90efe07485f1077e34d2230c4b514510b4e26c82d2887336fc2e2436590fe0d9412a888c881f00fc10643f9933626821f4c515050d0efe24d879687530b3c4b743a5a07e02d21d1c1eb1ae10da65d181f316390a861508c4686cb2a1444a431f85be312a177c6571ed90a860f98dae850f12cc2998e5b1c8108d60148fa90bcd08362f38029200505ee297833b1b09040642d885481fb17c471740bd89d21e1a04ac65f0c7501be04a806f0cfe19ec1b28439077218ec31c83e9017a03f480980df02460efc11582010c6a3a140fe830f05360da400d814503ae040207ec36500de19fc04a80dd087208ac7428534812b337c037c365018a01bc56180c3202603f404a8271046a15ac5dd8e0d01be03745e18e85061e3eb40a28eab00da030c738849b05aa2af40568970812b0d940379013158603f4343828701ba088c0ee8a6113a2252c2a080950aca2cdc185406f86ca10e40bd820d0aca13ec280806f05420c2a106c36501fa05ec1c082ef151610e41fc80c501be03741158e8504190bbe1f4812312ba02845e5417b81fa0d9434380950aca159c71984fb0a02118468b80a5074a0ea406180dd06160b5400d80470a3902561b28e8506ca037407e828704f603140618bc3044602f41c083710d0e10e42a783bb061e2bcc36e88d109b202541fc817b0746103c45480ad04ba26e4437417b861e0a1c13d82d5003605140238a6f015a147407f82ee812b09ec1b2830f0d0e2bcc26c8f071f5a037407e8287018a030c5e1822307020dc421c854f07760fa423889ab012a18440bd82ef90de1c8418788d105ae324a0bdc7b3171903f61b280fd1d0a0c42037c30b017a031406f822b09f63a7429183cb0ca61b040bd8d59133e36040378968854308ac74e87950796162436082bd02f60e1c18f8d80812b10f42b581451c1a025207ec3650186037406f80c5017a0a847a09013087208ac10082ef08e20fe4736905509ea0b2c182802115e603f4035824285df38fc177830f13ce03fc03590528e43229c49a42a19e82222c1fc8365017a031406f80dd087208ac106830509ea2172106c27f061e083429a87670596194c150899f0e420082445c36507d203747a083bf10bb10e41158e85041914d61068f070ecd0ee65778af286cb0d94445885d0cfe0ff42b285670bf213ec280853d0a6a180c1dc85c4911714142b0485d90ba0ee411584f50b962ab465689ab080121761b285651cfe222c4bf830a8a47159428084fb1d3a159c2fc853d0c0614d41e543b98d0e0d942b28e3309f6057c462830a841b3eb461c820c86cb0ff4291867f0cf60d9421c885d0aba0c141158a3b1c9a13d41dc80171cfd217621c83fd17de39b433f8fad1e0e08ac1e589af18711d466a68ce103d630aa291c365080211241b8820f08721d4427d85010aba157c182822b1476) (q (ReplayFast.packedGroup 6 0x712006c54f163e31c40308baf004a00346378565095a061c62881cb18920acc62b833b1315072e1a6836c801b31c40308baf163e035c624834d096a003410481c5916606e60048a28801b035c2a78c7100c22ebc58f80251892045460c8189031e304461484d7034e30dc1048061175e31c41a684b5163e00942a783bf083628a437a86ff0df2125400686d50d5e1b4c72c80010a62096c129825903a6072c10981b103fa060208ac34d096a2b8a06bc03b1cfd01866388b1f0a9e035c62b81150372384c62d832d03ba314417280610389077608a85bb037331c406b8c570a262c7c2a78c49005212d419982090835045606b8c5718e22c7c637811518920ccc1b6411598e231bc2568b1f0322159406b8c570a9e130c71a81a905ae0c046348c1918a2402c3a787531c4a396460e8e6518c60cdc5688c6c81af00cc6388b1f0a9e01a40dc8c6f0aca064425681a9010e06b460c8c370a2a035c2618e351e320acc16b838118a20c8c80584650ea6209463640d798e206e42b281a9183214540b1803300d2021c63784ad163e06447d6854f146a3124149802905ee0db41a48c6d022a047406b8c5113de0774265874f0eaa0d4c3a28e250dfa0c8c7df82ab086e0e4c63140d780d20d7c0a28323070a2fdc21b84a301ae395a0dcc06918e22c7c2a78a35097a0bbc62481b918b6157c20a84d5060a0d7c28582030bd6063220ac03305de01a46388c49163e153c04381a91832145425a802918a20b7c20d834918da04746fd42ef80d200cc64e8ccc84130bd463441dd896206448178e2313dd06e625a833f037200a420d8515038b06a460c41b985e22c7a024c33b1b8101160b481e50aa601140248ec4828f051c1048eea82cb05947fc413796422cbc28a82f3119102462a382ee811f40740634047881200c409b8e7101ba037c24d81b91876011c321901d1ab1011e09b80470446089c20480df01ba06e461d85d1035200c407581bb177619845cd4047835a04dc06e80310812037c53681a90ba23c5c7428e951ce2126c24e849f037216bc61d8eeb1cde102461d8143047a29b400e8091008e023c43e854d061e1904192838d1bfe105417181c512b2265449682510c2106e6204813701be00c406e80c3178504de2e881a9035a00c414581b90146279c664849f03ba04dc121865b09da03aa09bc1b90062028c0d681a913ce332424f81dd0a56033c2048137178514ae01880831f36190c29541b9806239fc78b84c7035a0a2c78b85d103523a5c5fe823d01d629c40dc81bd0baa190c28e87a88ba3105c7428565081200c406e80df14da174408880c31b1202ec0a88145085e02341878384882f3a540c642fb881200c417d44098c7a19c478b81490cca0a0413d869702da105c2048a9508462a32204c40914951a5e05289bc8c7b3edc3388f170cbe195c140827b035a18f454e8a9f0d2e116c7f1469795da29cc0f48a828ce319a432b8e850ac519be13e82810fb501fe016807e817f056c05f465382b63b5447d8be68257056c74f812a878f03340ad891910d106860d08e0704c60f1a0d0c15b018206846db43c781f20f1c11e43cf9b3636bc1e78c4682eb05d4623463f91aa28fa23bce9508ed0806328820113a1092e7af877484932544125888f04922202125c24b04aa246a313c83b084620da1dac281076a0b3c2bf83a68c0f0f8c50545df84da3a8c78f45bb8606327a23bc18d0a19118602082df1ffd0db6014836c84272d2c1098e9519f60bd4685421388ee344c1098e851a222d2c014836d007a0d241998bc11a1e326c68042139696344c1098ce9035a2f0401e81a71d2a330c67d805d08c1084e2dd80331cfe344410984779d2a33ea109cd130b762d2c0198247184a009c66481a9093a0db40c8855506920ccc6878d0100d23f644be8a7b010e084c2328477023a389c7a788f88b7730945a58d13178200f40828e9519f612d43b286ff0d5e00022d0c307193d161621b8bf2892f12d419f82f108350db617b8555095a0db4248841a8927124c5d0893916ed124e24982f505ee37b2249cdad05fe3692244c48904b6096445f448990ca095c435448392ca22c2237c6510d0e0f2a228c60104a62ad21dfc2a90eca2be2105c20b0d8221ea1b7c30f06be0c42177c6071e61025632081131c0a025207ac51d1c1502fe04188fa809f114404180851d2a03d4137846f0972013c090811903c60bbc3af850d0a0e135405f836f07de11dc3398a7b12cd0dbe228804f023203d4042846f01060bbc29740bf817e14ba177c5a109520efa027c451010a11bc041804f0be21ad2027c26f01ea3a54228808508de0bbc25c80830ebe143451b85071dba0abc26a8ec90ce60e240278a870256008409d836f14f618241a2852e85df219c177446f84de114404286410242020c64e44678c0e0692228c26f1d0a2f9a157c6310c5615dc38340f584de19fc07a8aef0c7e11a4217867f04de03d4577863f08d23b4c28084fb0a0a057415783870afa39fc009818d0b8a401478f80c91ec10abe13780f515de3b4c33f863f08d214147b240f59d0a114415780f488a32c4c55b40f584de06344518a7d1bee03d41378385088f1e5476940f59d0a09bc25e80f51992049a1cccb750312326207ac26f1d0a150407a8469055e111c25e867f1456142c5eb84d506de) (ReplayFast.packedGroup 6 0xede580805f0b0a361a1cec0890fa10e4e6a582f51ea10dbe7518bf686cb0d7c5fb43438846121219bc041099e062482d432f869a0ad2196c38500de0e22084c32d02120414600432d97aa041c6b5431f99ce04145df431b8aaa262a18cc8a908150bbe2b88e7c85bb2e2c6c8840f19550b6625984b71a950b265ec81051a890b1e1ea85c907a20f7c6f442b58c3e12cc4d2422f845e1254143429992e238c454b426184c20bc418f426185b22c5a117c4b30b2e3b5c34741ed804a1a943578053001239aa0ccc02500f505ee2ab849682730bd4617412b8ce612f4188412585920c3a090c2610895038e3ae831903e60b72058c27f0b961a62057c64509b1023e26b879880eb187c430405b96de0f9415a8015002e227a01ac06d011a0c92013c02706760ccc74a8bdf006a011c6224035804e0ccc19d8bdf0652009c199833b17be06b46a480351a5207b46d68d291b42131c763403596e600cc7dc8d490352333c6d6805b19ee368401a8d99015e04c464b81f7007e062403a81b31c2205ca02dc1f3013215c43654035813607cc77b8788804f009c5f5834f1b9605ec7c4802717d600d46e0817b069e372c5c18c53193e2b441808dc51b8e0e6c6d840279582009c6c284b5008e314c6e380330352335c28a804917063a7c2fe86f51c3e023c09c84a9019e016c0cb81b103663bcc651408f9b0a314c25a8dc7170617f437a8e1f05ea06a466b851500663c040718087035a057c02d8d570332065c116822f03660d9467f8ca31c9e0c3a024c04701cd009e013804718a5009e21780b1004e01240d6812a80933f5c1f281251ba2371c6e282991aad009e2178dc7004e3f5c1f282ef1ba1009e01a8dc11706327c6e38027060236c421783bb1b9601240478dd107d6371404d8405016a113481e839c811f372c2c581ad1aae19040f98e9a8093372c08482c6806b27941b880490686372c01a831b18a500d601a83f30242023a18dc3710092371c19689e50686372c7eb8dd115a20bbe6e28299058f06b46ab4299813607cc3c4876b1d221e2c5c1404980920d1c386404980922fd20b2c29902c90aa625889ee84eb19942c3426188aa270a100c6610401097e1c0856884b3098450842378cbe08da0bfc185094a126c5ee817e847312d420d40ab815608e20d5c013058d04de1a4831a822b12e420940b394f22dea01cc04f0cfe22e2006ce9503561b7429f854102be04dc0718f5300722b8426d8fad0d0e3c1c1ab8f4104f6153c5f48a6904ba05740598649035a069c12c87f7001a0eec08a8fb909820054450820307f22ed40c8817a84b3269c16e825f07760f6c2d48492826f00e457081ab0dba136c2a086871e0e0d5c7a086f302be09ec2a781ad1d2a00dc78b81a702ba13dc1dd806f059a096412f81158c92120c09b8bb5031200940c88c75022a325a09bc137160e234c58485d3121904de13a818b164e0d3409b427596e62d3c5a0425f8c3a272459d8515088610b40c5818916e5096601c81ab0dba15040af8ae11e820d5c3798f171d2a05743438f0704f600dc27b806f059a02ce12e8a6904b2296c4d340398d0e13140d586dd0a8215947d686f302be02cc7528f0900720fbc0378384816706ac36e86871e0e057c2a0827b1e1200dc27b400d8b520aa44448719016600320d5c15d0de62b841ab805915ea3d0412e82ef04be06ac13d815f01a229b467841ab95c23d0434386f306ae016457a825d02ba0bbc12f81ab066e01dc2718247041e201c13a85370ace0dc43ff880500fa055c3d34275900a22441978274866f150c72f895e84eb247c44182750c0203bc220432f900a19b419788bd1226240c21189de865f201433688910e921dbc45585e285df2014271820f0d0e09ec2c58f1515aa3c742f285371122201c33685dd0ede1d243f942ab8e1e177212fce950556016412f87f90fee0d5c02c880508522e3212fc2ab04be15741ab80590d0e09ec25e81671ce2142c5598e7908760ffc3fc84bd02ce39c4285801709a610fc1e48f3f01d90aae12f815d15ea0d5c02c86f302be1404183806f08ea1fe4076893d1ce23c2202ccaf51e820d5c3438ae102be09ec12f855d1e3a12f40b38e71128e3a540d3801704ba05741cf82ab00b2203c1778aca80b3164c40f821300b202cc46781cf11b10bbe7848efe8557097c2ae86f3097a059c00b8e950d0e39c41ab827b1e3a057c0378f090a1633cc73c42a9932a264c4a4825d0266256212fc6871c66057c12f850102ce39c474a80131e120c4a01cc03907da3c4212fc6870ace14fc1ab8f5c84b30f844604209891223a4465825510ed07761dd8eec83a73a546248c7100b231bc0e98baf03962c7a0e9cb1f18e20164637855503ba074c74a8c49096a003451a836d03220cfc199834918b6315c636820905561a3437b8c111c2e402c47688f918a20dbc4cb832f0d81016625e805919922eba02cc00d163e01640c78c290312304443181b1097a3b742f984d7136207740e98e95189231c425a8a35069a0aa451486e30dfe017c60c86af18ae069c76781b5000230dc12f8e4d1c6e040c085860d08e631b202ccb1f03ba3a546248c71096a2c4c5d7834d00b108261dd83af01533f6421b84a70e120edc24080a883bb31a474a8c4905ea2c7a0e9ce95189200a458f41c5897a26c2030c2f70962))) (q (ReplayFast.packedGroup 6 0xfda084c2f507b2002a083cb131d2a03b46f780b78c6e065204ece7f00261dfc78f80050022008c74a8e85097a21d4650809d016e002e08380530012002c1d28078820f1a8434f8e390d521c7c05a40b785ae272c17683e10f0e0ed204ec0b7140901ce78f80010d5e1bfc720807305ae0bd477385f11bdd01ce0d886e3054e1bc466d8a05146615ec6504005802239fc011801500262c4c74a8e85097a2c746238bad00e6303c3bf8f1f013a328400280010d5e1bfc63382f50aea0a9c0e980b78af628ca04ece7f00263a140398c0f1e3e06c45898bad1d2a311c58e80110046005460b805d1d46319c17a80790dc61a9c40d8e1f064a14440cb4073816e3a1403981d3163a00fc5898bad1d2a311c73f8023002e12f40d7818907da319c04e834b045902de7428b1d007e2c4c5d68e951cfe008c00a8013097a062404e8005988e0d2c0028c6a80e73a1474a8c47096e162c58e803f18ce28140c48dd280bf12f42f8810880233a140088b13175a01cc61a810b18d63a5458e8e7f0046005400984bd016e305c002805f181e00fc0c4809d988e319c17a805511661a9425b86ff03a60a9c2f883bb0c8e28ca02fc4bd1d0a3a5473f8013002a004458e8b13175a01cc61a810b18d602dc60b8005188e28c40818e2d0efe41142508f1f10ea07dc6118ca10ada017c6278c6705ea041c09a8c611466027452086f50daa075412781d0826b135c716857b0afe160c0e985f3124207a473a88aa820f388415e894b075a11b202fce85002202dc60b84bd1cfe004c3bf8f1f194221d482280730a76308c2508e95002a2c745898bad186a042c6358005188e040c01182b700820b7c08380a118aa017c0cc8a290d4e12dc0b281d30af63182083c3b117e60f242994005988e28c440d83410142126462c835306c23f6c71b8c4f000a303c78f8edd1cba3b9a002c2df03120afc0028460816f2c4c0398193035d01ce5898e8500222eb474a8c47163a28c40818e7f002a004c0d38c1700e6319c17a86e310360d041a58c5918d61e5c24c8c4f016e303c82284a11e3e0b0c7518991087a398431a828914e902de0c48337026a1182039c1b103663c7c607405994fe29d2008ce7f0046004c5898e951d0a016400881cd00e6162c08380b7034e05d45858b7503d602643cf86c713960bb43cb895a82eb07ac04c878b0e2638e40fb86fb0efe15d41df8cd1160209b205bc393016d041e0f5810502ea0ae41f540739626041c03982d882133c2c333875f055d01ce73f80130be23a140118a3b00b2004458980b7021207340818e95097a06bc039877f10ea3c7c76e8ee7194214ec0cf854f05ae15ec2bb82af146638ec343855f03f2357c31f83131562352a05bcefd16c901ce0e680b7020a321c6a58639007e0f6411a8073020102de04c8bd517c20ae45db81e707b200fc0c480b6820f00440e68e8514762c4c0d38107180a065413586370c6618b46008f2d1e423ab44704107834e12f400881cd00b23a1451d8e7f004600540098b131d2a041c1168ba31b5e337417a83db09ae128478f81b11d461b8c499884d04060c942af8518845b069c7428a3b1cfe004c2f8819504d618dc319862d04563cb47908ead1e3e1d9c65a8b9d0312263a0cac5f1034e12f47428a3b1d2a169c4c08a930af629f40b1830b032a00342e24195874e13820b1c55f0aba3c72008c0591cfe008c5898e95097a06541168213169233e45df831f0be20bd41ec8107034e34346608637144e058c02e85a707ce15b453e8d050136004467e83051a060d046bd872a845b01647428a3b1cfe008c00b801316263a5425e8b8104020e640d38237045a0fb41ed8ba287db41dc132829e87b736bc65d8cdd07b200fc0c4840f00a6122c385869a8733042415282d99ae6041460242a5840215f414f86310c5619ac68b8f2c832b016473f801700262c4c74a8e85032a091c0828175063e2c2c15c857517021bfc5db86a5007e062402b419580b239fc00b801316263a540ca83db063e2d946a5863905b22e042078c86832b016473f802300262c4c74a81a7032a08361ed8b4919f22efc66082f5096e0174152820d04da340c02085df19f906560d380591d0a28ec73f801700262c4c74a8237170208041cc8b7516162d0c59a876d032a08b616b89cb05da1e1c573866a832b017430382a50dc61bd45c5895b1c3e38943cb819516fe08b430d8e6d171d0e6673f8013002e2e040d383db00462c4c74a83bf0732017416e43bf97c20ae45db8575007e062471442dd87b60e64136805105720b745db439999a231dc17a82dd896e103a136c3db00a20bd425b826d0a45014664c8399007e06cc028869b1c3e1b5c0cb849120b509b61ed82f5096e0a94514840f05ba0cd43cb8ca480b33a1451d8e7f002e004c5898e95097a2e5c6d18bff020a041c6b28de7034e336c02e80591a1208dc5c08cb10d0a00fc1df8def140a224c6208ffd1baa0b5c4e5826d09aa24821dfc637053d01665898bff020a35940d38cdb00ba058c5cb84bd020e379c0818e7f0046004c74a8e8509c6083c0e683bf1bde18dc2f885a7130215e41f680591d3e29d21f6c8070c5220121dfc09917fe368c44983e303d60efc62089ed1b7a37543cb8b8c87d70f8c25b902287c30b5c28484d513950f263408248877f0a4c02082df0d11) (q (ReplayFast.packedGroup 6 0x40cc63a8ca3034e18ec197810b03d226e463d8397014600d42b5413980a204e40c88189027a303478b848307ae32ba09ec3d9195d04e60288139027a2c6c1ec8b94827b3c5c24183d7172904e6028818b02722c3478b848307ae2cba09cc3d9165d001e0288007027205240c5813d15f60f8c0198fb90905052609c8051000e2c240198fb90906011c1f18b1a827301440038bb5032206240198fb90906011c1f18c0c80a301440c881891d2a325a028c05103163a5459340519d2a2dca003c13900a218ec003813d1612011c58d413d83162bec0238b0c80a301440c581ad15f501460d68b08800f04e40288007161200cc3248fb9090606a430f83e91681001e09c84b103160ab457d86f91cb206a432480071641014609c813d03162bec01981a9199219247dc8b21093a155419983490906145462f8b291372187c02880690a4a2cb209ec13916662c2401986491f72009c1a484830352332403489b90c3e07cc5a0849d151e06cc53d890708c6241209cc073176a06440c48029006606b46428cb702ce3ee40d4849d093e120c63a861f0e0a145463d817b008e32a46068287004e0d245fb8a7b13720d8c82988f10902077a09ac61f1d0214c424a84eb0b2904be1de8166825b2e6409682e905b62d52096cc031a81047e47380ea822f15047cb8930816f02dc615803b022e39fc619411789c630d42aa8b1103220e7205bc0b71621041e70f86d708f902de09c8c35096a02dc61981cb0aaa0db45d28349066606a46188c2d1826101c603804501e3332424d849d06de060a05bcc35016e0d345898ba4816f30d425a87650dfe1a943578b13174a066400485e6816b0f740e940a793c60aa204ec19b047a050c125407f94ae0e3203cc013003637ea039ce9500f20a0413e807f1fd601cc0f2818b039212c4112809d02de27a204ec1c9050209f403f8feb03ca01cc112900d031615543ce816c80ff01cc0e4807f13e227640e58a6280ff19a432b807309c6158c0f281b3099a0724258829304fa09fc140827b153e19bc55081cf00fe274c4f489db202e37d203fc07303921e840f240738392079413e8281013a01fc039807914120cd45608feb14be06cc3eb8c950fb501fe03c807f013a07244fa834d151102760f28169029a09ec14c407f94763a140e4807f005a01dc0f2827d04f6069c5628af114be12d40b886cd1c3e1ab43ab8fcb148a36ca03fca0900f3102451d4073829204f471540578a2a0f8c80d40518eb61d843ab84af0ade04b42738594802318ac3188002801733240d740059cfe3a545898013002e008c002800b16ea015c0d38b01002236bc0288cf917020b746d140519d2a002c0088daf16262dd402b8e7f0046069c002801302ea368a008ce951626002c5f080571cfe008c00881a7160201e43558e3919a2001400b801307da33e404c81950be207245ba86330c5a3cb405a805107763c7c2a18f6e80af3a54589800b039200140088e7f002e3a1425e8d4b00ae04bc04e807f00e633e40f387a6813b369c6a58daf0c820a84310888680ff2c4c0d7405780163a546a58b13039200140088e7f002e3a1425e8057054a027467c405780163a546a58b1317c22dd400280111cfe008c0098e851b5e0a840838c990efe41140fb8cf90f360bbc36c83cf0d5a0edc03c400b9626002c5858005002239fc0118013097a03c40d38b4300ba029c2f88057016e2e741a58fcb00fe1a9c2468e1f032e06c478f876c816f39fc00b83ed016d029e589800b161603c40d38b4300ba27a400280111cfe005c00a8013174612dc1f1807f1d1a256c1a08b9d171604d40f58b4917021db454780a706c62992053c7a5023e098c08b81ff014d04d60d380111cfe005409a876d151e21e41348c8a81e3002c589800500223a145b280f117460da41f181350f4e049c0a78aa718163d2c262414f82ba38c46454135800a004473f802300261dfc82281f705de2d22078cb13035e002c5b289e9000a004473f80171d0a12f40398b49013b079c5f387a680e70a9483b829f025e066c11d82591eea1e0202bc3bb079a16ac2bd8b8e801700140088e7f00463a140398057013a002c078810919622c54083c1890f7903c60398057013a002c1498005002239fc011801316263a540d380f1020e02640ba82c11962336c358803f029d041e1068d0881e337bc17a83da801700140088e7f004612f42f880f1032a09ac00540f18be200140088e7f004612f4078800b8b8a3d945eb83bb05ae002a078c5f11d0a28ec25e8e951cfe005458981af01e2017c2378ef881e3145c0f18f5907963a240788a4308cd027602b8e85147600140088e7f0046005c58984bd013a08040848def054a41dc14f83ed1b9a078c557825909921e0204ece7f002e080402b80731d0a28ec00280110046004c74a84bd096e0f8c0848cb10d0a00fc5b88ffd1baa0b5c4e583e109aa2b9c488850a80af01cc00280111cfe008c00b8b131d2a2ffc15c8bb7031200fc1ec80571a0e1a6c350848b096e1b5c71c8c0502ee02d40fb80991c122efa039c005002239fc0098b131d2a3a1426b877f208a3c7c0fb807317fe0ae45df83d907ee02643488c05091e34d435b854303ce2f540d38bc880e739fc00990450046004400281091a1212f47428e950efe01cc589877d013a06bc08385df1396) (ReplayFast.packedGroup 6 0x35f41728b76824f338c3dc40038006060a070c14509b902561dc8f74809f18cc316814c8023004413780951e2e0382008c09509820abc315863108d2013c1378e871ce23ee46648015035e049c00881e30b56143c7b2816f04ce10e2008c631094a004414b811e83c7078c2eb42af812a13047388cc91b990ab67558ed885530cac00c411b9de22272035c06b01eb09ec18787de817f106462e409584de013c07a8e87017e03ac06080bb177609bc28e8095019a365a05fc15b04de190405f8127119a046a05ac3d107aa0b1c05a8c64854f1a0c2cf841c854b085423842a1897205bc1c3429982be3c22149c3011c690836025801d0062044408c820c85130d3c00c428786020ac2140c02d096a40a213fc02713a909361e28929123a093449f427d82020062041c15b1232020c0428145022237ea13dc9a70cf609ec17482e716e509ee56c8d7884ef3c0c780426d9bf20c3a12cc4e3000d093e0568018849728bc00c4249869a00620e9c14d0c12074a11ec703205d02a643888df04e623f2039c073015108be03982a480bf01cc02f416380e6058a116c07305a5032603980c8844b01cc29a411b80e6046a07ec07301f9044e0398112844301cc47a421580e63b12035c07300d508360398986840701cc581420180e623c20ffc07312d50456039811483cb01cc28c41e380e62ec20eac0730d15074e0398e9883a301cc56341cf80e63dea0e6c07307f5072e0398634839301cc78e41b580e6243a0ccc0730bdd065e0398eba832b01cc168414580e605120bdc073144105e60398adc82ef01cc1d9417580e615fa0b7c0730aed05b60398e1a82d301cc278416580e61a620a8c0731c6d053e039856a813f01cc04f414d80e619aa0a4c07302a104f6039867f0c1213c209cc5650d0614147198aab0aca2e44341850510421e5409c84170fba1f0c113894d101205ac74a8ca705ea323a09ccb910d061f743e18795082e089c4a6880902d62caa090c073036a3722087c45f02ae1a5470c810e816b0f7c05a410b80e61b6c0d2410981b6084c0f98c1b161e0bdc61040db83ce07a40e940bd817a13a446d4029802a00a2062cdb50a3900e66fe896e8053007c58c40198052006454b815f1b1a1944085828d1e7204e440b88490ff204cc4068f2713ce0f0a014c019152e04e408582231e722bd440687f9109204cc40b4019801a0314014810b029e04e43e380c5005220cc00c820f0072212441184ef021100e60858ea3033620cc7b0803906e2092448b8822803300643e340c58f8e19fc09c85cf01b608844248121018a210454c8f7710861b9c3fc4121827200642e7822a81b704e42e780190456194433f897b0272173c09084290ef2250c4198f7701b63de44ba892706ea11fc5288f7f112d048633f897b024204e409e8897142e249a09ec10b0a863e4c067815b120104861078018818b19fc327810b0442212462187af157e205c1988e0f107e1124227834501f6235c0428eda803304f409c85cf0216006442080c5153100660858543027a3e4c09c882304422d440c48c7d024219fc42489fb003104f609c8823044205640858543101a04f45a88191031234e444d8c7d0efe0e7c066819b01d2056c124413d8272042c2148841106600a45fe86511c62234439940c59522235c06280e68243042c2a181390b9e158c0148ee7106610a4255401980321eba014c0730216150c09c85cf0ac617e428084fb060e00a40b0818d070e16042e24029821617e41c085430ac60c1c18284fb0a020b5c2a78121029a052409e8d3b16a2349401482390a22144c4d18d2e827b04f409c414d8a8613d426f895f033e11e20a4c84102710486039810b0a86158c27d85010bf204e42e781210aee0e1c0cf895f040a1a640b1412180e6042c2fc85430ac60c1c1c0832d09f6140409c85cf107e109c11582050cd60ee4306843508d604846f4413d8b9e237209cc7c7029204e4423813d152e13e427f810b0a86208c0a6895f101a064c0cf819b042a347c40b860d049a210c79186e10dd219720a6c10b027a2a5c09c88470a0a1a0c0a6814f870a17e20a6c4ff09f21a0c2a18c5d0c1a14147518f7d12de0ed46504149909204f4423813902162a5c2a184ff09f22b6c68f8d4f033e257a09ec357108d04e642381390e82042a09cc357152d04d61d48384821725c400688450fc2070c3e341098bc21fe2082c09d03f10146645800d1815002656f8838800f0144003802d02720414004818b021219242aa834d0842069c59041098012062c02884b1020a04e4003802d0c7619242aa868f069a110c3bd86f50df61be4210849516521c943b08e59164204d429884830c463c5c7dc89b9161a005c3648b2d04ee0e8203dc00d045500260828139000e01440848ea70c762ccc03b868f069a1bfc357800909063c5c76f800080131a3c37c8e590df61d8437f86af0dea1b5c1a6802d056a05247318e8103d22c6c0e18491168e39c403d849f001216bc0fb8178821304145998139000e0144324868f0dea387c0b881a71681041609c8051000e00b40c78191031226cc09e81910312042c606802d0c7604140848cae829307cc1a6861f045d04f665b868f069a1bfc3578ff3034e31d2085c073005a00dc78b8e71196e120c24e868f069a1bfc37d86f90d5e1d8472c8ff30002)))) (q (q (ReplayFast.packedGroup 6 0x12c25e8a7d1a2e1cd2025cf5d09a62f5c73f80151626218c25e855f035e05a40d2823b009501fe0018543017e02342af807f17ae39fc25e8f5d1626005c773816909a606bc3a381e30b8901fe046838100fe0c1c196855f0a86000c0028e85162606bc0cf819b014208fc0ba83af001a093442d8018811b01fc05f80030a8a02342fc8f3b1d0a3a54149806f035e064c13b81f914ba214c428812710322aa411987b0811b17e479d80bf14fa023405f84d71eb9023673f894508dd01fe00184b9017e391c001829f013a150c79e80bf0a9e0b5c27d81c90d0e157c0028e7f1d2a3a4c589846f0b52060400980230776289423f831303f20d4c31f807f1a8a2f445ad84b5037208d203fc35506fe2f345aa81ed0e45000e03f809515de3b8428084fb05ae19fc30c854f000a3a1473f8e951626004c00b8023035e08bc001855d07020324150814d003202841dd84630a22024404684a107f2216442d892f16f2260c0f3818906b901fe4518a7d0cfe39fc25e8f5d1626005400b8d1702d23b9c26981af0c163d1c0bb814500fd05962f58aa280ff3cdc11540039cfe0054009867f097217c474e879519a63d8403f8165000625542be8a430b8904be09780131709059e01a8f4c829f00d413b414983fa001a091c0351e01044e01a897881ef056c01a8f088197108c6c18ee30685030e07d81fe818309a403540bb817633940f982128177079c1d1406b8ca600d603580bb018603040ad8e8502ce011c78b849b093a00d44cc80f70196033c26880d1098e001c18b810b8422012207bc01900d6279c01a80f7040e266478b80471d0a3a541d584c7042103de01a80c102ce126c05d815b09a235640a480f71b6d00d600c815b018202ec035804702ce127406e80cb1d2a02b46988035029d032e0918113035e2eec085406b817603040ad80f904c6076c0d080dd01963a54742804700d606ba065c0c101f20684131815b051e088c1208c4d0195076e13180f9017603040ad8bbb157e1e0c73b860f03b509b633e826c836f09d40db42af8c263a82046c6130119080e25e8edc835700740d541b7836e080a064c55f01910a9e1b882f8828f051c3e342a588b626a2149cb130ac90a1e28d851f02a103d636080f484df26c43cc426d8b3e16f2133c1510a0a1504218424b83361f7a11fc4fb1c2902360d1823e80e31a0c1c44021811a0084038836a8487150c29f85411d5e29ba038c071029108c619e8018845b0fe413f82ff1719060e252849f03063cd2112c64b0ab5083633687710c49075625c850a830306042a2822a830f12f409ac4d50a1501265a880191d2a349469d804906660d2469782671a6d012669d8bc7009234e4106824a8093075409a8d3b030e0c04692836d009228ba0eacd3b1a6601240ea8bc6826b04d41168c9f0e4d04d669d84ad095604d417b82311a4a34bc71a8225178e009418d4135826a08b65b4836d1a7504d669d82251a4a28bc19981ad035200cc697806917c604d43ef42259a7612ac71a8bc70676089469741879a76138c696830f030e08b45e3406380c60c3a118c2eb05ee34b41598d24845b34e42558e3505260b5c69681a9198a145425681ad1a3215543a587531cb2317c2968d3d0c463f5c69b42258566061c696420d8b420754699411982321fc20ffc0d11e89078e112861502ed05a60b4850a83bf20ec41e882118861eb20a3c3790f8904b63048327049d045601b80e6817f150c341874109f213fc05f812d1d1e04542e08c5d1546262428f8ead0e8628640a3412d8e82150c0a88b910a0a04b428f81359d460e12096c74109f213fc2a181510c1a3cf45c885050d06088409a40bf8e8213fc28284f90d06150c05f820f1e7a073c2f585f102a22a8c30681df12be147c5f6822102ea0b3c006812d1d0a09ba096c27103f23a5474283af025a1afa0efc227017f1d0427f86830a8604542e080bf18ba26242bc85ac822b1d0427f84f90a86257c08a8b45033e347a0eac3470031065619f801882f700a454741799a860062027c5e9009e16642cf8d7e82db060400341458376069c3a3411983c60bc447541118c5618c40a640e18702150439a4083846213542e1407f9e2a12e433f85b880cb09743df885f164604cc3e040318d062c4c2b1853d1f5a31e401885f50b3601943418b131171019618784bf04d9018e041901d00920c1401881a9006606b40438fad15e6018c0328ead04861b040b3849f03be012e00683ca8063012c018807f070203842a9808709ba018c032814f1711038603f8381060a1a0c0258119022203840a28b8901ba3c1c0bd407f80961a0c03f818d05f605e402584f9023204440ff819506ce05b20bcc683117101fe1808e131c6a0a1c24d85f5045a08342a9404b80961a0c03f8305149e158a03fcc7900961a0c03f838511720d9c27f8e13031a17c40e7815108020ff430684110549012e025901d003a2462025c6830096075427c84ff060a15747de822d029a18340bc8ea483ab012c0ea82b10702137467682a713ee348416a41d580961a0c15786830ac60e0402584dd19da0a9c4fb82d50d06075432d8ea515023a7c79442b18d06012c157cae70ac5012e0258f010aa507560ea8364852f0a5c17a82f3173d0a5e6d582ff16e908b632c85bf045909be79e8f0084cf326c07341e39b26) (q (ReplayFast.packedGroup 6 0x21c08180b707c612dc151802306be0d8c10a80d30eba0fdc2e38ce5013607846b04023820602dc0178e43085610dc1c28d6105ae02e2000c565052600ec20b80a90a9e00fc0028e951d0a39fc000801300460d343ca80090006069c02b8267030d015e000811904c2015c4eb403b807600fc16b841710c6001473f80231d2a00042a7834d0472145400181a718e61e3c59f403b8076023c461403b9722150c0d880a90a9e00fc16b8e7f004600dc01d800111860014001807b069a08e414081a703ee145437a81bb182a336409780da8153017c461403f82420a8c01f89ff024d00fe01f8129024239fc00a82a305522a3c028403f807e04a45d9812111863a145d5805f17f20f8c5828e7f002e083c15181f303d62f445de81a714c204c40ec8eb704ba098c0c483fd015100fe4618b0502522ecc01f805f17f23a145d5812103ee04d40f98bd1034e2ee40c481b302e61b1437e857517e104d60948bb30242230c7428bab00be2fe41f18b0505460f0c02f8189154e0144463806f011d04a609088c31d0a2eac02f8bf907c639fc009812f0efe2ef40fb857103d61ada093c3110011048674a8bd881730f3404d80b90b8d045601a812881170c3c00440598afa166453a401d85c60c24004c009001a00243ef8543003a023c70580bf0456033c09180090fbe0074047856506e23eb45798f07017e08ac107886d000e077c0fe80591e7622d421388350116064c18c8f330c4d022e2a18f930f6e3ab427a808b080501660d38058811f02fc53e80031eba12f40d3808e803b007446180070f8900763ef8009017e045400f801d01ce360405288ef074e048208ac7df001202fc4618115042e012431388d1024d0456004811511ad049e7d68732801304d40048820823f066c5238abe80131f141ab8009024e3ce457a811e824f049c00489990f5a0a3441e8f39102a37fc35d87f6826b0a0c569412784462b4a090c9bf0091047e405883b0fee2054099883c822f09c40fc80b6816b02d4427407f86420c8c24e8afc80eb0b5c48a827a80bb17cc2f5828703a101562aa84ad020e1d3c65c84f2808700d411440419d2a0006020804300ba000405f88c31ec2151403f805f00de3a140d6802584ee11d4118400180ba04ac02e8d910086000402084d50a0600944918f7d1d46152c0cf8121034e065c1488d9300ea3512012c041000201547108e8516da0104073802505322a9a02ac05d00020b2c026805480bb0004021804109aa12f428480bf0a15015602181610052000402084d5137606a40bc404380822db40218d23004a0142021c001008212f426a820f031a3a2c2834001800201066c785650ab21f440c88b6c8003000402080eb1d162bd442f8f0b1646302c2c78d92808300046ba8d8b001a2db4174830b0fbd00065b680011b1e159402140019aea010408b82951cfe2c4c742805f0026008c5ec8c3d1b2600943de87910312323c097877f19de015404c86d90d261ab402e8ccb034e3b941648000804b017c6c98e85187a2c4c5ec8d9103d607cc6778d45025e069c0128cca822f348c5b6818f11860b8c18687c480ab07dc0fe879b19dd010e2ac81910fa10096647803f0a2a01740c980250312010c0b881b31aea1b343dd87b70d460b5c02a40db9c3e1b54326879b197d02ce3a880db016503b60118e7e8167084c0f98c1a816319d42ee8ee3090d017e2f880b30162017c74986370005017e05984b90be2017c11580cf1f72005c058822f1d0a3c8400984a70306000c2a1814a816302cc2f8805f0456033c7dc80131d0a3a5425c85170cfe02c4253857d02de150c0c140b19d2a12e474285f10a2e02cc02f822b0b5603b4058808281db17c425c85ab077602cc68b8e951d0a145c33f801b0c32153c7908e9f00be08ac73b815304ee3ee4011801700263324002820f09c60aec09e8609063a3ac4285859d029a3b3c1898511040a1d0c1b8892f19160064076811713e611745038908822f226443981c10f4902ce7428f210be2017c25c8edd1bc2047a02fce851e423a542f88299001a0f0c0af805f159e3784785852f0b9a1a040e6407387ce01ca00dc0b3022e0b5c7b086c100363b9c25d82e08167045c16b801b14fa02cc33085410a7e345c0ea84bb088e04d41708a2d17de09ac0a240b3822e334a00dc1170cfe159c56d84f909fe006c08b867f05ae14f409388b70166175c107844909ca091c16b84ff06ae04e468b854105c20b343ac89f906ee1794212884a828b39b41e5401b822e0b5c33f85671c66327c29e82d705c205e400d8430826b045c33f82d70ace3a7429e853f024e17dc3ca82d702d212ec0c6412794f2075208bc2d7019211dc16b80c917ae19fc0018e7f097a09ac00b8ee702d208dc2e240c98aba073c055c5a103190236153808c813b12ec1818134812b09943ba408d96b6357417f82fc80c7018c188404b8d82045a001c07f000639fc74a88631626004c00a8017009614140d7808d02c60e0403780a1124a093a046c1af0a0a3a74006822b0796023411f81a314a9023625381d70349012e73f801500262c4c03f8e95009606bc14381a502ca15742a0843105c206bc0d2800d0495012e73f8017162601fc43184bd1d2a3a140018bd714fa3d7426984d50096023411585c514aa06bc0558f63049617b42ec408d80fe) (ReplayFast.packedGroup 6 0x5c00480150b1e1f5433f801b1171005e00e803f00021f4c00b84230f9a1954108837112e227cc3e1401d8702008200bc001009200bc3e1401580021f4c2148017002a1f3200bc6550215005600087d3085216cc3e1802f2041002e00580150faa001400087d30cda163c03d820f02ae117c52980cb00121f3455687c314ce09ca00ac0010016001403d820f0fa6091c13287c101de055c4e0890b135e1f34211810d00260e54224846313d6238a009ce0b19a6138c1b8807c80170034002c00101d609ac12e80651646088c00087d30b1e1f04105898f0b4500060008e8b000a007400981a700163a145758e2d0245002e00981a71d4600740058e9515d223dc0dd81bd028604ec03481b70f6e01c4188401380020d5c002801110c2005c009800b1d2a005447b8027037a00d4790402780023a541ab80050016004443080170026009400ace85162639fc52e81af002a213c0cf8a1d04f9005e005800500022afc08f8ae91e5e0712005c01d00be00041ab80050022218474a8f1706521304034800b0026005c0d38d211109005e01281ae80272a9c12882571025002e0cd8263001500161ab8e95003a0004019800500be004c2608069002e002c44287b704e2049401381990a8e35fc14e814100b1009e2bc8ba8802f066c02f802c802717a402f8391009e167c6bf81af033204440ce819f02590016002801315d223dc00b867d1a9e069c66a4017802623dc574800506ae007413881a71e4a06ec0a1812f14e9004e0218e95000200741ab80050026013400b83af04e2069c25e8027044e3a7c797813114e901360f28547055e09c200bc0011d2a0d5c021884f07fa004c002801704e212f401384fd1bbe180c74f8244802f0d5c0098f1b0009004e00e85eb000a000474a83570086013401981cb0a8e152c73f8015071205e2002c03300860d5c74a801d000206bc0cf80550be639fc25e8017000a147476686051e7a08840ee80fd109d001600e80331d2a000402a8e7f002612f4002804301da0d5c55381af0336067c3d4811714ba01ac42783fd1cda2c5405984b505ea17f400486ff044e020c27e805d0d4a06144728c8100a5015601981af033600041ab8ae91d9a00b2019c357003a00cc1238b13065206a46648ae911ee3b340dd83bd020900ce19483570002010c74a81ad14ba213c58981a9006640744e7404d880202d2021c01d006e010c0528227018e2eec7428e9500d2152453540439d0a3c5c74a806906ae000447b8055009a0af433e80430375015647b8ae91d2a01a41ab80011efa3a8c468819b1a9e00b2026c5f515d223dc2df811a8087066c016c7a904e2009200ec8c31d520074751819f1efa00b41368043033e05f4648859b12ad010e461801d1efa2344021801f9d2a015200ecbfd000200741c588c3131a06fc00f80439d2a0c3a00fcef111a2013407385bf003d0076461898d003a2ff474a8ebd037d00764618e95003900b646184c6804b00940164027959a09ba000c0bf0002018406480270faa0d5c018855d09fe31e403b820f02a20594113860d0f8201cc3de87bf0f9e09c402180971a421f3203bc00101560186044802780ee009c0304077882e0004018855d019213fc1ab8c790d0602fc02f81510bd6059403982711d2a3a14306815b02260f0469081b515c901ce0d7872d1e8d018663c874102d9009e11385c1004d012e3f780110f49000634180010bf2159471985050012012c1ab813903821f8c1b98018809700042b28505028d00b63e88e950352069c52c80230aaa352c5ea802d001e3d2403081011fb602846aa835304790096007819100450086390856500960634010805f00dd00862b2804b01c2008412f8e7f00660092025c02104be3c8435e809d0ac9008601088c30ac90086719825f0a8206ac06e80df006e008403980a3012611bc025856480e7027c010401f806e365c00f82ac80d309ec045405b86621fca02ac27b0011011e0378474808b3e84222400f96ca00640238b55008a2bfc035802300b60d3c64f842f16c20c045af83f107ca003a023c04500d1003e5ae8b57001e2d9a022c04503522ce2022c045164a016c0238b6500d6008c2aa84ad020e01540d9874f16aa029c33184f316ae2d6416b8914808b2d9403580230aaa3a540d48b55008a2ce2023c06b008e001a035ce9516262d54034caff04922d9202dc05b011a3a54093405b81ae2d545ad819516c9011e0118e9516ca2d542aa8045167206a41248afe808b2d940c98515035e002c02384c1016e2a945b3813707c62d843bd804501e22d6201dcb13007500fe5338000807706b40d48e0b0a3a1304005402f843608743e940278d06230c2fd40239ade008c01f80231ade009c00c834f1f1235a2013cd6f004e00bc05b8b63004600ec1598d5300b635841cd8d62805f008c0348d6e80472f4c035802f00462f4a035cd6f004f009c00c4069851235a202bc985001100fe1248d4880473524011803b9aba35bc74a81951a9100be0358ccc804700646b78349004e12d46b480691caa02dc03b80231ae201cc6b08033010e040c151802f05ae1e32017c9150eba0022011cbd3003235bc0d48cc7008e02dc1f180330b16009c1a480691ad2021c08e84991f36008c0f880bb1a3604bc0bd8c8503661f9423283270e12129c100402380d2))) (q (q (ReplayFast.packedGroup 6 0x99406240359042005c3e1821f00860df450f87ab00fa020451e88290b623ccc025402b843e0032013c2971ca500360248af501820034010cf39000900364038035009a1e9c34a87370dc2117c0ab80270f261e4433c87f30c020034077825308a2145450080210a4e15443a4802b0d6615cc7f980990d4e1b542db8744804f009c1418048804f1fd40138af5100d009e01387a7006a013408787f31e721f5c0e187bc804f004406087f502b200d44038027048e098c3f9860100421fe2013c80701821fd40ac815b00be016c3fe8035009a00fc57b8c7f0ff2200439c85290e2a1a741a887f3062a03e4013847b0ff5017e0608c8a80b701943eb805f00b6098c030405b80be0044000880500c61fd402d880680bf017c3d340658362322c031c05f01821e9a02fc05f00022012030c19b00b1017e0248af50776040c23a88070b9e0eec2d48a1280bb16d410c84eb1e5500fe224803f126d016600e81ae80af03fc09f4029800239cc002400b800a00a40ce817e8007000c00540258006009202ac0030405014e001812a80a3000c05e404f80062a6a026c0031255012e001884e8047000c011404980062a9a023c0030ebd0116001850c8087000c41640358006200a018c1bf0009007e01c827a803b3a5400181a9000a3a8c5898faf0015006e001838880271e8c00187b5038e1eaa006c8070f4e1b943f94003882e007400d8019003e004c02f85010a0a3a5419580ad0abe1574002807b000600340a780470c5e024477740139d2a007c5798019003a006c1fc827f000a00040c8852100360074056841700f6033c00980f708fe0c5c5c64013882e007423a8471008e004c74f8044803f006420b801d00363a540028009011e08b200ec01d003e230a00ec0350aca01d4018801d001100d6018801d193d007e01a8565006a00c400e835f003d00d6018801d011e0012018c41700fe0284018812f135a090c00d81af001a00d400b839f04e2081433f81d2806b105c006801b014206bc018812f048601fc7058563006a1a0c0a7403182f600c40368a6520fe0c92018c0a11d5a001200dc1ad0036000c018403f81f6059a01dc7b7000900c6194803b0062158201dc5d11d3e006c006803b0456053c01f81ad008608240fc81490c2d010e0d68e9500c6015a01fc03f0ba20ca474a8400807f00340a78329007606b445284750bda35b473389dc80730b3c002401b800a150c033801b031a150c03381f48037021400d4035834e3672019cea3000900be16280d1007100b63058094804f00d41e34023800229c2010c37b0549006e01a86b4802f00040a7400f821202cc01182f7001d004e23a83f507e601ba005c0051d460004004850d0f6e0e0a002c005001a002c74a801301ea001a009c00b0112001600280eb0002217c00580c115ea2c8c60580130fa21e8c12d80231c021554367401381d6005c111800b1df6001a005c01700160014000805f0036004c075885f18162bd41118b231d72163c01081c30f6a204412d816b19110086000801310be302c0758af51646163c0028ef90ca2254c00b82230036138c107800b04f21f443df85390b6a0aac3d185ff142e28f43e7898f1e661f2a00dc017000a000c06080ea802f0014145841701d5002e00584170016005c2b2801906e21eec00680510fba0394511804a802f002c00280028027001400184168017000442f80eb0f76001414580c115ea083c1118b231816163c3f587a50fb213ac0ab825b08be16d401180b11e16155c6b9400580a20004002800b002605740088263002e07044188813105e04cc40489af000a005c005801302ba392400280170382002c009815d000220bc2d980111062098c409821f0c02163c1238423035a083422481151281005e005801302ba0014131801100021f743f787db0fda25dc0998cb3135e1f6200ac58f0eee1e140578eb48027002c0028001002e006c3f6821f00261fbc2c7866d002a09743ee8a4d02aa1bb437786eb0dbe1dcc39f876908a61fa401080270fb216d44da818b04b207ec06c8cb2804f00043f6821f0fde163c3ee81550cda293437687730dde1cfc375876908a61fa401083390caa32ca010c0010fda1fbc03d833919663ddc206890a802b1fbc00a82708027001400087ed043e002c00682650fba19dc52681550dda1bbc3b9873f004e004c4858591067226bc659401380021fb44d787e70846004c24284490729006e00281c10036008412e826510610086000800b0042009e03d84168043000400580050382008400b8247001a09c440980ef004e2704485402783820034409821f135e39240ab8013021a0e54231882a803700140e0800b0002006c010c00d105d006e00281c1002e006c002821f001600347248423142d006e0028017001600342c7821f14a6285c0048427003a278400d882b06ea3dfa00dc0d11e6637f474e83051f59005e00580050f4a070400687aa80170014075826904d60974591800b0f4a070c3da400b8002217c2c780eb002a070c40e81331022088c40e820b0016215a00ac58f0fb604cc3ec822304161f9c005c4230b450016002800b01d609a43d1400b800a00043e98247001a1e8c00882630faa1f042c786010f8600bc0ac897706620a1482f87cd1216112406187ce800b0014006800b000a091c0ab80010fa6) (ReplayFast.packedGroup 4 0x124c0f785a4800f002c7428006801700040038f2100aa12f40144007802a0d5c003802b002a057c5fe870101d2033401b800b12d9001e006801504462bd400d80070fa6008456b401b803600ae0738e95002a088c0af80791e420a6401540158002005200dce711d2a126c4b04015829e005400680110026095400d802500b1006e0d38033003500ae14d8f1300610016030800480473df40024019807a006200ace9500a500460008023008619e400a804f0f8613ac4138427005a33ac00c873b0e6e1cf43b987310ec60174404802f10620044015402f884e163429482250bb500463e18043009e00544138427005a33ac0e187dd0e72370c00880570f56204c1e9800c805b115c22c883100221eaa015c0050086005441387c309d620ac01588291c760e3c4db803f01e610cc409802d106100ae015841e802b008c00a8035008e013c1518041002200741808307003600640028013005e25bc414845d08c6108c2c44047806a006400a80430f8613ac02380051efa0074017882900aa2732023c019009e006c020801d17ca0cf445d8463008e0c8200ac015007f053c3d5401580861ae402187c309d6013c22f86950e7e003410f825b002900d64178821085201443e1800d043e00d441580170f56285c51e8359000a20c40258813155e)) (q (ReplayFast.packedGroup 2 0x402280111d2a005c0018013034e09540124005800e0024003800b003a3a540008045004e18740068015130a124c0f4800513ce0062005c00b1d2a00540068001000e011400780e3025e008c002803906b6035200ac001000e011474a8014801700040038045001a3a54005801584f6069c01d400b930a) (ReplayFast.packedGroup 0 0x70002011400280090006057c78b8e951e12007a001c007001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23315 : (runProg 6 (evenMask 217) (s23315,get4 s23315 0) p23315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h8 h24 h48 h68 h72 h76 h82 h84 h86 h88 h90 h102 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s23315 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4821 u8 8) u72 72) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1371,Z6080,Z1371,Z1371⟩,⟨(R Z2188 u108 108),(R Z7032 u118 118),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R (R Z5106 u90 90) u102 102),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6514 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 Z2467 48),Z7344,(R u48 Z2467 48),(R u48 Z2467 48)⟩,(R u127 Z3294 127)⟩,⟨⟨Z669,(R Z5312 u84 84),Z669,Z669⟩,⟨Z1845,(R Z6721 u68 68),Z1845,Z1845⟩,⟨Z2685,Z7611,Z2685,Z2685⟩,Z3642⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5746,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2062,(R Z6855 u68 68),Z2062,Z2062⟩,⟨(R u113 Z2953 113),(R Z7743 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3874⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4849 u8 8) u72 72),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1412,Z6136,Z1412,Z1412⟩,⟨(R u48 Z2247 48),Z7104,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3196⟩,⟨⟨(R u65 Z437 65),Z5155,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6560,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),(R Z7372 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3355⟩,⟨⟨Z715,(R Z5529 u90 90),Z715,Z715⟩,⟨(R Z1918 u102 102),(R Z6764 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),Z7644,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3691⟩,⟨⟨(R u86 Z1057 86),(R Z5797 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2108,(R Z6882 u68 68),Z2108,Z2108⟩,⟨Z3003,(R Z7760 u108 108),Z3003,Z3003⟩,Z4731⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4870 u8 8) u72 72) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1496,(R Z6276 u108 108),Z1496,Z1496⟩,⟨Z2342,(R Z7132 u108 108),Z2342,Z2342⟩,(R Z3228 u118 118)⟩,⟨⟨(R u76 Z496 76),(R (R Z5225 u84 84) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1789,Z6618,Z1789,Z1789⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7421 u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3498⟩,⟨⟨(R u79 Z747 79),(R Z5580 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1937,(R Z6790 u68 68),Z1937,Z1937⟩,⟨(R u127 Z2840 127),Z7688,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3763⟩,⟨⟨(R u24 Z1187 24),Z5845,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2139,Z6970,Z2139,Z2139⟩,⟨(R u127 Z3051 127),Z7800,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z4772 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4902 u8 8) u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1530,Z6340,Z1530,Z1530⟩,⟨Z2367,(R Z7161 u118 118),Z2367,Z2367⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z5262 u84 84),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1823,(R (R Z6682 u108 108) u118 118),Z1823,Z1823⟩,⟨(R u113 Z2636 113),Z7578,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5677 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2006,(R Z6835 u68 68),Z2006,Z2006⟩,⟨(R Z2906 u118 118),Z7720,(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3823⟩,⟨⟨(R Z1287 u81 81),(R Z6000 u68 68),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2155,(R Z6999 u118 118),Z2155,Z2155⟩,⟨Z3095,(R Z7836 u108 108),Z3095,Z3095⟩,(R (R (R Z4804 u8 8) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4827 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1390,Z6090,Z1390,Z1390⟩,⟨Z2198,Z7058,Z2198,Z2198⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z320 15),Z5117,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1645,(R Z6526 u118 118),Z1645,Z1645⟩,⟨(R u48 (R Z2479 u47 47) 48),Z7352,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3317⟩,⟨⟨Z690,Z5458,Z690,Z690⟩,⟨(R Z1865 u108 108),(R Z6728 u68 68),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2696 u84 84),(R (R Z7625 u108 108) u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3651⟩,⟨⟨(R u24 Z976 24),(R Z5759 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z6866 u68 68),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2961,Z7747,Z2961,Z2961⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4853 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z1439 76),(R Z6150 u108 108),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2259 48),Z7117,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3203⟩,⟨⟨(R u65 Z447 65),(R Z5160 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1735,Z6568,Z1735,Z1735⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7380,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3375⟩,⟨⟨Z719,(R Z5535 u90 90),Z719,Z719⟩,⟨Z1923,(R Z6771 u68 68),Z1923,Z1923⟩,⟨Z2767,Z7649,Z2767,Z2767⟩,Z3701⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),(R Z5805 u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2115,Z6893,Z2115,Z2115⟩,⟨(R Z3014 u90 90),Z7765,(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4875 u8 8) u72 72) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1501,(R Z6288 u118 118),Z1501,Z1501⟩,⟨Z2348,Z7136,Z2348,Z2348⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5230 u84 84) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1799,Z6628,Z1799,Z1799⟩,⟨(R u49 Z2596 49),Z7444,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3519⟩,⟨⟨(R u79 Z752 79),Z5610,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1941,(R (R Z6816 u68 68) u118 118),Z1941,Z1941⟩,⟨(R u127 Z2850 127),Z7694,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3769⟩,⟨⟨(R u24 (R (R Z1205 u8 8) u22 22) 24),Z5855,(R u24 (R (R Z1205 u8 8) u22 22) 24),(R u24 (R (R Z1205 u8 8) u22 22) 24)⟩,⟨Z2143,Z6978,Z2143,Z2143⟩,⟨(R u127 Z3062 127),(R (R Z7810 u108 108) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R (R Z4776 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5061 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1540 86),Z6410,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2393,(R Z7166 u108 108),Z2393,Z2393⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z5267 u84 84),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1827,Z6692,Z1827,Z1827⟩,⟨Z2664,Z7587,Z2664,Z2664⟩,Z3614⟩,⟨⟨Z917,Z5706,Z917,Z917⟩,⟨Z2022,(R Z6839 u68 68),Z2022,Z2022⟩,⟨(R Z2910 u88 88),Z7727,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3847⟩,⟨⟨Z1295,(R (R Z6022 u68 68) u118 118),Z1295,Z1295⟩,⟨Z2169,Z7012,Z2169,Z2169⟩,⟨Z3101,(R Z7845 u108 108),Z3101,Z3101⟩,(R (R Z4808 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4835 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1395,Z6100,Z1395,Z1395⟩,⟨Z2230,Z7067,Z2230,Z2230⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z344 79),Z5135,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1657 u88 88),Z6536,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2514 49),Z7356,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨Z702,Z5502,Z702,Z702⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6737 u68 68),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2700,Z7631,Z2700,Z2700⟩,Z3666⟩,⟨⟨(R u24 Z989 24),Z5769,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2084,(R Z6873 u68 68),Z2084,Z2084⟩,⟨Z2981,(R Z7752 u118 118),Z2981,Z2981⟩,(R (R (R Z3993 u8 8) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4858 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1470,(R Z6162 u118 118),Z1470,Z1470⟩,⟨Z2304,Z7124,Z2304,Z2304⟩,Z3215⟩,⟨⟨Z459,Z5173,Z459,Z459⟩,⟨(R Z1760 u102 102),Z6592,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2544 49),(R (R Z7390 u108 108) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3412⟩,⟨⟨Z723,(R Z5550 u90 90),Z723,Z723⟩,⟨Z1929,(R Z6775 u68 68),Z1929,Z1929⟩,⟨(R Z2777 u22 22),(R Z7665 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3733⟩,⟨⟨Z1129,(R Z5810 u102 102),Z1129,Z1129⟩,⟨Z2130,Z6922,Z2130,Z2130⟩,⟨Z3018,Z7773,Z3018,Z3018⟩,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4887 u8 8) u72 72),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1507,Z6310,Z1507,Z1507⟩,⟨(R u48 Z2352 48),Z7144,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5245 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1814,Z6660,Z1814,Z1814⟩,⟨(R u113 Z2621 113),(R Z7451 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3546⟩,⟨⟨(R u79 Z757 79),(R Z5654 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1948,(R (R Z6824 u68 68) u108 108),Z1948,Z1948⟩,⟨(R u24 Z2863 24),(R Z7700 u108 108),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3794⟩,⟨⟨Z1259,Z5914,Z1259,Z1259⟩,⟨Z2147,Z6985,Z2147,Z2147⟩,⟨Z3082,Z7816,Z3082,Z3082⟩,(R (R (R Z4781 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5066 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1549 u90 90),(R Z6430 u108 108),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7172 u118 118),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z622 15),(R Z5276 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1831,(R Z6702 u118 118),Z1831,Z1831⟩,⟨Z2668,Z7591,Z2668,Z2668⟩,Z3619⟩,⟨⟨Z937,(R Z5718 u102 102),Z937,Z937⟩,⟨Z2030,(R (R Z6843 u68 68) u108 108),Z2030,Z2030⟩,⟨(R u49 Z2921 49),Z7731,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3859⟩,⟨⟨Z1304,Z6042,Z1304,Z1304⟩,⟨Z2179,(R Z7017 u108 108),Z2179,Z2179⟩,Z3112,(R (R (R Z4813 u8 8) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4842 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1403,Z6120,Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z7081,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3177⟩,⟨⟨(R u1 Z414 1),Z5142,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6546,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7360 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3341⟩,⟨⟨Z708,(R Z5522 u90 90),Z708,Z708⟩,⟨Z1894,(R Z6742 u68 68),Z1894,Z1894⟩,⟨(R u113 Z2738 113),(R Z7638 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3682⟩,⟨⟨(R Z1048 u22 22),Z5781,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2096,(R (R Z6877 u68 68) u108 108),Z2096,Z2096⟩,⟨Z2992,Z7756,Z2992,Z2992⟩,(R Z4619 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4865 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1490,Z6242,Z1490,Z1490⟩,⟨Z2327,Z7128,Z2327,Z2327⟩,(R Z3224 u118 118)⟩,⟨⟨Z484,(R (R Z5208 u84 84) u90 90),Z484,Z484⟩,⟨Z1770,Z6608,Z1770,Z1770⟩,⟨(R u113 Z2569 113),Z7396,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3420⟩,⟨⟨(R u79 Z743 79),(R (R Z5556 u90 90) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1933,(R Z6782 u68 68),Z1933,Z1933⟩,⟨(R u63 Z2815 63),(R Z7679 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩,⟨⟨(R Z1176 u88 88),Z5837,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,Z6939,Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z7787 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4893 u8 8) u72 72),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1516,(R Z6330 u108 108),Z1516,Z1516⟩,⟨(R u48 Z2361 48),(R Z7156 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z556 79),(R Z5251 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1819,(R Z6674 u108 108),Z1819,Z1819⟩,⟨(R u113 Z2632 113),Z7473,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3560⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5665,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1990,(R Z6831 u68 68),Z1990,Z1990⟩,⟨(R u24 Z2878 24),(R Z7710 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3813⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z5970 u68 68),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2151,Z6994,Z2151,Z2151⟩,⟨Z3091,(R Z7830 u118 118),Z3091,Z3091⟩,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R Z5088 u90 90),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6448,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7322,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z647 79),(R Z5295 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1835,(R Z6713 u68 68),Z1835,Z1835⟩,⟨Z2678,(R Z7595 u118 118),Z2678,Z2678⟩,Z3635⟩,⟨⟨Z943,(R Z5723 u102 102),Z943,Z943⟩,⟨(R u48 Z2041 48),(R Z6849 u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2943 113),Z7738,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3864⟩,⟨⟨Z1364,Z6064,Z1364,Z1364⟩,⟨(R Z2183 u108 108),Z7021,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3121 u108 108),(R (R (R (R Z4817 u8 8) u72 72) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4823 u8 8) u72 72) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1375,(R Z6082 u108 108),Z1375,Z1375⟩,⟨Z2189,(R Z7034 u118 118),Z2189,Z2189⟩,(R u63 Z3140 63)⟩,⟨⟨(R u86 Z281 86),(R Z5109 u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1606,Z6518,Z1606,Z1606⟩,⟨(R u48 (R Z2475 u47 47) 48),Z7346,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,(R u127 Z3295 127)⟩,⟨⟨Z671,(R Z5419 u90 90),Z671,Z671⟩,⟨Z1847,(R Z6723 u68 68),Z1847,Z1847⟩,⟨Z2687,(R Z7616 u118 118),Z2687,Z2687⟩,Z3644⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5750,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z6860 u68 68),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u113 Z2955 113),Z7744,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3875⟩⟩,⟨⟨⟨Z35,(R (R (R Z4850 u8 8) u72 72) u102 102),Z35,Z35⟩,⟨(R u76 Z1426 76),Z6140,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 Z2248 48),(R Z7105 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3197⟩,⟨⟨(R u65 Z440 65),Z5156,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1712,(R Z6562 u118 118),Z1712,Z1712⟩,⟨(R u113 Z2530 113),Z7374,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3357⟩,⟨⟨Z716,(R Z5531 u90 90),Z716,Z716⟩,⟨(R Z1919 u102 102),(R Z6767 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2750 u118 118),Z7645,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3696⟩,⟨⟨(R u86 Z1058 86),(R Z5800 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2110,(R (R Z6883 u68 68) u118 118),Z2110,Z2110⟩,⟨Z3005,(R (R Z7761 u108 108) u118 118),Z3005,Z3005⟩,(R (R (R Z4751 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4871 u8 8) u72 72) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1497,Z6280,Z1497,Z1497⟩,⟨Z2344,Z7133,Z2344,Z2344⟩,(R Z3229 u118 118)⟩,⟨⟨(R u76 Z498 76),(R (R (R Z5226 u84 84) u90 90) u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1791,Z6620,Z1791,Z1791⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7422,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3500⟩,⟨⟨(R u79 Z748 79),(R Z5585 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1938,(R (R Z6791 u68 68) u118 118),Z1938,Z1938⟩,⟨(R u127 Z2841 127),Z7689,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3764⟩,⟨⟨(R u24 Z1189 24),Z5846,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2140,Z6972,Z2140,Z2140⟩,⟨(R u127 Z3056 127),(R Z7801 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4773 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4903 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1534 86),(R Z6342 u118 118),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2380,Z7162,Z2380,Z2380⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z5263 u84 84),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1824,(R (R Z6684 u108 108) u118 118),Z1824,Z1824⟩,⟨Z2647,(R Z7583 u108 108),Z2647,Z2647⟩,Z3593⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5678 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2007,(R Z6836 u68 68),Z2007,Z2007⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7724 u108 108),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3829⟩,⟨⟨Z1291,(R (R Z6012 u68 68) u108 108),Z1291,Z1291⟩,⟨Z2156,Z7000,Z2156,Z2156⟩,⟨Z3096,Z7839,Z3096,Z3096⟩,(R (R Z4805 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4828 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1392,Z6092,Z1392,Z1392⟩,⟨(R Z2212 u47 47),Z7062,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z340 79),Z5127,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1653 u88 88),(R Z6528 u118 118),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2509 49),Z7353,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3318⟩,⟨⟨Z691,Z5462,Z691,Z691⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z6729 u68 68) u118 118),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2697 u84 84),(R Z7626 u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3661⟩,⟨⟨(R u24 Z977 24),(R Z5760 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z2081 u72 72) u112 112),(R (R Z6867 u68 68) u118 118),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨Z2965,(R Z7749 u108 108),Z2965,Z2965⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4854 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6152 u108 108),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2295,Z7118,Z2295,Z2295⟩,Z3209⟩,⟨⟨(R u65 Z449 65),(R Z5163 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1736,Z6572,Z1736,Z1736⟩,⟨Z2541,(R Z7381 u118 118),Z2541,Z2541⟩,Z3376⟩,⟨⟨Z720,(R (R Z5542 u90 90) u102 102),Z720,Z720⟩,⟨Z1925,(R Z6772 u68 68),Z1925,Z1925⟩,⟨Z2774,(R Z7650 u118 118),Z2774,Z2774⟩,Z3703⟩,⟨⟨(R u86 Z1110 86),(R Z5806 u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2116,Z6894,Z2116,Z2116⟩,⟨(R Z3015 u90 90),(R Z7766 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4876 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1503,Z6290,Z1503,Z1503⟩,⟨(R u48 Z2349 48),Z7138,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5234 u84 84) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1800,(R Z6636 u108 108),Z1800,Z1800⟩,⟨(R u49 Z2597 49),Z7446,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3521⟩,⟨⟨(R u79 Z753 79),Z5615,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1942,(R Z6817 u68 68),Z1942,Z1942⟩,⟨(R u127 Z2852 127),(R Z7695 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3773⟩,⟨⟨(R u24 (R (R Z1206 u8 8) u22 22) 24),Z5867,(R u24 (R (R Z1206 u8 8) u22 22) 24),(R u24 (R (R Z1206 u8 8) u22 22) 24)⟩,⟨Z2144,(R Z6980 u118 118),Z2144,Z2144⟩,⟨(R u127 Z3063 127),Z7812,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4777 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5062 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1541 86),Z6412,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7168 u118 118),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z5271 u84 84),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1828,(R Z6696 u118 118),Z1828,Z1828⟩,⟨Z2665,Z7588,Z2665,Z2665⟩,Z3615⟩,⟨⟨Z922,Z5714,Z922,Z922⟩,⟨Z2027,(R Z6840 u68 68),Z2027,Z2027⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7728 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3848⟩,⟨⟨Z1298,(R (R Z6024 u68 68) u118 118),Z1298,Z1298⟩,⟨Z2170,Z7013,Z2170,Z2170⟩,⟨Z3106,(R (R Z7846 u108 108) u118 118),Z3106,Z3106⟩,(R (R Z4810 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4838 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1398,Z6106,Z1398,Z1398⟩,⟨(R Z2236 u108 108),Z7071,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z346 79),Z5137,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6538,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),(R Z7357 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨Z704,(R Z5509 u90 90),Z704,Z704⟩,⟨Z1871,(R Z6738 u68 68),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R Z7632 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3668⟩,⟨⟨Z1023,Z5772,Z1023,Z1023⟩,⟨Z2086,(R (R Z6874 u68 68) u108 108),Z2086,Z2086⟩,⟨Z2984,Z7753,Z2984,Z2984⟩,(R (R (R Z3995 u8 8) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z4859 u8 8) u72 72) u102 102),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1471,(R Z6164 u118 118),Z1471,Z1471⟩,⟨(R Z2318 u47 47),Z7125,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3216⟩,⟨⟨Z478,Z5176,Z478,Z478⟩,⟨(R Z1761 u102 102),(R Z6596 u118 118),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2546 49),Z7392,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3413⟩,⟨⟨(R u15 Z731 15),(R (R Z5552 u90 90) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1930,(R Z6776 u68 68),Z1930,Z1930⟩,⟨(R Z2778 u22 22),(R Z7668 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3735⟩,⟨⟨(R u24 Z1130 24),(R Z5815 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2131,Z6925,Z2131,Z2131⟩,⟨(R u63 Z3024 63),(R Z7777 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4888 u8 8) u72 72),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1510,Z6312,Z1510,Z1510⟩,⟨Z2358,Z7149,Z2358,Z2358⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z550 79),(R Z5247 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1815,Z6664,Z1815,Z1815⟩,⟨(R u113 Z2622 113),Z7454,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3551⟩,⟨⟨Z758,Z5656,Z758,Z758⟩,⟨Z1977,(R Z6826 u68 68),Z1977,Z1977⟩,⟨Z2871,Z7702,Z2871,Z2871⟩,Z3795⟩,⟨⟨Z1260,(R Z5954 u68 68),Z1260,Z1260⟩,⟨Z2148,Z6989,Z2148,Z2148⟩,⟨Z3085,(R Z7817 u118 118),Z3085,Z3085⟩,(R (R (R Z4782 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5067 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6434,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2399 u102 102),Z7300,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z634 15),(R (R Z5283 u84 84) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1832,(R Z6704 u118 118),Z1832,Z1832⟩,⟨Z2670,(R Z7592 u108 108),Z2670,Z2670⟩,Z3620⟩,⟨⟨Z938,(R Z5719 u102 102),Z938,Z938⟩,⟨Z2031,(R Z6845 u68 68),Z2031,Z2031⟩,⟨(R u49 Z2927 49),(R Z7732 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3860⟩,⟨⟨Z1307,Z6044,Z1307,Z1307⟩,⟨Z2180,Z7018,Z2180,Z2180⟩,Z3115,(R (R (R Z4814 u8 8) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4843 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1405,Z6128,Z1405,Z1405⟩,⟨Z2241,Z7097,Z2241,Z2241⟩,Z3182⟩,⟨⟨(R u1 Z415 1),Z5145,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6548,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z7361,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3351⟩,⟨⟨Z710,(R (R Z5523 u90 90) u102 102),Z710,Z710⟩,⟨Z1896,(R Z6745 u68 68),Z1896,Z1896⟩,⟨(R u113 Z2739 113),Z7640,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3683⟩,⟨⟨(R u86 Z1051 86),Z5788,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2104,(R Z6878 u68 68),Z2104,Z2104⟩,⟨Z2994,(R Z7757 u118 118),Z2994,Z2994⟩,Z4661⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4866 u8 8) u72 72),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1491,Z6246,Z1491,Z1491⟩,⟨Z2329,Z7129,Z2329,Z2329⟩,(R Z3225 u118 118)⟩,⟨⟨(R u76 Z486 76),(R Z5210 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1783,(R Z6610 u108 108),Z1783,Z1783⟩,⟨(R u113 Z2570 113),(R Z7397 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3452⟩,⟨⟨(R u79 Z744 79),(R (R Z5558 u90 90) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1934,(R Z6783 u68 68),Z1934,Z1934⟩,⟨(R u63 Z2826 63),(R (R Z7680 u108 108) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3760⟩,⟨⟨(R Z1177 u88 88),Z5838,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2136,Z6961,Z2136,Z2136⟩,⟨(R u127 Z3045 127),(R Z7788 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R (R Z4769 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z4895 u8 8) u72 72),Z194,Z194⟩,⟨Z1519,(R Z6332 u108 108),Z1519,Z1519⟩,⟨(R u48 Z2362 48),Z7157,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z557 79),(R Z5258 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1820,(R Z6676 u108 108),Z1820,Z1820⟩,⟨(R u113 Z2633 113),(R (R Z7481 u108 108) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3563⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5670,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z2001 u47 47),(R Z6832 u68 68),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2880,(R Z7713 u108 108),Z2880,Z2880⟩,Z3814⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R Z5978 u68 68),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2152,(R Z6996 u108 108),Z2152,Z2152⟩,⟨Z3092,(R Z7832 u118 118),Z3092,Z3092⟩,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),(R Z5103 u90 90),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6473 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7329,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z648 79),(R Z5296 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1836,(R Z6715 u68 68),Z1836,Z1836⟩,⟨Z2679,Z7596,Z2679,Z2679⟩,Z3637⟩,⟨⟨Z960,(R Z5724 u102 102),Z960,Z960⟩,⟨(R u48 Z2044 48),(R (R Z6851 u68 68) u108 108),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2946 113),(R Z7739 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3866⟩,⟨⟨Z1366,Z6068,Z1366,Z1366⟩,⟨(R Z2184 u108 108),(R Z7027 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3122 u108 108),(R (R (R Z4818 u8 8) u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4824 u8 8) u72 72) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1376,(R Z6084 u108 108),Z1376,Z1376⟩,⟨Z2191,(R Z7036 u118 118),Z2191,Z2191⟩,(R u127 Z3151 127)⟩,⟨⟨(R u86 Z290 86),(R Z5112 u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1629,Z6520,Z1629,Z1629⟩,⟨(R u48 (R Z2477 u47 47) 48),Z7350,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,(R u127 Z3297 127)⟩,⟨⟨Z688,(R Z5424 u90 90),Z688,Z688⟩,⟨Z1850,(R Z6724 u68 68),Z1850,Z1850⟩,⟨Z2690,(R Z7621 u118 118),Z2690,Z2690⟩,Z3647⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5751,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R Z6861 u68 68) u118 118),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R u113 Z2956 113),Z7745,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4851 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1427,Z6144,Z1427,Z1427⟩,⟨(R u48 Z2253 48),Z7106,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3200⟩,⟨⟨(R u65 Z441 65),(R Z5158 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1733,(R Z6564 u118 118),Z1733,Z1733⟩,⟨(R u113 Z2531 113),(R Z7375 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3359⟩,⟨⟨Z717,(R Z5532 u90 90),Z717,Z717⟩,⟨(R Z1920 u102 102),(R Z6768 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2755,(R Z7647 u108 108),Z2755,Z2755⟩,Z3697⟩,⟨⟨(R Z1075 u81 81),(R Z5801 u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2112,Z6890,Z2112,Z2112⟩,⟨Z3008,(R Z7762 u108 108),Z3008,Z3008⟩,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4873 u8 8) u72 72) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1499,Z6282,Z1499,Z1499⟩,⟨Z2345,Z7134,Z2345,Z2345⟩,(R u63 Z3232 63)⟩,⟨⟨(R u76 Z500 76),(R (R Z5227 u84 84) u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1796,(R Z6622 u118 118),Z1796,Z1796⟩,⟨Z2594,(R Z7429 u108 108),Z2594,Z2594⟩,Z3505⟩,⟨⟨(R u79 Z750 79),Z5598,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1939,(R Z6808 u68 68),Z1939,Z1939⟩,⟨(R u127 Z2846 127),Z7690,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩,⟨⟨(R u24 Z1191 24),Z5851,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2141,Z6974,Z2141,Z2141⟩,⟨(R u127 Z3057 127),Z7805,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R (R Z4774 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5059 u84 84) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1535 86),(R Z6344 u118 118),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2381,(R Z7163 u108 108),Z2381,Z2381⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5265 u84 84),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1825,(R Z6686 u108 108),Z1825,Z1825⟩,⟨Z2652,Z7585,Z2652,Z2652⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5679 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2009,(R (R Z6837 u68 68) u118 118),Z2009,Z2009⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7725 u108 108) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3830⟩,⟨⟨Z1292,(R Z6016 u68 68),Z1292,Z1292⟩,⟨Z2167,Z7009,Z2167,Z2167⟩,⟨Z3097,(R Z7843 u108 108),Z3097,Z3097⟩,(R (R Z4806 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4829 u8 8) u72 72) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1393,(R Z6094 u118 118),Z1393,Z1393⟩,⟨(R Z2214 u47 47),Z7065,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z341 79),Z5128,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1654 u88 88),Z6532,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2510 49),Z7354,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3320⟩,⟨⟨Z694,Z5471,Z694,Z694⟩,⟨(R Z1867 u68 68),(R Z6732 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2698 u84 84),(R Z7628 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3663⟩,⟨⟨Z980,Z5766,Z980,Z980⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z6868 u68 68),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨Z2977,Z7750,Z2977,Z2977⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4856 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1447,Z6156,Z1447,Z1447⟩,⟨Z2300,Z7120,Z2300,Z2300⟩,Z3210⟩,⟨⟨(R u65 Z450 65),(R Z5164 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1737,(R Z6584 u108 108),Z1737,Z1737⟩,⟨(R u49 Z2542 49),Z7387,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3378⟩,⟨⟨Z721,(R Z5544 u90 90),Z721,Z721⟩,⟨Z1927,(R Z6773 u68 68),Z1927,Z1927⟩,⟨(R Z2775 u22 22),(R Z7655 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3706⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),(R Z5808 u102 102),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2121,(R Z6899 u118 118),Z2121,Z2121⟩,⟨(R Z3016 u90 90),Z7767,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4877 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1504,Z6292,Z1504,Z1504⟩,⟨(R u48 Z2350 48),Z7142,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5237 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1812,(R Z6654 u108 108),Z1812,Z1812⟩,⟨(R u49 Z2598 49),Z7449,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3524⟩,⟨⟨(R u79 Z754 79),Z5641,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1943,(R Z6818 u68 68),Z1943,Z1943⟩,⟨Z2855,Z7696,Z2855,Z2855⟩,Z3774⟩,⟨⟨Z1235,Z5868,Z1235,Z1235⟩,⟨Z2145,Z6982,Z2145,Z2145⟩,⟨Z3068,(R Z7813 u118 118),Z3068,Z3068⟩,(R (R (R Z4778 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5063 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1542,Z6420,Z1542,Z1542⟩,⟨(R (R Z2396 u102 102) u112 112),Z7169,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u63 Z3265 63)⟩,⟨⟨Z618,(R Z5274 u84 84),Z618,Z618⟩,⟨Z1829,Z6698,Z1829,Z1829⟩,⟨Z2666,Z7589,Z2666,Z2666⟩,Z3616⟩,⟨⟨Z935,Z5715,Z935,Z935⟩,⟨Z2028,(R Z6841 u68 68),Z2028,Z2028⟩,⟨Z2912,Z7729,Z2912,Z2912⟩,Z3854⟩,⟨⟨Z1300,Z6032,Z1300,Z1300⟩,⟨Z2171,(R Z7014 u118 118),Z2171,Z2171⟩,⟨Z3108,(R Z7847 u108 108),Z3108,Z3108⟩,(R (R Z4811 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4839 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1399,Z6108,Z1399,Z1399⟩,⟨(R Z2237 u108 108),Z7075,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z349 u72 72),Z5138,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6540,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),Z7358,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3326⟩,⟨⟨Z706,(R Z5515 u90 90),Z706,Z706⟩,⟨Z1873,(R Z6739 u68 68),Z1873,Z1873⟩,⟨(R u49 Z2707 49),Z7633,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3672⟩,⟨⟨(R Z1044 u22 22),Z5773,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2089,(R (R Z6875 u68 68) u108 108),Z2089,Z2089⟩,⟨Z2986,(R Z7754 u108 108),Z2986,Z2986⟩,(R Z4593 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4861 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1479,Z6166,Z1479,Z1479⟩,⟨(R Z2319 u47 47),(R Z7126 u118 118),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3219⟩,⟨⟨(R Z481 u12 12),Z5177,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1763 u102 102),Z6600,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2547 49),(R Z7393 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3417⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5553 u90 90) u102 102),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1931,(R (R Z6777 u68 68) u118 118),Z1931,Z1931⟩,⟨(R Z2779 u22 22),(R Z7673 u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3756⟩,⟨⟨Z1168,(R Z5816 u102 102),Z1168,Z1168⟩,⟨Z2133,Z6929,Z2133,Z2133⟩,⟨(R u63 Z3025 63),Z7779,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4889 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1512,Z6320,Z1512,Z1512⟩,⟨(R u48 Z2359 48),(R Z7150 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z551 79),(R Z5248 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1817,(R Z6668 u118 118),Z1817,Z1817⟩,⟨(R u113 Z2623 113),Z7458,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3553⟩,⟨⟨(R u15 Z761 15),Z5660,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1978,(R Z6829 u68 68),Z1978,Z1978⟩,⟨(R u24 Z2872 24),(R Z7703 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3799⟩,⟨⟨Z1261,(R Z5956 u68 68),Z1261,Z1261⟩,⟨Z2149,(R Z6990 u118 118),Z2149,Z2149⟩,⟨Z3086,(R (R Z7825 u108 108) u118 118),Z3086,Z3086⟩,(R (R (R Z4783 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨Z244,(R Z5071 u84 84),Z244,Z244⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6440,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2400 u102 102) u112 112),Z7304,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5284 u84 84) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1833,Z6708,Z1833,Z1833⟩,⟨Z2671,Z7593,Z2671,Z2671⟩,Z3632⟩,⟨⟨Z940,(R Z5720 u102 102),Z940,Z940⟩,⟨(R u48 Z2032 48),(R (R Z6846 u68 68) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u49 Z2932 49),Z7734,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩,⟨⟨(R Z1310 u18 18),Z6058,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2181,Z7019,Z2181,Z2181⟩,(R Z3118 u108 108),(R (R (R Z4815 u8 8) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4846 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1407,Z6130,Z1407,Z1407⟩,⟨(R u48 Z2243 48),Z7101,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3194⟩,⟨⟨(R u1 Z426 1),Z5146,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6552 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z7367,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3352⟩,⟨⟨Z712,(R Z5525 u90 90),Z712,Z712⟩,⟨Z1911,(R (R Z6746 u68 68) u118 118),Z1911,Z1911⟩,⟨(R u113 Z2743 113),(R Z7641 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3684⟩,⟨⟨(R u86 Z1052 86),(R Z5789 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2105,(R (R Z6879 u68 68) u118 118),Z2105,Z2105⟩,⟨Z2997,Z7758,Z2997,Z2997⟩,Z4685⟩⟩,⟨⟨⟨Z88,(R (R Z4867 u8 8) u72 72),Z88,Z88⟩,⟨Z1494,Z6256,Z1494,Z1494⟩,⟨Z2330,Z7130,Z2330,Z2330⟩,Z3226⟩,⟨⟨(R u76 Z489 76),(R (R Z5223 u84 84) u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1787,(R Z6612 u108 108),Z1787,Z1787⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7413,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3458⟩,⟨⟨(R u79 Z745 79),(R Z5566 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1935,(R Z6784 u68 68),Z1935,Z1935⟩,⟨(R u127 Z2834 127),(R Z7681 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3761⟩,⟨⟨(R Z1179 u88 88),Z5840,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2137,Z6964,Z2137,Z2137⟩,⟨(R u127 Z3049 127),(R (R Z7789 u108 108) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R (R (R Z4770 u8 8) u72 72) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4897 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1528 86),Z6336,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u48 Z2363 48),(R Z7158 u108 108),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 Z594 76),(R (R Z5259 u84 84) u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1821,(R Z6678 u108 108),Z1821,Z1821⟩,⟨(R u113 Z2634 113),(R Z7488 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3572⟩,⟨⟨(R u79 Z787 79),Z5671,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2002 u47 47),(R Z6833 u68 68),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2891,Z7715,Z2891,Z2891⟩,Z3816⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R Z5990 u68 68),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2153,Z6997,Z2153,Z2153⟩,⟨Z3093,(R Z7833 u108 108),Z3093,Z3093⟩,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u22 22),(R Z5104 u90 90),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6494,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2465 48),(R Z7338 u108 108),(R u48 Z2465 48),(R u48 Z2465 48)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z658 79),(R Z5297 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1837,(R Z6716 u68 68),Z1837,Z1837⟩,⟨Z2681,(R Z7603 u118 118),Z2681,Z2681⟩,Z3639⟩,⟨⟨Z961,Z5737,Z961,Z961⟩,⟨(R u48 Z2047 48),(R Z6853 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2947 113),Z7740,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3868⟩,⟨⟨Z1369,Z6070,Z1369,Z1369⟩,⟨(R Z2186 u108 108),(R Z7028 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3123 u108 108),(R (R (R Z4819 u8 8) u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4825 u8 8) u72 72) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1388,Z6088,Z1388,Z1388⟩,⟨Z2197,Z7057,Z2197,Z2197⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5114 u90 90),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1644,Z6524,Z1644,Z1644⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z7351 u118 118),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,(R u127 Z3299 127)⟩,⟨⟨Z689,(R Z5430 u90 90),Z689,Z689⟩,⟨Z1856,(R (R Z6726 u68 68) u108 108),Z1856,Z1856⟩,⟨(R Z2695 u84 84),Z7622,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3649⟩,⟨⟨(R u24 Z975 24),(R Z5754 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z6864 u68 68) u108 108),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u113 Z2958 113),(R Z7746 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4852 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z1430 76),Z6148,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u48 Z2254 48),(R Z7113 u108 108),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3201⟩,⟨⟨(R u65 Z446 65),(R Z5159 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1734,Z6566,Z1734,Z1734⟩,⟨(R u113 Z2534 113),(R Z7378 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3372⟩,⟨⟨Z718,(R (R Z5533 u90 90) u102 102),Z718,Z718⟩,⟨(R Z1922 u102 102),(R Z6769 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2764,Z7648,Z2764,Z2764⟩,Z3699⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),(R Z5802 u102 102),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2113,Z6891,Z2113,Z2113⟩,⟨(R Z3013 u90 90),(R Z7764 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R (R Z4754 u8 8) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4874 u8 8) u72 72) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1500,Z6284,Z1500,Z1500⟩,⟨Z2347,(R Z7135 u118 118),Z2347,Z2347⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z510 u90 90),(R (R Z5228 u84 84) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1798,(R Z6624 u118 118),Z1798,Z1798⟩,⟨(R u49 Z2595 49),Z7441,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3517⟩,⟨⟨(R u79 Z751 79),(R Z5608 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1940,(R Z6815 u68 68),Z1940,Z1940⟩,⟨(R u127 Z2847 127),(R Z7692 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3767⟩,⟨⟨(R u24 Z1200 24),Z5852,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2142,(R Z6977 u108 108),Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R Z7809 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R (R (R Z4775 u8 8) u72 72) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5060 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1536,Z6348,Z1536,Z1536⟩,⟨Z2384,(R (R Z7165 u108 108) u118 118),Z2384,Z2384⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z5266 u84 84),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1826,(R Z6688 u108 108),Z1826,Z1826⟩,⟨Z2656,(R Z7586 u118 118),Z2656,Z2656⟩,Z3613⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),Z5692,(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨Z2010,(R Z6838 u68 68),Z2010,Z2010⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7726 u108 108),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3842⟩,⟨⟨Z1294,(R Z6020 u68 68),Z1294,Z1294⟩,⟨Z2168,(R Z7011 u108 108),Z2168,Z2168⟩,⟨Z3099,(R (R Z7844 u108 108) u118 118),Z3099,Z3099⟩,(R (R Z4807 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4831 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1394,(R Z6096 u118 118),Z1394,Z1394⟩,⟨Z2229,(R Z7066 u118 118),Z2229,Z2229⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z343 79),(R Z5129 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1656 u88 88),Z6534,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2511 49),Z7355,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3322⟩,⟨⟨Z695,Z5493,Z695,Z695⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6735 u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2699 u84 84),Z7629,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3665⟩,⟨⟨(R u24 Z987 24),Z5768,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2083,(R (R Z6872 u68 68) u118 118),Z2083,Z2083⟩,⟨Z2978,Z7751,Z2978,Z2978⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4857 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1452,Z6160,Z1452,Z1452⟩,⟨Z2303,(R Z7123 u108 108),Z2303,Z2303⟩,Z3213⟩,⟨⟨(R u65 Z452 65),Z5170,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1759 u102 102),Z6588,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2543 49),(R Z7389 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3380⟩,⟨⟨Z722,(R Z5545 u90 90),Z722,Z722⟩,⟨Z1928,(R (R Z6774 u68 68) u108 108),Z1928,Z1928⟩,⟨(R Z2776 u22 22),(R Z7662 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3719⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5809 u102 102),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2125,Z6900,Z2125,Z2125⟩,⟨(R Z3017 u90 90),(R Z7768 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R (R Z4759 u8 8) u72 72) u102 102)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4886 u8 8) u72 72),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1506,Z6308,Z1506,Z1506⟩,⟨(R u48 Z2351 48),(R Z7143 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5240 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1813,(R Z6656 u108 108),Z1813,Z1813⟩,⟨(R u49 Z2610 49),Z7450,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3525⟩,⟨⟨(R u79 Z755 79),Z5653,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1944,(R Z6819 u68 68),Z1944,Z1944⟩,⟨Z2859,Z7698,Z2859,Z2859⟩,Z3793⟩,⟨⟨Z1236,Z5872,Z1236,Z1236⟩,⟨Z2146,Z6984,Z2146,Z2146⟩,⟨Z3071,(R Z7815 u118 118),Z3071,Z3071⟩,(R (R (R Z4779 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5064 u84 84) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1546 86),Z6428,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2397 u112 112),Z7171,(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u15 Z621 15),(R Z5275 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1830,Z6700,Z1830,Z1830⟩,⟨Z2667,Z7590,Z2667,Z2667⟩,Z3618⟩,⟨⟨Z936,Z5716,Z936,Z936⟩,⟨Z2029,(R Z6842 u68 68),Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R Z7730 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3858⟩,⟨⟨Z1301,Z6040,Z1301,Z1301⟩,⟨Z2172,Z7015,Z2172,Z2172⟩,⟨Z3110,(R (R Z7848 u108 108) u118 118),Z3110,Z3110⟩,(R (R Z4812 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4840 u8 8) u72 72) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1401,Z6112,Z1401,Z1401⟩,⟨(R Z2238 u108 108),(R Z7080 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3175⟩,⟨⟨Z406,(R Z5139 u102 102),Z406,Z406⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6542,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2519 49),Z7359,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3327⟩,⟨⟨Z707,(R Z5520 u90 90),Z707,Z707⟩,⟨Z1885,(R Z6741 u68 68),Z1885,Z1885⟩,⟨(R u49 Z2719 49),Z7635,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩,⟨⟨(R Z1046 u22 22),Z5777,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2095,(R (R (R Z6876 u68 68) u108 108) u118 118),Z2095,Z2095⟩,⟨Z2990,Z7755,Z2990,Z2990⟩,(R Z4611 u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4862 u8 8) u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1480,Z6168,Z1480,Z1480⟩,⟨Z2326,Z7127,Z2326,Z2326⟩,Z3222⟩,⟨⟨(R Z483 u12 12),Z5186,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1765,Z6604,Z1765,Z1765⟩,⟨(R u49 Z2549 49),(R Z7395 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3418⟩,⟨⟨(R u79 Z742 79),(R (R Z5554 u90 90) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1932,(R Z6778 u68 68),Z1932,Z1932⟩,⟨Z2806,(R Z7678 u108 108),Z2806,Z2806⟩,Z3758⟩,⟨⟨Z1174,Z5826,Z1174,Z1174⟩,⟨Z2134,(R Z6930 u118 118),Z2134,Z2134⟩,⟨(R u63 Z3036 63),Z7781,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4891 u8 8) u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1513,Z6328,Z1513,Z1513⟩,⟨(R u48 Z2360 48),Z7151,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5249 u84 84) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1818,Z6672,Z1818,Z1818⟩,⟨(R u113 Z2624 113),Z7465,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3557⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5663 u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1989,(R Z6830 u68 68),Z1989,Z1989⟩,⟨(R u24 Z2875 24),Z7709,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3810⟩,⟨⟨Z1274,(R Z5960 u68 68),Z1274,Z1274⟩,⟨Z2150,Z6993,Z2150,Z2150⟩,⟨Z3087,(R Z7828 u118 118),Z3087,Z3087⟩,(R (R (R Z4799 u8 8) u72 72) u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5072 u84 84),Z247,Z247⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6444 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7305 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z646 79),(R Z5292 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1834,(R Z6712 u118 118),Z1834,Z1834⟩,⟨Z2673,Z7594,Z2673,Z2673⟩,Z3633⟩,⟨⟨Z941,(R Z5722 u102 102),Z941,Z941⟩,⟨(R u48 Z2035 48),(R Z6847 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2940 113),(R Z7736 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3863⟩,⟨⟨Z1341,Z6062,Z1341,Z1341⟩,⟨Z2182,(R Z7020 u118 118),Z2182,Z2182⟩,(R Z3120 u108 108),(R (R (R Z4816 u8 8) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4847 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1409,Z6132,Z1409,Z1409⟩,⟨Z2245,(R Z7102 u108 108),Z2245,Z2245⟩,Z3195⟩,⟨⟨(R u65 Z434 65),Z5147,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6556,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R Z7368 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3353⟩,⟨⟨Z713,(R Z5526 u90 90),Z713,Z713⟩,⟨Z1913,(R Z6747 u68 68),Z1913,Z1913⟩,⟨(R u113 Z2744 113),Z7642,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3690⟩,⟨⟨(R u86 Z1053 86),(R Z5796 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2107,(R (R Z6881 u68 68) u118 118),Z2107,Z2107⟩,⟨Z3002,(R Z7759 u108 108),Z3002,Z3002⟩,Z4721⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4869 u8 8) u72 72) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1495,Z6264,Z1495,Z1495⟩,⟨Z2338,Z7131,Z2338,Z2338⟩,(R Z3227 u118 118)⟩,⟨⟨Z492,(R (R Z5224 u84 84) u90 90),Z492,Z492⟩,⟨Z1788,Z6616,Z1788,Z1788⟩,⟨(R u113 Z2575 113),Z7416,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3465⟩,⟨⟨(R u79 Z746 79),(R Z5571 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1936,(R Z6786 u68 68),Z1936,Z1936⟩,⟨(R u127 Z2837 127),(R Z7683 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3762⟩,⟨⟨(R Z1180 u88 88),Z5841,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2138,(R Z6969 u118 118),Z2138,Z2138⟩,⟨(R u127 Z3050 127),Z7795,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R (R Z4771 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4901 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1529,Z6338,Z1529,Z1529⟩,⟨(R u48 Z2364 48),Z7159,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z603 76),(R Z5261 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1822,(R Z6680 u108 108),Z1822,Z1822⟩,⟨(R u113 Z2635 113),Z7568,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3575⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5674 u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2004,(R (R Z6834 u68 68) u108 108),Z2004,Z2004⟩,⟨Z2902,(R Z7716 u118 118),Z2902,Z2902⟩,Z3817⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R Z5992 u68 68),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2154,Z6998,Z2154,Z2154⟩,⟨Z3094,(R (R Z7835 u108 108) u118 118),Z3094,Z3094⟩,(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z5105 u90 90),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6504,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2466 48),Z7340,(R u48 Z2466 48),(R u48 Z2466 48)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z660 79),(R Z5301 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1838,(R Z6720 u68 68),Z1838,Z1838⟩,⟨Z2684,Z7609,Z2684,Z2684⟩,Z3641⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5741,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2053 u8 8),(R (R Z6854 u68 68) u118 118),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u113 Z2952 113),Z7741,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3873⟩,⟨⟨Z1370,Z6072,Z1370,Z1370⟩,⟨Z2187,(R (R Z7029 u108 108) u118 118),Z2187,Z2187⟩,(R u63 Z3127 63),(R (R (R Z4820 u8 8) u72 72) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23315 ok23315)
