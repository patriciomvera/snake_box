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
private def s30949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 990899677409542212) (lf 57349)) (node (lf 133053390676114) (lf 138546787221556) (lf 133053390676114) (lf 133053390676114)) (node (lf 133605361344659) (lf 108864469663814) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147447) (lf 8560172037099036901396) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246859) (lf 1117010363385823267) (lf 120953527566424) (lf 10537246859)) (node (lf 68723570860085) (lf 1117009263874179148) (lf 68723570860085) (lf 68723570860085)) (node (lf 67626072694859) (lf 1098959680723648520) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 945847188461338662) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 116561118134336) (lf 12550627467) (lf 12550627467)) (node (lf 127007486189767) (lf 1004413776973873164) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990851) (lf 111056580591624) (lf 1990851) (lf 1990851)) (node (lf 3260681) (lf 891810588660383794) (lf 3260681) (lf 3260681))) (node (node (lf 1368103) (lf 7822284264148849655836) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 1004410480452206634) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314358860) (lf 7674728317161321299980) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3547567) (lf 9003002001051137835064) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3219847) (lf 990900775847395398) (lf 1597587)) (node (lf 31339772796967) (lf 8043645209526441345082) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158293) (lf 114362027802704) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122649) (lf 9002956945263654748180) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14161191059) (lf 138548935098396) (lf 14161191059) (lf 14161191059)) (node (lf 16980091037) (lf 9150548947436481200212) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 990885382684229640) (lf 6241869909) (lf 6241869909)) (node (lf 1007727) (lf 8117414162626811232298) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 14362001484) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 860288693830090772) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1044956066809085960) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 945853784188928050) (lf 3522845) (lf 3522845))) (node (node (lf 1515687) (lf 9150539909450900865052) (lf 1515687) (lf 1515687)) (node (lf 61028197556295) (lf 1004410480989077554) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 936825694213242892) (lf 1974385) (lf 1974385)) (node (lf 3293515) (lf 909830484728037436) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 1597492) (lf 1044946171204403274) (lf 11208351879)) (node (lf 11511308769138242404404) (lf 9298059838636526469184) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 134704470319253) (lf 14966161496) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153058410315284712) (lf 9002812839971183280166) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14295474325) (lf 13422362676) (lf 14295474325) (lf 14295474325)) (node (lf 9445602264933595545760) (lf 105015708942344) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139103053766813) (lf 891813885987192840) (lf 139103053766813) (lf 139103053766813)) (node (lf 1827007) (lf 945849387484594218) (lf 1827007) (lf 1827007))) (node (node (lf 8117414155484147122316) (lf 131955757547606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333745161) (lf 1098983322371915796) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196222757368004680) (lf 6936723446222775697420) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244337) (lf 8560136028093227171896) (lf 3244337) (lf 3244337))) (node (node (lf 102816082649227) (lf 864786791067549742) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436465229) (lf 105015709368376) (lf 5436465229) (lf 5436465229)) (node (lf 7986896947) (lf 6936723450620822208532) (lf 7986896947) (lf 7986896947)) (node (lf 3178841) (lf 1098981670956761148) (lf 3178841) (lf 3178841)))) (node (node (node (lf 5033517067) (lf 107214597963828) (lf 1098992666073038928) (lf 5033517067)) (node (lf 94902964506261946789871642) (lf 9298276011418640646208) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1108007568553951430) (lf 846753699786227720) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 8560172046994641551398) (lf 16846315739) (lf 16846315739))) (node (node (lf 10738647188) (lf 119858981978166) (lf 10738647188) (lf 10738647188)) (node (lf 97926090784102505085681668) (lf 860268902083624972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585337443753328672) (lf 891820483057057800) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 17249018097) (lf 7748479285549995622450) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237135) (lf 85767007666204) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 122606687289382) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 7453313345080875483148) (lf 7315742763) (lf 7315742763)) (node (lf 3211577) (lf 909828285704781880) (lf 3211577) (lf 3211577))) (node (node (lf 7583834159) (lf 102259682132020) (lf 7583834159) (lf 7583834159)) (node (lf 1728595) (lf 1004411581708681284) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 6936804515414115024916) (lf 66528305913909) (lf 66528305913909)) (node (lf 3195235) (lf 9002920942854914785348) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 548869) (lf 3178869) (lf 1098986069003436100) (lf 548869)) (node (lf 33538661834773) (lf 7379562420672666271798) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206032956583854226) (lf 122608834936902) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 9002902902068126203924) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 95667980976156) (lf 134148204101720) (lf 13892706443)) (node (lf 68723839311901) (lf 1135024762163740748) (lf 68723839311901) (lf 68723839311901)) (node (lf 138003542139091) (lf 945847186716147720) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719037) (lf 990883184735125542) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 136352327729216) (lf 1286173) (lf 1286173)) (node (lf 127007083520135) (lf 1004423672578670604) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047258181) (lf 945870276460675080) (lf 7047258181) (lf 7047258181)) (node (lf 3195149) (lf 7674755359649806499890) (lf 3195149) (lf 3195149))) (node (node (lf 56628540137479) (lf 9150449837458353291292) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535388872717) (lf 1004418177033715754) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 882782500026875916) (lf 7584210991) (lf 7584210991)) (node (lf 3260741) (lf 7453367414664683094076) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 8560280150977884684358) (lf 4630585349)) (node (lf 135802102669491) (lf 900822185156345914) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972254741) (lf 115461539430482) (lf 48933972254741) (lf 48933972254741)) (node (lf 66527500640313) (lf 8560280123490093989908) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161240211) (lf 105564793733166) (lf 14161240211) (lf 14161240211)) (node (lf 516155) (lf 9298276022413756923988) (lf 516155) (lf 516155)) (node (lf 51133398294557) (lf 882803388063301640) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 882798991359115306) (lf 2105583) (lf 2105583))) (node (node (lf 88521223348365) (lf 16912449612) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745223) (lf 1004410478975811604) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 1099005860212703240) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 990889780731117618) (lf 3211559) (lf 3211559))) (node (node (lf 15570763942) (lf 9298140883638609985564) (lf 15570763942) (lf 15570763942)) (node (lf 114912858300615) (lf 122607492595762) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194641) (lf 9002947933666353479692) (lf 7584194641) (lf 7584194641)) (node (lf 3457359) (lf 9002920938456868274236) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 990902975944425546) (lf 13356032135)) (node (lf 12953526455) (lf 1080969471202000960) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 122610311331932) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315186360) (lf 9002839861568947552294) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237139) (lf 14362001460) (lf 1237139) (lf 1237139)) (node (lf 565315) (lf 122608700391432) (lf 565315) (lf 565315)) (node (lf 1135028616763703452) (lf 101162317971464) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067569) (lf 990885383758381098) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 136354072559706) (lf 221207) (lf 221207)) (node (lf 128107132035269) (lf 860285396503117862) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 8560036924712169029644) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227955) (lf 7453367412465659838520) (lf 3227955) (lf 3227955))) (node (node (lf 1400973) (lf 9298113871936450363438) (lf 1400973) (lf 1400973)) (node (lf 5436448841) (lf 1004413780195098684) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 6936741465019331723284) (lf 16443662547) (lf 16443662547)) (node (lf 3359067) (lf 1044938474891575356) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13624254603) (lf 107214598144054) (lf 1044949470007853136) (lf 13624254603)) (node (lf 103916399648939) (lf 7896161336625625464904) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798001593970114710) (lf 936825693675814920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 8117459196424061763622) (lf 16846119099) (lf 16846119099))) (node (node (lf 12349341844) (lf 105565599039546) (lf 12349341844) (lf 12349341844)) (node (lf 116561655931074) (lf 860280996711710732) (lf 116561655931074) (lf 116561655931074)) (node (lf 876645) (lf 990899676335603720) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 7305793456577180106802) (lf 3162371) (lf 3162371))) (node (node (lf 1826959) (lf 819740899189112860) (lf 1826959) (lf 1826959)) (node (lf 1053962173398212802) (lf 1044957720237375526) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 8560117989505461846028) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 7748569360841078079544) (lf 3359035) (lf 3359035))) (node (node (lf 1466419) (lf 900825483422728244) (lf 1466419) (lf 1466419)) (node (lf 50033618214931) (lf 945863686705791044) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434528969722038816768052) (lf 7453331363877431509012) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3342691) (lf 8560226106682844512324) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 7748569368537659473990) (lf 155659)) (node (lf 64325524332597) (lf 9298023804341949300790) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972369477) (lf 111063492919370) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880247) (lf 909808495837659156) (lf 16577880247) (lf 16577880247))) (node (node (lf 927837190347636870) (lf 105563585773596) (lf 1099005860212736104) (lf 927837190347636870)) (node (lf 106115557187741) (lf 1117024657037197388) (lf 106115557187741) (lf 106115557187741)) (node (lf 138003407855819) (lf 1098969576328445960) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975676) (lf 7305712387385840779306) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51129237020685) (lf 116561655005256) (lf 51129237020685) (lf 51129237020685)) (node (lf 7896134315035445444742) (lf 122604942622732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1098992666072973320) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 8560199075189475590194) (lf 3326221) (lf 3326221))) (node (node (lf 10847144912192639614982) (lf 9298059818845317169180) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625468997) (lf 1044940128319766570) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194319) (lf 891789699281633292) (lf 16175194319) (lf 16175194319)) (node (lf 3211591) (lf 8560172059089269456956) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1098987168515063878) (lf 1105927)) (node (lf 9076653869361651925142) (lf 1116994970222952506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672045589) (lf 122609640243282) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643491687329514818043960) (lf 9003056024455457079316) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 29139004465171) (lf 117659421818926) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564859) (lf 9298276037806919712880) (lf 1564859) (lf 1564859)) (node (lf 6241820701) (lf 945853783786012680) (lf 6241820701) (lf 6241820701)) (node (lf 2056431) (lf 8560181056392919564330) (lf 2056431) (lf 2056431))) (node (node (lf 103914386137229) (lf 136353267253326) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874309) (lf 1004418175557320724) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 7305577262904345001996) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 9003001997752602951730) (lf 3326247) (lf 3326247))) (node (node (lf 10994736874783047434250) (lf 864786790262145070) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858267791) (lf 1044957721042681906) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419314385) (lf 1044912086343942156) (lf 141303419314385) (lf 141303419314385)) (node (lf 3162451) (lf 936852083834486844) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188989884648439812) (lf 14631329882) (lf 945870276863344720) (lf 1188989884648439812)) (node (lf 16711622839) (lf 9150512907644345892928) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653250196) (lf 127558314983528) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615723) (lf 7674692302657953431590) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159251) (lf 16912449588) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 122610311200776) (lf 1614019) (lf 1614019)) (node (lf 1827035) (lf 909830483788398600) (lf 1827035) (lf 1827035)) (node (lf 1056889) (lf 7305739413381651562546) (lf 1056889) (lf 1056889))) (node (node (lf 1319063) (lf 138555109113976) (lf 1319063) (lf 1319063)) (node (lf 127557309112518) (lf 882810541465698342) (lf 127557309112518) (lf 127557309112518)) (node (lf 15638257865) (lf 8560054939110678544396) (lf 15638257865) (lf 15638257865)) (node (lf 3424565) (lf 8560172056890246201400) (lf 3424565) (lf 3424565))) (node (node (lf 1433647) (lf 837769590141796404) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220488) (lf 1004423675799896124) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16846315731) (lf 7231925398996240449556) (lf 16846315731) (lf 16846315731)) (node (lf 3375457) (lf 891820484265033796) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624369291) (lf 116561319460940) (lf 1044950569250914386) (lf 13624369291)) (node (lf 9224227824150620029082) (lf 9150548940839411433544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385289) (lf 1044912086343319560) (lf 5973385289) (lf 5973385289)) (node (lf 68727329366109) (lf 7674755353052736733222) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107127827) (lf 116560715481146) (lf 6107127827) (lf 6107127827)) (node (lf 47834058006599) (lf 860288693293219852) (lf 47834058006599) (lf 47834058006599)) (node (lf 942187) (lf 909835981346619400) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 882803389405626418) (lf 3285391) (lf 3285391))) (node (node (lf 270365) (lf 837755297698627612) (lf 270365) (lf 270365)) (node (lf 8634058124478159274122) (lf 1098983323579875366) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 7453331359479384997900) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522875) (lf 936849884811231288) (lf 3522875) (lf 3522875))) (node (node (lf 92487031319405306755432466) (lf 1135012667535654964) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438020455122562727954) (lf 1004423676336767044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664576213) (lf 8117414150532183326740) (lf 139104664576213) (lf 139104664576213)) (node (lf 3260777) (lf 8560235113882099269700) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 936857581392625734) (lf 1204359)) (node (lf 11363716799950966136882) (lf 9298276005921082507318) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327672045651) (lf 1044957722653294666) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 936830093601931284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 117658213859356) (lf 5570453523) (lf 5570453523)) (node (lf 139100906021021) (lf 9150666037728258162766) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224371956933029675162) (lf 891806189405683720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609204125884) (lf 6936804527508742930474) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127663781805736280084) (lf 136352864600136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 1004393986301149204) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 120952453791752) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 8117504239017405317170) (lf 3293461) (lf 3293461))) (node (node (lf 12282290311) (lf 1116978477548535836) (lf 12282290311) (lf 12282290311)) (node (lf 100344827939109294114947140) (lf 1098983323848310826) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 8560199054298754662412) (lf 16040911055) (lf 16040911055)) (node (lf 3162443) (lf 891816086218522684) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 11677491246) (lf 936859780415881290) (lf 4764803079)) (node (lf 35737953558581) (lf 9298239979323086733370) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007206611) (lf 122610311200856) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554745) (lf 765703203366191142) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840616371454885892) (lf 138550143057966) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362575929) (lf 122605478772744) (lf 4362575929) (lf 4362575929)) (node (lf 68725718556701) (lf 97863783038984) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 8560226092389193351210) (lf 2023647) (lf 2023647))) (node (node (lf 6936696433977169445004) (lf 131955623329876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259970569) (lf 1044940126843371540) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 666609716570521612) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309867) (lf 7453331383668640809016) (lf 3309867) (lf 3309867))) (node (node (lf 15772016811) (lf 819750794793762862) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092566125265038) (lf 860290895269298232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663492304) (lf 990868891083964428) (lf 140753663492304) (lf 140753663492304)) (node (lf 3293523) (lf 945859283089244220) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1138699) (lf 107212853313564) (lf 9002956978249003581520) (lf 1138699)) (node (lf 16711688377) (lf 8855419045659984740416) (lf 16711688377) (lf 16711688377)) (node (lf 48934106488855) (lf 134155384815724) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599027) (lf 846767996659007526) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 12214435894) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 12818677768) (lf 1613893) (lf 1613893)) (node (lf 8657805401) (lf 990895278289027080) (lf 8657805401) (lf 8657805401)) (node (lf 1056833) (lf 9002839868166017318962) (lf 1056833) (lf 1056833))) (node (node (lf 1269911) (lf 819740897712701468) (lf 1269911) (lf 1269911)) (node (lf 50032947060747) (lf 909832139229970470) (lf 50032947060747) (lf 50032947060747)) (node (lf 16712016073) (lf 8560090967907697573900) (lf 16712016073) (lf 16712016073)) (node (lf 3424567) (lf 891813887195267128) (lf 3424567) (lf 3424567))) (node (node (lf 1071961176664260774) (lf 1080963973643681844) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131955422773448) (lf 122608163848252) (lf 131955422773448) (lf 131955422773448)) (node (lf 2007157) (lf 801722103438393364) (lf 2007157) (lf 2007157)) (node (lf 3490145) (lf 909834882774548548) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1206980094170578948) (lf 138551552344140) (lf 1044950569519480914) (lf 1206980094170578948)) (node (lf 35738222026805) (lf 9298276015816687157320) (lf 35738222026805) (lf 35738222026805)) (node (lf 1794139) (lf 891794094777597960) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 8117504232420335550502) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 138550948364346) (lf 12550643867) (lf 12550643867)) (node (lf 98531217785703672605851654) (lf 882810539720867852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 1044943972181000200) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 9002893911361545863218) (lf 3350935) (lf 3350935))) (node (node (lf 1581217) (lf 9297996768450533867548) (lf 1581217) (lf 1581217)) (node (lf 51132458688581) (lf 1004403883382341674) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314408036) (lf 8560136003903971360780) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408193) (lf 101162318233656) (lf 3408193) (lf 3408193))) (node (node (lf 133603213598867) (lf 116553870311476) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605361361107) (lf 122608700719172) (lf 133605361361107) (lf 133605361361107)) (node (lf 138554908754132) (lf 7453367392674450538516) (lf 138554908754132) (lf 138554908754132)) (node (lf 3195245) (lf 1044942872669519940) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 9003002007648207601732) (lf 90117)) (node (lf 1089973376620322962) (lf 1135023662652096564) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8929206034056162730178) (lf 122608834773062) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986798647) (lf 882786898073387028) (lf 7986798647) (lf 7986798647))) (node (node (lf 10470137994) (lf 1135026965952036954) (lf 1098999263142838360) (lf 10470137994)) (node (lf 68723570860061) (lf 1135023662652096588) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696388745191374874) (lf 846767993437601800) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067245757) (lf 990883183661350950) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111115) (lf 117660629778496) (lf 14698111115) (lf 14698111115)) (node (lf 113812943986823) (lf 1004418175020449804) (lf 113812943986823) (lf 113812943986823)) (node (lf 133056612319426) (lf 990902974870536200) (lf 133056612319426) (lf 133056612319426)) (node (lf 3293449) (lf 8117459203021131530290) (lf 3293449) (lf 3293449))) (node (node (lf 30239724199943) (lf 7896071240443822080028) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551710733) (lf 1004411579963850794) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 882782498684698636) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 1044936275868319800) (lf 3178821) (lf 3178821)))) (node (node (node (lf 106662426919046) (lf 3375485) (lf 1044943972181147718) (lf 106662426919046)) (node (lf 93694038668630720082395158) (lf 8855301948771138011194) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133264076869) (lf 122609505861712) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306077785) (lf 1044916484390453268) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013723795) (lf 11677368366) (lf 12013723795) (lf 12013723795)) (node (lf 1135012671898730652) (lf 9150566961834990714964) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6241869901) (lf 1044928579017981960) (lf 6241869901) (lf 6241869901)) (node (lf 14093889000144529899582) (lf 8560136020396645777450) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 103914386186389) (lf 14630469708) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933703852103) (lf 860290892853379092) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 120953527566344) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 8117513246216660074546) (lf 3359007) (lf 3359007))) (node (node (lf 1908903) (lf 9298113862040845713436) (lf 1908903) (lf 1908903)) (node (lf 43435743043599) (lf 1004413779524010034) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211053) (lf 8117504218126684389388) (lf 7584211053) (lf 7584211053)) (node (lf 3391821) (lf 8117477222917199183932) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 111057922883658) (lf 13355835527)) (node (lf 1405189058262908980) (lf 927847081589702720) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 134705007206597) (lf 134153237332056) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445854497302812360888) (lf 6936804525309719674918) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 116558702747794) (lf 622644) (lf 116558702747794) (lf 116558702747794)) (node (lf 1153027620231151776) (lf 105015977410568) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 139103053717661) (lf 936849882931986440) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445859000902036996286) (lf 990885382684606506) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615890572) (lf 136353804124246) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 114912455614661) (lf 1099000914557960212) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196226605860044872) (lf 7305658327697637818380) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326257) (lf 846777892263657528) (lf 3326257) (lf 3326257))) (node (node (lf 129204361715851) (lf 8855301942174068244526) (lf 129204361715851) (lf 129204361715851)) (node (lf 5436465225) (lf 1098983324787834936) (lf 5436465225) (lf 5436465225)) (node (lf 7718199347) (lf 8560036929110215540756) (lf 7718199347) (lf 7718199347)) (node (lf 3211609) (lf 8560280145480326545468) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9597722763) (lf 13086851124) (lf 8560280156475442823248) (lf 9597722763)) (node (lf 94905178124558541550665770) (lf 1117002666804346952) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 999917328870719638) (lf 882782497342062600) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 882796793678037030) (lf 16846315707) (lf 16846315707))) (node (node (lf 101165808402580) (lf 131953610063926) (lf 101165808402580) (lf 101165808402580)) (node (lf 97926681079912863791333380) (lf 1004384090159480844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585337443753263136) (lf 909834881834975240) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 17249018049) (lf 846774592386596914) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564823) (lf 981870486713958428) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 990896932522786854) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 7674674273965792755724) (lf 7181262891) (lf 7181262891)) (node (lf 3277113) (lf 8117477220718175928376) (lf 3277113) (lf 3277113))) (node (node (lf 167133284139054) (lf 954865381221548084) (lf 167133284139054) (lf 167133284139054)) (node (lf 50033618231379) (lf 909834889686761540) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 9002839851673342902292) (lf 68727329169461) (lf 68727329169461)) (node (lf 3228003) (lf 7748569367438147846212) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 90119) (lf 3277173) (lf 7674755370644922777670) (lf 90119)) (node (lf 64325524299827) (lf 864791189114060854) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929206034056095482002) (lf 1099000917913403462) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 7674755343157132083220) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 10469408796) (lf 1044956067077619804) (lf 11745222791)) (node (lf 68723570810909) (lf 1080983764853276748) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510733439131) (lf 91265370996744) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224522429) (lf 1044926380263669798) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15944730714125) (lf 138551351017536) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 1044940126306500620) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 114355115524104) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 7748542335944778924082) (lf 3244301) (lf 3244301))) (node (node (lf 10846928735012479320070) (lf 9298023790048298139676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59929625501773) (lf 105014769680426) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449731119) (lf 9002893890470824935436) (lf 7449731119) (lf 7449731119)) (node (lf 3293509) (lf 7674728343549600366652) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 990900776921169990) (lf 1409392645)) (node (lf 135801968418983) (lf 9298059835337991585850) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610133) (lf 122609640079442) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950943320) (lf 990873289130475540) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161436819) (lf 109962840309806) (lf 14161436819) (lf 14161436819)) (node (lf 516151) (lf 9150566962934502342742) (lf 516151) (lf 516151)) (node (lf 68725718605853) (lf 891810587452260360) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 8560172049193664806954) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638229) (lf 116562057658446) (lf 103914654638229) (lf 103914654638229)) (node (lf 48933166964745) (lf 1004411578487455764) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 134148204101640) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 1044932977064869938) (lf 3227943) (lf 3227943))) (node (node (lf 1400875) (lf 9298275991627431346204) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 990896933328093234) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584161873) (lf 8560235083095773691916) (lf 7584161873) (lf 7584161873)) (node (lf 3490127) (lf 936852082492309564) (lf 3490127) (lf 3490127)))) (node (node (node (lf 891803995751956615) (lf 1597516) (lf 1044946171472969802) (lf 891803995751956615)) (node (lf 12953526455) (lf 1116998268757835840) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653364932) (lf 1098999268176199772) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058410180968632) (lf 7231970444888118886438) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1237127) (lf 14630469684) (lf 1237127) (lf 1237127)) (node (lf 581699) (lf 122609103093768) (lf 581699) (lf 581699)) (node (lf 138553297944732) (lf 1098979471933243400) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056893) (lf 1044928579286925354) (lf 1056893) (lf 1056893))) (node (node (lf 188431) (lf 138553095848026) (lf 188431) (lf 188431)) (node (lf 1044949476249747652) (lf 860288695038050342) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175145191) (lf 747674511205515276) (lf 16175145191) (lf 16175145191)) (node (lf 3309875) (lf 7674728341350577111096) (lf 3309875) (lf 3309875))) (node (node (lf 12684976269) (lf 8855419035764380090414) (lf 12684976269) (lf 12684976269)) (node (lf 62127843418185) (lf 945860937725395004) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443662515) (lf 8560054943508725055508) (lf 16443662515) (lf 16443662515)) (node (lf 3391835) (lf 9003056046445689634876) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11476787339) (lf 107215269232704) (lf 9003056057440805912656) (lf 11476787339)) (node (lf 103916399648923) (lf 9150539933640156676168) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401685) (lf 945832893064773640) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 8560181054193896308774) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (node (lf 13423386818) (lf 1004396184787566604) (lf 13423386818) (lf 13423386818)) (node (lf 876647) (lf 1044942872669356040) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 7453367409167124955186) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627507527822) (lf 9297978754052024352796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 981897982089117834) (lf 91266713378854) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 828739304498331660) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 936849883469054008) (lf 3391803) (lf 3391803))) (node (node (lf 32439284441139) (lf 105558217064500) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222141603906) (lf 1004418178778546244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676543674628493180980) (lf 7674692292762348781588) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3178857) (lf 936856481880997956) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 936857580050448454) (lf 286739)) (node (lf 64325255864341) (lf 900819986133090358) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610195) (lf 122609103208522) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781975) (lf 9002920916466635718676) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 109961632350236) (lf 1204243) (lf 1204243)) (node (lf 139101174472891) (lf 1135039055815114828) (lf 139101174472891) (lf 139101174472891)) (node (lf 120410684874907) (lf 801734195516096520) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345000124) (lf 7674647268860702900266) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569877) (lf 117661166649416) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486430125394151096454) (lf 1098983321835044876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 115454627168264) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 9002920932959310135346) (lf 3178773) (lf 3178773))) (node (node (lf 12282355879) (lf 954848888547278876) (lf 12282355879) (lf 12282355879)) (node (lf 51132458639373) (lf 1044957720505810986) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 7674755338759085572108) (lf 16175194287) (lf 16175194287)) (node (lf 3260743) (lf 882808888305942588) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 936859779073704010) (lf 1006706695)) (node (lf 9076653869361651826838) (lf 1135009369000869946) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 1098993770618060882) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445145505848) (lf 1098959680724369428) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46732801187861) (lf 119858445107246) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564855) (lf 122608700391487) (lf 1564855) (lf 1564855)) (node (lf 8389369933) (lf 97862440861704) (lf 8389369933) (lf 8389369933)) (node (lf 2056415) (lf 909820589123387434) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 138552290541646) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120437257) (lf 105013293285396) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 7453151215494289850380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 9003056040948131495986) (lf 3162411) (lf 3162411))) (node (node (lf 10994736881380117200906) (lf 1080959575597154350) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532684431) (lf 105015306715186) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541480) (lf 76973062422540) (lf 140753663541480) (lf 140753663541480)) (node (lf 3195219) (lf 9002947960054632546364) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1188989884648439812) (lf 16107724912) (lf 8117513262709334491216) (lf 1188989884648439812)) (node (lf 16711622839) (lf 9298086860234290741312) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 1099005865245966440) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 846767995316830246) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 102266795671606) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 127556167467016) (lf 1630403) (lf 1630403)) (node (lf 1827031) (lf 936852081955274760) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 7674674294856513683506) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 6862972507520915324956) (lf 1319055) (lf 1319055)) (node (lf 127557309112516) (lf 1004410480183771174) (lf 127557309112516) (lf 127557309112516)) (node (lf 136905372803273) (lf 765688909715030028) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506485) (lf 882806689282687032) (lf 3506485) (lf 3506485))) (node (node (lf 3154468903) (lf 864791188308672564) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595529) (lf 1044940129527726140) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846315699) (lf 7305712375291212873748) (lf 16846315699) (lf 16846315699)) (node (lf 3408225) (lf 8560181070686570725444) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13624500363) (lf 117660831105100) (lf 115455969394770) (lf 13624500363)) (node (lf 9224227824150619963546) (lf 9298122893429356281928) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901717) (lf 76973061799944) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366077) (lf 8560199068592405823526) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 117660227125306) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 1004403881369075724) (lf 47834057990151) (lf 47834057990151)) (node (lf 876611) (lf 936857579513495560) (lf 876611) (lf 876611)) (node (lf 3293443) (lf 8117450195821876772914) (lf 3293443) (lf 3293443))) (node (node (lf 532513) (lf 7822257242551085383708) (lf 532513) (lf 532513)) (node (lf 44535388921925) (lf 1099000915765919782) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930661) (lf 7674692288364302270476) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178813) (lf 9002947957855609290808) (lf 3178813) (lf 3178813))) (node (node (lf 102816619585683) (lf 109956263641140) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953392339) (lf 1044942878508122180) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 8560136008302017871892) (lf 139104933028053) (lf 139104933028053)) (node (lf 3309929) (lf 945863681135755332) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 9002947965552190685254) (lf 1597575)) (node (lf 93091568025198314593337364) (lf 7379562422871689527354) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995624981) (lf 111063493083210) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 9002947938064399990804) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 119857237147676) (lf 10134659219) (lf 10134659219)) (node (lf 12953559197) (lf 9298276019115222040654) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956933029609626) (lf 936842186350477320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 828755795830571050) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280076) (lf 138551887888456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453701) (lf 860280997248581652) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 127550328864776) (lf 7449927719) (lf 7449927719)) (node (lf 3326229) (lf 8560226096787239862322) (lf 3326229) (lf 3326229))) (node (node (lf 15503646887) (lf 1134992876326453276) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114947084) (lf 1099000916034355242) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 909804097791148044) (lf 16040911023) (lf 16040911023)) (node (lf 3195211) (lf 8117459208518689669180) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617368583) (lf 13087653934) (lf 9002947967751213940810) (lf 2617368583)) (node (lf 66524279136309) (lf 9298276008120105762874) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510330785941) (lf 127556167467096) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303956283625) (lf 7231925408891845099558) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537312403) (lf 12214255668) (lf 10537312403) (lf 10537312403)) (node (lf 96718788228421268288241696) (lf 105014500835336) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718491165) (lf 1098976173398310920) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023615) (lf 936842188229836842) (lf 2023615) (lf 2023615))) (node (node (lf 8117288054694580748428) (lf 136353669906516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333810761) (lf 1044957719029415956) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807751488355205487820872) (lf 8559955859918876213260) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326251) (lf 7674692312553558081592) (lf 3326251) (lf 3326251))) (node (node (lf 12550758539) (lf 8855256906177794457646) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 882810542673657912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 1044912086612508684) (lf 1990771) (lf 1990771)) (node (lf 3342675) (lf 990895278289256508) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1812045835) (lf 981891931620196380) (lf 990906273405534288) (lf 1812045835)) (node (lf 2039993) (lf 9298140903429819285568) (lf 2039993) (lf 2039993)) (node (lf 12618104419557713788950) (lf 666609712007053320) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980599019) (lf 9002857875967457067046) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416376981) (lf 113261912113206) (lf 12416376981) (lf 12416376981)) (node (lf 42336097181701) (lf 14966161416) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241853473) (lf 1044938474622779400) (lf 6241853473) (lf 6241853473)) (node (lf 17249050873) (lf 7231970451485188653106) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 837755296490618908) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 1004413778718703654) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465800) (lf 9002812825677532119052) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506487) (lf 8117459206319666413624) (lf 3506487) (lf 3506487))) (node (node (lf 1071961176664260750) (lf 1135007169977434164) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16107839694) (lf 1098983325056270396) (lf 16107839694) (lf 16107839694)) (node (lf 68727597867093) (lf 8117369114535909539860) (lf 68727597867093) (lf 68727597867093)) (node (lf 3514795) (lf 8117477227315245695044) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1207006482449645572) (lf 981901280086278228) (lf 9003056058540317540434) (lf 1207006482449645572)) (node (lf 35738222026781) (lf 954876376337989708) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398278219) (lf 990873288056143880) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 8560226090190170095654) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 109964048269376) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 1004410478438940684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 108858899480584) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 7453376416366379712562) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 7379562406379015110684) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 860290894329774122) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 846753703007846412) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3440961) (lf 1098979471933505592) (lf 3440961) (lf 3440961))) (node (node (lf 102266796662930) (lf 117653516156980) (lf 102266796662930) (lf 102266796662930)) (node (lf 120410819158163) (lf 1098986074036666436) (lf 120410819158163) (lf 120410819158163)) (node (lf 138555110105300) (lf 7674728321559367811092) (lf 138555110105300) (lf 138555110105300)) (node (lf 3244397) (lf 107759388000324) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 1044942872938086468) (lf 155653)) (node (lf 33538930286643) (lf 1135026961187029044) (lf 33538930286643) (lf 33538930286643)) (node (lf 8043744303020015894674) (lf 1004423676470984774) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 9002893894868871446548) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 1117024657037197347) (lf 127550597431384) (lf 5301985295)) (node (lf 35738221977629) (lf 981902372551442508) (lf 35738221977629) (lf 35738221977629)) (node (lf 12765696388745191309338) (lf 891803990382395400) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105067049149) (lf 1044926379995103270) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698373275) (lf 119859653066816) (lf 14698373275) (lf 14698373275)) (node (lf 127008023060679) (lf 105012756414476) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 1044946171204288520) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 8560181060790966075442) (lf 3326217) (lf 3326217))) (node (node (lf 56628540203047) (lf 8043645193033766928412) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140421) (lf 1004413778987139114) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 8117450174931155845132) (lf 7584211047) (lf 7584211047)) (node (lf 3195205) (lf 1098979471933669432) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3391869) (lf 108858899628102) (lf 872488965)) (node (lf 93696104730989123407855654) (lf 9150449853951027707962) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327672078421) (lf 990906280049344592) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306077753) (lf 81371108933652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 100067235512366) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 9298140914424935563348) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 93465736462344) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 846770195682263082) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230805) (lf 16107044940) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729796874311) (lf 1004406080929234964) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1098999263142838280) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 8560235103986494619698) (lf 3490079) (lf 3490079))) (node (node (lf 15637880999) (lf 9150548916650155622428) (lf 15637880999) (lf 15637880999)) (node (lf 12322920481182758551566) (lf 1004418177570586674) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129722695761) (lf 8560226075896518934540) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359055) (lf 8560199080687033729084) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 13087752250) (lf 1098989367538155594) (lf 11208417415)) (node (lf 1405189058732695606) (lf 963875879145537600) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 121510330671253) (lf 134155384815704) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284664) (lf 7674674288259443916838) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 13825065012) (lf 1237015) (lf 1237015)) (node (lf 1153027620231119008) (lf 107756703440904) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 138553297944788) (lf 101160975794184) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105473) (lf 93465736839210) (lf 2105473) (lf 2105473))) (node (node (lf 270363) (lf 138552827412566) (lf 270363) (lf 270363)) (node (lf 128106595147973) (lf 860280998456541222) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860028488) (lf 7674593209172499939340) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162419) (lf 9002857885863061717048) (lf 3162419) (lf 3162419))) (node (node (lf 1053944579064422538) (lf 9150449847353957941294) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 62127843434569) (lf 1099000916973879352) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577896691) (lf 747678909252026388) (lf 16577896691) (lf 16577896691)) (node (lf 3277145) (lf 990895279363031100) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10403029131) (lf 131954482479156) (lf 990906274479308880) (lf 10403029131)) (node (lf 94905178124558541550665754) (lf 1135017065582264392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108007568553951382) (lf 891789696731021320) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 7674737338654227218470) (lf 16846250203) (lf 16846250203))) (node (node (lf 12349259924) (lf 136351656640566) (lf 12349259924) (lf 12349259924)) (node (lf 97926681115941660810297348) (lf 860278797688422412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585337443484827680) (lf 936856480001851400) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 17248952513) (lf 8117414167024857743410) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826967) (lf 1080949679992504348) (lf 1826967) (lf 1826967)) (node (lf 129206509461643) (lf 1004423674323501094) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 828739303156154380) (lf 16040943819) (lf 16040943819)) (node (lf 3309881) (lf 909828287046959160) (lf 3309881) (lf 3309881))) (node (node (lf 20402012206) (lf 1080966172666970164) (lf 20402012206) (lf 20402012206)) (node (lf 63228026200147) (lf 1004413780731969604) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187077582389332) (lf 7231970434992514236436) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3260771) (lf 936856480538820676) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 155655) (lf 3309941) (lf 909835982286176326) (lf 155655)) (node (lf 64324987412501) (lf 7600923349557583544374) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1004417079669555274) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 909808494495481876) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 100066027552796) (lf 9003056064037875679324) (lf 13892706439)) (node (lf 11658900736126696767540) (lf 1117012562409111628) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 138003542139083) (lf 1044926379994693640) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664395965) (lf 1098969576329019430) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 18143888187405) (lf 13422395464) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007486173319) (lf 1044957718492545036) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693637) (lf 1044949469739221000) (lf 7315693637) (lf 7315693637)) (node (lf 3260685) (lf 909824987169898546) (lf 3260685) (lf 3260685))) (node (node (lf 10847144912193109418018) (lf 7896107269240841109532) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51132727140365) (lf 122606955724842) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194347) (lf 891789697939456012) (lf 16175194347) (lf 16175194347)) (node (lf 3342661) (lf 882808886963765308) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 1044943972449714246) (lf 4630618117)) (node (lf 7010591510958326464662) (lf 963872580610654266) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045637) (lf 1004423677276291154) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950943288) (lf 9003001981259928535060) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7748434236364146507923) (lf 11677564974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516143) (lf 9298239996915272777818) (lf 516143) (lf 516143)) (node (lf 6241820749) (lf 909824986230177800) (lf 6241820749) (lf 6241820749)) (node (lf 2105535) (lf 882798992701292586) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682645) (lf 117661569302606) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259986953) (lf 1004413777510744084) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 6936642381429482881036) (lf 16577781959) (lf 16577781959)) (node (lf 3260711) (lf 1098976173398622258) (lf 3260711) (lf 3260711))) (node (node (lf 10994520702000933650442) (lf 819750793317351470) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912858300559) (lf 1004423675128807474) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991999184976) (lf 945832894810177548) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3211601) (lf 8117504244514963456060) (lf 3211601) (lf 3211601)))) (node (node (node (lf 145136138895364) (lf 13826023502) (lf 9003056054142271029322) (lf 145136138895364)) (node (lf 136902151184567) (lf 1135012667535753280) (lf 136902151184567) (lf 136902151184567)) (node (lf 990909030104334484) (lf 1099000919389798492) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056315) (lf 7305757421183091310630) (lf 2056315) (lf 2056315))) (node (node (lf 1499287) (lf 16107044916) (lf 1499287) (lf 1499287)) (node (lf 614467) (lf 12818513928) (lf 614467) (lf 614467)) (node (lf 1135028616763703452) (lf 882808885621522440) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067521) (lf 1098971775352274986) (lf 8658067521) (lf 8658067521))) (node (node (lf 10551816850932691550222) (lf 136355548954736) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 114362699792580) (lf 860290894061338662) (lf 114362699792580) (lf 114362699792580)) (node (lf 136904835915977) (lf 7674611223571009454092) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375413) (lf 882806687940509752) (lf 3375413) (lf 3375413))) (node (node (lf 1548429) (lf 9298140893534214635566) (lf 1548429) (lf 1548429)) (node (lf 7583965261) (lf 105015977639996) (lf 7583965261) (lf 7583965261)) (node (lf 16577880275) (lf 765693307761541140) (lf 16577880275) (lf 16577880275)) (node (lf 3490139) (lf 1098981670956924988) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13624270987) (lf 109964249628744) (lf 1098992666073202768) (lf 13624270987)) (node (lf 7010609527555859234970) (lf 9298113886230101524552) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973401673) (lf 76971719622664) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084845) (lf 891803992932794406) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 12482871354) (lf 3959660571) (lf 3959660571)) (node (lf 14228693186) (lf 860285394758287372) (lf 14228693186) (lf 14228693186)) (node (lf 942183) (lf 107759387836424) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 7674728338052042227762) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 7084387479601361141788) (lf 1318945) (lf 1318945)) (node (lf 1053955576127045770) (lf 105014501408806) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 9002839847275296391180) (lf 15772246187) (lf 15772246187)) (node (lf 3440955) (lf 8117504242315940200504) (lf 3440955) (lf 3440955))) (node (node (lf 30240126951443) (lf 954868679756480564) (lf 30240126951443) (lf 30240126951443)) (node (lf 102157552558725185994768402) (lf 107758045659199) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028083) (lf 7748479269057321205780) (lf 139104933028083) (lf 139104933028083)) (node (lf 3211625) (lf 9002947964452679057476) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 8117504250012521594950) (lf 77978150488493595035746308)) (node (lf 64325524299797) (lf 9150485880549023481910) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972369429) (lf 1004423676739420234) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 8117504222524730900500) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 10469605404) (lf 3422724115) (lf 3422724115)) (node (lf 12685107357) (lf 1135043453861691468) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 846770192460890120) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 801734198066298922) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51131384569869) (lf 119860189937736) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466154191170060422) (lf 1099000914021089292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 1044950569250865160) (lf 7986815079) (lf 7986815079)) (node (lf 3195157) (lf 7748569357542543196210) (lf 3195157) (lf 3195157))) (node (node (lf 11745419399) (lf 963856087936237596) (lf 11745419399) (lf 11745419399)) (node (lf 59928551661581) (lf 105014769844266) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 909804096448970764) (lf 16040943823) (lf 16040943823)) (node (lf 3293511) (lf 9002893916859104002108) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 10469531676) (lf 8117504252211544850506) (lf 1543577607)) (node (lf 9076653868811560468630) (lf 9298113878533520130106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400518164) (lf 1099000918718709842) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955257345633878072) (lf 6936741474914936373286) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10182981046450943836164) (lf 131953073193006) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 105012755791880) (lf 1564847) (lf 1564847)) (node (lf 6241755165) (lf 990889780730806280) (lf 6241755165) (lf 6241755165)) (node (lf 2056383) (lf 8560199070791429079082) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730837) (lf 117661971955796) (lf 121508719730837) (lf 121508719730837)) (node (lf 57730333745221) (lf 122605479329812) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 7674512144379207122956) (lf 1908841) (lf 1908841)) (node (lf 3195179) (lf 1098976173398786098) (lf 3195179) (lf 3195179))) (node (node (lf 12550791339) (lf 1135002771930906670) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297862) (lf 122607492759602) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507124957392) (lf 1098955282677694476) (lf 132507124957392) (lf 132507124957392)) (node (lf 3227987) (lf 8117513251714218213436) (lf 3227987) (lf 3227987)))) (node (node (node (lf 145140366778374) (lf 16644595832) (lf 8560235120479169036368) (lf 145140366778374)) (node (lf 1581241) (lf 9298113881832055013440) (lf 1581241) (lf 1581241)) (node (lf 48934106587207) (lf 1099005867393450088) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 8117414160427787976742) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 105565330604086) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 127558314950664) (lf 1663171) (lf 1663171)) (node (lf 1827023) (lf 945859281344233480) (lf 1827023) (lf 1827023)) (node (lf 1056881) (lf 828760193877082162) (lf 1056881) (lf 1056881))) (node (node (lf 1564833) (lf 7084333436405832597532) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 891817740720455718) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 6789203536828359393292) (lf 16712081641) (lf 16712081641)) (node (lf 3359031) (lf 9002893914660080746552) (lf 3359031) (lf 3359031))) (node (node (lf 131403384971431) (lf 900819985864507444) (lf 131403384971431) (lf 131403384971431)) (node (lf 131955422773448) (lf 1044957721713770556) (lf 131955422773448) (lf 131955422773448)) (node (lf 16309182643) (lf 7674647256766074994708) (lf 16309182643) (lf 16309182643)) (node (lf 3440993) (lf 891820485607211076) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7453250302387237781643) (lf 131954482479180) (lf 1098993765584666706) (lf 7453250302387237781643)) (node (lf 9224227823600260169882) (lf 9150566955237920948296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901705) (lf 1098955282677071880) (lf 8120901705) (lf 8120901705)) (node (lf 68727329235005) (lf 7748569350945473429542) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 131953878499386) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768226848834) (lf 860290892316508172) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942147) (lf 108857557303304) (lf 942147) (lf 942147)) (node (lf 3318163) (lf 8560172053591711318066) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 8855274910680699322396) (lf 1319069) (lf 1319069)) (node (lf 59928820162635) (lf 860285396771553322) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930637) (lf 846753701665669132) (lf 68727060930637) (lf 68727060930637)) (node (lf 3350935) (lf 990893079266000952) (lf 3350935) (lf 3350935))) (node (node (lf 133603213631667) (lf 954873077803057204) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605092925651) (lf 1044957722250641476) (lf 133605092925651) (lf 133605092925651)) (node (lf 138555110105330) (lf 846758101054357524) (lf 138555110105330) (lf 138555110105330)) (node (lf 3342697) (lf 9002956971651933814852) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 945864779305205830) (lf 1204363)) (node (lf 11363716799950966136852) (lf 864793388137316410) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135158341) (lf 122609103372362) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393785) (lf 945837291514511380) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10403094675) (lf 131951865233436) (lf 10403094675) (lf 10403094675)) (node (lf 16980123837) (lf 8043744303011894837332) (lf 16980123837) (lf 16980123837)) (node (lf 9224371956382669815962) (lf 945849385739436040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 9002839863767970807850) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663780156267462668) (lf 13825065036) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166964805) (lf 1004396185324437524) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 7248478216) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 936846586276347954) (lf 3391773) (lf 3391773))) (node (node (lf 15503515783) (lf 9150512887853136592924) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 860288695843356722) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 9002920912068589207564) (lf 16040714415) (lf 16040714415)) (node (lf 3244363) (lf 8560181066288524214332) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617434119) (lf 426019) (lf 945866978328461386) (lf 2617434119)) (node (lf 66524816023607) (lf 7896107289032050409536) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704470319301) (lf 127558314950744) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303956283577) (lf 7305712385186817523750) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14295408787) (lf 12482723892) (lf 14295408787) (lf 14295408787)) (node (lf 869299194305118368) (lf 105014769303560) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139103053766869) (lf 846777889042399240) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958111) (lf 9002947950159027896362) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939732) (lf 138552693194836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 48933703852041) (lf 105013293449236) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282196226605860044900) (lf 666609717912698892) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178801) (lf 846777890921480248) (lf 3178801) (lf 3178801))) (node (node (lf 15772115115) (lf 8043618181331607306286) (lf 15772115115) (lf 15772115115)) (node (lf 1712209) (lf 105015709204536) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 9003056020057410568204) (lf 7852679251) (lf 7852679251)) (node (lf 3391829) (lf 1044938474623008828) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2885787659) (lf 107214061076526) (lf 1044949469739286608) (lf 2885787659)) (node (lf 1531963) (lf 9150666030031676768320) (lf 1531963) (lf 1531963)) (node (lf 12618104419557713690646) (lf 747674506507681800) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980599003) (lf 7674728331454972461094) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416458901) (lf 116560447045686) (lf 12416458901) (lf 12416458901)) (node (lf 55530236715013) (lf 134153237331976) (lf 55530236715013) (lf 55530236715013)) (node (lf 1585337443753328720) (lf 103361341259784) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 17249050865) (lf 7305757427780161077298) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 864776894657495068) (lf 1564827) (lf 1564827)) (node (lf 99740291179273090748661770) (lf 936853736994242598) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 6936804511016068513804) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 8560181064089500958776) (lf 3522871) (lf 3522871))) (node (node (lf 1071961176664227982) (lf 864793387331960884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131955422773448) (lf 1099000917242314812) (lf 131955422773448) (lf 131955422773448)) (node (lf 68727597867061) (lf 8560090972305744085012) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539297) (lf 8560199085085080240196) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9887797112474035109892) (lf 1080980466318344227) (lf 1098993765584830546) (lf 9887797112474035109892)) (node (lf 68723839311931) (lf 963886874261880908) (lf 68723839311931) (lf 68723839311931)) (node (lf 67626206978123) (lf 1044916484389896200) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 936839989206581286) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 12885524544) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768159698950) (lf 1004411577950584844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 936859778536783880) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 7674737345251296985138) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 864776895462899740) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 1004406082405629994) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314408012) (lf 9002857861673805905932) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3506497) (lf 8560280143281303289912) (lf 3506497) (lf 3506497))) (node (node (lf 133053390700723) (lf 119852807847988) (lf 133053390700723) (lf 133053390700723)) (node (lf 120410953375891) (lf 1099000917779185732) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 7748515297854340235284) (lf 2023543) (lf 2023543)) (node (lf 3260781) (lf 1098986069003272260) (lf 3260781) (lf 3260781)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 9003056050843736145988) (lf 286725)) (node (lf 64325255864371) (lf 1135039055815114804) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929188018558074372242) (lf 1044957722384859206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 8560181044298291658772) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 1135043453861691459) (lf 1099005860212703320) (lf 11745222795)) (node (lf 68723839311925) (lf 1117010363385823308) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510733439179) (lf 936839987327189000) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 91266713583654) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8043618171440365453450) (lf 131954281152576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118210990497927) (lf 122604942458892) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 111057922768904) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 9002902918560800620594) (lf 3178765) (lf 3178765))) (node (node (lf 56628003266567) (lf 8855301932278463594524) (lf 56628003266567) (lf 56628003266567)) (node (lf 59928820162629) (lf 945860936517435434) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211023) (lf 8560172032700990390284) (lf 7584211023) (lf 7584211023)) (node (lf 3227973) (lf 7305793462074738245692) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1098987168514900038) (lf 1409359877)) (node (lf 93696104730989123407855638) (lf 9298023806540972556346) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 1004423677142073424) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305946681) (lf 1098959680724205588) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013756563) (lf 102266258800686) (lf 12013756563) (lf 12013756563)) (node (lf 532543) (lf 9298239993616737894484) (lf 532543) (lf 532543)) (node (lf 6241869853) (lf 846774590507466760) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 7674728333653995716650) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230797) (lf 16643981388) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120453641) (lf 882810540257738772) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 127550597431304) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 9002956961756329164850) (lf 3162407) (lf 3162407))) (node (node (lf 1908921) (lf 9150566931048665137180) (lf 1908921) (lf 1908921)) (node (lf 12322920481182758518798) (lf 105015306551346) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584194665) (lf 936825695555420172) (lf 7584194665) (lf 7584194665)) (node (lf 3440975) (lf 909830486070214716) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355901063) (lf 13087801408) (lf 8560280153176907939914) (lf 13355901063)) (node (lf 1405189058732695604) (lf 981890277923455040) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 134705007206549) (lf 1044957723861254236) (lf 134705007206549) (lf 134705007206549)) (node (lf 1121531563521933496) (lf 828753596807315494) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838921751) (lf 14227767348) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 107764957872136) (lf 1597507) (lf 1597507)) (node (lf 121510666338460) (lf 990893079265738760) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658067577) (lf 8560280135584721895466) (lf 8658067577) (lf 8658067577))) (node (node (lf 270359) (lf 131956025983066) (lf 270359) (lf 270359)) (node (lf 128107132035271) (lf 1004396186532397094) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803303) (lf 747674509863337996) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195187) (lf 7305793459875714990136) (lf 3195187) (lf 3195187))) (node (node (lf 1548459) (lf 9298023799943902789678) (lf 1548459) (lf 1548459)) (node (lf 7583965263) (lf 882810542942093372) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 9002758786880050085908) (lf 16846332147) (lf 16846332147)) (node (lf 3293529) (lf 9003002003250161090620) (lf 3293529) (lf 3293529)))) (node (node (node (lf 11476770955) (lf 138546787147828) (lf 9003002014245277368400) (lf 11476770955)) (node (lf 94905178124558541550600218) (lf 9150512912042392404040) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108007568553853078) (lf 909804095508938760) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 891803991590617126) (lf 16846250171) (lf 16846250171))) (node (node (lf 12349341846) (lf 138550679928886) (lf 12349341846) (lf 12349341846)) (node (lf 97926681115943859833552900) (lf 1004393985764278284) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 107758045659144) (lf 843877) (lf 843877)) (node (lf 1157563659344281792) (lf 9002857882564526833714) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1564815) (lf 1134992876326256668) (lf 1564815) (lf 1564815)) (node (lf 129207314768011) (lf 1044940128051331110) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943787) (lf 8117396131735627300876) (lf 16040943787) (lf 16040943787)) (node (lf 3326265) (lf 9002920936257845018680) (lf 3326265) (lf 3326265))) (node (node (lf 20402012224) (lf 1135009369000722484) (lf 20402012224) (lf 20402012224)) (node (lf 63228026216531) (lf 936856487451033668) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582389300) (lf 7305757411287486660628) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3309923) (lf 8117504248913009967172) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 286727) (lf 3342709) (lf 8560199086184591867974) (lf 286727)) (node (lf 33538930286613) (lf 8855301946572114755638) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076883) (lf 1004418179181199434) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880279) (lf 8560199058696801173524) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 102265050841116) (lf 1098999263142969436) (lf 13892968591)) (node (lf 12953559227) (lf 1135026961187029068) (lf 12953559227) (lf 12953559227)) (node (lf 121510733373595) (lf 91266713174024) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975708) (lf 7231925411090868355114) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537050976269) (lf 113263120072776) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489772093634) (lf 105012756578316) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564549) (lf 114356457701384) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 8117477217419641045042) (lf 3293453) (lf 3293453))) (node (node (lf 10847144907794593103878) (lf 9150485866255372320796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162573) (lf 1004423674591936554) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194343) (lf 8560181039900245147660) (lf 16175194343) (lf 16175194343)) (node (lf 3162439) (lf 8117450201319434911804) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 9003056051943247773766) (lf 4630683653)) (node (lf 9076653869361651925158) (lf 1080966172667117626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995510293) (lf 1044957723190165586) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950812216) (lf 1044916484659019796) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1220629) (lf 116559910174766) (lf 1220629) (lf 1220629)) (node (lf 1581247) (lf 9298276025712291807322) (lf 1581247) (lf 1581247)) (node (lf 8389369941) (lf 936846584397053960) (lf 8389369941) (lf 8389369941)) (node (lf 2056439) (lf 891806190613872682) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682637) (lf 131955220676686) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933703852101) (lf 1004417076045676564) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 7231790286609372577804) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 8560280139982768406578) (lf 3309863) (lf 3309863))) (node (node (lf 10994736881380318601250) (lf 837765192095268910) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405666967751) (lf 1044940128856637490) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192074449) (lf 990868890010189836) (lf 132507192074449) (lf 132507192074449)) (node (lf 3293521) (lf 8560226102284798001212) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1188989884648439812) (lf 14362894422) (lf 1098989367538319434) (lf 1188989884648439812)) (node (lf 1515703) (lf 8855365002464456196160) (lf 1515703) (lf 1515703)) (node (lf 1098995421161226388) (lf 127556167499880) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615731) (lf 7453331373773036159014) (lf 8389615731) (lf 8389615731))) (node (node (lf 1761431) (lf 16643981364) (lf 1761431) (lf 1761431)) (node (lf 680003) (lf 14965997576) (lf 680003) (lf 680003)) (node (lf 138553297895580) (lf 891816085010481160) (lf 138553297895580) (lf 138553297895580)) (node (lf 8658034801) (lf 7231952437086679138354) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 138554572243056) (lf 1319067) (lf 1319067)) (node (lf 127556839325892) (lf 1004406082137194534) (lf 127556839325892) (lf 127556839325892)) (node (lf 16712016103) (lf 765688908372852748) (lf 16712016103) (lf 16712016103)) (node (lf 3391797) (lf 8117450199120411656248) (lf 3391797) (lf 3391797))) (node (node (lf 12617859212) (lf 9298239972726016966702) (lf 12617859212) (lf 12617859212)) (node (lf 7583965257) (lf 990896933999181884) (lf 7583965257) (lf 7583965257)) (node (lf 16577880243) (lf 9002776801278559600660) (lf 16577880243) (lf 16577880243)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476885643) (lf 116553870311459) (lf 990907372917162066) (lf 11476885643)) (node (lf 9224227824150620029098) (lf 8043744296414825070664) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901719) (lf 990868890009567240) (lf 8120901719) (lf 8120901719)) (node (lf 68727731888189) (lf 9002902911963730853926) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 6107144219) (lf 113262180548666) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 1004400582834143244) (lf 1630279) (lf 1630279)) (node (lf 843811) (lf 1098986069003108360) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 7748515314347014651954) (lf 3219847) (lf 3219847))) (node (node (lf 4362346525) (lf 7379535384781250838556) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173196812426) (lf 122606687453222) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1126030764498567338) (lf 7231970430594467725324) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506491) (lf 8560226100085774745656) (lf 3506491) (lf 3506491))) (node (node (lf 92487031301390908245950482) (lf 1080969471201902644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438002440724053245970) (lf 122608700555332) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641320661) (lf 846758099712180244) (lf 136905641320661) (lf 136905641320661)) (node (lf 3228009) (lf 945863679793578052) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 8560226107782356140102) (lf 1138823)) (node (lf 11363464596172608782356) (lf 9150666024534118629430) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 51132995625029) (lf 1044946177043005514) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 8560226080294565445652) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 116558702215196) (lf 5570207763) (lf 5570207763)) (node (lf 16980091067) (lf 9150548944137946316878) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 882798990016725000) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054572732) (lf 9002812842170206535722) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127537679366701088780) (lf 131954818023496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489704943750) (lf 860278798225293332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 115455969345544) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 936846584934170674) (lf 3277077) (lf 3277077))) (node (node (lf 15503581351) (lf 981870486714155036) (lf 15503581351) (lf 15503581351)) (node (lf 59929625468941) (lf 122606955888682) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943791) (lf 8117477196528920117260) (lf 16040943791) (lf 16040943791)) (node (lf 3342663) (lf 7674737350748855124028) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 8560226109981379395658) (lf 2617319431)) (node (lf 1515577) (lf 9298140900131284402234) (lf 1515577) (lf 1515577)) (node (lf 121510330785989) (lf 120959097602136) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554793) (lf 7674611237864660615206) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10182981059645083369476) (lf 136351119769646) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581121) (lf 122604941836296) (lf 1581121) (lf 1581121)) (node (lf 8389369885) (lf 1044932977064558600) (lf 8389369885) (lf 8389369885)) (node (lf 2023663) (lf 936842186887659562) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730829) (lf 119860995244116) (lf 121508719730829) (lf 121508719730829)) (node (lf 48933166948361) (lf 1004423673115541524) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642343) (lf 7748299120674179547148) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 7231970454783723536440) (lf 3244331) (lf 3244331))) (node (node (lf 11745452171) (lf 6863008546213539004462) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297806) (lf 1099000916571226162) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140753663541456) (lf 8560280119092047478796) (lf 140753663541456) (lf 140753663541456)) (node (lf 3277139) (lf 8560235109484052758588) (lf 3277139) (lf 3277139)))) (node (node (node (lf 145140366778372) (lf 16913031292) (lf 945870278205522000) (lf 145140366778372)) (node (lf 16711688377) (lf 9150548936441364922432) (lf 16711688377) (lf 16711688377)) (node (lf 65426915254343) (lf 134153237332076) (lf 65426915254343) (lf 65426915254343)) (node (lf 8255135803) (lf 8560136018197622521894) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 109963377180726) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 7248273416) (lf 1728707) (lf 1728707)) (node (lf 6241853521) (lf 103359999082504) (lf 6241853521) (lf 6241853521)) (node (lf 8657969217) (lf 828760195219259442) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 783712102170083356) (lf 1826977) (lf 1826977)) (node (lf 50033081294923) (lf 1004411579695415334) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145161) (lf 7674647252368028483596) (lf 16175145161) (lf 16175145161)) (node (lf 3408183) (lf 7674737348549831868472) (lf 3408183) (lf 3408183))) (node (node (lf 855780147877691534) (lf 963870381587218484) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027440328) (lf 105015977803836) (lf 14027440328) (lf 14027440328)) (node (lf 9224480056519836713138) (lf 7748434233061047418900) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3473761) (lf 7674755369545411149892) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1155085) (lf 136352529055820) (lf 8560280157574954451026) (lf 1155085)) (node (lf 1548349) (lf 9150666034429723279432) (lf 1548349) (lf 1548349)) (node (lf 12691900403601495457864) (lf 846758097832804360) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 68726792364093) (lf 936839987864404006) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 136351925076026) (lf 10537361547) (lf 10537361547)) (node (lf 98530627489893313900199942) (lf 1004406080392364044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 106994141370981130044981282) (lf 990900775847247880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 882803390747803698) (lf 3326211) (lf 3326211))) (node (node (lf 12953329821) (lf 9150422815860589019164) (lf 12953329821) (lf 12953329821)) (node (lf 44535388921869) (lf 860288695306485802) (lf 44535388921869) (lf 44535388921869)) (node (lf 68726792429645) (lf 8117414146134136815628) (lf 68726792429645) (lf 68726792429645)) (node (lf 3375425) (lf 1044936275599753272) (lf 3375425) (lf 3375425))) (node (node (lf 133602945163411) (lf 1135017065582231604) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211795902611) (lf 107764958199876) (lf 118211795902611) (lf 118211795902611)) (node (lf 136355885498580) (lf 9002857866071852417044) (lf 136355885498580) (lf 136355885498580)) (node (lf 3178861) (lf 990899676335767620) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 8560235114981610897478) (lf 1597579)) (node (lf 1499191) (lf 7822284280641524072506) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 1099000918181838922) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440164409) (lf 8560235087493820203028) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12013707411) (lf 136349911810076) (lf 12013707411) (lf 12013707411)) (node (lf 139101174472861) (lf 8855401042256591503444) (lf 139101174472861) (lf 139101174472861)) (node (lf 1810525) (lf 93464394285064) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 7231970447087142141994) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736230924) (lf 14227767372) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259987013) (lf 1004400583371014164) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 134148203937800) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 9002947954557074407474) (lf 3490077) (lf 3490077))) (node (node (lf 1035927981531652230) (lf 8043735265026314502172) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535523139655) (lf 882810542271004722) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 7748569336651822268428) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260747) (lf 7674755365147364638780) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4765048839) (lf 548916) (lf 8560235117180634153034) (lf 4765048839)) (node (lf 66524816023605) (lf 9150485886046581620800) (lf 66524816023605) (lf 66524816023605)) (node (lf 117112149942421) (lf 12818677848) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641238713) (lf 7674647266661679644710) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 117108525670547) (lf 12885426228) (lf 117108525670547) (lf 117108525670547)) (node (lf 1153027620231151800) (lf 105015306240008) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 121510733455517) (lf 882806686598234120) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958079) (lf 8560235099588448108586) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615939724) (lf 119861129461846) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729796874249) (lf 122605479493652) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 9002677717688710758412) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211569) (lf 8117414170323392626744) (lf 3211569) (lf 3211569))) (node (node (lf 15771984011) (lf 8855274920576303972398) (lf 15771984011) (lf 15771984011)) (node (lf 44535523156041) (lf 122607895248952) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 1098955282677858316) (lf 7852679219) (lf 7852679219)) (node (lf 3424599) (lf 103361341489212) (lf 3424599) (lf 3424599)))) (node (node (node (lf 5033271307) (lf 107214061273134) (lf 114356457766992) (lf 5033271307)) (node (lf 33539064487979) (lf 9298239982621621616704) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804116164807) (lf 828739301008310280) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 882796792335859750) (lf 16980598971) (lf 16980598971))) (node (node (lf 101165808402580) (lf 117659958689846) (lf 101165808402580) (lf 101165808402580)) (node (lf 97926681115943860034904130) (lf 134155384815624) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585317652275527712) (lf 1098981670956531720) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 17249050817) (lf 7674692309255023198258) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826971) (lf 900805692213329948) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 105014501244966) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 7231952416195958210572) (lf 7315742795) (lf 7315742795)) (node (lf 3178809) (lf 7674755362948341383224) (lf 3178809) (lf 3178809))) (node (node (lf 8781505959233624260750) (lf 900822184887795764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16107839688) (lf 891820491177246788) (lf 16107839688) (lf 16107839688)) (node (lf 66528306044981) (lf 9002812830075578630164) (lf 66528306044981) (lf 66528306044981)) (node (lf 3162467) (lf 909834884116725828) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1207006483456303108) (lf 1135023667417153620) (lf 1044956066809086040) (lf 1207006483456303108)) (node (lf 33539064504349) (lf 981901273039798348) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398212635) (lf 81371108376584) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792886373586534460) (lf 9002947947960004640806) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 113262583201856) (lf 14698111123) (lf 14698111123)) (node (lf 118211393167559) (lf 909832137485139980) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 945866977925742600) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 7748524321546269409330) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 7600923335263932383260) (lf 417827) (lf 417827)) (node (lf 59929625469003) (lf 882810541734133802) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788191944845590604) (lf 7453367388276404027404) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3522881) (lf 990893080339775544) (lf 3522881) (lf 3522881))) (node (node (lf 133053122240658) (lf 131948912148532) (lf 133053122240658) (lf 133053122240658)) (node (lf 133605092909203) (lf 1004413780866187334) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 882786896731209748) (lf 8121147479) (lf 8121147479)) (node (lf 3309933) (lf 8560280149878373056580) (lf 3309933) (lf 3309933)))))))
set_option maxRecDepth 524288 in
private def p30949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x475e024834ea3ab01242988316a3a7022c043802285cb0b2417251378566183406682309c3b1b642704dff879a44da43ac10110e937f66ff84130856109c6fe4dff9c3a108420e8dfe9c3b38742198feea36b033c8da51d181da04628e7c43308423fc28e6c6d108e612c463d91cb82e21f7408c87218f021c828e4c3e30905471e32f826ea38b163c2c68502a3870acc066822ca38305c425886d122b218ac8dfc7d5102f206440b4c7b82e212c42704c5ba37e31ec089811518b531ee63d810f18dd46fe63b8c61022233626cec37b072a36727face051ffa10547fa51bd8d4e1abc34751bb85ae0b4422751b981ee020409c51b78dba1a428dac4d30c260c1423351b38dba44642978502a3630d3c1a983a9062d09c61588270a35f053c0ac80dea35b158402e84f703621fa439dc7750e7546ae0ba8159027946a605084088807134426984028a5f14bc29586c2a34f06d413741ef82fe07ba203c2d70142101a8d2c65f04e1446636e9118a3471b7c16051a185ae101a8cfc517007246762a0805323371fcc381c7cf0e054666066823284e70ac413951978562197c139519581f204fa8c9c6c70bba19ea0eec2b503b9464615781770579463e8bb9182a31b14242a0518b82fa01740d6518983b2461e2cd85970a05461622a847685c30b24170518382fa01740d9518186a60d3c1d78316a2f745ec7fc832d1fa145ee19c8321204545e68bc917b1b0a0dec6dc517ba2f245ec1bc8d88a2ff0ce428482e4a2fb0684118819ea2f70dfc8bccd9b1b2e0e446bf5177a1aa1c1a8bac6af0d4a1922545ca8b094a2a4a8b9c0cf08c945c615885c70b9609d28b7c38106fa40028b6c02d22c545ae0a7815901c145a615885c70b9609ba8b3c17d00c206ca8b2c5fb0b9211328b1c50d05cd1cce1ca850d0ac20b240be805d005a06cc39982e68f171f3c3c55161829e0564073515f8f9e1c6238dc7750e3545761c8839318e5456e0598118a2b311cc27051578dbe1a528aac29f0dbe0b0a8a9c6cd05751a6604086990082008a8a8c50b0ce615fa8a7c6590db61b0a8a6c2d309aa134c18b514b885602da8a4c06103611d160db81b906dd03a640f874481cb03940a880e8a28f02ac20542278556089a8a2c6fd0f09450e01480251b01450601482e2a27f0b4c021808f062d44f60be817f1d2507de01180d103ee08c289dcfe5072a368289cc06906d544de1e3891c822f138c08b91358fa644ce413871ca26305e4895c0cf01cd196632d86590a050b16034836c849b0abc371824d0589364e6c98feb22563f5a6c9cd9306fa0dec6d34d93a0720e546c94cfd99ca343c1bd8cfca25f0abc162512d8cba130434a512b87060dec6c043b789aa023c1db512980d20dba893c66107f21262892d1251fd60e4c6d3512587220e5c6c051239b4641941ca8fe6a2431df43ecc7db0fb1447e14e8690a23b03340bc824b01cd446e32b80f304c944662c686c2a22f175405581fe8287171428186090bed05060a0814f0285441e27b91070afd445628f803f05f51bf641086fca227157c7b0464b802e020a323c64b0d4e191a888c6dd0d1d443e0998082a21b19c41cb857ea2171bac3c151098af613dc883c7f7103e1f7a882c55f0af5440e2b0857aa20305d407150ff85c643f62bf90fb8f0e1fee40887faa1ef19cc2f54733a1ee1cca87cc61701b208c23ccc79921ef207c3c150f58b420f62879c097016d43c62e98669040143be2108097017143b630b80d908c91c5e4018716a1d71e6440f8706a1d318dc31d86c2a1cf054c0a881dd0d6e08ca872c59303b9437e32e84988b030b5486f457d8b0213a42be50e381ba16e606d816a8b6b16d435485b8a1c3157c1bf857ea1bf15b4039836ca1bb199c13750d7800e001486e409b813a026c0b54727a1ae1c9a868d0d11b490ede2ce83b6a1370ad42ce81dc83b70ad40ed4699824204a4040816b0136426a34bc6970d4a1a6284dc08300460484094909aa1bb16fc0f7473189aa0eda37cc6f90e61436e39787958f9e1e52866d0cd0e651e3e40f87988dd71bac3c750d98f1e435e40f87eaa1930b4486450d5903e1cca869c007000615840d847b7819e05aa3b3c6f90ecd1bc637887b68fdb1504377c6ef0fd943461a483431b1d1e4637787908f430b443d050cf8dea1ce2866c81f0fed1ca64108728a1970b441a482eaa193112417641d7856a075a3d0c34305d51bd637a87a0a18f1ca44108734a18b207c39347498e921cde4088736a18714642a050c181a6035c01140d181aa034401150bf8196032401142c3855e0b0a85ec29102ee0b0a85dc09f03fd42e635686a9036e076a85bc93b08de24d285ac5ab0b523e0a859c09f2163172c0ff50af82ea033407350ada15a3d941ca8f48a15b0e0c1be8f52a1570e547c450a98d5a1aac092812d02d53b7e76f90a91da6082c7b950a98422081478f4edf9dbe3cec1038fb28037006c27e819ea14f054c0ad813e9aef35dc6bd83931f8935de1ca83911aed429618f8339066a33d243ac6ad0d4a06ec139486b908e21d4429485f90be21aa851c1e1114d42862d485ab1f91427e84f83cd079e243284fc9250792245a43ac1e11075217e42f81e110e94276020909b808a05aa84cc1e1116d425e12780cd01c9425684a8db30726420284ac395072236ba849c1730575) (ReplayFast.packedGroup 6 0x92489792998d4e1aa494852978e3e1dba38ec4b70e394a560db81daa2c7033c8b140eb8ed21e9413283a501d60d5424d52938dde1f82947c19303b2075c35b928ea523064c0ee928f82c208ca946c3f321d949ae147926aa51706d48d8c08f23614a26171928780f64a16388878ca5071bcc39c52818dde1e1293fc0f5017604f293ec667037a09ca924c2b1249149ee7e08def08663e3293cc10504e149de85f80e6a4eb13fc2fb526583764992939c7bf0fa949c63e587d2a4df45a42fb526d82ea04e2935d22f036a0b0c0a78153245949a63589208a4cf054c161526583e6008a931c1b5232d099e0768266a4c303d407b8022a4bf033c23342678506099a92ec2012419496e0ba80c122d604e292cc6a70d5e1a5292bc07d0afe49563888800a4a705d48ca52518c1e1b0a927c0c1027149361ab924b8b160e92924c66304e2491e2e786c2a48b05dc921c6e5058549060ba813ca47f1df43ec84e4a47b00b403e523b8cce09ca91cc17501cd48de2e285f6a46b1b948ed5233896e1b2c27152318dbe476a917c1b50d4a1aa4139815b241148b690486b104e5099e32a82668f6f134c3db477590161de2241c775090548ae05d8022a35f46bc09d5229826a0392913c7bf08b9489606080e4a44703048b591faa4430fcc8b9521f846e039290ec65706ae121290dc1b90add48660688232a42f02141d352158e0a2002909c6e524094846334849ca40b05e4902520f893a126c1f984ce81bf054c0b080dea40f481c234520d819a08c2301c60303dd482e33180fd03f209d2904c1b503b5481e88b8274a40b095489748298e4220a2901d0bf01c148060a9816101c1469e8d384e2a3ff03ec24d51fd8a620c528fdc175018204ea8fcc1050cd2126a8fbc2ff07721adc23351f5a26a046a8f9c0af01c147c689084e281c7033407151ef8dd21e0a8e4c0ef0ca647228e0c59303b546c62ce81daa35b030407051a78cfa467e40587d2a3331e2c39151898e761c928bfc7e50fa145be3798722a2db05343f3516385fe119a8acc08703ad454e2c981d8a2971dc43ee51498156175410051418032030a892c80b0cfd448e16a91b0a23305f48d641f7856607da87fc2c921fd44361599198a1cf0ad48c45093865a467a08bc171022d3fd623991c0906737f47fa4831804e452a417c6d122b120b6285910c905744948914827870645ba412c39522d92086014917e903f196c88c4819856a469a408c2a722a5201e16491628fb70b248a047cf8ac645223a2c2d50e891f360aa90e6835f05f40d741b382fa06ca0d8c17d03610bd616582f485f70b2c17d419182f606420c6c17b0319063e0bd818e831705ec0c5435d859a0d72112c2ab0449088e155822284c70aa413141ad82fa06b20f8c17f03e11e06153909285770a9c15d42e385920b8a16fc2c905bd0b9e16482e687df0b3c1f742f785960bda17cc2cb05f10bf616582fc87d70b3c1f543ed859e0fb23bfc7810efd1dc63c087708ebb1e043ae414d8fb6053238fc7db0e3d1eae3ed87aa8eeb1f6c3e640158eea00523a1c7750e851c463ba87108e0b1dd438246f38f9e1bca3e3c7cf0f8d1ebe3e787ae8e1f1f3c38747b98f9e1ee2402c80710091ea640387a88ea320643a847bf90321efa405c82710491f2e41387ca8f7b209c3de47a3904e1e8a3b5c8270ed51d3e413874e8fcb20b43f246f7905a1bda3e4c82d0f911e9641687a48ed320b43b44755905a1d52401c80310151f1640187c48ec7200c3b1479d90221e723a0c8110e811c2e408870a8f8720843e147ad90421eb23b0c8210ec11cfe410873e8fbf207c3ef46e9903e1ba23d8c81f0f611a8e41986a28fd320bc35147e790621a8a3f2c82b0d4513de3f284f68fc71f8c27b47e18fc213da3efc7df09ed1c963f484f68e471f9c27b414d8e4a053237bc7230299005637b80148de71bcc00a46ed8dda0052374c6e900291c760b884e30fa6209c38e80ed0232209432a867b0fa220b43b4820d04c947b622282ec84c30aa4130426585520992133c2a904cd0d7e166835e87e30b3c1f84e1d82e638728e3c2b1238d437e26890dea3470abc8d1517389a645ca8d2c2b1234946a616b91a8a2cf158c8b3513985aa44e28a3c5d5228d44a616a9128a2370aa488d42c585aa0b1288ac2cb2229449e2689126a1cb0ad487250dd856243720ecc2b503b1077e15a81de877713541dd42eb85a20baa24ac4d109290bb616882ec85d30b44174437185aa0dc21b5c2d506d50da616a8368876b13541da43b989aa0ee2117c2b3045d08ce1598232846b0acc11a4275856209d2137c2b104dd09b6158826c88170b5c205440585ae101218ac2d3062911a6269846888cf134c233446589a61192116c2b3045908c61598230a173021c85c50bd856242f218bc2d3062d0c4e1698312861f0b4c187431185a60c421b6c2d506d90dbe16a836e88130b5c204446189a61182231c4d308c50afe15782be85830abc16042bd855e0af224ec4d1093912662688498892f134424b449b89a2126a8eac2d323a944de129913688070b5c201515582ee4552876c4d321d943e615990f8a3d7028406147198f9e1c6405b51e989f617d28f3c0cf01c11d6640c8758a3cb164c2d951e382ea03828f0c0f90271477e3c5880ca3bb05dc16151db82f20b0a8ecd15f1019)) (q (ReplayFast.packedGroup 6 0x13fc2fa53598072014a9abc2b105662fec5a88b9ea6ab019c0e2535380ba01ea9a8c7fb16e14d3e9a382e2a69b0ac415a934b8ada01cc0e253498b4e14fa9a3c78d268b1c14029534386ea15ea949d2930a814d062b087de8173457c05c533f8ac60d7299ec8fd115a0784492533ba3b220c2998c2b105662d425b6c6f10f252d9e28385410fe2200c25985e496bf141c311909296b314c4024819e96ab154c3204b4d875216025a5c48722512d26030856306bd2d1622182ec962f0ac41598203815617541014ae5847a2aee05b91d90bd125ae4b58abb15ca25ac00182b1056607240e68b6d168a2d342b08b55162e4aac5a4820516be097c5a58b590366069c86a8b670fee4cbe2828b718b4e15ea572c16302aa2b945b1c1a701cd2b9635f86ad16ce2db42d985a711992aee5728025157525ae4b5931296ab0ac4159821504122dc45a48b518b9607f24b5cb6d16c625ac5b882b305624aac5a486b50d5a0abc5a88b4d0d22082c33989f112ce09ec4f34b5192d62dc42858b6305660ac49558b490d6a1ab415782a30cd61a3c5aa81cd168a2b942b0805d16a215fc3ff870f00f52d461ca91ed16a12d8e5b682b305624aac5a4896b16aa2d140848b710ac22d7c0e6813515ca2d8c02e8397105a495403e4b5f96e21ad415886ad169a1a44105867304be279a5aacb710d6a1afc35682b5055e071c5b68691169a082c33989f1136a0ae40f08b4b140e069c2d9496b85660ac49558b49056a2d7c5b68b5912d62d54084933126762d140e48ae500fa016402f932ea6772d340848b6d0d6a0ac4356825f26362b940998b630d2a19dc519531b80ba01f24b5cb6d16b22d7c206844916a2143440387830f1a1e1c86a80e90ece1fec4b581cd038e2b945a2805d0ac24c6a5aac16302aa2d5412d80e696ab2db415880c3003a0ad42fb84ff038a2d142b084fb0bf619ac00c8b5921922d4428690ff06322d52996c25b0c912d7e5b68b5f0e22200438687630e0e03a486a896b16b343245a8839507220dec5728b6316b22d760998a2780d2020a4b5cb4d05660ac49558b49055e25ac57281c9168a097c2b081af0366004402c8b5d265a2d8c33b8a2703c215f2996c2b305624aac5a484470bf216ec9964b5d85620abc335857d03c228724b5cb4d05660ac49558b4912d62d8c99b8b45267a111c5ae933aa67b0ac415a855d0abe07140398b58a6770acc15892ab169217ec30d825b16960814123c2b9048d2d763358b5ca67319ac2fc533784be4cd62b09182a65b0ac415a85fb0bf2096c27f8b4b038a08145a2825f03e125ae03b86b505621ab40aa815d0566127c08a8677027e1a544b5897903d6259a5afc71110020ac415781cd038e2b945b68b450ac22d7c151866b0d1a2d8c9968b5d8afe15f4282850d0b522d9c5a88b5d08920d241744b5f96da073457287110f1a04d41508b63265a2d7c2fd840d0892201c5a84b5f8e121bbc30d931716da069c55d8b6716be0d04999c5050b4e1512998c2b1056a042409a813116c62b94996807d00b2017402f8b45265f2d642b681c4a65b0e4c8648b50a65717242fb53298266030a4aec139021e256e4ae895b04fa259a993c4eb0a794c96196851700720bea8c6c31f0a2e4632991c52506294c8631388cea63f170c04c83ee96ab2d7c0b186b502ba1aec197831d16ba2d5418a831308ca0ea42e480a1235217e406184c109354c7635686bb0c894c6e15882af0afe01f498cc66b02120a8a98bc16302aa039a98ac5c923514c4e0b1815501c14c4635686bb0c814c3e1438810a61b0aa432a87e4a6174c2c4f4827d13bd4c2e140828714354c2613e80c70c0a07ac11c822710224c1e3aa8776a60b13ec189846987fe11a2981c6e10aaa16ca923c5d3248d4c0630081eb0476089297fc6550cf94a5601191d325294bf62f89186a5f7076c0ee81b9032e140a925c085249513de37884f6a5f30f6c1a952f78d4e1adc2d952f5856a05aa952c4a50ca61b2c0b8923305164a92979c17905794bc619a918c85c300dc0148053228a0b82977c1050cd21262953c6cb254d4bb6076865504c94bae14b9196a5d30a6c16152e584ae4b92973c76b0fd1467e8cf867ea5cb1b8c89752e38eba1f728fac17101de129c8fa84e0a5c310e424e52dfa5be3e0c3139090a5bf188c3148f84a5bb036423452db8ca6469a824c5ff0c5d3f6e8bc88271fb60e5482440a5815202940b552d9a08636cc1be8ffaa5af12cc25a84a31351425684a8ff6a5ab12cc25a84ad13454b4e1e08930a5a303e413952cf8d4a16da548ca91078e24c2966c59d011e0ee294ec0c725394b2e3b58778a593249c54cc3c10792243a548ca9107822a62963c94d079a249a962c0f923494b0e11c88e4a583172c2fb52bf81de12a48ad526381f2498a3a2c59d2362023c0ee8745032a065c18a83ba829b031c302814d0eb6089a95ec0bd00454aee1f98464a5634ac407f81faa57300dc0c852b78b3a4a7a958d117256207f295ac0c102794ace0b883cd24654a5e94b8118a563174c24c47a98f521f5a957c295232908b61168611040102fe07a80bf02754ab60f5911aa547031c95152ab813e07ea954c0d908cd4a9e27092a5a33e19ea951c2a90c0a07ac113875d0d45469e36591a6a543474c0ee529f811e077294ec605044d489e91387a6a537) (ReplayFast.packedGroup 6 0x2c324d1c66b0be920b69ea93b10d7a05a4355815702be1ae42688077279a2cec62893c3188e4f5c41689a3027e0a6c0ed85b3135219c462a932d0bf526a64d483e314b62ab44e4c1e1139926a652a8aa703c227224d1d3d5279a2cec62893c3188e4f5c41693b10d661aac0af84d113462f54061809f04ea4f6a4d1c677022a268c1f189a8905b2e4c35986ab02ae057c26880c1105a2f541398677022a27444b3825f04f22ec44c592ab04960b02416c0c10ac21aac9ec8c55105a1fdc86a933504ba4f6e90282a2a7b3030420686ab08922fd4902873304ba0a8a9ebd3cd167631449e18c47072e4f545c985610d661aac33586950d1e0a849eb844917ea30f4016850d279643fa9ebc6ab0d72134426a80c3003a0dc427f932d0bed4f0e9e68b3b09a24f5c09a93d9098e19ac206844527862fd29ecc4d109954f5e9ea93b780ee073a92bc66b18a204249db9256a7ab134426a93d380e615b41b853d18d1a13229e7c5cb04014f3605793b8a7970cdc56a53b798a24edc1768bf4a76f4edc1bd8c188eeb200c2f246798eea19e29e4c4d309a21354187831109f2005c1b853c787260b9a9e2c0b723b347642f553c389a2135489c836906d62c342ae84f9002e31448a68c07059614349db90fd10494f0626984d1150a129454453bf8d661aac09a90c90d214ef60b2815701cd4eee56a833718794ee60b2815701c14ede26884d522722c341ca8c50a76313540b284d302ae1344490892d276224fa9dac433083e31542018c2ea7671c2c37f53b186ae128c60c8c4722722c34628839517ea47b407053af85421a52973c65725ce4ab29d6c14709c94eae0b986d90ca61294143930f0eea19ea9d4c475063230f4567833905d62fba9d3c1d3031d4e9626984d10b7616f458193a38142102a202c4d309a21012201c5c9080510160508404a7430b5c8a3539f86722ada33fc6cb0cfd4e76334810504e54e6e2af937d8a1a4df29ccc62f237e13829cbc17904b244ba8fec04923f920be25785db105e4e568df862ea7271b843245391849e08ca9c7d2810a7d4e3601f818ea6e3017c1c09370a717097499a538984ba08029c3c52506251c3638b870c8f731ec4389474b8f721d2a9c2c3ef001a0bea9c1cb6d07d54d5e1f0849f26ad4e0632e8494a6af125423d838114fd4d562f285750a754d0e2b6836e80ff0e3c03f5327a64e15e296ec05f070601ea62bc0fb0939314e2af85a526850d7602f855f06b930ce28b832d00720be25edc21521ee043c406915f21dd2f2e28c92b897871ca4376435d87060d725e0c0cf08c52e661ca82e2970f01c4039827296f7185c96e4b3d86a60c3a59cc1bb020209b2591c18f03ca1d043954ae585620abc09a8ae49643121c8d44af184422bc258dc6d909c52c3e1bd8b0e8def1bdc3bb4b1384422f02570c09915c12b9634682a295c3170c1f84add86f6157c2bf4ac3802207c251bc1d3035d274e3bf881c93a328dc2538978935f0ad40e989ae936b25ac0bd86b50d5a0acc15a85d90ce61a444da9107030a276a3fec8030ff9273e243836a935b0ac415982af13a2274c13d895890cf0d1c2ad40b9a7022c5c4b5817b05620acc15a937726622cf40fd81fd003a16ec27f81c501724d5c5a08b1318662e6416481cd083e15845ed81d310ce2f0c0d38add18ae314a433c2b5055e083c9c140b985620acc0fd81fd09fe0ad400e81c50b76024c59e933126ee4e044b589cf158602e40e68af9135a2ba205cd37726622cf415982b103fa13fc15a81fb003a07144e78ac30b76024c9c08b170d6a1ab4348886716fe2e1c05c8b7a90cf084c4b5856110ce19cc5e389ad83a610cc017821305660ad415789ad15ca26c2433c96b02f60acc15a82af136a27c44ed8867030a08f43ef88090bcd2b0e4b586b50d5a0ad45708b1b039a1a4459182111771273e15882b303f607f427f82b5003a071459e933126ee25ac35a86bf0d5a2b0c5708b21163607340d3869116462ce42d9867303a6169c4e74ac385620acc0fd81fd09fe0ad400e81c50b76024c59e933127022c5c4b586b50d5a2b0c57c8b7f039a1a449aa8bc6977319cc0e989b4958725ac35a86ad056a10cc5dc81cd0d222b0c5e58b8726ab074c10a867313692ee6164896b02f62bc457481a70ac22ad462b8b0a958710cc164896b02f61ad4356869101722ee45bd81a70ac22b0c5e98c57904214648cc40b9886600bc15882af042a19cc87b89e713e2203413d80b8967b4cc462b937717ee2cf45878433270e2f04109896b05620acc15a82af03fa13fc9aa81cd172a4e145eb5387859225ac15882b303fa13fc0d3935515b2313c5ca8037104214640e98783218a063a9c2c1d327070ae44d85381a702143c2858bf6a7030ac415993570a1a2d4462b537f803a020a9bec2e726f743ec2bd53798b7607f287bc4210b7a43da9abc1e926ad4dde15882b32555078e0e981e2a6ab0ac415a9354a6eb00dc02950f3a1e630a29b9c56110594dc623d835ea1c301f425590e0a6df01449b6d19b0a7d4dae9b58029004a2be29b5cac7005a2ad29b4c5170a7d46862e491a0a6cf4514172536580ba017c5bf934d17c54626014934705c925ae4b581a1262d1c8e3ca87228ac7158c8c49166a6c70ac415988cd11ea07ac4715361804a01429afc0990dd14d7631288cea6b7))) (q (q (ReplayFast.packedGroup 6 0xbcc35586410de21e64284802d133a4f1c3c186eb0dea0d6c3118a97159e00dc9d49188952f1e6426984d516c247541a78a9318262b3c619839f184613541eb435b805a14244ce93c70f0a1bbc3ba835a9527134c26a8b6123aa300a37ac7991526146428b86f495271e646228335005a14244ce93c70f06307c3c286ef0f1a1c1437586b90d5619041ad8629178a2a4c4d084fb152e2a740d08b72953b11bc88a4a9798164534018805315bd2a4e62284d309a2112c61a8a7d88f611bc54e499d885a108c6224775805a142426884ed0a32145c37a899d085a112c9e38aa30f1212943ba499d805a134c26a8405081a4f1c3c488030bca19c4437cb6f23aa302237ac4d309aa2dcc8ea8c0a86b70e4c01685090592134c26886f5183e311421193c70f061e3c4378a7d05ae451c2028bb702fe1f7c54684d506b6129c060899c94fb13442258c3508f62a8a4d0c4d309a24e8a437c4d309a213c42dd9371274630d237ac02d0a121acc35584d1085a4f1c3c488030dea112c55184a5094e179455489a10b7616fc2de869305322f545d246f5885a142426984d10142102c2dd85e50ce24bc462046f185e61e6460a8c4d0a0e0fa4378840d0dea21bc5f8837d05ce1e143778c390c464bc2437c799189a141c35586b9139a30b43208c390c4621bc1a08ad090df0fa426984d510de115460291d516ca2b4453dc037233921be26984d109aa2aac54b8357150d1bd60128ad08de330542028c2d18920e0c62687990d561ae43208c390826188c54043e989a6135428c851716ca475460242f38f321bc437a90c915262b545f8837d005a1e642848403185a017c16684d309a213545868a7d14fe29ec43782e707ce0fa41ad87830dd21f7c01882f3185d2c362018c2d082230e256aca930d662b542848b0d1676100c2118c2a9677100c59d8c30961b105c9ab4ad58702100c03b86b302ae057c2688beb08f64d5c25784b1151e265c150813e9527100c6078c1517ca105c1c986b30d56134453f84a5094e2a0c9d789928deb100c03b815702be134459b8b2d02762cc423d86f5133e103c59a46f5965a2cdc2018b310d6612c49ab46f18de22cdc59686f5167d1e7e377853a8deb017c1c0840d0f3214142af86f5166210f4594802d05ce1e0c3c687870f1e1c443fd8b0c8deb157c1c0879926e21e3c3fb855f265d1bc620680770f3205a40af844908822a4c03a8b9315aa15843788bf504ba460c399873917d62f945f886f526e11bc62b0850500ba05f42208449081a311c1cb86f1181e2f945d185c3005a0b9c3c1878d0f623062378cb3b17d611ec9b8879f0de22b845d04b3b872e00b417387830f1a1e1c3c787110ff62cea623cc1517e2209c0168c3d8b4e4e6a617c511229a301260cc441181e0b3c609840d01320fbc00a845500622ffc16992bc980f097c8b34bf58b962f5604f8200976309748c14b9397022e145c78509005a0df455387830f1a1e1c3c787110ff62cec5cb4a938882112420686ab09a61ae42688ad515262fbc5f58be517e211ec413855f150a4dc4237879f151a1bc4324825315c242cc5d04a938f3214141648395104a1e1c3fd8a93182a157c5b84a93859220943c387fb0f1a1c443c1878f072a00b43cc850516761e6435e86b30d56071c34a8bc90b6619dc2d38a929677017c2af8b0d86be017c8704ad58f321aac26986b909a230746248c4118622fe41be847b0a1200b454282e708de1e0c54687b10c92094c57090b317692a9626884d52271274637587b107de0fb4276835705e920b601f851f05f1201e2de91d921dd1ed68df86328f3320b460c8c510abe2a945fa837b13a2311c56a8c2f08f6105c3ce87b518aa16f41f88011000a0d7c3cc88068f6b2b5461789d1188e20b460c847b154a2fd420b8c510f3a2b845d88b0d16762e4c859479d86f6157c3da86f10f3a1e241af8003100d2e4e0b28157049e039a586caa517ea27446238ad5185e105c4168c1908f631441bd855f005e025c40387830f1a1e3c38d937106be02d4586806102262e4c0e58bd495ab27446238c51105a30645528bf506f6134c26882d7228e2ec456a8b3b005e10bc04a88070f1a1c6c05a811102262c340e68bd495ab27446238c51154a2fd4286882d18320dec2af84050882103462a8c3d0ce24f2c87e82de93a320b460c89d100be2c3402c8c07279a2cec060808293a305940ab80e1105a3064628855f154a2fd41bd92570f061e3c1af8c07276210ec6178c3d07d227440148ad4a4af301c2068c51154a2fd4286882d18320dec9dd82de980f31444168c19154a2fd41bd93b10d661aac26884c5098e04246038b0d026604dc59d8691005e4ed4201880714fe30bc3c683e90e3602d2603c4d1098e13146288aa517ea14344168c190abe017c0169256954b13449e18aa5098a131c9df93b8954b4f0c9968c2f180e3154628882d18321acc35584d1188e1a3c20c847b0ce22a929e1d32d185e301c62a8c51105a30649d886b30d561ae42688c3d0c824ee42228c470d1e11ec338846f155d4cb60b28157139a0382603c16502ae43240704b6992c2129c4fe4aa786fa0b9a4e8c4d509a64ec422a8c0723aa2da40bd882d18320b34374803715a9273621f8404905b20b461789a989a6134426a836b06d2007427f840a905b134426a882d2272) (ReplayFast.packedGroup 6 0xdc4347864108fe1b043ba83e88d830b242b0817d09721f7c6268c390f06109c412447f8ac205f428283a317e22ff41cb8671110e441a1b8c56102fa14141b889a108fe2fac1d187ed059e00249e487eb0632150223fc5610a0a00b41ca8a7b0a32145c549833508fe0b8a1b8c56102fa14149ea86c10d7a05a40b286b909a2135427d84ff0b92172c1b88017229a1fb453d85190a2e1f8a53dc2c90ac205f428287e109721bbc9788c388fdb2fac1d18bef17c20b3c3f083290fd91f8e5ab81db22f912e61ca802d059215840be87e30fbe441c3858783263612e441249a98ac205f428289a9059214dc1f48c2d083a16f48cc8824935315840be850517d60e8c4d48bf088470f9421149a9859e0e5c33885bd220d268e2b08395005a141487f82e30f1a1c4425b931a88474f543cc84230c462e345f78c390a6f0b24216937321f62092211d3d50f32108c5c68bef188a00b41ca853706320c7c9e48c028a6f158430d850521fe14dc33585bb0be9108e30d87990a0a4f542118b8f17e231342b0802d072a0cd487f89a91345108e3cc86290a0a4f541cb84db275229ec5c08b7908460b7c0d08785168e1bbc28c934894f74ea41cb87990c3614140be8561135226842fb85f5081a19ac2bf87f70ffe1e2c16f8beb07460b3c00449a982d24f5435e81db0d82059435c84d109aa13ec2dd84ff0b960dc400b917d229a26a401683350a6d26a62828be107462d4c16581d3223114de2b0817d0a0a0b2417187830f0e1f7c3fd85370af5136e1cb850517fa2e6c016833505c6158423fd3510f0d0f969ea80770f321af40b486ab0d72432417684450c820f945cd8c4d072e136c23f81a103b616cc5b9887d8b4e074c45a44db989a057c26d91fb0de90f9635c90c90d560bb432086b3088a1a3c9ea879907ca2e3c5c683970ce2188c54a43e5a1920bb422289cd0f3221f431183e5185521f635c90c90d56190435984450d1e1e6435e85b309aa0f6c26a8a91184e19c42d38ab087cb16f4167856102fa1414311847f187206841cb867116c2146488342f3800e1e6459f89a918620bcc284887d17f10bce3cc8007167e26a461893d5172e0bcc1f3807709a213541b4855d10fa2fe401683e50f060b8c1728393083a312462c888594ce073a1f2c17d07c921f626884d506d6005c1b484f9229a30243cc82f307ce1acc35582ed219247b42068c590d1e312462085bd0c4611545b393c090df074c5914459803a030a1f3c4d309aa146428b886e87cb0b3c86a87df2306170c2de825d176a2fd462c42f386324f246048329188100262b090d50fbe4cd42e185bd04ba2e845fa8bfc800f0bcc9dc84590f321af435585b3005a1014442800723da2faa003d1ed0a0a00b40048003000e134c5f283a30abe0e0c2d38b710fee1e3c3ef835f0b7a0f9c1f28bfd088e2a7a279c4d309a229ea22cc2f3277210143cc845909e630746188c41082621f4442d1ed17f121f602f850706fa4a1c553479f89a21314265840d02120b9c942807c89e70bcc9dc84590f32307462c805f088e0bb45fc837d15b6142419c928888b34ee417987990d7a1aac2d9845909e610342228447183e2a5c5fe44f38f3e101426984d1181e169c53d44598d7a1aac2d987990a0a0bcc9dc840509e622146078459059e16f42d382ed17ca0e5420e82e710fa1e0c3c387df0ff615842be8b850ce6071c5e448858f321e7e282855f07061e7c388880116e11e7e1c1805f09a201f408484c6899313443c687870e221322279c79905e64ee42068445110a141427584f30abe2f9460985a7104a188c19a879f0f09221617993b9088a10343cc8505080a22146078be5059e169c1ca937b1049221635c85d90d560bcc9dc8641088a103435e85b30f3210141668383152e14145f583a317de16f43118b710b4e1fdc44287de952f0e0c61e44c98ff601f42bf81090cd6132253ec519006e063a53dc939128e0f8c4a04a67826a134422393d0880b10ec202499da50a0b8a378c17f0fbe170c2df8b3108722d0a23ec4d908862d0c59a85bd0c464a4a1adc33915710bce03b815702be0bcc1ad8b37165a04ec23e44d989a6135428c851716324754595447d87022d0c3cc86ab0d722cd432086230dea136a212c34115711066253898e86b70bcc378835b08fa10641c089cd0d561ae4268864109b22674212847b081e2a8a212cc35084a2a024cec4db01821bd6253899889b7134454644d987021344615847b1519106637882f306b611f41c089cd0f32106426c8623185611ec26886b30d5603044cb84b70d1e2a3a26ccc45186a11ec26984d108de2a1220cc4d309a210646228c35081e29f220cc7990d66188c615841926ad11fe23f86250c462efa23fcc450c522f1223ec799183e11fc23e8623182511fe35586b90c8111f660f89cd181e10643cc8c13139a303c23e847f09b20d0456544d989a229d453584a70182263a23fc4d309a20d0c5ff84551556128c543447d9826135c606445989a6135428c851716b647545ff445789e213ac9c243a389a6135428c851716a647545f0435b8de20bcc1ad8be50f322ff45f7862315661ae4355864109a6134426a8ac9004a0d0437a8b5323aa2f841a78a6714ea29c41d183a109b6136423f847d08b2115c8b646f597de0d045fe86230a0e146453d435b8d72)) (q (ReplayFast.packedGroup 6 0x339a378c01901a64c12360c52906251ae6021816a87930f241e1891c8d5706641194571885a10cc71445638d72158c355832d0ae1158e35c856319ca0c9467546b98d821aac35c85708d83158c67046b98d560cfc7e745718ae23fa2355c3330d551ace28c818e8d570ce419090168ae30cfc1938fd28ac7158c686831f19e5158e198831b19f114ee923820089ef129c270447d88de11f227ac4f507220dec7d144f59f1e0dfc7c4421b83d6086a279c56d00e613041b744f18b2a140a26dc071091e0dba26cc6a90d621a3a26bc6db0c8113463719396899303bc23f44b982e2046223fc171023511f6368904888af16fc0f744258b9617d2211c6d123e9101627b83ee880706d497543e7842a0f9a1f4c3c72549059604f80c282af107c553400782ca055c8f9800687cf044c33a880687cb1bf438a43a3815e001a0c6d0c50df5057e0be81d30f9d00263828796800f06343cc8009000e0e8c59f8b4516521af435986ab02ae057c26884d522722cb41bd81cd03922c9416185b304e6169c5248a2f04f227fa1d1c18d09aa001c2688b4322722cb43cc86ab0d722cd43208623039a2cfc5a186b30d56134426a8b250d2219cc54d8aaf06ae2a520c6c009000e04cc26884c700120634003435b839a1a420c6c4470d5604cc35984d1039a1a4426540078012001c3cc86ab0d722b8c588850506b62bf41d18b15274a0f943208b070c46169c0c643e587462c543cc835b15fa101458186ab09a61ae43208b070c4611542098aa087472c442028b030f321af4355844707450d6e588840516061e6435e86ab09a613548ea8ae706b60e8e2d985a709e50d6e28c8505080a2c0c167840d088a111c57d8b07162a4e7c31193a506b61e0c3f5880926aa0b7a1adc51902f614143ef81690abe2bac9ea8b0085e71bac88a418d8a2e101458182cf09a610342228afb160e4e7c22a853b11021fac37587b108ae1f7a0b4c17d0a0a4d02004c0070f321acc35584d302be135400481690cd61a3c34a81c7039a4bac5758b1117ea158428285a715de15e43fb87f9218a1bbc1798af3031a2b9c8ea8afd156e145c1969348831b14640e9822103190bce28281cd03422b9c55b8b070a320d049a441698012001c3cc86bd0d6605a4355815f09a20bcc9de83e7039a07242d981db04e60d6c1d18bf503420f946248b6f17b22e5c5da81d304be12944de43e582be1acc13981690d7a076c1f28bad17a22e3c5b285a704be074c4df43e582d21af40ed84d10cee2d3c1f28b7c87cf1e6435e81690d5613445848b110cee2bdc0e381a103b62bac2d98ae707cb074c2d384a513950e8e62c8c4d0cee2f721adc35b0ce219d458881cd17b10d6e5848c490ce607345e842f38012001c3cc86bd0d661aac0ab815f0b660d6c1798b09189207340e485a705862f441398a5f147209e4503435b8d7a05a4355815709a22ab42d38b11039a072416181db1392296a179c4d309a20d6c2d38b1107ce07340e48aa517b22e5c60e82f302fa0b3416b9147139a26845da8bf90b76097c284856286b713442518a8a85e7307423d8c3080132cdc59f800715c61e6435e86b30d56134426a9139165a0dfc0e686950b66169c545400780122cd400482f3000e1e6435986ab0d720e8c5a186410c460d6c59b868f072e19c454a435b96864f5458e856102fa136428282d506b60f9421b842516620b3c23e43e5881a134c2688b29089e0b2441291470f061bc458f435ba7aa2c7428282ed165200b41ad83e9084e0b921d1c00727aa002458e879905e614141d183e51662100c1768b29005a0d6c20883e905c9100e9ea8b1d0ac201742828443165200b41ca835b09b50f9621c840287470024179800727aa2c743cc8b3707462cc4201843d16520d6c4d143a385e6002459b839700ee055c0af813b07c20e8c22683e509ae2cba1f2c4d309a20bac1a18b2b08aa2a14253899487470bcc1cb8009000e4f5458e85610f32136428282ed165200b41ad84b921fe16ec99c40098f320bcc282800727aa134426a83e50012101423f84c908462e041d18beb02fa158416787e10f220dac1b4801709f245345f0832908aa0bec01c8ac888471e6400382f307ca0024264847f080a4f54278842308222e22211d3d5084613d45cd45418ae214ea27ac505005a0e5419a82e30f12200c9ea84d10c461794339866b16fa04d426544f18f320bcc282802d072a001c1f2800908fe0cd4171878d0e224d4a264c47f080a14149ea84f10b7613240168395066a0b8c3c190d509ea16f42e18423176e2e6c04f9389266913d6282802d072a4f545c4805d09b743fc335879e88ff101423f8c2b27aa16f42118c4489931014359815f17d616f42e18bfd1742299c1398bf488ff2fbc9ea8b8d0592101428293d502fa15846158423188a107441287830fbe146428b8a92884701dc44243e98ac201741ca802d099100261f2879927aa108c0048b8d170200b45c783970a0a134c26a833505c61e14377847f231a14645c191d5168d0dc633885e48013108c1f287990a0a4f540be837109ea13b42dd89a113520fa426d8bef17d600243f5854106320ca49e48be089b716ec4d084ed0a0a00b41ca847f1856170c5d48bf51872105c12e873288ff0cd4978928105c50fa662284db18990dc621183e50f32141435986ab0d72) (ReplayFast.packedGroup 6 0x307c40d862ea33f11bc5fc519d867231b28b8d1710be946363129082a09312d447e4af3a092180446f44f795e613da8c1c2ef242d451e32984ab01de451a3a6c74d043127f632a917f09c9238625984a513f91e6642188dd11c21e64281517b879a22b28bbc4bf0f3123be0f588ee967b2cf41a5516d8d521adc5aa515b8d6e18d462c91c497fb02141e18bfca29b05bc14282ba985712bc6154bb5847e2ed23e5c4fb09fe167a079c0f30cae1f2a8a3c119105320a48c95145895a4e62892c7810bfe4c343bb51218aae16d2883c14f058543de36390f6a1ff067c0d4467f89c24a9c3ea87d30d3e205c405862b0b4e19fa87ec1eb0faa1f443ac87692602074c13050f782e2137a877c0ed04fe456a870c6b10d52130c856c5f10d1d137e14584dea09f452487644df896e177426f84e08fd34c3432a8283104619ea3e5c7cb0fd1406653d828301da4a5a80bc5210ab513c62cc84f088b705cc22d4d718d521adc6b8445b8db208f423784e508b61f52567cfa7159e3e4a7d1ce250b4e388a3ccc3f90f3138767bc8f4d072a359222dc81708b617648244dbf832a012a5eec23917b935c612d85ef0c89314e12d8c529ac331642814c7b88ca118406b831298b30b5c169846098ab0b5c2ea85028f9b092494d81930f99314e35486b70ab2192234ec23d15cd116e30280c70d621adc3df875908b64a741f081e90bad18d61fa91728c6318d434e863098a31a342fd4c4d84b64e4a61ec6cb18792de60678b78983f1f643d584dd18f6492c250889106aa307c4824c49812205aa61cc5dd0da230e2623c1711121308e36885e1095a308a622c4b3050e47c44084c41819e1dd25f5c173050a2faa3dac60115ce07ac3da8813028e1d544404c3d8966137261cc4dd09bf1f543e98817101618bc34f919288ff11fc26f4c35872e360a536ca7914da17844fb4c31952a17845004bfd818e2ff2617c8290231178e2f188ce985b0f043fc4bfd85e218145fe4c2b850e2c02613c62520b9308e9ca84dc8fdb12dc25784a5112224043f68904983f13048ff4815902a18ba60ed2d3124d3066300930c84471d543b4822303a6098a60ac28b16e5303e36885dd181d304e063845a981f12dc51c828b233d303625a892498170aac9734c09a396138a23fd13508fd30166348da506723602601c795171d2ffe36584af09c12ff691383a697f312dc1448b0097e311d482e46ed8dfa1bb25f5c4b517d52fbe36c8beba3e21e0240ac80b10292f9636a84e497c31b5426e4bdd850a2c7259dd17b16752f6e1e18b1c95b71b5456d84e497b30bfc2cf4bd1a24a1de25e4d0ad1ad6357c1bd8d60978b19dc3398f80976f349c682838318e12ed61428b00975b404c1908fe49753074c5c790c70f9d2e9604b907897471fac8628b8e973703641194b979a1e41a41969018972717747e64b8f8a3e4e325c6c0f903fe09c25c4d04b1b760df48024b37814e2cda5c2c16f051220420a2d0851b620e547fc411f823e3f541958ffa823f0c8419b9024823b04740a2811e9707177451c91bf0c592e060768b7d816647325bcc2ef08cd2dce25b8a39226a047a5b8c6cb0e392dbe21d932896cf475489f81d696cb235411d88be8847233c465842311152d8685a8f710b4e3dba5adc43908c9293e52483c1149d2d5e082827496a7451402b474f8e9e1d5a033c08700cd2d3e28c8a7d0e4f1c9c29f4b47925e0f044924b438576274c3194b3f8bba4e54272482f8c0220ba59dcd1b214a339a59bc26b04012cd683585a720d92cb62d38fea96572cb45954b31a0ba169c82f4b2f9c0215c47184b2d8b5616a47174b2b9c32169c70b4b298d521adc3244b258d8e17743174b1fa18e063a3cac72f0f2a445258ec17315f92c668bb9352962b1afc35e81ff03fa09ac051816a962305cc3da406780ce075a586c2f108b92c261498200960f36f469d820d1ab12c0e19a8d1e96033874890878095fb1b6491f878095f716741ed4af78c4a4222579c65722fd1ed623a87b509c92bbe0c98a8495d71f6426e4ae78c0218ca571c029269d2b7e8df84e495bb03e41384adb8fae20142d64ad58bba08fc7a24ad19ae20dec6b74acf86fa35ea565d009209e0df46df4ac980520ce40c6c03714fa06340284ab987560b1255bd38f05c52ace01b9346956303d40564aafa30e4bea556c6b1259d07de28081f69353143487f441b8c1e26a21f3c41b07cd0dc6285837082af00bc0ab4aa9842a43da417c6c7105d2a9e2858bda80ff009403f4aa586f64e6a551c50526912a7e25292da8e3b0a0438e49cb884e272a27bc17109ed132625384c8953b00b45534a9b8a1a2b7254bc50518a52a4e042924c81e703cc90e4a8b89524722355c6e5225d035606a86aa950b03349c844698c1e11a253dc28325d9299e14b9262947305c4919482585922092410c2c910411f3e0be87ce8f031b643c04a2f88824c52503c05d0ac206c24e6c33708520b924e5c50f066e0b924e4c48706dd26f609a80c2935314048608023060e119a4d1c09b0185268630b92a8910f148429186c2910b05dc974482f88e620ba3f6c4bf0fd922063008226900f019c03181da8ff3138c3d483a68fdb0fcc3cc47e38daa15d48cf92b28f3f007409780828f3303ec24c477582ea46b238ac4fd0ab50c6e18d8333064e3f4218dccf50636)))) (q (q (q (ReplayFast.packedGroup 6 0x4ea44854bfd96ca1aa4902824f276a18049d882370da201dc35886b717fa4e5c237847312824e6c8da80cf22c645cc2cf91170ace0734137939fa72207844b2939ea723160c35b8891120223a495d827f181624125fec6a9240a311c12793b5276208dc36884e50fba2ff43bf939497fb180435492050faa1f7440b877f164a18bc5fe890b0bb20d6e35886a906b5480e9d1890696cb19bc35f86bd10aa2d940409203217e307e60f91010352006434c520396ca05d404086a910aa1ac49c882a10d2a04cc9015391846e4e36354920521321644622c8cf121225444938c1d02e61b646224a938b1a2ae435886a915252d963549205213216343378b650b6a2ae442a86b1152707348db8695010647140328a92a69f1b645f5892696cb1aa4902909910aa2d9411b88cf0b221adc484889f12a22bac36c920d183a1c7447b92c383ea47125b2c6a9240a42644678591121225449a781730db24c3c3be87d9183a138a549d1ff0b92127426346cf8db22faa337c6a9240a1adc33787a715d511fe0b8807703ea23f447483cd096a09fc23f466f9526155c84c81a70a6a1b3c9d880770d621aa435b866f08a6033c8b1917301ca039c05780a102ea030c206843b08824e6c3478b651122290c295890a96cb4eec9cf466fa76221ac35b89410cde03540668b65183f0204915910096cb1b3c23785ff0c6620743bf881b0fb24e345fe889102e22d942724bfda29a2f760f088888cdf250423785ff276219bc9c8938d16cb16a47bc4adb8b522b6a588c0ab08112a4e35b8a930f4f068c54243c3921223ec45488ff120602141e186d10f4d2a4e9cc8aeb034e14d480b85af15252bae5758b6512112bae575823f047a22ea575d2c3119d2a4e2c886b10d52160c5498b1111f6235445488ff117e18045fe8c1f0da20f0c31989031216206c3f68aea96231aa42c88a930b1a0bac16283c91ebe3dc47a5837b121a23643008b109533230456a891a87932a641e4890c952724245498bdca76b23549da88e2a77f1b2c3fc52c98bba178449e4bdb853a455a588c6d316212a4e48c88cf116e24c4964892702e61b642728bdb0fa209dc14387a512a22a4c8968948a7774eec143828911154eee450828511a12f7648488cf113e23949648bdca74b007c0414ae78da64c544e98ae695b72b6c9d2917a8d9f1b4c3678906a76b078445253b1a762228a9c6c89d271a241a9d8c8cd03c222fa9d7c8bb11a2306445e4b438d621aa488f48858d52221484c886b272e11bc5a189408cdf1aa444289410bfe21ac040866f120e23f445f90bf079a4eb6611877512012d0e0ba86b724be479c183922a8cdf05cc15386d10d522214358858315ce250440d88130bfe1f645a187e509c209dc24f866f0d2a4ea28bdd17b11694ea645c81e1129d4e360b7938c915723ec45589169283250445853a583c24e8e1e688fca73f07843c0889d12721df41f9871f0992251a4a0c90303c225029cdc8a91146222445888af229a0a148b983f30efa22cc38f84c8a7334e5c9cc915b88de11d4239891322b624429ccd3970d6e246442a846d238a11c44a1863512754e5e84c939708ea245a9cbc47511f622ae0f088aaa13342644a65395920e23348a6889ca7231b44573881b0fb21394623c173188d2b9e3198ae7271f17fc46f538d850a2d0a84cd09912114e26050844aa70b0f6c1a6537b8606012a974c6b703ee08c497491c4a6e315848b75357887e175a856c6b10d5242b29a8c11511414d3e4a884b7113d4d262e485f4863f0c7c9b4447f81da11fa80cc1eb20314d1e7ac8f77063e3d329a0c03f1645286e13f8a1aa6731b1c38e53358d621aa415086950d22130c2fb532d837601d236bc6d705752eb60378baca62b1b4c15d53058d6e316423291c507fe106a97dc4a7148d2fe65fc899b04fa25c25fccbf904f628ca978cd751f424bb61be8f8ca5d3008410052e78a520c5a96dcfb10b4e3eba969c37d1c050fee1fd849ca59f15d48d352b3a56616ac2d38d0ea56734342d48d26930f25944f78a2304fe261a5a1c6d316850fee24d83fb099d1bb604b86eca5533de42d38f76a537145c5515297804a009c69c5293808a46fa944c039006e399a598cb310b5616a484252859fee34641909020a503047c68e52639d0e074c7624ec39d86074c7415257a4ae0cd41a08ccca4af3e4419b8cdaa49b0a2c53052339f7a3e3419c8cd6975b159c0e2431b86362eb468552279a163f9419c905ca43b14a4187517d802e0664068804a8a431afc35b852122fa06a2705ce0b1c320dec6fd51ff8d621aa42f8869083ef03540fb497984f20a141438978a3eb14647334a15847e285253bc6d30dae29da8c0d1810a520d3a4d2c46d1349293e0e78271038928f623a846f1479290e52783c7079a290a5b9c17116e547ce3cb870500a947c62868ae295ab0a1c56a49e5850a0a1c4d54975850a09e44bb4953850a09e44a9496592ea259413d89e492eb0a1413c8974a37f1afc35886bd0d5246fa8ecc27505452c362b2836c8f4f17fc17883a70f4e1e943df87d1275a2c328e6c06500c605aa8e5c043062547260f5929ca37f14bc0cf4c15a17e1dd2295c17118291486290852b0351307e300823b0da2164447f86b10b0623ec23a83c317fa240c8ad8c1e984711cc61151ad8b220f5a60fc9010bc2) (ReplayFast.packedGroup 6 0x42645ee83e920921aa49029099276241145ee83e9029a241c13f80ed16fa108c62382a90da221ac2c186b70f962a14906819b03d245240d1894716b6241488d86570ede1dc435187d90c3e13825adc6b1097a48cc24a85650a05251e35886a9216a138c3ea87d10ea21da410c911b0bb22414411c4bd0d1d1f2e48388a9276242643688aeb276a180487e8c0b09c624142d484bd1efd05363549205115241145ee827f01da2df42118c4705521b444358583046e093c9da860103d6302c482923309e223fc042814d1282033c9c843e98d52481413f80ed16fa108c36886b7047e45343bd87770ea21d643b483e9276a093c90681e9042e1de605780e487d318040f592ad2602089c94e8261018a25040e992bb116502fe3549205208a4ec484c801b0d6e0fa41408655017e1de44119193093e12bc2528901120a03ec8fd47798d5248149d890450ef21b442c186b7261a17fc3008941276a413c90647798caa0a0436886a9240a1ac42c18237049e4ed430092a3261a250441187ed232502fe0ba86a9240a411432a93b10502177436885830d6e08fc0b9930f21461dec3bb87790846205c986880b08fa18048c98941276a127c31a824f241a02fc100467f8d5248149d8886b00361afc35886bd0d6e2d6c9d183e902ea03e414a92d1027209c40dd80bb217e48ac0b58041011a2a143e581fe87d342642ee86d1188e2f7425b828b128e241c33f9099128e241c2ee846f08e64e5c4a08901019e458c95d88ff07d224124a3c4b70bba08fc9d58bb508de11cc4a08423019e4aec8a2894696b71aa490290990da221ac00d86b10d6e0a5c3488695039e176424f81bb217e2d6c92e8c4709c21f5440b92a72552483406a9264a55342645759278a54f08dc12792798c5e18049da525d8d621aa414b8691258a172c99a4b5b88de11cc4a08b5b08452f765ee889c8c3b1954366861ca47f12dc2598894a2f319543668c470c3b138c3e887d30fba4c34405877f0cf618743c050a38bb611cc25792a6a08b428c47a4fdb9b6a0e0c8224827a2f23f6c413839707263f7a425c28114390f0642683c110950f261de91210791480e2c7858d0d620a5c8db92030a0548ce25e90aca4071aa4358869523fe172c93c84c69833227c467934f12112f4625d8bd08c63274c3184b2593a62c925c1c60111191a7e485828b117d194636388a718322292327c6b708c9003e16584b7051628e43e9880b23261944327869f181e17743ea88170d9643dc23e8b8308ea145c28293690fd61bac3ef800f05f546d621b834ea28f00fc0c85145920a07844594bdd97ba2242851d0a311d128465088891050623a279cc57525fd262e13f82811315309e1428279111d305679b8f4306f63ce25fec287050228925f5c28b228d2d9692b9232942309f4144888e902716ac2d490908847108c480466f9ede188c7b945219ed6309c830442392720784457401b8d52481400d414793e208ec508401b828e19bc8a2866f17fa051c5b2801b08de11cc211808102ea44ac60a442388de07240e680e503521ac435b864b26fe2fac8df80c3241a204c31a8903047e232200dcbfd0cde1ac435b8423039a072496881a90a420084280925d00352a4e0b984e4884719bc5fe81470b1e16345b280770d6e07340e485b515261b4462384e50fa21da426f8aeb241a07a42118891108e22fc48585030e3a07d44744423847e0ae444588d1084629ec9ce88bc910b05cc91f817315fa2214468917b84fa22f25fec1470cde2ff48a2c3bd0b692ff611b814716ca2ff4237847317d602048ad90dd182b42dc4278c1497d711cc237858f0b1a1b4435b8083003e140c60f8635112e24044638beb123d307e44c890312422fac4644bfd849e08dc0a3859116ca19bc3588bfd010207340e485b525a20f5c60f8af321bb033c9824c1f908e235447e88bf217e18049d64af38da21ac42c1817309ca1f5440b8c0d236e1764579862e981b1b440b984e50fba1dfc3e88885275d2ff611b814716ca19bc26f85b515274e9454944df988e1b4423f890b1122137c45f4adb850e2bf2442cafd261e167e13c88f888ff4eec57e41478cde051c354920510d611fc290c081217e1afc35e8c1e88ff051c354920516ca19bc35886b708fe4e5c237894122c2497c0679173039a072413983072292148223fc59f0d5248145b2847f120e08fc9d8447f8d5248145b2859f028e1ac435b93b115d608fc906889108fe07340e48813a12e45841398bd48b3f19bc0a386a9240a2d942cf90b5120e227456d93b08b3f1aa49028c4716ca1b4427287dd0efe4e5433792a9028f093c11b86a9240a2d9436880770d6e4ed4300814710264e5c2378473128246d48b191730b3e445c2b381cd21ba2ff4040888497fb1adc4a09173019e4ec49cf939a90271aa4902824f276a18049d8823710d61b444098081240645ec0b981e1217e24943ba89390bc24512409c6a9240a4ec44098907113a2b6e6068bb490271aa49028c470b0616ac56d414796ca2ff404088850d52481412793b50c024ec411b86b1028e241c492817315fa308c13b82871272253c2618694828f1aa4902824f276a4ec411b86d10d624ea440d88130fb21d545f2814702e622040f481eb11d203e414a8270a7531aa4902824f276a18049d88237164a18bc2ec835b2747)) (q (ReplayFast.packedGroup 6 0x93c35b920d001e02fc35886a9052e07d48db86950bee111c84b43e981e6093c35b920d03d20334542800f017e1644354920500361afc35886bd10aa24244678c1d25861b640b983c308fa23dc44f91b30b961a3c24f84e30fa21f4c3b49133223643bc4a4923312750f0e0ba82a10785086e3a8821a8787187c0e743a7854244b2079c3a70d52481457583e9001e02fc2c883c3117e0f24354920511aa180447488a9055a164447f88470da2160c8e288fd1846240485684bd093e03cc48243c3874e1aa49028aeb07d2003c05f85910036116c1e481730da216442c7858d0d5248142c186b709be11fc1e1847d05762c743be84730f56119c4579183125511f613b8c2708fa073a23fc6d108fe11bc23989350eea307a26fc6d10d524814067847f08de11cc4278935238a438460f447f82e611fa22dc591079222f40b9858f0b1a1adc22d84df0786231c2398afd04ee09ec0e7847d1115137e0b988c908de11fe579827715f9116e42086a9240a033c22d91c4874f1aa49028aeb07d202fc2c885830d6e24c445b8909119e23dc4728c1d010a1b640b981eb04f20aec3bd877d0eb21eac94e83a716f2250a1f4c00f017e4974354920507d2211c90143e988fe1aa4902800f003602fc14b925d188e0fa43688aeb039e06ec3588695093e46dc2ec88df09c6137c3ea8add102e2ed45c1862e89bf1b443a784e311321f743bf914c88ff003c05f925d1082480a1f4c6a9240a2bac00780bf24ba164460e8c18878718d46b042238da22cfa075c4b309c5003e05f86b704462a143549205001e068c2da83bd07861644127920d229243b40f480eb07d111f60ba861e81d71b442c8858301d622a44748903055a195423785ff0fca1f443b740eb8d62160c0b9847d0bba08fc14393ab0e9e1e0449f88b1125a23cc3bb80850caa187424f80ea88fb05cc15386d1119222f423785ff13f90fa6368890b11a2251411f846f079222121e1c0bf0b220f0c111800f12a2307436588f7119e093c38e9239113d088e00786a9240a160c111847d121623a445f88d50d8e0a041f4447d8d524814007822315d602fc00d83c30b2211f41e4817308fe1b4c2c8858f0b1a1aa490286b10b061adc442847308ce0bbc26f827705461e043bd877d0eee1d443ec87ab09c62b6c24f84a50bba19443cc8219242e23ba26fc6b718b211cc2c7858d0d5248142c181cf0a06187c31a8175127a23c491f88db22f111f63549205001e088c57585830f96237c57382870b3d088e5758951116e24244678bfd11ee23943c0865503d61ddc3b481490445003e05f858f0b1a1aa490286b10d6e2c54007824f150a48340fa847d052a09ac0d1850318aa16d416a8857108220dc24e83bd0bba4a94428447d88fa211c281447d8a06109442b8ad51081003e58a83c3017e1644354920515d611f441788a907921aa4902859111fe021445f890b0d8e1ac43f685a10b06193c88b84df052a311c448800f0ff1137e35492050d6209c459c80f915ba137a417c47d0d5248145758b15078602fc2c8882f04ee0a541e487810efa1eac3ec81730da616442c186b709c6119c177923f15b722e490b8932905f006c05f83c3162a1aa49028aeb08fa05cc23f85910b1e16340e781bb15ba0f240b98adb105d2b7686e915a905f1ac435b88570a0618d449e864f08e6445c56e84de88ff1adc46888bb108220bc4638635238911f6354920515d62c5405f859108fe242c45f89030bba11bc23e881b0fb20f243b7cc3d11f911fe3549205017e0f0c58a876f15d6163c2c6801b0d6205cc46f847f04ee0a5498a8b1d0efa11bc3ec89451472226246fc0bf0b220f2223fc1730da611fc427894511be140c2ee930f105e4eac3be8935127e1f648bb923f09c511fe0b9846f0e9e11fc964817501f2493a3b7caeb11a222ec3b78173105e1dd44634b15817e164435492050d6e2154622823715d64b0c906475b8bba1d3e368846f15be11f21e1c74f019a033c05f86a9240a160c575875b0f962c5413b83c30b6a0ef4573890b11d2235436383e895cf1b4c606846f128a23cc46f83e98caa0fa21e1c5910d5248142c185350aae4e641e1817315cd2c562c186a9240a033c3a780cd15d61d6c3e580bf252605440ac801b162a04e406080db0bf64b240d48f7b0aae456a58ac6a9240a033c066874f0eb62bac05f85910792160c3e58b151216224499c88e8962b1b4c579894788de307a46dd3bb1422242a3e5c8d1117e22f413e88d1117e232445e86d122491d6e4a88909119e23dc4a188e502e64c223a7c6b100361d6c14a8277019a033c0b0815102b202fc2c886a9240a2bac0e38275162a14043518355271a1dbc1e485910b421ac42c1874f11aa223447388db114a05cc00784b7010a4efa3b7c8d1111622fc8cf88c88eb703340648159039e09c40dd81ff0a0242fa3a7c15904ea07a406288810e9e1d6c2ee87ab1172492c499445b917e232422d88ba8e9f08ec062815904ea07a4440874f04311a8e0ac816100ea42fa33fc56507560da230fc6bf0d7a159c0e28bad00d605aa1f4c2a90c0208ec0f586a30eba1dc40a6c8810293052413240bf8d52481400d86bf0d621af433f80bf274605340ba82a10d2a073c99e84c309e6159c0e28bad05da01ac8dc816b019a036c5758bc8829b1aa490290452762) (ReplayFast.packedGroup 6 0x2e45998c29005a017441280970b7a1e0c37490d50fbe061c5034be7853a0b0a5f1c4d324a12aee07682608f7b05dc8d947b58b7a025c55d41578592055c2e1919889c311d436a83cf0f6910d627084350f7a1f4a242c4e324e212125efc6e5057d2f1e32f915697870a748274bbb8d923ce25cfc4fb0bf12dfe140814c93f327e42ed8c30964f0e341c58d8883df02640f74af98a9e140a1c2c38707092b1e28685090a1e424246ad13b071e0e1c6c1437786ee235481983831b410dde82f8db306ee410a4dfd01d1fa126ee2aa86e104a219224dbd1c50b6526ce5e1818e840725ac15882b3056a080c5bf9233158e2be405c8b9f136607345e3825f136e08840d38bba93672b1c05c8b9f040648cc5fb82b10d7e1ab415982b517e616cc2d389bf137607ac4d94ac784062dfc5fb9233140e1cd439f87290e721c0c03b896b171e2f7c5938be317d20e3c5f383a9158e4dac01b805103ca0c6487a4be984062dfc5fb9233140e1ce4387936500ee4dac03d4b2784062dfc5fb9233140e1ce4387807726d64b72101c2b505624d2c5f18bf703922be41c1855f038e2f1c1018b9f26d639b496e8bfb0e2220048a8420385620acc101933126ee2fa45fd8a69164d39b615a82b126962f8c5fb81c915f20e0c9b282cd12d605ec563936b006e4b74383878f0dd239b404c809508f22fa45178b26a473146429f523392d6074c5bf438585b220ac1c483851b7115fe2b0857e9507264c25b8a82a4634a1c3ed521788aa4c92813c3cd1afd4076813841d2039484604b8421163f16f41f8474d963e06c20a6c23b03d619542ee814d0e991db637285b2829b1d543b4814c8437086c3b652038bde140a8adc10322b546ce14d9242a353033c8f1519f81f605d409d5193a1fa140c1b0849aa307133c9775181820a19a4138425984b20afa8bcc7f7220545de60e85c90b8a058c232515b81fe008a8a5c6350a05451655c86c2a24b041490850fd8cc2199428142f796da0bda875c5230c1e140a870c6dd0b6d437618c82ea8f5b004403c479b8f5a1e6a85ac43b235142b621d8b208f831ec43e047c58f8a1e4a84ec60b22e507be2e181eea0e718a41a08544a09f1b7c15f504984fe09e414088891152455445c4e6d8abe0d7a6c9c1a701c911765f2927308b935fe36a84e29ac319cc285857897df05cc5f74c7b8bda13c2622c2b30c1a1b0a617c07326850c4e0248312950342740cf43138a620c4a536c61308cd29ae46392c9127527d653685db13ea177453545e3996632ac18e8ca88bb7176c2f145d18ba2173436149f9950627e42ee8a809847021c0ed4c1f8e06013260ec5c70b8a1b0a5dfd1290cce15b41394263a596098a5decbbf177a05aa60cc6090c0e140a606c59326052f6611991c30c222f52129c25322192f462a9939286bb4b74875835c976b183457744d589aa023c97a44018c16119a02ac4010939000602b800100a92eb6187921d173714b43614b83910e156a5bec23b276928ae9858a2a96f345ac09d4b5ba3fa07742ce921c96a7093c8574b3f85020a1c50f4a2b948209e451548e591ca401a58ac4fb2395089e2b4836882931dec3bb87590ed205241134b1189861a5a57ec29d24612bce35886a50b652b9e2a4865895bb413c87c4adb8d4a1abc3204ab98a8e1962554c54b0cb12a9e01c85a70a0a145c196936e951b025c04a8eee939b009c4e64a7f8a162aa2534c02b154d1bc630786f0939700a44e546358c1e18d24fec617173526d62b28ab888d3034c234429985324b124a3c50b13691c6604b8718920b160c8c04903920624142358a70927f0ebc36048ff9b2623fc1c3838f06ea35fa49ac935127e0e1c1c78d5e927f358c1ca8f4a926b3dc47a983891ad524c636884e0925b43ec16f492b86ea3d2237ac6f515192416239890394d611bc53449018aca0da247fc8ff06ee0e247ef48ff9b120dcc6cd48ef906637f421484111c41041e0388493020d239683d841f1c61237e21b82ec91ab0e3c1ba8d949163018499f488586060d32417ccfd06e60e1c683479d8f3a2b823f6c38723e11f2e2de85ea8f5328f451f47998f32336c666833119a51e663cc833f06723e2a3cccf9106663eba3b7c7db00522d4a38ec71d1ff640242098ff28e3b1c74208842720f91c76844841d20e51af601c80371a8519f601c80371cd919462ea8b108c9f00dc8f8461f8f52492a30ec4a714fd167e35b852918f6487225cc0ef094e12e2112c6010449160e16982d1069d13de16982d10699137e055844e88ff06d407c829504e511f6617867c88b702842eb43fb8f461f4a133ca392296099a1f4d2bb09950f2607f83fa8787147c9a042ad855a09f41448976855b26ac13d8a3a81e70fe426740bf850e2f448a6401b8a522f62007c3e9017e03cc06686b7150a093c906845b229243b400d800f07861aa490286bf0d621af42c186d1079222a442388e9117e224448182ad236603b413f846f0bfe2df427b8901246624121e4c3e9017e164407980cd0d6e093c906845b229243b400d800f07861aa490282a708fe11f411f83c9188e1b444a38afc88ff1aa4902801b001e03cc066845b0786311c1f486d1017e164435b824f241a452487686b10b06231445e88a31116232423785ff25d213dc46583c90206139424e87d106aa1e94925445b81e6))) (q (q (ReplayFast.packedGroup 6 0xe5c78c8f091e2a110c2b680971e3e3c5c749913d0a1616f402e82eb002a3bf41a28f1b0c461ed41098ed30342439c2da887d1c7d0056167803908aa00543dd83ee87c70e3c65782ed072e015c65a8437088615742068383196232b465d8cb3059e025c2b6850b0b7a0bac3d08c93069232ac0be8cb708aa145c202405785da0e5c02b83e3196a10dc65843e3872e0e0c1c78057085a0bb401583e3088610dc7908f0b1e4e0db41d48eff05d60d245af8f2487c70e5c1c1838f00ae10b41768f0f1e460db421e845707523ca4781802b05ef0bac1a482f596be3cba02bc2ed081a0e3c1c18397012e015c7878f1906de0db423c839d075232d47818f2900720cac22a82f680af025c176840d071e0e0c22182eb0632015c6578349068632ec6598cad196e32ac2de836d0a2e11541ce82f507dd015e175831905da110c04b840d00560e3c1c183e31e12015c78f43e385d60c641768443012e10341c78383072e146c01c84830b7a0f8c786841706de0db428b8479073a0be45b68b1e87c7025c22a83e307de2db4992451b85d60d0c176840d08860c6404b802b07063bec783805786de11e458f87bb0e0a015a241c0391e263cb41b7836d08aa0cac23c839d05ef0bdc1f642f585ea1eca22bcf1313923cc2219c3431e0510b678c8f0913923c5220bcf1706923caa1f1c31906920d0c7978f111e0a27241b6836f00723c941ce8479012e115417b83f085eb1e4417a435f8b92121c20442538c1a094a152c25525e5046e076828302350966371825883131b6c2d79144830f495c59d418386f20dfc7fd40f1a2ca17d203ecc3f01e22f3403e820312d607340e38b051716074c50387350e522e3c6008183071e0bac1a18c20830703c45e681cd160a30fc0e38b8b12d6074c50387390e1e060c98d80251599060e61f818701e22f340848c3702c605540e681c7160a2e2c1cb81830a0a2d8c61d4187855e03c45e682b102120a8c335896b0d1a30fc621850b030e2c140c482a50af21fdc86a81c702762e2a152c2b1056a15842af8b8b269630420c4cc3f031216a4610418980fa080c2d08c3f0b4e30ec1a483de830f2fcc078c0f104ee1ad4356869500fa080c5a2818681e3061c03e8203168a03c45998277056205540ae82af186e04f4089895b12f2262c4b64187988609dc35a86ad0d2203c4599821512d60ad40c381c9187e2ee45c5418781e22ccc13b82b102aa0574157895d160903c603e820323da0ac415992ab174e03c4621820b04ee1ad4356815502ba0abc61b86930cea279c4f8825f04f62e2c4b381c9027d03c603e90c9040501f661f82b1056603c4621807d16a22e9a03ec96b02c6059c0aa815d00fa2e2c0c381890e6a1ca40e68bcd054a08145de81a718762b34173c1d314f90a960e68bcd04be25ac15889ae8313061c03e8b8b17e615844b5825f146d061e582802d072a01f45c5850d030e04240e7818392d60ac415782a30cd615fc0c187f6830f25ac98d81858e0e060e86a813b83a6281a03ec0f1188614344b581630562059c0aa815d05661aec15a934b1822157c1bd813b179a061c0c2810903922c1409c805f00fa1c1c388878f0f1a0d7c1738479030628bc5de84651852088410283e313ad061e01681c91609061609d8bcd056a0ac49a58c1106f614344b5816302ce05540ae8183177a088410289ac830725ac0d38acd1876055e01b833915c504ee15a82b1269630441bd80f118861434164896b02f60acc0e58b05005a017c1528b33012a04ec20b868d186e0444217895712d22a740c191ee827703c462182b505624d2c608896b02f6072c58282a51666157c286818502ae30a42e4815502ba04ec21c868d0bf1061615a82b126960a94599809503962c14608837b01e2310c4b581850d1a105c08484330312061c2164433856a0ac49a58c1100be00b41bd82c912d605ec374870700f910b615982b51371105e15882af054506165998b0512d605540ae82b3056a04ec61b811112ae06144b442a5982203c462186b502ba2b9424d8c37145e30a423d84170f3903c6078841d185210cc59980a1085a30dc20682a526522c12152c0f108662ccc2168c37083a30a4050840d137a2f343398b17174e14341ca82a518224d345c5857f219a4cda152c0f108662ccc2168c37083a30a4050840d137a2f341ca8b17174e0a942df82c90abe251a152c20b0ffd03c628682c905620ad429b8b8b269630442af837b03922c14016882500be1e0c3c687890f1e1c6c401835f01e22ccc1528215038e2f32152c55f12d60a945d38b1721e50a96074817b0b7e02543ef86e90312115a078c96b02f60a949bb8ba70b7e1f7c28c851d0a3630ec5668037002a026407887330bd217ac363866d0ce2120c3f3473382c6059c0aa815d040e069c5de4537a62614dc6148be9072a0dec1c88b0518222d7461b4537814214dc1ca837b07222c146088c37090e10ec5a584ff081114de29b878b160914de0508b17174e14dc3998c3704be10ec3ffc9bd17991e2e286896b17ee1fdc3ff90d50f16074c86982e697d32fa45d385bf0a1a25ac04c8bfb05ce209458281d321a643543fb8bf697f7158428682c912d605ec3c1878721aa1f7c3fd8bf7160a01745038187005a1ba25fbc56122a22fce0e68bcc97d3158428682d9059225ac0bd9377162e) (ReplayFast.packedGroup 6 0x2bdc8424427a4f610a46f284271bed10a6214842b1f291e3e85092da8f170a8c0e747898d62076239fc52d0c160c5a359c1d30ac21acc00581b08e77057c75347339a92074c6a8467f870e19fa38dc1d31b951c66412802d250d19fe1ba8fdc8a832c6409d4537890e132a28ec4cf0996121c227451b8792132a02bc4ff00ad13b61698305229513862378a4489b73dac1c38f78891b391c0e98e9a87ff0b4c18280d308ca0ffc28144838b26003a22bc4150e3110b612f8ac303650f8e36e91e481c705e407143d58a72138202bc1b921cd00562168015072a3bc400a839500ae3b3c0d381a107aa3bd202bc395002a015c18c8ca900021bec86a87f50f2e0f8c77a85050b4e41ca1f1c05706320e541c780151dda0e5c77983831dd60d1c0d183e31dd110b61ca80150e0a32a402b831900010f561ea8e3a880b105420243e39c7604ec1f180731d1d0f8e88a882d08aa0e744e78eee86bf10e41af43ab8e6a1cfc0f24057802a0e541d58e3b00ae0f561c78eed07063bac6548037061e0f547748b4d1d1d0f5609d81d30e6a1ca435943ab80ae0e0c1ca80151dd60e3c77682fd1dd232a4187c025154d015e00a839500ae0c3c71d42fd87520c4a17acc2f23620daa02bc015072a015c6e8802b071e3bb41cb8ef307063bac0bd82f500da0eb40c4836d0b02121c27c8e8f151a3bbc8e5805d059e3ba401f822685eb0e5400a818105fa0bd474783831dd60e5c779856d185e123426d909b2696071c13842f5872a005417a82fb1dd10bf61ca801505ea3ba400a839507063bac2c08e8f05f704ec0e987350e522e3a17ac17b002a0e5402b8dd100563bd41c78eed072e3bcc1c18eeb169a0ea49c38e8f0062005c02e836b090e2a3477782cf044f1bcc39c813a80af0e5400a8ef507c6015a0c4c06d075a0daa02bc015072a38ec1c78eed04062e841cb8ef307063bac0c48479090e123477783ab00ae43a477c85bd1de2104c1eb839d07523ba428f803f08aa4e0c17e4057872a00541cb8ef307063bac71d8189090e3bbc246805705ea0e3c77682031742089c1ea839d07520eb4774851f007e0bec17e87970e762e0c00a83951c760e5c77983831dd6439409d8e8f269609c414a8297099d0f561ca838f002a0f5c77643ab8b5e0eac1ea42278d4e16c41ea83a91dd23bc423089030656178a0c4c17b00ae0e541c780151dda0e5c77983831dd630bc2628e8f0ac2062411385b10d0e0f5477c839d0752142c774851f007e10b47778b21086713ec2ad442d9dd20b2c2de8456844f062400a839507063bac6178e8f0ac20e5c7798057098e04d4262838f1dda19fc0bd8203174210b477782cf08661b0c34082271df20e741d4850b0b7a3ba428f803f08af3bc43f084550f220bf2219c0570d5e48dc3484189872e0e5400a8ef300ae131c09a84c50db6062435786370d2106261ca801507063bac1cb8ef31742080c02b838f1dda131416a818907bd10b62e88b2087c70e5400a830f83463bd217dc4551de10bd62478125098d015e1ca801519520e5400a83971de610ec77784471df216f4206838f1dda0e0c77580571dd22d341d485251d1e4e1c189830f002e38ec229836b08f20fac3dd873b0275015e1cb8395002a3bcc21d8eef1de2115401c832b034638ec8f99114802b0bac00a838f072e015c1a4831905ea00541cb82fb1bba376c6ec850507c6375c0098b451bbd0f8e00a839711be376a17dc34906320bd41cb90c923da3cc47978f290a16004c79182f7887e0bb2009c4550a2e0b2c31184130b7a0f8c009800d05f61e4c375879110061fac3f085410bc90bd600a839705d60bd41a18dd323da3c0a17ac38f072e005402bcf1923da375200ac38f00ae005417582f51e360d1477e42f586920d0c7824015872e0e0c1c782ed002a015c17a8097059e0164206802b0a0a0bac17b83431956115c77d8f010c4601cc3da8e91042605f476881a11c7a146401b841783a626ca17bc5050a6a0e5c1c1838f05da005402b82f5081a00ac78c8f09088601cc0368f1f1e2e3a4c31187b504263b4c0d085b51c7e075c43e42f585d60bd421b84331e310bd677f83431e29015e00a82ed081a00ac1c7838300ae10dc17a82eb05ee105c5538cb0882f145c18c850b0596016404b85bd07c63c340398cb31d2a00e40be937087c716f428b850b08aa188c1f787b30f621bbc404935485ef0bdc20b8405196e0d2465742f79e2a432c79242f585da015c21b8443081a3cb479384051975015e176838f072e3c6402b8f31087a0bac65a8f2909063c8a02bc397196a0e5c1c78f1900560bac1a482f51e510056176802b071e0e5c1f18015086e10f478c8f311e521e8417b8f02802b005402b842d0f423bfa216c2eb002a015c1f1802b06922a9c792405787c6015c2ae82ed00560e3c1c18397059e025c21684ed00720bac20b8f291e1a141428b84430ada3cb474a85bd02fa01748b744ed885a1e84780442d87c60bb41cb842d09060baa202c02b00720cac2024483881a00ac18c834308ae00e4202c455080a13b417d93450f2d115e78184431e0d10b61f182ed081a00ac2858a690b7a1e8417583190692101476e8f050c461ed41098ed1034238f42d38b4f038e074c7484405812e00ac01c845507de4d143dd401587c6015c27f82ed081a00ac168838f0706)) (q (ReplayFast.packedGroup 6 0x1fdc86282f1043e08840ff8ef085b7060c28085f4830b0b441208f4d034e0b4400f82d3023a06120c1c01f05a204741698183030b2cec436418385a2090467382d51fb2069c0d18f4d1cbe0b6c7c681cd038e360c7fd8ea9004a061496e401f84820b4416a8fd905a60f041f892810706360c00f848103064914041448184820b4416a8fd905a60f049408383039a360a0c1c84705a60b441e08b3b04820b547ec92810706360c0c19285003e020c09b8f8d0572069c7a643f185a60b441e0831b023a0f7a1e0c11d1091090608e824110910b761ca8d948483140416882d305aa0b5c59d8241064200a480682dd0b424a04552840d137e15542fb42dd84820c84169811d05a22cec38a81a71eb20b6c7cc81a31cce4a0416982d5201a00a40e681c71b1a3abc1be854085b709dc15c8847049b1b8c15f424187820b4c1688b3b023a0b5467a8d0107e20b7416d802d18da069c0d18cc519160bc4396872b0ec61cdc3fd84810e2a09340e682410bc6081466b448185a60b442d0910525010fc616982d11676068c16a8d0105a633d41e082d119160bc439587fb09021684940850d07e112061698cf519160bc439587370e5a1d8c397803f02f60b5468082d71a260b4459d811d058e1c540d38cc5048209342f18099040a1bcc66b8061038e327a126c2d51a02140401081ff0402183412e823322ce054464f824d036a21aa120c50100422184120860d045e217410081b5251d0fc62af837b0af5090630d85550482078443243c18a02087c01081ff05a60b4459d81a3034e0b4c1e083211e023d641108e6687830b4416985e3198a0884645429180220fc20a6c60d1375047629c82d305a20d3c2ab85590a6a13dc1de86d5023a21dc0a683c109021f5440b8633046e143c15b869d10be0a44434450f9786211a240c6d515262f94423817122aa21621e0c539023a0b4c168834f0ab221dc36a853509ee0ef443c83c115262f8451c8847095e2164438825524490f0643c814d0faa205c31585dd10c505362fe85ff18b221ca08ec2d305a20d3c2ac88550a721b5427b83bd023a206c3ec8c3d15262f84423849f0946481416a82d70d4a1b7c24a8882823b0f0429c86d505a60b441a7853509ee0ef416b86330c5608dc2ec811d187a2a4c5f28be1108e05b424f84ad225e112c36f887e823b0b4c168834f0a6a14e436a862b0bb218cc16b87d1023a10342568acd1bfa12040a684c7098a04d40999155108e0ae49768d74829b0b4416b814d0e39120616882d505ae3f6420e903c823b1f5c40287d10a721b5416982d1069e14d4319862b0fb604740a6853905a60b441a7853509ee0ef418c85ad0b0e161468e90251ff600e4014850f05f2442c172414d846e14e436a82d105aa0b5c1bd85a317da1f9432691610939047616982d1069e14d429c86d50c5618cc11b87db0fae20143e991330fa2176416b814d0aea0dec1c1837f17da3fbc7fb85a30fca120443d888323762f0c26180af108e216c15c811c829b0b4c168834f0a6a14e436a855909ee0ef42d685890daa053441d47db85a60b4418c82d51a023f6480680390a1e46223e6c797010514e616982d1069e155c42944dd8a1a15ec87d87da878317f42ff8c59109d05360a6885502e62f943ea88170d3a0a4442143a18d5e1a9432242f18a3e451a155ce27083e41d2154c6af0d210a462808021049e064c94791c3036a08020a6c84705e2053441b829110a61b948f282a910ae2f0c14e924302a6069487242a9855249ac4228b7110810aa657b83c085230a44268885485231b5424f814d106e05c457b884d078e138c3ec858705a60b5c935884505520a443f386010bfe210c5bd884e85230b5416b864d0caa195c42b88510dbe0a74883849c829b2bdc426849f0a0200843e6884305562c7c42a86d10c0205344298587078e13743e887e50c9a0e8442282911719137636884dd08de14e21d0c2d505ae193432b8c5710a105363729155217a47740a6885685e3211c1788a8d10862b9426888550c020bc43688af7109a140401082d305aa455458b883710a2129c91a827716120a4c420884503d6302c78183a11e1d2b9617886e523b6215c268885524d6053613b8843108a053442042f185e22bdc16882d3270914e6561884e85e32bdc17888550e2a214c4248539109a0f141ee8bf085e3214c57b884d10920f1416982d505ae2b9442782f1163e20dc1ee90152016404423d84b710a24e0442b4b1f82ee4b9214fc177053e468a58cc37b20690b0e35282c2962f0b5416b9380960b1b848f245838ab2160a57bc59d05a60b5404783ba959b0b4416b8acc95cb182c62c4acda0de3fdc20e908295870b4c16b8bc0953f05cc13e8a9e953b13ec2a389b6951b05e4372824b225d291613e90a284c719541314a3786fa3e924f3c27d17dd1246361849113ad0fa61f484ce93af174420449cf852a47824e4c101265926e60b884a7181126ce62783951615267e25184b5095a267a4d7c39506fa306a2c5c4b702e2469a042c0850b1630b24d6d1cd189125e62e485f892db249c239891e92bb1a942eb495b8db619223ffd2b7161a1ffa4abc0ab21d9251e0a986a903b521f61bd8f5e8fff16040ec47e18c921b6c2fc47bb8b9210223cec5ed0a051e5e14d91908f271e4c2d58b2c8f273fa42d490048853) (q (ReplayFast.packedGroup 6 0xcdc79e4cb1996232dc7e586271f7932de31286291f8132d635686bf0b65047e08f8b3b1a4e0ca467d4cb39b6246746c14cb19e8a3d043118f3c995b069c1a94cab8b0223fa42bc6dd10ae1a42477c8ef260532a60d080e4992747541a74c7b892e131a62cc18112d605ac0688a8098931b6c3484c4582b6054c09e4c43825e049c0b54c3f8a3239325f8c9cb0c462fc43c241f983f2140a61ecf9719a60c847c54c3b90ba20da61bc3bb07b52ade2848ab6986300dc28c936e829b15543709175029a30b6003819e90c7218c0b54c29813e008a4bcc43d12f1308e8c793529843169c8324c1d9066440260dc23d119d306603a8022982721b424a4c118d4e1adc2db4c0b822619dc4b34c098cee19d48364c01a5de4d2a5a8c87316a12dee5bd81fe97ff45248fc93a097f704045fbc0fd00452fce322860703fd2fc637784e697db3404187900c97d3335c1908f988c3f187c51c45db8c36176c23984af21052f9e15980cd02d5040e00e810321e212725f2c251251d07060e0810124592f861d491d4961b081c5864bcd8a0e430a5dec44905d12ee62239328975b15649c34ba780de05aa5d0c36d06d615a424c46b9820a09cc138858118aa44921d1c3a30d7114a61d185288ffb0e8c3fe49ad874626b2248c3a30921275e1d189d68a770e8c29d4b9b874647322e8c3a30ba12e361d18c1c97170e8c5d64a8187462a025c1c3a31889268e1d189a2910f0e8c4434b7b8746491a052c3a301492db61d19248903f0e8c40f469987461a6241bc3a3106d2d9e1d190e896c70e8c87145b9874616e204dc3a301351b0e1d186c282d70e8c0b54b5582ea46ba5a8c85d0c892cce96b8952950f0ca4311850708aa004c5434aa188da2a824dcc0ef13712cb604b8417859a05ec030841682d316f40b44b2589f617da559c5bb040100260048a8e90430ce4559882087474ef41d193b8844f01740be8037044d2c861958af8962f2a3c3e29184961b08840f74b098a4a0c5a57cc455151e2db498f43a3834e0e8a57bc34100a60f961f280b4951f115488a4a7388ea11bc53944a59142129444d45ff82e611bc2ff879c948f4bec4be4997925212944914993948e1294526495392a6266c252899692a7129c25b8a8e8c3b238450044a1894212c430e44a1932e12844c941e183c2254a573c70311052b9635b9302959b211443c4acb8c0a304a561c27d160102fe11f85dd0aea02fa55cc4b317dd10b62df850b0ce615842f5880921aa03a42164aaf8112023442347b584261ed2554c63f08492a9636e85b2953b182c32243d584760f52549c3f308c52a3641980e08d73011c35c454d8a9a140a522c4b3204d14be7d2837f1f85149e1b785690d29001e2978527000d086e10d92ac937f023401149bb879a1b3a3a3c4bf0e8d12160778171090926de220932a87570eac503498b8a4e1494480c04b004523be35b86a90c851e5615081408a8b1e5417845438b56000438287f509cf151427385429107009c02945298a522e6a43fd0db171d1e7611f8b25261d007e00f879c90f7007c54e4879803e4a8202bc01f00ad21de00f8af890e7007c9014871803e464a436c01f21f921ae00f90ea90d3007c4db4865803e456a431c01f24c1218600f8aa890bf007c55c485d803e306242dc01f2431216600f8c7a90af007c57346a3803e1a8a42ac01f24c9214e00f917c89e3007c2784851803e4bf2427c01f2529213600f8aae9093007c9154847803e4af2422c01f230d210e00f92769083007c8e2483b803e439a34cc01f0d3120de00f914e8287007c0a14659803e1962068c01f01a120ce00f90be905f007c8604023803e008a281c01f0a05208e2c082f51202308a3fec01f21d215ac9014371a6e61ff41b8458582e216121c2c3bd0709134e26991769037197441140ff811636fa071c24b01c5015607f8054900b007c8e940bf8d9a02fa3f3c17118111f8e16c882e83ef18440fb47db89661f8a3ebc08d26f51f062aa8c4c8ec746c45b3476184b617d23a4c0fb097e47ea3a3c0fb02ea4ad2396c6a924cd100606784008e3b11cc5ff46e389560462161c26d029e0b0c137469d8b3a2c32155cdfd106623bc155431b86361b8c34e832f063a33ca38ac28713351b8e34e8ce10646339234ec32b067a0cdc7e745e393d6262c50e45c39ae63eb40888dea892f127424b865d099d16b63708b548b0b12c487745838ab206a22a0c6b10d2514e686391668a1f46440414501959636747f083831b1513f632a8173148913d627a8fa71f260de47e244f78b2216ca26dc4830b651206143823f0f010b7614191d0803f0b7400f43f18dbe2f9a16ecac305ba213c236884885bb160c56182dd109d0f0611c930e85bb11bc42a41f18b8607c204cd18508aa02642e187c107dd0b6e19b8cce85af155432342d584b60392169c37d1f510b4689284ca823305bc0778118858f1d1c3b082428483183411741f18132097c0f8874922cd061607c826c83071f3c1bd90d522f1047626d8f4c80434b640108fd90706360a010c37b05b9007e08e801f10da0b4416a82411fb204740c182d3167613f47fd855f0ab6168400f82d71fde3f4416381a31cbe05ec28f80211ffa16f428591088043090416882d31676007c08e818309fa3fec2ad85a10346397c0c28fd10a02008416d866b0afa) (ReplayFast.packedGroup 6 0xdc7774f2b837a140a3f6cf3b1c8632f479b8f43006e1fb2777cf4d1ef23dac08e8eee945728ac7958cbe97d32fa47c64fdb85d63d327ecc069037e15ba7e8cb5709953f2e2c988788f0f20ac3c349f788e611ac4a1490180ea1a8c480492b872e358a43ec87d1ea624ac7a547878f0e3cda156c2ad13ed3ea686480e48c870fcc22f86429f4343241a74ce186823382697c683171a34ba7ccc447088249648b94f9782f2210a7a3d01508aa414a78fc3070095372e1dd83d68ffb14946e541df8ffa28ea0e1c1c303bd3bc62d284e699cf182c18a4331a44e3bc468d833119cd3bc619f83331ff1361691d85029a5f1b0c294861899830e741ed456b8ace15ac5b34b279a5e35b251dc63b0c6e20dc5c685f89467110c1744a2b866e0c7466040a7814e09ca145c27f051628ea425c84b1499289613c8287146527de7788a25050629824c8c99114820a2c4bd4991850e0a144c8482ba61628ac4fb454588aa15121c2c82b070a2c9c800838f1b090f1e4a783c712653c1e4328f0a8e2b1c544f589610512280238ac715149a0a2c4be4715850a1c52778c2ad131105662ce92e68273056409c4e1590ca12726ffc86d093137f635b8dfc9bf3028c78f46138c2619625a3c58f0a65185630a8b4707060e546fc489991e622645b88944965f12fc1b446438aca0da22b4d0b10b96029c0518f0703f910c636d8642885f2cbc21784308acb15942b44c238ac2308a6cbcdff1199137e04f84de81e703cc227497f871e0dd46cb495592fe492c4aa4571a68e15c47a8831d1eb915c619483351e8d10be5978571085e42326d1cfad1b46043c70a4eb38ffe3a62754c073039d2d265a4934a9d3330bc8c0934a97e30ee435b86b10bae13c25a4d18127a5216e42281dc8863401c2188ffe8f9f184442d471393a21c4a0a8c7cf219e2d2209cc15102711e6e19a8bf08cc30cac9ac442188421e6a242c4a7090913761ca84dc80270ca4009458d8b1e16320e0c087038103fe06580fe80ab198402a40078302001a570c029246113762b084dc8027141c00941838a1a060a46ac17516f10e2646a8ffb1b660e2482f487d95c20e1c43e4ae19eca0dcc7b8492d804607e607e81f88f0f3a647a1856112591d2e0ba91b9183910b67c68ea91ffa3fec2168ef085bf143416f87870ff6440c8828eb289c31384525440b889e114425f840a83df2b843a581ee846303441184f6396ae0a8a1fdc49d093610dc267439987320fec2714f39a49a2622245c4cf0996122c2274cf39fb6422250accf304722852505c23f0476282a795c32b1e8d3ca624683ab1d353c6e78d91131ef117462e884649e4f071c8ec4f23837609d2790c37b1ec507e60fc82729e3f029c0b54e719ce239f278dcf4d1aca3de47b0850d005a15ec92a92dc9e332ccc5f74bf98b9617e2532c6e10c85298e01b851910dd28a665f83951991178e5fc85e2942727cc5318a2914ca2dfc5094f1183a60eaa378c1fb0de207f252bcfa11f7e0dec7c646cd86f63e8233cc6cd0cf22042316c6c70bba18b20fcc1bd03f209c24bac97514ad3c3e4c6846f131d341e27f856b0a461b0a633c82f08c92a5642084689463266454a8b7114612a865508c6706f631ca550c39506fa341a037c06f038912be96a84ae88e3240c238847515412a0e4af89e9051227da4adc4cf0912113a257ca83095e12c44cd48ef8c16256a43dc8610d85007e2aa86dd196a4bdc43d88ef103e007a1e1c1d307852f8e5f186c28c63177423a863109013c3636e86949e1701c41b54f0986ea338a5f3c6b10d292cde66b8fbd067e3eaa191c323067a0c9c7cc499f97ce2cdc8e1492d8a1a24b42bd400792d6001a478c507186112864cf84a08c27184c4784f07856205aa782c01f0d213c0e28285191dd52f2e02380cf062d1c9e28c872717952e5e04d80a5089d22c627c83168f6b0dd46cc4325972e0c94816833f19f50c9619283271a4d1e6e01387b48647333c1918cd6873f0e7c1e8879b116139c672e837b1ce13c0601c80371c993bfe1b688fe9df7104c5904ad195a20e0c8554ef39e8635741ca8f368a47148c30c43e78a0e0f9a777c33323e13bae9b680009dd3146419a8ab69dbb037c0eb4ed18c2208c2355c1790d553b3e308920c9d5f021c4214e95a40243920bbc1770d5511a62b785028837106c1ff846881e703cc265454d8cce198c2a64d7584ea198c6ba4a2180d20eea077c0ef14413a4e5c685d1089d3a4635b86a90c89255e4ab90f894db14945364e8f8cc609d2736ce5f197e0cbc6614e5f866e0cf47a54e3d9e9a3dac1998cc49bfb1abc6fe4e3b9e9618947f64e1190ba19026fec56f0c212d5e3348b569bbb1abc2b7458d8b1a21cc8b64ddb87460c5a6ebd0f923f9375656e91d49ba736c43128db49ba32e342fa4dcb87460c526dfc01d012136760038a808d17445c7f946858d0a1a2a6cac35306293636065804a97c72f8c3098502927712dc4b042238c0208ec11148f1860a14ca46ec93d118e24ec46e8b7f11e1362e1a7835307a647526c1c16102a6039a6bac6670a0534ce0bc89a288534b7c214468b8d161b0a697cd650c4635a25a3d2d31c2118566978d3d06f634ca308c6150c22140a31ecdff168d15a62b486c28c7318e431e86c29a03445c5e04cf5815a2012679ca09047628fa65bccbd1e6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294e41d81d702b63a3a1e5c9c72496294a1dfc3cb077e24ba54cd2b7153139b615881fa9c7b06dc4bb4a9995321a723f6c6a70fd9376612a88aa9b7f29545ac4d85a1324ec42ee93a296b72d6c045808f062135f641d920b12ed34be46d8b6499eb0b0c139866303fd30761ef832e8e5b075c39681d89133226423789aa8123010c0484c198226045469a492da69601cc4964bc9a712114259fce3d00452c5684c8473084526ae44f895116e223da4bbc80503ad07560ea884e85170a2c4d5828112ed083658a8215041a3b8a58acdd9041637ba51bc6d10c5d0b4e97882d30c4635e451b8f9095bf45044d18dbf01850b4e1698f9495a70d3c1ec406f827e46540374a998b0245624efc08102ea2124546495f93be27a413d895e943f47f48768b58930327b450f827f130107860f0898694ab46c4189883b162a075a51ac1a108b508d659c82349457075c0ad816119e90ec61a983b1069d116e0ec883b03ae1adc3588805013e116a4fac80503b50cc68b986bb0c9d0cbe198832f13ea0cd41a08ce493eb0cbc7f483371a1927964f28f38937f10ec8b949b98776022604489be92df27ac4be827f1439240e0608794920309e44b748e5a38e4bac07e90b091bb0f344c345418d521502429c6a90a6520ae101807d066e0cd456947ed8c421192169c2d31af90cbe19e832f067633aa3d4c12d024a05aa3c3c30307620ea460c46d9a55642ec2e992d0846b034411a46138d62184a355cb3f14aa09e451a464f819e119435386af0d6e2f8a083d0bb03fe032407040a98152041a310c6af0d6e1aec5f1461191860f3446645e3818244022e8c37d072a412a2d8c4cb273a178a2bdc849220115b609781271359152e790857a8a7713e427d8bd51d9d148e8ae8ced072e318a269c4d30b6913de47291cf1c3e1074700421b8352155410d4147828e298226ec38706ea3e22269c4f707ad123631386291b79086e10d81a8855b3cec79f421b843603940ba80e71066020426e9317018244ac857855722c21ff43558aeb09a620aa10dc4dd0b5e086c15980e52386027c2d8853b221a18440de86af0ade030c2ab82ac890b1b644dc42ad9b060f5c1b283a910a6211a10dc6ab15d615b426e821b091a3ca40e7421b9b06458498b821b0ada039426e854b0d56155c2d785b1077a0ab413b85d116f635d415188610d86148c2e29111093e0f5c24283a914562fbc3d4448589ba155c2a580e504361744355856d22c2360c15681cd262e2f2424245d1803202f418a84d39456240a242c2770a9616bc2d883bd12022dec6ba82a309c221846979111093e2fba156c5570b5e073c3f683d7144e0eea10dc56d01ca137415681cd1e5209dc06780af0a961aac2ab85af0b624c5c8b085d109fe42ec6ba82a310c2207c2b78485237a086c2694485a15a3d945e0421b86aa0ef47b28a2b1526246448a88eb1126086c31084848437235c48a88eb04362302156c0e509ba152c0e7848d039e033c35585570b5e16c42d0931722c22a642e888dd09fe27d48b985650d86028443680c3216a10344e98787055a32da2b6c6ab15d615b426e81c70392152c35585af0b624c5c8b08d831a0e2374872850326962e345e4862d0c9d15b63558aeb0ad90ab623a82ac8adb033c26e81c7039203942a586ab0b5e16c498b85d10ada2f2454c864f8d3e193a54cc62d1f32134a327ce43197a3cdc7a18cb70c9d121632b84848c571b4456f86d10c5527d63578fd891bb2db47958d848fdb192c991462d8cb21a4226ec6ab0aae3074316817509ba275498b9161063644ac3fe44dd89064384072862d018217ec60e87ed0aae1aac2d089f5038e0a5449a84dd11ba230c49488fd1cda30aa4fac48321c2039431680c10bf6155c35589f511f62a6448c462d8906438460e85570d5614d457586ab13ea1a7c44988d711f62464460891b02de1804369862d05753bbe1d1816b00d6008a556c1750102210a3f6c6ab0fda307457547ed8aae1aac0e681c9155a400436e87ed1cda3bba71ec83300953076608910c949718448864a15810230724eaca1513a9282e5258a0b13d52e9e0358ba693ab233c4ea823d13d136165b68d849967027c29d4937996624dc638833518c524de19b83411b0d225e44b8937095624f24face6d1c79134e26985f689bb27d426e5001a2a6003c2db4321945633141908f4c956f0ce455b4f6587520f5a673c60919cd30fe28b8c3e978b2f147c286751efd3d3e7c58f9f06f63ec2674c39519d128860318a209e370e547a74eb3991e074c6524a8383a6228a43fc0731d6520b60e98b4e905716846628f4d1c3a0f5c4868f1b07520c861908f58891b155c2d08cc51c8e3d347bc81c91d3612340c18f6107ae0e741d48f59064221fc41647ed8fda20ac9688a828d3f4eec34f889095071fb44c8c99115053ca62d08f791aca071c7944a299452317a7a7c02d26f93c8687d82e29aef00944784d6f8a122d3a536ca6d1ade0e4c1ca8f7e9adf35ac1c88d669adb35dc6b78f93072e3e3a4e9c9d31e9e0e447904ccb8d5e14ca4e9cf531efe0de47b244dd9f0a3a747aa8ccb09ba35b2316c9d30c593fbe2f885029e9f3d3c1bf8f489fc32e6c0414a6d9ea63d3c1cb8d5e90d701b404845d194da140c43585d093ef27dc85b4fd99fb2020a79dcf3707223d0a777ccc51c8e) (ReplayFast.packedGroup 6 0x191c9ae4a47a22e4bbc9584169859e05a2518c847240128962aa939294372c241a94a1788962ffc9d0836718a9281611785cb0a0506ce2b081b2933b00b44ce923c935f26bc5878afe87270e4c84a474d8a3e1d32500cfeb1fae0dfc7f349fb87222c624ecc6a917cd0e4e1c98c351ff526965c2877d133f1f6451c439387260e446d94995834e068c10d45cd8b9a47d48114993a14a0cdc18e8cf892bb0fcc59944cd8d4e25721fec3fd0999263683c84051c5d26160878d888e9b074c01f874c8b9b145c28f8e84882f00dc20b445f88be14b42e6861892f724ec54a45b9824616e24afc849240124ee35486b10d211856280848b042a18523f0c7e10c8d24062fc868116cd0c5629483148bcb257c2f282851201239621985f691632d9450948999542318a435c0371979215e0d081c903ad20be26383848f7b197c624479ba0ee36ac1cb90788e1b012401145cf80e20db2160c70d0169092e12591c3221a1a9c2e7899f05811bd656386f5200e142c80246f58a0a141c80446699a56085463f45e5943625ea2e8c8e522d217d22d8c32f26460c6a205c5b10966102a2d8c93b1401152611c823f142d138660d89d8891f123c78544db8ba20e0c7ee4493802e22c2245cad1159d122621d8d871b760e446db443b887640141c9908a88770e5c1ca8ffe885b2ccc61244198c524632183c507060d102e25a896687d30e5c1c09042860f188c2f242e18d6a1a4216fc2e108ea11bc16f42e185c2106425389a485c329d42368aaa85bf26342538a6e85a720bc37a42d1948e12d44c2426b8c024e3a079c2df01e60b84060937705a60954151826b16c603740d3834f074630a4036824f222e0b4422542e1a24203cc06082d304aa0f4c1708bc901b60374151848905623f842ab834f020a2ccc57983bd04ee168411b83190342071c7938a0502023c2c4238827060e3c642704105856204147778b5685c310ec09a8f050b020b42169ccad01e60f4c06080bd05a6093c88b81fb03fe112c27d84ff0cd2132a169c0f30aae0d3c12d923505a6112c05e80dd01b603041e983bd0b42103465a8af31fc20b841f983071666008c1f4871511b62e1c41343e99f763e3c7e38cd90f363f0a170c55715e632d41a7831913263f2c170918104e22ccc0808493104e1c5472a8f8f19b220847e142e187d2236c41382e1132a27ea1f4c0a908150b4e07980bd01ba036c06083d3077a10342659181246a096c2ab834f0996127c11b8319196a4bdc7f083e913263f2c169848f08172d8c1d1886a85a7236c16940f3a24203cc16fc5570912083636e84da81e7155c1e98cb50816122c24480f3089e11441de840d09960fcc106824f222e07245ab88991461083628e84cb0b4208dc18c824f222e07240e6820d0b623efc16f8f8c841b07240e68b5711b63efc106842c891732d41e9848b081705d48d492011bb62e5c27d840a891703cc2278451093e1034265851d09160fcc2a48af309120ef411b824f222e3c9c13888db1132368a2a4caf300421c5418c824f1b16445c79382e081e703cc5a1829d10ae1db2079c0f30913154c2a440f388a2113c3de84cb09121b941578179049603cc5e5876c93f727ec467484b944a212a2a4d2f70b5903ce2d7854908a2113c749851d0996140c07983f314c5124e249836a952b1a44665862c8d9b3c2467640f38a9203ca32ecda71c32043c7d840f381e6132c32e8a94885b1b342164ce39d5a01746c44c6399da338c1c18c6287ef00741fb8c66934326846804e6d8ab20d4a649c193256d137e26f8b7a9327069464948e1932612cc4704b7b9cda2dea5e5c34f01c214a41d78bca9e0b3f441514a8989322cca518cf05119d28b62378920932b28c42378a2d132a2dc45444fa1896e12d44944ec3912a12cc450485ba402216a741c007033d35be5ac8fa09a0f00740fc81c490a71a9c4294a5b8a9214c41a74a05a0fe3a0c7fb8d191d8635ba470c9930946296a30ec61d11c2128c50240f381e6133a5fbc26d16722fda4cbcd07132d3ca60ba8a8c9e0b11bc46449ab9e52230a169cda305c20b4c5f784e085a7236c16989aa85c3335c7c68e5325e20b826d1c8cf05a627ae5f789ea9a0f12cc251894a98a302ec34c4b0996120d324c2c4a3130930660f98c1892ff15643234821805220822a1c38b12fd070e19f8542810f021c0e1495b888e314232ec65d12b5298e2b38d068d73169c53146698cd21ae2113c025044d149e03485268c6308fc3184d338db63c1255bc2af1a6510a611b8428928f00a455b42bd857e251c15e40a783fe029c0fe45c38b86368a6edd31322d60d3c8f38ddaa00304e48f14fd9900a21140ed4699830225ac34c49a7940227ac13e89e08c431a9c31049038986240a337c34707751486290866f0c4e18a4835482f896a128c4d347ed98ce20bc3f64ed59e7a3dec1058ed496fb4ec45be90989c7738ec7f44f819f023dd43118f7c9f3347b40724f898d46039a79dc08300ca018c5b1433b86762cda4f2c9e5119d0cee19d833d19b52da618085990769258e4b18b6893f711bc4fd4963894612d44b142d185a20a8a79ccfab1f5e188c7d94c37986e0f7a794c4b5111508361068fc0983321d401145c39832170a4dcc34313720f6a790caaf077107560ca81d49dc706544274e8f8c1e45ca61bc343186d)) (q (ReplayFast.packedGroup 6 0x191c5de8c1c82cf22ac89b93b50392073405c8077015e153c8b08d750c8214ac51382e9177a10fc0b34641a4b2276441b452ba7624e8c34f8cb70472224429584b7079e288c0b890188b0725fc2ac8d6f0b05175e10d842d81723cea10dc081085a175c0d38129024202e406080bb10920bb404483a315a6086a2ebc161025202e44f8442d810204a409080b9013605ac065802282bb04cc54a815c8437069c1a9832f115505760ae8b5d02664ec40e481cd0172086c34f82a9221e018c032917316c6059c906820b16fa3b5210dc1cd039205745ae93b10172086c21693a30552443c031806522e62d8c105920d16fa3cf2216c00f213217747e0820b019e193c6ee8464843705745ae81c904b6059e74883a10c8e15bc42e85d710ed02e605c821b1056058c35d82b5055e057403e846502ce082e4a0846f2131059e98e81a7262105760508b6e817301dc0ae80b9043620ac35a86ad056a0abc0e6869327464ec40b384b32679059e6258bab04162f3a0aec21b056a01f41578641162a2a8410d882b0d6a057421f84451536126435a86bf02ce1ab451387310c7a1a3c2164aa184361afc0b382ed1536289c61b4a9b82c61dd2320c82b0d5a1aec320855905d5086e35f86ad0b66069c35f86ad0b6e432c4b58181043520ae35f86ad105616cc2db90cb13292a569bf8bb8905720ac532c1a7262d20ae5328319177a20aa532c1c9056642cc4b582b5055e4ec453281d3172a2dd45c885a726c5299615982af056a4ed44b58a6103d62afc5d98baf0a0a169c5a74a6185620ad445349f19736210a4edcbc51e8a3cfc3388f42847b233c4ed823d13e1268e158814f02b603e44d14a5f84da49f40fa85031493066c5254a1597ea111c502c16513624b024f9c39d058904e60ba813893c305d48dc8a8c827b05d48b5813c936326c44e3d1e31383032c0ba89df139d26c612d89c1215e0a544d849c182ea06ec42149b181f21b6413649a9a1662fca435c86b1c85237646e8960930b2614701499d97f62db24c5cbfb232d08a6353822916f525be934881892c325bc4c5897104f225824c5c27b050a27824a3c2eb0895240e2ab82eb1329239648c846f1225200631481c28843189c2104711868a0baa337c33726e90b5e16b81cd038e3cd46ad8e97002a158465d802526a61c1c38890d5100204ec9978e4103463cca22dc0290cdd0b5e77388e51db2240c6ad81c91e6a3a5c15c82d71e66068c72081d325e6116c4d8820f128e377c77c91ed1e621a5c33b89c6928f239497989031ab60b5c79981c91d2e068c72081d31dce239476c82b91e6a116c4d8820f1bbe251c4e0445b91ca116c76e42d785ae262c77c42d791ca3b644818d5b1e6a169c97985351dce0ae40e4899d15e646dc16b826f1e5a18a44678bfd14c126764728ed925e63b9c15c8f3513de083c6ef91ed1e621a5c33b8a5e9317239497989031ab63cd44728ed90a6a3b9c15c81c913164bdc57991b714ca09bc46d80810462282c41989472201262e79a85a711ca3b6415c89ef041e377c4a38a48920732ec9db8f35004a3b9c4818f33034639044c586ff0e164b7443f8f12931700dc012804c9207239476c82b90a0a169c0f387430fea41cc79648e59206239418c8cbb06720bac77c4947802a0e441bd8d5b1e622d747894903834e3cca472ccbb1e6a06840d38e411e66169c7814861890e30ba3b9c50d070e0ccc2a5466f8672169c282894709d6152a32dc65b1a522c0c677465b8cb60cdc19c90868cb7401c1a08ffc8b171954141858a828749d42fb81430b92319a316c05f1536495491e4527869e0ea41a944e98cb6486a1d3d0d50ee508ce150823305c22d141dd82ec85c34324119429f8d2e1ea485482e084670a8458882ec80df24ec552406b854201bc34b806b025e04cc09cc081151901ae150806f00d6023636d854f0c5901ae150806b0272069c880406b854201bc34b81cf09e60e9c084812d07e20a7c0358233011a2122119c1610d2e0aa433583db23da23fc0e781a3034e08cc31e8527063213a2293d1ed0866156c85d85251dbe149a14fc2a100de1a5c09683f123da0e9c14f83df0866156c4268525063622aa14fc2a100de1a5c09683f123da073c27982a912760e9c3358109063203d40e781a3034e2a1427440f58cde1cc2037c86105420a7c85389d9039e03d42ac81a303ba239493a806e91cb2184481429f854221840e784c1185e2d1407a84c30d0e218415083a70cd604240d181a7053e073c2ac85f70b8a154493a8a05063213a495b800f162a01f45c644e987b618f4655898b133a13a47c588e51e9513a627489a9228600b4634499d95d63dc2274c4e90abe26746d3498b9ebe3e7c472c2b914152186040879582ea18fe0d388428b2302ec55840f5854203d436d854f0c7e196434a8a1501ea0a842aa863f039e4c5c2b540f5874e03d448188e481eb0e9c07a84c311c903d61d380810ab60a840ba8591235603d409e4591818223922aac5ed10ed0aa635382a88a4f0c6c4f943bba3561dd21d3c557074e0f5c2aa848321c10e9e43083a709860ba44ca43a78b221b741d382a10d2a1e5432c85270a4a31141dd486190c243244ca4861854221848db40f582b603d44c54a1582662852037c17500dd29d62f6886894df1a5c34a8b250cb1267602f899c94c7) (ReplayFast.packedGroup 6 0x4104202900e8cdf19bc7ee850d0206383c82081c91d6a158435a8d05139a1e0c86a871d0db220ca38ecfdd1c1e14348208d05139a1e0c86a81c91d6a15848f180830db301640d881d3034239ca35ac10301c91a6634384ce8cdf19bc0818e0e8cdf0bb405786990cde073409e466f968a10dc09b904d208240fc3378fa48d330bb48208699168a10dc35a904c8d3319fc81b8d0505d641040138343201e0bb420690470d321b64826843d207e025c22a80b509461ee41f646d9a08e17640e68fa50d2e08546054699a08e044c34c467f8cfe0ef429d838b208e086c36c8e0e84371114099821a8db30ef429d904106ea19fc1c59047168a413446f86b5a07e19bc34cc1cd1f4919be04b821514fe20348af88311a0914ee29d838f0f6914ee29d8da4883713fc20d417f859e05fa18fc509063d1926014866e8c830e1c4fd424b82f2092a2ebc2b7081108a635b82288b2303242c8429385262f1a080c1011e45021e2cb80868b33212c4d3454b8c121922204c8fb118222ac0b985990906246411f840912360a1c2ee84810bfe4eac3be8913122a1f6438e891107e6152c5f783bd182245ca2a5c3f31232230424f92ef11d62dfc2a588d6881308fc45590e108120ef444986cf12191666455857d95ca1f022afc23911ad152e47d891902e6230411f85dd261e17fc9d5877d122624543ec871d251a2442204c06b076f1b7426943b584b6191a186caf30dba1a3c2f8886885c7033c7f042ab887e47aa0c4c599076a062429285b4831316641da830b061a2da41db85310a4a06a417585b11bb102968ba8b290add000e0018e051c66062471880a51a7e118464040a5990238cc0c48e31000638145a0845b01ca0e1c1bd83911c36384c71680a5104206846e34189990215f40018e051c6614340c48d3f072a1dba0c4ce33000638142be854b0a1a0aac171878d0e0a32042be854b03110aae640857d0a96000c7028e330a1a2d041c3837b0722386c7098e2d014a0b943c687050313068c2af40a5881a0aac5a5848709fe0624204879f014915f671380031c0a0cdc640455fa6ea371a2a5c0031c0a00a4640439f8b4e33043494327867214241cf400381ca069c001407fa24e21c2001cc811c6238cc2d3800300fe175c48b40039c620c9c69f8e330632000c70483431c36389c4008de3039206842a5400380fe169c2828aa726d2000c3f587f50392073486a87431b9e37dc46681e704f206ca2a5cdcf0d72371a193ce311c660c3c7048327071e1e8470d43278b4e249403fcc811c660c9c69f807f1c6216d41878e0908c21e847024461872a116a03fce33064e34fc640807f1c0a0e542868699073f2b8c0058ae080ff1c4486e807f2196386a03fcc811c1200e41938d3f004a38cc2d083bd071e30441cf8e2d00a21bfc38587fb00fe12dc2be439f9c12237c71084611c4e115449043279c6632042d086b51c261b642a590cb1c360dd42af8e09064e0e7c320455f8db21c442a5ce330d6a384c2af8c810b423814014850d06f61a642a546d98d6a384c7198c811c621b64702837b08b51b667198e310a0a32042da86b51c26168417581c906320d0c7138dcf1c124da43f587ef0dd61fec90b91031c420dfc46f8e2c8d6b01a47948a268d330cdc71346938a1230cc86c831e8c9f074450f46418392373a2d5c5ab120d175e1a08e268b0726542da453b870640da022c3831c1901060c0896b0c9601040228c42860f200c183417f82fe4d7a117d1d5045d045e846845b1a49040e0e682a501df040c077811703c206840e481cd146a0764033910f13b214ae12d85fa822f078405c811689d30cdc8f842d182661a5a137c59709d1086e9bf80c283c3040c07781e126fe086c335810301de07840e4928f2362073406189f51fb225dc6b886350d6e1ac40d18195108e01a40e092ab11b609bc4828b6507b2284c4ea887c84df43249ab421b820603bc0f081c9039a086c00e806900ce070440380c31fb2068c6b891ff11b624a44a88cb1088e112427a421b820603bc04181e181720484094808110920e8c07f411781ba036c0608fe08207045c081890325ee48340e681c915e609bc2da8bdf017206a46288a270c9607849c991611b0647040cf8c2d09f6296c36e85f523da236c1fd8cb11666233c79f8ee5040e3f1a0f0cdbf144e192c6c191c1237e372a08bc1a70b6a02e406d80dd1736020c09080c1109202ec0b583a305da02241a783d68207040c08b815d920606a208bd161039a2f7c04f81c903461a642da8af325ee0594513827327262fd410081fb229214ec8db8635093a07dc46d84cb1666285c4a38fbb1f8a3f1c7e18fb506862a1c7cd410381b602e406e81c9039a093c08140ef8392073405c815d01de036c12780dd02071b647f040ef82ba027c9d881c9039a01dc057916102ce2fd410081fb229213fc0fb8b53149601a408181a30c8e42643688cb103c2237444882d1022e09fc077416784e6297c33190ba82bb07240e6815d0436175c0b3852b0346160c513864113a64cf2320d1c316f9160e51386410b062df2320d0c90c8114ae0b385d7043605740e481cd0a56289c2c18b7d0c8211248a08b2521fd190634b89db274514ae2eb821b039214ac45581a9069e289c5ac85839bfa4832295c3191839059e2eb821b02ba44dc2c188ab02ce))) (q (q (ReplayFast.packedGroup 6 0x1cbc39587030e6e0b048c58db2816338bc6938e8b1d9636ec013803702f6074c02e8889114620e48c580b1250501860d081a7039a072408f810302fe38bc6938fc91d163b2c013803702f6289c8258421059a01840af824905861ce488b8ba50de505fe0d0811f039207340bf824901064dfc0328cf487cb009c01b85191659044e013803702260b0404b83e482ff289c12e817f08431a7c325898a82ff33747528e591f4e14e4173411f8206271a05ac4211d5a33b40bf8027015e069c80281a11cc600dc05a8f93039236244c2811f00a21bec37f86eb0e1601e402f8fdf0b020e746198fd5087216d43c98527122d047e0578f93130a36246768027200a146401b817b023e0cfc7f584390e0e431495c821f169a3f7c166805f0dd2025404b868b1ded10e603c805f169a3f7a210cced02fe069c80281a11cc600dc173872f0e063fec160c341110505fe70182c108423fcc0d08e63016a069c1278103216636240bf81ce884311042e483ed84b617da0bfcef7200a33b401b8ffb06824d8437d90c514fa074437f87410dd60094547817f1faa017c7ef8b490a4e0ea42eb83ec8583380c67681a11cc6069c8029009020636247fd81b1806e0d04311936123362f3205ac1c719da02d40d08e62816b07346c48ce3030200940d88eac809f0824445400d8cea259a005c0b5009e002c00682c100f102d638086ff0e2e1c2c3d680b487df06ac0e741b19cc600dc0e9804d0df6435486281b109d64e9a1f6c79303cd0fae1d482c4874f11bc49843758072147c9d3435987ae03cc1ed42f985f2044c0878db885f335ec0888fc4851b0c6c204424d9a7a37d40018e2b0d2e050433a93508453142c2f591df104901ee012807a84370cdc6f741f186320ce41758de48157225c45084a91295029611c81eb042d028e32c8694812700141cb809301462d1481440a3800a0e3c04983970f422d148314093800a0e3c1cb80ab0146024c05287a123da418a052c397071e02ac051809323da40a2051c38f014634343d08cf88147028c1cb80a50f4240a446f901e814b0e3c1cb906311be4152051c38f01460292055d06b0f4240ba052d05d0f42408a051d0dd012e29a4167838f01461e847ce81c71d62000411387011cd61c5c0d0883104263d72051c09714d20b3c7d781c71d72000411387011cf61c5c0d0883104263dba049ce170f42381a002c0a51b560bac04985750aee028c6db800507164342051c2ed081a0bac18c91ed168a34ec6de8db1012e16f40518d8f08aa0fbc3d98791151e35240d08d69084231c2051cdbd068616d446682d50bba2532049c0a51b560bac18c80a31b1e0d0c6d28c711b620e2c6db91ed168a34ec6de80930a1635e40e38d510b52158400092150af1028e0528dab05da10341758319000a47b45a28d3b1b7a36c404b850b0b7a11541f787b30f621e444048a8f0f96352410981f0800b02941768c71000a432469d8027014500166d582eb1b6231c46db82ed081a0c646de85bd08aa00e40558053000a0fbc3d987910f862a3c8c28d490c4e07c60d08d6881571bec3d884a307d50296176840d087e237c21e8d3b1b6e36f4338850b18e2009c05280ab087e34ec21e8dbd03e2084c88b824f1ad107c621e81f1034208a4542911683e336c46de82f91ad102966de8d3b1ab22c1c0f840a3881a110c21e8db70f3636c404b8455094612d41f687b90169004626d838306fe00446db81cd0022136c1bf837b1ffe0dd483182eb068640a483f8d2105da103429780a31c52009c0529077087a42342858673042a07c479789a117fd07c604a85bf2789029601c82ed081a0bac18c80970db1028e1bf8383020636da008c4db07060dec0088d870146040c70040a389b60dec1c18d87039a3e4405781c91d56086c7a8820f06b2028c33580a51dea07c47f885c9087217e2052c5cb084a45d40528b29049a21749c980a725224ec2051cf5103923aac15c828d04ba097c77a93cf014644049bf428da2ce0e9c146435989b60dec1c18d87039a3e4410d8f51041e401c7a88ff905f3191c990421b99d6072475580270342398401b80b702bd062e863818a816f307c39c401189b60dd4008853b168a237c83591ed20aa385c82e8d0d012607347d74093812e085499d8a7e8023136c1c1866f168a0044176840d088a10dc1758319068631f468a8d1b1a5233e404b845513a2202453f81cd19b5004626d83830cde086c26d83830cde004471182eb11be0c641a18e1f1c0e11547cc81a11b86072438d8c0280230e0c33782eb0686237c0138b450022408c80f902f016e115c4068a7f012502de10a8093839a3e72008c2ed081a0bac18c88df168a02dc83d8011042a07347db401185d60c6401c801115ce1ce2008cb4511be0bac18c82ed081a02dc83d850b20e200e4441870110061c5c41880110126025479281cd03923edc75f8673036617ac12e8ab2816f00e401382cd012e19fc05b90870e261bac3d8921106b20d5c37484ef05f11c4e4048a7f039a3ef205bc097004e115438980b68cff025c01c81cd0cfe1b6622a888313a21bea33fd087042a3ef2337c2eb05da237c8f68319068610346388dab1a7636c46c78027012e11544e886fb26b1136e3378d99072e411c26d91ed0cde366433f903709b60e5c8238d051c1e0bac46f8343207e) (ReplayFast.packedGroup 6 0x6d46be40fd837a06ec3e740e7a556027c0618175255d03860da826d02b625ba05cc1b5038209cc07e8023016306544bb407d8b262bea01ad1ad07bd00ce0b186bf0d5a055401a85b701ce0ad4157803305da058c35d807d04b64c4c1058775055645ca01ac03305d625ac0c081630d7e1ab435d82b5055e432c1a185b3035201f4233825b041500ce01980348077180451b4035856a0ac401d934b006a25ac1018509135e02c40ab8ad88163080c15a82b100764d2c4b58035135e4dac2d38ee900f900ee01a820300762ba455e8461172900ee35f86ad006a14d42d9896b03a61464101850905920ac415982b5055e4ec453093b503d600ec55a8ad9157e4de488c403b806a080c564896a806b080c4b582b1056a00ec01a8a6500662c2c1be8c1726962e440e988a32092229a04bc27f11d100d601980350076080c57a839517ad00ee10180350076025c5c8803316160ad4158934b182e2f4c1578c4f016219ac316810912c102c601a809705622f4c1578598812f0ad41578903267900ee989803501720fba01ad313006a00ea030c18b140d00d605c937704060b244b582b3056a0abc0d381c7132a4ed49d88097006a0184110823916ea074c454406192d62e745bb80611581025e4b58af115d901860f682268077080c01d802d00ee25ac15882af038e26cc6278b910a1a04ec39c90d50e1e1fdc98d93190afd00ee0198b0a806b25ac5898bb2806702e498940078d021a1c003400b8066002c2f882ec801700cc00585ef05d9002e12a8035006617245a2800b0342069c2fd803d081a018446d82a319ba39647e48fb91f7e37d4055803a80c300f446a404b89061db201ac25505da072408181cd006617245a2800b0342069c01a88db144e337472c8fc91f7237d475283e51f4d00d60e683ba80671d840d082ed0892216c03082ed089210f40d385b5168a012c5ed82330016068405889d9006600d40e48a270ade140c28881890c7a386482b8e7d20723aec0138097082d00d62da80348163018417685f30892069c2da8b4500962f6c11981cd016203841a88325081103860d385b505d618f417f820b210236cc1c6933c8163386483280e11b4d018617683bd00962d142ec81a1034e08dc21e85f30162018441d8057159a211495b81c70a06006492c853306860c42030c30d17b608cc03040e182222f72030c20b00c102c63d08bc080c3426462386d109ca1d3c3ea8941102e43b493c404b85da1ac40d081a70d5e1d8432c85330d062bcc5a2840d087a11241758301068618f470c8d0f20ae417c8348e7d1f62044c832403b812e00dc01d403399ba4acc4c3400d80024ecc03d400b801a2d141768033037606f40058663036a071c27d8d070046042c12a800d00c206840d38437088a1fb4175831904b64804419804b068616d4058820b01c1002e00582ea81c336cc7df810f17b9002e01981bb037a140c0d381a100c2071c0da800d04aa042c0708351060247b4176836d081a0d4418085b5001618f432e40e18a060bac1a1885310d238444bd80e0821700cc0e3806124b60bb2005c3190b6a02c45b4863d1a1e369c82f800b20d102c67178c7f1b8a34f40018b2b1aed003612a80610066071c00680b124a60aaa070c69f27624e8c5c990988163003401981c701624bbc03082ed01c203e48fd40e196661a7c7e240b185c21a5c224816513464692006c033036a071c030800d0cbe0a4c7868034809f10f49954035815605045ee400d80c200cc0e380ab037606840d38237001a00d42ec897925de013a055c2f91bea34f408a8e2a809f0504450889b0ca62284152883301c21a7c448816d0cf100ee0138af6806b093417c8141006a35ec72c8fc91f9a06c47df40358076423c01a83e125de129201dc215111500d634f888b0492082416b911720f900360308033038e050466e8c7f1a46316c01a8d1712f234ac334800c806b0184639802b0066071c66e81a71a4e00d41f38d2a806b00cc0e38cdd006a095c34f4035884a013c65c400b804a0d04005403380c2073c14b8295051e09dc0d08d7d046e00cc057803b1d6600d201dc061039e00cc8f68297052a0a3c13b81a11afa069c11b803a807b11242fd403b85564bbc01d89971d1100ee15592ef04ba00ec6dd8d5305ce074c395873722ce06b40d78d9b00b215741b7403b85564bbc0578025006a074c7658ec9094a074c24f92ef007602ac9d184490b42498c766834111e100ee25d8952806b222445488a311722e143bd877d0ea21c7c10b81e916ae1b8c459403380c2073c14a81a11afa09740d380b1006631fc6e68dc51a7a074c17390c7231500ce03081cf052e0a5414781a11afa097411b803315ae32946478eb318e614648c587350e52063c01d803d111222a445c810d02161bdc5c2403380c2073c14b81a1004e00cc6a98e39006a3b047628341082a06c4766800b02222d14764403592f23b340d88ec4806701840e78297052a0a3c13b81a11afa09740d38237023e352c0bf815f006a00cc33e81c31d020bac5b5802706320d0c74385b51cfa10549d185ab001605bc408810b0ded070e4bc8e871d1a0d04311840903860d0c73e417f859e20d4740811111be3a220afc05d02fa057c38486fd05823a1a0afc02700f2044474482eb11be0c6474086ed00a1047e01b81d305ce)) (q (ReplayFast.packedGroup 6 0x257a0cac16d029206948f2816d017206540d281e1217221240a4823713be235424f85b5077a2fba0f0c1a502da052405c81c30b322bcc23f414983e201544618205125207cc10181e10ef61d440f6823711b2052410c420582da02e40f888c3040607843bd875903da01ac1508a67124e249446c88ed0f1e4c0403e83db03024a7a101c16d017209e4143892914ce23b20f0c055046e1e020a4c0b902da07a40f588ed022f0a5407040b9912a045c33580b91185045e08b88c303da24a402a889511b2096c4938b7f029223b208bc16d00aa054402a816d022e06ac0d09152822f081402a81ed0412240c0e186dd0e2a08dc2da83bd022e078420589ea83c3080c4d281e08413240c8f2816c840b30340b642038172266a0a8c1a1021505260b680b90cd605242cd8055036a46c40a883db04062aa40d28a528407080c19783531219080e864916b084a35d20a8c0b903e605b40da91b100aa0524101820507b619ac0b681d102a211e425584cb20cd08160b691b10c79054675e81512075080e0d08a9883e71774493414980aa05b40da81a103b102e60b6892902920a5c32f80b8829323b40a481ed11b105260e1821f03e207cc0a48239141507ce0b788fc8293070c0f5827f01da05b40e881f311fa249c3008881262a4c040a4814b0efa1ddc0c086a10cae1eac3b492b704c224740d58151074a454c31e41f383d6070c3ab87550ed61ddc132869b057623f20f8c25b00a907b6127805483c325a44cc897116fe266a0e1c25500a90706428893a822f28744be826714990326019817510c501560b68055038630340e083d3120606a40c981952426164c55281ad15e60074064857b0106078417685fb13f2045c26788231e0e16045238f27039d045e28d83c91666400c08b908e83c302f407241c382da015460682eb038205b402a89030352064c0ca92130b262a940d6801d019215ec38a83d7236206d40e388b0838301540c7c9030b69056600e8e3c811f0c4c0d1856280ab0154072816d1b06023c0ac890d07b2063c02b81a903ba0bac354859b202e210c18d8b5102ea45045d6418f832a0c4c42382e9063505660478d8300aa03940b6815903ba065442381a305da4be20acc18f0632023c02a80e502da1adc34e8c5315de2bac0f0863d07b6358c6618f5f00be0032047c16d003a06dc4fa807d02da06dc00e89f50b2e25dc00b808f03460d4c1a882ed09da0562047c16d036e243452a82eb06350156072816d031e46c40db92b7032a21240da8961108e07048b0816d23624adc047859d05da071c0d1884d035a149c050805518f612847e18fc50b4e24920e0c0e502da46c40db92b7032a211c17483df121a068c19741af878a24720d6cee310f1063e0b6920521723e5a0b6c16d2426063c492419f851e0a920c7c16d031e22540cf8277051e0a7447688c3125206b412b8249124e2dfc46c41ad8d9203b432a817116e212dc2d4877908f9067e152816c831f05b40c5c29b054905b60b6933c82fb0fdc1fe846482db05b40078903154a24a4461818f11fa08fc481817d0bba17fc9d5892325ee4884490417d9186063c0c585350aae10240be89290c6223f20bec18b0a6a230c0c7891f0bc205b4007817d00d617f47fa8894831705b40078aa50315063e0b68926831723f448f88c302da24a4493823f185605b44b6417f8aae4bda0bec0330dba21ec2d9416d8afa4cf20b3c1f30461058e2da863c82bf087c88b415789a2233a0aac1bb004505065ac90ed23a9018603081a7024f1e4c0a040619e9601840e38f8b0572049c7768205054a22fa093c5cb17aa055485940619d4e01840938f8b039a36047f58ce522863c441d58e5d03a2068c7f48aa71f9e01242988b5902ae172c5ea8a1504ba0e146114157a1f23652030cea71e96055c7c581cd1b023fac3c981a31cba339401b81d300c2087c11090b31dd9055e7538f4b04ee0ae40ab8eed04be08140af82bd01c227720afc5a102be0a944ee415f85864ec20abc5cb216628540ab80d50c1a49642fa41578b962f545fd8166824f09dc0a08f4b024e0ae42e58bd52166027c50a82a51fce05547538fd9273a28bc7f185830066270c52c81d31cba11ec115819b03323f5c2818c190ac9055642a819901f905060d381a11fd232b41978ce51cba14647f5850515462d3c3fa81d10e86175c0f341279dda09dc7a582b9040a160c08fc2a513dd0456320903906f24192088cbe9021b0434195831d1999043616d8f86808301046c98df2808301046f28df50b4e04446f58c77021a34b418787a11bcd04366fa85050082379417581f1068637bc17681c91bce3724165936902fa15843f587ef021a1bac3fd8df1242e15e46f68671087a000a088c1111b8237d42d3850518ee0cfc4168c311b9200940e48d2c822331dc0d081108083010463b4113a1aa431435940d18a0607143318d068083086c6fa850d1b2637cc23085a71a5a07246e48041105a06846e040419b2606a40198d931bea37cc2308d2d08b60e446f8837b1bd20e1c6f589b500d2020c093812f0392010408981150336034462c83ad0ad904566fa8d931be6116c1c88df108c234b4020837b1bd2169c5ac819f1bce13e44f986928227037c0ed41119bc220046f7410f97460c7a086c517168a237c0018ded0a0e16f439192168217) (q (ReplayFast.packedGroup 6 0x1912249c36909260daa0d7c90d035e2492248c3410041122e36388150cf50b7632a882905b910ce21985f4881f103c57c43918722272a22bc92b1ee110e61a08bcc81cf027c0b289bd16a6039a121c6270442090c3af876501d21c0c86b9374824302842e4812087231e343828648863f149422b42618422083c001411d998a015408e8f4d04c23de208ecf79023a3ddc17583451eb2068c723851f00720c7c8658f6b0b5221bc0e48e9a84c30c7c1bd83911ec209847ba431f9ef2359408e8f7709160c7a08ec439023a3de424883431e9a116c35a8e1c88733de47b586b507d6359208ec43909420bac08e443988720ce47ed4439887212867ed845b1ef110e67bc82eb1e9a38741bd81cd03923d84034850f08721022248cf790a6a3d641a7830f0922359224ec035069d12467bb82eb0f420c647ac81c91d36158428281cd1e7a169c94d87ef0ff635842bc8f7b0cee2d147ba448ba1960fac7b5447d9aaa005476b42cd87b6286a06fc19315de4a6494791c30d6e06d40ee82cd01bd11ee36d881a801300fc1958009110511d61e4805488cf385462b864a88cb001c26242498022422a0f9c1f304920d3a22bc9030ab510f63388fac86df0dbc1924439a3620f5a218c1531d5d102e2d3801087f3132c57983fa87db0cac54743eb871e01521c3c38700a90f960ac87fe877713e452443a398aa3b421bcceff00a908be87c83170a5a08ba186d0650ce6419a158c6810d0e0652115c903061904a6224840a824317e400380c280eb145c67b404789ea015201ac3a306861ad41e98347006a07240e68af3010601941398069008e01d490988da80eb020c034806525ee0734552835b13b207c42c788410b923fbc63d404795e6015424184f5154a133c2658359093a0fe42fa4035806a011c1e980750c96020c39f806300ca070c5e84075808e0f4c1a386e1006a04a40908075049a2f4406d91e50455011e48186e109a500d602386e1006a0d1c10dc58d0b6500d601a9302808f011c9bf801913bd011e37080470562151c1a385af26460de40ca886d043645ca158c04705620f941e9873f0b5a10e45cf91a9062d0ac602386e107761b842d983d3008e1cfc2d68439173e0c5c37082b10d6245cc3dd916b241d0f963708047077724fc2d94047808e478c32542b185620faa1bec37d066e0cd4693437da00a0d0467643798d5e182c18842d19e420f9214cc40908da11d44a1426196ba0392078c06f01e108ce7d08ec2822b045450041b7871201520cec1b52761058e2e5829703fa2fd484b40ef9b2e2a4411f8a42819715642fb40c9802e210a03ac24d0e7d01be3448683032901ae1de8162800f03bc0358233054201bc00386db0d0e032c0db88330192178c3a581a9033a49d40818074800f03bc0ba8233054201bc89682990e96030405d81030816073c61781d5064a1a04003812504c201d489b9274853303bc03581a881df01bc07784c307da0684077805500de1a1c11985c90b9617b410c800f02b21a7403e88ff0b22201442b40ef83420a84119806b13b22a948aa80ef00aa278412d80c102062c541c941b7a14e040c62240ef854227640ec81dd0392429a065c0811d520c9203ac0bb018201ac150806f039e102c14c8075109220cc0e2808b05c227640d64075839e05d400b83bb036e3b3c87f406f81960a848aa806f01de1d2a037c2a100d601bc8aa80751622108c06593b1055210c484c85e10d2e015411981cf09e61402118cc29046101d60ba80750542150493f81ac859723fc02a4133a362208a03ac4c1019605d41658133024a02ec42181ad100a0de42ce882300e90b2e065874b2452032e15082cb01964002165c2a10d2e0b441be82ca85a3058406591e2825b1f5c06440cb85421a5c092812d05a201ac0e7823322aa02ec06d80cb05920be6194834f08110a7e1ed8caa825704ac17c40cb81762014150893b053e032c42742d182620b4221cc6e114e910866eb8dbe882f1494433441585fe2f02205ca0517e90ff6341868904910fbe1cb805486bb00941ae402d805a14345cc43e780222e221f2d20107710f260089068878b1aac4f689e304fa280a1ddc0db075b0c540e74379900a06dc1bc43a5891601521d1c17513be0204126812115190df606589de86530ca459d4379906605aa194c99306f20cac1948cea86f333847e9436d8042015204bc891012e22fa19fc24d270d0c964138054863f387402a431d872a0152171d2590a66028a132c0ed04c900ce01982e2862b00cc5d3431180660c5217cc0330b710b9e019890085c300cc3d442db80662b7a166c03319650b2e0198c42859300cc77742c38066190a160c03314750aee01987fc83bf00cc0ef42b5806615aa159c0331bf10ac60198564855f00cc5f142ab80661a12149c0331ba109860198d9c84bf00cc31c4257806630ea0a6c0330299093601983a2849300cc294422b806626b2113c0330921086e01989d6843300cc5c6420980662e2a102c0331501080e01987b683e700cc44341f18066207a0f6c033106d07860198b66838700cc5b1409b8066026a0cac0330d8505ae019816a823712dc0b88a39226a046a0b6c0b30bc2000a0a4c27f0081015602a81c311f902e600e81ac80ab02e40b681490b2601540358aa480ab01540b680b9029206540ac90e50116) (ReplayFast.packedGroup 6 0x1cc17b812505d205942a48d830632470c55b8aeb0257391408e8f691eda3b4c2078f56823f01cc17b8445024a05942a4895b1b06470c55b8aeb1c8a04747b48cc31ee63b4c77d8f56816f0e745a4406183ea3cac100404d823e02dc08f82370346013408f80610a4a4adc0ac80570a06042c3e7812b0836295437881c9038e21fc165412b80c2015c0ac804d023e14943b181c906f1049e5be91172139018608f8061016f069c7a54061823e33947f581a31cba00dc09380611f1607340e38d8122863a9c05b813a824f047c0d18e5d12064ec415281c715063a9a08fc5b50f2604ac093811f059606841f2411f824e01347f4812b1b020a34107831914aa071c08f428d9fd214147f5420f83a2083c08f81c71fd60eac753411f9e963e2c15c8061023d04ae0e48fe9009a049c3c9812b1fd614140e88a550632083e0d08ce5169e3972095c1270f263d2c0e681c91f160af415c806113dd049e3c9812704aa04aa0f1c1e302261cf2095c79717863d2c466894f113a01845b88f8b051e23d2093c7931fd63fa49d881271f16071c753820f1e96241c11f90991cda04aa107c1a119ca1ae472e4127a76201840938f4a80c308441078fed00c237ea026c3f5034e01347f2834d0636134489888e4809b01341a6828c87eb3fa46728fcf1fd60c3c1968d810fe6040c38183f51bf501360e8804d1fd6069c0d08fe90ac61e4c6728e5d0a0a2d3a026d2cd03a23f3c2c181a31cba015c6728037171e1cbc39587030e6e01340e482c50aad01368a1804c8b073d2c7e785830b1a07240e6818f0f264a3c15e82d5095516366c08fe91f9e33941878fea8b073fa408180611c763fb42838ce52286424a1facfcf19ca00e418d8882814f07340e480a6871b0fd41c7838d1efd0fd66b5838b1acd051608e8145085218941fa457f872a1c622bdc1b516ad005e00b80191b062cfa2bcc3af0b3d150e014850d26cd02ae2e18543015513e627c8367182515de19e832b1ead15b643e8069126915562a7863b034e0ad45a841ed90b207b207ac59501e902b68b58b3f106602b22a3d0990e9e250225dc16f11390dae02a93a309762f721afc48706be00741b543898ab2151c2f983888a8f2f0c20489030a8e0e242aa82c10ada165490e831a8adb1554160859507b10e262ac8bc30db60e843488a9d120607341c489408ad745041ef85008713102402a83df08da0e2208ac3db0229159667e87e30d99157e42f81e08a9b15348ba455b84b623bc2ac85468aaf3f5c39d8e5c893b01bc151433b8676127221cc623087115261a2831e8a8f1b6c12d8401213a001c54e88ef0b920b0427886c1228203922a0c297103114e614b91a48a47324c4ea449d99a63ebc1a08b36876712741a9431782f23e2208ac63d0229093612683b3062d00566ab80151e390f861f091828863146421892088a33165c748859b10e513761478258895344d4254429d853a0962254c16f094e2c6a251c07302c910b632c86df223d045608a805483eb13fc0fa81c487ef01cc04143f59b6a0e547fe43ad8c421fb41fb83f515990e9e02a8005800a36ea1b9c23b047225342688906867f4a7497183a680fb01f4007420d9206083217ccf4f09ba3e9c1b98f9285c301cc92042c987e6427215dc237047b01cc3a5422d80e6478a102c07305a9080e03988d4834b05d403991e6828f01cc5aa413f80e6039209ec073027904c66008c2e8247148c091412d80e610b2092c55905d1048e6378ce91a45032628b85191cd1030603989e081770f5c2504089845a4432039c0c9024a05d405d808901b6048c060932900e609541708805039e0b24098412b865e1022064c123018205d4081813f039e03ec61780c8824702ec044812b100a048c12a8073018205d4096806d10920934098c2ed05f104b6060813502620326176832481131e5c0448073019202ec59481ac819302244d88073018205d41da84a317ea44dc0d491610409022606480c100e605d4895808905da0d3a07bc23d028e08e411f8a18819305d4895807316a606a405d91d516b216740d64089811203042388b5313aa0472044c319018201cc0ba81a905d20c6489584a880e7062c07b8b53017603040ba80c9011204b442181a52362167403980f4834b15644818202825b03dc06d81a50259032648183db018203dc0ba81a7019244ac1768a1a84072c545be811c825b02ec044812c81ef02ec15d808101ee05d41018089067e201429c80c105d2210c18d825508110aee0ba863f04060aec0ba81610759080e15d853901ee070c0ba884325e603041748203081214ee0d18158857704c409a853901820ba4250420384060aec18d453992060f7a07bc0f70f2910a696f8429023914be0138c308a53096c4bf432d865a4a6a06bc0d71e3d106e307841a88f717cc23d452782c610920b3c01d02cd048622081208777093c1dd426da5a203e42e9826c8a3726e41ef450f80521dca280c3190b610b9e17385f686770ef419d44f389fe172c76744ef9b76001424444eb89664b3a075c6cb01d51386516892689b7240c55244c189822302261c3cf11c513062af88fa895712ac50789ef04762972255c54909c112a68fe8328894b2d6417c416b8112008c0b58730894713ec30487e08583153c160416b80e205aa250c38500a9077e0ca917503be))))) (q (q (q (ReplayFast.packedGroup 6 0xedc0c78aa5136a163c0bf81f1000e192c57986dd059e3fbc26388690b923852169c35b15490b3e0e689d909b50a9e1c58054806f3f2416982a705a63f2401b8055072e47b47e14037859e010466d82d3006e1e847ce88df1f6e10147de42cf85a60b3c7e442d39af2098c7e4801100a90b3e1f78fc285972d9405242a7863a3e4201bc5b5006e4bcc16580371e821e3c1538907047e047c4a642cb9f923ebc1c38f90806f0b2c6bc81a1031e336c3c781c91cae3a8c01b81d3078621bc45a8f9d0a2225dc02b8a5510761d8c30783fe85973f241f58fae854f16d43c788cc84c703045134145828a0152123c3d7031d08961a08c3084470d34052407f80fe0b641118c050421088e0d380e51b4231a403f8337044636a40d181211a8a367c32484110a86369a111cc6900fe0e440d18d4484230d4c052407f80fe03946d08c69042236941a0807f1a6a088c0d08da71a8a14142d38c308423364c03fcd81219201fc6c0807b1b4e35cc6d08da90a1608946b186270422098c2f3880f0ece091a131c5bd05ee367a112c07f1b4236040d381a118d236946a282f70872367c3f885bd08260c1a111c02718d106ae48191e4830301cc8cf416f869e02920b0c06907ed053e2b1834b0149047e12d80e505d6156408f411780e6037416d40e384b63e62070c5610a1d02960b080a501c623ea05fc1b50f1211fa052c2b70bae23040528173017e06d452a8be511ae1304070891b050e4c3c3bd877d0eb21c7c4d8825b08621004449891112264afc94e891503d215ea05fc173122e029415b88c10bae23ac13c80bf14aa2f9446b84c10dae1dec3ac91c90802244a05fc8eb056e06ac08b88d7098205cc46081eb04f2245c05f86d712361ddc00387691576224a05fc1eb047209e4131930e814b175c05281511232045c46085d7047e0294070891b2516245c0a78ad5052a224c05f8054829f10cc1ee8b6081c3100c14b865f029e056c070922f0ad21a42052c117014a0b2c11180e4822f175c12780de814b02bc15b85d71182275448b816f0c9a1ac446b81ad013e045c48c860114ee175c153914d0ef61ddc3a887e5014a161c475928b121d05be53b82b7123202bc2eb88c113aa235c0b781e9013e4aac40281b508fe075c4498181229a4c1c112416f91ae0adc4ea88c10bae05bc08bc893000e045c165416f94ee24642eb816f229a1dec3a880a511d615ec2a0891517d6246a052c2850149088e12d800701c60584204822303420bac0ac8057256e020c1ec8378844701540b080e308120b3c169800705d6088c9bf81c1839a07040d642d381be2752167c05501c6058420482e9059e148c4ea83d9251e072465542cf85d205840718055000e1024111937f0c9606b4011859d07b215b2111c3df126905860718409120616d40b08c9307ad058607184090b26240c5528b0525ee2bcc2da83bd13aa0b2c23f81611322311c1678223134a3c3c58e422393d2282451f8a3d04450b3e5208a7914e62c720b0d209036a056c0b08a55240d038e90286df054a09dc12a8797051e038a165c8d7123223044758b7f1235038e268891b118223ac4498171096e246416e8b7f015e038c46b42c78cda45fa023c4cb2252011a15cc56f09ea1994265428d9f0a3d541bd8f6684d30a5c3de424b86323d94194402980520b92121cdd516b1083e1078c79004a34c2107c027005631920fdc4450d2d07d63148f8083df4d6c8f483690b9e37fa0d8c95d095d04ee09d832882f71094793413ba2ea082203fc13b009a01ec0bd90c900fe10f47d9417b9f62432403f4165980e3c7209dd1ed009904964d1827081cf0bac02640998b4e4c9a03fcc09061901ee03d81a1009a4324026807b00fe068c04c811d20c2148432381cd01ce233c1038f16813310342248445087e41842909051038e07342de809880ff01fc176844903460684290407fa1ba0684176916100e610fc22284490346049403f90ed22e618d489886af237a42ec793407f8a621124323844522c201cc8ea807f05a6418c0c78c21129904968b08bc10c8e0d444c78a711e8e0b7c25b90df14f1047e864864680f7013403d811e810f1114251407ba192021c0e381cd05ee16d409281651a1a0e9c8348eb9027601742b087390e9a1c3c049807a82cb0594095906d1a1e06c46d341659d7a35340d88c9a8257169c28281130fd6437491c41259cf639fc73a8e7d1c6e351431185a7082616f41b88939088a39e208fc04d010e071c82e8e7720be342c35c8eb6810f1c440434099a0c2416c82f8da106e23ada043c2f7034e01cc08f8125089202648b08d83017a2cfc0438e7720a2418482d9013059e16f409581fb148e09a49758b328257147c0bd821f1496094c178855d09f21be439289630bbe0b4a043c1a7024a360c05e8b3f05ee2f04481812b1496094c1258087041504ae0d381250892360c05e8b3f05ee2f04039811f013207ec523816503de04ac80a41ef9206115429d828f12810596829812b852e2cca04cc40d238605943888099198615dc095409983de321c73f8e3f1cca39d4313832b013107be0f78d092022416478a832b040e090a0f7c1f50c4e07bc6578efd065646143e283ec83eb344416b8b21203507be1108627040e0b1c58641659cee0474828906120b63c5c103822103de129c4ac4125823e) (ReplayFast.packedGroup 6 0x29e053801b0db6096c8ba8694814f17b42f980070db6058c34182d52282096c0d491371d0600ce6c1884c803717b405380330d021a3436d801b1a66038c0f9401b8bda061c27880330d1a17cc00385670196073c176801b0c960b32065c0cb1651061e0ca83db030d0656340825f0db6065442e860b0bda17cc00384c706c207848b0849683c3101c0724033830e00cc340868d07b221640f08a330595061e0c380e31cd9061e01986810d1a17cc00386db041206540f0860b01c60b548a08187014908262f684f100661a0434685f30db6038c2ad909f041230f405240338d0217b42f980070db600cc278884105aa4504629855b0622086a09dc3db1c1500ce346868104be00cc36d82be80671a0412f80e50d021b6c0ca860b0c12078412f8b830d1a17b42f98007013e101c8a080e322c209c412686810db60654305860903c2097c2f980070bca00cc09d424da24631ea0c3c3190622061a053c8410abe029a0c0c98104f20a144b94089819a0222047c319011d0536606814c8163056c1264019803202c20bec073138104f6039926c81a74a640d5409f813e26a2068c0d302f9007600e80d0826f0f3427540c584ee031448488bf030230e2010c0a5120604f401084bf04b6030409b8073235211c40c7805505da0b3a010c13d08ca31040c780a5048e240c3a282eb04b604f406081372426092c02a8299004104f6153813c8077294450685dd00750a9e0398175039a2de214dc4cf088e11140794287846e037c57580e50242047c84e8e6d16b604a2132c491113106be0d783bf01490946175816e84832c9c2468dd284473e0420c908d0c4e41fa110d09d23f9086e84f83dd01ce0b6409442118dc2154c10d4181893e060447041ed87a6063a0f2c281050e23a20c8c11f069d05ae152820a8297033c90091f6821f188c58b407580ea3482082c09b02d5028e06288e701462544082846f128a041e0bc82552255041612a811c818b242c062817511a2228447380a304ee04140c783bd04662fba082c94f137624a2062c951018a11cc49e846f128a18d406788e70146242c13b87810efa1c7c62091e7020e228415180af017a12e44a581051525031648589510da6031440e88e70146180413b8b010c5e127c46892c90466073491140c591ce028c13b877f018a1e0448540c58ee21d7439088e70146254413b86d105360a3c08788d1114223e4440929d04ca446c0b88585029603144a286a1129624f490983f3129e118c1ea82ef12360bfc49983c704661fe2087c28f11a207ac47c40a392a208ec46840338bda1a3408781ed05ce339c194401b800e4dfc0d381f103920684041806500d2006c01986a70d4a1b6c343849b0ade45cc92f804f0f7613b40ef4033834e0734051401b800e020c034803303e207344ec8b45003500fe01f93b08037069c0ef81910035077e1ef909f00aa029402684750672159200dc1a700360d3a0c8c59525f1028e05186af0ade1882051c1f10562065417180a30c260c2c17581148067001c019815310ad060e19780a482df0ca40b7415f89fa22f20a7d04527464ec484c8b7f276905268d883db029e39b418941298636088a093c0112109044e4098b3482230d441e9834f0106019451383f907b5043e42c893a821b0e347b640b7a5c2126a053c6e110d100fe5ee8423208a02cc0a4401f803e0832016ccdd00aa02dc666803f18c200b401b80a7072e043205bc0b7007f337402a803f19a200b401b80a706f60dfc666810d99b2237c3d08b4519ae3354667801319bd00fe01f8069047a020a01fc03f0392325201fc1a11906029c66e802d006e169c28281130256074c3f58ccd021e060c91c8ccf19a20c647b2402d8222069c65e81a31906240c0538cd71b2600b466f8121082e3354667803f0632151410f82212166329a01fc0a5177a0432016c0a71b26040c6308cd70222069c65e81a31906189c4678207194e049c18c8349068e33346678cdd005a147c01f87830dd64314547819102be3352093c09f1206405c0d682a52131044616a8559014a153c0d380a70206049c66f8121177a18ec31b81cf022215e40ef412799ae156412c81a7197a068c48180a5014e0f7495b93b1040e11b4653894104a6049a05bcc61063a3372053c0b7034e079405280b70252029c65e81a3120615648e192f30955079605b80a7194e334c0d38cbd0346240c641822103ca090426141e586320c7c19140b7867600dc1088cdd0a0a06846418129014e334c91c87eb0fe61fd43f781130f5e1d0c3fd8c95152e07246688c61071e07941e881d1016d084610880a7194e32f47d48cdf040e298c01b40a7814e04a666985a919b9029e0538129034e32f408189030346069c0e788cd06e6238c07e8bd509fe292a094c0a719a616d466e825102520bdc66f8cd519ae104c49c8445054d094666983871999029e6c98cd319ba029c1088b45054d084619d8210814f364c19d82110082337c6c9803719a633740538213197a0684641812b00aa32541c781c918c1029e66b8d93006e337c3118cd319ba0cec77887f1100616940c780a5008210ac28289ff119e17a41c7897f15b616ec6308251014d0a9e1538cd885b7175485642d786322ef45b242d38a6a0b645b2802d0f0a1bbc2308cbd19ae18a499942cf849600820f8c90305a6)) (q (ReplayFast.packedGroup 6 0x2a1484b80d50486360c06c89c90461000e48192f715e6063c1de80050b420bac18c80110096120c55285b30d8a000c0048b53212e02bc127920d05ee021c10f8123241a45840f4842509322ccc0fa84e7119e27943fa84e30ece1f543e987512266085c122889f02322522004c18f077a0bac1768003043e240c00884830b662a940258055068607b418c92f715e6002c11b81a1168e002445f88d109662b0c55c88bd04ee21d40fc823500c2073a005c00312060bac0088483154a2bcc07290af22c23e6403c82f71511002600285a100120144005858107d2351c6368db30a0a1c9a005c9030b9a00142d0800b072e3a1c68e926325122c8a004c0050b42237c22284430012160400580131d0e347484485070e4d004e0098e67061e322a009c50502561c9c64f400b9a8e36cc0958d4e8013240c2e680050b4233cc283853f0fd6431400582150012071c02f8e871a3a40941ba8ec4801734e40228e24801300b43938e5280070bac01c800192060044025818f0686001403c8001000636e4691902b004a2bac5af8f7f0016423a001c18f00f200041018343120600442418aa5009601540f68319000a1684282800318de01d41c1853f1a061fac2c090d5039e32849c582a28007141418c8aeb1dd6145c06481a11eb500060c782ed081a01541a181ed063200142d084431f32237c22281a1000600241c18013061e000478187051cde1fd431184e68027024c0098c8919fe04ac2c08c9c81273214678812b0b023262009c50526d2004c22a87eb05e63242004c00918ca317463a810f18d5002628286bd01260cb400487f315ce34da049cd43041e0892004c32d21b2485a001c0050126000c6c88d3d1b5a00246a5409399f634ac647810f1a2d000e00285a100021c143fa84e70c4641f40018405206101e60c782ed00aa0d0c0f68319000a240c2d0805108863e6446f84450342173402f8e871a3a422494b88f080bf141455187eb0fe61c0c02f8d471a7214bc636405f870600045f68d1f1a2616040b48c9e80a340846d78d19061e420201cc2eb120600442418aa500962bcc24f82031666291c01c81cf1d320fec24a82f722d500e60e38f628053219405b401f84b604e2002c01f04b60012008c21105d900160c783bd005207b418c801f046e240c2d0805501a20d0c09a8005002216040e781a104ee017c04983970072323417d8ca28073009401c80510dfe1d045f781e680bf240c2d0902d1d960f0c745401181a201544818135000a063c0148343041a0c6400f81b700222edc8258127205a009401c805f00a21bfc38580790212133c14d8437131904d60c7802901a20d0c0a6801e81a301544818029031e007c09a803501a207240d08146826b240c09a90050096083402a8af3005207b400f848907ce05042c09079039e05840799091083a29aa09ac9030096083402a8af3005207b400f80110b0203440e784890342454c0b081350ac235441ca8eaa82c3123c2fd817b26b62cba09ac055002212240a081ed0b02168407984cf026a13dc45787331e3639840e98eaa828307b4243835f01e61312068c02903da1604481804b041a007c0e69139058a058401b939d26b603cc1e2842f090e13da014c2eb005101f612585b48053015448185b500fa02941258010803f007c052815d00aa240c0688011005205bc17e832e81a3007c03ec0a512064214175837c80530bac00fc177027e07b44818055033600442c0802900ee073c1cb801f05da024c03e822b1a4241fc763804b004a19842b082a3040e1bea03ecf99003f05dc09f8055033600a4481801102fe063c0f6815d087605bc8eb8d8b003e01f429b814101a2213a0bbc17f144900a648180290d6a35a2014c02902ee05fc5e890af15d500a60f6890300aa066c00885810632289c0028d87039e31c4277801f099e0844025850d1aa20a8c26584cf1e0a14dc12e8479081a10946d580291b7a16f43c190d50f620a440d9419b831e240c7c1801f033636ec2be81cd00fa012c01b82bb0b66032c46d419b9206007c7c1817f02ba015403b921317a22bac0cd8199215e08cc8458f990996133c1f3928d2245053648181cd006e07c40a680c124261c520a6c903039a07240d08263028f00448168ecb20962ea47454123827e311a06cc3a904122f84876834723ae08bc4ab861706320f6c1d9814d01b20b0c241822681b30ea41ed85a117c243b406c895708a614c436e84250dea086c0a381b1044601541c98123091241cc38683a30fe60d9c3e38651081a11da10dca6d00a908261d48be121da0d1c8eb822f05b60392103d0d5176107ce66480e503e632fc08191ed18be0fbc66341f38d6a0b64514805483c335741f78f3e836f004400282490702412a0cac5950add061e00d864682c7153c2a54139803625fa071c06905e9032e0e688750105029e039813880ff096c03f801b0db60e8434780e300361b6c3238903153a0c6400383df213e013428083370c9606da03fc01b0db61914306864712060e843478e91153a0c64003866b01c6029c20684df07be427c6578cc3009a344468785010b7e081c325822900fd029e00d86db07421a3c071864712062a7418c80070ad60392046c01b0552023426b401b8be6006c05380cb13b20b02065c0a70bda18dc0378845034e17cc2ac82e90711) (ReplayFast.packedGroup 6 0x7340e480070c96262c9bf8a2700aa009408184fb0a220624100804705f200a40008055081a00bc05281af011e00d2017c00100aa103418c863d009a11d409d802f0a120b943c1878521aa1bbc29f840b1d76059481c40478002001c9bf84fb1fb2289c0c4864b13160234175855106a201ac298830508ea05ac7d58b3112ca017201dc353030500a629281288047196423440198516233a004c019004a10340e481cd02060154011804100520ef417c8a27155a0ef40d381a1006e4284016879900ca00240138505186100a60148103212e008c00c8025081a07240e686b5034e068401b802d00760a94023874726fe25da01dc001007601540e68025081a006401186b5034200b40d3803700ca15d40e4804b056e018402f8e511c960dec1cf8e4f0752393202fc82103c63a7a025c023039a00b40d3803703420064012840d0392019c023c0011b0a053c2e88f951042396a01dc02300aa006401281cd008e00ec025805f01ed012e60a82ad097e289a01dc001008e00940e681a1054a1d1c01d93a2808f011c0d08074808f000401180550032073402393a301ee038c60a40478046015400c81c9039a012c3e68797001e01a415c804680eb008c00c81cd00ea015403c8c15054a03da03cc00100d21ffc3e693a280eb00040e68019004a10340e481a7054a4e8c033d1b100c1019605a88211cb1008e0e682a50045018600080550c7a0f6c89c8035809a1f8c1e488211ce1008e011803503ca45ec45f403591f2242c13c88d0804701840408019004a07240e6939d030a09b496880f9006a48ec5df85030d621abc4d88001276201540818d85084a098414681a70342077c299830908a20c040488023025e0aca030c69f00bf07341524019803200040e481cd02060a9484b80e524020b542e88857029d00660e682a50031017682f8e7703c63ada00cc01905d614a400081c9039a040c00790970182053c9bf864b01962fdc4ce81fe80a3040c6c940198392040c00c81a703463b7200cc1c90032040c175805106a232a40e491b1004a015c0ec8067075a4b9a028c00123620f6a022c00107b500960e481cd02060114012808105da00040038bf9030a17e42fd85c9163e14ac0fb80511456068c0a4405180024e8c822842327624ed414081eb00823b6c20f8ee0804b01140e481cd0206020c513806500ba009404680510bee17242e38c7b00021a548ab90b9007d00965fc8b3911b6133c012405d944e015417680450392073417c84f50002133c26386990d020f6c9bf864b1c2a06548d085c909e20aba028c08d24dd012e39681a10579011601480a7039a040c15286b5034200e401dc159010500e60008bdd084642640b693b0806b09b405f923b032e140a014c10305a9009612c85fb0dbe29ba010c8d11116099c45e401385420232008c647030e45d426780290995002e5578104801338d40708e4a800b00b419e83331f19000e07d82e08003000c000890305da002400081c9039a240c57980050106019413981f10632002c46d86e509a5002e000800305da07344818b64800b029c00040038002040c48180010afa120c2d9804b000607c45798005039a072407281a1001603048b58a270196126c46d8b331d4239540958fc4801700040e680030182063c00081f112060bac01a811080130ecc05240038002240c1d98003004200042be80a51206120c2d9804b03e2073404188751a5d000e0c78247014a00042be848303e2240c579815d039246c400183a916b214c421081950a06109462a81f708a2119c04084ca800700040e689030ae2288415d80828003000c2c980090342439405c808b1462240c00180090342164c0d69153038e43940ad813d01724adc00083e3001602842678ba10649002e001800903423a52004c0010006240c2c9815d017200246c58d8308362132004c0010016091a000c01100060bac176801301a6240c1f18af3244a0024599800080230044009c7a1031d004648192f703422d1c00191530372140c87281530b2602e40858c0d03560f8c5778a8d007a0bdc95584cc801303940b7916105ee47b424c400380064c0c4818b2904b6000e01c818f077a004400982370012000c58e8277004a073a01cc039039e240c2418aa50096063c1de801100760a8c11b8009049e031201dc039039e0044481818f0006012c2418aa500260ef445f8355046e16cc3628009052a311c27287d50fa2205c3d2824f007607b403e80a480770f2c4aa803b21ee187c4e240398006004c012c903031e2d340b74013800600241b640119206012c0ae80090006063c481816f094a002c18980d906d9002e481816f031e00140f683a9014a099402a400992064bdc62689030b42000c90992f7031e0ef40028483041a16cc3628009014a0a641a0833506fa24dc8b981a5158a14149a48c470cb6188c4f29257038e0a8c64b825d00ba06cc39a90d50dde1fdc29e80992206145428982c701d500261068903000605bc90992f715e6063c0f68055001212940d4800b22d6004419280130996133c05b80f28027030411681c70d4500460c780032426240c0b7820d00aa4bdc0f68009094a06a4005916b15e62d340e78011040606940a08161089e27da008c17b1e4e147488b8a4722e6124a005c1ed00e6045c14d80f3104e4d240f74009849e))) (q (q (ReplayFast.packedGroup 6 0x2fbc3ed82370bb225fa05ac5d90a51029e4d88089812a023c0538029012a311c0448655142204dc45640a7840a012a04ac4d10095022602584d1017d020622481fa8097012c45c8afd116e000c01488a9047e020444489bb1159020602580071171012e02580811159012e0b881730095020645b8003005229143ee877f079a15d46078481009722240c588a8807b00f42ac8082807b020c1de8d83027e01f401e81cb144e46c40078730807b0ef400b834d00fa0bfc01e804b038e000c030823b027e0ef400b81a314962bac5e18f97062e0d8c265838511b1012e08e893509c100f61de80e51b0604fc03e801701ea0d941b08a27009620bc02a401785d6156400b81a7068a0d240408bc3051e0b646c180e5223a01ec17b803d25562fc403e408185d615640d3834501ca0bdc5e08089023a27dc1758349034e039400b82d900f615641a2807d05a20204007408985d60d240d380e5002e0b6403d8d830ab20d1405a8aeb07721adc3d3401785d6156417582ed034603840d383451b264324222869725e6360c00b80bd00ee05540ac80890189020686592cc80ef02f459f406d9eb63df46b3830f1efd012e44288468067311c4c4874f130500ae0218b8100b9008614289a5254a084c242401396e2000e0158237004201b407b804b004201b401582370066231c00984310005012e010806d005608dc01988c701f61b6c23d85190196058c1378256805701dc010cafd0316067c001c8d1009602044458a390fa21da425b8171000620fc41e86d5117a195401080ed0506162c2b087e7026e15cc2d1930d005629ec2e09353012a1c1c07486030fbd01de00180770066231c04088bf014e23444d2888b02ea01cc3a489cf0c3a279c45e40a7917e020400380a70202222a001c0810006222c07c82b701d6269446880a7020322f413d89ab17dd03ae07c82b700da03ac07d40f9917e03e457e88d081f3000c44580810236067c45e40eb8006222c04080f911a2046c45e8033118e020426e88bf01d626944518237086103e6001888b0066231c040829d011a11ec45f8277119612a42644013820622f458f88bf02e6004c468804b04fa03e2001c007031622fc0b9804b11a2000c13b8295117a03e632a81371185000e468818b117e05cc0ba81010066231c025808100061d1c6bf88c311961f4c2ba87a3153e0e6c45e835701f205f426a88c48203062c03640ef8be22132019c101114600cc0778103852a03ca077c033000e040c46780ef117e057c46841038066004c46881030096020407788bf02e635fc3e9880b020a09dc14a88bd1776230a082c101114600cc00988d10206012c04080ef117e05cc6bf87d3101603840da88bd04fa2eec02a40338066222a081c4ad00a904060e8806d01df00cc0c5888a806703bc467803309a203ae0e8806c806705c40258081096235fc3ee877f0066040445f89a50f0203ac468410181de055a019c0ef119e134411b88a301de233c461810111a21b6c00d86450c0e00ca080c8bf02e2012c04084b11afe1f4c405866b05122eec45e80ef119e2ed445d81b502024274200911714aa15348b08274820323440b8804b010212c46bf87d10f921f543df8109081a23242358a8b15960f8446540f3836a0382077c171009602042588d7f0fba1dfc07780f3117e04040759314820303cc30d806d01f708dc07bc0df15d503ce57e80ef881a042426788d10c3610342fd85da81d7029c13d88bc814f0a5c05380e08007127c001861c81c70ebc97340e18012073a06cc50306ca011459e40d3852e0a3c064401991b6096400c40d1834e04fa065cc2f02650006000816a819300046c240c58002053a01fc001007d030600084ba817f000482240bb8002151a05cc00106d502de0008938816b000407740b180020a7a053c0010339026e0008bdc813300045be4093800230da048c0010a35023e00093a28117000458a40838002427a040c0010c2101f6000863c80f300049da40758002108a036c001276101ae000820a80d300044a040678002261a031c0012131018600092c680bf0004373405d800223d2028c001125d0136000890680970004466404780022272021c001129900d600088e2805f00044a74029800222d2012c00107bd008e09681a7004643240b74023824201cc01180db01ba093c12a825b216617d401e85fb26b6171c2238029004a4bbc1b7402580e6008c06d80dd04aa093c859825b0bea171c01485fb088e10349ad803d034e068446d82a31ada0b5c0e78037005a0714032845b03a20092014c31502021e2a012c5a70a0a2d3c7254023804a00bc01a85f109e200a406d80dd108e070c18a8071039e008c296806e806b0004223844906060f7c250402f80020094223844901760f6c6564029804a010c00084470892211c557806d0229009600d807308b2128c0618143164a49d406e8255013a026c91b86590a7244fc058849d149d00260008029039a0024046800726fe00d400781c90c96262c0418063144e01540128c3707b60f7c51082ff060205ac0178a5680530004004800726fe00d40e6808d001e0724325898b0106018c5138025005200bc01187310be210b431e80511e72426201ac00903820092017c08d000e00bc7ec91ff035900be000800f004617c421693b117ba09fc82240298012) (ReplayFast.packedGroup 6 0x39405e800906a60d3c3868015038e04140df84ed0001008617b8445010213648de81c701e245cc035400f800e03940d48009001e0484223844926b60c941a9834f06622f82007c00701ca02f49128009001e0d4c1a78015038e1a7c05a4015a2c21e1c022400f83e60bdc22280e700aa0354030807f068601b2005c0e5000f06841278009001605d40398007139e2a3406281088017000c00a8023004232b417b800b001e1a5c1548081010e45cc061809d234a00aa007c00b004602bc12780030d3e1e3c0238029004e0432005c0dd01b6008c05781a1000609dc0e38103001e026c0318027052e002c05f8b8100e9009e031808f01921b1c089821d0ea21dec8a6804c8043005406e80db0046068400180090042038418a8027005a1a7c017809b04fe02fc32f803109460492018c0db108e1f5c1ac402f821a309c04b402d80760e92013c02101c2005406e80db004602bc00191ed0d2e1a7c0168027013500b61a1831501fe211c1764021877a005401180af0342000c0048277038e040c04d80630042009c14b86d1017e2e0407680750fce127c192844b01520242013c3bd011e032410e899f0ea5008600783bd06860bdc5e08c4700e2045a00ac1a100060024900916b004232b41a8801501c2009c016804f005e026c01892c10a7200fa018c44300aa043c055402f834203e4086810901de106c015c02b00ce060403b8b3080571e3c01580b6805b1a5c49d82a901ee00e421b84bd00aa45cc617800106ed009e070824f00061a7c020878f009a011c0218029006a00bc06080b3021a06f430080b709da00043ce401580420d448b592010342093c0018009038e03d40078079004e029c293806f052e14b42e280bf0c3207ac02a814b00fa0052013c06300f2026c1a882ef0006002401c8055004e0a5c62380bf096a07ac19f8069029618d403e81fd0029009e02a80630136023c06480b90d8e044c62390f7010a01ac0a58050804348040d0824f00060ef4010834f0096311c02985d9004e02ec17f8044804f00841a78003049e0684025800901c2480402980310bb20ef418c80f9021a03ec08480ef083602c401380670302309c03b803301663e8a013c02d006e0104013818d1a820c9c72540318bb2311c07083bd0342002418c869f0bf64d6c02f802d006e010420684ed0526009c03280bb01c614140c680311c95014e07080090632014c34f8697127603dc01c844f00aa218430a40538dea00b401b8041084e009c03285a7186235042308e4a809745ac90081c701ea003c02580a7019603ca025c06300f21804007827722d600e4228844f093e117c88b82ab1e4e0a8c04780c90c9a199c24584ed00d500861de920103420d0c6c68021188e012c2ec804f178202ec07c81090b9602b2025c0e10632014c34f897b12761a9442980f7020e012a029c02d006e01047808027187e014c38287f5154601ea010c343077a48040d0824f0006071c07a80210bb2013c5e08c470175008603180790c02026c007834305b20ef4900803900aa311c368804501261b3c25a83550732138c3ea8817009a169c2ba8633011e01ac06780a30041032e0e380a707fa032a015c02b008d045e03180bb0bc201d2079c689043217da00fc0f3003d03be077801e81a70744069403983a200e208ac287003d00060e880008193074406440c583a2031201fc1d1007d037e06f801e817f074405f40bb83a202ea05cc1d1017104460e88388821f0744098410d82a2007a085c10b003d04260ac801e803b074400e409b83a2026a04cc1d10131041e0e8892c811f0744047408b83a2022a082c1d5003d040e51a801e80af015c00f4101976a007a07fc0ff003d03ee95b801e80f3074403c400f83a2003a03ac1d100e901ae0e8806a80d30744034406383a2018a07cc84d003d03de0ee801e81eb075c00f40f183b6007a075c193003d03a642381bf1fdd039e4f28715011210a206ac1e11e8502d66ae80371e860b4c79b4031863200c418180b115c501fe24f807e812302d40e14071868602f40228091155e01c40e140cb8d1a006c2268fef08be03c42ca8044816b0ec402240a7a2e20a8a051d1b508c500ee0b78b4d0075009618c8025065d02560128128811309041cb822280f739647e684391f7d01de235847312e901c6038807680170b6403d807d0fae002a03fc2a325de2cca030c10d071a115a027c04f003625e202ec0250106039a009c179240a004c85c884280970d44049834e8027007c88e800302f20fc40cf84d1002600a60218035005e2dfc02e4013831613440cf817907e200a488e8003054a041c2c480a300260f34030817907e2134488e82a5014612dc90286c50006041c0cf85dd04d61fa4476401382e2004c47b88f311a608ec3ad4029a23a000c15280a3113e22345bf888e803f007c04a88a8803f007c0254021a2c60bfc20a91bd009e11046c9834e803f007c00380a6803f01fc044801f117212dc444401f80fe022401480b5079e05cc00f8d7f0fba1dfc01088b9111222cc4d2823700060f04452860d02ce035484b811f01860b240128500804301fc0448029016a0f3c00188b900422222044c01b04d101fe05a807f011102d6052801f816a081400f808d1172222414480290fb622b200fc277003e022401488b9115a12cc14a83cd1112)) (q (ReplayFast.packedGroup 4 0x15640d180e1000203940088099001d004606680fd17b1003e00580070ab2000406f8aea8003001c005800d0006154407085590346002411e801703e6039408e8d83001e1a7c00889b7002a000404580d701d100560038559003e015c08480ef03021fb403b40118d2e0aa449d80f7000226fc045400f9e8621ac79b8ef309d10036003800f038e068c00585590a6a00f46c180f500c6003404c8a85019a27f42fe812317b201ac069862a801b003c00381a3038e002c6c180f522c204fc00180090ab20c640f9811d00220a5c035808b01ae211c02c8add017e01e495581eb08fa00346aa4011814e032474e81d31c91003e072800b834e001e003801304aa001e003800b023e01cc0078647001204840c88e6d035242740248be100220c92007c25b000d002e16a8007801602bc0078007046e01cc00180090132018c04d86d102e20054251808b00ea3b3c2f084b124ea347c8438435085211841204015800e08dc0d4800f013206641dd80630012002c423801500420484223844909e643b406c8324804310a40a28055088a022200ac007001e026411b81a9001601ac00a82f721d9003e0038237035203ac575400ba43e001e0078007001601cc061811d1b06028404580f91d1e27da007c0070352039408e8d83001e00542248020802b) (q (ReplayFast.packedGroup 3 0x4540e38ede800f000408f81a9076a0b541948121044100160048003023e001c2a781a3001608f40e782d5000a155415a801d0185001611e83a11b064584046825309a2186c091800d24fa06ec0fc827118aa2cfc84e82ef0d3e01e40348005047211b430280c708ba0132006c019000a026c0478b71017d002e00381a304a6153c08f84d1038e034416a91610016006c8598d750545002e068803d022213441d080af22c2071c13b825300023c9c88b84a3013e4274206844b0d8a127c034809b011e11b43f38b7324c6016c2bf805c800f000408f81a9076a0ca416a81210c9d0006000800b0025000600680070016) (ReplayFast.packedGroup 2 0x280170006000418f8094800b000412880030002029418f82eb0049000e00080a504b60004001811f023a00240f98321066e397c6af8f5307ae0ea41ce835d1e91000e00084d1000a04040018007034603ec085808301ca4aac6c183d701ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30949 : (runProg 6 (evenMask 217) (s30949,get4 s30949 0) p30949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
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
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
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
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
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
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h24 h48 h68 h72 h76 h82 h84 h86 h88 h90 h102 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R Z7764 u118 118),(R u1 Z3 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5558 u90 90) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2128,(R Z6582 u108 108),Z2128,Z2128⟩,⟨(R u63 Z3025 63),Z7134,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4685,(R (R Z7844 u108 108) u118 118),(R u86 Z281 86)⟩,⟨Z1507,(R Z5800 u102 102),Z1507,Z1507⟩,⟨Z2312,(R Z6747 u68 68),Z2312,Z2312⟩,⟨Z3209,(R Z7386 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4852 u8 8) u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1797,Z6072,Z1797,Z1797⟩,⟨(R u113 Z2537 113),(R (R Z6858 u68 68) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3355,(R Z7600 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z917,Z5141,Z917,Z917⟩,⟨Z1933,Z6312,Z1933,Z1933⟩,⟨(R Z2779 u22 22),Z6994,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3620,Z7684,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R Z7787 u108 108),(R u65 Z32 65)⟩,⟨Z1343,Z5658,Z1343,Z1343⟩,⟨Z2146,(R Z6634 u108 108),Z2146,Z2146⟩,⟨Z3083,Z7162,Z3083,Z3083⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4767 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1546 86),Z5841,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u48 Z2349 48),(R Z6789 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3238 63),Z7440,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,(R (R (R Z4870 u8 8) u72 72) u102 102),Z702,Z702⟩,⟨Z1822,Z6122,Z1822,Z1822⟩,⟨(R u113 Z2621 113),(R Z6878 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,(R Z7618 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u84 (R u82 Z998 82) 84),Z5176,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1989,Z6412,Z1989,Z1989⟩,⟨Z2859,(R Z7017 u108 108),Z2859,Z2859⟩,⟨Z3668,(R Z7707 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z3996 u8 8) u72 72) u90 90),(R Z7809 u108 108),(R u65 Z126 65)⟩,⟨(R Z1416 u20 20),Z5716,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2172,(R (R Z6684 u108 108) u118 118),Z2172,Z2172⟩,⟨(R Z3118 u108 108),Z7331,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 Z498 76),(R (R (R Z4816 u8 8) u72 72) u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1655,(R Z5982 u68 68),Z1655,Z1655⟩,⟨Z2384,(R Z6820 u68 68),Z2384,Z2384⟩,⟨(R u127 Z3262 127),(R Z7477 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z722,(R (R Z4891 u8 8) u72 72),Z722,Z722⟩,⟨Z1838,Z6166,Z1838,Z1838⟩,⟨(R Z2671 u20 20),Z6921,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3547,Z7640,Z3547,Z3547⟩⟩,⟨⟨Z1063,(R Z5455 u102 102),Z1063,Z1063⟩,⟨(R u48 Z2032 48),(R Z6486 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u49 Z2927 49),Z7057,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3725,(R Z7726 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4372 u90 90),(R Z7826 u108 108),(R u1 Z213 1)⟩,⟨Z1468,Z5752,Z1468,Z1468⟩,⟨(R Z2236 u108 108),(R Z6720 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),Z7359,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R Z4833 u8 8) u72 72),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1734,Z6030,Z1734,Z1734⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6839 u68 68),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3295 127),Z7582,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5106 u90 90) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R Z6276 u108 108),Z1911,Z1911⟩,⟨(R u49 Z2707 49),Z6974,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3582,(R Z7662 u108 108),Z3582,Z3582⟩⟩,⟨⟨(R u24 Z1191 24),(R (R Z5523 u90 90) u102 102),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨Z2981,Z7107,Z2981,Z2981⟩,⟨Z3767,Z7747,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3842,(R Z7768 u118 118),(R u1 Z7 1)⟩,⟨Z1294,Z5598,Z1294,Z1294⟩,⟨Z2134,(R Z6596 u118 118),Z2134,Z2134⟩,⟨(R u127 Z3049 127),Z7144,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4753 u8 8) u72 72),(R (R Z7848 u108 108) u118 118),(R u79 Z341 79)⟩,⟨Z1516,(R Z5806 u102 102),Z1516,Z1516⟩,⟨Z2327,(R Z6773 u68 68),Z2327,Z2327⟩,⟨Z3216,(R Z7393 u118 118),Z3216,Z3216⟩⟩,⟨⟨Z671,(R (R Z4857 u8 8) u72 72),Z671,Z671⟩,⟨Z1801,Z6088,Z1801,Z1801⟩,⟨(R u49 Z2544 49),(R Z6863 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3373,Z7605,Z3373,Z3373⟩⟩,⟨⟨Z937,Z5146,Z937,Z937⟩,⟨Z1937,Z6328,Z1937,Z1937⟩,⟨(R u63 Z2815 63),(R Z6999 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3637,Z7689,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,Z7791,(R u1 Z39 1)⟩,⟨Z1371,(R Z5663 u102 102),Z1371,Z1371⟩,⟨Z2151,(R Z6654 u108 108),Z2151,Z2151⟩,⟨Z3091,Z7167,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4802 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5852,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2355,(R Z6808 u68 68),Z2355,Z2355⟩,⟨(R u127 Z3250 127),(R Z7448 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z708,(R (R (R Z4875 u8 8) u72 72) u102 102),Z708,Z708⟩,⟨Z1826,Z6132,Z1826,Z1826⟩,⟨(R u113 Z2632 113),(R Z6882 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,(R Z7623 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R u84 (R Z1021 u68 68) 84) u88 88),Z5186,(R (R u84 (R Z1021 u68 68) 84) u88 88),(R (R u84 (R Z1021 u68 68) 84) u88 88)⟩,⟨Z2004,(R Z6432 u108 108),Z2004,Z2004⟩,⟨(R u24 Z2875 24),Z7021,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3684,Z7711,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4012 u8 8) u72 72),(R Z7813 u118 118),(R u65 Z130 65)⟩,⟨(R u84 Z1425 84),(R Z5722 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2182,(R Z6696 u118 118),Z2182,Z2182⟩,⟨(R Z3122 u108 108),Z7342,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4820 u8 8) u72 72) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5992 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2397 u112 112),(R (R Z6827 u68 68) u118 118),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3266 63),(R Z7484 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4896 u8 8) u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1856,Z6242,Z1856,Z1856⟩,⟨Z2679,Z6929,Z2679,Z2679⟩,⟨Z3557,Z7644,Z3557,Z3557⟩⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),Z5493,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u48 Z2041 48),Z6504,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2946 113),Z7071,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3733,(R Z7730 u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4436 u102 102),(R Z7830 u118 118),(R u65 Z227 65)⟩,⟨Z1478,Z5768,Z1478,Z1478⟩,⟨Z2241,(R Z6724 u68 68),Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z7366,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R Z4838 u8 8) u72 72),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R (R Z1759 u102 102) u114 114),Z6042,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u49 Z2510 49),(R Z6844 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,Z7588,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z755 79),(R Z5118 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1918 u102 102),Z6284,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),Z6979,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,Z7667,Z3589,Z3589⟩⟩,⟨⟨Z1235,(R Z5532 u90 90),Z1235,Z1235⟩,⟨Z2096,Z6546,Z2096,Z2096⟩,⟨Z2989,Z7120,Z2989,Z2989⟩,⟨Z3774,Z7751,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,Z7776,(R u1 Z12 1)⟩,⟨Z1301,Z5607,Z1301,Z1301⟩,⟨Z2138,(R Z6610 u108 108),Z2138,Z2138⟩,⟨(R u127 Z3057 127),(R Z7150 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4757 u8 8) u72 72),(R Z7852 u118 118),(R Z349 u72 72)⟩,⟨Z1529,(R Z5814 u102 102),Z1529,Z1529⟩,⟨Z2338,(R Z6778 u68 68),Z2338,Z2338⟩,⟨(R Z3225 u118 118),Z7414,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z689,(R (R Z4861 u8 8) u72 72),Z689,Z689⟩,⟨Z1813,(R Z6096 u118 118),Z1813,Z1813⟩,⟨Z2594,(R Z6868 u68 68),Z2594,Z2594⟩,⟨Z3380,Z7609,Z3380,Z3380⟩⟩,⟨⟨(R Z941 u20 20),Z5156,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1941,Z6338,Z1941,Z1941⟩,⟨(R u127 Z2840 127),(R Z7007 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3644,Z7694,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7796 u118 118),Z88⟩,⟨Z1390,(R Z5678 u102 102),Z1390,Z1390⟩,⟨Z2155,(R Z6668 u118 118),Z2155,Z2155⟩,⟨Z3095,Z7171,Z3095,Z3095⟩⟩,⟨⟨Z465,(R (R Z4807 u8 8) u72 72),Z465,Z465⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5872,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2361 48),(R Z6812 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3254 127),Z7458,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z714,(R (R Z4881 u8 8) u72 72),Z714,Z714⟩,⟨Z1830,Z6148,Z1830,Z1830⟩,⟨(R u113 Z2636 113),Z6892,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,Z7629,Z3506,Z3506⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5420 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2010,Z6440,Z2010,Z2010⟩,⟨Z2902,(R Z7028 u108 108),Z2902,Z2902⟩,⟨Z3697,(R Z7716 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4032 u8 8) u72 72),(R Z7818 u108 108),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1429 84),Z5730,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2188 u108 108),(R Z6704 u118 118),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3126 63),Z7346,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4825 u8 8) u72 72) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6016 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6831 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7569,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4903 u8 8) u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1869 u68 68) u108 108),Z6254,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u84 Z2683 84),Z6943,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3566,Z7649,Z3566,Z3566⟩⟩,⟨⟨Z1129,(R Z5509 u90 90),Z1129,Z1129⟩,⟨(R Z2053 u8 8),Z6520,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u113 Z2955 113),Z7097,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3758,(R Z7736 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4596 u102 102),(R Z7834 u108 108),(R u65 Z238 65)⟩,⟨Z1496,Z5777,Z1496,Z1496⟩,⟨(R u48 Z2253 48),(R Z6728 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3194,Z7370,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4842 u8 8) u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1770,Z6054,Z1770,Z1770⟩,⟨(R u49 Z2518 49),(R Z6848 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R Z7592 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5129 u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1923,Z6290,Z1923,Z1923⟩,⟨Z2755,Z6984,Z2755,Z2755⟩,⟨Z3596,(R Z7671 u118 118),Z3596,Z3596⟩⟩,⟨⟨Z1260,(R Z5541 u90 90),Z1260,Z1260⟩,⟨Z2108,Z6556,Z2108,Z2108⟩,⟨Z2997,Z7124,Z2997,Z2997⟩,⟨Z3797,Z7756,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7780 u118 118),(R u65 Z25 65)⟩,⟨(R Z1310 u18 18),Z5652,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2142,Z6620,Z2142,Z2142⟩,⟨Z3068,(R Z7156 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4762 u8 8) u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1536,Z5835,Z1536,Z1536⟩,⟨Z2344,(R Z6784 u68 68),Z2344,Z2344⟩,⟨(R Z3229 u118 118),Z7423,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z694,(R (R Z4866 u8 8) u72 72),Z694,Z694⟩,⟨Z1818,Z6108,Z1818,Z1818⟩,⟨(R u49 Z2598 49),(R (R Z6874 u68 68) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,Z7614,Z3418,Z3418⟩⟩,⟨⟨(R u84 Z951 84),(R Z5163 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1945,Z6346,Z1945,Z1945⟩,⟨(R u127 Z2849 127),Z7013,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3661,(R Z7700 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3991 u8 8) u72 72),(R Z7801 u118 118),(R u1 Z92 1)⟩,⟨Z1395,Z5706,Z1395,Z1395⟩,⟨Z2168,(R Z6676 u108 108),Z2168,Z2168⟩,⟨Z3101,(R Z7305 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z484,(R (R Z4812 u8 8) u72 72),Z484,Z484⟩,⟨(R u24 Z1617 24),(R Z5960 u68 68),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2367,(R (R Z6816 u68 68) u118 118),Z2367,Z2367⟩,⟨(R u127 Z3258 127),Z7471,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z718,(R (R Z4886 u8 8) u72 72),Z718,Z718⟩,⟨Z1834,Z6158,Z1834,Z1834⟩,⟨Z2664,(R Z6896 u108 108),Z2664,Z2664⟩,⟨Z3524,Z7635,Z3524,Z3524⟩⟩,⟨⟨(R u86 Z1053 86),(R Z5434 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2028,Z6450,Z2028,Z2028⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7032 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3704,(R Z7721 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z194,(R Z4156 u102 102),Z7822,Z194⟩,⟨(R u76 Z1439 76),Z5744,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2198,(R Z6712 u118 118),Z2198,Z2198⟩,⟨(R u127 Z3151 127),(R Z7351 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4829 u8 8) u72 72) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,(R (R Z6022 u68 68) u118 118),Z1712,Z1712⟩,⟨(R u48 Z2466 48),(R Z6835 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7577,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5102 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1880,Z6262,Z1880,Z1880⟩,⟨(R u84 Z2693 84),Z6968,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3575,(R Z7655 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z1177 u88 88),(R Z5518 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z6528 u118 118),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2965,(R Z7102 u108 108),Z2965,Z2965⟩,⟨Z3762,(R Z7743 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R Z4620 u102 102),(R Z7840 u118 118),(R (R Z268 u8 8) u22 22)⟩,⟨Z1501,Z5788,Z1501,Z1501⟩,⟨Z2295,(R Z6739 u68 68),Z2295,Z2295⟩,⟨Z3199,Z7379,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4848 u8 8) u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1788,Z6062,Z1788,Z1788⟩,⟨(R u113 Z2530 113),(R Z6853 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,Z7596,Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5137,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1929,Z6304,Z1929,Z1929⟩,⟨(R Z2775 u22 22),Z6989,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3615,(R (R Z7680 u108 108) u118 118),Z3615,Z3615⟩⟩,⟨⟨Z1280,(R (R Z5552 u90 90) u102 102),Z1280,Z1280⟩,⟨Z2115,(R Z6564 u118 118),Z2115,Z2115⟩,⟨(R (R Z3016 u90 90) u114 114),Z7129,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩,⟨Z3811,(R Z7760 u108 108),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7765,(R u1 Z4 1)⟩,⟨(R Z1287 u81 81),(R Z5571 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2130,(R Z6584 u108 108),Z2130,Z2130⟩,⟨(R u63 Z3036 63),(R Z7135 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z4708,(R Z7845 u108 108),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨Z1510,(R Z5801 u102 102),Z1510,Z1510⟩,⟨(R Z2318 u47 47),(R Z6768 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3210,(R Z7388 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4853 u8 8) u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1798,Z6080,Z1798,Z1798⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6859 u68 68),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3357,Z7601,Z3357,Z3357⟩⟩,⟨⟨Z934,Z5142,Z934,Z934⟩,⟨Z1934,Z6316,Z1934,Z1934⟩,⟨Z2806,(R Z6996 u108 108),Z2806,Z2806⟩,⟨Z3632,(R Z7685 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3873,(R Z7788 u108 108),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1362,Z5660,Z1362,Z1362⟩,⟨Z2147,(R Z6636 u108 108),Z2147,Z2147⟩,⟨Z3085,(R Z7164 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4799 u8 8) u72 72) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1549 u90 90),Z5845,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u48 Z2350 48),(R Z6790 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7441,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z703,(R (R (R Z4871 u8 8) u72 72) u102 102),Z703,Z703⟩,⟨Z1823,Z6126,Z1823,Z1823⟩,⟨(R u113 Z2622 113),(R (R Z6879 u68 68) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,Z7619,Z3460,Z3460⟩⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),Z5177,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1990,Z6420,Z1990,Z1990⟩,⟨(R u24 Z2863 24),Z7018,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3672,Z7708,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4000 u8 8) u72 72),(R (R Z7810 u108 108) u118 118),(R u65 Z127 65)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5717 u102 102),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2179,(R Z6686 u108 108),Z2179,Z2179⟩,⟨Z3119,Z7332,Z3119,Z3119⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R (R (R Z4817 u8 8) u72 72) u90 90) u102 102),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R Z1656 u88 88),(R Z5986 u68 68),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2393,(R Z6822 u68 68),Z2393,Z2393⟩,⟨(R u127 Z3263 127),(R Z7479 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z723,(R (R Z4892 u8 8) u72 72),Z723,Z723⟩,⟨Z1845,Z6168,Z1845,Z1845⟩,⟨(R Z2672 u20 20),Z6923,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3551,(R Z7641 u118 118),Z3551,Z3551⟩⟩,⟨⟨Z1065,Z5461,Z1065,Z1065⟩,⟨(R u48 Z2035 48),Z6490,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u49 Z2932 49),Z7065,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3726,Z7727,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4388 u90 90) u102 102),Z7827,(R u65 Z221 65)⟩,⟨Z1469,(R Z5759 u102 102),Z1469,Z1469⟩,⟨(R Z2237 u108 108),(R Z6721 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),(R Z7360 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4835 u8 8) u72 72),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1735,Z6032,Z1735,Z1735⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6840 u68 68),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3297 127),(R Z7583 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5110 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,Z6278,Z1912,Z1912⟩,⟨(R u49 Z2719 49),Z6975,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3585,Z7663,Z3585,Z3585⟩⟩,⟨⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),(R Z5525 u90 90),(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨Z2084,Z6538,Z2084,Z2084⟩,⟨Z2984,Z7117,Z2984,Z2984⟩,⟨Z3769,Z7748,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3847,Z7769,(R u1 Z8 1)⟩,⟨Z1295,(R Z5599 u102 102),Z1295,Z1295⟩,⟨Z2135,Z6600,Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z7145,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4754 u8 8) u72 72) u90 90),(R Z7849 u118 118),(R u79 Z343 79)⟩,⟨Z1519,(R Z5808 u102 102),Z1519,Z1519⟩,⟨Z2328,(R (R Z6774 u68 68) u108 108),Z2328,Z2328⟩,⟨Z3219,(R Z7395 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z676,(R (R Z4858 u8 8) u72 72),Z676,Z676⟩,⟨Z1808,Z6090,Z1808,Z1808⟩,⟨(R u49 Z2546 49),(R (R Z6864 u68 68) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,Z7606,Z3375,Z3375⟩⟩,⟨⟨(R Z938 u20 20),Z5147,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1938,(R Z6330 u108 108),Z1938,Z1938⟩,⟨(R u63 Z2826 63),Z7000,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3639,Z7690,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R Z7792 u118 118),(R u1 Z40 1)⟩,⟨Z1382,Z5671,Z1382,Z1382⟩,⟨Z2152,(R Z6656 u108 108),Z2152,Z2152⟩,⟨Z3092,(R Z7168 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4803 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5855,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2358,(R Z6809 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3251 127),Z7450,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z709,(R (R Z4876 u8 8) u72 72),Z709,Z709⟩,⟨Z1827,Z6136,Z1827,Z1827⟩,⟨(R u113 Z2633 113),(R (R Z6883 u68 68) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,(R Z7624 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z1023,Z5192,Z1023,Z1023⟩,⟨Z2006,Z6434,Z2006,Z2006⟩,⟨(R u24 Z2878 24),Z7024,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3686,(R Z7713 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R Z4016 u8 8) u72 72) u102 102),(R Z7815 u118 118),(R Z139 u68 68)⟩,⟨(R u76 Z1426 76),(R Z5723 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2183 u108 108),Z6698,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3123 u108 108),Z7343,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4821 u8 8) u72 72) u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6000 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6828 u68 68),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7486 u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4897 u8 8) u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1865 u108 108),Z6246,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u84 Z2680 84),(R Z6930 u118 118),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3560,Z7645,Z3560,Z3560⟩⟩,⟨⟨(R u86 Z1110 86),Z5500,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2042,Z6510,Z2042,Z2042⟩,⟨(R u113 Z2947 113),Z7079,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3735,Z7731,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4520 u102 102),Z7831,(R u65 Z232 65)⟩,⟨Z1479,Z5772,Z1479,Z1479⟩,⟨(R u48 Z2243 48),(R Z6725 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3177,Z7367,Z3177,Z3177⟩⟩,⟨⟨Z618,(R (R Z4839 u8 8) u72 72),Z618,Z618⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),Z6044,(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2514 49),(R Z6845 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7589,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z757 79),Z5126,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1919 u102 102),(R Z6285 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),(R Z6980 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,(R Z7668 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z1236,(R (R Z5533 u90 90) u102 102),Z1236,Z1236⟩,⟨Z2104,Z6548,Z2104,Z2104⟩,⟨Z2990,Z7121,Z2990,Z2990⟩,⟨Z3793,(R Z7752 u118 118),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R Z7777 u108 108),(R u1 Z15 1)⟩,⟨Z1304,(R Z5608 u102 102),Z1304,Z1304⟩,⟨Z2139,(R Z6612 u108 108),Z2139,Z2139⟩,⟨(R u127 Z3061 127),Z7151,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R (R Z4758 u8 8) u72 72),Z406,Z406⟩,⟨Z1530,(R Z5815 u102 102),Z1530,Z1530⟩,⟨Z2339,(R Z6780 u68 68),Z2339,Z2339⟩,⟨Z3226,Z7416,Z3226,Z3226⟩⟩,⟨⟨Z690,(R (R Z4862 u8 8) u72 72),Z690,Z690⟩,⟨Z1814,Z6098,Z1814,Z1814⟩,⟨(R u49 Z2595 49),(R (R Z6869 u68 68) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,Z7611,Z3412,Z3412⟩⟩,⟨⟨(R u84 Z948 84),(R Z5158 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1942,Z6340,Z1942,Z1942⟩,⟨(R u127 Z2841 127),Z7009,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3647,(R Z7695 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R Z7798 u108 108),(R u1 Z89 1)⟩,⟨Z1392,(R Z5679 u102 102),Z1392,Z1392⟩,⟨Z2156,Z6670,Z2156,Z2156⟩,⟨Z3096,(R Z7172 u118 118),Z3096,Z3096⟩⟩,⟨⟨Z478,(R (R Z4808 u8 8) u72 72),Z478,Z478⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5914,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2362 48),(R (R Z6813 u68 68) u108 108),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3255 127),(R Z7463 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,(R (R Z4882 u8 8) u72 72),Z715,Z715⟩,⟨Z1831,(R Z6150 u108 108),Z1831,Z1831⟩,⟨Z2645,Z6893,Z2645,Z2645⟩,⟨Z3517,Z7631,Z3517,Z3517⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5428 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2022,(R Z6442 u118 118),Z2022,Z2022⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7029 u108 108) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3699,Z7717,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4040 u8 8) u72 72),Z7819,(R (R Z165 u12 12) u20 20)⟩,⟨(R u76 Z1430 76),Z5731,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2189,Z6706,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z7348 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4826 u8 8) u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6018 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6832 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),Z7571,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),Z5090,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1870 u68 68) u108 108),Z6256,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2690,(R Z6944 u118 118),Z2690,Z2690⟩,⟨Z3569,(R Z7650 u118 118),Z3569,Z3569⟩⟩,⟨⟨(R u24 Z1130 24),(R Z5510 u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2062,Z6522,Z2062,Z2062⟩,⟨(R u113 Z2956 113),Z7098,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3759,Z7738,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4600 u102 102),(R (R Z7835 u108 108) u118 118),(R u65 Z239 65)⟩,⟨Z1497,Z5778,Z1497,Z1497⟩,⟨(R u48 Z2254 48),(R (R Z6729 u68 68) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3195,Z7374,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4843 u8 8) u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,Z6056,Z1783,Z1783⟩,⟨(R u49 Z2519 49),(R Z6849 u68 68),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3325,Z7593,Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5131,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1925,Z6292,Z1925,Z1925⟩,⟨Z2764,Z6985,Z2764,Z2764⟩,⟨Z3598,Z7672,Z3598,Z3598⟩⟩,⟨⟨Z1273,(R (R Z5542 u90 90) u102 102),Z1273,Z1273⟩,⟨Z2110,Z6558,Z2110,Z2110⟩,⟨Z3003,Z7125,Z3003,Z3003⟩,⟨Z3799,(R Z7757 u118 118),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,Z7781,(R u65 Z27 65)⟩,⟨Z1311,Z5653,Z1311,Z1311⟩,⟨Z2143,(R Z6622 u118 118),Z2143,Z2143⟩,⟨Z3071,Z7157,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4763 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 Z1540 86),Z5837,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2345,(R Z6786 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R Z7429 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z695,(R (R Z4867 u8 8) u72 72),Z695,Z695⟩,⟨Z1819,Z6110,Z1819,Z1819⟩,⟨(R u49 Z2607 49),(R (R Z6875 u68 68) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3420,Z7615,Z3420,Z3420⟩⟩,⟨⟨(R u84 Z952 84),(R Z5164 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1948,Z6348,Z1948,Z1948⟩,⟨(R u127 Z2850 127),(R Z7014 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3663,Z7701,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3992 u8 8) u72 72),Z7802,(R u1 Z100 1)⟩,⟨Z1398,Z5707,Z1398,Z1398⟩,⟨Z2169,(R Z6678 u108 108),Z2169,Z2169⟩,⟨Z3108,Z7322,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4813 u8 8) u72 72) u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1629,(R Z5966 u68 68),Z1629,Z1629⟩,⟨Z2368,(R Z6817 u68 68),Z2368,Z2368⟩,⟨(R u127 Z3259 127),(R Z7472 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z719,(R (R Z4887 u8 8) u72 72),Z719,Z719⟩,⟨Z1835,Z6160,Z1835,Z1835⟩,⟨Z2668,Z6898,Z2668,Z2668⟩,⟨Z3525,Z7636,Z3525,Z3525⟩⟩,⟨⟨(R u86 Z1057 86),Z5440,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2029,Z6454,Z2029,Z2029⟩,⟨Z2912,(R Z7034 u118 118),Z2912,Z2912⟩,⟨Z3706,(R Z7723 u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4172,(R Z7823 u108 108),(R u1 Z199 1)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5746,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2212 u47 47),(R Z6713 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3152 127),Z7352,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4830 u8 8) u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1725,(R (R Z6024 u68 68) u118 118),Z1725,Z1725⟩,⟨(R u48 Z2467 48),(R Z6836 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u127 Z3291 127),Z7578,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5103 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,Z6264,Z1885,Z1885⟩,⟨(R Z2694 u114 114),Z6970,(R Z2694 u114 114),(R Z2694 u114 114)⟩,⟨Z3578,Z7656,Z3578,Z3578⟩⟩,⟨⟨(R Z1179 u88 88),(R Z5520 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),Z6530,(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2977,Z7103,Z2977,Z2977⟩,⟨Z3763,Z7744,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),Z4656,Z7841,(R (R Z270 u8 8) u22 22)⟩,⟨Z1503,(R Z5789 u102 102),Z1503,Z1503⟩,⟨Z2300,(R Z6744 u68 68),Z2300,Z2300⟩,⟨Z3200,Z7380,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4849 u8 8) u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1789,Z6064,Z1789,Z1789⟩,⟨(R u113 Z2531 113),(R (R Z6854 u68 68) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,Z7597,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5138,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1930,Z6306,Z1930,Z1930⟩,⟨(R Z2776 u22 22),(R Z6990 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3616,(R Z7681 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R (R Z5553 u90 90) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2116,Z6566,Z2116,Z2116⟩,⟨(R (R Z3017 u90 90) u114 114),Z7130,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩,⟨Z3813,(R (R Z7761 u108 108) u118 118),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R Z7766 u118 118),(R u1 Z5 1)⟩,⟨Z1289,(R Z5580 u90 90),Z1289,Z1289⟩,⟨Z2131,Z6588,Z2131,Z2131⟩,⟨(R u63 Z3037 63),Z7136,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4721,(R (R Z7846 u108 108) u118 118),(R u15 Z320 15)⟩,⟨Z1512,(R Z5802 u102 102),Z1512,Z1512⟩,⟨(R Z2319 u47 47),(R Z6770 u68 68),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3213,(R Z7389 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4854 u8 8) u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1799,(R Z6082 u108 108),Z1799,Z1799⟩,⟨(R u49 Z2542 49),(R Z6860 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,Z7602,Z3359,Z3359⟩⟩,⟨⟨Z935,Z5143,Z935,Z935⟩,⟨Z1935,Z6320,Z1935,Z1935⟩,⟨(R u63 Z2811 63),Z6997,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3633,(R Z7687 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R (R Z7789 u108 108) u118 118),(R u1 Z36 1)⟩,⟨Z1363,Z5661,Z1363,Z1363⟩,⟨Z2148,Z6638,Z2148,Z2148⟩,⟨Z3086,(R (R Z7165 u108 108) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4800 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1553,Z5846,Z1553,Z1553⟩,⟨(R u48 Z2351 48),(R (R Z6791 u68 68) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3248 127),(R Z7442 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z704,(R (R (R Z4873 u8 8) u72 72) u102 102),Z704,Z704⟩,⟨Z1824,Z6128,Z1824,Z1824⟩,⟨(R u113 Z2623 113),(R Z6880 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,Z7620,Z3465,Z3465⟩⟩,⟨⟨(R u84 Z1005 84),Z5181,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2001 u47 47),Z6428,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2871,Z7019,Z2871,Z2871⟩,⟨Z3680,Z7709,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4004 u8 8) u72 72),(R Z7811 u108 108),(R u65 Z128 65)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5719 u102 102),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2180,(R Z6688 u108 108),Z2180,Z2180⟩,⟨(R Z3120 u108 108),Z7336,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z512,(R (R (R Z4818 u8 8) u72 72) u90 90),Z512,Z512⟩,⟨(R Z1657 u88 88),(R Z5989 u68 68),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6824 u68 68) u108 108),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3264,(R (R Z7481 u108 108) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4893 u8 8) u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1847,Z6234,Z1847,Z1847⟩,⟨(R Z2673 u20 20),Z6925,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3553,Z7642,Z3553,Z3553⟩⟩,⟨⟨(R Z1075 u81 81),Z5462,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2036,Z6492,Z2036,Z2036⟩,⟨(R u113 Z2940 113),(R Z7066 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3729,(R Z7728 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4412 u90 90),(R Z7828 u118 118),(R u65 Z225 65)⟩,⟨Z1470,(R Z5760 u102 102),Z1470,Z1470⟩,⟨(R Z2238 u108 108),(R Z6722 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),Z7363,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z4836 u8 8) u72 72),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1736,Z6038,Z1736,Z1736⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6841 u68 68),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u127 Z3299 127),Z7584,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5112 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1913,Z6280,Z1913,Z1913⟩,⟨(R u113 Z2738 113),(R Z6977 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3586,(R Z7665 u118 118),Z3586,Z3586⟩⟩,⟨⟨(R u24 (R (R (R Z1205 u8 8) u20 20) u22 22) 24),(R Z5529 u90 90),(R u24 (R (R (R Z1205 u8 8) u20 20) u22 22) 24),(R u24 (R (R (R Z1205 u8 8) u20 20) u22 22) 24)⟩,⟨Z2089,Z6540,Z2089,Z2089⟩,⟨Z2986,Z7118,Z2986,Z2986⟩,⟨Z3771,(R Z7749 u108 108),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R Z7771 u108 108),(R u1 Z9 1)⟩,⟨Z1298,Z5600,Z1298,Z1298⟩,⟨Z2136,Z6604,Z2136,Z2136⟩,⟨(R u127 Z3051 127),(R Z7147 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4755 u8 8) u72 72),Z7850,(R u79 Z344 79)⟩,⟨(R Z1522 u22 22),(R Z5809 u102 102),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2329,(R Z6776 u68 68),Z2329,Z2329⟩,⟨Z3222,(R Z7397 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z682,(R (R (R Z4859 u8 8) u72 72) u102 102),Z682,Z682⟩,⟨Z1810,Z6092,Z1810,Z1810⟩,⟨(R u49 Z2547 49),(R Z6866 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3376,(R Z7607 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z939 u20 20),Z5151,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1939,(R Z6332 u108 108),Z1939,Z1939⟩,⟨(R u127 Z2834 127),(R Z7004 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3641,(R Z7692 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R Z7794 u118 118),(R u1 Z42 1)⟩,⟨Z1388,(R Z5674 u102 102),Z1388,Z1388⟩,⟨Z2153,Z6660,Z2153,Z2153⟩,⟨Z3093,Z7169,Z3093,Z3093⟩⟩,⟨⟨Z455,(R (R (R Z4804 u8 8) u72 72) u102 102),Z455,Z455⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5867,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 Z2359 48),(R Z6810 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3252 127),(R Z7451 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z710,(R (R Z4877 u8 8) u72 72),Z710,Z710⟩,⟨Z1828,Z6140,Z1828,Z1828⟩,⟨(R u113 Z2634 113),Z6890,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3503,(R Z7626 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z1044 u22 22),(R Z5418 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2007,Z6436,Z2007,Z2007⟩,⟨Z2880,(R Z7025 u118 118),Z2880,Z2880⟩,⟨Z3690,Z7714,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4020 u8 8) u72 72),Z7816,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1427,(R Z5724 u102 102),Z1427,Z1427⟩,⟨(R Z2184 u108 108),Z6700,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3124,Z7344,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4823 u8 8) u72 72) u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6010 u68 68) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2399 u102 102),(R Z6829 u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3268 63),(R Z7488 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4901 u8 8) u72 72),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6250,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2681,Z6939,Z2681,Z2681⟩,⟨Z3563,(R Z7647 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),Z5502,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u48 Z2044 48),(R Z6514 u108 108),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2952 113),(R Z7080 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3739,(R Z7732 u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4556 u102 102),(R Z7832 u118 118),(R u65 Z233 65)⟩,⟨Z1494,Z5773,Z1494,Z1494⟩,⟨(R u48 Z2247 48),(R (R Z6726 u68 68) u108 108),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,(R Z7368 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4840 u8 8) u72 72) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),Z6050,(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2515 49),(R (R Z6846 u68 68) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,Z7590,Z3319,Z3319⟩⟩,⟨⟨Z758,Z5127,Z758,Z758⟩,⟨(R Z1920 u102 102),(R Z6286 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),Z6981,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3593,Z7669,Z3593,Z3593⟩⟩,⟨⟨Z1238,(R Z5535 u90 90),Z1238,Z1238⟩,⟨Z2105,(R Z6549 u108 108),Z2105,Z2105⟩,⟨Z2992,Z7122,Z2992,Z2992⟩,⟨Z3794,Z7753,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,Z7778,(R u1 Z18 1)⟩,⟨Z1307,Z5615,Z1307,Z1307⟩,⟨Z2140,Z6616,Z2140,Z2140⟩,⟨(R u127 Z3062 127),Z7154,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4759 u8 8) u72 72) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u86 Z1534 86),(R Z5816 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2342,(R Z6782 u68 68),Z2342,Z2342⟩,⟨(R Z3227 u118 118),(R Z7418 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z691,(R (R Z4863 u8 8) u72 72),Z691,Z691⟩,⟨Z1815,Z6100,Z1815,Z1815⟩,⟨(R u49 Z2596 49),(R Z6871 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3413,Z7612,Z3413,Z3413⟩⟩,⟨⟨(R u84 Z949 84),(R Z5159 u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1943,(R Z6342 u118 118),Z1943,Z1943⟩,⟨(R u127 Z2846 127),(R Z7011 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3649,Z7696,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3979 u8 8) u72 72),Z7799,(R u1 Z90 1)⟩,⟨Z1393,Z5692,Z1393,Z1393⟩,⟨Z2162,Z6672,Z2162,Z2162⟩,⟨Z3097,Z7296,Z3097,Z3097⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4810 u8 8) u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5954 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 Z2363 48),(R Z6814 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3256 127),Z7465,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z716,(R (R Z4883 u8 8) u72 72),Z716,Z716⟩,⟨Z1832,(R Z6152 u108 108),Z1832,Z1832⟩,⟨Z2647,Z6894,Z2647,Z2647⟩,⟨Z3519,(R Z7632 u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u86 Z1051 86),(R Z5430 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2024,(R Z6444 u118 118),Z2024,Z2024⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7030 u108 108),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3701,Z7719,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4044 u8 8) u72 72),Z7820,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5737,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2191,Z6708,Z2191,Z2191⟩,⟨(R u63 Z3128 63),Z7349,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4827 u8 8) u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6020 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6833 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7573 u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z745 79),Z5091,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,Z6258,Z1871,Z1871⟩,⟨(R u84 Z2691 84),Z6959,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3572,Z7651,Z3572,Z3572⟩⟩,⟨⟨Z1168,(R Z5511 u90 90),Z1168,Z1168⟩,⟨(R (R Z2077 u102 102) u112 112),Z6524,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u113 Z2958 113),Z7100,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3760,(R Z7739 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z244,(R Z4612 u102 102),(R Z7836 u108 108),Z244⟩,⟨Z1499,Z5781,Z1499,Z1499⟩,⟨(R u48 Z2259 48),(R Z6730 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3196,Z7377,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4846 u8 8) u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1786,Z6058,Z1786,Z1786⟩,⟨(R u49 Z2521 49),(R (R Z6851 u68 68) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3326,Z7594,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5135,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1927,Z6298,Z1927,Z1927⟩,⟨Z2767,(R Z6987 u108 108),Z2767,Z2767⟩,⟨Z3613,(R Z7678 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z1274,(R Z5544 u90 90),Z1274,Z1274⟩,⟨Z2112,Z6560,Z2112,Z2112⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z7126 u118 118),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,⟨Z3800,Z7758,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7782 u108 108),(R u65 Z28 65)⟩,⟨(R Z1314 u18 18),(R Z5654 u102 102),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2144,(R Z6624 u118 118),Z2144,Z2144⟩,⟨Z3075,(R Z7158 u108 108),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4765 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u86 Z1541 86),Z5838,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2347,(R Z6787 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3233 63),Z7433,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z696,(R (R (R Z4868 u8 8) u72 72) u102 102),Z696,Z696⟩,⟨Z1820,Z6112,Z1820,Z1820⟩,⟨(R u49 Z2609 49),(R (R (R Z6876 u68 68) u108 108) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3452,(R Z7616 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u84 Z953 84),Z5170,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1977,Z6402,Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z7015,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3665,Z7702,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z3993 u8 8) u72 72) u90 90),(R Z7803 u108 108),(R u1 Z102 1)⟩,⟨Z1401,Z5711,Z1401,Z1401⟩,⟨Z2170,(R Z6680 u108 108),Z2170,Z2170⟩,⟨Z3110,Z7323,Z3110,Z3110⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4814 u8 8) u72 72) u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1653 u88 88),(R Z5970 u68 68),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2380,(R Z6818 u68 68),Z2380,Z2380⟩,⟨(R u127 Z3260 127),Z7473,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z720,(R (R Z4888 u8 8) u72 72),Z720,Z720⟩,⟨Z1836,(R Z6162 u118 118),Z1836,Z1836⟩,⟨(R Z2669 u20 20),(R Z6899 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3545,(R Z7638 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u86 Z1058 86),Z5449,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2030,(R Z6474 u108 108),Z2030,Z2030⟩,⟨(R u49 Z2920 49),Z7035,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3708,(R Z7724 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4316 u90 90),(R Z7824 u108 108),(R u1 Z200 1)⟩,⟨Z1447,Z5750,Z1447,Z1447⟩,⟨(R Z2214 u47 47),(R Z6715 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3153 127),Z7355,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4831 u8 8) u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1728,(R Z6026 u68 68),Z1728,Z1728⟩,⟨(R u48 (R Z2475 u47 47) 48),(R (R Z6837 u68 68) u118 118),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u127 Z3292 127),Z7579,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5104 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1894,Z6266,Z1894,Z1894⟩,⟨Z2700,Z6971,Z2700,Z2700⟩,⟨Z3579,Z7657,Z3579,Z3579⟩⟩,⟨⟨(R Z1180 u88 88),(R Z5521 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2081 u72 72) u112 112),Z6532,(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨Z2978,Z7104,Z2978,Z2978⟩,⟨Z3764,Z7745,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4661,(R Z7842 u118 118),(R Z272 u22 22)⟩,⟨Z1504,(R Z5796 u102 102),Z1504,Z1504⟩,⟨Z2303,(R Z6745 u68 68),Z2303,Z2303⟩,⟨Z3201,(R Z7381 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4850 u8 8) u72 72) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1791,Z6068,Z1791,Z1791⟩,⟨(R u113 Z2532 113),(R Z6856 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,Z7598,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5139 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1931,Z6308,Z1931,Z1931⟩,⟨(R Z2777 u22 22),Z6991,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3618,Z7682,Z3618,Z3618⟩⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R (R Z5554 u90 90) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2122,Z6568,Z2122,Z2122⟩,⟨Z3018,Z7131,Z3018,Z3018⟩,⟨Z3814,(R Z7762 u108 108),Z3814,Z3814⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7767,(R u1 Z6 1)⟩,⟨Z1292,(R Z5585 u90 90),Z1292,Z1292⟩,⟨Z2133,Z6592,Z2133,Z2133⟩,⟨(R u127 Z3045 127),Z7142,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4731,(R Z7847 u108 108),(R u79 Z340 79)⟩,⟨Z1513,(R Z5805 u102 102),Z1513,Z1513⟩,⟨Z2326,(R Z6772 u68 68),Z2326,Z2326⟩,⟨Z3215,(R (R Z7390 u108 108) u118 118),Z3215,Z3215⟩⟩,⟨⟨Z669,(R (R Z4856 u8 8) u72 72),Z669,Z669⟩,⟨Z1800,(R Z6084 u108 108),Z1800,Z1800⟩,⟨(R u49 Z2543 49),(R (R Z6861 u68 68) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,Z7604,Z3372,Z3372⟩⟩,⟨⟨Z936,Z5145,Z936,Z936⟩,⟨Z1936,Z6326,Z1936,Z1936⟩,⟨(R u63 Z2814 63),Z6998,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3635,Z7688,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R Z7790 u108 108),(R u1 Z37 1)⟩,⟨Z1364,Z5662,Z1364,Z1364⟩,⟨Z2150,Z6640,Z2150,Z2150⟩,⟨Z3087,(R Z7166 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4801 u8 8) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5851,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2352 48),(R Z6807 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3249 127),Z7446,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z706,(R (R (R Z4874 u8 8) u72 72) u102 102),Z706,Z706⟩,⟨Z1825,Z6130,Z1825,Z1825⟩,⟨(R u113 Z2624 113),(R (R Z6881 u68 68) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,Z7622,Z3498,Z3498⟩⟩,⟨⟨(R u84 (R u82 Z1011 82) 84),Z5185,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R Z2002 u47 47),(R Z6430 u108 108),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u24 Z2872 24),(R Z7020 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3683,(R Z7710 u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4008 u8 8) u72 72),Z7812,(R u65 Z129 65)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5720 u102 102),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2181,Z6692,Z2181,Z2181⟩,⟨(R Z3121 u108 108),(R Z7338 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4819 u8 8) u72 72) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1659,(R Z5990 u68 68),Z1659,Z1659⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6825 u68 68),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3265 63),Z7483,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4895 u8 8) u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1850,Z6236,Z1850,Z1850⟩,⟨Z2678,(R Z6927 u108 108),Z2678,Z2678⟩,⟨Z3555,Z7643,Z3555,Z3555⟩⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),Z5463,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u48 Z2038 48),Z6494,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2943 113),Z7067,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3730,Z7729,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4419 u90 90),Z7829,(R u65 Z226 65)⟩,⟨Z1471,Z5766,Z1471,Z1471⟩,⟨(R Z2240 u108 108),(R Z6723 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),(R Z7365 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R Z4837 u8 8) u72 72),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1737,Z6040,Z1737,Z1737⟩,⟨(R u49 Z2509 49),(R (R Z6843 u68 68) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3316 u112 112),Z7587,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5114 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1917,Z6282,Z1917,Z1917⟩,⟨(R u113 Z2739 113),Z6978,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3587,Z7666,Z3587,Z3587⟩⟩,⟨⟨(R u24 (R (R (R Z1208 u8 8) u20 20) u22 22) 24),(R Z5531 u90 90),(R u24 (R (R (R Z1208 u8 8) u20 20) u22 22) 24),(R u24 (R (R (R Z1208 u8 8) u20 20) u22 22) 24)⟩,⟨Z2095,Z6542,Z2095,Z2095⟩,⟨Z2987,Z7119,Z2987,Z2987⟩,⟨Z3773,Z7750,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3849,Z7773,(R u1 Z10 1)⟩,⟨Z1300,Z5605,Z1300,Z1300⟩,⟨Z2137,Z6608,Z2137,Z2137⟩,⟨(R u127 Z3056 127),Z7149,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4756 u8 8) u72 72),(R Z7851 u118 118),(R u79 Z346 79)⟩,⟨(R u86 Z1528 86),(R Z5810 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2330,(R (R Z6777 u68 68) u118 118),Z2330,Z2330⟩,⟨(R Z3224 u118 118),Z7413,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z688,(R (R Z4860 u8 8) u72 72),Z688,Z688⟩,⟨Z1812,(R Z6094 u118 118),Z1812,Z1812⟩,⟨(R u49 Z2549 49),(R (R Z6867 u68 68) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,Z7608,Z3378,Z3378⟩⟩,⟨⟨(R Z940 u20 20),Z5155,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1940,Z6336,Z1940,Z1940⟩,⟨(R u127 Z2837 127),Z7006,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3642,Z7693,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,Z7795,(R u1 Z44 1)⟩,⟨Z1389,(R Z5677 u102 102),Z1389,Z1389⟩,⟨Z2154,Z6664,Z2154,Z2154⟩,⟨Z3094,(R Z7170 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z459,(R (R Z4806 u8 8) u72 72),Z459,Z459⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5868,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 Z2360 48),(R Z6811 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3253 127),(R Z7456 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z712,(R (R Z4880 u8 8) u72 72),Z712,Z712⟩,⟨Z1829,Z6144,Z1829,Z1829⟩,⟨(R u113 Z2635 113),Z6891,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,Z7627,Z3505,Z3505⟩⟩,⟨⟨(R Z1045 u22 22),(R Z5419 u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2009,Z6438,Z2009,Z2009⟩,⟨Z2891,(R Z7027 u108 108),Z2891,Z2891⟩,⟨Z3694,Z7715,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4028 u8 8) u72 72),(R Z7817 u118 118),(R (R Z163 u8 8) u12 12)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5729,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2186 u108 108),(R Z6702 u118 118),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3125 63),Z7345,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z4824 u8 8) u72 72) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6012 u68 68) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6830 u68 68),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3269 63),Z7568,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4902 u8 8) u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6252,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u84 Z2682 84),(R Z6941 u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3564,Z7648,Z3564,Z3564⟩⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5507,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u48 Z2047 48),Z6518,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2953 113),Z7081,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3756,Z7734,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4593 u102 102),(R Z7833 u108 108),(R u65 Z237 65)⟩,⟨Z1495,Z5774,Z1495,Z1495⟩,⟨(R u48 Z2248 48),(R Z6727 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3187,Z7369,Z3187,Z3187⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4841 u8 8) u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,Z6052,Z1765,Z1765⟩,⟨(R u49 Z2517 49),(R Z6847 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3320,Z7591,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z761 15),Z5128,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1922 u102 102),(R Z6288 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2750 u118 118),Z6982,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3595,Z7670,Z3595,Z3595⟩⟩,⟨⟨Z1259,(R Z5539 u90 90),Z1259,Z1259⟩,⟨Z2107,(R Z6552 u108 108),Z2107,Z2107⟩,⟨Z2994,(R Z7123 u108 108),Z2994,Z2994⟩,⟨Z3795,(R Z7754 u108 108),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,Z7779,(R u65 Z24 65)⟩,⟨(R Z1309 u18 18),Z5650,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2141,Z6618,Z2141,Z2141⟩,⟨(R u127 Z3063 127),Z7155,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4761 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u86 Z1535 86),Z5826,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2343,(R Z6783 u68 68),Z2343,Z2343⟩,⟨(R Z3228 u118 118),Z7422,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z693,(R (R Z4865 u8 8) u72 72),Z693,Z693⟩,⟨Z1817,Z6106,Z1817,Z1817⟩,⟨(R u49 Z2597 49),(R (R Z6872 u68 68) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,(R Z7613 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u84 Z950 84),(R Z5160 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1944,(R Z6344 u118 118),Z1944,Z1944⟩,⟨(R u127 Z2847 127),Z7012,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3651,Z7698,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3980 u8 8) u72 72),Z7800,(R u1 Z91 1)⟩,⟨Z1394,Z5701,Z1394,Z1394⟩,⟨Z2167,(R Z6674 u108 108),Z2167,Z2167⟩,⟨Z3099,Z7300,Z3099,Z3099⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4811 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1606,(R Z5956 u68 68),Z1606,Z1606⟩,⟨(R u48 Z2364 48),(R Z6815 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3257 127),(R Z7469 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z717,(R (R Z4884 u8 8) u72 72),Z717,Z717⟩,⟨Z1833,Z6156,Z1833,Z1833⟩,⟨Z2652,Z6895,Z2652,Z2652⟩,⟨Z3521,Z7633,Z3521,Z3521⟩⟩,⟨⟨(R u86 Z1052 86),Z5431,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2027,Z6448,Z2027,Z2027⟩,⟨(R (R Z2909 u88 88) u118 118),Z7031,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3703,Z7720,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z4048 u8 8) u72 72),(R Z7821 u118 118),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1438 84),Z5741,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2197,(R Z6710 u118 118),Z2197,Z2197⟩,⟨(R u63 Z3140 63),Z7350,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4828 u8 8) u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6021 u68 68) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2465 48),(R (R Z6834 u68 68) u108 108),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u63 Z3273 63),(R Z7576 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5093 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1873,Z6260,Z1873,Z1873⟩,⟨(R u84 Z2692 84),Z6964,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3574,Z7653,Z3574,Z3574⟩⟩,⟨⟨(R Z1176 u88 88),(R Z5515 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R Z6526 u118 118),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨Z2961,Z7101,Z2961,Z2961⟩,⟨Z3761,Z7741,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z247,(R Z4616 u102 102),Z7837,Z247⟩,⟨Z1500,Z5786,Z1500,Z1500⟩,⟨(R Z2266 u12 12),(R Z6737 u68 68),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3197,(R Z7378 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4847 u8 8) u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1787,Z6060,Z1787,Z1787⟩,⟨(R u49 Z2524 49),(R Z6852 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R Z7595 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z787 79),Z5136,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1928,Z6302,Z1928,Z1928⟩,⟨Z2770,Z6988,Z2770,Z2770⟩,⟨Z3614,(R Z7679 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z1277,(R Z5550 u90 90),Z1277,Z1277⟩,⟨Z2113,(R Z6562 u118 118),Z2113,Z2113⟩,⟨(R (R Z3015 u90 90) u114 114),Z7127,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩,⟨Z3810,(R Z7759 u108 108),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,Z7784,(R u65 Z30 65)⟩,⟨Z1341,Z5656,Z1341,Z1341⟩,⟨Z2145,Z6628,Z2145,Z2145⟩,⟨Z3081,Z7160,Z3081,Z3081⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4766 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1542,Z5840,Z1542,Z1542⟩,⟨Z2348,(R (R Z6788 u68 68) u108 108),Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z7434,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z697,(R (R (R Z4869 u8 8) u72 72) u102 102),Z697,Z697⟩,⟨Z1821,Z6120,Z1821,Z1821⟩,⟨(R u49 Z2610 49),(R (R Z6877 u68 68) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,Z7617,Z3456,Z3456⟩⟩,⟨⟨(R Z969 u81 81),Z5173,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1978,Z6410,Z1978,Z1978⟩,⟨Z2855,Z7016,Z2855,Z2855⟩,⟨Z3666,Z7705,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z3995 u8 8) u72 72) u90 90),Z7805,(R u1 Z104 1)⟩,⟨Z1407,Z5715,Z1407,Z1407⟩,⟨Z2171,(R (R Z6682 u108 108) u118 118),Z2171,Z2171⟩,⟨Z3112,Z7325,Z3112,Z3112⟩⟩,⟨⟨Z492,(R (R (R Z4815 u8 8) u72 72) u90 90),Z492,Z492⟩,⟨(R Z1654 u88 88),(R Z5978 u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2381,(R Z6819 u68 68),Z2381,Z2381⟩,⟨(R u127 Z3261 127),Z7476,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z721,(R (R Z4889 u8 8) u72 72),Z721,Z721⟩,⟨Z1837,(R Z6164 u118 118),Z1837,Z1837⟩,⟨(R Z2670 u20 20),Z6900,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3546,Z7639,Z3546,Z3546⟩⟩,⟨⟨(R u86 Z1059 86),Z5451,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2031,(R Z6476 u108 108),Z2031,Z2031⟩,⟨(R u49 Z2921 49),(R Z7036 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3719,(R (R Z7725 u108 108) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4336 u102 102),(R (R Z7825 u108 108) u118 118),(R u1 Z201 1)⟩,⟨Z1452,Z5751,Z1452,Z1452⟩,⟨Z2229,(R Z6719 u68 68),Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R Z7357 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R Z4832 u8 8) u72 72),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1733,(R Z6028 u68 68),Z1733,Z1733⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6838 u68 68),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u127 Z3294 127),Z7581,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5105 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,(R Z6274 u108 108),Z1896,Z1896⟩,⟨(R u49 Z2706 49),Z6972,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3581,Z7660,Z3581,Z3581⟩⟩,⟨⟨Z1181,(R Z5522 u90 90),Z1181,Z1181⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),Z6534,(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨Z2980,Z7106,Z2980,Z2980⟩,⟨Z3765,(R Z7746 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u22 22),Z4672,(R Z7843 u108 108),(R (R Z273 u8 8) u22 22)⟩,⟨Z1506,(R Z5797 u102 102),Z1506,Z1506⟩,⟨Z2304,(R (R Z6746 u68 68) u118 118),Z2304,Z2304⟩,⟨Z3203,Z7382,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4851 u8 8) u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1796,Z6070,Z1796,Z1796⟩,⟨(R u113 Z2534 113),(R Z6857 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,Z7599,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5140,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,Z6310,Z1932,Z1932⟩,⟨(R Z2778 u22 22),Z6993,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3619,(R Z7683 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R (R Z5556 u90 90) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2125,Z6572,Z2125,Z2125⟩,⟨(R u63 Z3024 63),(R Z7132 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3816,Z7763,Z3816,Z3816⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30949 ok30949)
