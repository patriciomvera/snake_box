import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s25861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597560) (lf 57349) (lf 57349)) (node (lf 11074289796) (lf 1135039055815114796) (lf 11074289796) (lf 11074289796)) (node (lf 16309248211) (lf 6567779555349635563528) (lf 16309248211) (lf 16309248211)) (node (lf 141304224719085) (lf 990902974870536240) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1006739467) (lf 79167790186512) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446929) (lf 1062972116733624328) (lf 62126769446929) (lf 62126769446929)) (node (lf 876647) (lf 8707691942095406694412) (lf 876647) (lf 876647)) (lf 3424537)) (node (node (lf 5570453523) (lf 138546786959384) (lf 5570453523) (lf 5570453523)) (node (lf 11584834533905444192282) (lf 1004418176631062564) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16175145189) (lf 1044916484390387732) (lf 16175145189) (lf 16175145189)) (lf 3359055)) (node (node (lf 10478164980977407000588) (lf 12214796342) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15637995657) (lf 1004411580903374904) (lf 15637995657) (lf 15637995657)) (node (lf 140753663525096) (lf 990883183661023270) (lf 140753663525096) (lf 140753663525096)) (lf 107212047745040))) (node (node (node (lf 1597587) (lf 13087014956) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 981880382721572910) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443482261) (lf 828737103596027912) (lf 16443482261) (lf 16443482261)) (node (lf 2105591) (lf 9002893911361545863218) (lf 2105591) (lf 2105591))) (node (node (lf 24740957921293) (lf 138548129792016) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273685835922) (lf 1004413776973873164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925283) (lf 9003056020057410568204) (lf 1925283) (lf 1925283)) (lf 3227941)) (node (node (lf 1946329093) (lf 10469687324) (lf 1946329093) (lf 1946329093)) (node (lf 16913006778) (lf 1004411579695415334) (lf 16913006778) (lf 16913006778)) (node (lf 68726792478765) (lf 8707628904894762926116) (lf 68726792478765) (lf 68726792478765)) (lf 3490145)) (node (node (lf 270359) (lf 138552290541646) (lf 270359) (lf 270359)) (node (lf 1053962173196812426) (lf 1062972120760156228) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389566579) (lf 909820588183650346) (lf 8389566579) (lf 8389566579)) (lf 10939105304))) (node (node (node (lf 10000375941) (lf 95668451344430) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 105561170116672) (lf 59926403964965) (lf 59926403964965)) (node (lf 9224371956933029609626) (lf 7231862344203410636812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 8117477220718175928376) (lf 8658067569) (lf 8658067569))) (node (node (lf 5301723143) (lf 864770301345923088) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 122605479002132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443580645) (lf 9002758786880050085908) (lf 16443580645) (lf 16443580645)) (lf 3211569)) (node (node (lf 31337759285257) (lf 1134992876326191132) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705568800) (lf 1004423674591936554) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211047) (lf 801730898994544676) (lf 7584211047) (lf 7584211047)) (lf 3457393)) (node (node (lf 1826967) (lf 864786790262095916) (lf 1826967) (lf 1826967)) (node (lf 6241787917) (lf 1062972121162809418) (lf 6241787917) (lf 6241787917)) (node (lf 135805928259766) (lf 9002920928561263624234) (lf 135805928259766) (lf 135805928259766)) (lf 878304192388087836))) (node (node (node (lf 11208351879) (lf 107215269593152) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 1004393985495842824) (lf 131403384971407) (lf 131403384971407)) (node (lf 16980353181) (lf 828739301008605196) (lf 16980353181) (lf 16980353181)) (node (lf 3227907) (lf 9003056050843736145988) (lf 3227907) (lf 3227907))) (node (node (lf 44531361882121) (lf 12885426200) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655833) (lf 1099000914557960212) (lf 3825655833) (lf 3825655833)) (node (lf 6912794663) (lf 801722102901522452) (lf 6912794663) (lf 6912794663)) (lf 3375425)) (node (node (lf 10537361555) (lf 14630469676) (lf 10537361555) (lf 10537361555)) (node (lf 1876165) (lf 129755190755376) (lf 1876165) (lf 1876165)) (node (lf 62129856946225) (lf 9002902910864219226148) (lf 62129856946225) (lf 62129856946225)) (lf 3441021)) (node (node (lf 12953329821) (lf 105561169854508) (lf 12953329821) (lf 12953329821)) (node (lf 1071978770998018190) (lf 1099005865245966440) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315739) (lf 891813885987192880) (lf 16846315739) (lf 16846315739)) (lf 13087653934)))) (node (node (node (node (lf 1138821) (lf 16913031292) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 7600923345159537033262) (lf 1368103) (lf 1368103)) (node (lf 1728709) (lf 765686706665242632) (lf 1728709) (lf 1728709)) (node (lf 16980549853) (lf 127550328799280) (lf 16980549853) (lf 16980549853))) (node (node (lf 5033517067) (lf 85771570872336) (lf 5033517067) (lf 5033517067)) (node (lf 11216124835161333678096) (lf 860277698176778252) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 106994141370981130044981282) (lf 8117450174931155845132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389)) (node (node (lf 14161191059) (lf 105559559241752) (lf 14161191059) (lf 14161191059)) (node (lf 12550824107) (lf 1044957720103157796) (lf 12550824107) (lf 12550824107)) (node (lf 7315742763) (lf 8707908119275567382548) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 10537361549) (lf 12483231802) (lf 10537361549) (lf 10537361549)) (node (lf 1908873) (lf 1004423675531460664) (lf 1908873) (lf 1908873)) (node (lf 7718199347) (lf 9002812839971183280166) (lf 7718199347) (lf 7718199347)) (lf 864780748316999696))) (node (node (node (lf 1409359877) (lf 8053424163) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 1135002771931267118) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12618104422856248573974) (lf 9003074032256896827400) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056439) (lf 9003001997752602951730) (lf 2056439) (lf 2056439))) (node (node (lf 86321394720907) (lf 981863889644126224) (lf 86321394720907) (lf 86321394720907)) (node (lf 3422855189) (lf 1004423672578670604) (lf 3422855189) (lf 3422855189)) (node (lf 1876069) (lf 738671705970737172) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 85771907383428) (lf 10469965852) (lf 85771907383428) (lf 85771907383428)) (node (lf 16913006748) (lf 1004423674323501094) (lf 16913006748) (lf 16913006748)) (node (lf 68726792429613) (lf 882795691481890852) (lf 68726792429613) (lf 68726792429613)) (lf 3195235)) (node (node (lf 188431) (lf 16912449622) (lf 188431) (lf 188431)) (node (lf 7315529803) (lf 122608834707526) (lf 7315529803) (lf 7315529803)) (node (lf 13724936103172250681444) (lf 1062942977795948586) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 119859854393368))) (node (node (node (lf 13221798021) (lf 927843788759089210) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 113256140816462) (lf 59926672416781) (lf 59926672416781)) (node (lf 68725987057755) (lf 8707601870102859120652) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034785) (lf 1062950674377605176) (lf 8658034785) (lf 8658034785))) (node (node (lf 11745239183) (lf 1080943082923098128) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 882810540257738772) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906676933) (lf 9002776801278559600660) (lf 15906676933) (lf 15906676933)) (lf 3391797)) (node (node (lf 10330428900450345598984) (lf 783712105122873372) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1153027620231119008) (lf 122607492284464) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194347) (lf 7305739405685070168100) (lf 16175194347) (lf 16175194347)) (lf 3277173)) (node (node (lf 1318945) (lf 1080959575597105196) (lf 1318945) (lf 1318945)) (node (lf 7315431437) (lf 127558314950736) (lf 7315431437) (lf 7315431437)) (node (lf 13872528070710259515448) (lf 1098971775352045610) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 927848736091652124))) (node (node (node (lf 13356032135) (lf 1080977171206242382) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 1004400582565707784) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778331) (lf 990868890009862156) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 1062960569982255178) (lf 3178761) (lf 3178761))) (node (node (lf 82209907429036952849072140) (lf 16107044888) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 66524279136281) (lf 105014366699556) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911047) (lf 7453313349478921994260) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 12550627475) (lf 16912449580) (lf 12550627475) (lf 12550627475)) (node (lf 56630687948871) (lf 860288695843356722) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129722695729) (lf 990882084149657636) (lf 62129722695729) (lf 62129722695729)) (lf 3383707)) (node (node (lf 303139) (lf 113257751363628) (lf 303139) (lf 303139)) (node (lf 5436465169) (lf 6051162634893771505672) (lf 5436465169) (lf 5436465169)) (node (lf 16846119099) (lf 1044936275599491120) (lf 16846119099) (lf 16846119099)) (lf 12886237248)))) (node (node (node (node (lf 1138823) (lf 105564055535660) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 8855301942174068244526) (lf 100617059360903) (lf 100617059360903)) (node (lf 16443400341) (lf 909801896485978120) (lf 16443400341) (lf 16443400341)) (node (lf 1056887) (lf 1062970465587003440) (lf 1056887) (lf 1056887))) (node (node (lf 13624254603) (lf 100065222246416) (lf 13624254603) (lf 13624254603)) (node (lf 102816619585683) (lf 122604942131212) (lf 102816619585683) (lf 102816619585683)) (node (lf 1876163) (lf 8117477196528920117260) (lf 1876163) (lf 1876163)) (lf 3490077)) (node (node (lf 14161240211) (lf 113256140750872) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 1099000915631702052) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906726059) (lf 6567788577942053109796) (lf 15906726059) (lf 15906726059)) (lf 3359067)) (node (node (lf 10805813389) (lf 119859653066816) (lf 10805813389) (lf 10805813389)) (node (lf 58829979639883) (lf 1004411581708681284) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662515) (lf 882796791798988838) (lf 16443662515) (lf 16443662515)) (lf 89619862126608))) (node (node (node (lf 2483134469) (lf 138549404860460) (lf 2483134469) (lf 2483134469)) (node (lf 1053944579064422562) (lf 8855274924974350483510) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033349713947) (lf 7231790286609372577804) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023647) (lf 7305793459875714990136) (lf 2023647) (lf 2023647))) (node (node (lf 79174300680324) (lf 6862972500923845558288) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852204069) (lf 1099000914021089292) (lf 7852204069) (lf 7852204069)) (node (lf 7047258149) (lf 738671708118220820) (lf 7047258149) (lf 7047258149)) (lf 3195179)) (node (node (lf 3691192343) (lf 837755296490553372) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 1099000915765919782) (lf 516143) (lf 516143)) (node (lf 1135039063399416036) (lf 945846087204601892) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178857)) (node (node (lf 1319055) (lf 16107044960) (lf 1319055) (lf 1319055)) (node (lf 5033730061) (lf 1098987173548294214) (lf 5033730061) (lf 5033730061)) (node (lf 2023543) (lf 7231952432688632627242) (lf 2023543) (lf 2023543)) (lf 10469269532))) (node (node (node (lf 1543577607) (lf 1135009371618508858) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 131949449314400) (lf 1433647) (lf 1433647)) (node (lf 68725718605853) (lf 747674509326467084) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657838145) (lf 909834882237677636) (lf 8657838145) (lf 8657838145))) (node (node (lf 11745222791) (lf 10469212184) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 122605479264276) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369543845) (lf 81369229557780) (lf 15369543845) (lf 15369543845)) (lf 3424567)) (node (node (lf 1946378251) (lf 8855419025868775440412) (lf 1946378251) (lf 1946378251)) (node (lf 614467) (lf 122608700391472) (lf 614467) (lf 614467)) (node (lf 16040943823) (lf 8707691955289546227748) (lf 16040943823) (lf 16040943823)) (lf 3449251)) (node (node (lf 6509830173) (lf 1080963973643681836) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 1062972121699680338) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 828760191729549360) (lf 2056315) (lf 2056315)) (lf 1080971123422527516))) (node (node (node (lf 9739988966106397196292) (lf 119857706958938) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941189365777) (lf 1004411577682149384) (lf 26941189365777) (lf 26941189365777)) (node (lf 1827023) (lf 8560090967907697573900) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 1062977062656868432) (lf 3375377) (lf 3375377))) (node (node (lf 720655664502898824) (lf 100059182366744) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023577) (lf 860288694903832612) (lf 66524816023577) (lf 66524816023577)) (node (lf 15503777959) (lf 8707691946493453205524) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 14698373275) (lf 119858445107246) (lf 14698373275) (lf 14698373275)) (node (lf 15503843527) (lf 1004411580500721714) (lf 15503843527) (lf 15503843527)) (node (lf 111225898279995991999184976) (lf 8707854084876131860516) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 10939531331)) (node (node (lf 1351843) (lf 131948912230444) (lf 1351843) (lf 1351843)) (node (lf 7584096337) (lf 8707493781512778776584) (lf 7584096337) (lf 7584096337)) (node (lf 14020102025499227619436) (lf 107757508788272) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 1597526)))) (node (node (node (node (lf 1204363) (lf 13086933036) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 927837187193028654) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 2007237) (lf 1098953083654111240) (lf 2007237) (lf 2007237)) (node (lf 1007711) (lf 1099008059235991600) (lf 1007711) (lf 1007711))) (node (node (lf 13624369291) (lf 9664380944) (lf 13624369291) (lf 13624369291)) (node (lf 837769598262853778) (lf 1004403881369075724) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1892547) (lf 1062926485121794060) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 1677893651) (lf 95667980976156) (lf 1677893651) (lf 1677893651)) (node (lf 16980123835) (lf 1004400584578973734) (lf 16980123835) (lf 16980123835)) (node (lf 16846250155) (lf 765702099828031524) (lf 16846250155) (lf 16846250155)) (lf 3375457)) (node (node (lf 14832345237) (lf 138551351017536) (lf 14832345237) (lf 14832345237)) (node (lf 120410416439435) (lf 1004423676336767044) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315699) (lf 1098969576328790054) (lf 16846315699) (lf 16846315699)) (lf 1135014318145765392))) (node (node (node (lf 4630814725) (lf 927848737299611694) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 9298239977124063477814) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510733439179) (lf 6125057699778824273932) (lf 121510733439179) (lf 121510733439179)) (node (lf 1827007) (lf 8560172056890246201400) (lf 1827007) (lf 1827007))) (node (node (lf 1171471) (lf 8855256889685120040976) (lf 1171471) (lf 1171471)) (node (lf 1387172460662915092) (lf 1004393986301149204) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 7852564549) (lf 9002749779680795328532) (lf 7852564549) (lf 7852564549)) (lf 3506477)) (node (node (lf 12282159239) (lf 981870486713892892) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 860288695306485802) (lf 1564847) (lf 1564847)) (node (lf 138554371817700) (lf 1098968476816900132) (lf 138554371817700) (lf 138554371817700)) (lf 3285391)) (node (node (lf 1269903) (lf 138554572243056) (lf 1269903) (lf 1269903)) (node (lf 6241787973) (lf 990902981514461258) (lf 6241787973) (lf 6241787973)) (node (lf 8121147447) (lf 8707746001783609655338) (lf 8121147447) (lf 8121147447)) (lf 89620667007004))) (node (node (node (lf 9597689991) (lf 981891934036115520) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 122608834625599) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8389369885) (lf 765688907835981836) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 1044942872669454404) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 360472) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 1044957719029415956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986815079) (lf 1098959680723877908) (lf 7986815079) (lf 7986815079)) (lf 3391803)) (node (node (lf 3959644171) (lf 12482723884) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 122609640030256) (lf 1663171) (lf 1663171)) (node (lf 16040714415) (lf 8117450188125295378468) (lf 16040714415) (lf 16040714415)) (lf 3219847)) (node (node (lf 4362346513) (lf 105558888153132) (lf 4362346513) (lf 4362346513)) (node (lf 113813078204559) (lf 1062972122370768988) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980599027) (lf 1044932977064558640) (lf 16980599027) (lf 16980599027)) (lf 1335340))) (node (node (node (lf 9731907719) (lf 13087211616) (lf 9731907719) (lf 9731907719)) (node (lf 62125695688721) (lf 1004418174752014344) (lf 62125695688721) (lf 62125695688721)) (node (lf 106390194929471084095471648) (lf 7453313345080875483148) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3522833)) (node (node (lf 87970662154376) (lf 119852807585816) (lf 87970662154376) (lf 87970662154376)) (node (lf 1515702) (lf 1004411579561197604) (lf 1515702) (lf 1515702)) (node (lf 1621357445551800420) (lf 9002893894868871446548) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3162439)) (node (node (lf 10477894764999764770828) (lf 138550143057966) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15637995717) (lf 1062972119552196658) (lf 15637995717) (lf 15637995717)) (node (lf 1153054011731837160) (lf 765703199339659302) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 10939924496)) (node (node (lf 1351717) (lf 131948912312364) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 8707529810309797806088) (lf 1728595) (lf 1728595)) (node (lf 139105067245805) (lf 1098986069003108400) (lf 139105067245805) (lf 139105067245805)) (lf 16107462768))))) (node (node (node (node (node (lf 548869) (lf 16912449571) (lf 548869) (lf 548869)) (node (lf 15302172834) (lf 138546787581996) (lf 15302172834) (lf 15302172834)) (node (lf 14698569875) (lf 738665111048454152) (lf 14698569875) (lf 14698569875)) (node (lf 17249050869) (lf 1062960569982206000) (lf 17249050869) (lf 17249050869))) (node (node (lf 2885787659) (lf 819734300642705424) (lf 2885787659) (lf 2885787659)) (node (lf 11215908654132681342992) (lf 1099000913752653832) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 942183) (lf 9002839847275296391180) (lf 942183) (lf 942183)) (lf 3490073)) (node (node (lf 10134659219) (lf 864786790262095896) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 990896932388569124) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 131957033582820) (lf 1062930883168305172) (lf 131957033582820) (lf 131957033582820)) (lf 3408207)) (node (node (lf 10478164982626875768844) (lf 105565599039546) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1908933) (lf 1004413779926663224) (lf 1908933) (lf 1908933)) (node (lf 1990771) (lf 1062940778772693030) (lf 1990771) (lf 1990771)) (lf 783715955024183312))) (node (node (node (lf 7158066364012550996100) (lf 131952334995500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841543503883) (lf 981880384332185646) (lf 25841543503883) (lf 25841543503883)) (node (lf 16443285653) (lf 1062924286098538504) (lf 16443285653) (lf 16443285653)) (node (lf 2105583) (lf 9002902918560800620594) (lf 2105583) (lf 2105583))) (node (node (lf 1946296333) (lf 783705503087034384) (lf 1946296333) (lf 1946296333)) (node (lf 3825623077) (lf 122604942393356) (lf 3825623077) (lf 3825623077)) (node (lf 1990851) (lf 9003074034455920082956) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 10182728842672787832836) (lf 119857237147676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138551351525532) (lf 1004413778718703654) (lf 138551351525532) (lf 138551351525532)) (node (lf 8389533805) (lf 9002776810074652622884) (lf 8389533805) (lf 8389533805)) (lf 3514795)) (node (node (lf 270351) (lf 786518) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 1098986074036666436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389599349) (lf 93463857463338) (lf 8389599349) (lf 8389599349)) (lf 13086588952))) (node (node (node (lf 11074117765) (lf 107214061633582) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 1135012667535917120) (lf 59926403964941) (lf 59926403964941)) (node (lf 9224371956382669815962) (lf 7453223273088327909388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 8707773031077955321912) (lf 8658067553) (lf 8658067553))) (node (node (lf 5301985295) (lf 8855364976076177129488) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 860285395295158292) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638241477) (lf 765693303735009300) (lf 15638241477) (lf 15638241477)) (lf 3244337)) (node (node (lf 84626873552489231146975240) (lf 7084333436405832597532) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705503264) (lf 1062972119015325738) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7584211023) (lf 8560090981101837107236) (lf 7584211023) (lf 7584211023)) (lf 3482023)) (node (node (lf 1564815) (lf 927837185984806956) (lf 1564815) (lf 1564815)) (node (lf 7315529741) (lf 1099000918181838922) (lf 7315529741) (lf 7315529741)) (node (lf 70926621122665) (lf 990885382684540970) (lf 70926621122665) (lf 70926621122665)) (lf 864780749122306076))) (node (node (node (lf 13355835527) (lf 1135012670153392192) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 860280996443275272) (lf 131403384938639) (lf 131403384938639)) (node (lf 138553297944732) (lf 882782497342357516) (lf 138553297944732) (lf 138553297944732)) (node (lf 3285391) (lf 9003074065242245660740) (lf 3285391) (lf 3285391))) (node (node (lf 44533509398541) (lf 13825064984) (lf 44533509398541) (lf 44533509398541)) (node (lf 8120639543) (lf 860278799299035172) (lf 8120639543) (lf 8120639543)) (node (lf 16040927463) (lf 8560090972305744085012) (lf 16040927463) (lf 16040927463)) (lf 3408193)) (node (node (lf 10537361547) (lf 786476) (lf 10537361547) (lf 10537361547)) (node (lf 1613957) (lf 129757338239024) (lf 1613957) (lf 1613957)) (node (lf 62129856913457) (lf 909817290051633188) (lf 62129856913457) (lf 62129856913457)) (lf 3506557)) (node (node (lf 12953329809) (lf 1135012667535654956) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092016033906830) (lf 1099005867393450088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315707) (lf 909828284765110320) (lf 16846315707) (lf 16846315707)) (lf 12215148598)))) (node (node (node (node (lf 1204357) (lf 107214061027372) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109418018) (lf 864786791738638382) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 2007251) (lf 8707628889501600137224) (lf 2007251) (lf 2007251)) (node (lf 16980484317) (lf 129749620490288) (lf 16980484317) (lf 16980484317))) (node (node (lf 9597722763) (lf 702640709660016656) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1004392886252634124) (lf 1466419) (lf 1466419)) (node (lf 1892581) (lf 8560172032700990390284) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 12013723795) (lf 1080969471201902616) (lf 12013723795) (lf 12013723795)) (node (lf 12550824091) (lf 1062954526426628132) (lf 12550824091) (lf 12550824091)) (node (lf 16040960235) (lf 9003056024455457079316) (lf 16040960235) (lf 16040960235)) (lf 3359063)) (node (node (lf 14832345243) (lf 138550948364346) (lf 14832345243) (lf 14832345243)) (node (lf 127556637982856) (lf 1062972119954849848) (lf 127556637982856) (lf 127556637982856)) (node (lf 16577896691) (lf 7231952430489609371686) (lf 16577896691) (lf 16577896691)) (lf 878307490117713936))) (node (node (node (lf 2483101701) (lf 10939727916) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649227) (lf 1080959576134516782) (lf 102816082649227) (lf 102816082649227)) (node (lf 1794139) (lf 6051198665889813790732) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 8707908135768241799218) (lf 2056431) (lf 2056431))) (node (node (lf 86321394720901) (lf 79171280011280) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852154917) (lf 1044957718492545036) (lf 7852154917) (lf 7852154917)) (node (lf 7315726437) (lf 6789140490831622602772) (lf 7315726437) (lf 7315726437)) (lf 3227943)) (node (node (lf 1237015) (lf 138548935098396) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 1044957720237375526) (lf 532543) (lf 532543)) (node (lf 8389500973) (lf 891802890870849572) (lf 8389500973) (lf 8389500973)) (lf 3260771)) (node (node (lf 86441664369572614215221262) (lf 14630518874) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436432397) (lf 1004418178912763974) (lf 5436432397) (lf 5436432397)) (node (lf 16980549875) (lf 1098971775351783466) (lf 16980549875) (lf 16980549875)) (lf 10939531288))) (node (node (node (lf 7231862348606289805445) (lf 981886984287633466) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 113257751511118) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332555816989) (lf 9002749775282748817420) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034753) (lf 8707854095871248138296) (lf 8658034753) (lf 8658034753))) (node (node (lf 13892722831) (lf 79172891050000) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669479) (lf 1004410478975811604) (lf 135802102669479) (lf 135802102669479)) (node (lf 15906676901) (lf 801722100888240148) (lf 15906676901) (lf 15906676901)) (lf 3424565)) (node (node (lf 10330428900450345582600) (lf 8855256896282189807644) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1597507) (lf 105015708942384) (lf 1597507) (lf 1597507)) (node (lf 16175194343) (lf 7453313358275015016484) (lf 16175194343) (lf 16175194343)) (lf 3252619)) (node (node (lf 2214830105) (lf 95665565057068) (lf 2214830105) (lf 2214830105)) (node (lf 7315628045) (lf 129757338239056) (lf 7315628045) (lf 7315628045)) (node (lf 13872496543863466164280) (lf 8707854088174666743850) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 981874339434151964))) (node (node (node (lf 1122313) (lf 1135020366734786638) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 882810539452432392) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778327) (lf 1044912086343614476) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 8707854105766852788298) (lf 3211529) (lf 3211529))) (node (node (lf 79724190736521) (lf 983064) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543129) (lf 122606552743972) (lf 4362543129) (lf 4362543129)) (node (lf 16040911015) (lf 828743700665794580) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 14698111123) (lf 102266258800686) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 882810542271004722) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129722499121) (lf 1044925280483409956) (lf 62129722499121) (lf 62129722499121)) (lf 3441023)) (node (node (lf 319523) (lf 1135020364117164076) (lf 319523) (lf 319523)) (node (lf 62128917192783) (lf 6272523563778688778248) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298289549712696230074) (lf 1062950674377408560) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 13087801408)))) (node (node (node (node (lf 1204359) (lf 107215269134380) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 864786794020339758) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810629) (lf 74772159791112) (lf 1810629) (lf 1810629)) (node (lf 1056879) (lf 1098999263142838320) (lf 1056879) (lf 1056879))) (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 860285394758287372) (lf 133603213631667) (lf 133603213631667)) (node (lf 1876131) (lf 8707773006888699510796) (lf 1876131) (lf 1876131)) (lf 3522845)) (node (node (lf 14161436819) (lf 1080977167783411736) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 1004396186532397094) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040943819) (lf 6789149506826970382372) (lf 16040943819) (lf 16040943819)) (lf 3391835)) (node (node (lf 14832378013) (lf 12885688384) (lf 14832378013) (lf 14832378013)) (node (lf 50033081278475) (lf 909834889686761540) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880275) (lf 909818389563260966) (lf 16577880275) (lf 16577880275)) (lf 1080953530431176720))) (node (node (node (lf 4630618117) (lf 864786796906020910) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 864791192066850870) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 67626072694811) (lf 8559955859918876213260) (lf 67626072694811) (lf 67626072694811)) (node (lf 2023615) (lf 7453367412465659838520) (lf 2023615) (lf 2023615))) (node (node (lf 85771571798154) (lf 7084333429808762830864) (lf 85771571798154) (lf 85771571798154)) (node (lf 7852204053) (lf 860277698713649172) (lf 7852204053) (lf 7852204053)) (node (lf 7852630117) (lf 8117306064141126238228) (lf 7852630117) (lf 7852630117)) (lf 3375405)) (node (node (lf 5838675991) (lf 864776894657429532) (lf 5838675991) (lf 5838675991)) (node (lf 1581247) (lf 105014769352746) (lf 1581247) (lf 1581247)) (node (lf 1135039063399416036) (lf 990882084149395492) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211625)) (node (node (lf 1564833) (lf 983136) (lf 1564833) (lf 1564833)) (node (lf 7315628107) (lf 1099000917913403462) (lf 7315628107) (lf 7315628107)) (node (lf 8121147507) (lf 828755795293700138) (lf 8121147507) (lf 8121147507)) (lf 10940022812))) (node (node (node (lf 2617319431) (lf 927847087293972544) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 1135039055815114848) (lf 26941189349415) (lf 26941189349415)) (node (lf 8389402717) (lf 8707610877302113878028) (lf 8389402717) (lf 8389402717)) (node (lf 17249050865) (lf 8117477227315245695044) (lf 17249050865) (lf 17249050865))) (node (node (lf 13892706439) (lf 85764859985944) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 1004418175557320724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003074085041038983332) (lf 990873288056373268) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506487)) (node (node (lf 3959660571) (lf 1080949680529866780) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 122608834625584) (lf 680003) (lf 680003)) (node (lf 16040943791) (lf 9002839860469435924516) (lf 16040943791) (lf 16040943791)) (lf 3506553)) (node (node (lf 2214797329) (lf 102261024309292) (lf 2214797329) (lf 2214797329)) (node (lf 44535523139655) (lf 1099000918718709842) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389615707) (lf 882803388063301680) (lf 8389615707) (lf 8389615707)) (lf 107212853674012))) (node (node (node (lf 1188959098322862084) (lf 119859854639194) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 62125695688749) (lf 909832137216704520) (lf 62125695688749) (lf 62125695688749)) (node (lf 12987084341976450695248) (lf 8707664920497642422284) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3408145)) (node (node (lf 79724123619464) (lf 102258474057752) (lf 79724123619464) (lf 79724123619464)) (node (lf 12886417590) (lf 1004403882979688484) (lf 12886417590) (lf 12886417590)) (node (lf 1908841) (lf 9002839851673342902292) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 8043618171440365453450) (lf 11677728814) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13893165191) (lf 990896933328093234) (lf 13893165191) (lf 13893165191)) (node (lf 111225898279995991998988336) (lf 8707908128071660404772) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 734172510832263184)) (node (node (lf 1368227) (lf 8053768236) (lf 1368227) (lf 1368227)) (node (lf 6510223377) (lf 6051198663690790535176) (lf 6510223377) (lf 6510223377)) (node (lf 14020102025499227619420) (lf 990899676335603760) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 14631329882)))) (node (node (node (node (lf 1335435) (lf 119857706909740) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 927837188803641390) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613973) (lf 8560090965708674318344) (lf 1613973) (lf 1613973)) (node (lf 974959) (lf 8707691962986127622194) (lf 974959) (lf 974959))) (node (node (lf 13624500363) (lf 9664462864) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322978) (lf 882810539720867852) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1892515) (lf 1098955282677628940) (lf 1892515) (lf 1892515)) (lf 3522847)) (node (node (lf 1946329107) (lf 102265050841116) (lf 1946329107) (lf 1946329107)) (node (lf 16980074653) (lf 860288695038050342) (lf 16980074653) (lf 16980074653)) (node (lf 15772246187) (lf 6567806592340562624548) (lf 15772246187) (lf 15772246187)) (lf 3408225)) (node (node (lf 14832345229) (lf 13825212494) (lf 14832345229) (lf 14832345229)) (node (lf 1053962173398212802) (lf 1044942878508122180) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16309182643) (lf 828755793683021866) (lf 16309182643) (lf 16309182643)) (lf 107212852920344))) (node (node (node (lf 9463472261) (lf 95668451147822) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1080966173204283450) (lf 26941055131661) (lf 26941055131661)) (node (lf 9224371956933029675210) (lf 6272631652368769122316) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 8707746009480191049784) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3154255887) (lf 819734305072136208) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 860280997248581652) (lf 1499191) (lf 1499191)) (node (lf 7852564517) (lf 747678905225494548) (lf 7852564517) (lf 7852564517)) (lf 3359023)) (node (node (lf 100065692762246) (lf 85768349777948) (lf 100065692762246) (lf 100065692762246)) (node (lf 1581121) (lf 882810541734133802) (lf 1581121) (lf 1581121)) (node (lf 138554573168868) (lf 6789203550022498926628) (lf 138554573168868) (lf 138554573168868)) (lf 3375473)) (node (node (lf 1564827) (lf 16912449656) (lf 1564827) (lf 1564827)) (node (lf 7315529797) (lf 1004423676739420234) (lf 7315529797) (lf 7315529797)) (node (lf 7986667575) (lf 9002893906963499352106) (lf 7986667575) (lf 7986667575)) (lf 107212853051420))) (node (node (node (lf 10134560903) (lf 105564055797824) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943849737030778894) (lf 1004379691844468744) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16980353243) (lf 8707628891700623392780) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 1062957271447371844) (lf 3187075) (lf 3187075))) (node (node (lf 26939175854093) (lf 11677319192) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653868811560468630) (lf 1062954525352886292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274567) (lf 6789203541226405904404) (lf 7047274567) (lf 7047274567)) (lf 3506491)) (node (node (lf 6107127819) (lf 12885426220) (lf 6107127819) (lf 6107127819)) (node (lf 1728707) (lf 120959097602096) (lf 1728707) (lf 1728707)) (node (lf 8855513644349823500462) (lf 8560172045895129923620) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375485)) (node (node (lf 6509830161) (lf 981890277923356716) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998051014) (lf 1099000919389798492) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980599019) (lf 1062947375842476080) (lf 16980599019) (lf 16980599019)) (lf 548908))) (node (node (node (lf 9731907717) (lf 138549404860512) (lf 9731907717) (lf 9731907717)) (node (lf 35737416605713) (lf 990896930509520904) (lf 35737416605713) (lf 35737416605713)) (node (lf 12987084341976450596896) (lf 828739302619283468) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326229)) (node (node (lf 1204243) (lf 6442811416) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 1004413778584485924) (lf 12886417590) (lf 12886417590)) (node (lf 1621361843598311524) (lf 9002902902068126203924) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3211591)) (node (node (lf 85837127537679366701088780) (lf 105565330604086) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13356277897) (lf 1098983324385181746) (lf 13356277897) (lf 13356277897)) (node (lf 132507124990184) (lf 828753594659766310) (lf 132507124990184) (lf 132507124990184)) (lf 9664225296)) (node (node (lf 3020201989) (lf 8053850156) (lf 3020201989) (lf 3020201989)) (node (lf 50033618214931) (lf 9002677715489687502856) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599029) (lf 108857020432432) (lf 16980599029) (lf 16980599029)) (lf 16107044931))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16912769148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 837765194645454894) (lf 125355399856260) (lf 125355399856260)) (node (lf 1089990970752647314) (lf 8707601867903835865096) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17249050861) (lf 115454224498736) (lf 17249050861) (lf 17249050861))) (node (node (lf 2885804043) (lf 864770297587499024) (lf 2885804043) (lf 2885804043)) (node (lf 11216124835161333678124) (lf 860268902083624972) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 843843) (lf 7453367388276404027404) (lf 843843) (lf 843843)) (lf 3522841)) (node (node (lf 10403094675) (lf 864791188308672536) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 1004423674189283364) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925227) (lf 1098959680724140052) (lf 1925227) (lf 1925227)) (lf 3457359)) (node (node (lf 86322065875085) (lf 12483035194) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613961) (lf 105015709139000) (lf 1613961) (lf 1613961)) (node (lf 7852679251) (lf 1098969576328527910) (lf 7852679251) (lf 7852679251)) (lf 878297594512916496))) (node (node (node (lf 1089541) (lf 131948912074796) (lf 1089541) (lf 1089541)) (node (lf 58827026554891) (lf 1080959575597514798) (lf 58827026554891) (lf 58827026554891)) (node (lf 1098999269451923604) (lf 8707908112678497615880) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2105567) (lf 9002920932959310135346) (lf 2105567) (lf 2105567))) (node (node (lf 3020038157) (lf 864770297587662864) (lf 3020038157) (lf 3020038157)) (node (lf 3825623061) (lf 1004418175020449804) (lf 3825623061) (lf 3825623061)) (node (lf 1990819) (lf 6125057704176870785044) (lf 1990819) (lf 1990819)) (lf 3326245)) (node (node (lf 10537312403) (lf 10469769244) (lf 10537312403) (lf 10537312403)) (node (lf 138551351525532) (lf 122606687223846) (lf 138551351525532) (lf 138551351525532)) (node (lf 68727060930605) (lf 801730896981262372) (lf 68727060930605) (lf 68727060930605)) (lf 3539297)) (node (node (lf 221207) (lf 16107044950) (lf 221207) (lf 221207)) (node (lf 5436432453) (lf 1099000917779185732) (lf 5436432453) (lf 5436432453)) (node (lf 8121131109) (lf 990885382684278826) (lf 8121131109) (lf 8121131109)) (lf 10939449368))) (node (node (node (lf 13221601413) (lf 864793393975787578) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1080969471739166784) (lf 26941055082509) (lf 26941055082509)) (node (lf 1810525) (lf 738667310071709708) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 990893079265935416) (lf 8658067521) (lf 8658067521))) (node (node (lf 9731956875) (lf 927820696129224720) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 1004400583371014164) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638241445) (lf 6567806583544469602324) (lf 15638241445) (lf 15638241445)) (lf 3309873)) (node (node (lf 10330428900450345598996) (lf 7600842270470639566876) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526433) (lf 1099000916034355242) (lf 12953526433) (lf 12953526433)) (node (lf 7584210991) (lf 9002812838871671652388) (lf 7584210991) (lf 7584210991)) (lf 3506545)) (node (node (lf 1826959) (lf 95663283355692) (lf 1826959) (lf 1826959)) (node (lf 7315628101) (lf 122610311200848) (lf 7315628101) (lf 7315628101)) (node (lf 66528306077753) (lf 1044928579018293290) (lf 66528306077753) (lf 66528306077753)) (lf 878307490923020316))) (node (node (node (lf 11208417415) (lf 1135014321366990912) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 122604673695752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1826911) (lf 909804095509233676) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 990902974870585418) (lf 3293443) (lf 3293443))) (node (node (lf 44533509398537) (lf 14630469656) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558553) (lf 1004393987374891044) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577798375) (lf 8707664924895688933396) (lf 16577798375) (lf 16577798375)) (lf 3440961)) (node (node (lf 12550643867) (lf 16107044908) (lf 12550643867) (lf 12550643867)) (node (lf 15369543813) (lf 134153237332016) (lf 15369543813) (lf 15369543813)) (node (lf 70926084186217) (lf 8117477209723059650596) (lf 70926084186217) (lf 70926084186217)) (lf 3539325)) (node (node (lf 105563922071696) (lf 113256140750892) (lf 105563922071696) (lf 105563922071696)) (node (lf 6510223439) (lf 1099008066416705644) (lf 6510223439) (lf 6510223439)) (node (lf 16846250203) (lf 101160438923312) (lf 16846250203) (lf 16846250203)) (lf 12483584058)))) (node (node (node (node (lf 1335429) (lf 102265520603180) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 8043645202929371578414) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728661) (lf 801715503818473480) (lf 1728661) (lf 1728661)) (node (lf 9445872513900345131228) (lf 134148203872304) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10403029131) (lf 9664036880) (lf 10403029131) (lf 10403029131)) (node (lf 3959873587) (lf 1004393985764278284) (lf 3959873587) (lf 3959873587)) (node (lf 1925349) (lf 8707745985290935238668) (lf 1925349) (lf 1925349)) (lf 3440925)) (node (node (lf 14161207443) (lf 105561169854488) (lf 14161207443) (lf 14161207443)) (node (lf 12550758555) (lf 1062972118612672548) (lf 12550758555) (lf 12550758555)) (node (lf 16846266603) (lf 9003074038853966594068) (lf 16846266603) (lf 16846266603)) (lf 3424599)) (node (node (lf 88521223348365) (lf 113262583201856) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 1098983324787834936) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 828753596270444582) (lf 16846332147) (lf 16846332147)) (lf 927831143100301328))) (node (node (node (lf 4630585349) (lf 8053612588) (lf 4630585349) (lf 4630585349)) (node (lf 129205167055019) (lf 9298239972726016966702) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133398278219) (lf 666609713886167052) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 9003056040948131495986) (lf 2056383) (lf 2056383))) (node (node (lf 702640716170477700) (lf 1080943082922672144) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852154901) (lf 1062972117002059788) (lf 7852154901) (lf 7852154901)) (node (lf 7852597349) (lf 7231862348601457147924) (lf 7852597349) (lf 7852597349)) (lf 3326247)) (node (node (lf 1677910035) (lf 783712100156801052) (lf 1677910035) (lf 1677910035)) (node (lf 516155) (lf 1062972118746890278) (lf 516155) (lf 516155)) (node (lf 139104396091627) (lf 909817289648767012) (lf 139104396091627) (lf 139104396091627)) (lf 3309923)) (node (node (lf 1319067) (lf 131956025983066) (lf 1319067) (lf 1319067)) (node (lf 6241738821) (lf 1004423676470984774) (lf 6241738821) (lf 6241738821)) (node (lf 16980549861) (lf 8707664936990316838954) (lf 16980549861) (lf 16980549861)) (lf 13087014936))) (node (node (node (lf 1105927) (lf 981891933633462330) (lf 1105927) (lf 1105927)) (node (lf 11068262641749675245580) (lf 1080977168320561230) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8389369947) (lf 747674507178983436) (lf 8389369947) (lf 8389369947)) (node (lf 8657969249) (lf 8707908139066776682552) (lf 8657969249) (lf 8657969249))) (node (node (lf 11745222795) (lf 1080943083460100112) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 1004411578487455764) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443547845) (lf 828743699055116308) (lf 16443547845) (lf 16443547845)) (lf 3359031)) (node (node (lf 1269787) (lf 864776896805077020) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 122607894986800) (lf 565315) (lf 565315)) (node (lf 16175194319) (lf 828752496758816804) (lf 16175194319) (lf 16175194319)) (lf 3375481)) (node (node (lf 2214830097) (lf 1135002771930857516) (lf 2214830097) (lf 2214830097)) (node (lf 12249124504285802479628) (lf 134155384815696) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13872528070710259417144) (lf 9003001993354556440618) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 89620667432988))) (node (node (node (lf 13745036271623) (lf 10939531350) (lf 13745036271623) (lf 13745036271623)) (node (lf 8781505959233624260750) (lf 1004410478170505224) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778319) (lf 1062926485121531916) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 1062970465587003472) (lf 3293449) (lf 3293449))) (node (node (lf 88520417976457) (lf 16912449560) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120705081) (lf 860285396368900132) (lf 8120705081) (lf 8120705081)) (node (lf 16577781959) (lf 8117396136133673811988) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 12550627467) (lf 105564793733166) (lf 12550627467) (lf 12550627467)) (node (lf 12027736546106338197510) (lf 1004410480989077554) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 70926084153393) (lf 1062939679261327396) (lf 70926084153393) (lf 70926084153393)) (lf 89619861889040)) (node (node (lf 352291) (lf 119852807929900) (lf 352291) (lf 352291)) (node (lf 53331750412305) (lf 630578717843881992) (lf 53331750412305) (lf 53331750412305)) (node (lf 2072701) (lf 1098979471933243440) (lf 2072701) (lf 2072701)) (lf 13826023502)))) (node (node (node (node (lf 1335431) (lf 113260637044780) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 9298023799943902789678) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 2007261) (lf 990866690986606600) (lf 2007261) (lf 2007261)) (node (lf 1007735) (lf 1062977062656868400) (lf 1007735) (lf 1007735))) (node (node (lf 13624270987) (lf 105562780467216) (lf 13624270987) (lf 13624270987)) (node (lf 133602945163411) (lf 1004400582834143244) (lf 133602945163411) (lf 133602945163411)) (node (lf 1925351) (lf 990868890010124300) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 7748434236364146507923) (lf 131948912312344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 122606686961702) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943787) (lf 747687703466000420) (lf 16040943787) (lf 16040943787)) (lf 3490139)) (node (node (lf 10537312397) (lf 131954281152576) (lf 10537312397) (lf 10537312397)) (node (lf 58829979607051) (lf 1004413780731969604) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577880243) (lf 1044926379995037734) (lf 16577880243) (lf 16577880243)) (lf 1080971122617221136))) (node (node (node (lf 2483200005) (lf 878307492130979886) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 8855364996966898057270) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 104576584825608357357895706) (lf 8707529812508821061644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958111) (lf 882806687403638840) (lf 1958111) (lf 1958111))) (node (node (lf 85771370446980) (lf 8043564121643404345360) (lf 85771370446980) (lf 85771370446980)) (node (lf 7852040213) (lf 1004392886789505044) (lf 7852040213) (lf 7852040213)) (node (lf 7315693637) (lf 8560027921910960783380) (lf 7315693637) (lf 7315693637)) (lf 3440941)) (node (node (lf 5838921751) (lf 927827290380140572) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 122606955397162) (lf 1564859) (lf 1564859)) (node (lf 131957302051044) (lf 1044925280483147812) (lf 131957302051044) (lf 131957302051044)) (lf 3309929)) (node (node (lf 1826977) (lf 16912449632) (lf 1826977) (lf 1826977)) (node (lf 6241738765) (lf 122609103142986) (lf 6241738765) (lf 6241738765)) (node (lf 8121147495) (lf 8707691958588081111082) (lf 8121147495) (lf 8121147495)) (lf 10469531676))) (node (node (node (lf 4764803079) (lf 927848738507571264) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060971) (lf 1135039055815180400) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510321693) (lf 765688905688498188) (lf 6510321693) (lf 6510321693)) (node (lf 17249050817) (lf 8707773037675025088580) (lf 17249050817) (lf 17249050817))) (node (node (lf 13892968591) (lf 864776894657298456) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 990896931314827284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892455) (lf 1044916484390125588) (lf 1892455) (lf 1892455)) (lf 3522871)) (node (node (lf 6107144219) (lf 11677319212) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 111063492804656) (lf 1614019) (lf 1614019)) (node (lf 16040911055) (lf 7453367401470543560740) (lf 16040911055) (lf 16040911055)) (lf 3539321)) (node (node (lf 4362346521) (lf 102262634922028) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929465358) (lf 1044957723861254236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389615675) (lf 97861903990832) (lf 8389615675) (lf 8389615675)) (lf 1134996726765027356))) (node (node (node (lf 1188963496369373188) (lf 1135026963804553306) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416622097) (lf 1004413776705437704) (lf 35737416622097) (lf 35737416622097)) (node (lf 12986944728738600452128) (lf 9002812825677532119052) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3457297)) (node (node (lf 87970662170764) (lf 105557411594264) (lf 87970662170764) (lf 87970662170764)) (node (lf 12886417590) (lf 882810541331480612) (lf 12886417590) (lf 12886417590)) (node (lf 66528037642343) (lf 7453367392674450538516) (lf 66528037642343) (lf 66528037642343)) (lf 3293509)) (node (node (lf 1286173) (lf 131953073193006) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 1044940128856637490) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192107241) (lf 9003056033251550101540) (lf 132507192107241) (lf 132507192107241)) (lf 878287698908119056)) (node (node (lf 1400995) (lf 119853210615852) (lf 1400995) (lf 1400995)) (node (lf 7583965201) (lf 6567707497755597504520) (lf 7583965201) (lf 7583965201)) (node (lf 14020102025499227553884) (lf 1044942872669356080) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 1335392)))) (node (node (node (node (lf 1597579) (lf 119859854393388) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 9298086850338686091310) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2007189) (lf 8707664918298619166728) (lf 2007189) (lf 2007189)) (node (lf 115457138689183988937637950) (lf 9002839868166017318962) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1155085) (lf 131951059927056) (lf 1155085) (lf 1155085)) (node (lf 1089971177395601554) (lf 1004410478438940684) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990891) (lf 8707854071681992327180) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 1946361877) (lf 105563585773596) (lf 1946361877) (lf 1946361877)) (node (lf 16980123805) (lf 1004403883113906214) (lf 16980123805) (lf 16980123805)) (node (lf 1941613) (lf 6789167521225479897124) (lf 1941613) (lf 1941613)) (lf 3440993)) (node (node (lf 8117288054694580748428) (lf 131955220676686) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 981897982089117834) (lf 1044957722250641476) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224480056519836713138) (lf 882798990016774186) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1335320))) (node (node (node (lf 10000343173) (lf 107214061436974) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 105559559422016) (lf 59926672416811) (lf 59926672416811)) (node (lf 8191345281055680184474) (lf 738667307924226060) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105473) (lf 8707755016679445807160) (lf 2105473) (lf 2105473))) (node (node (lf 5301739535) (lf 864770299064221712) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 1004396185324437524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6778560549) (lf 6567788569145960087572) (lf 6778560549) (lf 6778560549)) (lf 3408175)) (node (node (lf 13745439023113) (lf 1080949679992438812) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806208975238511067168) (lf 1004411579963850794) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1957999) (lf 7231925407792333471780) (lf 1957999) (lf 1957999)) (lf 3408241)) (node (node (lf 1826971) (lf 819750793317302316) (lf 1826971) (lf 1826971)) (node (lf 5436383245) (lf 1044946177043005514) (lf 5436383245) (lf 5436383245)) (node (lf 16577880247) (lf 8117477213021594533930) (lf 16577880247) (lf 16577880247)) (lf 878297595318222876))) (node (node (node (lf 11208302727) (lf 107215269396544) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 1004384089891045384) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832853149) (lf 9002776796880513089548) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 8707854102468317904964) (lf 3195139) (lf 3195139))) (node (node (lf 26939175854089) (lf 12214255640) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 1062972117538930708) (lf 1515577) (lf 1515577)) (node (lf 7047274535) (lf 7231925398996240449556) (lf 7047274535) (lf 7047274535)) (lf 3522875)) (node (node (lf 6107389979) (lf 13825065004) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 122610311200816) (lf 1613893) (lf 1613893)) (node (lf 1974385) (lf 8707745998485074772004) (lf 1974385) (lf 1974385)) (lf 3391869)) (node (node (lf 6510092321) (lf 105559559241772) (lf 6510092321) (lf 6510092321)) (node (lf 999912930287337614) (lf 1062977068226936936) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980599003) (lf 1098976173398310960) (lf 16980599003) (lf 16980599003)) (lf 1597484))) (node (node (node (lf 79174032212100) (lf 702640708586242064) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446957) (lf 1004423672310235144) (lf 62126769446957) (lf 62126769446957)) (node (lf 843877) (lf 8117396131735627300876) (lf 843877) (lf 843877)) (lf 3375385)) (node (node (lf 1812111379) (lf 131948911886360) (lf 1812111379) (lf 1812111379)) (node (lf 1573049) (lf 105014366961700) (lf 1573049) (lf 1573049)) (node (lf 1621361844068098148) (lf 9002920916466635718676) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3342663)) (node (node (lf 10478164982626875818004) (lf 12214599734) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1908935) (lf 1099000916571226162) (lf 1908935) (lf 1908935)) (node (lf 140753663541484) (lf 909818389160394790) (lf 140753663541484) (lf 140753663541484)) (lf 13087408144)) (node (node (lf 6778363941) (lf 138546787385388) (lf 6778363941) (lf 6778363941)) (node (lf 12470512451469747699730) (lf 6272631650169745866760) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980599021) (lf 1062958370958917680) (lf 16980599021) (lf 16980599021)) (lf 16107724912))))) (node (node (node (node (node (lf 1106053) (lf 16912449603) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 837765196256067630) (lf 125355399856260) (lf 125355399856260)) (node (lf 1810643) (lf 9002749773083725561864) (lf 1810643) (lf 1810643)) (node (lf 16980549869) (lf 120952453726256) (lf 16980549869) (lf 16980549869))) (node (node (lf 5033385995) (lf 79172890460176) (lf 5033385995) (lf 5033385995)) (node (lf 11216124826914795126800) (lf 1004384090159480844) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 843811) (lf 882782498147827724) (lf 843811) (lf 843811)) (lf 3244315)) (node (node (lf 12013707411) (lf 100063611633688) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 1044940127917113380) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315742795) (lf 8707854076080038838292) (lf 7315742795) (lf 7315742795)) (lf 3490127)) (node (node (lf 10537361557) (lf 131953878499386) (lf 10537361557) (lf 10537361557)) (node (lf 15637979273) (lf 990896933730746424) (lf 15637979273) (lf 15637979273)) (node (lf 7852679219) (lf 8707664934791293583398) (lf 7852679219) (lf 7852679219)) (lf 837759150552727568))) (node (node (node (lf 872488965) (lf 131954482479148) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 95665565466670) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248672278) (lf 9003056017858387312648) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105535) (lf 1098976173398556722) (lf 2105535) (lf 2105535))) (node (node (lf 3020136461) (lf 927820693310373904) (lf 3020136461) (lf 3020136461)) (node (lf 7852204083) (lf 990896930777956364) (lf 7852204083) (lf 7852204083)) (node (lf 8929278100447367282850) (lf 6272631656766815633428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 10537312389) (lf 131951865233436) (lf 10537312389) (lf 10537312389)) (node (lf 16912957596) (lf 1004418176765280294) (lf 16912957596) (lf 16912957596)) (node (lf 7584194605) (lf 828752495148138532) (lf 7584194605) (lf 7584194605)) (lf 3162467)) (node (node (lf 221199) (lf 983126) (lf 221199) (lf 221199)) (node (lf 6241787979) (lf 1004413780866187334) (lf 6241787979) (lf 6241787979)) (node (lf 8389566565) (lf 1044928579018031146) (lf 8389566565) (lf 8389566565)) (lf 13086933016))) (node (node (node (lf 11074183301) (lf 878307492936286266) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 1135012667536113728) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510321755) (lf 8560027917512914272268) (lf 6510321755) (lf 6510321755)) (node (lf 8658034801) (lf 1044936275599687736) (lf 8658034801) (lf 8658034801))) (node (node (lf 9731956871) (lf 9298140877041540218896) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 1004403881905946644) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443613413) (lf 8707628896098669903892) (lf 16443613413) (lf 16443613413)) (lf 3277107)) (node (node (lf 10330428896601853558792) (lf 783712103512260636) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17248559289) (lf 105015306240048) (lf 17248559289) (lf 17248559289)) (node (lf 7449731119) (lf 7231952429390097743908) (lf 7449731119) (lf 7449731119)) (lf 3539313)) (node (node (lf 8191210140627507527822) (lf 95663954444332) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241689613) (lf 127556167467088) (lf 6241689613) (lf 6241689613)) (node (lf 13872528070710259515496) (lf 1062942977796210730) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 927831143905607708))) (node (node (node (lf 13355901063) (lf 113260637192270) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 860285394489851912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 794719) (lf 76971183046668) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 1044946171204337738) (lf 3350935) (lf 3350935))) (node (node (lf 82209907356971112272592904) (lf 786456) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524816023607) (lf 1004396186398179364) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638257831) (lf 7231952420594004721684) (lf 15638257831) (lf 15638257831)) (lf 3473729)) (node (node (lf 14698127515) (lf 983084) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 134155384815664) (lf 1630279) (lf 1630279)) (node (lf 62129722695761) (lf 8707773020082839044132) (lf 62129722695761) (lf 62129722695761)) (lf 3359103)) (node (node (lf 1335331) (lf 1080977167783411756) (lf 1335331) (lf 1335331)) (node (lf 7583965263) (lf 5460866824533992112136) (lf 7583965263) (lf 7583965263)) (node (lf 16846250171) (lf 990893079265738800) (lf 16846250171) (lf 16846250171)) (lf 13087752250)))) (node (node (node (node (lf 1597573) (lf 107214866432044) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 864786792409727022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16443482323) (lf 828737101985349640) (lf 16443482323) (lf 16443482323)) (node (lf 1056891) (lf 1044956066809086000) (lf 1056891) (lf 1056891))) (node (node (lf 11476770955) (lf 95667175669776) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319406406267060242) (lf 105012756086796) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1990885) (lf 909804095912099852) (lf 1990885) (lf 1990885)) (lf 3473693)) (node (node (lf 12013756563) (lf 1135012667535654936) (lf 12013756563) (lf 12013756563)) (node (lf 16845856939) (lf 1098983323445657636) (lf 16845856939) (lf 16845856939)) (node (lf 15906726091) (lf 747687701318516772) (lf 15906726091) (lf 15906726091)) (lf 3539287)) (node (node (lf 10805813397) (lf 12885606464) (lf 10805813397) (lf 10805813397)) (node (lf 6107553867) (lf 1099000916973879352) (lf 6107553867) (lf 6107553867)) (node (lf 16443662547) (lf 7453367402570055188518) (lf 16443662547) (lf 16443662547)) (lf 981874338628845584))) (node (node (node (lf 1409392645) (lf 13087211564) (lf 1409392645) (lf 1409392645)) (node (lf 837765199679471754) (lf 1135002771931463726) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51133398278171) (lf 6789068428839538032652) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023663) (lf 9003074055346641010738) (lf 2023663) (lf 2023663))) (node (node (lf 702640716170477700) (lf 79172890624016) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3825508373) (lf 1098983321835044876) (lf 3825508373) (lf 3825508373)) (node (lf 7047258181) (lf 7305649324896429572116) (lf 7047258181) (lf 7047258181)) (lf 3162411)) (node (node (lf 1677910023) (lf 819740897712635932) (lf 1677910023) (lf 1677910023)) (node (lf 516151) (lf 1098983323579875366) (lf 516151) (lf 516151)) (node (lf 139104396091621) (lf 90165322580004) (lf 139104396091621) (lf 139104396091621)) (lf 3342691)) (node (node (lf 1319063) (lf 138553095848026) (lf 1319063) (lf 1319063)) (node (lf 7315480645) (lf 1062972120894373958) (lf 7315480645) (lf 7315480645)) (node (lf 138554908754148) (lf 9002812842170206535722) (lf 138554908754148) (lf 138554908754148)) (lf 13087211544))) (node (node (node (lf 1006706695) (lf 102265520914490) (lf 1006706695) (lf 1006706695)) (node (lf 11068532859376786292748) (lf 9298239990318203011150) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6241869853) (lf 7231871351402665394188) (lf 6241869853) (lf 6241869853)) (node (lf 8657969217) (lf 891820483728162884) (lf 8657969217) (lf 8657969217))) (node (node (lf 13892706443) (lf 9298239956233342550032) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 1004413777510744084) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443547813) (lf 882786895388868628) (lf 16443547813) (lf 16443547813)) (lf 3408183)) (node (node (lf 1946378259) (lf 9298023790048298139676) (lf 1946378259) (lf 1946378259)) (node (lf 581699) (lf 107764957872176) (lf 581699) (lf 581699)) (node (lf 16175194287) (lf 8560118002699601379364) (lf 16175194287) (lf 16175194287)) (lf 3424633)) (node (node (lf 4362346525) (lf 864791188308672556) (lf 4362346525) (lf 4362346525)) (node (lf 12249124504285802430476) (lf 1004423677276291154) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 13872528070710125199416) (lf 9003074050948594499626) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 107212853477404))) (node (node (node (lf 13745036271621) (lf 131954482479190) (lf 13745036271621) (lf 13745036271621)) (node (lf 35737416622125) (lf 891817738707189768) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827035) (lf 1098955282677366796) (lf 1827035) (lf 1827035)) (node (lf 3326217) (lf 1098999263142838352) (lf 3326217) (lf 3326217))) (node (node (lf 720655664502898824) (lf 95660598984728) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120639513) (lf 1004400584444756004) (lf 8120639513) (lf 8120639513)) (node (lf 16577781927) (lf 8560117993903508357140) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 14698111115) (lf 113261375242286) (lf 14698111115) (lf 14698111115)) (node (lf 12027736550504384708614) (lf 891817741525762098) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454063665) (lf 1098968476817162276) (lf 62129454063665) (lf 62129454063665)) (lf 10939293740)) (node (node (lf 417827) (lf 6443155500) (lf 417827) (lf 417827)) (node (lf 62127843434513) (lf 6789032397843495747592) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727329366109) (lf 909834881834975280) (lf 68727329366109) (lf 68727329366109)) (lf 1335382)))) (node (node (node (node (lf 1597575) (lf 113262784528428) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652258) (lf 8043708253324154880046) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1810581) (lf 1062924286098276360) (lf 1810581) (lf 1810581)) (node (lf 1007727) (lf 1099005860212703280) (lf 1007727) (lf 1007727))) (node (node (lf 11476885643) (lf 113259361976336) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 860288693293219852) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990887) (lf 1044912086343876620) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 1220629) (lf 10469343260) (lf 1220629) (lf 1220629)) (node (lf 12953542813) (lf 860285396503117862) (lf 12953542813) (lf 12953542813)) (node (lf 16846250187) (lf 8707610890496253411364) (lf 16846250187) (lf 16846250187)) (lf 3318163)) (node (node (lf 121506572181645) (lf 12885884992) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314800843) (lf 122608700489796) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 1062940778772955174) (lf 16846315731) (lf 16846315731)) (lf 1134996725959720976))) (node (node (node (lf 4630683653) (lf 927837191689322542) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 1080963974181027894) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104576584825607806998102042) (lf 9002677717688710758412) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1958079) (lf 8117450199120411656248) (lf 1958079) (lf 1958079))) (node (node (lf 85771571798148) (lf 8855220860888101011472) (lf 85771571798148) (lf 85771571798148)) (node (lf 1387172460663029780) (lf 860278798225293332) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 7315693605) (lf 8707601874500905631764) (lf 7315693605) (lf 7315693605)) (lf 3457325)) (node (node (lf 12282159251) (lf 85767678689308) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 860285396771553322) (lf 1564855) (lf 1564855)) (node (lf 138554573168874) (lf 1062939679261065252) (lf 138554573168874) (lf 138554573168874)) (lf 3342697)) (node (node (lf 1269911) (lf 16107110512) (lf 1269911) (lf 1269911)) (node (lf 7315480589) (lf 1004418179181199434) (lf 7315480589) (lf 7315480589)) (node (lf 8121147479) (lf 9002839863767970807850) (lf 8121147479) (lf 8121147479)) (lf 13087506460))) (node (node (node (lf 4765048839) (lf 981890282822516800) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 122606687084582) (lf 61026049810471) (lf 61026049810471)) (node (lf 68725987057693) (lf 6789167508031340363788) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952513) (lf 990899676335702084) (lf 17248952513) (lf 17248952513))) (node (node (lf 7600842263877932630150) (lf 85768349646872) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 1004423673115541524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7449944167) (lf 1062930883168043028) (lf 7449944167) (lf 7449944167)) (lf 3359035)) (node (node (lf 3959644179) (lf 12214255660) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 12818448432) (lf 1630403) (lf 1630403)) (node (lf 16040911023) (lf 882795692287361060) (lf 16040911023) (lf 16040911023)) (lf 3187075)) (node (node (lf 6509830169) (lf 927847081589604396) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929432590) (lf 1062970471157170268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255135803) (lf 990889780730806320) (lf 8255135803) (lf 8255135803)) (lf 360483))) (node (node (node (lf 1188963496839159812) (lf 10939727968) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 62126769446959) (lf 945860934235734024) (lf 62126769446959) (lf 62126769446959)) (node (lf 12987084341976450695200) (lf 7231952416195958210572) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490065)) (node (node (lf 87970662170760) (lf 113254932512792) (lf 87970662170760) (lf 87970662170760)) (node (lf 12886417590) (lf 1004410480049553444) (lf 12886417590) (lf 12886417590)) (node (lf 66528037642341) (lf 8117450179329202356244) (lf 66528037642341) (lf 66528037642341)) (lf 3342661)) (node (node (lf 51129237020685) (lf 11677925422) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630405) (lf 1062954527366152242) (lf 1630405) (lf 1630405)) (node (lf 141303419347177) (lf 9003074047650059616292) (lf 141303419347177) (lf 141303419347177)) (lf 9663963152)) (node (node (lf 1466531) (lf 1080983764853276716) (lf 1466531) (lf 1466531)) (node (lf 62128917192721) (lf 8559955857719852957704) (lf 62128917192721) (lf 62128917192721)) (node (lf 14020102025498824900700) (lf 1062957271447273520) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 1597536)))) (node (node (node (node (lf 1335443) (lf 10939531308) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 95663954772014) (lf 1400875) (lf 1400875)) (node (lf 14832672917) (lf 9002812823478508863496) (lf 14832672917) (lf 14832672917)) (node (lf 2105595) (lf 7453367409167124955186) (lf 2105595) (lf 2105595))) (node (node (lf 24740152582155) (lf 9664659472) (lf 24740152582155) (lf 24740152582155)) (node (lf 1089973376418857106) (lf 1004411577950584844) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925315) (lf 8707908114877520871436) (lf 1925315) (lf 1925315)) (lf 3195173)) (node (node (lf 1677893637) (lf 113260167282716) (lf 1677893637) (lf 1677893637)) (node (lf 12886425756) (lf 1004410480183771174) (lf 12886425756) (lf 12886425756)) (node (lf 8389501035) (lf 765702101975515172) (lf 8389501035) (lf 8389501035)) (lf 3473761)) (node (node (lf 270363) (lf 13825409102) (lf 270363) (lf 270363)) (node (lf 1053955576127045770) (lf 1062957277017636932) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007157) (lf 891806189405732906) (lf 2007157) (lf 2007157)) (lf 1597464))) (node (node (node (lf 11074084997) (lf 1080971124630487086) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1135012667535835200) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224371956933029675162) (lf 6789140486433576091660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067577) (lf 909828285167910968) (lf 8658067577) (lf 8658067577))) (node (node (lf 5301723147) (lf 8855301925681393827856) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 105013292957716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15906709733) (lf 8707610881700160389140) (lf 15906709733) (lf 15906709733)) (lf 3506479)) (node (node (lf 18143619751945) (lf 85769960390684) (lf 18143619751945) (lf 18143619751945)) (node (lf 11806492703664705568816) (lf 1004413778987139114) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7584211051) (lf 7305712384087305895972) (lf 7584211051) (lf 7584211051)) (lf 3441009)) (node (node (lf 1237135) (lf 837765192095219756) (lf 1237135) (lf 1237135)) (node (lf 7315628113) (lf 1044957722653294666) (lf 7315628113) (lf 7315628113)) (node (lf 16577781943) (lf 8707773023381373927466) (lf 16577781943) (lf 16577781943)) (lf 837759151358033948))) (node (node (node (lf 13355786375) (lf 1080971125838446656) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971431) (lf 1004392885984198664) (lf 131403384971431) (lf 131403384971431)) (node (lf 139103053766813) (lf 801717702841729036) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 8707908145663846449220) (lf 3219847) (lf 3219847))) (node (node (lf 26939175837705) (lf 12482723864) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362543159) (lf 1098983322371915796) (lf 4362543159) (lf 4362543159)) (node (lf 7986798663) (lf 7305712375291212873748) (lf 7986798663) (lf 7986798663)) (lf 3350935)) (node (node (lf 85232590957988797898440714) (lf 704556) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1459221259480481796) (lf 127556167467056) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129856946281) (lf 9002893903664964468772) (lf 62129856946281) (lf 62129856946281)) (lf 3416479)) (node (node (lf 10805813393) (lf 1080969471201902636) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998050958) (lf 1062977070374420584) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980598971) (lf 882806686598234160) (lf 16980598971) (lf 16980598971)) (lf 11678277678))) (node (node (node (lf 1138699) (lf 9663873040) (lf 1138699) (lf 1138699)) (node (lf 62125695672337) (lf 1062954524547579912) (lf 62125695672337) (lf 62125695672337)) (node (lf 876645) (lf 8560117989505461846028) (lf 876645) (lf 876645)) (lf 3408153)) (node (node (lf 5570207763) (lf 8053424152) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 122606553006116) (lf 1531963) (lf 1531963)) (node (lf 16175145191) (lf 990873288056635412) (lf 16175145191) (lf 16175145191)) (lf 3391821)) (node (node (lf 10478164982626875817996) (lf 131953610063926) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630345) (lf 1004410481391730744) (lf 1630345) (lf 1630345)) (node (lf 140753663541480) (lf 91264834207782) (lf 140753663541480) (lf 140753663541480)) (lf 89619861700624)) (node (node (lf 10773348923200854310916) (lf 131949449314348) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12470512453668770955282) (lf 738665108900970504) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599005) (lf 111056043720752) (lf 16980599005) (lf 16980599005)) (lf 1335416))))))
set_option maxRecDepth 524288 in
private def p25861 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc161968304860f0cb4183443788d210da213c46b084d10a6235842887af11b41eb43ff86a60ffa7aec46708ed11ce233847288eb119c23a4f3f88de3cfa79bc1dd1e6d3a3e2378e8e9e2f07cc78b4edf89e23b7a100c1f104013bb60ed8eec9eb7078c7794ed986b23b62773c59b1dcd3b2e1ac8eca9d3307dc74c4ebd865a3af2746c1f11d193b361ac8ecc9d9311bc7644e9186723a4273ec45f1cf91ab626886ac9eb3011c39942678672099a136c33904d9080e0f8820287c711c41f1422f83ea08ba119c1f5046508c60fa8230887711bc21d43a386b20e8a1cec35907390e6e1ac839a920f07dc48343dd88e20f721edc47107b50f8623883e085ab0cdc16a42d9866e0b6216dc33705b50c5619a8314843707cc10d421783e6085a10ec1f3043908d60fa8234853307dc14c429d83ee0a72202c35b080908560f9821485a70cdc16942d7866e0b5a150c1f705410a6e0fb829a853f07dc14f423783ea08da1bac35706e90e7e1ac839e87430d641d0444388de110a21fc46f087d10f6237843c888311bc2204f3d86ae3cf27abc4cb1db53c3e0fa8f0e9eab133c7744eb783ee3ada2c0c1f30b013d4e2a7857e9ea303dc7a7c06104313d360a28f4b8e3a1a063a8868084d3085410d84eb04d13d2613280d1019201f27a3c03706bd3d1624b85ae8da31d443684f438a9e15e2102c215042e001c24582049e8314b429784a69e7f05bc74742638c76098c0e34f3d80d213c41ba4f3b81a20334011435f869a0d7a79cc499002e086279bc4670ca211da79ac33901923a42799c1d10e4a05f4349c6ed0d2511ee233847a9e63152c2a484a69e5f1c743a7c7510e9d3cb679688e105ce2372796c2f105d225ea795c79f05e21faa794c4e70a053c9e01e807c809313440244f258c4218a43064f238ca63ae478a84a69e4300fc78fc05d00f93c76007801700f93c6e78a8f169e33004c03e4f1780ba086a78ac4ef09d618ea75cc6531d713c4e39a866d8e2e19b2788c1f309ce085a787c51b013608d2786c63f0b4617ca135c33904d5081e0f884cf040d3c2e25784fa9e0f155c2a984a6845307b404182289e0b3c147838c89075e3272783cf051e0e0eb46464f09895e0d7a783c3b31e0b324c64883c519093c0e1e083bd0756394a5f7cbef181e03846304bef81c603945f74f01808e04a277fc3b50762397237ac7170de93bf626785ae8403010c1004efb898e181c2d7467b8dbe19ea024c0491d0128ce2788a329df312fc27385d89def151419882790176096277ac6410ba6148c22685f50ae61d743af873c9de7032407a4ef18a8a14942b94eef8c8a0d02776c4670c9a0fdc23c4eeb86ae11c41ba40f98a4e148c4fe40f381f206c40794ee983e2011c1024e63819603c2259c4b3097612dc73144b39aba12cc6af4ee78226101215fc32f057d3b9633586f09dc713147404ee186ae018c06a83749dbf0b0c5194edd898a3b6e0218e809db302441ce46bb8ed21aea76bc1b3038603c20bdc46708f205ec76ac71b0d171d7c34545d98bb6176425340b783c6032407b40b38166002405b421983e60862766c091073d28ce0f98a329cd3382c1d78dfe9cb739a472d8ecd1ca139a673483b1075e3262734ce690792323a1a4c33306913b4e26085029da30d5c0f180f700c6032c1ba4ecf82aa10d2766c3b7075e321a1efc47101aa0f7a765c09107413b262f08401087d3b1e7638e5b078e3262763c3c50796321a762cc951cda0f2472b4ec3897e143c29a4ec18dd21c8639187209d7f078c07b4ebd8bae05741824ebb866a179c75cc5490c753ade2cd811305393ad606481e301dd3ace0ff8eb180e61a7c335c7590cd53abe2a7857c9d5b1bbc1af4eab8bbe18ea754c6530c193a9e30585369d4b08e40ff4ea380b601640038e9f1d430c340e34e9f832203b40564e9d8926123c184829e9d3715dc2ba863a9d3316642f4829e9d2f1a0c39187529d2b15342be4e93836206bc135862f05b13a462a7826a9d1f177421f4e8d898a080a5f8ce8d048e09145f84e8d97d209246024e8b811e02b2744c3591d11160627382c900ca086a2bdc57b0c461602744c51b01360e7a743c1050206071a399c1f104011a9e39986a687bf15641ef4e61867209a2720c1f71c811be623883de8d5b13142678e608ccf199c356465b8cb61be2399c7570e611abe3ab86ae8007000c00086c789b60db232fc65f0e6516a627d84830b51198e33186c68df7197c37d46a98eb21aa2132c33904c91ac635487590d613a1632385c89d071d5c3534e8183e2081a33ac71f0a771d0c33a45378a76123429b4e7f827204dc0114e7d8bba059c21f4e7b8a5602941e64e798afa12fc2bf4a3380d2086a486c6d70ed21d6a1a1c32b0685241e083829c85bf0b7c482c90705de0b8c482490785be28cc170890c85bf0bb416f82eb120d36a662d8c55049636a262dc247048a08e462d4e77987a34dc1218d189aef35dc69c8249189539362b7856b1c993906083859105392f9e5f38e37076239025f3c3b5078e38ca41fc83f1c860f24719483f876e0ec471d41ff83d207fa3cac79510be1e2c13c88348f2b2f9c41f82750f2939d673a8ddb0ade38aa73ac56b0ace37625f3c27705021e12013ce7517ce009c0158c2a97cf39d45f9803117cd39d6014802f006a2fa2739c1dd0681) (q (ReplayFast.packedGroup 6 0x412e2ea8f92a093148c4b44ff991a2029c46c4fb98c9229460eb8fb8949b001c00880b49497075432282eb0681059619a8165038d232e069854d1ff123164628a51119a0fb452648c5918a0fdc1f78a4a918b232c1f588c4a08f156406a83e0a08b08fc5744f9b84423e6a1a1c307208a0d0a7bcc2210bae05747bc8307208b1b643715043811e41062888232a07f07747bc4ef78bae3bda752c4590a4619040e883f11f923a947c84fed839a19040518feca07b3f247f7c67501d116ee32681db1fdd04d609a85bb03561b4c15f469781a208441354143807602b206ec46702661a5c23d40db82a60cb40e680dd02f2036c06f86870d02050a06ec68d0d121a0433280dd028540ae815816b053140ee26385ae841f014c10750118ab2404281bd037136d40e613281bf05b540ae75b902b053540de810852307ea17b429b8e0aa06b146411a503382fa06940a1503183a20fc47e4502f8ba617d23b2c765030530661558c18a05b0a7c74c859b087d40ae2cc843ea05309941158e7ea04f0a4479d502587aa1c16382871ea047041c14c502184fe259a80fcf5d203b3b8c2f94f918c863e4280dcf3b04d540661ad83590879404606a826a9def088477b9011060d405e2c88efaa02b0f7c7878efea027004c0944f619ec205e2808c6d90d79403e34086869d4b1c7c30b8ea4a01b32541228d68a0170cb436b8665060a04ac14582d6a0131b7c36d4eff81aa3bfa803c05b00f940167718f5ca00706e407b4f6d83ba3db2734ce691be1400626782029fff00fc7fec4cb1d013fee386871c9e373c6c1ea4ff986e60f827fbce7f05f13fd6389871a9fe71a443744ff1817a03a27d8cfb106bd3fbe2a18679817a19e27f6c5231f993fae2be808f0a9208ca7f4c70b0e3211ea7f3c16102c6008a7f2c169038d3f8e38987029fc311ec7a5814a9fbf0d9c1eb4fdd98d2318c1d68c649fb71c041ea4fd9876237da7ebc38f1fab151c1ea45958b2a18ea7e9c54704b13f4632f869e9f9f3f3c1e383b51bdd3f3e6f983b11c013f3605d85450cf13c6e78d80e89f9714ec38f84749f93115c32184789f8f054c2ea83069f8b14441184fc3848a31627e0c6570afd3efe39686e29f7b076413d80a50ced3eee11083069f7311ec7a581489f6f0994135855304693ed60a98fb382fe1a2c38d84749f631a9437b4faf8d7619c27d6c5d7071e10d27d5c3411e5605227d4ce7f05b13e9e2f484429f4b311462c823918cd3e8e13a80bb0ced3e8602080ae8cef0d0c33b80e8852f178c14b4f9f818e03da14bc169052e0c527c3c5230c8211640aa85d3071e17d47c384348ecb1a3434081448d271a4c3b24f9d819603da7cdc15d0bae0c1a7ccc15d08693e5e02e82189af309046bc4f9581960f842bf8381870203da7c9c64308a614ac7c8ceef08f13e3e27382189f1b132c1014f8b82ce11027c4c1b901e13e1e36f87629ee707447b94f5f83b6150c791cf5f0ae51cee2ea875d0a8a088439d86bb0dae3c8c12c4f8582e217a42204f83839e3df27c0cf791eff1ba4390847a9efb193c1a146778cee1ba27bdc0c91cc13de632883429eef00fc7404f758b5a18327b9ceed1ee33b540bf4f6f81923c227b6c65106863b0423c4f6b82a605fa7b4cdf3077a31a27b3c09101693d961dd8c629ec705fc76a84788e8f1bac3a34f618d1619fa7afc74508f53cae34186e89e47069c18347458e421d1278dc7010ce13c262a78e609dff15647304ef98a761a3a778c3b11aad3bbe2fa8ee38e5a1c6a767c0471dc51a5e332871880b7016402d81c6800b001434b4ec7897e140a33cc0e90ae619e43a34ec58a9a0f8275cc01100f93ab601f87329d4b1cbc2b94ea38a9e099a36ec3070dba1c9274fc6d706093a4e089859b053d39ce04e80f28ed707cc791476989723ab2131c33904c51d9e0088ea28b5312b42d4426983e609a23afc1f31e3505ee0e8817a88ef192423b475d8c823bc23accec71d891d5e1db8efe8ea300b478445db8bb63ae23a5cf2b10011d260f98ef88e870cac77747418cae15f239cc4691d9d1c8e0d98e928d8f0d3c363471780763a7a38ac4b11d4909661988258844f07b4113447988ce11e21b7c34f06dd0b0619782c0841f07ac107420b83d6082a106c1eb04190af619782bc86070cb4181425b8662096a147c1ef051d1bb61958e7286830cac1a0433f86560cfa19ec32b06790ff61a983fc86db0d3c1b6443588d210d21eac46d07a91a5637686948dd71bb437546dd8dda1b7236ac6ed0da91a1637686848cf31bb433c41ab8e4606aa348c7230d211c1e39187068dbf1c8c38a46778e4619da341c7230d051a9636f86a48cdf1b7c33740058e2e0012397c7430e811c163a187048d6f1d0c35b46cb8ea21b2a386c7510e191cb63af875c8e271d7c38946ff8ebe1bfa36cc75f0db11b263af86c88e531da439446658ed21992388c7690e211c2e3b4870a8e031da438046d78ed21b5a366c7690d991cae39c874882bf1d2c0af46c38e961b0a360c7590d811a6e3ab869a8cb31d5c32c47098eae1c2230ec76b0c391ca63b3861c89131cac24447278e52122234dc72709111a6639784888d2f1cb424441ab8d3206aa34ac69b03551a1e34b81aa8ccb1a540d5415f8d0e057a002c6650009198633080048cbb197400246598cb20012180c32d0601) (ReplayFast.packedGroup 6 0x10ea5bdc5110a712dde288853496e7143c1cf4b0f8a360e82585c4ab17ae3f440ff4adf82ce110a56dc4db00aa0db2564c4db17612b0e161821a955f137410746a989b613ea32ec6a90cb92a5e161829c8d57083414386c30d552a4e00c80b4950b2a4c1518b2f152d0c8e55782a1150a2abc56482a1064608545614ad595661722191c32315872b7c561432386462c3c5858adb15a92b2655782a116d60aa45644b17803202c2542ca9305522a1256dc3c515b52b0e56182b516f52b7e15582a915bd2c3e56d82a916ed2c0e01d80b4820304045814b0b85520f145b94323866a0ccc0cd860906452c0e2c483fe95db143c29c4abb84f20832559c6eb0ea92abe1508aed15ea2a2419a833306420c7c0ca819b15662aec5858607155d2aee1e28b02955f0ab45874667866a0ccc84344398cce1bda150c439162e2a241508335066e408c14d8591066a0ccc18f819b084929be741820c88730a2c21c84bd097629ba21ccf1b1e1610e455d8f79155d2aee7858f1b08720ad4542443988722cbc15a8aba971b00440584b6f803202ba55dc335066e0abc5c64439866a0cdc14d8abf093a10e455d803904722dba7d8c60b0a712e368418b8c9ef30cd419b90829e370cd419b902288730cd419c84389e170a2c19a8337204629bc772c2b515912f8612581fe97bb136c02a84f900e60fbc1b64bb180aa2ec25ebc4db178f159c27c4bbd80e63c4c27c4bb98ade13e25d8c3d306d92e6e1378f78942309c413d8a10956f136c27c404d956e0cdc19c8f1100992e1e0ca80b496eb00e45b7cfb103fd0816016835f1dca01ca026cab7040a0132583c02d0dee1bc4337865f00ea0ba47854371892a14e2102c1f3066e0ce4102404d86e2013458384b1095e2bd2583cb9b097a2c1a026c371009a2ada5b4c33906662cde4aa827512b52bf631b86270afd2bc624a853095c712742984a7f8266413c53dce97028929de2ae84f883df143c766404d83de0132533c05500e9298e24e85ae83df29dc0f78aed14c62cbc5784a63866a0ccc1538ae3161d07be19a833303de298c1518ae3165e2e32531ca7716f6085619a833315c507be53b82ab05622cbc5b4404d809a29dc53181ef160e0aac5ba41ef842a07bc585421594ee2e1c19b8339055608545b74a6395ea08de1558b6a83df0eec57e404d809a08dc0f7455f80aa050403a4237970e0cdc19c8a6314de29dc576821596ee085453d849500720cd419c801100ba08dc5338b370abe09040ff4a7b866e0ce410b4a77866a0cdc19c8a7385360a6424b8013043929be19a83371746420c5b54a63866a0cdc5b79083176107be19a833717c2420c5ba404d809a07bc5cd4439811e08da0f7cbdd07762f1a026cbbd009a4204535404d809a420453f404d875e10e45dc804d0a124204531404d875e10e4026858903dd10e68408a7283df0cdc19c8215042e4204008849514ee0e8421c83c514f501361d7834d17ae07bc39386fb170e0cdc19c8215042e42040268011092a29bc539839f07a21b1a5ebcb87066e0ce426a84db043a01745374bbd80d62e1c1c5455f805a0eec1e483af09b6015434e86a30d3e196c336865f0d8e01d403984f903a602f42b4855f1e352ee619a8339154f146c04d8236919315a427c43738a121a6a1b8cab706e20cdc19982df05f62e121b8c37111920dcc31681bb0812104c21f48c988360dc42098aa7074e0e0c1c28a73177a18dc0e18627036615fc07b8b5501ca15bc46483e511852e1e19b833909e201a410e4aa797722b541d483ab17ae2a9c7ab8b03066e0ccc15782fb170d0dce19b833907360e7424a801104390dc631b81c3066e0ce41f0837106e60872847c50f1d951b4e369868302890a8619a83370226166c150508d8a1e14c2845c33506722c6a844c33506723f12843c195063d420e2c8829a965f0cdc19982f69637023c1174b17866a0cdc14d8299091e002c7404ae38c0e0c8255bd083162e0cdc1998ab715c60a8c58d4ab7a1062c5c19b8333156e2cbc1538b1a956f420c58b833706663d5455b82a516370bd458d5085807e081a841c335066e0a6c14c9023091e16440058ab71d022cbc15a8ae2a1030cdc19c907f80ba085283ec32d0baa1ca233bc64f03b20a0433b459983ea07cc13345958b32165215ec5b9051a0b8c15e45f58baa17d283dc5ab0b5a3c1a7eac0c31fa941e6310862f0af141de2db8133085141d639086df08f2067c21a501d8892174c32181d1203a3f22812c1db017a409423d50738b6e04cc32481d7028a19f4341870b0ea610a42e6836709e60e2a838c1710bd210fa80fc643203d41be06280c7004541b62df82daa0d7111c1c783e51cc93fc60ed83ed1fe141a618b8fb69f8f08847e3506788ae05fa213c1330b6e109a832c4bd06bd418e77185f694a71c7438f874f0e5e173430d85708dab11ec16086d50e4903e652980f913f141860e8815508963dc67b88f5ca09b0ba482646dd82a607447e485d50db90b0617481310b720b02623cc470496092469a4c4798d6091c623505fa0be31841238c3ea0bf092c1248d26a0bb32041228d50a0b735cc70a8245193d294e07c852b14a541662078442a0af112422b8938a0ab14942fb50538ba63e42828c1d70291413e2db85c8a09b04c47dc41119e0a1d5c72983c91cd50436088810d038d))) (q (q (ReplayFast.packedGroup 6 0xb452b84d908fa120c23282ad06be1bbc37b87090cf619bc04090a114e2013c07f8686809f137426d80511f7e0ab404090a114e242f484d802d08fa0d7c3778709090604641ff813f09b6137485e909b00a23efc15a8acf0232013c52b813d08ca1364241802d08fa0d7c3778709055a02048508a7107fa10a438786950e1a1bc432f84d7086210cc854861d2132170c412856509f902062388b70809f00b423e835f0dde136c26e8485090e013c32c808104022a7a028c4db09ba42f484d802d14ae136423e8483090a121c2328471083a2ae420a840b06be2f8c53886ef01fe1c241fe83ff085a10bc85490ad00a204fc09e84290e1e1a540278659010a0fea028c4dd09b6102c538841517c6120c20e8ab901fe42f484d802d08fa0d7c377870907fe10bc1fe86f70cde19ec52b84d908ca0144091468787fa0ffc091815500a301dc03a81cd00a2013c3438428a16313cc15882b3216142f685e84db09ba432c20c8fbea1970ad40248acea17b13cc52cc41b06a1295e2388a591e7a295a858c699159d2eae5908b8180ba2b0a5b8cb711e7a2c62538c471164e3cf45d54a6188e229c479e8a60963b11c45c08f3d16393ec62c787151f7e1a647d886991f7e42c45724fb188e23cf47d88af8a1630aac58c4fb185562dc254fc471153d3cae74186688b1f0d44083858f150f0104543458f86a208a42c7841b15392f2624e848f0a712b760478fb0959f11c485e4abd820e2a1e0ca812894ef023c1194715883a0d4237ec66f0df90d4634c8913156a2f2456e835109621064565803906be1bc432f86f70d4a131c53b8abd0e2a2b021a8cae11e5611bc1148a8717922b748478acf06a2244c34c8ab5096207a455c8ad121622b2c26490cb0e4e197c5608bb989622ee253bc4b11572144453b8534a1972f2456e86350c4a14142bf8534a16311bc84783a5159d2f261148a8708de11c45e483a915a142be237847101220e8a5e4ced9159d1a665e78bc90d323d5c56e4699979e1a648578aca8d33104c34c50af979e11c45e4846f1db20ebc5674f2b88de16142c38ad315762b125e8c46f21612f3e20b869897931a641148417150d0dce0f684ab06e52e7614e83148d333d6434c4b4385d62cf60a289f79e560d0234cc699045211bc2388a8715ba2b5c76c83b3159d1a66114909d1eae2a1a114cbc9213208a434c8b3d082627da59ec2290d320f2c56b49f787922b2a34cc22908360f241e18b9687f72cf479e8b1284532f2456e8229161a11bc238839b091a3ba2114cbc912261a644fb83fb15ba209411490af17a1209623884dd09b64302114cb43215a209425881e908de11c4114850507352d0e8568825006212c434e81fe85ff0064094422986a61abc34d82290b12161417f8b79173a2f921fdc3fb15820fec1e583c916ba107c5a849f7979242b41fd8b34904b092c11f8b428d3342645e443fb9792426448990c70d3e197c2588bc907f62ae44648adc87f718d431285791226105c863869d048a00c40f4846f08e242bc1ce839b00fe004428284951dd61a642b489f113ee279c41283cb179e0fec5d646998d4a12c40f48bd917a22ebc1e3835309b62e8434c84230b0a2f92864c1070251431e01884b1048a07fa5eac3d306d92f265e4841717a9431626e80530419430e25881fea1832ebc79e8b2ca17f144411a50bd89ba136c85dcae51e7a2be25eacbc9159e104c1d88aca97932f545e44ab988e2137426d8ab91e7a2b325eacbd5076a0f045da50a988e2137426d8b231e7a2e9a1fdc3fb06d6196284dc47109ba136c5c8cb1f1e7a2e427dfc47116623cf45d94bd59776106c5ea4be388e2137426d8bdf96523cf45d64bd587622e623a2c7450ae52f2656783b515ad2efe2168100973b1644584c107053d2b66263860716f52aae23784711db1244e489841517aa2f245ce83ad21350db602b84e106d9244e5e48b9d1f7e2efc1d88aab12262f7c5f190a916122b62854cbc9173a3efc5df83ad082e2f525e4cbc921762aac1d583c3215142ee23784711db22efc1d3841317a942e60eb86491eba42de79785cca15342a45df46878e1a1a1a85ac13303ae190c7a68f5ca167123411a405f80be3baa1b8c48b06e12c2615a8b08a163182c23150af88de11c41ce839b0032127420250ad88de11c404d851b074542ae2c8829ea15342645ef50a78c12118a489cfbf075e2efa060c3f1122502fe05f80c10cb142963a785cca147133c76d50a188de2aea84fc309063d2c267ab8b089fa7030c7e9509b9f7e2efa84ac6350c4a15fa7dfc46f08e23b6484c8aab07922f7a19fc64f067d17ce7df85f28cf31bdc337867914cd163e2c78aaa95770d6c773458f895e426c84c86ef212a1c245548417150e163c5588f8d056a2a2a550c4f9157601ca2c7c46f08e23bec20a849d0b1e16445548aa5152a0404216839b154119e6378865f0dee19bc377865b09b62f7456d805509f201cc2a1827f03a619e254fca9f1e7a2a3284ec4cb1dd1426e84c90951552105c1af8037150d42662378471212f143c1cd5095875a0f1c55050938c8617da7eecfcf1fb9424622985c91e5e3d72755c6531d553e260d68f889803015c1064bf58db20c125f9cbf505560ab45f94bf597ea0ad4600508786123c3a7d8c30904693c2e3058b7a97af143c7d84bb18bba) (ReplayFast.packedGroup 6 0x32c7624aa588de39f2208c41116552a7e6e282531b292a760d681b901e92a5607180e517d12a4613887d8951b1fa413787d8951701147b34a8189a23b6a3b3c56912c90dbe26d836e80b3023c02c805d0ece29e67db822e94e3138c272863a857f16e415f4a69811e022c7304a6788f21c141eb4a618c9a148c831903094b7059c21f4a578c5e18ac2ce8f30920f06dc0d7819c9193142c25f84a6904b018c0e340c783be031c0e347a789ba08323d2c7a505520ad471347a59a0a0aac67047158e2a0aac1548cfa8e2b337c15a8e228d2b1a5471682b519c51a5615582a91a151a1e0de81bb0cf7165414f467988e2032c0e3463983aa051230ec1f306ae13c42ec45c38f4a1e9c253458f851a0ada2b2ccff1ad20ad4737455f8aa2129a27ec27901760fdc7f78eec89b31494320857289af09f47c144d5817a0fbc2a183d6890f023c11a44858c4618ac306448382aa10ca232c1d102f910ce0e8817e885f1924827440b978642b45a241778c92075c7f4842682470ad41568aee805f13cc38a8419005e048c5d084c720022bdc30382a916da04f62c885ae824700bc20c8b97005e1064237847109e6048c1148a9d07523b645ca4123805e400420c8af700a200d4585824716a100be2798715027a00bc205842f095e013c01b80ff06be1bdc378867b0cbe0abc27d8433024504f601782dd081610bc02884af009e13cc34c9085006e03fc1af86f70de219ec337865f0abe13ec52d8415027a05dc091c2ef024510ce2378175214e2a2c0bb8b04805f10bc257802f007210cc54c835f0dee1a948638b4c886700bc01c842f095e1044279841d06a20d7c37b86a5055210cc2418be1218e119453490171501120e54a811914b510ce0178039095e0144279841d06a20d7c37b86a5009e1bc432f84f903fe1bbc20580ff03d210bc1a78055040a196413f809f152100be2178051095e13cc0178a8b0d32421401b8a5b06be1bbc37b86f10cb619bc32f8432805f013c25784f3045200bc1af86f10cbe13e42179001022e06d40de8471082a2bfc582819d02ee247c1f589248867013c27d84f90c8e045c2cf81b5037a01545338bdd06de04fc8278753082a1c840ce847b023a2492205c42f00a212bc205859f009e13cc5528229005e0d7c37786f70de2196c33786a50cbe10cc27d84f90c8e120c580908514f20154533836f084e413c385874c8907431c5ac443389e608a40178051095e0d7c37b866f005e157c53c82af210a2c02217c4f30e2a428c217843288cb04645a44433806e12bc1af86f10cbe027402784f90aba10c4028804f095e00dc1af86f10cbe13ec27c86470dee1a942088b0d03fe0abc154867917162de408c8a808863131c77d860715c510be279841d06a200dc257835f0de2197c027841509f215a41e28b5c885b1924830441189e61044114869906a22a345728041083a2cc41558abd163110462178b29082a2cc42088b2d056a3e345724411885a2c9c2188b1f09e61044257835f0dde10bc59484151662161421983af164510ce028834f009e42b484c8b1306e62cb2218c413165210be59283a716462aac546909907862cb2216c46f06b63b9c58c840b055a2cc2208c03700721a64572411980ba0b0c561849705360b0c31c81c502310fee1f3899a843b2c441548b7c827b2e2453e805f8052157a028c051095a3efc25783fa80a3014402f80490101014602f8081043a11c479e813d085a0144208442d9eae426454f83b116450146238821d1e7a04f41a6805114c21d44378865f009e232458a421d827a0d340288a610ea21bc432f805f0102013c7c6841111922d4a040c4712175017e02f8fbf043a0144530804f09e610b420882ab056a163c040442d805612c4464824708431cdc35290c2882311c4860405f89e6017c38a421d88e22d4c79e8b1480bf017c154808080bf0144530821d14e20d4c258804f08e2164420c813d0ea21bc432f8efb00be3cf45a988c9175d0fee20c813c80bf164477d84b1009e2c5459688c91fa2017a10ec21d08163efa10ec46f06b63b9c1558080827b11c45c8405f96420144530802b0962430c5f08241153e2c4c0478309046a0a7c24a80131dd501461bf8ba906fe2d4c2b7862509e618d42bf805f00a21254237813d04520d4454f8411084242bc5388bad174e10b44d6413d86fe017c590908515f2017402884970c72071415482af01022c74161829b02330c241344085832a3e8202fc37f00be2be45908fbf00a2125c279808500be2be415a8fbe810b0d4415582b101022c74161890680bf01442458f7680a313cc02f80510102046458e808515f21a6484282b31f7d0216028808102322c7402f8b2109e60214158813d06a1014602f8b211f2e014410e8af9210a0ab47df421d8552014631a81c509e639845d48fb1215a2ebc1d48ba6809f13cc26a84dd09b6013c530805f00a21a641a88acf043a0204155813c843b13cc26a84dd09b6013c530805f00a20d4408c8b1d216204f620e8fbe8233017c5d5405189ba136c0278a6109aa2c840428acf1eee42142478fbf05660ab458e80510101021615482af01022e0458e40518c6a071459082c3053a0a6c00983091cc20872027c4db09ba13cc0288fbf009e08a434c8351153e2b3c02082ab157a0202027c4db09ba01447df90bd2136)) (q (ReplayFast.packedGroup 6 0x123483390af06ca1304860889d01ca2a544db8c0706324082860cd6f19420c644db90218b4626e254aca9501ca121c8604ca19ada42a4124848718890d9683390291a2a408486183650162033465050c3a04242bc8339029068a122c750838aa04342bc8338d15205215641a2848b0c5618d4311862f1ad60d947f480b104c600447f74d6b9e7a0e2a68ad0211139300e24684a9180635ac8588d150d4f137486286a709f143066028bfd847a2ff285ec249047a30ea85dcbf3180d42c66b690a90492097c53b8c44a15f419c67050a99ada08f468f50a783aa2fda833c2dd04fe09cc7f084c3210a223c44f855920ce225a842c27f04fa225281bceeb210a1ab426884c50716122c611c7332052001c2ac83748cc334341248c36835706e4611826482bf40dc52a406d8b4618fc05e846d03a617243a9874d0d061c1c0d5907d0e5205140a483d501fa021c2e9811d023e01b40af8660a14b05c40b38326a05322741388974a04f0c2c14f4a11942206fc8144a118c6e18d431781c7204e0b6a45fc1d7214922de50888bf04de22da852c5b9026219248524eed93623bb44ca4ce199c22272842d0850d59429623d871d21371a04368874f21352df60148b7c9d43156431b863506ea3b840088ea0a1370afc0a282ad0b91340e33480729a0334042b7856b1a11340668185691a014216139827f04020bf41a28d59111e156444b889f09a20b74833c87f1136191c0eb83eb08f61c743a7889920e6413c2d1811d11420c74444505b8c7e168c2e4505385f2414c82ac09106fe0f72829c6370c5e3fdc01182db021e19e2818c07b1fd23d6a02cc6370c6a00ec03e80591e9116062c081c6a0432a5462280df18053efe32481d708f51ab635689648d630f943b346ad8d5a3f841c486ad20423efc3118ee71fc2130463890250d6235427dfc6ad20423efc46c502591b20bbc63850218d5a0bf47f08389068a37147f09025204134461568d10a04b31c426086b18ad6300c6b7888d0b46037c3588968a04330146b680e51119405e0c480ac96df01045b74dc5891a122c6e24ea180ce3edc75082648d633e8c622420d8d6208327f7c2c904353fb6446827912a93fa6046818901693f867f08ba9975235ca7f0c56b0ad235aa7ebc15308653f3602a82049f93278413b89ca9f7f259c7a38d510ad63532677c0e50409308e18680971f6d1ab6356896497ef0d0485286e48ecf075477646ad8ece1314267848f0c461ab46118ee717ed309e06f8b3097ef1ccc1008c710016011c01f8bf71f7e2232611c6ad184615ac3b384c5188e259c39982011f5a011c01f80c901de07240ef88d905de33bc08e89331dda309a7a3c2f112b536566ca8d589d3b0c5c11a46ad98461d9c3564ca1811e0992613c1df1275306e7a6847a8d5b3d643998201007e3a743568f4697ef309c5fb85a3055a25a460d8c3386320a7a356c48f099e13141008733001615ac26886ad0b4625a418c829f18660f2472c46ad898a133c35683c919413efe06f8ca11866168c14f8fb1863225a27a3c3451ab231c681088ae9867328461982ad18e13a76399803f0016001c100862f188e0bcc7c48d59035e077c18f8f4705b63a745f08fad92b609dc4aa47678ece308a7d1c31d016530960ee8eec9847308c6124fa183be03d27c1c1e101653dfe4ab896705d223627bbc6370c6a0654743ce87025130962628733040200fc64f8c2501be03cc4464f47891618ac5a68ac30629308e61189649ab335640df80ee9b8b02dc6e24f2b8196156a790cf371d833b043764eed8ca23dfc3764c299e2601ca611cc291d5a308c775c20101e53b9e0f183489847080431786230ade259c623834912c606bc46c8c2300d63c8482682d912ad308e611888c9d570d240c880b29847326406f8c229cfb280c81b88ae9b2b12342458d951b8b3e742ad4d95891a2f84243808f062e02d25b7c19516de04a23b2c1cb0ec9228e451827904ee2292451c9c10502228a6b4c19b016535961c78e6a98530804399803f1aca0d146b484cf1eb20804399803f1aca15bc75a8c2912d20c7448b88d9023a340a614c967111a168c65180df185135a6246848b0ab6255413c8e631119359616e856d0ade311c4ad827712aa032407781c906823dfc4b14d59891a122c31b8f8901de19e4064855a8b9b16e42e64ce399c635641d98d5499c70ebc1e28d6499c309ec4ca4cdf87da279a623c88d0502256a5f1cf2f08f52f860648264979f0e3c4b04bc784ea27225d7c27d04e6284a5d5c9b704fa265a5d4c56f1ad92e8606481df01ed2e461dd83c318812e26496827712652e060168b7d80a64314795807296e300ec0584b6d92ca2d4e29589b8969b12342458b4c9543014c37786f70de23a0c337865f15412d3612f8219002208ca5a2c25f04611da61a68768826b11ac09a4b3183ae3f8206ec1d701b92a1613c8fcc85430a845424b2d89562f1a595c44920a52ca61f69024964f311c82d4b258c8241522ddc3ef0b752c8e0e8906696430fd47f64b1f83b23e8a3afd0810ebd2a4654887789193138c4644687821e1a1a27ec1db09f9120e2258482963b12bc7a34b19866a3aaa58ac0c31fad2c4e0ae8fac88ef119c23b475d84e61d72585c65706912b8e01590c2959f07447e44751869a1d42376c6510dd92af608b8bce9573) (ReplayFast.packedGroup 6 0x19641b5895e881f3eb42ac895d07d6256c0ee864f013a1234315853d1d9a148c22984790e361c7c37f872f079e0f342b8835d071e13cc4b084d302ce110c2078440842308444b144cda0aa02d20c0c181033e060a108c09d042201644b284cd122e19340e8875b063225640a98b8108661a2c38d83f108f12e063158623088a3dd23adc91712ca25a422b89670b462982266c317063a066c0ca895912d2258c29186410baa0fc42298f910bea341c0cf875b05523a7a108c2dd12ca052c4ad8fad0c9e15644ae82110652245c0e783410dd21c844b181a18b5a0682108c0c90922077c05480ab02c20bca0d0c3eb08f22b3c222848512d1058631b86351cfe05940e38fb702c20844011414b80b233942664147829606840a344cd984e13346898965048e091449388e9023a2e02689cc27098207e46898247048a2c9c2b78c989a27133461c8c2712c616b42cf8e4d12d131ce0e68457159e353c38e871b01be1a04345903298a706940be44cd984e2ea4522848f091a0c5c2668965048e316c122823500320a7c63982a91703107461a44cd8c4607841a48317099a130412881f9091a344c1238c5b048a09fc5938c8d169a08d4629800917020d945f84d13863a25a418b89590baa223446c896303a6167c229901e984f2ea42ac8a450c46309c1a481c903c2344c4468965122e028c6904c279a26309c4b24d13848e316c1228dcf0612328c1558c72984f344c6134e4d88ae2982613cc391752156416e8a4512ce191c46c811d111a07346238963184e3482689ca45062e373c4b28a45062e344c6e7c48f091a091c62d8245046a328c00c82ab053e31ca689ca45063a25a432088d91752156418b89590baa22340e9895d12c639f42d1901f088a1124689816712c134863158623111a311c4b188d9023a353c4b483190c1a25642228e4c99cb339402c4d158c5618d4311862f1fde098a672ca4516de339468a8965048e08e4059859f091a0c7418b89b9090e261c66385d505520c0c4db86d70c7e1d6c2f84d1599ca167c5228b6f091a3454123823904fe34840594b2588ae2b3c7718b249a430c7418b88a1090e224c3208cc70baa0aa42f8890d060534566728ba9148a02cc2cf831d062e06240cd896912b21754320855912ba34544464ce596de12346908965048e08e456ecce5056a0aa46e78add1c5d33966868cc70556121c1848ce49a4334840594e4d82a63dca6a7c457159e3b540c14d21948a123418b8195090e34841238239198e0ad46e74d21833606245228317063a2ea42ac888d12ba25a44ac86410baa31c42d18d1591b2258c689c1d30c5614f4594901f071a11242208960988f22341f7895c9873222413f8916975332847f68964948b2e44623896494573cf477082649107220c13f88b68d5b08f468e44c383360ca202cc4c300b21ab43118a2b148a3b9c7568389194215645d4899d113a26c41f69066948b0e24522490585ca09f44824a45a06e2e447568a95148a2d340648fe101ea1c8c1724a2b898601643118c39071228aa61cc03b06923b9c75c871694571ab402c84c304022e4481b80ed1fc228ac7f08baf932a0bac4744a2b84a212a42458d511a9e08f468e8b4d1a2613747508d4909f2015c3988e830f4d22ee3258d3e8987016435684c31455220e45d82ef05c6220a45dc8bb05c2221a515ca2b0c463b9c6508559175e131468a827f1136225c1f59066975f188c5158ee7194209442548baf17e22a545938a45169a30e486284dd1d061cc461185c51aee133427c827f0ad23482611c89f04fe26da5d7c48b09a2188c7738baf1806308c1c54baf975e23a46a3c2ef136d2ebe13f889f05de21fa522d05f1aa128ae0798b908987016431184c306923b9c7c1497f913a225c485c3eb113522de4bf82e111d122ce45b827d04fe09cc4594903921609f413989029217242c13782ed1455242e48582ef1489240e5d782ef1205300e7268e490ad2391a261c0590d5a300c26184c517562e4481b80c90ab2123407b8d4705be3fdc391827d216240c64c683eb1325351e6a88d4707763532601c6ad040240dc2ac82511fc2300c814c99d202f0f944d84ff791d20bc44ca4fab80ca086a172c8e9132a0b944bf4f1f84fa14944cc4a95a17a2a521b2c3450c6e18d478f807d0356016a02cc36507120162795c48d09163d6c79580f49ac314ac5954d3f83aa3eaa657cd61195e0ab469f415f82be233268bc08d202d05b604880b082c7058c0b6832696a723a44dc8b53136226b4670c1d7165530e668b824918712ea6593856917513286814827f04e6223a5c8d08519c101661b28491091a122c02c82fd068a2e442ad8f97019603d401d807920a52e461a284910c6e18d40648f5b00760be481881c705922e447fb4c4980763fa25c8c08f17c1016624686ad06ca3ab47f08ce1189240a402c83851721016601d8f1f00b131268548ca120ce023c18b814297232e446ae83bd1891419e6b6824918890d963568365091a122c833855b019603dc0f19037a06e09f4139896ca0cf02dc17e4d7182e20c526b3c62b0c4626544d886ed0ca20774374872108f211142298f751371338e6718d671aba0eb46b85037932a09bc4ba502180d208627f7c0651fdd34865c08d5c86cb40dc1b286ac980f32d42b48cb6952b348411d8c4886cb)))) (q (q (ReplayFast.packedGroup 6 0x199402c8057183601bc07e80870cb9039e2668ba90352039c4d8415f87da2672073c02502a213340738559035222dc45c8a370262230c18e815e91872314466846712a6047406d8c7314760c6452a48b99296230c45c83e5117d252e28e894b062e0c7451880e507da28d452781311a3a4142518c64903ae22fc23d8a311472365c38d494b87e6192445f8d95129506a62ac81a89b2f1cb42d185d50be136560eb847b0e361a2c08e8c1b1662069406f81789b0f3ccc23c41a981ce054431181a91aeb0be41a440e7899a039c5d443d787e622b2073c151099a156407381c9035a07840d483658c5614f44b2889d136226dc4ce8927014219241f6811d20c211ec59489ad0e360e34220868b088a06020d4c15103c207242668025099212fc29e8c391a82191c6b38d6b023a0bbc1f5847b16621c7438c806b0d021c040d4814481cf15642668151004a132426584bf098e123c29e836512ca22744d889b7133a350c05e864907da11ec38c871f0e0214ec1eb8367071601ac0734c4b9a4608ec6254cdf99be22b21b2c62306920b742ac853d1a82191c6a18d671ad60fac23d871d0e321a0438083650ab6045c598814500d606a60d48fdf07150d96311834905ba18dc31a853d05860b140d581c701720f5c1b3838b00d60d940a3800b023a0a7c18b8c389ad7225c13f895c9acf226c13f89629a87075c0e9889a9a83308c6384caf9daa3d723d2c649136d1a5634a8caf1a8635d22adc7a51ade32c41568d40899b05440f18025091a122c29b831d1ace156c0658dc51e5601ec2664d6782a2359c05b46fd8dfa01ca3adc75b2175359e064802502a2078c29b831d0916103c07a4d1d8b4618fc33f86830e5a1d4c62bc5f10c2a172261fcd1d187e08e462b4d1d848a08ec68e4d59823a05126a1c2ad056a350a683c5a313f9054668388e902a2053c2ac8d0700d625945d5899d1ab226c46b381331349359e1f28fb881cf02940734d6583be19e2690c2f10ecd341e683827d12ce341c13e8151029e15644ae896311b23d1c03583eb1f7204cc4af4d07829e15640a8895b184e01ac4cb88e11326263c09982ef1f7105466838151029e1564690899d136207746ac83e51dd935667fb8baa9a4305444b24d13834a05ea683c99502a3054413e8967029e15646834cc182620afa0a8c95b029e29146608be10ab2009428e8c27132614dc7448559131a124c31588e103ae32fc38d868b0dfe344c48e81df02a23562689c0a708aa0f347eb838f130626440b88d0988b61102612cc2512c5341e4ae896307d6339646c8ce19e8e1d9a660c14f004a12fc26485591ad532f608e8cbc8dab075c36a4cbf8c9a11ea65ac64d08e532be34a8cb48e2b1c546574cbd83963d840a248b388aa3d8a451c8b3114622b45e3cbc713bd30a608e8180804b124c0124c1d80aa30066148ab697f301047bb4b53a01e05124fbc1d5023a27dc0a34b4d821e071a56ec3eb209920fe41f8c8118ee0ebc63c4a6f93ba09dc4e34a6180562b8c02a8eb0829319240a48e970b911cbe1f489e68d83094c6cb467594de1a720a5c67501cd01662708c00804b052c012805903c63caa34fccbd055633022b8c10f204d0a26360869f03fd016601280590512091c12290370ab215c44ce9017193115c61228247206e156413e898d07ce3262144c965029600944b18289079f256c17588d885133eb406480f512b607747d6855912ba0f9c32781df122e11547608478829f40dc7d6896480ef0fac4b14025879e052c02c814f0472091c246848b004a26c403b855b14ee032c144803b1b8e15c405a80911b7e0f741d2837b1b7115c618e819b1372114c6e5428983c6371203bc62303c63b9c19d8239048e0364246848b0c5609442ac82891d9a267436281fb0cda06844938bf300822b742b8840f00ed15c64938487061a0c642b8905908c501de6058cc7023a01da0d0c0a903120682012c3cf00b2053c11c824702961234139802514ee25cc1f88dc6804b122c012803b081e3fa405481a0804b188c0f18ee701b212343978be11b2a121c1848025008229845a68bf9055230725a6c48d00a601cc3348e830f4e2b742608e2b05523422530ccbf0552361a397c48b169a34547f4800700822b0c66382a91b5915c622089ad089e35921e7c059029e40dc5a983cf0ab202744ca899d1362249c0ee865108aa0f9423c8d670e361a2c1578180879f1564123809d03f21234315853d04fa309c4c9891d0c9a0744766845508f21c6c38f868b0dfe1cbc241817f079e15c44c8814d06ba13cc22084d30b3e18245308998984f09f48184b538296053c81b855900b2091c246862b1d9a05440c4819b0882309c4ce89b107ca2d4a613c27d13262634470899913220fac6704bf3816a3fa40478d1517c12e060a98f628eb707e45f98bfb0552307a207c62303c63b9c01d80b51fd2023c68a8f488423429422041a183c6188c77380c91a2a41a20a7c14b00b2188c4b282111dce3eb42ac895d12b6193c04e896303ba053c20789171702068438d87250d161bac0c082af0dd9103e7d681518192124424586370c6a077c05480ab02c2062418d81c71f563eda0a7cfad0ab225744b183eb12b6077432787db013a07e40f484a90a7a25a4207891708ae2b3c6a7871b006a1a2c0ff8b230d3a069c0a7815114ce) (q (ReplayFast.packedGroup 6 0xa3438e87190da21b5c15e825306013fb60e88f509e973d2c7ae4fe38c56188c2308fdf8b5618327e4cdad12d13d1e22b8f60971301040944a6f8a1614ca4e6c2dd1eed27160378f4714de075c0378f471f92191c5c4855d07e211ec38e874f004a18ac3118ce1139a11844e2842f0b3e22a430649cd80de3f2432389cd0b46413c4e24b8980de3d1c7e48b8914dd3eb60f981f705a93e2e28a8a76971301bc3238b8919c23dde08e8f6388aa3d827a3cf470c463b9c16e89671ec6245c18e89691eeb168c6a789629ec7188c7a389670c8e3b9c16e81cb023a3d8c2cf8f7394fe257a7b1c6231e8e3b9c4b382dd12c604740e586470aba00947a889691ec2111445484849ec3072c7ae871d0e361a043458c5398a605127a8c4571e9b168c68e4a3783ae04740be81a5146d3d260a68442938b271413b89d893c715bc68244e389c6140a4e6c9e304ee2732454c50b0a69157e76488a88aab15542af4f4780de3cce2ae8ba89e57003c00e80b49e1b0bac59e4cdf8802296a59ec1d5023a2cf236ac4010875173624380f2810f1b5404385cc8b3707dc1ad859b094d31c622188f8988f1e843d184a6979f20ac41784a6902f205440b84a68d8b207c41084a680df1b1403788d90ab2258c4ae83eb12ce34844ad406f80de1b162a78964850707d40f98be080df188c0378ee701b20cec2ac825112c6257414183eb0d8a19b446c82dd12ce257c308c1d714721c7438686810b6e04cc2148fb9028a0dac01480728b9f068475a45cb8b9e18442e5406f92c6337c03747818f021dfc253406f8a9e156429e8c710c921f644b28d6b111a1f740378b2920f6121422d8bce80df153c78681d70ab2311c6388a390e32192423385530aae0944012853d0fb225946b587dd12d2129c4af85b720fa2564812817707f2075c51c871d0e9e18ac29e862f085e01bc2cf82930b39337e2a78553004a14d2623cc4719bd3c360d488fc98e331c44ff4eed915e09d44e54a7b94f622aa4a9c953215111ce321847281af035c0e3447388a611ca6cbc6490b4611cc38e871b0e9e1cb42e487618c2a3c320a8c3f3114d00960128d9702a21d84012852f11d93b8e05390609d63024c11949db93ba275c4ed81d714721c1458a415182a21d84012854f1b2e14bc605c96912f209bc4cc41518c46054477382dd0ec200942a6848b0a02365c264852f1dc6302c0358eb09dc726d41f289a09d8327f41f289ea9d6326d44dd8fb9026626a269fcb131fc62c52232c15308c91a4e0eb89bb0d2624aa4a9c24712a528ee0998d3e92a7371c11c8d6c8ec328ec47380250a02009451d87610a9a15ec28e84c7099623ac47183e508a6168c0738d6f1cde234412289529b93001c00881df016928ee6e48761004a153c51d8dc59b8a25ca51dcdc90ec2075c32180250a9e36e42298f5d0e361cb451d4ea185e21d0a6e4c761004a3a84758854f091a26cc31f85a31b2e131c2648181124a0c5c1188985044237246dd83bd077231740cd8dcc9d63153c4b94ea1804a3a5c3b04e9fa00a17d274bc54d119b14ac64d81d7133e0f947c985d513120c5c46689289cfb1d3c3968c569c9b1534715c52b03ae326c50d83e51f2617545038317119a25226e7c38f0ba640bc83a87629853029c6144dbf871e36fa62bc5a318ad372e46d826f11c1371613789929b7325dc13789969b5b168c6a74d998c8629423b0c76112cd344e0358a5099c30bb417788f49937168c64d4761804a365c2a68d130ec223646398ce112c5344e68980251b2f14042bd4d4f8c7e114c0eb8d1da03e18548484d138ec2256a64dc63f0fb531ce4b183e512b9316e7cb8f508ec3236428e84bf099205443118ee709160b7431f8c0b00d6168c3b087db88a6075c3ed47618b4618fc68e8147023a24ec18b89d30baa17c43b0874f13df413c4f74c0b9da20e2a5c0c23918152a5662d8a948ecf0bac3b34b7d88be3e2a4e1c9d704ea270a59bc9cd04ea278a592c8ef04ea23d253dc9dd04ea271a453c8a707ca22aa52ac60f060d293e53d85c88303029c08e8180911f0c241184693814e17de22a888e830314ac22c81810d2617da51dc6490a56168c22985f69473192423d4a379e9a11d251ac2ef0c923652447c11d05de19246898c1a82a300942a781510faf1f5c446888f04de22523ebcb3704f609c44b64151804a14042bd87d7004a153c29784c70a3a15340a8854f146325dc138889e919b04740538d4e82a323140a88317119a226c138897292a7066c64d48cd919a21fc44b88931a86252e1f2904a919b09c40ed83f3209625aa0a8c5a30166054444d8271123225bc05083e9193523164bc82711141054632485a302a20fcc43f88b9111105460a88c9b1187029444447d7891600942a785010992230c29784c70a9a12343eb83170462259c446896912aa25742d183e91b92094c6cc48c39f2e40841c547d78a9a1f5c4b348b9839618fc22b87dba00a424a3ebc0b3111a25a44ae89170b460fa40518c9a81cf19242d18150804b039c01288e889ab236413988da835306a446c415188ae418c567402582a2039c01284cd863a0c6447388d111be0fc47fc84550c9a07445c040258a6e00920d4c27f10fd03f62d18b24810f2df460d406f83ae193423d87190e02119c44687d70fb6255c59480bd09aa0cbc0988add0daa) (ReplayFast.packedGroup 6 0x47460d8133131d0a4e0af8557052606860d08f5a8527057c2e7829307e2188c0f183191dce0b740eb864d0a9e154c2ab80250c5628e438d868b06ca0da47dc806b1d6a121c2d588a917e62f8430680090016345422d817286d304cc490436583ae047460d8b31034a01ac0bc809d1d690a4e3118ee705ba0094101854f09c601bc2ac8a6f064e0a4c1b283eb0ad639d47f0891f13420aac45c436583ae193451c871d0e361d3c39683651256149462b436581fa1a4a0d4c2e903ae19241ca851e82bf06a40af854f11d2153c03781d71722153c2ac8623069206b40f083648353153c0378c2303520bbc1b44395826216e484d436b91523f8a0afc54f05ba0da4474806f0ab2153c16e8369133a175c44e8649148a057c0ab8a35134a1c7449385b70e9e0c742e485a30b390da6037854f0bae19242e785830ab214f413f8d6b03521ddc3bd83eb03ae28e438e87190e1a1d3c38088990b6e04cc0bb86110852413c7dc8c1b01fe19a41b4836b0b4a00a438480bf0d3619641ff839507a91e7e51c85b7216d173e2a7806f004a188c40b82831e0e1d9477382dd0b9e20023b2c7fd04fa1faa2e7c54f0f3e075c1aa835b0192155c0f185cf10de16dc09980b71eb601ac04e81a117f205243e8859f023a1d94410c4450849173e32481d70aae15643f687f107d604cc60d8fb9023a01ac2e787b6902f00942a784e31042205c2a78a450c4607d40f98265036235d2410c62f0f42205e783835706aa3c741c547a183ea07cc0fb90388da330e449345d79a8226da2cec9b904fe228228fc6e50dd905660e7834082af076c1f6847a82730e2407940dd823a072c1a086e50dd21a043488c5280df1b4406e806f11fa23fc47d88f50a9a23dc1f28ce480df259c06e86d100de009409c815713f227744e3881f1042153432582f103aa3cc44f28159127616ac18d834113a61ba437086df0dae10dc4fa8401154910de1c7815d0bae3af428f843682b3207c4108f3105e2192c0ac451f87f20a2c52b41598a9a27940ea811d06821ba4348870702b205340aa89f502fb116c764415982fa05e41e083b51fa9055e09c815701ba33840ac859d0da20094411882711523f8c358855513cd0566368806f004a27044ef88111026153479889d70a3e2a940ac46d59db63a0401f80f28a3f15344eb840102b30f944ed41578c9203743688ce102b2147c0ab859d9a4215346394157927a055c4e8451f93be273c2a688bf07ca275a0acc0dd19c2192409c86d1004a056428f831f0dda1b943868f210a9615342a4859d0d62205a2cec62b0c5e16ac149859d07f2100421389ed089624da28fc93d0423115479041599eee24ca09cc0dd027227f44ee8a4b0dca1d3c68382f10c9627ba09cc0dd19c204e20abc131167904e606e806f1b5a302a08fc2d705aa04e410c40dd8da201bc012862b01ba23f447787a10f4623fc47d854d1e62192447b811f063a234c0e8845507ca11e438c8701162a3f5447c8151871a116c36a411f81ba240436888fd0a9a23dc47d88ff0c46054477382dd08a60f946cb40dd80de08444e586d113fe15344f480c313f6075c23383310c46054477382dd01ba0c7418c893f13aa04740a988f113e50376108862302a23b9c03789cb0da227fc2a689e901860094417882b1e62160c4fd81d7066220a441682dd0a7a280c321892d127e0c5c4ea85d513e6114c1f2813301ba42d480f8f9114ce29440ab8159023e169c28f805506d20012496c643023a3d1a479c1bf01ed0846108896291e304cc5a947818c46157e17c8ee68423188c0a88ee705ba1b44108855f0f02188c18e854d1dce0b746d68ec0914b06fc07a4781857a1e02445d0a51d911e062a683e51269157e3118ee705ba110c49e831d1b5a2802221c623139a3b9a15ec6491eed084631181511dce0b740eb8a390e361a2c1088917063a3f22108c6231dce0b7422a8a3682a31b44037821114f6110c2af82bd02a1166e1788a4b0b462b5215ec06f0422110c670806f057a157e592888088873bb44f04151915a22942a681511a410af60378a7b0c9214f43688bc70a9a270c594838d07da18ac15e84431a4227042af8b3716fa276a2afc06f0da22f1c0eb854d13860fb451c871d0e9e19242d1904f13b10af603786d1178e153415e4443926609d449642bd8c923fb2108c96712c63fe43118349035e06b40e486490da20094315853d0c5e157c47e88810f421e8c2a4854d0a963cc447b83ed165211ec108838d0e320b8c36b88f105ae0a2c2cd8293088623cc75e88f884231b4447e854d11ee0fb403788ef0176152c2a486230692078446981af035a07243248467004a18ac29e862f165211ec108838d0e32240418c88f302a60af447882d72016166c2eb8c708abf188c1a481e1035a1924368802505de40142a4854b125e222c3c0811d0abe3d82497c6d10c460d240e481ad03c240142a5854d0a920bbc0d78649004a18ac29e862f042225047f68319126a24c41f68b29147222fc1c68719125e1b5c16b828b0b363af42218938928325044f583ed1b290846324862b0a7a17b44e2893507da2ca46cb838d088a084482b500585de1924456893d07e636522afc4450896157a7fccff911b20c7416e8fc89ff3236448b89cd8c9227327f6c1511b29271631f8fec8da301bc4e284d4857b))) (q (q (ReplayFast.packedGroup 6 0x13360438211099a138c230831d0a921534037826f004a18ac546898d0fd63714798836b073641ac4c844e382a201bc108826f010e24742718dc48ad721741f288548aa7182c4a944cd810e0544605806f02a2021c6e2844385de36b221bc1f503ee215c6b88844857b18fc2298f5c842308440d0808712e90846043806f004a18ac2a6854904220af4421884114363cc4266831d0632252450381cb023a054c05381790d121b5c38885ab086e288c22d84428a7b0f9423a44cd857a08442a6808700de28bc7158a26857b0544108c0870422284c513854d14360f943b34211857a153404380250c560844266864b03aa0bc429e83410dd21b8436f86d71076286441e89471e620dac2d58a21086e0c6c502453d899a084401282f10a9a18ac79086b1088e20dc4a28839142e0dac79844cd8422250c5078025106a20cc798854d14121524315846106d60e6c1cad06b14190846037802503960e5432582f106821ba43488211107620f479885490a9a18ac6148445089e2884221c4011e7e154a108c2f104210e560378a0f014e153450481cb07ca17da15ec08700de0af46dc4301835e229215ec0871816009415e808700de18fc1808a0f03aa3a84371872d0c56251c41d883d0a563cc41b58a21089a40ba180c2bd010e0c040eb854d00de00943158833106a28244a18f3107ca14ac1b58b2b14190c0617884531e410af604382bd039601bc5078a291d421ba4348845918510af6043854d057a287450a82f10d610af632481cb0a9a01bc012862b08ae3d7438d87250dfe1cb437585831d422834419883514123cc41f2852b014e0f34266838d08023d220c0c2bd030201bc138887e84b7115c7e3825b0db609243488fd6857b021c0c088da84b73f1c48685f48303021c3eb808702a228c4037415182a206042b586231dce110c1ca82f90632153418e806f066214f4317899b124a261423680c3039604741108153014e05e434486bb0dae096c180828b0cca082409582da82a306042b58443072a19240eb83190c463b9c16e854d063a009431582bd123e246c3d987b71e6216ac1f2847b0e321b5c3808711086e3f540a889228ad70e542e78181072a0c74037827105de19247bb8888888706040d08087175226c418e86490c463b9c16e8f77124d06062b58087072a110c2a6854900de009431589b513361fd43fb8f3103020c5c149898504420dac29c839b135614ac6df4181936a18fc2d181811249173e0378271113515ae22181a11361110e04381a1072a110c2b585cf064e0a4c037802504063a5c4c58221004a152c2a488051012129c2a689a100de18ac1b58539073626bc54a838f088e066c6de469387ca3e4a2e7c087034215ac2e7806e8c23168c3248d1c8b9f0c5c2a688cd125515ae3118ba91dce0b746d689b888870e54221856a8b07115c324842d049240ba2b5c06f04e206842b582ef00de09c4012864903ae04747a88f610f2e1e64222844b1e62222c463456b8c92075c46782ef1ea10e560438973072a021c271831d1231147e28f8ca68aa70e7c21d451f847a32da271c2ef05790e560438973010e06841ca84e300de39344bc44e38c463b9c16e8a251b5a28b21cac2ef010e0e52266c457195e2c8a1cac395175225cc0eb802512320c5c4bc862b0b4613343c2878311623cc42ea836b203e112445a44cd8a9a18ac3f087df12de3cc41f6836b1b2e11244b8439583960e54514863f0b46047453f8a1e872b072c3248f5112f106860378087072a15744818087072a01bc139827d099a250c5098a0f03ae15740d0802508c222a424283f10b3e32fc38e874f085e282a266c06f04fa09cc0438395142613345074395804a1574454808703423ccc18c8293063a078c037827309c6080c48c8a95023a0e545fc8041018a02d2266c11d0c8e3d8a207ced502f10686043806f04e606844bb42938a2a08c20d0c08700de09cc4b9806f04e625e42928c9a810f021c0d0415f8c7e315a043c06f04fa057c043899282bf057c04388e682bf057c04389b28357091c1228c3482bf057c0d0c0870a9e26c20b0c11d1a01057e0af81610aae06820b0c15f010e188c77382dd124a058418c898502a6268c0998cbd013a3d6a0b0c92500de191c4da85a30301057e6b380878a9e021c474854f00de057c0b08baa82c7417c82e416182be021c2a785591fee2674358899482bf057c2e7855702c20c740b1840f1eb5058e05b815e82c3188c77381e30192129425185530aae02dc03c807b05f2058468a8be11422121c7ad4161894a128c0d5816304be05840118297064d021e04388eb00de0a4c043854f17550a4e043855905260fac4cf4395980e0d961238239198d0a4e0af80870c463b9c16e864d0ab20a4c18e83191252262408e815306ca01ac59843659d6a027422a817a852701bc46689ba810f01bc13e808706ca2382043c06f0ab20d94613815f04a2156406c806f04fa0a4c1b2808686d7117466f408783ae28e438e874f0c9a26344bd8f2d15ba04c4043436585261e040af429380de09f40af85cf052623842ac862b0c463b9c47182dd07d613341b288ec86d30b0c2ad4365938a365c46884450892337c47242938526075c326806f04fa173c2a78559004a309c51c82ef0e3a1c6c3a7872d06ca24741b5827d13323c7c62b436583ae) (ReplayFast.packedGroup 6 0xc423f81ff0d4619b403980df16b91206554848117760eac5e2467588e2014c02a8bde890342645ec83c908322e6223fc47f0cea2b642408675968208e45ae448197b60ad456b8b5d048a2aa40478041170d11fe5ec824716b911f632282ed0e861b9473e86e2844f03fc2c283fe841b020c240847f08fa0834113448183fe19d434e84810d5e089a33ac67503fd20b6474811d124d0afe171828d0b72175415f882c8d9b195c2bc42bf8d9a1b5c15f4a11835e0d22507c3390aae18ea506cf310afd28160e88f7088d711b4233846b149105be0b78a0493cf00ec4f34a0b8c0e14e2504ca0113d611021cbca01094e0e5c220415985d60562503c89b07ea26c24f5c359098e27aa502c16b0045280e0b88fa6940317842f284a693fb11ac23389a293f7032c1f049f781320e824f9c6530af927be02180ac93db1434287843a93d7143c25349e9892a14d24edc04113b5279e048802293c3042401149dd8d4a2b8a4edc1951ecd276625e81fe93af137402986ef160e3a0c1074429997e3fec21449d585262a9c37c49d381362c3a4e8c0251cf1273e6258245047231724e6c00b162d272e24f84910a71270e4e182b5055633724e3c30f2069270e65682ad1a79262e2a78e911316099a4e0c595053516062c08e90934f099c73080d10435165e00880cd04363a422c9c5970b2618ea4c7cb731d120334730498b819a08d24bdc50d0a710a2667c82a91c410a1614482848b1b139c10d458b8b1a162c31d417f839a02840bf496f8bbe0c524a8c125024e3cea4a6c64d03b60fdc23d49498c1606724a3c54d0ca6077c7ca49458cae15340658e790afa2bb437c494385d627da276c4ed0c7525062cc80231e760174135493f83e609b22b9c1d90ae524f61548cf28d77122c57845f38c8a17cc52544778c56187c2bc434389fe14042ec4259888a11da0d1c26f0442193c2a286bb04b2068c0d383428d771af435d86d90dc20c1c0cf8f7c8e0f3f4c7ea87070d7d00be0178912927301542b484ab180124de635823f1b4d24d60ee8b9a926709e4590473b84e61cea47aca9511e912d625e84b48967147425949318a2a2d121b5c5e106d524be2ee8b7c925b13c4810491b87de3d7a479ce5b11e60eec1e183a919092436486891b07760f0c63b491b98f60f2471a490d9c9238ec1de8c8092070f1c1dc8c7a92030e242bd48f787720e9c6f748f59cee23046d4823f18d923ce47983ab077a3952479cc8d074a324a478c96312ba255c4b388d915ba2592477c4bf0a69237e02e84ea91b70eb464748d783ae1d9a03bc07712c9235662283a51885233e77984ea919b0f041e38df0918f40a41fdc3f107f51d163268745196920de326883684ef09dc4c942e792b6259c1738956918339dc1208da880ef01dc4ae45738ae63df23a3cc2512b515ce3a38572917f1324454400580ae001245cc4bb1c3112d625a84af1ae522d625884b7097a397a275c4eb043122ce0058a92916309bc4b748a5982e2ffc1208c08912f382c1208da28aa307447d94277936209dc4b9408d811a02d212fc5511d961e620c0c25f0301197607f865c896712d4259488ba0ce091c64c824520cd221e697824b18cd221669a8da704823852437c3a9077637ba421cd9d048234a2358cd2b0482367a0e7c1cf0d6120f635d8fd28ecf193441e46b18ece1ac2420c00d003602d241ec3f10a4e3c8a41dcc6b0b8a31ba2b9c64f0ae520e63268f22906f1d1423a483383ba19447c041cf8ece07540e788d68d571384355413d898e04f2367c3b11c7d10be3678742860b19245f1842e857f0afc0d283048eaf116c306470583b620ca088cf0502221d5c1e583c71ca914f658a87050a7920be2d1882f149520ce05188b2905f2acc2e546cf9566416a30ccc7b01be3082036c2ef0b6e04cc03640db823a04c4174828d02a6036c660861917ea1b3a0acc11d02b11d863b0905a905b1d3482d414b829611e23cfc6490f3d20ae41588c105de2212415c2eb05da221a3c2c5b905ce1e12414c64314cd055e3908156904f0d240d782d8902f18ac3118fde8fd718dc31a862f05b6071c3f590268d57015c35547fd88ae3a7a3f5c6370c6a042c5a6414983ae05223f0c64b06811f4627483748f33032c1ee47858c962fda3c1c05500563aca3c0c64b214d1dee17789c48eef115422389508ecf07740e881d711a91b7e00c829e8db706bc47946b19212072c4a6418382662cf20acc1591fe6060a348c5ad09091a260e781591fe605e2289c513073d19962c88efc8117023404581c68bef0fcc1f288968b9f41a405945839f4614e22a9c89707ca226a266cb811809060628a823282a3025c0e34087810e05440c081a189aa23a20c0c06f010e05446e5802511ce080c0c083190526372c18c831d0a9a06842a988db11a2237c22a82211b850606037808702a2153447381a11b96009410185490a72060418b829312a506861f288e2830306040a8808711d6239c311806f1b963b9c16e88d1138a23b20bdc1ad200505460bd81a1010e053c0a889b6842319247b1417b80de021c2a684cd02f636e418e89bb119a26ca0bdc4cd0a9a01bc1088181010e188c6dc8929133e3b9c16e811d0b060c644d98989014e115461483e50442054c344817b0dae29522c1c929023a26ec4d98457216a269a271c5490a71)) (q (ReplayFast.packedGroup 6 0x195477381e30672008424c81731fde071a26cc61110b2246c30584d88c231364305885d07c621541ac906a89b3062c00e8355001e0d6405a88f283170f8c00b818b10aa007424f835906b6204c308886509b23dbc11a885d0ad6280c29584530c86373c42c44d9802e062c409861110ca217c29283e310aa124424f853306b20d6c3b284d9140621641c78e0289b3204c3b2886510be19042a1884707ce136477a873d10b21cb4598844516251846248849f0c2214d400b801d093e185a308c017003a127c30886179ede0c6c11a461187c6005c0c5885506b224bc42c838f1026217c29387651c05062e0c5831d0946124400e849f06aa0d6c2d78317046a3dbc388842483171844064801d093e41a40c58e9d1ef5062e0ef862f0c4618d43158ee70592062c13146118192007424c90691e2e066c75a4483815a23d200bc4830c2e005c248801d093e003c308877d0f6e066c18b82351d021f743d147e78596086a3bec611063a1e6a308c611063a1eda308c77d1002184440447dd8a7223d2308c2ef03a6111430887f68907005c5a687dd0efa0f8c3fb84450fda02840e683ed06b20d6c4048acf0e361a2c7b584830fce280c3f94b4d802e05d400e800f015a0d541ac860b11e52d0677c8482962714942fa40178c2e2c4c00b47118922127c1aa8359032a1c42589c31d0922007424f800f016214e459240178c2e007400780af164a124424f89cb123614d432a85fd0632008400b801d093e12644c5823502e6086c78481b1038a06fc1a482cb04c5246e1ac835b176121862a188388e2314cc088461790ba1e2c1f1885507d20d641ad81db1236111430b88591406211c43088650c8611e438d868b0e2228160518f6a90c30d6c1ac861710b2280c4238aa50f8a21843248a0510251c4622e87c48c2f0f8c42a838f123611143c581db07d202f45a084790e321c6c38087110dfe0f5458988131cf6185c42388650e722d1618d87c496831924430491b8f16246c00e800f01620f8c42a83e906b22d0442c8447071e3244052881296830d641ad8a031662406421d88470f8a06e42ee8f0910ca087c36e4b3d832a109248dc85f0f16246c13f881292371e2c1f1885510be0fbc1aa835910ba193448d851d1cd10f8e2ac83e29677211c2e98a0310b10f8e1ab835901aa0f8a59bc54d07b52cc60b3901896531e2c409827110692c961aa835902212c8e7f88faf1fa52c8600e800f01612c5e8558e93021e3a3a587ca3320212b7656e889a960f194c1b84a0582a611540538a04960b23d43ec4af583a2112c6c34af1949223ca4e1c45703a23e420fcc9c303f12b8e285850d0c752ace559814e95bb09ec4c940d78116035a56cc70d20ed2b5e18c8a2895ab12f45ba4ab3948a2aae0438a24946b153c51a4aa984ba3f9485f4aa784f6265a54dcfe703be071c07a80a91cfd2a4e28585111ef52a2613e89b0916b404428988b494c712345314a7d938e0d1c31d4a7b933a0fb44d848b59d12099a25ac8b5096a35742558d5a94df35341238e48828729a40a14a6b84a63162336c66d193e19b464b866d0776322a533c375092a0e8a52bc02514dd28a62888a2894ab0fa44cd4a49819603141cf4a399c8e0ef463f4a378af6021c29c8a358ca615fa517ca69016928b6310862f0afd28a685f8231012609aa513ca6912811f462a687d0944b03241354a2383a2112c23c4a218a22121a50fc6531e8528766ee82a919b107e60fc8d5e9437386463782431b55286610d8f1100c2398250bc1cd01462a124eac22f019e27524f0c4c70a690c0e10f8302922b05ac201843c922300f44f040c1818224541f3891081830f94060443588f23fd421a4a1580920e2a509c271017603a2382c3f30e0926fe1568d38937b1aec76349498cae3b9a49fcead1dd51b1e117823100321b1a367c4af0409155e0648be11cc2071c2ab8faa82a308bc04981508d8f125424e829f023d1abe6fc8c6f077a3832352c2fd05b11a8e1e083bf191919d633a8ef11ac519d61d583bd1aa919b633683bd079239c2336ce5f07863962298c62f11be0b62240c50f07410a861508a8888ff1284249853885130a2463b8c7b074a31e2144c2891c6a0eac7194289877a1b3a114c3bb045107e60fc89c305110dee1de83c91ad90d7624a848d0a0508f625084930a6108de24f84910a6108560fa893e841b08345cf8335042a3c3c8458b93076e2a6a10ac20d173e2d3c59d835d047a0cdc19c89bd066a26fc10a828d16d5085631683350c4e0ccc7bc8321063e1184306420d969e422459d820d047211fc57a420d969e01341bd8a6b00a642241ae8b3b042a2e8c23f8af5005608dc106832288ff0cd40d981bb06664274190831f1eae25221bdcfff15ea08545d18ee5046f0cd419b9023046d0d760268253167508a61ae8759077a0ee464e4001978a0004555909915520f0c5ec4001977600045ec83a9178900060008b051eae2f141d58aa8800b07ac00240018452244c2588001178a15bc5ae422989020e0c5cc4001845212045cc8aab177611fc02784f90e621cdc32d86a503fe2b8c0008a7d06f62eb436383d317891206238822908de120476c8bba89030e945e242299552120453e866d173208a420c82b517b508a61c382288cdb2aa41d88bbb079242645ec448189022f6c25d8aa90cea) (ReplayFast.packedGroup 6 0x34ba0aec15d1ded114606586f887db04cc3f742598c9a0962137c21504de09c43c4435b87da115c1ad43ed8f9611243e6435b88a221c2146c64308f509960f8801b03ea003424142158fbe1fd4132828308e608541f684790f2509963ef826505061de2132c7df03ee07cc0fa85991d460994317862b03721e8418a87f90fca1f8c146835b1ba9085610a81f303ea3a8c434447983e607d475144738fbe085423c84730f2111e63ef821507ee0fbc433447387d61e32234c5d5089a0e3c7cc421581aa156410a435b84fe01ba1acccd71a6e0aa46ed42b985aa0b4c3108a1082e305c415c429185220c521aac5590a250d2e25e84af1a690d067068cd1060f0ad46974305860a23dc70083a51be50c166ff8e07075a37c215cc1f703ea17a418a414b83a211541f980a302950ade6328def0792380a147c4b906bd09660ed83f7150908de1f2855a83fb02841108c5483f7190c7ae417397ce31f20a2ce5d1cd60e94736412d810e1d02007c00f100100860eb8c1a801f003c3f8401d85e222ea00bc6551dcd003e096800f0042005c3d6801d12361ea4223831d1e4205ca010c31d0e95003e096801d00420d54007835906b604a42128f2b0c0e23ca00ec017025a128c248849f0932118422d879b0f5a1ea43248ee3188d005e09982ef0b6e04b400b81730c96060c0ea864b05de0d541ad834116861b9437481170e9e1c842e4859f084a11142308f370f9d005e096831d02660bbc2db812d0042003c0948017003a05140e587ce828b16dc1778133001e0084094801d06aa0d6c0a2867d0cfe1a0c385868b0d921d4c2139077046e109448d859f14fe172c323825903f61eec227881c83f70ae40fe81fb056e0d541ac8ab70e621cd438486f5177e0d7c67a425989b612440078e8106aa33dc65984af00720d7c378865f09f108de2518491093e126422286c518521f3a00ec35506b619240eb8a4f028a167c34084250e3a096200bc12d023a1f3c0eb86490676005c08e87bd0f76007424f82330922003c740813305de08dc056877506321f0411080a507e630ec15a8304846f007400782370f9202d407983e51a25095e6538cc505563322096c12d1011095661f825682eb366c69382411bd504b612a817308d219143a58491001e3a0425185af025a1ebc52586e90e4205d43e9852310f221cc2248f3682eb00841aa800f06b605d406e8129104104b6096828f20b61d5437586ed0f590a3e2518491093e12642db85c2825b168c322834b06aa0d6c52581d50b361b94370847d0c2a16cc2da85b90d021b2c36b8521096617cc2228425022e18e415c82b7034a04b40f4824109120c1c331828e88d319142518491093e12643d18bcf09fa166a12ac4a30922127c24c825508d21e8c5e787bb0ef61b12234c491001e0954740801d093e0cec00b82330922003c29c80b511e9095e6cd8d27047e318212ac2550922078429184a30b5e14f400e849f0676005c1198491001e3a042518499069218f432b853311ea11cc3d18bcf103a075c22482ef1e990956248800f1d02007424f833b002e08cc29184a30b5e126416e831708f214f44e588f5179e202c40e880f0c7e168c234815d10323ce42db904f0e9a1b5c83e830704aa095c6c2453d86aa0d6c0cd8b3c857b075c15e452388ba2cc227ec5b71031136617887e088f317542e9884c88e7128c248801d093e1264362823311e90f8e1fa8a16837b06f431d43579d3210ea0c5c51d118105ce0c58173046f0d5c1ac879882e705cc43282370c22216211bc56b10aa21740b98865002e20d4223838f162a34fc3818701108e1c4c38c8b450e72183c511418b90ba05cc43283e31236216411b809d002e062c42f88350f16111c27e43e3846e02740c5885f0f16005c41a844509fa217211bc85d0316217c3c58017106a08dc22284fd0f1605cc432846101461f1211bc78b046e076c00b88350316217c2a28795164a147441c418b83161e2c42e823703b60f8c2228017106a11cc29e885888e705cc432823703b611141ac835b14062a9442387c501463ed21f1cb21002e0d541ac8b291fb908de1fb83ed10be062e0c5885482e705cc295881282e705cc42f8237031615aa11bc23708e6217211bc85d08a6190c23c8eee82e7217411b844509b205cc00b88350a8a204c1398744846f157442e83e30f8a17b400b8835166221642248237102609cc708417386ae0d641f5817289b3005c41a85450aba1e2c3ca81db07ee20da23cc35906b6175459d43e38bda0f8c11b835706b22cdc23c43e386ae136423c83e31572217a23cc85d03a2190c22c8017106a0d641ad88550ad611e438c871b0e021a2c3968b151faa216450188471ed60edc2fa44d990ba0744321845902ea17b400e8355001e0d641ad878b015e0fcc088847908c61c6c501868b140a211a1f1c017106a0d5c1ac89330f321e2a0c5c35706b22cda0b9c79910a9005e1f18017031605cc26c88550f8a219430b885f0dba211c2ea852307ce270c42e46dd82e6005c0c584d910ca185c42f83e310aa1f141ac835b14063e1c42c46178316005c0b984d90f8a21740e88f6f043e21941ac835b0c2e1b744238a0310b2358440946178316005c26c83e30ad513667958f5a82e7062c00b84d902e6184622d891a82e70c6400e849f046a3dec31a80c91f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x29b226fc03d0251131616182f8843b11bc0918abb043a2b4a225c5850b0e112c580446d8a0e142457d90ad15cd112e8508aee83bb07742db842e886f3ba42628abc8867014c028439386e2086a1c0c13300410d6e5bc82ad17c908765e982b51601048e0918ae1156a0aac5624123824608721a7c49d091e14d213ac27506b60d3c219435b875a0d3c1d38b96869f0e0c13a834f074e0eb45cb841914b20e0413a834f076a0e9c5518bcd056a3d5c57f4275a13209d21a7c433070a0d6c5da83930a222cfc0f685051226013c53a83770832106c2048ba717860d445db834f095a161401487270df6197c3358bdc87270e4c1ad8435899214d21c9c39321290ece029805500a10e4e1c9847108de0ecc1cd838308672e541dc8bb487270eb41d386350c4a0e4a1d9c6350c4a0ecc1d383ad07270e4c5cb43fd936a168c4d943b38702143c5da83b9172a18d43128393870615fa1c7c00717190e3625684b116210e0613a835b86b60efc1d98bb486b72f041d38bca84eb11bc2388ed904ea0efc1e58aa284eb2ab41e08bca84e3032c1c083e084df0bbc417419f8076401a0b8cc5b1b920862090c3330cae164a08dc2dd12920b7a083c1911d1502b62688ee88037041c543401581fe0ff2006c0a12079001600281f7003e00540f8801b03ea003403e84fd033e046c3bc879d0ffe038409082ef02e234e469380ad0b460bf418e880484cb0f2c6fb41fd87e6184a0f3c2b519b5067e0fb81f10317375470682ab1a5d05c60fb81f102af30f462f82ab18dd04860908dab143a04a40ca8c6f047e2b5420d8df882430aac15a8ccb0252065462f80e11ba9046e0fb81f10235030e6f68d2705563742002c2150186001409082790ff1048610a879304e61dfa061c005018608540f881f50242181c0ab87f90ef21fa43278b1f013a2c120abc1210c0e0c7413287d88243030c10a849309421fe43bc88050a8a14cc3ec873b0a4a09943f28573062e1fa2061c0050ff21de41fb87f4800b00142a684a509263bec4f985ae800b0014061877882372ffc60c8c0c81870fa41f9886680db336466582ab1951001610a80c30176055c036800502e2046c3dc87c30ca23ef208dc1db042a046c09082710142284c29d871f0dce2b3c81f8863108a177c21b411b842a112c08d881104ea3db20b8c867103e213c42d8171071e21c2002c0c302ae01b410a8005103e213c3e680a102e20c640e68a1310e221ec339815506b605fe345817e800b006c036800d015a0854061815703e207d40ed80050f721efc138817106321f2c3ea818b165500160ed8215000a04840508a130ce219cc29d87010d161c7c567819f109221444258fd5071a11542ee8433029a34220cfc171063221d2090c80d02e2206a002c1db08ce085405d833102aa112c08d880d102a1dbc18c854710622b3c3218b2b0ba620a480e8719086a2bd428387290b4e001208dc1db042a02845a08a128187055c036821506621dcc3c6876d0f221e1c0e8846d0186151c0b8878f02aa112c3bf819f06321e5c56786431656174c414901d0e3210d457a85290a421ca4002c5a10b660e4c090811b09be00120cfc26f1eda1e220abc4fd02ae01b410a87730f1a1e443bf81d102a608847e986bf0d7a1c8436c8fbb0c1e11ea0abc06d042a055c433881f0f9a08840e680a11fa63ebc5094157803601b400680ad02ae08540fa87c703fa20520abc7d902ae0852036c21509fa1c1c18b831d00da1e5c418885110d621ec0abc221014a2c8a036c707062e13f410a833103ce067c0ab88670ee2151c43687ab00da21da0abc3170fca076c2ea81571f2620520abc21502ae1afc7e982210fb1055e3218156833f08543c687910efe1e1c32185d504423f4c35f86bd0e421b647dd819f08f51c1e27e82150e161c44419887b10ce0c6c427881f04421c1c7e9838d0d7a24bc36c8f9b10e11c4610a885310c60c6c422881104421c1c7e9838d0d7a24bc36c8f9b10ad1c2e3fa87e90c27114c7b6451b80ce209204dc09b0a3608ca1c7c0bd04f607640528fbd071e03a43098fdb0ce11c0e18a81c704ba3d3a21ac15503a210d21f7c3ef121513b6048804501622a2c264850f0a72251c29a43ff81fe0ffa224c5d308921ca438c81fa89d313a4276442f85da10ba007c00f15351be6007901a8deb003c48846ed801e2822374c00f13cd0e5e00783968dbb003c500416f801e05ba364c00f14191b1600789408d3f003c4a84683801e3f9a340c00f1f510d0e00783428aab003c2aa467f801e232233ec00f20dd198e0078f408c73003c7984617801e1daa308c00f0e91176600785d88be7003c73f4023801e008a253c00f094d08ee11d82391f8508ee68f823b188916e62dc8d768b87003c03d8a2701e916e61228247194516d64df8d248b6707dc0f881f3056a344224dc69f19490b4e10a825103ee07cc24d81f505a6047c0db86290629166e17d82df04a91666315857e837b06ec0de449183a212422b5c5dd0ead060e3258182852305a4148453d80722762291c6571d5d13f6548821489672a3410a44a3811e271a24fc00f04a2085479d449983a2361a248c6430ff9122632187da890700e43b4425f84be27ea0c1c2f1030505660ea8158865f0bc43c040dd85d6037212dc64304b504d6197813488f33bfc5154473912e) (q (ReplayFast.packedGroup 6 0x2fa411c8bea8dbb14342f1c5e3094d004e00380128db3076c4a546c587161b0680a8f3c8d7f071421245e79ef6188c7734297852e0c542f384a68d7b0ce41478ee08d630c7c1948605095a25ba28fc5bf0b7a129a1b2c3650a3d04ee4e680b10276022a34cce3d048e3522124c2a91c3506ae0d58c2b049232da122cc7b048a3532341ca2904cd19ee00c813a8ce7320c1228d528ce3353411c8db28cd7354c11c8db6812f0c3404b90be8c7717f43028058836706cc0e180f684b7261c4ba89271362096c4dc46359d1223ca318c09916e502360468f888c4b122c10d461789de1f9a307c6530bbf021c2bc42cf841201340ad82cf044a129a2edcdbb1b820eb46e6406580860324104804d1db6122c246802514d23dec05a82350ba6019409f45d384361a0c2dac5f300ad004e00986c48b4f01142a78a690b4d16ce6538d23055a346a2d3c0b1174202d22d0c37d208d16562748cb08b270114058458b8916125451b458783c603d22c0c05309ba2ef22b9c8b11319155e04580b089a7134c2da453b8d82382a299c2af056634e2294c2af1a5d146e44588871c1505be0b7843e8a2f17f40c245078c0a1aea282c6dd087513f6310862f0af913b6085813a89d30abc1598d6e89c318b422044d3856a2872268c6b11bf913166998da50482384225dc16320be37aa25cc511111d11ce4a9847284773e9404e823b1a5e08fc6d144ad82b60a721d1c517074511c636e844088df3a4c7c28aba88db0ccc32b8184889712fc84640c7818e293221bcc631be20eac6f744339cd2107e4378e03074a37da078c67d01e11046032806100ad00562c28014881700f413143b381aa3b12164c33305960b24111838d812e015a1b9c39f073a145c21f435b80ae1a0c131400180021c0a090c00102410d46000851a833f00040cf428f800213a213ac0011381098e0008e868467000455440d78002035a112c00115c5088e0008a7c801f000400741518002054210ec0010aad08160008a0e83d3000433d41c780021602045c001011507160008592836b00042c540c78002031a0c2c00114e105960008b1882b700042ca413f80020592086c0010219016e000805a826b000413141238002176a08cc0010c2d02060008f1480ff00043af407180023a6a02fc0011d750166000863a80af00040e34051812213b45b9404f80020614743403787ee266a017c15515e900060008f8d005e000421b85070a520d6c31a81c508de3a347568049122613f40278051041207ac135803716ce2d245b18a6516a212b455d83b30ea20d345ac86ef01fe161434d83730cb2141459a807f046500de0e28635041209ac0008e8d0c4a15e40008ead038a06d410080ef175100be01789131d1a0002017c4f306ce00047568a14800309d400084170a52087402c8ab501fe2c44225808106a6048c2378471005e0e241c2811912262bdc57f8ae5009e0e3401b8b1d03d6015c37786590d36196c03f850517aa0e8c57d402f80b22ad42948b11010209d40008a5f00aa00a4575802f00be19bc37b828f08262bda02fc07101ca2bfa017c059156a297c01480810a52087407f8b1108960d4c091805f06b600bc13a8001027e104c57b84b906be1bbc37b87090cde0ffc00a8135098a2b9209ace830cb601540f584e106da1964039820f017a027e0ad813480b3016415a8351070610cc25d83890102134402a841f19de2b0202cc2750002104c2948ae1006a087407f81e901020d4c13a8001086612f402c838909a201541af86ef0cb22b5410280d9013e35a455840598a5210cc489808115c22c7437786f70cde1bc432f822515063a0c32d8035043a03fc0f4835302462b5408c841f08222f5402b80590816088c32c42258cb6020425e852915c200d45ee841e810314a4238808109a63cf41be837f0822244c1a884d1009e0e3415a803506ee10cc3a88aa116cd0206294821d06a62c442258af901022ad41be837f01fe244c52f838d076600a411286ef0ea20ddc57b422583d6196403f804f03d63a0c34d86590f4e11b41128251161a410457344d38a522b3415a8bb289a314a454182b514b910ce2948ba5056a2b2a20fcad10a522f3415a8afe8233046402fc02f04ea00042948b8f08663a34017846f08e2017c20f8af31db62a642688b8b212e2e0c02483b116fd1346017827500020f242098b7e883f00bc2948b8f04ea107c000443395e6107e15a8417158d017e294802f171e09d4000805f0c1610cc57984d3056a107c563443384ea00043058b8b091a13442198b7e8a43006411a443388de11c41cd83af1705017e24682750002017c26584d10866066c017846f08e20e6c41f443388de09d4231800080bf00bc2948b8f04ea000457982b5158e066402f841f09a50d6e2198117051609d40008521086609d40008415055a0a2c02482011f1a2e9455883c906b510ce1458275000210cc2838521882a048a283ce8d06a10706003901280bf09d45e88000805f1484746852112262af434c82b3038200bc0248ba5163a1bdc3378ead05ba141c02f8a82838318c416e86250382082416c81b506920b7a294c275082a0002290c43304ea000420a852116220acc55a4521855e0ac4570443384ea105c000405f805201d402f84328a0f2e3c5708141150513f627e8037005a297227ecacb0052) (ReplayFast.packedGroup 6 0x14dc0228fe900b6078c19986db08e619e4463414380b6078c0a140e7804a09cc0738d00828703f40228841116619f407b40fd81fa009465040fd80b603f41c58edb09163b4207ec02501fa328209ac0071a2e104207ec02500b603f418e831911660a6408cc31d1166210418c81e306661b6c0bd80f702a219e433e88c70082254c30388c70ab5039e08e8918811b023449389b7137226c45b680e6822308bc08340fd8db6016c0f1833302f619e429b80fd020f231c23940fd80b600941c58a77092a3b42046c27312ee24644b980fd12f10196266824717f9016e81b802580b60094032854f1d46041c0888fc10119044632981ab0bfa01fa083c57b00c9023603280251ede2b7402d8fff011a147438882fd04aa20ac13d8738811b00940328f09019a016c7b78b7080cb0234083808700b63ab418e8025007e050c54a821300c9041e043802500b614dc7568e61019a00fc5b88a9480b7046439d808700b604640838213063a19540128eff1ef6099c73086d1037206c40df80cd06920b2c13f8135023a17fc2ee83a3043a08040248110843b2a5404283648427195401283390bfa021c1338e6100b206c41658348820f00940438f7b00b6099c109827f043a01240128106843b021c0128267023239847bd80cd0a6e2a540428365023a1b4418b85930d89046604681190af506ae2a78251042a0ce40d4c52d0ca614bc2fe81638a3e016208cc08d004a3dbc56e81191f1a009477f85f704750466012808d00b63a8c10985a7020f11e41c5408d804a00fc522406580ca19542fe80618672099c73080610e25019635d8a57134d016e012805b010e099c73081b100c213b410d848b011a1aec0328203152902361c986cc80cb0234012808704ce3984030821b09163b6c24b805b036213b403285d70b3a16bc14d85a30e690236012805b00ca0c5c0594065867203245f081e31d6a09a410e80070312023202dc02500b62e447518f0900c2086c27784970916019419080251d460ce430785fd0231019616f82fb004a016c5c88ea31e12018410d848b00ca080c12a406580b62e442a780251d463c24030821b09de059438882df05f6125c2458edb15ba16bc0d4866b0b46265a02dc025007f021c7bd4025820e0194012805b010e004c00080870d9a175c03e8009007600f401f81ab02c60c5c18e82350b3a298c2d185b882c709fc08e86d08003021c0098251042a0ce406481e300f609ac2e78ee70c3e1954000800f064d00061098251042a0ce4184822b061a17cc000405b820e133c03281e1062e016c7568025080a058a009c011002510160328107099e078418b8ef300b7094410a8339011e0624243819f00b6125428a80c9080a09aa267c1071d5a1894267802502c60192312c4cf1eb60192267c107011e2c0a12ecd531a760ab4655410780ca009404386cd00ca041c75a80250bae097434b86250da2167413f8f590406168c08e84cf0cc1097603281071d6a009412e4625862e189234bc3190c4b1ccc10180092165058e04386cd11060be40b1427d84fe1c2c2ce877b0da109762bd8b2717e216b4445410784fa023c2c9838b020e128c0328625037e097435e83478c420d1c16c462584fa021c032826b01660c5c36245cf868a0b22202c0ab0ba5041e0328025080a041c0d882610d9a13b4059859d0bae080418b84870b461274531829b0e6916b62b780e5113913b632a8d74820f041c202808f0b9e0192202caab020f019419c825d146609f408380450715041e7458107062e06242438057092a3eaa13ec0b700cb0194012857a80cb019452280c91f4209f2124c90514dd0196522827d03be0ce4064818900ae023c12882150156101402d837f208e3a242f984ed032a066c0128ab305f60b7c032838519c6091c12444418a4e2db2124cd51049233c2202ca45174209f6202802504fa0dfc2204405880a09f6194808f016a010c022803b008209f45228251042a1b6c3128309045a0bf416b86d90a3e16b43a44625811e02d401d804507161b045594441a08e231c744888b009223ca202c0f3148909f61c58a33156507763998203000e1892012c511012e077430285fd0c16181c0128319063a3c3c85f84410012004400c8727069e2ddc2648129080a1092012c1dd146a29140648025063e28847d0402596ee00940ee85fd0c0a1324265848b069e181c3058097061208ac18d833900b2170434b86d9148a094410a87490e9603cc1bf86f5208e3a3c463827d20191d2e4598b888e9307e42ad83b907e226544748d471e411d16128821506720164135851f09de086a0eec1dd0a6e1cee2a78fc084ff21fc13f88e88e6b220c17c86731aa638745b7893c83bb025c1948321045614dc1b887350e22147456e873904f622640ee889e8e73265c64d88e08e6b094410a83390192077c79a80570822086c2f980ab060106a613d887f113e06a4448472784a2085419c854f0a5e1c1c4c546d99512264a13ec77708aa09f448e414b8e222b742fb814b04f621fc690889e829722544c186d9131902f605e814a8e3f0e2c1b381cf129e243c5238a4308aa3d7438e8ad9147d1c4e040821a8e23266413d88a08e17226c13f89b0839b07440e6889a8e0f0164040851f04351c0e6a68d4907a6352a37dc2a9056a36ba203c0b1080e0672071c0e301ca))) (q (q (ReplayFast.packedGroup 6 0x4553889e82570ce41118009002200642c686f880cb019409a8001004a0e245f8812d11160394095837d208e25fa096c12d0a4604aa0a2c2351316139c2cb412d80ca04d4000802507122fc40958a4504920df444583b301ca04b209ace8d004904b60008add113e22542fb8d20825700045d4812d0fad01960128edd0002021c1c481450666096c534808502560d14123826700ca139c09a837d158609c42818ed3070612a42ad871503f203947e64271828a148c12d4247828a096c01280010a4609c2095c001010e096c5348085028a00941c48edd048e398409581b1161609fa123c025028a000412382718bae0d742438317063209f212dc001010e2ea43a0814585fa000404387d714d202141248a45004a0e2476e812b06fa0e0c2be83b30ca62b7438880b303363a24229852b0289043638b810c8493092413d88e08493000443f42478cae3aaa10ec1b50d7d04660f08b0a820f12fc4de8f290c0a2acc1998106800300941c4800101e5041e10e89bc818314e4459849d0a1a2e72000c001020e03040438a6901920ce404382f904d63dec1658222820f046481b81e3004a3b74043835d04e229dc4778106843b145c763416580f23e7a08cc025023215d42bb9043097e14740008edd02ca066c0ca82fd05f20ccc18e8317128a087429c81ef044a0b1c1c18237846e25cc4c283fd0442176a11bc23711c6267c64d89a082cb009408c85750aee410c25f800101820ccc17c830f108213fc0cf83270bfa05920cfc6dd00be0b1c18a413f930a17544da4119825a030617e8001804a04644a4835d1dce188c0f18333018203242f3826b14d208d4273830d00ae3eac00080b68183009408c894906ba29dc0f18ee70c4609c400b89bd1dba254c09f819504e6030209fc0250712009408c8949002e26f41ae8a771dce187c0bd81a104e6006c18a813e8233067c06483390966009408c81df0152062405582471e6a2aca08cc025023212fc0cf82491ef63dbc4544249833e04645498025097e14d408c84a3033e2a4c01284bf0192153c2bb8a4d0e89046601283890232067c0128edd04923bfc46389528493067c08c80251dba023c05a80410492139c012850306ba130411a83090ab616844634249833e032407b80251dba404439188c70491046608c819e848f139c20885d282330464757419f8472372c81b84b3004a3b7404e825b03be02a40cd81891b8a067c2bb8575097e410c27f82711b7215cc5b98471048e302c2fe852d070e0d9402c4387a06e3714259851f02360f94338424783ae091c30a8692848f19240eb8467004a13cc19783950662151c2248990833f40dc12d80ab0152077c6e584b3004a3b7427f808702e215f413886210ae61a04139811b013629bc1be87030d32091c0cf425ba06e12cc01288b304b615d425f9043061e050e0a1831e86cb06cc1c3832282870cd40a1430f989205ea12dcdcb04b609ce0128edd071204aa12dd0371f1604642be4239832a1d2a10ec4c1036a16ba10ac71503f23f343ad4213844a14d20a0ca7708e504ae032812b02820d920cfc3d31c85017e19a805900be178a0b2c52d0a3e01c209dc3a51921039e28c830e80b717a46b84025804a016c073857b175104ae0958db504723542095c2470d59039e01280e700b605945d44111832204ea086c03b1a2e067a073c537010e016c012808d9f821f5a02dc05b025615ec0468025206e01ec03c805b1d5a0c640f18333004a039c47a830102a1039e02d8ead00b603ac0f18333042a0dfc01280e701520c5c0cd8023045e041c08683e104be18ac52d40e7804a068405a874b01ce023c10e408d80b60234043837f13f604ac75688c711150236043805b004a40dc095837f13f63ab404680a9062e0442046c025118e023209fc25b027e09cc29289788257021c095860504263f04043812b00b61814109831900f23b9c2fe833300b2185c51481e309da0b3418e8fff06fe01ec17a89fb118e08ea17ac08b0169085610a82730ff1084e012857f206d04ae17a812b129214da0b4c16900ae042c18a413f84b609cc109412b810e016c7ff807b004a40dc2598db91b9603f42bf8dc50c4e04ac18083290642077c09f80c50cfa4104148859a82570094821805b01d603b41bf9037157215cc605851d00d60dc40b88fe900ae04ac00e896d07ca12246cc85c5153d0bd604382fd1f8214da02dc05b0af6016c1d182f481c708ec071855285eb016c01282f507261f5a248c0110cf511e602b8347859a016206bc1890116035c00380b0861f0c3c11842f580b615ec079834700b60bd418e839285eb016c1a381df031203dc055802520863d5c259867d02ca03f4012832118160c541488db905ea04f416f85a30cd510161488320868f016c2bd805b068e0e8e297852d146e016a1a3c05b068e0e4e32b8fc113a2138a1a3c05b06520596297852d146d050e194831f0d6214b428f81648233194c19440fd8c3e166202dc025194203cc0128ca10402016c0f18333004a1b6c0bd808b0cf203f418b831d028503f602d81e306661b6c04580fd004a02d4022838b125a0d1c45986db03c60ccc0bd8679010e231c046831903d2046210ec82d06c9084e4b58979123212444b940fd804a03f46504143845e14dc08340fd828602a402d8317063a03f45408025045e) (ReplayFast.packedGroup 6 0x3cc516817b0db6169c02280c7026a0b6c35281f70cae078c3648057052a19f209ac12309d605c4583857e80bf046c19b807b0182017c32b81e31f3a0e2c07e8165051e04d202fc11b00f603041c58367024614740008a2d01e61b6c04e86a5125a13c41028f53146a3dbc0e783250c7a087c184824f05ae1ad435c86b705ba1c3439086e7067a1c7c02f845303f5046e08d86570abd091e22c892482370bec08d807b018200042ae80d9181e37a469384b1005606042c08de1146635ea11bc67511a908c64818e45077a31f200ec1330039088e6ef8de3075a379a0cfcc6f1a7208fc6d5407b870a01ec03c830f018203f407580ed0076048c11186230c6e153c2a68f8b00ae07bc0cf823108fe003c1948ee7058a0c541934231824600043058304833f048c111807b0a9a07bc311855f033d088e03d8079018203ac01d812300023f042bf86270ca611fc111811b05f637946ef83a50772378c0fc8de6833f000408d82fb046101ee1c2807b0602153c46f85490c5e00040cf86a505b6161c4478a49019a08ea0cfc07b0c46157c1bf819e828731846ef83bd1bc901ee1bf8123018228b41808fc10afe194c0a184c900f601e41b8847f01a2067c3528f970192088e0078328843b383466882ad1ba9067e55c811b0b360bec744828882870dc429c8b7b15263e5c10e41399a5237e41558dd28183048c09c8143044625140f780c1033608da060c1230272088c0a18389016e410c0bd85771dce15d425f847f06e20c9c0cf80c0848b0cd402b4223828604e409184bf048a02a405581df033604b429c847f16f6143c0b28023080a088a122c329028704e409185750aee17f40a1833303c60c742368841026213b20a1c1230a5a04e40a189471d9a182c11bc00107060c12118cde51bc60e946ef422380020bec08d8de71bca0e9c6f141438272088c0918575061e12fc42088b30285088e0918a2120860c6c0d58f35149a163210ec6a50b3508560008c631a5208fc6ce4123824615ea0e4c0011af2343a0c0c4b100563072091c37d15720e0c0008181027213f45b08e0b1bee10cc1dc80911d9a144c70881230e82130a0c0c1c909fe04e40c08f6f02e106060e483890272023c0c0874109fe15f43298329040b2e840b841c9870607220fcc19b1ecd072609c8edd039207e41dd810683f307e40e481391dba00041dd8d2883f3072409c808f1e6a2c6c04d83bf07760ea4729819b061202d470f8041055233d20e4c1391dba11cc79a809b000210ca083c001020d047e19b84a70a3e056c08f41c78a3201620dac001151e2d841258ae8835f06bc19b80e7061a11e20d7c3370462054428c834682eb238417688ea829723b417789ba820f041c6fb41458002229209ac3750715034684480d0826314b429785d902c504b62fe897a820f000442140e3800205d2068c0011666411454740cd886e0ef41d28c64810b000450d40659b3637ac1218c6080bf242452090771479009625b88b8800300940328001020d004e2ca84e905623412000c0250712017c009833300ca00942bb84bf019a00047848ea301a2185c2c68225035614e2000c0cd004a13fc17c800114620094746805f00260ccc04280650aea15dc07181b50b7a273c03885a30bfa2312071c0011462017c0428065000a198c77d81f9139d033602f8013010a0094032857700020d240d8837d1d8a04d4071405f80ca009400984bf066604b40668097068a071c049805f217d04b606680650a22004c19980250aea15dc25f8001000a2c2c0d781b11d22139c253815b025a147c16b412d802603340128065097e144402f8144819b01940098025097e3f1402fc31916f5004e03280250aea15dc25f8001000a096c27f82fd00263c2475181b9037e03442c681ab059e0b5c31483150641004e01280cd04b601942ba800100be004c793405f80ca144404b802504b612fc02f820504120094124812d00ca033484e811704b60ce404282df0b1a09145f784110296072409886d30581017e01280cd07060924032857704b615d40008005097e13fc096909d022e0214279868300be16c428f832f05be09145f788bd20e62b720a5c00111210336012838304b6021403280250aea15dc25f8001000a13fc0a58f091d4606e40d881bf019a03442c682cf035604d41c4804b093e0a5c08a84070649052e012812d049213fc12d833900ca15d42bb84bf0002001428884a702b606d409a838906fa052c17d820583562dea0a5c0850ab60bbc5f786730b4a0852090c4bf0a71021603280250aea12fc000823714d2164c042814b044635a42bb8205067215d425f8005048e3e0c7848ea3161606e406884710b1a185c0d5819f00e2089409085ea840b13942738204829700940008237067213fc032857514d202142c98d690aee12fc002814b044a08720a5c001000a08dc0328025097e15dc2ba8d69067229a42c9808509fe091c7518f0901a2163416781ab06fa0ecc0dc8629062a052a123c511043b08742534205848e081211bc00116de0094000825b00ca0e0c6b485750aee048401280650aee096c00085751ad20ccc27f837d070612fc11183db1dba410c28e80050cc602cc4e6831703d23bec11b4121866604840da842484b700043eb424789463a8a086c03b1d720432111c50f0b0507e62d188c4825b)) (q (ReplayFast.packedGroup 6 0x3d405e816506fe37ec6f88fff1a5e004c287825b073e0e841e8904700ba35fc1b6865b090610c435741659d5a05d40b280f505fa000471a8ad51a9905960ba80f505fa379207ac38501e9051e1ae843681eb0e2407a816506fe08dc1808297017a09e408d904713f609dc29883f105c903d60b28237052e004c05e806b02762434222850f1492161c07a81df052a15bc4748995136220b4328814682cb08dc14b801302ca09cc2878a490b0e05d21a3c2af1a010b06693834719990a5e1c282fd06660e2414b8237153a0c040f18678846f02f423c405d8666017430b8f9711be1aec32a8236852f004c05e82970b0e03145b982730cda00042b78964852f004c05e825b16e609cc33680010ade1cbc4564279817a231a105c333010e18ea097d0471751046e0658586819b021c7bd814e802702f414b8385002623cc06680170a6d033605e8297070a11f44798fff019a004c03c812f0582046c4798587018a3d6c000827912aa4104305820b04a6370a13cc53711e504be0f18f5b0666185c4678f970c761aea009c38508fa04bc0098fff11e5004e14b838711e609e418e860709be004a13cc39511e504be1c282891d5a11f41c280bd07120334000840712ca258c1c2811b0002082c09780c084172b540ffcc87076a3942097c2f9057615b41c2811b09620dfc000806b082e00c40ff869d0cb63a0c09788eb10fe13d413c820b06d20b02097ca51026604bc56a836f1c9d0da617c841506d111f61c280bd11e63a9c0374479940e0fcc1f8889c88e30abc1588cd1083a3832236c53319520ac466c429788da0a5c066446d870a0bf41444147828e075c7a544079cb2101c73344698a523342233ce0d05663342066c385019911661588e0c85d70ad4668417582ea0bac17789968893334415a8e0c83df0d74477406d83de01b201ac03501350ede1db8459089231b222cc3c3075231921dbcc671bfe0edc70544498756380a01ccbe718ed00c601c803082c70cdc0b1443795e2161a203c3b1192d101629d8dc687a70f4c7ec8c6c87df29242c343d3875e0f4a1f2cb0f208d0b061608c510762364a1f1c64707c50f4e1db8c62864b193c1924033807200ca01ad0471d1100c60188035186100764ef89ff11fa00744f843a381a218ea01bc97f14f625fc1f78036806700cc61e4213898e18041094395817a14da1c9c48b13d109a6840805d20fe0324134438780163c621b2ccd51a6a0aa46ec408d80be021c04643478552374219ec00109890cbe00084d0864b0bc451d431580021d9a187c00111090bb60008b68849f0004127424d80020932143c001050d0b6601c906485070a0c00242d78612123c24686df04690b3e297852d00be001425342c98c8e294a142c00105090af66668d27056a37b211fcca9198608fc61640bd80be096c5b883850712017c12d80bd1f8215342898087019902f617e83850712017c12d806b057a195c1a48fc103c2153428980bc857b017c12d82bd0a9a153c28987d701990af648083890afe194c1b8805f04b60dfc1648b7305790b26516805f11963b141d981bf04321f5c16c82df02850b066c88d8f0756313a05ec0cd0002259c446896312ba245c32480bc857b0a24066829780020f3a066c0cd086e37fc1d88c66852b28e471c425b80123ae2125c0011952335c1258c2c80fb00ec5c6807c848f096c12342919bf234a415a8cce84ff0f14703427d85ae3eb42f940c180de399464a83b11cad01be060806e84e709cc6368f6518cd09ce1398df104f70f24705427387860ef46fb42498492379212dc25b07720efc71d427180220862137c99313660bc4473413d827a36c212dce491c6a0f1472242499bd60eec6ef413d9c6204f46c5413b846204ec1e08c76848f392c71b83bb1c8908460878056840b0f2454741659bbe0ef4630413b846238da095c97d136a26cc15f898481030714282406f840a3c0c09d405f8102252402f83cf00be091c4ab80810fb2059409584ff0a02084436a806f1a4e0e0c56a8dde848f017c46c8967010225244ad81d502ca13cc3c241658102252402f83cf0256017c04086530afe01bc2a68c731bc904ae02f8081129204ac279895b11b225a41378966827b094c355412b8af61474040894900be256c46c89690492259a040c2fd03c605940f18657027a07cc04086171ede153c0648f53059204aa040c209009a316c7c780fd0101084619b8653026215f20f7c11709a504f609e821100be236427982dd12d2259c2d185cb0ea61c8415e8962827b084402f88d9048e0be40f78917023a25a407986db0af628b416d82fd12ce04f47e085a3003601bc66c41ef85f2091c02f896900be077c7ce895d0fb23cd407986db0af603f451680f70156410c0f782db0cfa0a2c148811312b22b7c4b0846920123af2123c24704230b7402f88d912ce0bf418e8917023a08444b1424983aa11f2123c57b08fe2f2402f855d1ffe259c4b482fd2076168c32b83931b0a385c69c86c909ba12c426484f91bf23f4429e42378bba0162091c6910245085e1048217009a0202091c8170c71017e091805f09961b52102ce571e0632220fdc6530262085a0e7c1bb09c105c62238455124504d62298246823719d411b8c4081830f041d383b9190901ee4d5844f1249017e08d807b0182017c09184c9066e) (ReplayFast.packedGroup 6 0x6dc18582da82170b14163810b037a015a067c3e1019e1202116c22d124901ee0b8807a845b226c4d8897307c626ca10ace25076231d20fbc1851d8d042e02b8313021506360b3843c828f143c4fb410f821e0a7206ad0471466035209ec18d0aad04ee00890be801b076c006412d8c922f8c32485c6823f0664037411181260e32086cddf18c20f1c6f340b1810e15f2046c0b30162004408840718002023201ac8fb11fe234c21688f8806701c40ba8071006200d408f810d0cae0d240d88e9103c201c402f8147057212e47c68001042a00cc1a581c906be31ac5f689d71899043632b810c823f00d403881750cae01c483c8827028d00d60388031006a12fc101812d06fa00d4038817509fe15dc25f857500be00141a481b11d223b1408f82290475047e288811f028d04b601a8071006213fc2bb84bf0aea017c0028001025a0b7c6b4813d1d4604ea09ed043045a288209dc11f0a1e0c12096c577021b017c755408d99ae330c1218c2c806b01c4280837d011a080c27e810d000200d447a408d80e213f476d810d00be023423981071ad20ee419e410d879e3dfc32b8826811b05d432b85231fd501c6038805f03ee050c000888c80e301c4134810d1d46017c059808d1bbe37941dc83a51bce378c22e908e821b01c4134805f0aba410c12890110452095a038c10d02763a8c02f80710fae050a038c269097e04ec086812d06fa07dc279805f0aba0ccc03885b10286000409e88af110222ac48190b8821b04ec75182690aee017c6b480b303220d243eb8ddf021a379209dc269097e09b4785813a84db144425f805f144202cc18d8538846708cc55b426984d224320e3d08b038e121a134c05f1ad2091a04ac09500ad095e7238e351b1a308425786a6846308c412b83c70792392a12bcc81078a31f2116c22d02c6147c18882d4849f076c0e8887c8467277439b40af811602ba118ce3b1c6e0f2c63b42298bee295444d4213a092259201ac035076d065e0cb80b284230c644ac402f8c9a00ba0ffc3e101a63e3a0fbcbef0c3237920e4c0a7118503562ac80d504d906862738a18828f051c47582e311b9051e177814683130d9c21441738aaa11420b4c4111f1d05862a2883882930324758410b82160a7a09dc13b046238d2076c2570df616ca060cf0f07bd01e63ac82290d4639741e18c8880df01bc060807903fd01fe1f5886080fb18042fc816280f30f1c46d403f814e093a007c389001d008e0e48d82803b017c555814e802706440c48056801f0e14009807d001e01e400e802306fe03ac17c8ee70c460f84000805f00d623c2011c2f91dce188c30f80130402005c19980eb01da00fc03f840b064e008c0b28a6302923c5c512829b14ee05a20a4c48b1e8901fe02f88b705f2004c1008017066603ac076803b01520c5c0ca853702e629e4108829b021611a41b285671cea0a9466b403f85f2004c1008017066603ac076803f0816008c14d810b058100fe00b805f033614dc123401d80fa017c01f81750026003c17c8ab304d22acc78b800100d6128c00e807f0a0e300a01fc013001e0be40ba8b4b00fa03ac076803b0292102c19480b5012200fc2194149802605d400782f91bca377c0cd810d8772379a011c49303ee12942d7806c801f0cdc009803b00460524043810d00be01e407680eb04263b9c00b86211f5a0a54007840b145e05840d042138026043407580ed00be021c000833700d605d40a78ab31ef6170c534813704660a5a086c337021905260118013066e00ec03e807901d6052477380170c423eb414a800f116609e20a4c01301d60cdc01d806b02920b4c13b831e82930cdc00980eb01da00ec007840b06520a1401fc0130402181c0b24023804600043ec833700260bf4011810d01d603b403c803b001e102c02f8087007e06840a481618002245c0b08964829300ec0758337001e03b405a805f066e022c166863b0a6d0436086801280470cdc009807d01da03ac01181950815008e16e8013040201ac01181f700da1ffc3ce83ed0fde167c2db81490fe9008e03e8079002600ec0758337001e22cc03e8079002600ec19b80ed00be080401186e901160b1416684330a6e084c0364211847a084214dc01300be1ba429b8432852f300c00e42118fb21ffc3ce87e305d2038a085c10b04210a5602f8536850b004c459884104f31ba4219427780be003c3ff87f90f3a1fbc19287e882e707cc2e9800f092a08d4134407d80fa004a01fc087007e173c512403997ce05cc01c83ad18f109960008ad4848b3e14749410f821e042c122829a82cb11b415e414785c22602097cccd1bda0ab46e8411b8792335a07ac0f518c609946f940f581ea0f141e38c6c81eb38441e48c68817b0c2447a405d87a60ada009c38501ea02f40b2805d025e004c7ad811b086e18d424a8f97028e0004336896512aa15a4202403192ce0bbc46c401380ba0dfc00980bd04b600c45d49047046f0d741cf4031825e01740b280f5017a1d6420b82771d5a243425a823700622ea419d8251068e0a1213bcead00ba04bc07a8759082e096c05e8ba9002604bc07a875906d222d211bcd5706f63112097c1650026143c1f7825b002601741bf80bd025e2dca02ec165002601742c3811b018a2dcc139405d84e603d402e8de51ffe11c4697405d84e6)))) (q (q (ReplayFast.packedGroup 6 0xfa41f989e482b7111c22689b4828f0f6c0a383dc827b0f3c3a3401f84de0fc45d74013827a004c11c8f570992003c02f88a9036618ec11282fd058e007c036413d8026017c1a784c90a6a128409e8b77002e05d446380cd1bc9031e33383228027056c0098b2f0c0a17f417e800f07160a3c768401380260c6418d80c7000223644ad891712ce060c4af40c78c16004c18c8175018e276c11140c79eae0592009c15b001e0e2c02f83931da206cc0bd86db018e0dd40658013063d07ce11c816482b7017c0f7413d80be0b02027c15b009d04ee28784348223124408841298c420b1c09e40cf819e425a08bc58d02760682021c0431a8a045c6c48e27025238b426e800f183e00ac6ee800108422ee208bc0431a8a377408b82651c41045e08b8ddd1c4e03940f94117808635146ee81291c5a000408b8e210a7a1a84361800f183e2984711892d04a20a1c2b78e26822f045c0f9c385183d045e0218d451bba04a4716800114c2045a094cddd0712307c09480431a8a000425e837d1c4e388c072878282ab12c4119412987063882021c0491c4204a463a80431eae38bc1e283af1c5207e47124129813a012471083c9078e08547178e2909962f5a08fcd690c160a5208bc3771c45007600e87d681db19543298a44812f017c1c18062803f007c0768319012d03b600f808715ae03b200fc319003d03b6000888d063a245c0438267014602cc4aa896307e629ac6284097800222341768087012e045c0768e61056e07ca076c52f0a5a19540438fc5046a00443a2861101f9025e0dc81b105a618ea00fc0870002236404b8683145200744aa8333002e0c7432a8f8d0c0e17f400f8917023a0c2c07682530935025e00780870252047c104804d0416078c32a85fd05960b4c04b82168253003c00b811f819a14442e64117800225944ac888d148a0c7448b815312c619343824097812e0182087c37707b5042e15e89cd053d04160ba812e81df271c0a38058817f03fc01484db0cb61c24172869b15b60ffc1c880bf07a9013e085810e80833adc838902a807b173c17c402f8a1e2782010c00f01e5007e01e8105003e003c0f180ef00be04a433e831d03ea07c411e401f801e078c08280ef018a032c7c4804f082e045c16e805f0212047c1b9801f004200bc000841b1f9d007e00f8040820b013c20b803d022e078c19982dd013a06545438263020a0424065802180be02f40aa88c70041055647588d1138a41844768e8f11c900860eb8381004211ec49081a5081d013e4d987f5001e105c01e82dd05f2013c02f89b10c8e239c08b81e3066604a41318925020a042405c80c90196072c4b9846b13460cc40998a7f16a60ff40aa8e8f135503c600780f6817b02f432687a4817b26c432389b28083003c01e81e3024a0654078403d808200f4079404f824a049c0f183330cfa03bc02780a90b6901de47a80bd0a420a62017c96512c2245c03b802f12c505060a0851a8623003c7ce409587b60f840df809486170164163827485c3165c85f42d38822185a109c44104250b360398f130d510b0629a850f02e50afe1a9865c84c3104c1c5411b88aa098206ac11b199d030606080d4819b017c066409981320e7a11ec23d160900960128d37095634d2130c26113e90a6e8388f0f046a179421d4151840201b2068c0d102a109b61dc8df6848724dc69a422d810e228c19c8058844b0e4c1a788a90b8218ea0fbcc2d18de0ab462f413d853612b209cc0b3008204f208fc3730879035e043825680c7018c30380d680c7003c031811f0c6e188c31581f701ae3e3417e860b0632021c09c8b6f04ad04e62128e930581047e06b80631f1a0bf417c86050bfa0ccc18e805903ee16fc165838b016609b423c813881af14dc031c06300df181c033c4c7179216ba031cf8d00c6182c033854d010e08a46978e0708922dbc121406780c6194c00285fd0a5e14b40b182f880c7003c031806705fa0d1419982f90aee048411282d3059a048425f8b7b0a1e01bc75183330aea0df41ed80d7023e3e340dec2290ab501be19380b300b6118c03740678aea15dc0908209009a144411282cb0341018e1c582fd05f206f40f08fc10a9e24b43e8806700c62f243f541bd85fa0ccc17c838b068a0c9c5168fc10a9a1f4479e81bd06a1073e1708e1282c325644b48957057e259a09ccba905f21474163822d02ae04e40e783b103920f1c0b0888c8603000403642c1858201b211fc389006504d609a892b08aa26d20ddc001047d04c619b8130818f031c1c741b58002235a027c1bb009d0036000800c81a303440da41478a2a051a17fc00500be208a0fdc00500be1fe20f9c1f303f504c63298130809f06b402742e9898e1bb2172c53f0a821a6a170ccd3055a375a16ac00905fd0986227893a828f09847584095828e02542404285850a0fc41eb428591560fd44fc416188ea1c6c37f81610799093e67e83ab186d073e6a1824e82c3028c1428161124d020624b81cf01010b4e19b82c704490b063ad86950b5a156a069c3df125a034a15ec57103390ae665d82b51a1d0ade277863a85370cd414c4297937626cc22b8928850b028c48c42799d26109213bc6490b9109b6770826a84d30b0c53940d387ba0f6c06984ea84af090c7b48e068487233463183b918cd08ee21c8aae837b) (q (ReplayFast.packedGroup 6 0x3ec0898dd5022a081c69741158552334207dccd1005a0d3407d8115040e34bc16c82af0dde379432c826900a635fa0a0c141032a33420a0ce0d056a080469740f781e20c7406640f181ae032418d8b1a81af077c07840998942124c0f882831d9a14d40cd892f0282206c40f906b102902560ef83108047077c18881df0042003c63980f70046004e010860700250076311801d0131012e000819e8077025402f804b0076143c0908099000a0dfc06780d702ce05f4465839907c206c40ce86f520e23f04190417d8a1e017c1cf825b0095035e28781210132035a04ac50f0242026404a80d79f820ca204ac04b06fe02640c9845d0129012e10a850f0a7204841b880990716017c031803300d2132c28781f9145a03f47e082190436263c80a8eff04560c344e9830904fa012c21f840d000705d4001404b9ad2105c02540998a1e026410a81f90a72132c02f8063010e105c0b240998a1e1534766821501ad0076287805f000a14bc00e854d0c720e6c04c817c803b17f4305857f0706007204ac095212d07e62638a0a83cf00044b1417786fa0e0c063823e82ab008c07b40bf83c607e202ac61b0312411a014c1d7026616dc3238cbf0852294438e871900aa1d3c38081330b6e075c21481770c8e413c3cf838114a2161427b8029017e340a040cadb00aa1bf2021cde11bd637946078de91a4e159c0aa400384ba020400182a90085020615581e6803b007404041e9803a3592088c01d0221025600e8094809f007402741a9803a06a2046c01d011902be00e80ae8393007431d41a5803a0bd20d0c01d06b5061600e827482d300740f4408b803a022a0a4c01d0cf1051e00e818480b3007402c4057803a015a0a2c28107ee20ca084c01d0e0d041e18b891680d704747868943034a01ac739868881cb00742ab409ba08e026c0a340c78a9a411c0ff40c58ace2592039c3551ef501362338de48047080402f804d00460d740a4404d8046000404e804d1a5e34dc69a85670192087c00080cb00be09343598975107a2672026c00100e6032407580230136013460b8c1307523042039c4b709623852026c0230002031c062804d00a603946c1404d8002008c06380c51c1600ac06c8073009a19a2062c0c9018a08bc00080d9020e0c240728dd51afe0724154818b1be2108c6684107805603642b385810192026c00080e5075235f2072c149092a06c40d040c7818a0324011822f0002385470483091bb20eec1b282ab1bea108c70b404d8cb6008c064809b000210cc022804d1c062b241bb8dfc809b032404d8001018a0efc1d480b503363802011c00101d6032c06481b101b211cc0a2804d061e008c0d0892d092a0cbc02a80c70056060403985670cd2196c5648ecd1c05031e01181b10342125423980010196031469b83a9073e34b2011c0eb028a11cc026830f0002017c06c802303d613740638d371a320eec2b384ab165a142408387fb03f6160439880450d3619f40148ca90036042469285891a61031e02984dd01b200ac25880730cd219bc7418737155e13ec15d82e305f2038a026c01d01d6051423980010196032406281b10372017c06c81690046014c0268379065e08dc063802b00e619a432d8bd51b42090470140c79a6e0ea469640238002008a026c0010196031402f82370865007600e8209009a2d1c7bc804d168e3c6c55f82b316c9013602682a716c9013620c804d165e2d2c0728a8f018e199c55f82b321462d92072c20d009a0ef45ab404d965e0394279862d0c4e18cc199804d15fa08b2026c05f040a422c00080e5009a0ce41058b3904a62e142b789c8840b18b4313863306660814112822c84170ccc000833705cd081607284f315f9039600e80e5157e08147bc8b65056608265978b4a840b2d1c55f8b2f054a2d2a072c0e50cce0824547820516c2082c10683c707622d6c5aa860b0895081610680e50412199c10242098416199c112862d0c4e18cc199822c81cb2d7c00ec04d04120ce4199801c818f031c15040e198da038470540df81be039464c425180be23a2127c0550599072601685270b0107161f58fbe83870c6448b8959023a115423241a183f2316a077c1c301dd04e63338138825318bc0944163874623d203ec4c700f903060e4891701462232040cec3097e143c02f8575000a003c0318163006602044e981a08103061425f8005094e15d401981c502c602047889071018108f600985368467383469782b11bc908960078ed68447025c0f74217869e3b0c33f845082e7132409d8172842b132457640039a0a08546868003077633e210acd05042e000c67c82230429085e6858cd90002088c4f1896480070e0c001416d9d920e5a001c003070a2fea001ccd9042e342c0b68c37044a343400182230ad2000445640039a0a342c0b68c37044a34342b484ab00d605ec1bb8cfb12722adc1d4873119fa196c0488003081209841e88372844b085c112837719f508960008a611eae32e20b6c09d02da08946868223027508961e18d048447003c5fd805f19b20004446821781ca34120b6c24f1a0900ee01d816c842b0e947618cfc8237046c48b4117822e1a0a040c5e101020714318843e84170134104833706660e241c182fb006507e606480f083eb374c66782ad1bf106ce022816c81df024c0774183914e) (ReplayFast.packedGroup 6 0x39141598e6e80cb08a459b847880bb000c29b403d80be08f2018cceb007a00c4673403d807a0eec678403d877a30bc1dc811f19d900c60188cf119d60efc2098cec806333ac2098ced07820e9c617805119d1005e0328001007a25647d88001007a256402e801712c615742eb806500622714083403d80ba005c000888d12c615742eb8647007a17544b48003122e054c382403d807a0cb402e8017000222344b1894d0e321b5c2ae83f703b6175c3238ba9007215842b18543025a0b244ae82a706063bfa01ec05d002e00042ae85d70b6e257a00bc065007a005c000896912c6259c02e806b0886135201ec05d010e019401e84d50002259c03281e3062200044b182dd00ba1574032895d038a1c7438d874f0d161cb403b8003038501de4b4821302bd00f65128f7b019200f202ec00100ca259446c805d12ae017c446896700ee25a4001891701b6084203bc00112c617b4000896700ba019446c81610ef6041a02ec00112ca236403b8917000601744b48f7512cd01de000806512ca01dc4b4865705fe021c0d4857c80ef00044b288d9023a017c44681d312ce00c431f85a31ee501ae00780b700cb079c03b83f100ca017c00083cf001e053c5d0891713be27fc325806b00022362032c00100ee060c52280650af616843eb4065948a1f5c259806500f203b451a8343028d01e61b8806580ee29143eb84b3010e000403c813100ca08541ef818280cb018c032407980ee1f5c00083e50305019652280790aee03b403b87d70002162c5e48c7300ca0f7a03cca450fae021c000857f00f2000c059838300ae263c1e7828880f32914043857f00ee1f5c00081210a223bfc0c14077800204f2032c2cf0075018670c85c51c29017616e811902e901660e582ef1ab1015e04b8176809f114c4d5403583ca02ba00cc0df01c1002e30386030c12002c01a84190032009c1638ee702ea091a00cc6090c0e106400c404381c6010a025c6090c0e03d201ac6070095002e00586090c0e106403c400b8b220a740059083040e0c64184831b0c1201047208607013a008c16f82f701c6245c01a811d019a3332025c609083201e4011c0b30007013c025800300460c7418d805d05fa01642bd81751bca015c01b80e3202a275202ec003009e18242fd86030982051c1c18503003215f202cc6030162291202bcdeb1bd215ec062404f8c0e000a025d001000500e64fe8728804f180c2fd80588033021c004c0091c1609b47084009801237c41df8df280130eec13f40079bf20eec70640038006106c00480070046018a003c007063a0f3c00c800300460014013869f0fad009e001804b003206fc001802302710066001802316de0064003831d079e0c7401180270072000c025c41b028500e65228f090fad009e18d800700060c74787841b079e118401c40078012000c7ac831d000e009c18d8195031e061c0e4804b00ae013c85f8a2905a20442025c31b000600240ca80071eb20c740278093217d009e004800700063d64011831d06360654013804b009f05d412a404b8a1618bc0008f590d8e24c44c59011006e08ca013c0011eb2408c16f80c28033002400180230023106c0314009800e002418e83cf000606540cc841b0461002600181951eb20c740ba84ba8007000c746806100020594003c31d05f9000e18e802300c2000c32986050636001c00084790681001e00082010e66080c004848d046a01c404282b305fa0192001c0610002013c00180491f1a1ccc1018009091a001c22f805c800f000c399800b0636080c247829f0012123411a848b000e3e34027807700c200040118907090a3c942bc82db04323bfc01b821c800701dc03080010636008c18e802700063f140d580110ab200dc1a04011a17e006400881c9145205a430b81048007000c013807700c20004242860d0112039a001c027009e01dc030831b00460c740c9860b0096034414981bf026e06bc0b480028097287c23c851a804f013c03b80610002090c00780610376012c15d80010636009c0368089056a0ae47498c3d1a322ffc0f584dd1a62020c02982bf041d013e030800100ee080418e8023063606440cd804f011301b41618164809f080404e80010112121430685790ba21774251826700da0594236828b009e02e40458895130626544c8815d12d9022e04589ad1362261c49a89748117000419f86e10dae022c4c2889307ee19da045c1a31d7a25c2044c001040201b40b282c50116164c031407780c2000418e80771f1a0bcc0b2407781120184242819b08be000404a800100da23d428a807681130184000831b030a022404c85ff01ae039c0a8800111ea012407a40e78c52039c077826a81af01840ee830081330c6c0308001030a0224306819b08be01b404ac0490e66080c004848d00bb0e8402e4089830a00047c6806c80c30c6c0118005063a022452287d7010e03b404a85df0bfa06a40e4868300c213bc17040958112008c18e8a45010e1f5c18d8005012a291407680b0812b06a408b4089863a0c6c1e7846105fa0594097804904f1008e01080f1063a03340448023012a06540248340812b1064044c023012a02a407b8df1011237fc1ce8b7308be09fc70540898046025406b80ab00be026433e81b901e20c6c07b80eb028206546d181ed182637c406481bf0112))) (q (q (ReplayFast.packedGroup 6 0xb4017803507121b6c008817b0292078c014801f05fa092201ac383006a00f601c805f071203cc00883830026107c1ae8ecc807308a40084035805a00bc6b48272805f015c753402d80120c1402b8ec2805313f41be817707663b140148e95037e195c35282fa805324b4063402780c6004e02f80130a6d007600e8003003a00b40148453004e1114027816706d607840178317033a080400b8963008614ac036806706b100be1b5889b000a049c0928b6f02ce0c5c816801712c61ccc29580a502ae00f4636402d804e00a42298993113607640178615005900be014802708a600bc4c986450656226c0ec800d04de1d0c37080390b6e268a017c61b0052114c013899311360764016c42f001900a601388a1002e01544da402780be009c4da89b907e223b402f89b91006201c06c800d029600a44d44027809e0074222845300be26c432088e701f21fd40b381df001e009c4b1800d07fa00b401783fb03d2398c05480ab062e17cc095402f80be26c43ae80bf12e500b639f873d0e1a1cb402685f10ba210fa013c05f1362190447380f91326003402886e50dc61c34396804d20e204fc1fe85f0803b04d42228027005a01ec00e831f00a641c200ec445004e00b403d803f1136028c47385dd00a610fc00682ef029a04740e681790d1a1b2c2ee843f036e41c44c28bb11e7e1fd44b180b3053600742cf9001162e16ac2c788f512fa00bc4f689eb00fa00d4836401d802e177421f816b20e22ec432a856b1f1a055c6198687003a0d3a01fc8e7023a00fc029c8e7134604cc006804d0e1e1a1402c403f80be26c44b18527014e239c0e585dd1e7e2ec414d9071087e26140a681790d1e1adc01f822100e625ca026c3f9084e268a016c925004f111422a81710bba2344026800d004e249c1f8802d05de003446887b10f6a00a4490402d83ae009c49383f1197e1c743a7800d00ca167c17789171d0a186c18a4027801a1ecc02f8ea9024622242cf802707e616c4177802d1f7d0136026805f00a6222202ac3f300210136468892707e2015449089270a3a075c3d98133009a247c00b807e809b003c28e8017069e013410b88390716186c0c44055924e0fc428e88d103ae222400b80c1122e16ec12c891f123224840998055036901963068ea90caa249c0a2891c80a70fcc00d405183aa1362026c05f02e5011e41d8c60801b26cc4b3804d008e0a5c4dd892900a626dc02f889f00a2003456781a702fe1c6a029c0471376013449480171d49011e4b3804d125211540238053017a26dc026892903a201943928f5c80cb1bac26b8319132d011e4c4804d1252054c02980bd136e0fc422a80470931014e02f889f07e6259c026892908aa028400b81d100a63f2c0744053809a24a40d38550809b01944cb8017009a014c44f404d80ca265c00b804d0006184c4dd406592ce0c5c18e898913761754321852b08a617d43b1872100ca227c02688eb03ae0a32032c1db07e63e4a029c00303fa26ea028c04d07e6227a026c05f07e226da023c8eb023a24a2022c15501e5010e584810a807b0dc41744025804a004201bc32100060c7a01ac54f0a9615341388512805b3cbc13b401b802e004200ac91506ad00460088e0d0832005420a82571eae002200ac0111c1a107420c8415002900460088d2f0036106c175401b802234bc2cf8449001e34bc1588de51be2167c0c5801b18ce03cc031827a8023167c007802d002238240228cd1001e00447678e08805b003c20d84130b3e013401a8050802b37c46978cd11c0e0aa46ea85911df60f1470540119be2304c279838b006e0044668803d0b3e08743a886f70cde1bbc3848e8305ba00b41a6828b1dbe010c6bf8e0503d6018402990c501fe089c00a86cf0cb201d405d81d3013d010e75b8edf05762abc6bf403d9c1a10548518050802300dc2798047081a38146f88c130ea21bbc384838b03e2105c703801121920b5478081c11baa040c0808bbf085637fc53383d903420d1417e4011806e000c20b8011001100de6f2803d19a2010c1598e0d001600da01ecde5182637c43a886f10cbe1bcc395803d1eaa383201ec0470b8a16a401e84171c0d018611d875080a3012412b40459c1a3a341834043854a375201ec5ef1ffa382a008c295002100de66882b308d20a9470686651ba90096012841308120ddc1c1836306c200dc7628b370a9a06e401e80cf0af500f6465805f000a05bc747816d06e211da01bc02500be08a2012c377004a00dc01e8023050a026c02488f4807b04ec45f83da804b008c1c280f280470e140128d69070600f42bd840900a203f4011403d804a06cc01e8409004710ec1bb802500ca00d420c841b00d6008c027403d883600941bb862b07b600dc20c8035081201ac0598003031a013a012ca81007a00d420c838306ee0094001805f008a005c05a8a8b011e1e6402188c708b234ba012c0350706106401e805f01b20ddc00b8213004a37ac0308d371c2a37f460b802b049d00f620c803c806b104c03b803506ee05ec204843f087a18ac04889fb06e501de01a86db008a106402483770836104c17e8077009e097c02f88c70ac901de0f180030349013e0ad804f135d00d603b804500f200d40c880e480f30d14072407788320ddc5b781bf009201140d9808d07ba0b140de406b99fe) (ReplayFast.packedGroup 5 0x30b412580490792333a015c00105ba18240178014804b1074002401d80060b74000803b03e608e4006c00b0019005601280f5004e0432007c0390059001600b800f000600140098417083603d2007c00f0092005c00280030029003e001800f0826005c0028015802609ca007c0390006003c00a8001023600f42b24015800a000c0098019002a00942124015801e2aec0fb83cb039d003e00b8015081a003a00ac5dd08b641c421f8037035a19541a480270ad5003e22d800f002a3e342b586550086007200ac06d210e0052007c03f008200ac0074041804e3e340b2403f8072116c024806d02ca010400a8027058e011424281630099003e22d8003084a0a440fa8f8d08de003c07a402b88b615ac32a803720e2100c200800700b63adc15d802b078a0062015ccd305660ad46f38d331d1a3ab454b80491c1e30546c080611be5007600382fd0069001e00e80071f1a006200ec165004e0064003c007070600e40248165004e006400e8e168053006401483c3002100a601c8019005231ac00ec02d0ace004200cc019182e0e1400e4019809e0064056804680330074011801d1a6e00ac0148e1506ee004400c8dfd01020f9c0c0401d84e6013c01f801d1c21013e02380491a6e335c15a84191c31011e13980210011010e16b8202801b32a41518cca800b00cc303800d000a07ba006cf8d004e005c0198003001a059411c8043008d013601e8010802b091400a402f8006004a007c00f005d011600781b28087003c060403f801e065a01ec00f050900860078d688037003c44640138166003e009800f002e009c010819b0079003e00e800f00be00b4010809d00360fc44c988e7124a193c0ac400f8036003c02f803f1d7d007e2438515038d004e00780f30086078c00d801300be008c00b801f0491010e00d800f00be3e74463403f8196231a01ec023001100ee49f80b2807300a4002857a806714dc002c033000a153459b80570afe194c01d4005800a00ce02f8017007100161bf8005004e0ddc019803b01a5001602f8005004e14bc329852d06ee00f42a6837f006601a430e8108807b0ddc0138f3d06fe00ca01ac12f05660a9c665402f812227ba014c0170051009e00d8223006a00bc0138013045215340018215021d00d602e802f802611e4009802f0a9a08a2017ca2d1f820724194402d801a00b417788e8805b00b44dc800d0b4626c46a788e8805b23a44d28d47005a26c423c80bd0702000c416402d92ca00b44ca81e3001e004c022402d805a249c12889b10ca2007406e402d801a00b412882f114961b94371874f0e5a00743b0402d800626e2014c03d0706)) (q (ReplayFast.packedGroup 2 0xc02490a30095000e0018013000e00043048015054a0abc0058d24800f009400c80010062001c006800700de001c00090a3185a012406a4007803200c40008165000e00d400e8041008601c200cc0030002009c0128019005600b4459803b195201b412081291986427c1848655003d00b600080270032) (ReplayFast.packedGroup 1 0x400d800f002e000c1fb80108007258c000c003006600140118005004200040044005800200a2001c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25861 : (runProg 6 (evenMask 217) (s25861,get4 s25861 0) p25861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h20 h26 h38 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4248 u20 20) u84 84) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5416 u86 86),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u106 Z2115 106),Z6751,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3214,(R Z7542 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4735 u76 76) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1202,Z6024,Z1202,Z1202⟩,⟨(R u49 Z2514 49),Z6980,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3434⟩,⟨⟨(R u1 Z426 1),(R (R Z4951 u76 76) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1468 u30 30),Z6212,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u100 Z2685 100),(R Z7155 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3680⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5245 u20 20) u84 84) u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u100 Z1854 100),Z6460,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7316 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4300 u86 86) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R Z5499 u112 112),Z1025,Z1025⟩,⟨(R u106 Z2181 106),(R Z6822 u104 104),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3249 127),Z7596,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z261,(R (R Z4783 u20 20) u84 84),Z261,Z261⟩,⟨Z1287,Z6072,Z1287,Z1287⟩,⟨(R u113 Z2536 113),Z7035,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3491⟩,⟨⟨(R u26 Z476 26),(R (R (R Z5067 u20 20) u84 84) u107 107),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6260,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨Z2762,Z7200,Z2762,Z2762⟩,Z3762⟩,⟨⟨(R u15 Z727 15),(R (R Z5291 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1922 u102 102),Z6564,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u26 Z2972 26),(R Z7403 u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4362 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1083,(R (R Z5748 u112 112) u124 124),Z1083,Z1083⟩,⟨Z2345,Z6907,Z2345,Z2345⟩,⟨(R u63 Z3266 63),Z7663,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4857 u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1366,(R Z6116 u88 88),Z1366,Z1366⟩,⟨(R u113 Z2569 113),Z7067,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3546⟩,⟨⟨Z579,(R Z5087 u86 86),Z579,Z579⟩,⟨(R Z1629 u30 30),Z6336,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u63 Z2811 63),(R Z7220 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3829⟩,⟨⟨(R u79 Z753 79),(R Z5316 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1939 38),Z6624,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z3068 u107 107) u124 124),Z7467,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4548 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1171,Z5968,Z1171,Z1171⟩,⟨(R u106 Z2393 106),(R Z6947 u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3321,Z7767,Z3321,Z3321⟩⟩,⟨⟨Z366,(R (R (R Z4926 u20 20) u76 76) u84 84),Z366,Z366⟩,⟨(R u26 Z1397 26),Z6168,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2610 49),(R Z7100 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3614⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z6394 u88 88),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2863,Z7264,Z2863,Z2863⟩,Z3876⟩,⟨⟨(R u79 Z787 79),(R (R Z5371 u86 86) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2028 u104 104),Z6706,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3162 127),(R Z7503 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4196 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4252 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5456,Z917,Z917⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6779 u88 88),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u94 Z3222 94),(R (R Z7549 u88 88) u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4751 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1207 u20 20),Z6034,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u49 Z2524 49),Z6997,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩,⟨⟨(R u65 Z441 65),(R (R Z5008 u76 76) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1478 94),Z6224,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2707 49),Z7170,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨(R u94 Z705 94),(R (R (R Z5256 u20 20) u84 84) u124 124),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6480,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2932 49),Z7331,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4305 u86 86) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1048,(R Z5505 u112 112),Z1048,Z1048⟩,⟨(R Z2214 u44 44),Z6883,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3253 127),Z7629,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z275,(R Z4794 u86 86),Z275,Z275⟩,⟨(R u26 Z1296 26),Z6088,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2541,(R Z7039 u88 88),Z2541,Z2541⟩,Z3500⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5071 u20 20) u84 84) u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6280,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨Z2771,(R Z7205 u88 88),Z2771,Z2771⟩,Z3767⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5302 u20 20) u84 84) u107 107),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1927 38),(R Z6576 u104 104),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2986 u42 42),(R Z7409 u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4482,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1092,(R (R Z5824 u107 107) u112 112),Z1092,Z1092⟩,⟨Z2351,Z6915,Z2351,Z2351⟩,⟨(R u63 Z3270 63),(R Z7671 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4898 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,Z6130,Z1375,Z1375⟩,⟨(R u113 Z2573 113),Z7081,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3564⟩,⟨⟨(R Z590 u44 44),(R Z5100 u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1657 u88 88),(R Z6352 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2834 127),Z7229,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3847⟩,⟨⟨Z758,(R Z5324 u86 86),Z758,Z758⟩,⟨(R u38 Z1943 38),(R Z6644 u104 104),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z3094 u44 44),(R Z7473 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4638,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1179 u88 88),Z5980,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6955 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,(R Z7801 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z377,(R (R (R Z4934 u20 20) u76 76) u84 84),Z377,Z377⟩,⟨Z1404,(R Z6178 u88 88),Z1404,Z1404⟩,⟨(R u113 Z2632 113),Z7110,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1782,Z6402,Z1782,Z1782⟩,⟨Z2872,(R Z7274 u104 104),Z2872,Z2872⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5395 u86 86) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z2034 38),Z6714,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3166 127),(R Z7509 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4210 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4270 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,Z5461,Z960,Z960⟩,⟨(R u106 Z2172 106),(R Z6798 u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3233 63),(R Z7562 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4771 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1273,(R Z6048 u88 88),Z1273,Z1273⟩,⟨(R u113 Z2528 113),Z7012,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3456⟩,⟨⟨(R u65 Z450 65),(R (R Z5032 u76 76) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,Z6232,Z1491,Z1491⟩,⟨(R u113 Z2733 113),Z7175,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3733⟩,⟨⟨(R u94 Z711 94),(R (R Z5263 u20 20) u84 84),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1885,Z6536,Z1885,Z1885⟩,⟨(R u113 Z2947 113),(R Z7355 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4310 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1071 u86 86),Z5595,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2313,Z6891,Z2313,Z2313⟩,⟨(R u127 Z3258 127),Z7643,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4801,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1303 26),Z6100,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u49 Z2545 49),(R Z7046 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3519⟩,⟨⟨(R u15 Z518 15),(R Z5076 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6292,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2800 u102 102),(R Z7209 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3793⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5307 u20 20) u84 84) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1931 38),Z6598,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3018,Z7424,Z3018,Z3018⟩,(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4510,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1129,(R (R Z5869 u112 112) u124 124),Z1129,Z1129⟩,⟨Z2358,(R Z6925 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3274 63),(R Z7741 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1387,(R Z6144 u104 104),Z1387,Z1387⟩,⟨(R u113 Z2577 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3575⟩,⟨⟨(R u15 Z620 15),Z5184,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6364 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2846 127),Z7236,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3861⟩,⟨⟨(R u15 Z762 15),(R Z5349 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z6668,Z1977,Z1977⟩,⟨Z3124,(R Z7489 u88 88),Z3124,Z3124⟩,Z4180⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4694 u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1185,Z5996,Z1185,Z1185⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6968,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3392,(R Z7830 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4939 u76 76) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1413,Z6186,Z1413,Z1413⟩,⟨(R u113 Z2636 113),Z7116,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨(R u79 Z660 79),(R (R Z5217 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1797 100),Z6416,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2880,Z7288,Z2880,Z2880⟩,(R Z3959 u112 112)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5405 u86 86) u107 107),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z2044 38),Z6729,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z3199 u30 30),(R (R Z7524 u88 88) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R (R (R Z4232 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4292 u86 86) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z5484 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6805 u88 88),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3239 63),(R Z7566 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4778 u20 20) u84 84) u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1282 u90 90),Z6056,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2532 113),(R Z7020 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3465⟩,⟨⟨(R u26 Z462 26),(R (R Z5058 u20 20) u84 84),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u94 Z1530 94),Z6244,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2744 113),(R Z7188 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3758⟩,⟨⟨(R u94 Z716 94),(R (R Z5267 u20 20) u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1912,Z6556,Z1912,Z1912⟩,⟨(R u113 Z2956 113),(R Z7382 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4340,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,Z5651,Z1077,Z1077⟩,⟨Z2326,Z6901,Z2326,Z2326⟩,⟨(R u127 Z3262 127),Z7649,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z300,Z4835,Z300,Z300⟩,⟨(R (R u26 Z1314 26) u30 30),Z6108,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u49 Z2549 49),Z7052,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3533⟩,⟨⟨(R u79 Z555 79),(R Z5083 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6302,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7214 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3823⟩,⟨⟨(R u79 Z748 79),(R (R Z5311 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1935 38),Z6614,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z3025 63),Z7451,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4536,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1153,Z5918,Z1153,Z1153⟩,⟨(R u38 Z2368 38),(R Z6939 u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3317,(R Z7751 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z353,(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),Z353,Z353⟩,⟨Z1392,Z6160,Z1392,Z1392⟩,⟨(R u49 Z2596 49),(R Z7094 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3591⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6380 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2852 127),Z7253,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3868⟩,⟨⟨(R u15 Z766 15),(R (R Z5367 u86 86) u107 107),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2016,Z6696,Z2016,Z2016⟩,⟨(R u127 Z3151 127),(R Z7498 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R (R Z4190 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4716 u112 112) u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1192,Z6008,Z1192,Z1192⟩,⟨Z2478,Z6974,Z2478,Z2478⟩,Z3399⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4947 u76 76) u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z6200,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7136,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3642⟩,⟨⟨(R Z692 u30 30),(R (R Z5221 u20 20) u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u100 Z1847 100),Z6444,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2907 u88 88),(R Z7293 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R (R Z3982 u20 20) u84 84)⟩,⟨⟨Z864,(R (R Z5412 u86 86) u112 112),Z864,Z864⟩,⟨Z2083,Z6746,Z2083,Z2083⟩,⟨Z3208,(R Z7530 u88 88),Z3208,Z3208⟩,(R (R Z4242 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4249 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5417 u86 86) u124 124),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u106 Z2116 106),(R Z6757 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u94 Z3216 94),(R Z7544 u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4738 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1203 u20 20),Z6028,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u49 Z2515 49),Z6981,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3437⟩,⟨⟨(R u65 Z434 65),(R Z4955 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1469 u30 30),Z6218,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z7156 u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3682⟩,⟨⟨(R Z697 u30 30),(R (R Z5247 u20 20) u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6464,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2912,(R Z7318 u88 88),Z2912,Z2912⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4302 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1026,(R Z5501 u124 124),Z1026,Z1026⟩,⟨(R u106 Z2182 106),(R Z6867 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3250 127),Z7604,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4784 u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u26 Z1290 26),(R Z6076 u104 104),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u113 Z2537 113),Z7036,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3495⟩,⟨⟨(R Z481 u42 42),(R (R Z5068 u20 20) u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6264,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u38 Z2767 38),Z7201,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3763⟩,⟨⟨(R u15 Z728 15),(R (R (R (R Z5299 u20 20) u84 84) u107 107) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,Z6566,Z1923,Z1923⟩,⟨(R u26 Z2978 26),(R (R Z7404 u88 88) u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4364 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1086,(R Z5749 u112 112),Z1086,Z1086⟩,⟨Z2347,Z6909,Z2347,Z2347⟩,⟨(R u63 Z3267 63),Z7665,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4880,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,Z6118,Z1369,Z1369⟩,⟨(R u113 Z2570 113),(R Z7068 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3547⟩,⟨⟨Z586,Z5091,Z586,Z586⟩,⟨(R Z1630 u30 30),Z6344,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u63 Z2814 63),Z7224,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩,⟨⟨(R u79 Z754 79),(R Z5319 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1940 38),Z6628,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z3082,(R Z7470 u104 104),Z3082,Z3082⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4550,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1174,Z5970,Z1174,Z1174⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6949 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3324,Z7768,Z3324,Z3324⟩⟩,⟨⟨Z369,(R (R (R Z4929 u20 20) u76 76) u84 84),Z369,Z369⟩,⟨(R u26 Z1398 26),Z6170,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2621 113),Z7104,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3615⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z5204 u20 20) u84 84) u86 86) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z6396 u88 88),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2866,(R Z7265 u104 104),Z2866,Z2866⟩,Z3878⟩,⟨⟨(R u79 Z792 79),(R Z5372 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2029,Z6708,Z2029,Z2029⟩,⟨(R u127 Z3163 127),(R Z7504 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4202 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4256 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z939 u20 20),(R Z5458 u107 107),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6791,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u94 Z3223 94),(R (R Z7550 u88 88) u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4752 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,Z6036,Z1235,Z1235⟩,⟨(R u113 Z2525 113),Z6998,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3452⟩,⟨⟨(R u65 Z446 65),(R Z5009 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1479 94),Z6226,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2727 113),Z7171,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3716⟩,⟨⟨(R u94 Z707 94),(R (R Z5257 u20 20) u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6488,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2940 113),Z7333,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4306 u86 86) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1063,(R Z5506 u124 124),Z1063,Z1063⟩,⟨Z2295,Z6884,Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z7630,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z284,(R (R Z4795 u86 86) u112 112),Z284,Z284⟩,⟨(R u26 Z1297 26),Z6092,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2542 49),Z7041,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3501⟩,⟨⟨Z512,(R (R Z5072 u20 20) u84 84),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6284,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2773 38),(R Z7206 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3771⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5303 u20 20) u84 84) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1928 38),Z6580,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u106 Z2997 106),(R Z7410 u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R (R Z4106 u76 76) u112 112)⟩⟩,⟨⟨⟨Z87,Z4494,Z87,Z87⟩,⟨Z1095,(R (R Z5833 u112 112) u124 124),Z1095,Z1095⟩,⟨Z2352,Z6916,Z2352,Z2352⟩,⟨(R u63 Z3271 63),Z7683,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4899 u112 112) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1376,Z6132,Z1376,Z1376⟩,⟨(R u113 Z2574 113),(R Z7082 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3566⟩,⟨⟨(R Z591 u44 44),Z5124,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1659,(R Z6354 u88 88),Z1659,Z1659⟩,⟨(R u127 Z2837 127),Z7230,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3854⟩,⟨⟨(R u15 Z759 15),(R (R Z5325 u86 86) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1944 38),(R Z6648 u104 104),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z3095 u44 44),Z7484,(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4170⟩⟩,⟨⟨⟨Z141,Z4646,Z141,Z141⟩,⟨(R Z1180 u88 88),Z5990,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6956 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z7813,Z3352,Z3352⟩⟩,⟨⟨Z380,(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),Z380,Z380⟩,⟨(R u26 Z1406 26),(R Z6180 u88 88),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2633 113),(R Z7111 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u79 Z657 79),(R (R Z5210 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,Z6410,Z1783,Z1783⟩,⟨Z2875,(R Z7275 u104 104),Z2875,Z2875⟩,Z3883⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5396 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2038,Z6716,Z2038,Z2038⟩,⟨Z3175,(R Z7510 u88 88),Z3175,Z3175⟩,(R (R Z4212 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4272 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R Z5462 u124 124),Z961,Z961⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z6799 u88 88) u104 104),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3234 63),(R Z7563 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4772 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1274,Z6050,Z1274,Z1274⟩,⟨(R u113 Z2529 113),Z7014,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3458⟩,⟨⟨(R u65 Z452 65),(R Z5033 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,Z6236,Z1492,Z1492⟩,⟨(R u113 Z2738 113),Z7176,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3735⟩,⟨⟨(R u94 Z713 94),(R (R (R Z5264 u20 20) u84 84) u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1886,Z6538,Z1886,Z1886⟩,⟨(R u113 Z2952 113),(R Z7370 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4326,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R Z5606 u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2314,Z6898,Z2314,Z2314⟩,⟨(R u127 Z3259 127),Z7644,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4802,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u26 Z1304 26),Z6102,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u49 Z2546 49),Z7049,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3527⟩,⟨⟨(R u15 Z519 15),(R Z5077 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6294 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2801 u86 86),(R Z7211 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3794⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5308 u20 20) u84 84) u112 112) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1932 38),Z6600,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z3019 63),(R Z7427 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4522,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,(R Z5870 u112 112),Z1130,Z1130⟩,⟨(R u38 Z2362 38),Z6930,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3292 127),Z7744,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4905 u76 76) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,Z6148,Z1388,Z1388⟩,⟨Z2593,(R Z7091 u88 88),Z2593,Z2593⟩,Z3578⟩,⟨⟨(R u15 Z621 15),(R Z5190 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6368 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2847 127),Z7237,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3863⟩,⟨⟨(R u15 Z763 15),(R (R Z5359 u86 86) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1978,Z6672,Z1978,Z1978⟩,⟨(R u63 Z3127 63),(R Z7491 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4704 u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1186,Z5998,Z1186,Z1186⟩,⟨(R Z2475 u44 44),Z6969,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3393⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4940 u76 76) u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6188,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2647,Z7117,Z2647,Z2647⟩,Z3637⟩,⟨⟨Z669,(R (R (R Z5218 u20 20) u84 84) u112 112),Z669,Z669⟩,⟨(R u100 Z1798 100),Z6434,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2883,Z7290,Z2883,Z2883⟩,Z3978⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5406 u86 86) u107 107) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2045 38),Z6731,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3200 u30 30),(R Z7527 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R (R Z4236 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4294 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R Z5486 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6815,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3241 63),Z7576,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4780 u20 20) u84 84) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1283 u90 90),Z6062,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2533 113),(R Z7021 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3467⟩,⟨⟨(R u26 Z465 26),(R (R Z5061 u20 20) u84 84),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u94 Z1536 94),Z6246,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2745 113),Z7189,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3759⟩,⟨⟨(R u94 Z717 94),(R (R (R Z5288 u20 20) u84 84) u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1918 u102 102),Z6558,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2958 113),(R Z7399 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4354 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z5705 u124 124),Z1079,Z1079⟩,⟨Z2342,Z6902,Z2342,Z2342⟩,⟨(R u127 Z3263 127),Z7650,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4836 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,Z6110,Z1341,Z1341⟩,⟨(R u49 Z2550 49),(R Z7054 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3536⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z5084 u86 86) u112 112),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1606,Z6310,Z1606,Z1606⟩,⟨(R (R Z2805 u86 86) u102 102),Z7215,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3826⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5312 u20 20) u84 84) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1936 38),Z6616,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z3037 63),Z7452,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4128 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4538 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,Z5956,Z1155,Z1155⟩,⟨(R u106 Z2380 106),Z6944,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3318,(R Z7752 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z356,(R (R (R Z4922 u20 20) u76 76) u84 84),Z356,Z356⟩,⟨Z1393,Z6162,Z1393,Z1393⟩,⟨(R u49 Z2597 49),Z7095,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3595⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5197 u20 20) u84 84) u86 86),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6386 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2855,Z7254,Z2855,Z2855⟩,Z3873⟩,⟨⟨(R u15 Z767 15),(R Z5368 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2024 u104 104),Z6700,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3152 127),(R Z7499 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R (R Z4191 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4718 u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1196,Z6014,Z1196,Z1196⟩,⟨(R Z2479 u44 44),(R Z6975 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3420⟩,⟨⟨Z406,(R (R (R Z4948 u76 76) u86 86) u112 112),Z406,Z406⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6204,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7144,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3644⟩,⟨⟨Z693,(R (R Z5236 u20 20) u84 84),Z693,Z693⟩,⟨(R u100 Z1848 100),Z6446,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7308 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,(R (R Z3983 u20 20) u84 84)⟩,⟨⟨(R u26 Z881 26),(R (R (R Z5413 u86 86) u112 112) u124 124),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z2096,Z6747,Z2096,Z2096⟩,⟨(R u94 Z3210 94),(R (R Z7532 u88 88) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩,(R (R Z4243 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4250 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5450 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2135 u107 107),Z6762,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u94 Z3218 94),(R (R Z7546 u88 88) u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4740 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1204 u20 20),Z6030,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u49 Z2516 49),Z6993,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3439⟩,⟨⟨(R u65 Z437 65),(R Z4980 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1470 u30 30),Z6220,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2700,(R Z7157 u104 104),Z2700,Z2700⟩,Z3684⟩,⟨⟨Z702,(R (R (R Z5254 u20 20) u84 84) u112 112),Z702,Z702⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6466 u104 104),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2920 49),(R Z7319 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3992⟩⟩,⟨⟨⟨Z35,(R Z4303 u86 86),Z35,Z35⟩,⟨Z1039,(R Z5503 u112 112),Z1039,Z1039⟩,⟨(R u106 Z2187 106),Z6881,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3251 127),Z7611,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4788 u86 86),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u26 Z1291 26),Z6080,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2538 113),Z7037,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3496⟩,⟨⟨(R u106 Z492 106),(R (R (R Z5069 u20 20) u84 84) u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z6268 u104 104),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2768,(R Z7202 u88 88),Z2768,Z2768⟩,Z3764⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5300 u20 20) u84 84) u107 107),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1925 38),Z6568,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u26 Z2980 26),(R Z7407 u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩,(R (R Z4098 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4470,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z5750 u124 124),Z1088,Z1088⟩,⟨Z2348,(R Z6910 u104 104),Z2348,Z2348⟩,⟨(R u63 Z3268 63),(R Z7669 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4881 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,Z6120,Z1370,Z1370⟩,⟨(R u113 Z2571 113),Z7069,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3550⟩,⟨⟨(R Z588 u44 44),Z5094,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1644 94),Z6348,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u63 Z2815 63),Z7226,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3831⟩,⟨⟨(R u79 Z755 79),(R (R Z5321 u86 86) u107 107),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1941 38),(R Z6640 u104 104),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3086,(R Z7471 u104 104),Z3086,Z3086⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4552,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1176 u88 88),(R Z5976 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2401,(R Z6951 u88 88),Z2401,Z2401⟩,⟨Z3325,(R Z7799 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z372,(R (R (R Z4932 u20 20) u76 76) u84 84),Z372,Z372⟩,⟨Z1400,Z6172,Z1400,Z1400⟩,⟨(R u113 Z2622 113),Z7105,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3616⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1754 100),(R Z6398 u88 88),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2870,Z7268,Z2870,Z2870⟩,Z3879⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5393 u86 86) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u38 Z2032 38),Z6712,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3164 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4206 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4266 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z5459,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6793 u88 88),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3224,(R (R Z7551 u88 88) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1236 26),Z6040,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2526 113),Z6999,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3454⟩,⟨⟨(R u65 Z447 65),(R (R Z5010 u76 76) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1481 94),Z6228,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2731 113),Z7172,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3719⟩,⟨⟨Z708,(R (R Z5260 u20 20) u84 84),Z708,Z708⟩,⟨Z1871,Z6490,Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R Z7336 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4307 u86 86) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,Z5507,Z1064,Z1064⟩,⟨Z2300,(R Z6887 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3256 127),Z7631,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4796 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1298 26),Z6096,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2543 49),Z7043,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3506⟩,⟨⟨(R u15 Z513 15),(R Z5073 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6288,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2781,(R Z7207 u88 88),Z2781,Z2781⟩,Z3773⟩,⟨⟨(R u79 Z742 79),(R (R Z5304 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1929 38),Z6588,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u106 Z3008 106),Z7421,(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨Z88,Z4496,Z88,Z88⟩,⟨(R Z1097 u30 30),(R Z5835 u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u38 Z2356 38),(R Z6918 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3272 63),Z7685,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4901 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1377,Z6136,Z1377,Z1377⟩,⟨(R u113 Z2575 113),(R Z7083 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3572⟩,⟨⟨Z618,(R Z5144 u112 112),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6356 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2840 127),(R Z7231 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3858⟩,⟨⟨(R u15 Z760 15),(R Z5326 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1948 38),(R Z6652 u104 104),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z3096 u44 44),Z7485,(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨Z146,(R (R Z4678 u107 107) u112 112),Z146,Z146⟩,⟨Z1181,Z5992,Z1181,Z1181⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6957 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,(R Z7828 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z390,(R (R (R Z4936 u20 20) u76 76) u84 84),Z390,Z390⟩,⟨(R u26 Z1407 26),Z6182,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2634 113),Z7114,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u79 Z658 79),(R (R Z5211 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1788 u36 36),Z6412,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2877,(R Z7276 u104 104),Z2877,Z2877⟩,Z3895⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5403 u86 86) u107 107),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2039,(R Z6717 u88 88),Z2039,Z2039⟩,⟨Z3177,(R Z7511 u88 88),Z3177,Z3177⟩,(R (R Z4224 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4282 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),Z5463,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6802 u88 88),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3237 63),(R Z7564 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4773 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1277,Z6052,Z1277,Z1277⟩,⟨(R u113 Z2530 113),(R Z7018 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨Z455,(R (R Z5051 u76 76) u112 112),Z455,Z455⟩,⟨Z1499,(R Z6240 u88 88),Z1499,Z1499⟩,⟨(R u113 Z2739 113),(R Z7181 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3739⟩,⟨⟨(R u94 Z714 94),(R (R Z5265 u20 20) u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1891,Z6540,Z1891,Z1891⟩,⟨(R u113 Z2953 113),(R Z7380 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4328,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),Z5629,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2319,Z6899,Z2319,Z2319⟩,⟨(R u127 Z3260 127),(R Z7645 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4808,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1308 26),Z6104,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2547 49),Z7050,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3530⟩,⟨⟨(R u15 Z531 15),(R Z5080 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6296 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7212 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3799⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5309 u20 20) u84 84) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1933 38),(R Z6604 u104 104),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z3023 63),Z7432,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4524,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,(R Z5872 u124 124),Z1133,Z1133⟩,⟨(R u38 Z2363 38),(R Z6932 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3294 127),Z7746,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4910 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,Z6154,Z1389,Z1389⟩,⟨Z2594,(R Z7092 u88 88),Z2594,Z2594⟩,Z3579⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6370 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2849 127),Z7249,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3864⟩,⟨⟨(R u15 Z764 15),(R (R Z5361 u86 86) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2001,Z6692,Z2001,Z2001⟩,⟨(R u63 Z3128 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4186⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4706,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1190,Z6000,Z1190,Z1190⟩,⟨(R Z2476 u44 44),Z6970,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3395⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4941 u76 76) u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6194,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2652,Z7129,Z2652,Z2652⟩,Z3639⟩,⟨⟨Z671,(R (R Z5219 u20 20) u84 84),Z671,Z671⟩,⟨(R Z1817 u107 107),Z6438,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2886,Z7291,Z2886,Z2886⟩,Z3980⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5408 u86 86) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2046 38),Z6735,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3201 u30 30),(R Z7528 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R (R (R Z4238 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4296 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z5487,Z969,Z969⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6816,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3247 63),Z7577,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z247,(R (R Z4781 u20 20) u84 84),Z247,Z247⟩,⟨(R Z1285 u90 90),Z6064,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2534 113),Z7032,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3488⟩,⟨⟨(R u26 Z471 26),(R (R Z5062 u20 20) u84 84),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u94 Z1542 94),Z6248,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2753,Z7190,Z2753,Z2753⟩,Z3760⟩,⟨⟨Z719,(R (R Z5289 u20 20) u84 84),Z719,Z719⟩,⟨(R Z1919 u102 102),Z6560,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2961,(R Z7401 u88 88),Z2961,Z2961⟩,(R (R (R Z4054 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4356 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1080,(R (R Z5739 u107 107) u112 112),Z1080,Z1080⟩,⟨Z2343,(R Z6903 u88 88),Z2343,Z2343⟩,⟨Z3264,Z7658,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z309 15),(R Z4853 u107 107),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1363,Z6112,Z1363,Z1363⟩,⟨(R u49 Z2551 49),Z7055,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3538⟩,⟨⟨Z567,(R Z5085 u86 86),Z567,Z567⟩,⟨(R Z1627 u30 30),Z6316,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2806,Z7217,Z2806,Z2806⟩,Z3827⟩,⟨⟨(R u79 Z750 79),(R Z5314 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1937 38),Z6618,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z3057 127),Z7464,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4540 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z5960,Z1167,Z1167⟩,⟨(R u106 Z2381 106),Z6945,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3319,Z7764,Z3319,Z3319⟩⟩,⟨⟨Z359,(R (R (R Z4924 u20 20) u76 76) u84 84),Z359,Z359⟩,⟨Z1394,Z6164,Z1394,Z1394⟩,⟨(R u49 Z2598 49),Z7097,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3596⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,(R Z6388 u88 88),Z1712,Z1712⟩,⟨Z2859,Z7255,Z2859,Z2859⟩,Z3874⟩,⟨⟨(R u15 Z768 15),(R (R Z5369 u86 86) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2025 u104 104),Z6702,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3153 127),(R Z7500 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R (R Z4192 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4733 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1197,Z6016,Z1197,Z1197⟩,⟨(R u49 Z2509 49),Z6978,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3432⟩,⟨⟨(R u1 Z411 1),(R (R Z4949 u76 76) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z6206 u104 104),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R Z2673 u20 20) u36 36),Z7151,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3651⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5243 u20 20) u84 84) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6448,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7312 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,(R (R Z3984 u20 20) u84 84)⟩,⟨⟨(R u26 Z882 26),(R (R Z5414 u86 86) u112 112),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z2107 u42 42),Z6749,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u94 Z3212 94),(R Z7537 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R (R Z4244 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4251 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5452 u124 124),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6763,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u94 Z3221 94),(R (R Z7548 u88 88) u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4749 u76 76) u124 124),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1205 u20 20),Z6032,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u49 Z2517 49),(R Z6994 u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3445⟩,⟨⟨(R u65 Z440 65),(R (R Z4989 u76 76) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1471 u30 30),Z6222,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2706 49),Z7168,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3686⟩,⟨⟨(R u94 Z703 94),(R (R Z5255 u20 20) u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u100 Z1860 100),Z6478,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2921 49),Z7330,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4304 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5504 u112 112) u124 124),Z1046,Z1046⟩,⟨(R Z2212 u44 44),Z6882,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3252 127),(R Z7617 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4791 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u26 Z1292 26),Z6086,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u113 Z2540 113),Z7038,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨(R u106 Z503 106),(R (R Z5070 u20 20) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6272,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u38 Z2769 38),(R Z7203 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3765⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5301 u20 20) u84 84) u107 107) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1926 38),Z6572,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u26 Z2983 26),(R Z7408 u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩,(R (R Z4100 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4472,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1089,(R Z5752 u124 124),Z1089,Z1089⟩,⟨(R u38 Z2350 38),Z6914,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3269 63),(R Z7670 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4897,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,Z6124,Z1371,Z1371⟩,⟨(R u113 Z2572 113),Z7080,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3559⟩,⟨⟨(R Z589 u44 44),(R Z5098 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1645 94),(R Z6350 u88 88),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u63 Z2826 63),Z7228,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3832⟩,⟨⟨(R u79 Z757 79),(R (R Z5323 u86 86) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1942 38),(R Z6642 u104 104),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z3092 u44 44),(R Z7472 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4634 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1177 u88 88),Z5978,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6952 u88 88) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3328,(R Z7800 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z375,(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112),Z375,Z375⟩,⟨Z1401,Z6176,Z1401,Z1401⟩,⟨(R u113 Z2624 113),Z7108,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3617⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z5206 u20 20) u84 84) u86 86) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,(R Z6400 u88 88),Z1765,Z1765⟩,⟨Z2871,Z7270,Z2871,Z2871⟩,Z3880⟩,⟨⟨Z811,(R Z5394 u86 86),Z811,Z811⟩,⟨(R u38 Z2033 38),Z6713,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3165 127),(R Z7508 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4208 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4268 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R Z5460 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2168 106),(R Z6794 u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3232 63),(R Z7561 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4769 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1261,(R Z6046 u88 88),Z1261,Z1261⟩,⟨(R u113 Z2527 113),(R Z7009 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3455⟩,⟨⟨(R u65 Z449 65),(R Z5011 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1482 94),Z6230,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2732 113),(R Z7174 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3724⟩,⟨⟨(R u94 Z709 94),(R (R (R Z5262 u20 20) u84 84) u107 107),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u38 Z1873 38),Z6492,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2946 113),Z7354,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4308 u86 86) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u86 86),(R Z5508 u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2302,Z6889,Z2302,Z2302⟩,⟨(R u127 Z3257 127),Z7632,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4797 u86 86) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1302 26),Z6098,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2544 49),Z7044,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3517⟩,⟨⟨(R u15 Z517 15),(R Z5075 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6290,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2790,(R (R Z7208 u88 88) u104 104),Z2790,Z2790⟩,Z3774⟩,⟨⟨(R u79 Z743 79),(R (R Z5306 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1930 38),Z6596,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z3013 u90 90) u124 124),Z7422,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4498 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1100 u30 30),Z5836,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u38 Z2357 38),Z6922,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3273 63),(R Z7734 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4902,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,Z6140,Z1382,Z1382⟩,⟨(R u113 Z2576 113),(R Z7085 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3574⟩,⟨⟨(R u15 Z619 15),Z5147,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6362 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2841 127),Z7235,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3860⟩,⟨⟨(R u15 Z761 15),(R Z5341 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1950 38),Z6660,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z3097 u44 44),Z7488,(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨Z152,(R Z4684 u107 107),Z152,Z152⟩,⟨Z1184,Z5994,Z1184,Z1184⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6958 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3359,(R Z7829 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4937 u76 76) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1410 26),Z6184,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2635 113),Z7115,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u79 Z659 79),(R (R Z5214 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1789 u36 36),Z6414,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2878,(R Z7277 u104 104),Z2878,Z2878⟩,(R Z3911 u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5404 u86 86) u107 107) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2040,Z6719,Z2040,Z2040⟩,⟨Z3194,(R Z7523 u88 88),Z3194,Z3194⟩,(R (R (R Z4230 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4284 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z965 u84 84),Z5483,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6804 u88 88),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3238 63),(R Z7565 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4776 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,Z6054,Z1280,Z1280⟩,⟨(R u113 Z2531 113),(R Z7019 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3463⟩,⟨⟨Z459,(R (R (R Z5057 u20 20) u84 84) u86 86),Z459,Z459⟩,⟨(R u94 Z1529 94),Z6242,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2743 113),Z7186,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3756⟩,⟨⟨Z715,(R (R (R Z5266 u20 20) u84 84) u124 124),Z715,Z715⟩,⟨Z1911,(R Z6544 u104 104),Z1911,Z1911⟩,⟨(R u113 Z2955 113),(R Z7381 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4338,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,(R Z5650 u124 124),Z1075,Z1075⟩,⟨Z2321,Z6900,Z2321,Z2321⟩,⟨(R u127 Z3261 127),Z7648,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4810,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R u26 Z1311 26) u30 30),Z6106,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u49 Z2548 49),Z7051,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3531⟩,⟨⟨(R u79 Z550 79),(R (R Z5082 u86 86) u107 107),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6298,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7213 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3800⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5310 u20 20) u84 84) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1934 38),Z6608,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3024 63),Z7433,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4534,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,Z5890,Z1142,Z1142⟩,⟨Z2364,Z6934,Z2364,Z2364⟩,⟨(R u127 Z3299 127),(R Z7750 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z349,(R (R Z4917 u76 76) u112 112),Z349,Z349⟩,⟨Z1390,Z6156,Z1390,Z1390⟩,⟨(R u49 Z2595 49),(R Z7093 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3589⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6374 u88 88) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2850 127),(R Z7250 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3866⟩,⟨⟨(R u15 Z765 15),(R Z5365 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2002,Z6694,Z2002,Z2002⟩,⟨(R u63 Z3140 63),(R Z7497 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R (R Z4189 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4714 u112 112) u124 124),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1191,Z6006,Z1191,Z1191⟩,⟨(R Z2477 u44 44),Z6972,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3397⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4944 u76 76) u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6196,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2658,Z7133,Z2658,Z2658⟩,Z3641⟩,⟨⟨Z689,(R (R (R Z5220 u20 20) u84 84) u124 124),Z689,Z689⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6442,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2896,Z7292,Z2896,Z2896⟩,(R (R Z3981 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5409 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2050,Z6745,Z2050,Z2050⟩,⟨(R Z3203 u30 30),(R Z7529 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R (R (R Z4240 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4298 u86 86) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5495 u107 107) u112 112),Z1023,Z1023⟩,⟨(R u106 Z2180 106),Z6817,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3248 127),Z7589,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z250,(R (R (R Z4782 u20 20) u84 84) u124 124),Z250,Z250⟩,⟨(R Z1286 u90 90),Z6068,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2535 113),Z7034,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3489⟩,⟨⟨(R u26 Z473 26),(R (R Z5065 u20 20) u84 84),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6256,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u38 Z2761 38),(R Z7195 u104 104),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3761⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5290 u20 20) u84 84) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1920 u102 102),Z6562,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2965,(R Z7402 u88 88),Z2965,Z2965⟩,(R (R (R Z4056 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4360,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R Z5742 u107 107),Z1082,Z1082⟩,⟨Z2344,Z6905,Z2344,Z2344⟩,⟨(R u63 Z3265 63),(R Z7660 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4856,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1364,(R Z6114 u88 88),Z1364,Z1364⟩,⟨(R u113 Z2568 113),Z7066,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3542⟩,⟨⟨Z576,(R (R Z5086 u86 86) u124 124),Z576,Z576⟩,⟨(R Z1628 u30 30),Z6320,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u63 Z2808 63),Z7218,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3828⟩,⟨⟨(R u79 Z751 79),(R Z5315 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1938 38),Z6620,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z3062 127),Z7466,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4544,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1168,Z5964,Z1168,Z1168⟩,⟨Z2384,(R Z6946 u88 88),Z2384,Z2384⟩,⟨Z3320,Z7766,Z3320,Z3320⟩⟩,⟨⟨Z365,(R (R (R Z4925 u20 20) u76 76) u84 84),Z365,Z365⟩,⟨(R u26 Z1395 26),Z6166,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2608 49),Z7098,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3613⟩,⟨⟨Z643,(R (R (R (R Z5202 u20 20) u84 84) u86 86) u107 107),Z643,Z643⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6390 u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2860,Z7256,Z2860,Z2860⟩,Z3875⟩,⟨⟨(R u79 Z786 79),(R Z5370 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2027 u104 104),Z6704,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3154 127),(R Z7502 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4194 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4734 u20 20) u76 76) u84 84),Z194,Z194⟩,⟨Z1198,Z6022,Z1198,Z1198⟩,⟨(R u49 Z2510 49),Z6979,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3433⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4950 u76 76) u86 86) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R Z6208 u104 104),Z1447,Z1447⟩,⟨(R u100 Z2679 100),(R Z7154 u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3672⟩,⟨⟨(R Z695 u30 30),(R (R Z5244 u20 20) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6456,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7313 u88 88) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,(R Z3986 u86 86)⟩,⟨⟨(R Z887 u20 20),(R (R Z5415 u86 86) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2108 u42 42),(R Z6750 u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u94 Z3213 94),(R (R Z7539 u88 88) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩,(R (R (R Z4246 u20 20) u84 84) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25861 ok25861)
