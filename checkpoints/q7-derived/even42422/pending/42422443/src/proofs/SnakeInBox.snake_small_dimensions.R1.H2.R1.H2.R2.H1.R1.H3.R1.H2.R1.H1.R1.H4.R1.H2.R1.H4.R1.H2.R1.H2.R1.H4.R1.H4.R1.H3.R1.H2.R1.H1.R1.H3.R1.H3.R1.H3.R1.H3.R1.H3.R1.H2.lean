import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s35714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 134148204068959) (lf 57349)) (node (lf 1026913085091496068) (lf 1116998268757762112) (lf 7674728338052042227762) (lf 1026913085091496068)) (node (lf 100344827939109294114947140) (lf 9298023790048298139676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 9150666042126304673878) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3375481) (lf 9002893890470824935436) (lf 5033517067)) (node (lf 131403384971407) (lf 702640711807500304) (lf 9003074068540780544074) (lf 131403384971407)) (node (lf 64327672045651) (lf 1116985074618318888) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114389) (lf 122605479460884) (lf 16712114389) (lf 16712114389))) (node (node (lf 1220629) (lf 864780748853870616) (lf 765702103586127908) (lf 1220629)) (node (lf 1107989974220161190) (lf 963849491537641488) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725987057755) (lf 7822257256844736544822) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549869) (lf 1004413778987139114) (lf 16980549869) (lf 16980549869))) (node (node (lf 10478164980977407000588) (lf 878304193596047406) (lf 7231925411090868355114) (lf 10478164980977407000588)) (node (lf 1663171) (lf 963853888912982040) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 9150539929242110165056) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 1004418178778546244) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3359063) (lf 7305649320498383061004) (lf 1204363)) (node (lf 8486285992611741450374) (lf 119859854393422) (lf 1062960569982206008) (lf 8486285992611741450374)) (node (lf 44535523155985) (lf 9298122869240100470812) (lf 44535523155985) (lf 44535523155985)) (node (lf 111225898279995991999184944) (lf 105012756086796) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 9003074034455920082956) (lf 81000833945388945089052676)) (node (lf 62125695688721) (lf 6862972500923845558288) (lf 62125695688721) (lf 62125695688721)) (node (lf 117112149942421) (lf 6863008546213539004462) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 891817740586237988) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910023) (lf 1135014318682636312) (lf 1062939679261130788) (lf 1677910023)) (node (lf 1531963) (lf 702645111196188696) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 954863182198439990) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 108864469516336) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 1116999921649516590) (lf 8707800044979138199594) (lf 188431)) (node (lf 5839118407) (lf 8855401009271242670104) (lf 5839118407) (lf 5839118407)) (node (lf 1892455) (lf 9298276011418640646208) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 945864779774967878) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 7674611223571009454092) (lf 10000375941)) (node (lf 11342758052) (lf 1117010368419266646) (lf 9002920942854914785348) (lf 11342758052)) (node (lf 101553901350691461298487312) (lf 8855220874082240544808) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8255332403) (lf 990868890211549196) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956871) (lf 819744752043212816) (lf 945837291111645204) (lf 9731956871)) (node (lf 12550856883) (lf 9297978747454954586128) (lf 12550856883) (lf 12550856883)) (node (lf 14430134471) (lf 7896071250339426730030) (lf 14430134471) (lf 14430134471)) (node (lf 8389615731) (lf 1098968476817285156) (lf 8389615731) (lf 8389615731))) (node (node (lf 1261025489527685140) (lf 981870486713819164) (lf 765703199876530214) (lf 1261025489527685140)) (node (lf 16980123835) (lf 7822203197156533583896) (lf 16980123835) (lf 16980123835)) (node (lf 778327) (lf 1135007169977778230) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 882810542271004722) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564815) (lf 1135014320695902262) (lf 134148203675696) (lf 1564815)) (node (lf 50033081294923) (lf 756690504405811228) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032745) (lf 119853210615884) (lf 8121032745) (lf 8121032745)) (node (lf 3359031) (lf 111063493050442) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 7305712370893166362636) (lf 13356032135)) (node (lf 7315218445) (lf 5756068777307456864272) (lf 8117504250012521594950) (lf 7315218445)) (node (lf 120410953392339) (lf 7896071247040891846696) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 1004400583371014164) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14027071633) (lf 89619862126608) (lf 990873288862040084) (lf 14027071633)) (node (lf 2007189) (lf 9298023783451228373008) (lf 2007189) (lf 2007189)) (node (lf 1794139) (lf 1080959575597367342) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 1004418176765280294) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361547) (lf 92369916100648) (lf 7674728331454972461094) (lf 10537361547)) (node (lf 1564847) (lf 8043618169236979400728) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 9150666026733141884986) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 111063492804664) (lf 3285391) (lf 3285391))) (node (node (lf 12953329821) (lf 107215269232704) (lf 1062960569982206000) (lf 12953329821)) (node (lf 51132458688581) (lf 7822239228152575868956) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 119853210615886) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 122609640210514) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3440975) (lf 6051198665889813790732) (lf 155655)) (node (lf 88858040197222780681601030) (lf 13086867532) (lf 936856480001851448) (lf 88858040197222780681601030)) (node (lf 61028331806795) (lf 981870486714155036) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194287) (lf 1117024657037197408) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 3473785) (lf 7674755338759085572108) (lf 13624254603)) (node (lf 1071961176664260750) (lf 9150287701274697891856) (lf 8707854109065387671632) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 9150539916047970631720) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547861) (lf 1098983322371915796) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981044251920580612) (lf 107212584878104) (lf 882795691481890852) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 1116971880478933008) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294557) (lf 9150422830154240180278) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 990896932791222314) (lf 1056891) (lf 1056891))) (node (node (lf 10805813389) (lf 107214061273134) (lf 891806189405798442) (lf 10805813389)) (node (lf 6778626117) (lf 1134990677303197720) (lf 6778626117) (lf 6778626117)) (node (lf 7315693637) (lf 8855401031261475225664) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 107759119622212) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 8707601870102859120652) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 131954482479182) (lf 1062964968028782648) (lf 26940786663461)) (node (lf 62128917192783) (lf 1080949679992864796) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347153) (lf 105012756152332) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 702640716170477700) (lf 3506559) (lf 7231889370199221420052) (lf 702640716170477700)) (node (lf 4362477585) (lf 7822203192758487072784) (lf 4362477585) (lf 4362477585)) (node (lf 16443416773) (lf 819750796135940142) (lf 16443416773) (lf 16443416773)) (node (lf 16577650871) (lf 936853736860024868) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893331) (lf 878297595318222876) (lf 8707745998485074772004) (lf 10268893331)) (node (lf 11585104751532957909034) (lf 6420223625954293252120) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 121510733455517) (lf 1116992771199696950) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056383) (lf 114362027737136) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 864791194952532022) (lf 1098971775352242218) (lf 86441664369572614215221262)) (node (lf 126458200121538) (lf 9150566928849641881624) (lf 126458200121538) (lf 126458200121538)) (node (lf 6912794663) (lf 6443089996) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 1004423676470984774) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 801717702841729036) (lf 13221666949)) (node (lf 129205167055019) (lf 1117012567442522202) (lf 9002947964452679057476) (lf 129205167055019)) (node (lf 16107839632) (lf 819747496258879528) (lf 16107839632) (lf 16107839632)) (node (lf 16443662547) (lf 1062972117002059788) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 837748700024881168) (lf 7453367392674450538516) (lf 1187857)) (node (lf 16308986035) (lf 837748701971038224) (lf 16308986035) (lf 16308986035)) (node (lf 14430036119) (lf 9150449847353957941294) (lf 14430036119) (lf 14430036119)) (node (lf 8255135803) (lf 105014500917286) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893333) (lf 1080971123422527516) (lf 91263223595046) (lf 10268893333)) (node (lf 1581213) (lf 9150368770466037219352) (lf 1581213) (lf 1581213)) (node (lf 12987084341976450695248) (lf 864793388137316410) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8657969217) (lf 909832140035276850) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830105) (lf 107214866579514) (lf 945863679390810160) (lf 2214830105)) (node (lf 50033081278475) (lf 756690505747988508) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742763) (lf 131948912312396) (lf 7315742763) (lf 7315742763)) (node (lf 3211577) (lf 1062972121162809418) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10268844165) (lf 3408241) (lf 909804095509299212) (lf 10268844165)) (node (lf 7315169293) (lf 6862873421732043227152) (lf 9003002008747719229510) (lf 7315169293)) (node (lf 120410819158163) (lf 9150449844055423057960) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936101522781798484) (lf 882786897200971796) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570207763) (lf 1116982327450206224) (lf 6272640672762163413028) (lf 5570207763)) (node (lf 31339772796967) (lf 1080943082922934288) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 8855392014166615818286) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619420) (lf 1062954526560845862) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698111123) (lf 954870334661230632) (lf 9003001991155533185062) (lf 14698111123)) (node (lf 11806208975238511067168) (lf 9297996766251510611992) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1990887) (lf 963875879145537600) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 122609640030264) (lf 3408145) (lf 3408145))) (node (node (lf 1335331) (lf 963875879145463872) (lf 1062963868517138480) (lf 1335331)) (node (lf 51132458688525) (lf 9297978754052024352796) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501005) (lf 1117024657037197390) (lf 8389501005) (lf 8389501005)) (node (lf 3293509) (lf 1098993770618060882) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 7305577262904345001996) (lf 1138821)) (node (lf 100617059377319) (lf 13087014988) (lf 1098986069003108408) (lf 100617059377319)) (node (lf 61028197556239) (lf 1134992876326453276) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 107764958093380) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 9002920912068589207564) (lf 7453250302387237781643)) (node (lf 4362477615) (lf 7084306408210998558736) (lf 8707854110164899299410) (lf 4362477615)) (node (lf 64327135043605) (lf 981877084186689576) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147495) (lf 860280998322323492) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408787) (lf 963859940656201752) (lf 990882084149395492) (lf 14295408787)) (node (lf 66524279136297) (lf 9298275985030361579536) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767885) (lf 7822284278442500816950) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007727) (lf 1062972119015325738) (lf 1007727) (lf 1007727))) (node (node (lf 14832345229) (lf 963877534318641198) (lf 7674728333653995716650) (lf 14832345229)) (node (lf 97926681115943859833552900) (lf 1116976278525296664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 8855419045659984740416) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 1062972120760156228) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 7231871351402665394188) (lf 4630618117)) (node (lf 57727649128487) (lf 116561319559252) (lf 134148204068920) (lf 57727649128487)) (node (lf 7583965261) (lf 6715398561528040243240) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731837136) (lf 1004410478438940684) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 85771571798148) (lf 734170311808974864) (lf 882786895388868628) (lf 85771571798148)) (node (lf 62126769446953) (lf 9150368766067990708240) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704470204565) (lf 7084387489496965791790) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 990896932388569124) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 878304192388087836) (lf 8117504231320823922724) (lf 12282159251)) (node (lf 12550824091) (lf 7822176175558769311768) (lf 12550824091) (lf 12550824091)) (node (lf 121510666338460) (lf 954863183003811894) (lf 121510666338460) (lf 121510666338460)) (node (lf 1958111) (lf 120959097602096) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 963877534855512118) (lf 1062947375842476080) (lf 1564833)) (node (lf 5436399685) (lf 1134990677303361560) (lf 5436399685) (lf 5436399685)) (node (lf 16577781959) (lf 981901273039798348) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 1062958370959122502) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1171591) (lf 3260771) (lf 909804095509233676) (lf 1171591)) (node (lf 1053937981793255562) (lf 131954482479200) (lf 9003002007648207601732) (lf 1053937981793255562)) (node (lf 50033618231379) (lf 9150404808059149271080) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 1004392886789505044) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035389090457605750796) (lf 107212048007184) (lf 7453376399873705295892) (lf 10035389090457605750796)) (node (lf 1466533) (lf 864770298393133072) (lf 1466533) (lf 1466533)) (node (lf 14430150809) (lf 981880382318805038) (lf 14430150809) (lf 14430150809)) (node (lf 16980598971) (lf 122606687027238) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319065) (lf 783718705078321192) (lf 945847186716229670) (lf 1319065)) (node (lf 138551351525532) (lf 819738700165857304) (lf 138551351525532) (lf 138551351525532)) (node (lf 12987084341976450596896) (lf 8855301948771138011194) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050817) (lf 122607492726834) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214797329) (lf 981891933633462330) (lf 1098986069003108400) (lf 2214797329)) (node (lf 128657491845314) (lf 7084333436405832597532) (lf 128657491845314) (lf 128657491845314)) (node (lf 15906726091) (lf 1135039055815114828) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 122609505992784) (lf 3506491) (lf 3506491)))) (node (node (node (lf 756688309946728580) (lf 3506545) (lf 76972793724940) (lf 756688309946728580)) (node (lf 1433647) (lf 684626314640162832) (lf 936859780147445834) (lf 1433647)) (node (lf 133605092909203) (lf 963862685006004264) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114419) (lf 1004413777510744084) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013707411) (lf 878287699444989976) (lf 7674593222366639472676) (lf 12013707411)) (node (lf 65424633258023) (lf 79171280289808) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 9150566940944269787182) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 860285396771553322) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 107213658783784) (lf 882798990016774186) (lf 8043618171440365453450)) (node (lf 140750441922720) (lf 7896071238244798824472) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925315) (lf 1116998268757835840) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 6980100152) (lf 3178773) (lf 3178773))) (node (node (lf 1351843) (lf 105564055797824) (lf 1062964968028782640) (lf 1351843)) (node (lf 44535388872717) (lf 864776895462899740) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135039063399416036) (lf 8855419056655101018196) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3457353) (lf 122610311299164) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 6272631652368769122316) (lf 1138823)) (node (lf 127005875314855) (lf 138549404860492) (lf 108858631045176) (lf 127005875314855)) (node (lf 1712209) (lf 8043735265026314502172) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 860278797688422412) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 42333143965709) (lf 3441021) (lf 9002947933666353479692) (lf 42333143965709)) (node (lf 26941189333009) (lf 8855193839290336739344) (lf 1062970465587101788) (lf 26941189333009)) (node (lf 16443416787) (lf 1134999473396383784) (lf 16443416787) (lf 16443416787)) (node (lf 16712130803) (lf 105014366765092) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295474325) (lf 1080953530968047640) (lf 8117369123332002562084) (lf 14295474325)) (node (lf 66524816023577) (lf 702645109854011416) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555702301) (lf 8855301946572114755638) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105595) (lf 12818251824) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 1080971124630487086) (lf 8707755008982864412714) (lf 270351)) (node (lf 125357547602052) (lf 9150539907251877609496) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547845) (lf 1116998268757999680) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 909835989198389318) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155205) (lf 3293533) (lf 6567806579146423091212) (lf 1155205)) (node (lf 57728185999397) (lf 981902379597906006) (lf 7674755369545411149892) (lf 57728185999397)) (node (lf 7584096337) (lf 783718699374067752) (lf 7584096337) (lf 7584096337)) (node (lf 8255348851) (lf 1004417075508805644) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154239499) (lf 756694357259911184) (lf 81370840170516) (lf 3154239499)) (node (lf 32439284424723) (lf 7822239221555506102288) (lf 32439284424723) (lf 32439284424723)) (node (lf 12618104422856248672326) (lf 9150422825756193669166) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130805) (lf 90166933577764) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429905047) (lf 107212853313564) (lf 1062939679261524004) (lf 14429905047)) (node (lf 102816351084699) (lf 6862972505321892069400) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297895580) (lf 981884780768084022) (lf 138553297895580) (lf 138553297895580)) (node (lf 8658067577) (lf 129757338239024) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 1080963977066709046) (lf 115454224302128) (lf 1564827)) (node (lf 180325276237892) (lf 6420223628153316507676) (lf 180325276237892) (lf 180325276237892)) (node (lf 8121032807) (lf 981902372551442508) (lf 8121032807) (lf 8121032807)) (node (lf 3162419) (lf 1004417079669555274) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 76972793659404) (lf 11208351879)) (node (lf 3288686605) (lf 1117024659922944112) (lf 7674755370644922777670) (lf 3288686605)) (node (lf 102157552558725185994768402) (lf 8855274917277769089064) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 1004396185324437524) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 963859940119330832) (lf 9002920916466635718676) (lf 9731956877)) (node (lf 16443138213) (lf 8043645186436697161744) (lf 16443138213) (lf 16443138213)) (node (lf 14363033752) (lf 1135002771931103278) (lf 14363033752) (lf 14363033752)) (node (lf 16846250171) (lf 1004411579695415334) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 878304193193394216) (lf 891803990382542886) (lf 3959660571)) (node (lf 516143) (lf 8855256894083166552088) (lf 516143) (lf 516143)) (node (lf 942187) (lf 9150539925943575281722) (lf 942187) (lf 942187)) (node (lf 1157563659344281792) (lf 107758515421240) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 6509830161) (lf 1116999922454822970) (lf 108858631045168) (lf 6509830161)) (node (lf 44535388921925) (lf 8855220867485170778140) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250187) (lf 116554675683406) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 990907373118521426) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92369178460294) (lf 3277173) (lf 7674728317161321299980) (lf 92369178460294)) (node (lf 91277957943850287122137102) (lf 6198808649475800924176) (lf 8707809069770579001418) (lf 91277957943850287122137102)) (node (lf 8929206032956583854226) (lf 1116985074618302504) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 1004418175557320724) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013756563) (lf 878297595049787416) (lf 765702100364902436) (lf 12013756563)) (node (lf 100617327796375) (lf 954842292282884112) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 9150666020136072118318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 882810541734133802) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10477894764999764770828) (lf 1116985077504344104) (lf 93465468076074) (lf 10477894764999764770828)) (node (lf 614467) (lf 9150449835259330035736) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 1116998268757852224) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 909834883244310596) (lf 3293461) (lf 3293461))) (node (node (lf 1351717) (lf 1080969474624847936) (lf 1098999263142838320) (lf 1351717)) (node (lf 59929625468997) (lf 8043645193033766928412) (lf 59929625468997) (lf 59929625468997)) (node (lf 138554371817700) (lf 9298276022413756923988) (lf 138554371817700) (lf 138554371817700)) (node (lf 3244363) (lf 1099000919389798492) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90117) (lf 3490125) (lf 134155384815720) (lf 90117)) (node (lf 1368103) (lf 1116999922857476160) (lf 9003001997752602951730) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 85767142080540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449731119) (lf 1117012562409160794) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 3408249) (lf 7674737324360576057356) (lf 9597722763)) (node (lf 131403384938639) (lf 702640711941718032) (lf 945870277937086544) (lf 131403384938639)) (node (lf 51132995624981) (lf 8043735271623384268840) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461525) (lf 1062954525352886292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46731190542357) (lf 864774695835664408) (lf 8707628904894762926116) (lf 46731190542357)) (node (lf 1107989974220161174) (lf 9150548910053085855760) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555816989) (lf 8043618185729653817398) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980549853) (lf 936853737262678058) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164982626875768844) (lf 864786796906020910) (lf 7305712387385840779306) (lf 10478164982626875768844)) (node (lf 1728707) (lf 981868287690899480) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 9298113881832055013440) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 990899676537126980) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335435) (lf 3408215) (lf 7674584201973245181964) (lf 1335435)) (node (lf 8486322021408760414342) (lf 10939531342) (lf 114356189265976) (lf 8486322021408760414342)) (node (lf 6510223439) (lf 981870487116922908) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991998988336) (lf 122604942131212) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86321394720907) (lf 3408255) (lf 738671705970737172) (lf 86321394720907)) (node (lf 4362477609) (lf 7084333429808762830864) (lf 4362477609) (lf 4362477609)) (node (lf 14832804037) (lf 7084369475098456277038) (lf 14832804037) (lf 14832804037)) (node (lf 16577880247) (lf 891802892548751396) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 756694358065217564) (lf 7305793448880598712356) (lf 3691192343)) (node (lf 32439015923739) (lf 8855139800492854706200) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718491165) (lf 981884780365316150) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056439) (lf 122608834625584) (lf 2056439) (lf 2056439))) (node (node (lf 516119) (lf 1135014320159031342) (lf 9002947950159027896362) (lf 516119)) (node (lf 6912860231) (lf 9150548914451132366872) (lf 6912860231) (lf 6912860231)) (node (lf 7449944167) (lf 116553870327884) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 1004418178912763974) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 765688909446594572) (lf 11074117765)) (node (lf 1400875) (lf 1135024766928781398) (lf 8117504248913009967172) (lf 1400875)) (node (lf 1966289) (lf 9150368779262130241576) (lf 1966289) (lf 1966289)) (node (lf 7718199347) (lf 1004423672578670604) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 878301992559493136) (lf 81370840236052) (lf 11745239183)) (node (lf 12282388627) (lf 7084387473004291375120) (lf 12282388627) (lf 12282388627)) (node (lf 16577650899) (lf 8043645202929371578414) (lf 16577650899) (lf 16577650899)) (node (lf 8389615723) (lf 1099000915631702052) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330428900450345598996) (lf 981891931620196380) (lf 7231889380094826070054) (lf 10330428900450345598996)) (node (lf 1532061) (lf 8043564126041450856472) (lf 1532061) (lf 1532061)) (node (lf 778319) (lf 9150666024534118629430) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 882803389875388466) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826959) (lf 864793393975787578) (lf 891820483057057840) (lf 1826959)) (node (lf 58829174317131) (lf 756690504540028956) (lf 58829174317131) (lf 58829174317131)) (node (lf 108807751488355205487820840) (lf 1080983764853276748) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424567) (lf 111057654505546) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10268844167) (lf 3260781) (lf 801717706465624076) (lf 10268844167)) (node (lf 3288637453) (lf 6198790635077291409424) (lf 936857581124190278) (lf 3288637453)) (node (lf 133605092925651) (lf 8043645199630836695080) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681444) (lf 105013293023252) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 936836693155233932) (lf 107212048171024) (lf 9003001981259928535060) (lf 936836693155233932)) (node (lf 16443023509) (lf 79170072313872) (lf 16443023509) (lf 16443023509)) (node (lf 51133398278219) (lf 1116988373153202222) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 1004423674323501094) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550643867) (lf 107213658619944) (lf 882796793409601574) (lf 12550643867)) (node (lf 1581121) (lf 837753100017549336) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 9298276008120105762874) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 122609103093816) (lf 3293443) (lf 3293443))) (node (node (lf 10805780625) (lf 105564055650368) (lf 945870276460675120) (lf 10805780625)) (node (lf 59928551710789) (lf 8043600157037493141532) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 131948912312398) (lf 68727060930637) (lf 68727060930637)) (node (lf 3547567) (lf 1062964973599031378) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 666609713886167052) (lf 155659)) (node (lf 88859811120685952419553314) (lf 116561319460940) (lf 945863679390810168) (lf 88859811120685952419553314)) (node (lf 61028331806791) (lf 85768350040092) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943791) (lf 1135039055815114848) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3506553) (lf 7748542315054057996300) (lf 11476787339)) (node (lf 1071961176664227982) (lf 6420223621556246741008) (lf 1062963868517335120) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 9298113868637915480104) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513108) (lf 1099000914557960212) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981046450943836164) (lf 107212584894488) (lf 909817289648767012) (lf 10182981046450943836164)) (node (lf 35737953558553) (lf 1134986279256850448) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 9297996782744185028662) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056879) (lf 1004423674591936554) (lf 1056879) (lf 1056879))) (node (node (lf 10537312397) (lf 95668451000366) (lf 936842186350592042) (lf 10537312397)) (node (lf 5167947781) (lf 963853888912998424) (lf 5167947781) (lf 5167947781)) (node (lf 7315693605) (lf 9150548936441364922432) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 122608700686404) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3359067) (lf 9002749775282748817420) (lf 1089541)) (node (lf 31338833174565) (lf 136352529055822) (lf 1098993765584617528) (lf 31338833174565)) (node (lf 53331750412305) (lf 1116978477548699676) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731837136) (lf 122604942196748) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 79174300680324) (lf 3539327) (lf 7305676346494193844244) (lf 79174300680324)) (node (lf 7583834161) (lf 8043564121643404345360) (lf 7583834161) (lf 7583834161)) (node (lf 14295802005) (lf 8855256906177794457646) (lf 14295802005) (lf 14295802005)) (node (lf 9150697582724241866934) (lf 945860936114782244) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893319) (lf 819744752848519196) (lf 7674737337554715590692) (lf 10268893319)) (node (lf 11585104751532957909018) (lf 6715371531134182948888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766813) (lf 100062001217590) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 114355585286192) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 878307492667850806) (lf 882803388063301680) (lf 1319067)) (node (lf 117661100425350) (lf 9298140881439586730008) (lf 117661100425350) (lf 117661100425350)) (node (lf 108203214782563847118569510) (lf 131948912164940) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391789) (lf 108858631249990) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 76969572433932) (lf 13221798021)) (node (lf 129204361715851) (lf 1135026963804553306) (lf 945863680867319876) (lf 129204361715851)) (node (lf 16107839632) (lf 7822239234749645635624) (lf 16107839632) (lf 16107839632)) (node (lf 16443662515) (lf 1098983321835044876) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398541) (lf 878304191582781456) (lf 7674728321559367811092) (lf 44533509398541)) (node (lf 102816619585683) (lf 8855274904083629555728) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577650839) (lf 9298023799943902789678) (lf 16577650839) (lf 16577650839)) (node (lf 16980599027) (lf 860285396503117862) (lf 16980599027) (lf 16980599027))) (node (node (lf 1253527) (lf 1116999920441557020) (lf 882796790993518630) (lf 1253527)) (node (lf 2072769) (lf 9297942723055982067736) (lf 2072769) (lf 2072769)) (node (lf 12986944728738600452128) (lf 7822284280641524072506) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8657838145) (lf 945860937054306354) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214830097) (lf 107214866595898) (lf 990899676335603760) (lf 2214830097)) (node (lf 99740291233317385855918146) (lf 8855193845887406506012) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7181262891) (lf 136347495694412) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 1098989372571549770) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11342585989) (lf 3441009) (lf 936825693676175372) (lf 11342585989)) (node (lf 1351139265060618276) (lf 7084234350616960499728) (lf 1062958370959196230) (lf 1351139265060618276)) (node (lf 133604958691475) (lf 9298023796645367906344) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936103172250566740) (lf 1004410478975811604) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5570453523) (lf 1116999919636250640) (lf 747687701318516772) (lf 5570453523)) (node (lf 31339772796951) (lf 1116971880478769168) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357895706) (lf 9150539919346505515054) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227553884) (lf 1098983323579875366) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12550627467) (lf 963877533915988008) (lf 1062940778773151782) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 864774696439644184) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 981890277923455040) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 120959097602104) (lf 3457297) (lf 3457297))) (node (node (lf 303139) (lf 963877535526600768) (lf 1098992666072973360) (lf 303139)) (node (lf 59928551710733) (lf 7084387479601361141788) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630988) (lf 8043744303011894837332) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342661) (lf 1099000918718709842) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 666609717644263436) (lf 1204357)) (node (lf 96218610196615) (lf 131954482479180) (lf 909835981346619448) (lf 96218610196615)) (node (lf 100948774286038799349235726) (lf 981870486714171420) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856913457) (lf 860268902083624972) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 3375485) (lf 8117504218126684389388) (lf 1155085)) (node (lf 3288719377) (lf 756683907336044560) (lf 9003002015344788996178) (lf 3288719377)) (node (lf 12544308438262509879364) (lf 8855419032465845207080) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121147479) (lf 1004396186398179364) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537345173) (lf 963877532842246168) (lf 90166933192740) (lf 10537345173)) (node (lf 66524279136281) (lf 6420169582758764707864) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 7896071254737473241142) (lf 68725987057749) (lf 68725987057749)) (node (lf 974959) (lf 1098983323848310826) (lf 974959) (lf 974959))) (node (node (lf 8117288054694580748428) (lf 981891932828155950) (lf 882798992432857130) (lf 8117288054694580748428)) (node (lf 125908377182341) (lf 1134990677303214104) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 9150566950839874437184) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 1098986074036666436) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 747674510937079820) (lf 2483200005)) (node (lf 57728185999399) (lf 1080980471888609364) (lf 1099008059235991608) (lf 57728185999399)) (node (lf 5436448785) (lf 6862972514117985091624) (lf 5436448785) (lf 5436448785)) (node (lf 140753663541456) (lf 891817738975625228) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1171471) (lf 878285499884830736) (lf 936830091722620948) (lf 1171471)) (node (lf 62126769446929) (lf 9297942718657935556624) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002017000365523092) (lf 837765193437495342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259515496) (lf 990882084351082532) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642899) (lf 864780749122306076) (lf 936838889426518052) (lf 14429642899)) (node (lf 12550758555) (lf 8855193843688383250456) (lf 12550758555) (lf 12550758555)) (node (lf 1135028616763703452) (lf 9150539923744552026166) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1958079) (lf 122610311200816) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 981891933365026870) (lf 107756703383600) (lf 1826977)) (node (lf 7047012421) (lf 9150666008041444212760) (lf 7047012421) (lf 7047012421)) (node (lf 16577781927) (lf 116554675683404) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 1062972120894373958) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1237127) (lf 3309923) (lf 936825693676109836) (lf 1237127)) (node (lf 1053944578863022218) (lf 136352529055840) (lf 1062957271447568452) (lf 1053944578863022218)) (node (lf 63228026216531) (lf 7084387486198430908456) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 860278798225293332) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072140) (lf 89619861979152) (lf 7674737328758622568468) (lf 82209907429036952849072140)) (node (lf 1466517) (lf 864770298527350800) (lf 1466517) (lf 1466517)) (node (lf 16711868569) (lf 95663954690094) (lf 16711868569) (lf 16711868569)) (node (lf 16846315739) (lf 882810541465698342) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 878297596123529256) (lf 91266444820518) (lf 1269787)) (node (lf 532543) (lf 7822239225953552613400) (lf 532543) (lf 532543)) (node (lf 843877) (lf 9150449853951027707962) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 1062954527366152242) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346521) (lf 102265520914490) (lf 909835981346619440) (lf 4362346521)) (node (lf 119860392116362) (lf 783712102170083356) (lf 119860392116362) (lf 119860392116362)) (node (lf 15906726059) (lf 1135043453861691468) (lf 15906726059) (lf 15906726059)) (node (lf 3522875) (lf 1062972121565462608) (lf 3522875) (lf 3522875)))) (node (node (node (lf 83572548485252) (lf 3539313) (lf 1062926485121597452) (lf 83572548485252)) (node (lf 26941189349415) (lf 8855121781696298680336) (lf 8707800062571324244042) (lf 26941189349415)) (node (lf 8929206034056162730178) (lf 981877083783921704) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 936853735786283028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161191059) (lf 756694357796782104) (lf 747687705076613156) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1080943082922950672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 1080959575597514798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 801734198536060970) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286173) (lf 1080956280485314600) (lf 891806189405732906) (lf 1286173)) (node (lf 1597507) (lf 8043645190834743672856) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 1135012667535753280) (lf 1925283) (lf 1925283)) (node (lf 3195157) (lf 129755190755384) (lf 3195157) (lf 3195157))) (node (node (lf 1368227) (lf 105559559266368) (lf 1098993765584617520) (lf 1368227)) (node (lf 59929625501773) (lf 864776895597117468) (lf 59929625501773) (lf 59929625501773)) (node (lf 1135039063399416036) (lf 1080980466318442580) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490121) (lf 1062970471157170268) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 738667307924226060) (lf 1204359)) (node (lf 100617059360903) (lf 138551552344140) (lf 1098987168514752568) (lf 100617059360903)) (node (lf 5436465229) (lf 954848889352650780) (lf 5436465229) (lf 5436465229)) (node (lf 70926084153393) (lf 1004393985764278284) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5167521805) (lf 3506557) (lf 8707854071681992327180) (lf 5167521805)) (node (lf 62125695688745) (lf 9150341744470226436112) (lf 1098999263142936668) (lf 62125695688745)) (node (lf 14295916693) (lf 9150666016837537234984) (lf 14295916693) (lf 14295916693)) (node (lf 16712130791) (lf 882810541331480612) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822122132367603810436) (lf 1080971123154092056) (lf 891802890870915108) (lf 7822122132367603810436)) (node (lf 66524279021593) (lf 7822122132363240767512) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725987057693) (lf 9150449851752004452406) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 107764957872176) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 1116988373152940067) (lf 9002902914162754109482) (lf 778273)) (node (lf 1026937276495052932) (lf 9298113859841822457880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 1135012667535917120) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 1004413780866187334) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1220741) (lf 3318163) (lf 765688906225369100) (lf 1220741)) (node (lf 57728186064937) (lf 117660831187030) (lf 7748542345840383574084) (lf 57728186064937)) (node (lf 6510223377) (lf 7822203205952626606120) (lf 6510223377) (lf 6510223377)) (node (lf 7852679251) (lf 945860934504169484) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239495) (lf 878294295977984016) (lf 1062930883168043028) (lf 3154239495)) (node (lf 11289668611578869858322) (lf 819734303461523472) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12617996332616565440534) (lf 864786791067549742) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249018101) (lf 1062954526426628132) (lf 17249018101) (lf 17249018101))) (node (node (lf 7896026202252887867526) (lf 107212853329948) (lf 9003074047650059616292) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 7084333434206809341976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 9298140897932261146678) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 134153237332016) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 1080971125167358006) (lf 120952453529648) (lf 1826971)) (node (lf 180326886932550) (lf 6715371533333206204444) (lf 180326886932550) (lf 180326886932550)) (node (lf 7047274537) (lf 117654187327564) (lf 7047274537) (lf 7047274537)) (node (lf 3195187) (lf 945866985240674378) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 1062926485121531916) (lf 13355835527)) (node (lf 7315267627) (lf 1117024662070427760) (lf 7748542346939895201862) (lf 7315267627)) (node (lf 102158438002440724053245970) (lf 864783492532666408) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867123) (lf 105013292957716) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14026940559) (lf 963877532305375248) (lf 936830093333495828) (lf 14026940559)) (node (lf 16443138197) (lf 864770299735310352) (lf 16443138197) (lf 16443138197)) (node (lf 136353804877976) (lf 954858784151945262) (lf 136353804877976) (lf 136353804877976)) (node (lf 16846119099) (lf 1004413778718703654) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 864783498371137576) (lf 936839987327336486) (lf 6107144219)) (node (lf 1581247) (lf 9150404799263056248856) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 8855419042361449857082) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 122608700391480) (lf 3162371) (lf 3162371))) (node (node (lf 6510092321) (lf 1135009371618508858) (lf 936859778536783920) (lf 6510092321)) (node (lf 51132727140427) (lf 9150368772665060474908) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250155) (lf 1080980466318344270) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 1004423677276291154) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92369178460292) (lf 3309941) (lf 8117450174931155845132) (lf 92369178460292)) (node (lf 91277957943849737030778894) (lf 6420169578360718196752) (lf 9002956974950468698186) (lf 91277957943849737030778894)) (node (lf 8929206034056095482002) (lf 954855485617061928) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 990896931314827284) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161240211) (lf 878301993096364056) (lf 7231889378995314442276) (lf 14161240211)) (node (lf 135801968418983) (lf 8855391997673941401616) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 9298239972726016966702) (lf 1810525) (lf 1810525)) (node (lf 17249050861) (lf 882798991828877354) (lf 17249050861) (lf 17249050861))) (node (node (lf 85837127537679366701088780) (lf 1116999921246863400) (lf 1062942977795948586) (lf 85837127537679366701088780)) (node (lf 680003) (lf 9298023787849274884120) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1135012667535769664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 1004413780731969604) (lf 3326229) (lf 3326229))) (node (node (lf 10773348921001831055364) (lf 1080969471201927232) (lf 129749620686896) (lf 10773348921001831055364)) (node (lf 51132458639373) (lf 864776896805077020) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554573168868) (lf 981902372954128470) (lf 138554573168868) (lf 138554573168868)) (node (lf 3260747) (lf 129755190755432) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 1099008064269221996) (lf 155653)) (node (lf 30239724216359) (lf 1135012670153392192) (lf 891820483057057848) (lf 30239724216359)) (node (lf 100344827939109294114897932) (lf 954848888547278876) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194347) (lf 9298239996915272777818) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 3424633) (lf 8707754992490189996044) (lf 10403029131)) (node (lf 855780147877691534) (lf 702640713149677584) (lf 9002956978249003581520) (lf 855780147877691534)) (node (lf 64327135158341) (lf 954855486422417448) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549861) (lf 1062930883168428052) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980732527781374738436) (lf 878307490654584856) (lf 9002776810074652622884) (lf 83418980732527781374738436)) (node (lf 1107989974220062870) (lf 9298140877041540218896) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133398294605) (lf 837769592691966006) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980484317) (lf 945860936517435434) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537361549) (lf 878307492130979886) (lf 801734199140040746) (lf 10537361549)) (node (lf 1613893) (lf 83569326784536) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 8043744292016778559552) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 1004423676336767044) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3424599) (lf 8117306059743079727116) (lf 1597579)) (node (lf 8486322024707295297670) (lf 13087014990) (lf 1062963868517138488) (lf 8486322024707295297670)) (node (lf 7583965263) (lf 9150566931048665137180) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991730552880) (lf 860285394758287372) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 86321394720901) (lf 3441023) (lf 8707601874500905631764) (lf 86321394720901)) (node (lf 3288670225) (lf 783705505100316688) (lf 3288670225) (lf 3288670225)) (node (lf 16443482325) (lf 7822239238048180518958) (lf 16443482325) (lf 16443482325)) (node (lf 16577781975) (lf 1004411579561197604) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 878294296783290396) (lf 7674728330355460833316) (lf 5838675991)) (node (lf 67623924949035) (lf 9150287705672744402968) (lf 67623924949035) (lf 67623924949035)) (node (lf 105181121531399715726983244) (lf 100062001201206) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056431) (lf 111063492804656) (lf 2056431) (lf 2056431))) (node (node (lf 778263) (lf 837769597188259894) (lf 9003001993354556440618) (lf 778263)) (node (lf 5302181895) (lf 9298122867041077215256) (lf 5302181895) (lf 5302181895)) (node (lf 7047274567) (lf 117653516173388) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 990900782491205702) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 8707628891700623392780) (lf 13221601413)) (node (lf 3959808043) (lf 119859854442586) (lf 936856481612562500) (lf 3959808043)) (node (lf 1712272) (lf 9297942731852075089960) (lf 1712272) (lf 1712272)) (node (lf 16577896691) (lf 76972794044428) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 837748699420712976) (lf 1062930883168108564) (lf 11745222795)) (node (lf 16308953267) (lf 837748700628860944) (lf 16308953267) (lf 16308953267)) (node (lf 14430134423) (lf 864786792409727022) (lf 14430134423) (lf 14430134423)) (node (lf 8389615707) (lf 860280998456541222) (lf 8389615707) (lf 8389615707))) (node (node (lf 1261038684137005078) (lf 89620667432988) (lf 8707628905994274553894) (lf 1261038684137005078)) (node (lf 2072763) (lf 783709904489005080) (lf 2072763) (lf 2072763)) (node (lf 1827035) (lf 9298239977124063477814) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 1004410480989077554) (lf 8658034753) (lf 8658034753))) (node (node (lf 8191210140627507527822) (lf 878307492936286266) (lf 909834881834975280) (lf 8191210140627507527822)) (node (lf 58829979623499) (lf 7822176177757792567324) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 1117012562409111628) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 122609103339594) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11342585991) (lf 3285391) (lf 882782497342423052) (lf 11342585991)) (node (lf 7315267621) (lf 6420151563962208682000) (lf 9002947965552190685254) (lf 7315267621)) (node (lf 118211795902611) (lf 864783493874843688) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681428) (lf 122605479067668) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1204243) (lf 1080953530431176720) (lf 1062930883168501780) (lf 1204243)) (node (lf 134152365310100) (lf 963849490866470928) (lf 134152365310100) (lf 134152365310100)) (node (lf 67626206978123) (lf 1135002771931119662) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419804) (lf 105014501376038) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 107213658636328) (lf 936839988938145830) (lf 14698127515)) (node (lf 35737953509409) (lf 8855274908481676066840) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876131) (lf 105558351380544) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 114362027737144) (lf 3244301) (lf 3244301))) (node (node (lf 12953329817) (lf 107215269249088) (lf 990906273405468720) (lf 12953329817)) (node (lf 42336231399437) (lf 819740900531290140) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 136347495694414) (lf 8389533805) (lf 8389533805)) (node (lf 3178821) (lf 1062964968028889170) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 666609714423037964) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 117660831105100) (lf 107759119401016) (lf 88859811084653856798556166)) (node (lf 61028197556295) (lf 1080949679992700956) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 1135043453861691488) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3539321) (lf 8117477196528920117260) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 6715371526736136437776) (lf 1098992666073170000) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 8855401018067335692328) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 860278799299035172) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046451145187332) (lf 954852741401444376) (lf 936838887815643172) (lf 10182981046451145187332)) (node (lf 66524816023607) (lf 9150666003643397701648) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398229021) (lf 864791189114060854) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056863) (lf 105014769811498) (lf 1056863) (lf 1056863))) (node (node (lf 121506572181645) (lf 107214061289518) (lf 93465468141610) (lf 121506572181645)) (node (lf 55531042086981) (lf 83569326800920) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 9298122889031309770816) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 1062957277017636932) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 6272640659568023879692) (lf 1409392645)) (node (lf 57727112241189) (lf 138551552344142) (lf 1062970465587003448) (lf 57727112241189)) (node (lf 62127843434513) (lf 9150666010240467468316) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541484) (lf 882810539720867852) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 85771571798154) (lf 89619861889040) (lf 765693307493105684) (lf 85771571798154)) (node (lf 7583703057) (lf 783705506442493968) (lf 7583703057) (lf 7583703057)) (node (lf 16443416725) (lf 9150404811357684154414) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 945846088077295652) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 878301993364799516) (lf 7748524313849688014884) (lf 12282175639)) (node (lf 11585104751532957843482) (lf 7084306412609045069848) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103053717661) (lf 1080963973643878454) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023647) (lf 115461539381296) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 107214598144054) (lf 936846584397054000) (lf 1319063)) (node (lf 126457193447558) (lf 1080947480969609240) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911047) (lf 138546787237964) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 122608834904134) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3195235) (lf 882782497342357516) (lf 1105927)) (node (lf 837765199679471754) (lf 1135026965952036954) (lf 8707809066472044118084) (lf 837765199679471754)) (node (lf 16107839632) (lf 819747497601056808) (lf 16107839632) (lf 16107839632)) (node (lf 16577880275) (lf 1099000914021089292) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035244966473436872716) (lf 864780748316999696) (lf 882786897804951572) (lf 10035244966473436872716)) (node (lf 133603213598867) (lf 9150422809263519252496) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 95662746730542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 1004400584578973734) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780629) (lf 1134996726765027356) (lf 891803990382477350) (lf 10805780629)) (node (lf 16980123805) (lf 6863008534118911098904) (lf 16980123805) (lf 16980123805)) (node (lf 12987084341976450695200) (lf 8043645209526441345082) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 990896933328093234) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346525) (lf 954870335869190202) (lf 107759119401008) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 9150341751067296202780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 138546787385420) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 945870283775557712) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11342651525) (lf 3457393) (lf 945832893065134092) (lf 11342651525)) (node (lf 1351139264657915916) (lf 684626313297985552) (lf 1098987168515031110) (lf 1351139264657915916)) (node (lf 133605361377491) (lf 92364211847208) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 1004411578487455764) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 1134996725959720976) (lf 747687701855387684) (lf 10134659219)) (node (lf 31339772698647) (lf 1134986279256686608) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825607806998102042) (lf 8043744282121173909550) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675347548) (lf 1099000915765919782) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14698111115) (lf 981891932425502760) (lf 801734195516145706) (lf 14698111115)) (node (lf 11806492703664705503264) (lf 864774696573861912) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1892515) (lf 105559559340096) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 120952655151160) (lf 3490065) (lf 3490065))) (node (node (lf 319523) (lf 981890282822516800) (lf 990907372917112880) (lf 319523)) (node (lf 51132727140421) (lf 837755297698627612) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104396091627) (lf 963886874932985940) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375433) (lf 120959097700444) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 8707529812508821061644) (lf 1335429)) (node (lf 127005338443943) (lf 136352529055820) (lf 936857579513495608) (lf 127005338443943)) (node (lf 100949364644900102929465358) (lf 85768350056476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 1004384090159480844) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 42333143932939) (lf 3391869) (lf 936825695286984716) (lf 42333143932939)) (node (lf 7583703087) (lf 756683907470262288) (lf 1062964968028962898) (lf 7583703087)) (node (lf 14832804051) (lf 1080956277062631464) (lf 14832804051) (lf 14832804051)) (node (lf 8121147447) (lf 105014366699556) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525703317) (lf 981891931351760920) (lf 1062939679261065252) (lf 117108525703317)) (node (lf 35737953443865) (lf 6715317487938654404632) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555767837) (lf 8043645207327418089526) (lf 53332555767837) (lf 53332555767837)) (node (lf 974943) (lf 1099000916034355242) (lf 974943) (lf 974943))) (node (node (lf 270363) (lf 95668451147822) (lf 9002893906963499352106) (lf 270363)) (node (lf 125358554259650) (lf 954846690329395224) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906676933) (lf 9298140903429819285568) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 1098986069003329604) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3244381) (lf 8707610877302113878028) (lf 4630683653)) (node (lf 31339370061861) (lf 1117009268907638868) (lf 7453376426261984362564) (lf 31339370061861)) (node (lf 62128917192781) (lf 7084333443002902364200) (lf 62128917192781) (lf 62128917192781)) (node (lf 140753663525072) (lf 1004411577950584844) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 3154255887) (lf 734172510832263184) (lf 945837291111579668) (lf 3154255887)) (node (lf 91882494649641645491159056) (lf 6863008529720864587792) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1761367) (lf 837765194645454894) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 1004423674189283364) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159239) (lf 878307490923020316) (lf 8707800041680603316260) (lf 12282159239)) (node (lf 16845856939) (lf 9150341748868272947224) (lf 16845856939) (lf 16845856939)) (node (lf 138553297944732) (lf 9298113876334496874550) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445859000902036996286) (lf 12818645040) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 100066497658934) (lf 108856349229104) (lf 1269911)) (node (lf 7047094343) (lf 9298239960631389061144) (lf 7047094343) (lf 7047094343)) (node (lf 15503777959) (lf 1080980466318344268) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 1098987173548294214) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1368199) (lf 3342691) (lf 945832893065068556) (lf 1368199)) (node (lf 8633913991695749628042) (lf 138549404860512) (lf 1098986069003403332) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 7822257249148155150376) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 1004393986301149204) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389090458612408334) (lf 107212048023568) (lf 7748542319452104507412) (lf 10035389090458612408334)) (node (lf 2007219) (lf 7822284257551779889168) (lf 2007219) (lf 2007219)) (node (lf 16711852185) (lf 1080959575597350958) (lf 16711852185) (lf 16711852185)) (node (lf 16846315707) (lf 882796792805621798) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378259) (lf 819747502097350696) (lf 1098969576328527910) (lf 1946378259)) (node (lf 516155) (lf 8043600154838469885976) (lf 516155) (lf 516155)) (node (lf 942181) (lf 9298023806540972556346) (lf 942181) (lf 942181)) (node (lf 17249018049) (lf 1098983324385181746) (lf 17249018049) (lf 17249018049))) (node (node (lf 6509830169) (lf 107214866743354) (lf 936857579513495600) (lf 6509830169)) (node (lf 128656485138570) (lf 783712102304301084) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040943819) (lf 963886874261880910) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 1098992671106433104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92368641507460) (lf 3178869) (lf 1098955282677432332) (lf 92368641507460)) (node (lf 26941189316623) (lf 9150269686876188377104) (lf 9002947967751213940810) (lf 26941189316623)) (node (lf 8043744303020015894674) (lf 92365419806760) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662549) (lf 1004417076045676564) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013723795) (lf 878294296514854936) (lf 8707610890496253411364) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 1116971880478785552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 1116988373153349678) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599021) (lf 105014769418282) (lf 16980599021) (lf 16980599021))) (node (node (lf 51129505521685) (lf 1080956277062393896) (lf 936842186350526506) (lf 51129505521685)) (node (lf 565315) (lf 864774697781821464) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 105559559356480) (lf 1990851) (lf 1990851)) (node (lf 3227925) (lf 891820484734795844) (lf 3227925) (lf 3227925))) (node (node (lf 1400995) (lf 107215269396544) (lf 120953259130928) (lf 1400995)) (node (lf 51132727140365) (lf 7822284264148849655836) (lf 51132727140365) (lf 51132727140365)) (node (lf 131957302051044) (lf 1117009263874277460) (lf 131957302051044) (lf 131957302051044)) (node (lf 3162443) (lf 1062972122370768988) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 738667308461096972) (lf 1335431)) (node (lf 127005875364007) (lf 116561319460942) (lf 936859778536783928) (lf 127005875364007)) (node (lf 53331750412365) (lf 8043744272225569259548) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 860280996711710732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1946263557) (lf 3539325) (lf 1062926485121990668) (lf 1946263557)) (node (lf 35737416622097) (lf 9297915697060171284496) (lf 9003074078436385194076) (lf 35737416622097)) (node (lf 134705007206611) (lf 9298239969427482083368) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 882795693293994020) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 1116982327987077144) (lf 936838887815708708) (lf 1237015)) (node (lf 11511056563710617518104) (lf 7895909108658213191704) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 68725718556749) (lf 9298023804341949300790) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105583) (lf 107758515421232) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 1116988376039227438) (lf 8117477213021594533930) (lf 221207)) (node (lf 1026937276495052932) (lf 8043744270026546003992) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 9150666030031676768320) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 1004417079401119814) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1351813) (lf 3375457) (lf 7231889365801174908940) (lf 1351813)) (node (lf 10920940896786848227366) (lf 1080981569252753494) (lf 8117477227315245695044) (lf 10920940896786848227366)) (node (lf 7583965201) (lf 7895990182247599030312) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 945832893937762316) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 783715955024183312) (lf 1098959680723877908) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 8855256889685120040976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12618104422856248672278) (lf 864786791201767470) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140754200477940) (lf 1062939679261450276) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1253401) (lf 954870333855924252) (lf 765703199339659302) (lf 1253401)) (node (lf 1581243) (lf 783709903146827800) (lf 1581243) (lf 1581243)) (node (lf 794719) (lf 1080963973644025910) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 134148203995184) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 1116999922186387510) (lf 6979780656) (lf 1237135)) (node (lf 180326886932548) (lf 6862945485923151052828) (lf 180326886932548) (lf 180326886932548)) (node (lf 8121098345) (lf 1080981565829988428) (lf 8121098345) (lf 8121098345)) (node (lf 3309875) (lf 945866978798223434) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3260777) (lf 1098955282677366796) (lf 11208417415)) (node (lf 2885984269) (lf 1135039060579942512) (lf 9002920943954426413126) (lf 2885984269)) (node (lf 102158438020455122562727954) (lf 864783492666884136) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867109) (lf 122605479002132) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10805715085) (lf 981874338628845584) (lf 8707800032884510294036) (lf 10805715085)) (node (lf 1351829) (lf 8855301925681393827856) (lf 1351829) (lf 1351829)) (node (lf 16644751512) (lf 981880382318821422) (lf 16644751512) (lf 16644751512)) (node (lf 9298289549712696230074) (lf 936853736994242598) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 864783491928686632) (lf 91266444886054) (lf 6107389979)) (node (lf 1564859) (lf 7084387477402337886232) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 1080966172667281466) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 108864469516344) (lf 3195139) (lf 3195139))) (node (node (lf 10805813401) (lf 1135014320964337722) (lf 990902974870536240) (lf 10805813401)) (node (lf 59928820162635) (lf 7084369465202851627036) (lf 59928820162635) (lf 59928820162635)) (node (lf 15772246187) (lf 117654187327566) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 115461539561554) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2885787659) (lf 3342709) (lf 882782499758440460) (lf 2885787659)) (node (lf 96218744414351) (lf 6715317483540607893520) (lf 8707854105766852788298) (lf 96218744414351)) (node (lf 1744981) (lf 92365419823144) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 990873288258060308) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161436819) (lf 837759151089598488) (lf 7305676355290286866468) (lf 14161436819)) (node (lf 135801968320663) (lf 9150539902853831098384) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555817045) (lf 9298276001523035996206) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050845) (lf 1004410480452206634) (lf 17249050845) (lf 17249050845))) (node (node (lf 10478164982626875818004) (lf 1135014319756378152) (lf 1098971775351783466) (lf 10478164982626875818004)) (node (lf 1614019) (lf 83568118824984) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 954868680561950784) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 1004417079266902084) (lf 3375385) (lf 3375385))) (node (node (lf 11342749829) (lf 1080971125838446656) (lf 134148204068912) (lf 11342749829)) (node (lf 59928551661581) (lf 8855301932278463594524) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 9298140915524447191126) (lf 1957999) (lf 1957999)) (node (lf 3375437) (lf 129749620686943) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3408207) (lf 1099008059235991647) (lf 286725)) (node (lf 56628540203047) (lf 1135014321366990912) (lf 909834881834975288) (lf 56628540203047)) (node (lf 44535523139655) (lf 963856087936237596) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 9298276025712291807322) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 3449251) (lf 9002902897670079692812) (lf 11476770955)) (node (lf 1071961176664260774) (lf 8855139796094808195088) (lf 990906274210873424) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 8855392010868080934952) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 1062972117538930708) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981046451145187346) (lf 89620398833688) (lf 90163711967268) (lf 10182981046451145187346)) (node (lf 9076653868811560468630) (lf 1080943082923098128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 8855274924974350483510) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131228) (lf 1004418177033715754) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832345243) (lf 95668450983982) (lf 882798990016839722) (lf 14832345243)) (node (lf 5704884293) (lf 1116976278525280280) (lf 5704884293) (lf 5704884293)) (node (lf 7852630117) (lf 963875879816708160) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 107764958167108) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3473751) (lf 738667311682322444) (lf 1597587)) (node (lf 1384489) (lf 131952334995534) (lf 115455700910136) (lf 1384489)) (node (lf 5436465169) (lf 9298140883638609985564) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107217) (lf 1004400582834143244) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 702640716170477700) (lf 3473791) (lf 747678905225494548) (lf 702640716170477700)) (node (lf 7583703081) (lf 783705505234534416) (lf 7583703081) (lf 7583703081)) (node (lf 14832803989) (lf 8043600166933097791534) (lf 14832803989) (lf 14832803989)) (node (lf 16577781943) (lf 909832139095752740) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 783715955829489692) (lf 882795693897973796) (lf 5838921751)) (node (lf 11584834533905444192282) (lf 9297861658262689251352) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139103053766869) (lf 1080963973643862070) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056415) (lf 122609103093808) (lf 2056415) (lf 2056415))) (node (node (lf 516111) (lf 878304194132918326) (lf 1062942977796407338) (lf 516111)) (node (lf 127008023044231) (lf 981868288093667352) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 119852807864396) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 990900776048754758) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 9002776796880513089548) (lf 11074183301)) (node (lf 102816082649227) (lf 1080983770423492698) (lf 8707800059272789360708) (lf 102816082649227)) (node (lf 16107839632) (lf 7084369471799921393704) (lf 16107839632) (lf 16107839632)) (node (lf 16846332147) (lf 122604942589964) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 837759150552727568) (lf 1098959680723943444) (lf 11745222791)) (node (lf 12550824083) (lf 837748700763078672) (lf 12550824083) (lf 12550824083)) (node (lf 16577650887) (lf 8855301942174068244526) (lf 16577650887) (lf 16577650887)) (node (lf 8389615675) (lf 765703202493775910) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261038684137005076) (lf 107212853477404) (lf 801731996492890150) (lf 1261038684137005076)) (node (lf 16980074653) (lf 8855220865286147522584) (lf 16980074653) (lf 16980074653)) (node (lf 1827031) (lf 9298276005921082507318) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 1004411580500721714) (lf 8657969249) (lf 8657969249))) (node (node (lf 1318945) (lf 102265520750650) (lf 936856480001851440) (lf 1318945)) (node (lf 58829979639883) (lf 8043537106642709839900) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 1135026961187029068) (lf 7315742795) (lf 7315742795)) (node (lf 3522871) (lf 1062960575552520266) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11342651527) (lf 3375473) (lf 891789696731381772) (lf 11342651527)) (node (lf 7315267597) (lf 6715299469142098378768) (lf 8707854103567829532742) (lf 7315267597)) (node (lf 133605361361107) (lf 8855301938875533361192) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724918087124272316500) (lf 882810540257738772) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422724115) (lf 1080971122617221136) (lf 1098959680724336660) (lf 3422724115)) (node (lf 1499191) (lf 79171280273424) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 954858784957300782) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227619436) (lf 122606687420454) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12550627475) (lf 954855490918711336) (lf 9002947947960004640806) (lf 12550627475)) (node (lf 70922862534705) (lf 9150422813661565763608) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925351) (lf 954868679756578880) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 115461539381304) (lf 3375377) (lf 3375377))) (node (node (lf 12953329809) (lf 954870336271843392) (lf 114356189265968) (lf 12953329809)) (node (lf 59929625469003) (lf 8855256896282189807644) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194637) (lf 138546787385422) (lf 7584194637) (lf 7584194637)) (node (lf 3260741) (lf 1062972121699680338) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 7231790286609372577804) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 119859854393420) (lf 1062957271447273528) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 1116978477548535836) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080995317913796782) (lf 9298276037806919712880) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13624500363) (lf 3187075) (lf 8707773006888699510796) (lf 13624500363)) (node (lf 3288719401) (lf 6862945479326081286160) (lf 9003074071839315427408) (lf 3288719401)) (node (lf 64327672045589) (lf 9150548923247225389096) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147507) (lf 1004393987374891044) (lf 8121147507) (lf 8121147507))) (node (node (lf 117108525670547) (lf 954870333587488792) (lf 945846087204601892) (lf 117108525670547)) (node (lf 31339772715033) (lf 9298239956233342550032) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 864791189248278582) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 122606955855914) (lf 1007735) (lf 1007735))) (node (node (lf 14832345237) (lf 954870335063883822) (lf 1062942977796014122) (lf 14832345237)) (node (lf 46734412128261) (lf 1080947480969461784) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 981890278326222912) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 1062957271447494724) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 747674507178983436) (lf 2483134469)) (node (lf 31339370061863) (lf 981901280086278228) (lf 129749620686904) (lf 31339370061863)) (node (lf 6510223437) (lf 9298275991627431346204) (lf 6510223437) (lf 6510223437)) (node (lf 132507124990160) (lf 882782499154460684) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 85771370446980) (lf 107214597963811) (lf 81367618945044) (lf 85771370446980)) (node (lf 35737416572945) (lf 8855220860888101011472) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510330671253) (lf 9297978763947629002798) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393785) (lf 1004418176631062564) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429659287) (lf 837759151358033948) (lf 8707755005684329529380) (lf 14429659287)) (node (lf 12550824107) (lf 756688305382555672) (lf 12550824107) (lf 12550824107)) (node (lf 138553297944788) (lf 1116992771199713334) (lf 138553297944788) (lf 138553297944788)) (node (lf 2023615) (lf 122609640030256) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 107214598160438) (lf 97863514603568) (lf 1319055)) (node (lf 1035945575395639430) (lf 1116976278525444120) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 963886874261880908) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 1062958376529264710) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 891789696731316236) (lf 4765048839)) (node (lf 1053944579064422562) (lf 131952334995552) (lf 8707854102468317904964) (lf 1053944579064422562)) (node (lf 1728595) (lf 8855256902879259574312) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 860277698713649172) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389081661512728588) (lf 878307490117713936) (lf 8707745989688981749780) (lf 10035389081661512728588)) (node (lf 8929061901273685835922) (lf 9297996761853464100880) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711868629) (lf 954858784151928878) (lf 16711868629) (lf 16711868629)) (node (lf 16980599003) (lf 105014500982822) (lf 16980599003) (lf 16980599003))) (node (node (lf 1253525) (lf 1135014318951071772) (lf 936839987327270950) (lf 1253525)) (node (lf 2072733) (lf 7084369463003828371480) (lf 2072733) (lf 2072733)) (node (lf 106390194929471084095471648) (lf 864793389479493690) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050865) (lf 1004423675128807474) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830173) (lf 963877535123947578) (lf 1062957271447273520) (lf 6509830173)) (node (lf 99740291233316286277107722) (lf 6715398554930970476572) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846266603) (lf 1117024657037197388) (lf 16846266603) (lf 16846266603)) (node (lf 3440955) (lf 1004418179583852624) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11342651537) (lf 3482023) (lf 990868890009927692) (lf 11342651537)) (node (lf 1351139265060569100) (lf 7822104113566684741648) (lf 8117504252211544850506) (lf 1351139265060569100)) (node (lf 120410953375891) (lf 954855485617045544) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641320661) (lf 909832138022010900) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403094675) (lf 1135014318145765392) (lf 7231871364596804927524) (lf 10403094675)) (node (lf 30239992635415) (lf 963849490866487312) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 981880382721572910) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025498824900700) (lf 105014769352746) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14698373275) (lf 92369916264488) (lf 93462246850602) (lf 14698373275)) (node (lf 96718788228421268019740704) (lf 7822284261949826400280) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990891) (lf 1080969471202000960) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 12818645048) (lf 3522833) (lf 3522833))) (node (node (lf 417827) (lf 981891934036115520) (lf 115455700910128) (lf 417827)) (node (lf 59928820162629) (lf 9150422815860589019164) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 981901273442500692) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424585) (lf 120953259155548) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597573) (lf 3227987) (lf 6125057699778824273932) (lf 1597573)) (node (lf 100616656707719) (lf 138546787221539) (lf 945864778902454328) (lf 100616656707719)) (node (lf 100949364644900102929432590) (lf 1080949679992717340) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695729) (lf 860277698176778252) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946296333) (lf 3416479) (lf 8707800028486463782924) (lf 1946296333)) (node (lf 35737416622121) (lf 756683908678221840) (lf 1098993765584797778) (lf 35737416622121)) (node (lf 14295916741) (lf 1116985074618466344) (lf 14295916741) (lf 14295916741)) (node (lf 7986667575) (lf 860285396368900132) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295441557) (lf 107212585041944) (lf 1098968476816900132) (lf 14295441557)) (node (lf 66524816023593) (lf 7084252369413516525592) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057741) (lf 864791190456238134) (lf 68725987057741) (lf 68725987057741)) (node (lf 115457138689183988937637950) (lf 105015306240048) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 107214061436974) (lf 7674737340853250474026) (lf 270359)) (node (lf 116561454579844) (lf 8855392002071987912728) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906676901) (lf 1080969471202164800) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 1099000917779185732) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3277149) (lf 765688905688498188) (lf 4630814725)) (node (lf 57727649128485) (lf 1135023667417153620) (lf 9002902928456405270596) (lf 57727649128485)) (node (lf 53331750395921) (lf 783718699239850024) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 1004413776973873164) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 878287698908119056) (lf 990873288056373268) (lf 5301739535)) (node (lf 1466419) (lf 7084369458605781860368) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 8855274920576303972398) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259417144) (lf 105014367158308) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642887) (lf 89620667269148) (lf 8707854084876131860516) (lf 14429642887)) (node (lf 16845856923) (lf 6715398552731947221016) (lf 16845856923) (lf 16845856923)) (node (lf 1135028616763703452) (lf 8855401025763917086774) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105473) (lf 129755190755376) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 107214598307894) (lf 114354578456624) (lf 1269903)) (node (lf 7047094341) (lf 9298275989428408090648) (lf 7047094341) (lf 7047094341)) (node (lf 1108016365720617126) (lf 1135023662652096588) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211569) (lf 1099000917913403462) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3424615) (lf 990868890009862156) (lf 1630343)) (node (lf 3288686629) (lf 138551552344160) (lf 9003074065242245660740) (lf 3288686629)) (node (lf 102158438020456222141603906) (lf 837761896110571560) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 860280997248581652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090458612408332) (lf 954870333050617872) (lf 8117477200926966628372) (lf 10035389090458612408332)) (node (lf 12013838485) (lf 7896071233846752313360) (lf 12013838485) (lf 12013838485)) (node (lf 16644751572) (lf 1116988373153185838) (lf 16644751572) (lf 16644751572)) (node (lf 16846250203) (lf 1004410480183771174) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378251) (lf 878301994170105896) (lf 882796790993584166) (lf 1946378251)) (node (lf 516151) (lf 819738701508034584) (lf 516151) (lf 516151)) (node (lf 942183) (lf 102261024456762) (lf 942183) (lf 942183)) (node (lf 17248952513) (lf 107764957872184) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346513) (lf 1080971125435793466) (lf 990900775847247920) (lf 4362346513)) (node (lf 1053962173196812426) (lf 783712103512260636) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 981901273039798350) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 990907379560972370) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92369178378372) (lf 3195253) (lf 7453367388276404027404) (lf 92369178378372)) (node (lf 91277957943850287122169870) (lf 9297843639466133225488) (lf 8117513259410799607882) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 1080956277062467624) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028069) (lf 945860935041040404) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 783715955561054232) (lf 765702099828031524) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 1134986279256702992) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029609626) (lf 1135002771931267118) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599005) (lf 93464864161834) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237020685) (lf 1080971124227833896) (lf 990885382684278826) (lf 51129237020685)) (node (lf 581699) (lf 8855301930079440338968) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1080969471202017344) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 1004411581708681284) (lf 3277077) (lf 3277077))) (node (node (lf 1466531) (lf 1080969471201902627) (lf 1062970465587003440) (lf 1466531)) (node (lf 59928820162573) (lf 7896071240443822080028) (lf 59928820162573) (lf 59928820162573)) (node (lf 138554573168874) (lf 9150666041026793046100) (lf 138554573168874) (lf 138554573168874)) (node (lf 3195211) (lf 1098999268176199772) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 7231862344203410636812) (lf 1597575)) (node (lf 6715398561535624495238) (lf 117660831105102) (lf 111057654333496) (lf 6715398561535624495238)) (node (lf 62127843434573) (lf 963856088607408156) (lf 62127843434573) (lf 62127843434573)) (node (lf 111225898279995991999184976) (lf 765688908842614796) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5167620109) (lf 3359103) (lf 1098955282677825548) (lf 5167620109)) (node (lf 62126769446959) (lf 6715398548333900709904) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330785941) (lf 9298275998224501112872) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 1004410480049553444) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910035) (lf 1116999920173121560) (lf 90166933258276) (lf 1677910035)) (node (lf 11511308765289750265880) (lf 8043483061248158040088) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 51132995575837) (lf 100060793241654) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105567) (lf 122608700391472) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 1116988373153112110) (lf 936842187961401386) (lf 221199)) (node (lf 1630279) (lf 963853889584152600) (lf 1630279) (lf 1630279)) (node (lf 1099008066820014244) (lf 9298239982621621616704) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309861) (lf 945864786217418822) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1613957) (lf 3408225) (lf 7305676342096147333132) (lf 1613957)) (node (lf 11342766245) (lf 1080981571400237142) (lf 8707773037675025088580) (lf 11342766245)) (node (lf 62128917192721) (lf 783718700582027304) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896979) (lf 1004418175020449804) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956875) (lf 878297594512916496) (lf 882786895388934164) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 9150404794865009737744) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12618104422856248573974) (lf 7822284274044454305838) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 1098983323445657636) (lf 2056315) (lf 2056315))) (node (node (lf 31338296188949) (lf 963877533110681628) (lf 6567806593440074252326) (lf 31338296188949)) (node (lf 12953542813) (lf 783709903281045528) (lf 12953542813) (lf 12953542813)) (node (lf 778331) (lf 1116992771199860790) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 105015306289202) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826967) (lf 1135007172595253302) (lf 129749620293680) (lf 1826967)) (node (lf 1663051) (lf 7084306414808068325404) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 1135024762163740748) (lf 7584161833) (lf 7584161833)) (node (lf 3326259) (lf 1004418179181199434) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 7231925394598193938444) (lf 13355901063)) (node (lf 7315218469) (lf 1135043458626453624) (lf 7748569368537659473990) (lf 7315218469)) (node (lf 102158438020456222074355730) (lf 7822284270745919422504) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 860285395295158292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14026940557) (lf 981891930814890000) (lf 9002947938064399990804) (lf 14026940557)) (node (lf 2007205) (lf 9150449830861283524624) (lf 2007205) (lf 2007205)) (node (lf 16644735128) (lf 95663954706478) (lf 16644735128) (lf 16644735128)) (node (lf 2072701) (lf 1004417077253636134) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 878307491728326696) (lf 1062940778772758566) (lf 10537361555)) (node (lf 1564855) (lf 7822257240352062128152) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1116994970223116346) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 122608834625592) (lf 3219847) (lf 3219847))) (node (node (lf 10805813393) (lf 105564055633984) (lf 111057654333488) (lf 10805813393)) (node (lf 44535388921869) (lf 819740899189112860) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 1080981565829988430) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506497) (lf 115455701016658) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033271307) (lf 3252619) (lf 8707745985290935238668) (lf 5033271307)) (node (lf 131403384971431) (lf 7084252365015470014480) (lf 9003002010946742485066) (lf 131403384971431)) (node (lf 51132995625029) (lf 1080956277062484008) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114405) (lf 1004423673115541524) (lf 16712114405) (lf 16712114405))) (node (node (lf 7748434236364146507923) (lf 878304192119652376) (lf 7674611236765148987428) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 9298113855443775946768) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555817037) (lf 7084387493895012302902) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104664527069) (lf 1004411579963850794) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164982626875817996) (lf 878301994572759086) (lf 801734195918815274) (lf 10478164982626875817996)) (node (lf 1630403) (lf 954846689524023320) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 8855392024062220468288) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 945863680263340100) (lf 3408153) (lf 3408153))) (node (node (lf 15369314469) (lf 1116998271643877440) (lf 1099008059235991600) (lf 15369314469)) (node (lf 59929625468941) (lf 9150449837458353291292) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211023) (lf 1080981565830070358) (lf 7584211023) (lf 7584211023)) (node (lf 3391821) (lf 129757338239080) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p35714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7419d422383e6088a112c1f30449094e0fa8252a56b022c95a447b870611ea23ac38308e9087e0f9821e899b151c26642ff86be0bfa181c35f06050b3e0fb82ce84ab07d412a43af86fe0eba1d6c37f07590ea61bf83a887570dfc1d543d587020f521ebc38107ad11e61c1847889f3151427c44f58a8a13d2279c54509e513de2a284f6a6f70dfc9d653378b2e4cda239c38308e54d8e0fa93628af315e49bd47f586be1fd21cdc04907354eee3048632a6830af49a0810aa773050c9dbc8410f03221c3c04289843e088c2d782888f2b1e540d447a9910e1ea2414c84710511f0e44387c2a76b182431653b38ef221ea9d8c5b30d790e762ca839ca75f17b42f7857a8c6b05b431a42838e6a0a0c0e253ad80c216d41d753ab818e031401453a9802e158c05853a78ad6007c11053a586be1a7c0968302a74714f43a5854ca7430a941538adca7331d2c28a810327121b349cc4477870611da9cfc51526fd4e761b080c325c94e6e0f8803d26e215740585399839a05640be524b89221224925539582da02fc0e248238e8615049ca8451105620b44508897107a208c2a6819709794e5e3a185152712073c424817d0f231f8c3c8537f83b64dfa9cac15d0d92114427445518a7a15429c9c54709ad4e4630386050af54e3e1af812d05fd4e360af8028a7172104442c88711094e2629e81cf0a2a1532595d38927162cb41868b2aa7170c641898c46a7130c6c1888317169d4e1e9c388f50632257a9c3c31b062e2412848c3e307fa42429a9c59d26a5438e8719251090e4a4a9bcc71b0e461c1a23bc65508ed4dde9bc9376a70b3a2c7f584871f2d47ce8e890bd090e47ca23bc0fd08ed4e0e9c18c2b0a22303a9c1c5150a3e372a98dc74f26364dbc2bd538192f6280c18a891ea6ff14f43a5854d26fb4c84960537b8ad6007c1115379a6f20c541858c50a6f331a41878d1aa6ef2d6c59a830916f14dd600b801f00e14dce9b7937180aa088a239c5450a8e11ca9b7c5b30b5e1cd215ec1ef05794db61c180f308ed4c6e3a7931aa6d70e0c23b536992ca242c18a89e4a6cf00ec0a78076a6cb0c14096813500ed4d8e2ee808f04a50a2e1b0828aa6c31834305857aa11b2c9404b8a74a0f742349b0907b07c6426a9b0d08d26c20f8483f536187ce4236847908d07f241da6e8cdc31ba214046e4535f87d20f94927535d80624d6e2c483908fd320ec3f4477990761de29acc31b0ccd4d5e1ba83fb02ee4bdc98b93558fd61dee3ea877aa6a7012c05853518ace15a436e534f8abe158436e52c58b6a4b129a6c60106b20a8405a8276a6971cec36285e30a161bac3118895112e21a29a4c0c301c50db639e835303b60db29a3c6010bca188a9a2c73f06d54d0e29e8747087e153a9a0c7b90ee14cfe100874d0e694cf61bf8547075d1ee644787b8a67717942f38dcca67303f423d42f386ae0bca98fc353263d4cde02180b0a66b02241e947ad8a8e04dc014815f03891e2e45087ac8d9b20fc365c8970f15080636686cb0af502c60f88200815b02b400880b0844307cc110533381120f52962c1f325894cc68f483e323b50dc61ad875506e142268449247265648e2844d08907ca0f8c84b5089a4e60ff4844532f86b60dc2996c15b09d54cae1f583e320f14ca6300829b0c494c9e04483d6a64b1b4c23384f4a64714f40ed931f0a9e4c863ef8845908e211298fc1db06dd4c7602080ed00514c6e3028734a63315141ae86db0e694c5e24880e702154c5618a830f1a194c4e2c281faa62302342b6856b0ace0954987c16700514c363048630a6171b4439a5309904222843be53078e0a17da982c5630aba0eb2981c6e3091e19a2980c17302154bfe09e8108a5fb014c028800f25f24bee19981c490c321fc43052f98312037405347f58d5204e418143998fea223c3f2414d804a00441cc4149829a05240e252f78b1a00d42488390a5eb1224074810aa5e7073c0d4854d0f26228441e52f182164bbe3ce877790ca1dda976c1250d264bae0a286b725d31e14423888aa5cf06bc0d6828b0e560c12972c60905154b761ab81230d2a0bd435b87c11142220231ac6cf09e901ee04380a680f301ec007807881df0e04077462f8c5e1c7431a40ef8bba023c1ea4007800e001496e40ed81de03b40e252e38b2a44e2970c7b9111e21d296fc36105114b7631e82bca5b704ac0e252d9911e1fd296bc78d100321bc400439b86fa0e6a42dc3e72395206609781c48ec31d8440c475f8ebe216a96ac37d09560e5a969c37d0b3a0e623d2c7a511221eea258c8910f490e6e2cc84b107350a161b08284a5a30df41cd47a3911e1e8a967c37d07314b36421876b90de1daa2fdc1df014a064a09bc133026e00a22fbc5fb0abe17da965c135026200a2095c12b025200a2964c6cf02ca13d2963c0b5053a0352962c0610445069e0d3819f0d8e0cb437592c38f96228444952c186a60db295fc06500d600a295ec09701994aee95c903704d245ea95cc26504c6095c82252b7a036445413090f6a56b07cc13e824ca56744ec88b826720554ac6134826520b94abe30e8619245d4ab6956922107fa481a956c3eb07ca483a955c5810d621982953d2a7255310c421c84251b514a9e9528dc908762ba2952c42f0866106c57852a38e421c7c950c05900ba071294fc1db06d5) (ReplayFast.packedGroup 6 0x50bca45c821107a1542a44c15f02c24afaa43c0a3290b02943d6548382be05840145481899a125426f547f82460512a3ec82d100d4ede2a88147a76e051aa3dc73f27fd51e682b904d07c24142a3bc6a10e6951d61e094738c061052327c64f0e6951c63af879aa8df51bc1fd83e9238951be8e583e523b951b639f92c0a8d71fbc1dd54698ed6210c2a55467816a0a7406954658ec6518e41e854aa8c3146c39e854ea8bf0564363832ca8bb174c127545b8b324b42a2cc2632081515e0ed874b0aa120662a38818a8ab1cfca2854538eae18caa28d2c10dd621e43ec544f83ae0aa404d93fea89b1fc4421544b848a0cb2a24c825097d511e2a893b7028951163a393c526854d3604b934ca88701141cb54278e92509aa20c2850516182c129543f82b205fc365883f0a9550f63d087eaa69b0ab405a824501a64d343c58766a8770e1c1e09238a8731b241e084eaa86f0dac9eed3dd028950d605e8416a7f3146c9fc54338db613e29fcc1cf087e0ab404b934327f2210c0cf876b01a550c627c84f708c214e2a17c3a10d2e049c25f542d825a0c0aa15d0232082095c8295429853a02d49ffd2c127fe034aa13d40927c2188aa12c5e30e76148c0ad86c507821baca0784ea913b1bac3c8c7911139508e0ae94218d920cb2a0fc12d0609507602a8220a8371cf428b85e928334f142a75417a7fe4b02a0ac16509ed504e2ff8414a8231b14275540f8fe6226a9fcc1cf27f150360ee81150325502e0ec85ff27bf4f7c31153d78d8e4b9c300824510ce1e2c3e593d704ed069e36386eb034e224c3c582768f0f1e1c4195409839a5002a03d3fb280b1f7ca01c8450aa150063a492c0a7ff1db43ef53fd81864b7a9fdc74b25814fe69a193f78d9a05fa9fac0c3279d4fce3a592c12642153a9f8c86d0c494fbe0ac817ea7db00e49f5c089015d4fa61f7904ca7cf05fc9f2c6cd0a9d4f8e38492c0a7c31f84439477f8d961dfa9efd3d10aa14f763c287dea7b70f041d09258a7b30e841dd53d7833e0cb29eac5f927694f4e9b98074a7a32114438535ba6b603529e7c60925bd09e63018278a79b030c03a53cb8bf218b23c6c0d70ed61e329e4c7610fcd4f1e36284e8a78b1bac9e1c879107d4e863ef9395908a4e8a9c3c85110794e063b1883ca6ef0784997537380a2014c0e24793801a1e4a9b2c1e5265d4d7e0d48854a6bb034c311935b8ede21ca9abc01900e14d1e362888ea68b146c9df532d890a42c2995d05923f609848bc532390da188a98dc609050d1f4e3e98848a62f21e4377531383e64c6a141c36105054bce29e92f2a5fb006497e428983e60a22411c69310454c0e1af9364a5f307cc9b9454d8e861532973c73b268d161e2c39302a5bb0d4c99152c786264b7295ec1cb25794a7e15193a0915715149ca48a987d64d7a453c3fd26b922969c3938091472cac9bb48a186a64d1244bc37526b5225601a935691231d5c318488f8a7e4cb2443c1b125cd21fe0f5931290df0f74995484780724be241dc035262d0aee0f782ba86df0d4c1b7427786b209da418c1d7258d153e29e854e85eb0d5c17a420f83da083a105c1ed041508360f6820c841307b4104427986b209e21e6c37907990bde1ab82f686530d54194427b86b209ea0fdc1eb03f50afe0f782be8fc70d4c94f436b86a60daa1b4c35306d10e461ba839088b70dec22d445786f6115a22fc37b08bd11661bd845889d714fc27544158a8610523f0c7e30fc11f4e3f187d28f8f1f8c3e347878fc61e1a3b7c7e30edd06a642381a88f1f211c3c74803908e200a406c84710191fce42388308edb211c3b647d5908e1fca3c2c8470f091e863ea87a08f7f1f543df400d9076003241cc83b1071204e41d8812903720ec40d486d90de21b2405c86f10151fc643787f08f6721bc3d945ab910e16aa40fc887103d209644388248fdf221c3f74879912e2252416c89710591ffe44b87fe8f9b225c3e647ab912e1eaa428c8a110a11d8e450876290572284415482191422082402c8a110091f2e45087ca8f8322843e0486590ca21e241bc865106d20d643f88348ff321fc3fc476590fe1d92408c89110211f2644887c88f6f22443db484b911e212a3adc88f0eb5205644788148e2f229c38b489f91561c5a42bc8a30e2d2156454871690a7229438b4851913e1c5a2d5c8570b55156e428855a909f213c2ad484d909a156a425c84b0ab51e5e42a855a8f27214c2ad41a98f2e06a23b1c793035100363b1800c8ebb1d74006475b8eb600329e0c049095e4b42193c355064d0cae1aa832a865b0d5419644ed8a7e13b2274c53f09d112e62a084b8897b150425e44bb8a8212ea25fc541097d104e2a18412882f150c20b43cf86f20f3a1e5c379079511761bd845ca77f14f42a645498a7a15222a5c53d0a950e761be839c8c6b151431a53a383b64e8a9cdc23f27354dc60f99370a68707649a1531f8e964c7a9dec1e726914cd61c09334a673195499c532787024c9a97bc37525ed4c1602b9304a6670e0499953258a8a4c92972c36125c94eb602292cea5c7167497152c98a564b2296ac04925a90a1e1b08286851b0d84146424d83ea0932128c1f504a1093e0fa824e89e31514278439786fa0e5a1cac37d07290f4e1c083d287a30e041e8430186be0c02182c35f06090c1e1af83068677)) (q (ReplayFast.packedGroup 6 0x13049b655438b3212a41ca55418cce54fe432879caa7b3ba41348e18aa7700fc967553986be0d8410fc055043d54de1aa86c710a154b63e087d688e315a41d68470aa5707d40f9828688e311c426655298eae4d92329c7530c59193e329864eaa3b1b1c37555118b324eb2a85c6730d064d82a82c6930d65540e300843d05421892a7ec5d30be151ce05e9472a9b71d842ad54bf8e361cac31654b98d26049425f54b1908a1fcc2a7819509d5523e0ec80b7297e1542413c0b7104e2084405883d082e1c2c69d53f78e7a52e2060c0bf018200a298ec16102be055e03480630051025604a815702fd49be0ac8d638d8e0caa6afc73d0a02153a6adc4ff078210749374d4783b210aca474d3b83b210ec2a842f58d2e049c17a4d0b83ce0dc2684c24528bd0bde0f380c305ee5412681c51b02fd30be092869309793096291889c982f0cf41294c158a3622725f7d3c30ddd2fa62808dc497cb1f4c9df42f786920bda3e3d5350f8e212217bc1e7018654440438b2704fe07d417b94d3265e1c6c19e82530ae200e45f1d2cb00520b0c1814b27867a510217bc2f72a22021c061833d2882094c2b38223001e02ba3e7c08703ea4c7217bc1e7265e1c64061871d0516084ca888039067a0d6c38f808704a615c40fa92bf01ee54ac06f94a5273601bc2e9820306921d5c3aa873701260d2c3e782f729c2540a3e7c06f04862c9c6128c2f0d8e2f8c0ac945f0f9e1f443e587810f1e224c5f786eb02fe17940e48bac97c72f945908c29182a0c4c2f2842524492c9e5938be30872108c60b4be3839e2da45f1851b277e20f43e5945f0872356a5f1c4391c092da60e7815b0a062d869fb93be964f2c9c0ea8c2b0aa220f441f87cb0d9621e45b08b691a7634146854b698a36517c0bf815b1a052d865f48be329ee2f9a593cb2716c22c8c2de85e525152d860e7851b28c220f441f87cb0d96517c0bf815b16c12c9e5d58b2716d234160e794da985f382c5d8952d1a8130ae189951c984b35745b1952d1a092fbe27d850f17de2e9c69c81c9062651fa5f7d36300d601940fa952b09ee0e0c07b808d257d0bde12182f71abe38247068c2b0d8e517c2f287cb1126542a17bc2f716ce2c945d98bb70d8e073c28d952885ef4d8c0358065048607d40ea82f7185e351c6b18a5f024605642a88841107a1e043e58141065a040ca7e8df92a5652c4234824b257d0bde0ea82f717de30b436385e50aa2506441e84fb0a021f2c612832d02a613da17bc1d50a365184420883d107e1e043e187cb10f2517c6b08d090bca549c091814128321964080870f05ca0adc17b55358626048c34a82f4aa6754cc1348267222554ce82c8265204d54c6a98904b04ca4072a98c26904ce441aa97d07304c644828fdd13923f6098c84e533ba676382c2f48dc8aa5b16f496344e98d8a13a2a95d36303ea13e4046816904a615c40144c9f8b7a327aa94c5e52831549e2f286eeaa4b04e426655238d8a5062a90c1d50289547e34986b4aa3b048ca84551ba0f622a491e83fd24f903de07d80f703895466363941aaa2f118426e4c278a2e146427f8c26aa2b00fc03b542182b65082a89c267226d52c69b182530042023445594b109f154469de950f0eae110aa87c1e7265d5436008801900ed54263a1944783aa511aa81d5030696383419e8d5f0d8e0d2461581590486021c19695090f96382444985e50e76542ea6386eaaa131d5c19e82530ba64ed2a81d5031612541e0f380c32a0b4b7c38e932eaa070d2406480acaa035404584841d15e9540621b84211bc953fe1ae8163038953f636486c71c0d53ee38c8632a9f32b7c2158d78a9ef1d1c2f286c50a021baaa6fd4df1c1153d6a7a8e09161a10ac6f454f5a9ea10fc2168de4a9eb2c242148af4a9e7097474a54af824e52baa11c245284553c619694f125814fee12286c902ba4fec19694f18f9a1f62a77c08729db174c12854eb84a2022c04380e2a9d336642118d78a9cf33d42118ce2a9cb076c9fd54e38d9205743e5832ca9c310e4a6fcdcf083a37a2a6ec2a5012e406aa6dc1590d92140ca54c32d295205fa991c5230bc61cec0e7843528c24c8ca0c54d78132072c21b94d6a9b302dc0e5842b29af5184a6ad2cd01a5534e063821b0515534601c80a68f1b072c3c68178a70314f409293810aa1533e14281bd060d53362ed8252a997073c21a9460a9931b1437554c7a98e30ac2918dcaa98f146c28b8c0ea98b00ec03954c382620bfaa60c285048e4b2a165c2cb275552fe20a94bd9016210a087c15f021e064aa5dc51303aa52e69df93c30dd152de05b80b519c5069e12281a6a8331cf4a0c54b5a7560a2aa59c383070213caa58c461027552be34b82f28eff1dfc0bc535d8e76072c2f2809726b95126a248808a95b05a40e254a5a65e1c6c38e94a4a9571e440bf54a98f1e1f4244ec1590d8e22740bf54458bca0ab421f873d26865114991c8430e224c8a898d09304c644c2a53c3550f961d8c195811d056e0c0a274c15b09d121363af884ca943084414382850e565282a52c21129470a2ca50c1bd06094f769ee836ea93f01141ce549da6e601c2a4dd3c3277d526601f8396828f073c08181472711525e365817ea7e7076c9f95331a662471aa4ac8251081524e416883ea9234b040bf878f0fbd523e05b80d2a91b) (ReplayFast.packedGroup 6 0x3b227ebc4911d960d741af92f502163f3407283ef07da0b3c7f18fd70ade1584accc7050bf13b261ae835b02e655ec764866aaaf7196476582b706ba0d7c1ad8313063233fc6888159096613ec0bf87890f960cac93786390cd13fee70c8037045607ec3cf879d10ca1de43cc88151d9638ec0748487021204f416a8e4b0c76116c33384b51fd31ab426e4fd58b923dba7cfcf9f03f53c0e7818e2c9f9708a478d4f9f8c76122407487990f3e1e7440a877910ca116c97a81090cce19a40e4873925d93c0e78d8ee904ae3be2744c22904563c62739c30d06322cda3c3c35d06c255ea2e4c1f91d9638641168ffb006e172416d95910c6e21fc3ce88650f0e39ca73bc4850ccd39ce71d8e4b1ce638a23c3c3b70e421cbc35e8e19040609043c34e73890a223e35886668f0f0d7c1ad878701be3d940a788a28f0f053c03c45c99ff638640fc8ecb04060d741af85c91cee384c3c384851d12192c1678013111d1e1e70c81f904060d741af80390f0e3a2432582cf111f006c1db8fcb1ce51e1e7658e770c7600dc70c822d10fe1e7443286670d62398a2e4cffb006e0dd470c85a7045a3b2c0f6835d06be21fc3cc879f0f3a1de43f488650b92124497b83b707663c0c3c38fcd1f3e00e406f805700e604f40848f6701ca1ac416786370ccd1e1e40a80e90c764bd4084884b08b611743338669039204941e286c50a1a223c358878702893c0e40a8e3b1c6603a431d805708b612d41d545c9806e3864116887f0f3e1de40fc8ecb04060d741af85c91c76392c07484870c960424167813d0026006c12080768b9300dc70c822d10fe1e7c3bc85c91dd23b2c1ae835f1e0a3c4c07484870c96042c1678173076e004c01080a901be3c0a2e4c0371c3208b443f81f91d9617247f480130036386410183b71f9a3f2e06f824100e917263cf87791c32169c1ae835f01d2121c0858173076e17241678013004202a416a80df1fa9172631b864b06ea38640f68799102a212c22e85c90b96138480295571f953fee70c822d1ff621fc01982d31ccd3fee716879b0ebe56647c68ffb1c32169c11685c32b4656a616a8f92ab335694acc55a784e63c6aad2c35d06c2174cabd55a38d623d5aad0c4e3079d567e01082cea7f70a449fd559d85260aa4663559b861a2af2ac1c64926d555fe0748108aaf3062c0575575894a137a7f4c35d06be3b2c167864b1fd13d7607380e91d2e3b2c7554f0d8d5a199a70cce191eba3c32aaec49926d555661ae835f06c23ebe127955904993d7611f95389e1b55d47868f5d0b0a160c74d4f5d9f0e164475b4f0daaea38647d795791eba3cd4aa882571e193d7670c95751f5e1c843978f5d0d7a164c33d95829f6b159c2f84f5d9c3255d4abc8faf1f6a566c7d79579006e56740fd879b0ebe55741af83612afe0154112855d0ace565c2e186b107663d72acec2272a71566eaba95512b333be412b8f1aab2f18442fa4fb59c3255d4abc8faf1f6a3e4c2c987012b053ed6aae835f06c200dc1d98fb50b2654e402a8227044a07ec2b4879f0fd2565c380868aab2f1ca40dc847d093212941c884f51f4a0fec1f08e332aae3e62ac1c35f06c2560aacac5930d1615bc2f855938aba159c2fa559186ba0d7c07882ceab1f037cac6c03b029e01caabcd55d1d3655e475b558b861234caac4c5d12665561e2c986ff0d1556164328666ab070154112957d8ace17e2a38d4710b853fee30b8f1a9f5f3ebc7fd8eb6aaf7021c12a4ffb9ff6099479a4fafaaf63ebc7c682651e353ebeaae957d07663ebaabec35f06c2015411285672af956061d98f20aaff0d7c1b085a12ae555f61ae836104ca097c1278eeeaaf7557474d957987663a82abbc7a110fd55d670c953b06c20d7c2ae957380aa0892ab8c00f259d55be5c39569aad234a2ab6c01325a155ae2718c08aad30c2cab3c3131ae155962c781faaac7150c05e81a8aac3299c1868a6aa5df039c977555f90361e7aaaec35f06c2556e2da8061044955662b380190449555e2e89326aa9f11f4968553d80e6006405453598d5a137a775c18d015d3b9626083a89dbb02042e583ce9da711f426f4ecf83220d42762c19106ba0d6c746c70306a1386670c8e8d1d8a38647468ee92aa254f2765c35d06be03f432a82ce9d931b7c1a84ec59d8a095c7644e539b3a0c4c68c4e199c320b747294e1985be3b747728ecf0e421cbc77586bd0b021ac476981ff1c32010c76783612a9e3b241688ecb0c7a4d6433388750f72001c185829105522ac40378b489da73bac76793531da600d4248935905a23b2a76ecee51c323b3c39987210e5e0d6c764955701be0b7c76e86331dd61af430e86b11b39555e7728ecf0e421cbc1b0835b05be3bac35e86b115be0a4c6644ee986ba0d84aa64e199d9e0d74390872f06c20d6c70c82df1dd6555c77286bd0d62354c66482451d8a554477482671d91555e7728e1905ba394c01682df1dd60b447658ecf0b024d6423e84911da6555602595538b3a4b42aa8c35d06c251729acc63d01ce4d6415e87bd0f721de443a81090632199a9acc30d06165542187c63d01ce0c3c15e87bd0f721de443a935902110c3e18783112aa304249d98666aa9f11f424892d11da55506aa081faaa9b021c12652ef82124bbc43f554b8b320e52aa4c0330212551e97781faaa8b))) (q (q (ReplayFast.packedGroup 6 0x7ec3cc87a30ab6082a3c6ce19045a164401b848d092207ec3cc87a31036064470c85a71ed60ba43c6820a90370d741ad835110361c0c380825f1fe5299e0e6949090370d6c1ae83511fee1c1412f90048f933ba41ae835b1cae12342488f091e261e5e0c88e8c863f0c7c7748ef11dea38641af836106b60ba46528d1105223bba18fc2e50f2e0c7c72f8e190f760ba4731431f8b2200dc70c835d06b6097c18f80e70f760ba47b9870106a205cc0c8810b1ed61ddc1f087e707211eee1ae835f06c234041228ca4863f164401b8e1906ba0d6c7a9870106a2064479f8f4d04560f8418f81fa8f2f1eec7a48e6f01ce1e5c12f8fc68f2f164401b8e1906ba0d6c380835102e61e5c7b047bb84be161c7a98e1906be0d8479b8273194a0ba47b94797821608acaa345878e02161a3c3c0eb0f0d1e361398f308f0f190c22e4773aac62152394cee91df1161e2c985d10bf1156e1398e5a863f1e7c3f48390863b1f84446429d857e1efc3cb4001827e3a6c0008e98800f17441ea40019c2e0004003835d06b60a74727848d1d9d0a761ae835b03160d42003c29d1d560d3c18e82e10cf6001a18ec47d05ca01040798208853b121423f8ebf0e063ac2104c14f0235001e23e8e4f090e12442468eab1d7e3ac438186491d2e3864174820306be0d84345855f1d6e1e1c1198e911d2a09041398c3080033a5c70c82e9000215542c4858d1d763afc1ae835b0e020d4417081731c9e039c01a934080033a5c70c82e91c2e0d7c1ad831f1c9e000409e80071a220c641708e971c320ba40208ebf0c7a199c0c5887502361ee407282bc800f3a5c18f8e4f000212b475f800709363aaa003c63d1c320ba41af835b01d60af43de87b9103621d422e86690cce0c6408c84a717ba143c75840019c9e3864174800101d63aac24d855a8003393c70b829d00021ca470c82e90c7a0af43de87b910361fa443a83910b0e0fb41f783d908ba3ac475d8ea71d5613bcaab40019c320ba4000855b095a3afc00387bb09621f2474a822f04120a4418e455b86be053c5a9429d9c9e38641748e1706be0d841ad8ea901be156c7558643057a1ef43dc881b10ea11743b98ca51572344417080b5053a075c75f947b0cd11dce1ae835f022e04647ae8b4d14ce2c540ae878c8e530b8475f458789c219a436f850b1d62063425385368ab73864174835f06c20d6c1708ebf0c7a0af43dc88750cd2126c6528ab91a2202d414e81d728f50c7e74b8e170e520c7c75483b71d6d0c7e70b8e1905d200e474a822f0ab63aac01a80e706be10642c38fe302121dc43b987a30f721f2415e831f063a155c31e874506ca082c75f942909322ae22c3c0391c323a541178035009a006402b8ea10b52083c3d387790b0d3d761af836106b62d3c59b829d14cd1ca606f8e97006a039c70c82e91d2a08bc394817302163ba43b88e910f461ee41398f038416349e2ab82bc8e533a547548e971c320ba4399872106be1ca475d863107de186469347299d2e040470c82e906ba0d7c1b0835b2b4a3a441398ca505ca172634383508ab700d40738e1905d2190c15e87bd0ef2206c3f4810b021211741c88173027a13847ea80df1d520fbc1ec8ebb2aae3a9a09fc13f05a2156c16a8ebe8b0f042c0b980df0151156e09f82d11c2e156c7748e908ab704fc76582d11d5618ec2e48e171d36121478195911c9e0d741af82cf0026039401080350ab6161c75d955709c2117440e877b1eb9161e09f8ecb05a23aac31d85c91c2e3a6c2428f032b22393c1ae835f059e004c07280211f3e19a436f835b0b0e3b3a2adceab090a18ec7cf86690e5206e475384f90b96156c36f80350eee1d84085845d02e6143c29a8eb08ab70dd470c81ed0ab6169c75b4f9f806a121443d87791ebb042c0b980ae9e073b2c75584850c7615bc2b08f031d763d747cf866910ea205422e84e1264e3a9c27195991d613e7e2b785610dbe17e2781cf031ebb3d747cf4f039e063e7e1698e4e9e0715bc7658eab090a18ec781887b0cd21b7c7cf4f038c763c0a7cfc35d06b61b8c767cecf1d613c0e243881b0fd2117497b84e107c64c9c75345c9827e17242c682d11d35172609f85c91e060b4475f4f038b060b6475b45c99d360b647c9413f827e16442c795a8827f3b2c70c835d06be17241698f03006e04fc7dd8e3b1c2603a42438f9f1c96192c1678ffb1c513e7e78182d30b9204fc7dd8e131d9638ec24380e9006e18ec7ee81fb1f3e1e7c3ce877910ca04240858667039255ea7eece19045238827ddcecb1c323eec7ee930104523cd2980c48701d200dc0fd879f0ef20424085813d02e63f527fdc013003608ac0fd879f0ef204247f1c13d00e53f5e01b8e8903f53f5601c953c9d133a2470c4fcda792116a09fc2d3027e384c7ddce5b1dd2095c72b413f9c323f541158f03006e0b4c2e48ecb03f61e7c3ce87790fd221947fd813f1f76121c7ee4fbb9c3200dc11581fb0f3e1de401b835d06be3f341678fbb01ca4c027e6c56f0c961e1c79d82571e253eee01c835d06be0b3c764c021015d04fe97b84911d96037c09f86370cce1ab4764813d2afe3f7209fc49106ba0d7c16780e51fae04fc0844ec981be00e42488ecb03ee0d741af835b114601947eb813f0212039407482cf1f9a15d41ec802901123eea09fc491027e) (ReplayFast.packedGroup 6 0xe6c0098e81032611d40bb956b1fc11bfe37f84a5194912867ff84a115de3fc2727c595278137ee1f2839095df3a9c7278dfb15dd3c362a3854508fa12442448f8b1fc20e7400984749e0b1254abf8fe09c9f37547e283e51f1616546fec4a3072937ee2a28173112b1c1429a44a19ffe225401680311d0212847c54895a006172444a84a11bf63f8408b8eba9bf7172408b8dd51f8a400c7c5848b1bf512866ea900309423f8425584811f8a37ee3938e168943128475d48959d02123c44a8f8b0b2a37ea44ac48f02ee37547e283e9112a4bdc7a887eb173a1dec7f080e9020937ee7408dd51f8a393c7f08daf892e0e5218fc31f0fd532962a2852e976315145c9c08f19492c762f086ee95df11f425384a3092a12947408f8b1fc2400c01a92f701d23d4a2e4c545163a172436f853502e614bc23e8547094e128c24a84a51d023e2c7f09003006a1634074863b020a1de443d8f0d09b9012e02592d28b932c745c98fff0b922ec45778dae97632c742e48b890e06129c5d88e808b932c742a285c89b7f06447234dbd8a8a0f4c1e880110abe4b42577caef07c63f125d5c70b0a9d2e4e2a28eab1f8a36f45d58b9307822e226dec70516392ec623e9003163a2ec46d7c4a31f152ec62a38545006a163497b87eb0fce1dec43281090cd20394074863708f63f825d2c5471fd12e762a385451d6d0f5e2a3854507520eac2b3801907ad2e2e2818b829703042458fd3b30cd12c767f88b1d069e2e042a28b8b163e14645c14b8b8a0613fc58c4b818a8a2c845d3850d17092d361818305058a08642bd4b1d9fe22c745a68bb10a162e125a6c50109fe2e2258ecff10a8a2e9c5d5851717052b962a3854515ca2e745cf8b4d1fe2140c2808b1d069e2e925a6cb4d1f16151c5728b8b0a8a2e745c083c115de3f125a6c4a31b5d2b966d7847d15ca128c7c58b4d022a3a0401a8495094a3f84801863b01d2156c22d4b4d95ca151429a8dbf0e0a1cc438f8b4d0c5a36f26eac545266a03bc7558e471e1e09847ff4dbf9fa21cc438f87050c564aa46de4c2187623eb2572c5470a8a3fc45728dfb18423c1460f4c2195ca36bc0dd940d0a8e15146fd8ddd1b764cd47894ae59fe2151c2a28ae5069e308427f85171bf930862a385451b7214046df4ae59b5e045c7408ff10e621c9c38f854718421a1c3838ae51d563f146ea8e4701be3f4431984391b7937561f48177180d30867aa85470a8a30826d7c5470a8a36bc6ea8ff11eba37ec2828dba9ebb3fc42a385450a2213f46dc4dd59b5e37547ae8deb8a8a063c2984daf9b5e3756a4c8f8a9b5f37547e2854715de36ba6eac5450a8e37ac6ea83c11b5d3d766ef8e80984337f42818c209eab151c2a285010a3630727a9d35502093d363168da58b2a54ea572cae5088a3f42580c39b1f152bbe2a293351d56391c1fe8ffe95cb151c6d28b0115ca10745774da58a8e3d3421584371b493d362a38ddd084236ea6efc491090e400c75f8fe09b7b151c6ff8ddf1b7a10742218fd09e974f443124f49832e154279fd3f10fb93c4e1e08fc49e13174c2fb834104a53c162868dba9e070eac1d4800f0aba4b3a079c0f308f53bc6432885c9d9f1bfc2974ebb8a8e151475d4ec59d42391a75fc64908e53aee07984749d6f0e0c99c4eb19c6a4dec70d4eab8a8a3aa62e883d09d4f1514382852e9d43151c1d98e351d33015c1d54e978e7a1bba746c73f0d8a5142744d46f28f13a0e0f981f1048139ee29e85130cbe15349c586b49cdf1d3c9854e6781c2112a731c0f72ab9397e027820c9caf01fc1f495a09c9f01fc074817707d2138c085877125b220541e78e3b8ab2117270bc44f09f6385a719c6cf09e1385e27884e307d236c2709c5d30bf134062e985f4994b17741eb4b4d8c22110a58ac4df0f2e1d4c39a481b8a5e059429c47c982ca13e23cbc4df0d3a13623aec32104a51726297834f0a61161e43f85c10ccd12c6258875c8ab7207418fc77b02110aee35495248417156c18f8001027e0b942c880370f92164401b847d05761e7c3f4839104163b1473d879707c2161c737420b806e0aec3cf87791dd20d741ad820b103605cc2e4481b88fa042c07484991e950aee2c88fd68417039c2c8803708fa38643cc879f0f7220543bc87e902160e4415d82e90456082c15e42bb88fa12642528f671ed614343c3420b8c86039c70c820b057612641228f048f9338647128e131c52039c174822b03f61e643dc82bd0c86126471d47bb863a1ad23cbce7b07f23a0a2adc001027e156c70c431f800204fc70c831f0ab73d047168e671dd200cc0738ef90ab61e5cad3820a8f4b163c31e81fb057a1ee43cc47979f963862105c7970f3207ec2aa8553057a1e9410547978f461ee4781455b827e3d0470c82e91ead0c7e000813f1c3200dc2c8831f1c4a384c073855b1c3a38a4174822b03f61e643d187b9057a155c31b8643041e38ec026804f1c660d741b084c1075e4dac2b3802104a9156e2ad8e291c320ba43dd478da8da1d8c3eb455b81ce164401b84871c7638a470c82e9045607ec3cc87a30f720af42ab820f009a013c71984c107550c7e1ae835b063e156c72f848d09223d343cb8f548ab70c7c3e4855b0f923a2470c820306be0d8479a82731ede09041748c308ab71e3470c85a7045a164401b8e6305d2)) (q (ReplayFast.packedGroup 6 0x388c11d862d0c2e08fc17186bd1c9a1ac464d484f9d8a393c71844a185ba1282330c4e31ec51286330837500061c9c38f85470a8a38546f88e871cfe15fc16f8e8b0e0e1b8c99a8e7106f2171c1f38a171436371c2718e792672398431e884f10c21282426c6171c09198616f837505ba151470a95571ce20de499b8227008639fc0018df10b2e1c7c3968e8b0b020b447308e650d7a07bc31e86b1109a0d3c2fb86610bf12136358858106f237c40579383298e021c9558e591d9e21d2330c6110b8a172642685c287af13fc70343cf89323afa1bac3cf1d560f5c1ba83cf1762098472c449d893a3afa1bac3d71e060f3c1ba8bb104c23a4a1bac3d7079e0dd42538c2086eb36f4001857f17622e941308f0b1dfa0dd42e48f0708fe229c3f388651e1e18ec3304f0f97620b8c78a46618dc619821ebc003079e0f5c7434dbd895636f2786c63b0ccd0f5e1eb8fb307663e442558c209e0b04141d98e6c9e070f3c5d88f0304d209747884f039d560f3a73ac4431ce93b9e2218f7c9bd7110c7dc43cf9dce391c6f583ce9dcf0f3c2538e469dc71a544284edb8ba6094a75dc3b3076e04147ce449f893e3aea767c5cb10953a3e2d385a51d1e4dec7524e8183b61d2c9d0836e9c8f391c7408e6b0766000a740c55b00060ed473a4e558a8e55c41d544a18bd6185c72e43cf80060f3c73f8e710942385e70b8e47820a39b270bc3b31cd537c62a385a70b4a39549bd8e6c89430fa42a38545094239e42718df11cda36e41d08da69be3151c7814ddf8a8e169c2d28edb26f63e6a1e7c3cf0e3e151c396814f00992e960a78ba49bb7151c2d385a51dae4dec7bb4dd7846e3c7a6eac05500ed36fe2a38eed26f63eda079c5470a8a03ca6d1c2631e652b962a385a70b4a3b8c9bd8fa8879f0f3c6108ae4912f151428488969843151c58fc14f09b12c069e8862295cb3afc04981b30376151473f8e71032639e42718ae5183211fcaa58e6a95cb39c473f8ebf1cf2138c1f487271c2e151444bc5151b810f3e25683ce907708e443f43cf85be39441318e5c8733164c3808e1280070e641e780030a8e04f434084dc8ff3151499a47878d66221442947618c762c7c97a455b8e621c7c7a6844288bb157ca9d43cf800604f42a384d88733000c09e818f8e3e151c396804d8d7a1372005d38b0d6d000e6ea8fc5009a171c2ad8f8b07c6063c7f88ae51fc2138c23f80030ec2400c31d845d001600141e78399112d1d865728fe1031e3fc46ea8fc509c6156c7c5847f009a000c3c38f5110760b6c740400387c6171c40b87610ff21f9c1e78003112d20ee2ad8f8b031e3fc45728fe108fe37547e2804d07c600d4074883a95cb063c7f8804d1baa3f142ad8f8b07c6151c2a2838326723d442e48e81006a1234073883b863e225a2e4c49b1d750f362af8252831f0f343f5877b0ab63e2c2e48e81006a063c23e8f048b93129c0c7447580ae4cf21e6c18f08fa01342ad8f8b1baa3f141f18897006a129c740418f809a156c7c585e10e621c7c2a38545031e3f443158dbf10762c041e68fe108ea11cc00d8569267a30821e6c04d0ab63e2c6ea8fc507c617245728453079a1f9444b80351b450f36026855b1f1616246ea8fc507c6171c1bc854725b20f342038fad26f6015c773933d03da16844254b019b7e37547e283c9160237626dfc55b1f1617246ef8da3829e3a020c7c4190a8a14c46df85450a6214bc27d804d0ab63e2c6ea8fc507c6099c0c7834d1d02377c6d993f31acd2c0621c8dda8ab7156c577d5430e3e1cb435e9392907715146eb8def0e621c7c7e8862b15dd156e2508fe12a86400c6ea8fc5009a1784393871f0a8a128c7f8870707ce138c3718dc68943125c2a2854708ea11cc2b0956c820b151c74c404d820a013425084a91f151286026810508fa37547e28499095a12947f08e811fe203a401a83e109c612841c885550ab61172250c105009a12647f084ad1d0200d4074847d063d013608284a11fe2129c2508ff1020a12540268e471d0212847f8883b1f1637547e28fe101d22c041ec8fd1194b037c2224c138aba55f2580c4a11fe220ec7c580352006041423e831f25ed20ee2518104894301347238fff09423e2c37fc5952759128627d81051baa3f142e4838507c2045c7c5900308fa151c2a28e81096600d497b838326721fac7a8877b01ce0422082c04d1c8e3ffc2a38545020a3f841c193391d7611d42398ebf1ea23a04009801b0ad218dc2b09003267a3eb42508ff1091e37547e28ae525a23e2c1f083a11b4512862a2949f1e1a14bc2988f8b0dbe05cc2c68669276620ea082c04d1c8e3ffc2a286ff200618ec0828ff1293e14bc2988f8b0dbe05cc0c6858d090a3a0401a8b1f0219041637f90031ffe37547e2854509c61204250859502092bbe2148df08dff3ffc4a086ff1fe125062a28ece8dff3ffc2c98dd51f8a138c250848308fe2c0474044a1809a391c6ea8fc50a8a4eb4082cdb107c23e2a026cfff1baa3f142a284a10dfe3fc41f48aef1f16013475f8fe109c611fc6d8404d809a12647f0404d8dfe2bbc2568ff11baa3f1427185c9012606eca06847d1f1600c403f837915ca151c2a28e8102ee03a44a08c13020a1dc41d0875b1f5a01341d54aef89521bfc2c98dd51f8a3fc41f480930a8e06cc0dd854525a2) (q (ReplayFast.packedGroup 6 0x52f420b4ebf88c23ac25f7c7470bc62fbca654eb182ca13d2752c72b0e4a195c9c84ea1836a06b40c94471803604cc2384e938b5a0eb2747c05b03892b8e9528ae315ce109c6d44ae38876108c5714217842e0c12745c48b0922438273cc3b3076e44aa738ce7107660ec49464e71a4da0edc93245fb836a17ea489c4992a49244628193be906b2444489857a902f20d440b4e6583b6074c5d74e6183a207545844e5d854202d421f94d5268517ee0ef81930bf6028c0954e598e964b7272bc5e50e76188a727c2ab2811192e325868a9c9b021c1294e3b8e3a1c9438348ab83c622ac0ab8e2b8a8a52b2713c75526c917261de83b90b4a1722711c15b1c29386e0e7817c9abf07642158d5e9c2b073c0bf4dd7839a4fba60fc7432a3d30763f0931e980f0f742038daa971318f415e4b1f8e860754a458c2e95df151c2a285190a0636e2572c5470a8a301c60e84ff183d16ee2808b888213205422d40f18a8e03c472384ad163d03c6aa185bb15de3e440848e9f0b0a0f3c7c08ae501e203a46eb8e310e02385470bc03325e207ea70ac54502e605dc7c284a50a65375e2dd9543008e32941da8f7c95df16ec084954315de3a7a6dfc4a50a612bbe1328f1e8aaf31ec6428429190d04262ab810895cb0b7c2dd95431bae3a7a427c4431f9d1d763a18b6886f308fc03a4109808e0de4084447389c638ec72b4379808e156c1da8ede82130ecc76b40f1808e0ecc23e8473006616141bc80470a8e3d6c11c81fb01e21e6c3af85850212170c1da86111dcd16ee1d9804688e70de42dd875d08e63a7c2488ec288e711f40df85470e5a15144278ed708e63e02427c47d020206fc2a3872d0a8a12449c28eed08e70e0c99c8473060615a470d475d8b7611f475f8eaf0aae3b822ddc379090e122474f8ed71f2e155e2cd875c86f311f4a4c40f388fa0e52078c6ad09ad011e08280f11d4a011c7ce80f301be38541318f2281e7041402384451f3903c60828aee808f041402384191d76389c7bb4047808e15ac6df80f3020a03c2079c5470a8a18ec31e8ae52672155a078caef1d4a07ac76c80551b7e1604023856d0ad615a42b381090b76385c1ba8e471c2a00ec079884f15ca3e6c1bd884b0b963bfc043802901ca03c41bc85569c2f2bbc7528dbf0b0204040198e170d6208e40fd82e50f3a2e744328df115c937ee1a780ac8b7716043cc85bb006607ec11c8e168b7721d43cc8581008e157472385bb007607ec01b8f771c2e1ac4aa7866695df3b64023855d0ebb08fc2e2c03d0161011e23a8ed900aa1d742ab8b9d15ca385c2e28ea5008e08fc01e82d91b7e1ac445393531eed229e31d80e90b0600d4243866710f601dc3bc92fe8b8b1d742ab8475114e3ddc5778e150ff23e6c2e282d31c8d2bbe23a88a71eee1d742ab8e17047216145ce8ae5005e07ec3ce88651c4e2bbc6df847d0d623c32453c75d0aae385c11c8585173a2b941bd8475006e07ec3cf87e91bf6385478184871bbe229c7cd8eab1f6537ee01b858508ea15146fd93351f360f646528f9c9bf71d742ab8b9d15ca11d476c80551d760e4406f84872b1a3c122e2c75d0aae2e745728e1708ea1714713863b1b7d17161be82390b0a00cc0fd879d10ca1e640f58b9d15ca0dec76c81f30212212c2e285c71f6616542bd864b1b7e1ac46f8c4890ccd377e2438dfa8ebb11d476c805502121cc40e181bf0e5a0adc1818223044a089c11f8ea51e464b7c2c28ddf1b7e37c4073803303f61e641e78ae50c860de41318e1486f32ec47cd8379010e1ee40f7884b057e17143ae4df185c2391a6efced91e4608fc70b87310e3e1cb432c86b10d7a0b9408083751c2a021c0c594d101be3e74319861d29bd36f664a842318fd16ee11b8f228b734b7c11245578a8e36f22a9c5530aae16e42dd95409bb754fc0fd4dbd9e8e4dec7664ae58a8e3b849bd8fa282131c7c2a3872d02120134084854709ba1dde34084d882132b945ce85a5020a3e8c0c78df11bb6377c07485a71c2e154c09e81090eee1de43ce887b1c4636fc2dd81fb05b236f2713c4a915dd388e2a98557111d376e2d285a708fa121c2448ddb2a9636fa6efcddf006636f26efc5a70b4a011c01680351c2a376c2ce93ac95cb169c2d285a1037e1cb4181818f1be2377c76c8ae50066388a572c5a70b4a377c76c81bf0e5a0c0c2d08ae51c4736f470dc23f26e1377e2d0847495cb168423a85a70b4a385c11c855303f61e7c3f4818f1c3606fc39683030b4e169476c85a10e62070c02a822525be2ec46ef85530e3e151c39684dd09b21af423e84a9094a376c57283e10721386e6f881bf0e5a0c0c2d285a70b421c7c09e81051db23d1c9b88227047e36f4977847d27261af475f954b1f46121c6ed418f829e151c0c784ad09b1385e2a38f5f26f63b4270ac5471d6138162b785610bf136f62a38e8e9843021c1284ba59d8a38c2427c545264d12861328e5c808f000c4278047094215140c885310946385a50bc667112b3bc42e148618a8a2252427c4a1008e06342a28531094e1282257c62d0885011e2508375008e385224fc6171c45011e00181bf0e3e1cb4715884f060a386c17186bd1c9a1ac402384af1d4238c2023c2e31c9a127c71f804710c234cc17482d71c4d218624295531c61213e715884f1c92000c398871f0e5a) (ReplayFast.packedGroup 6 0x318434a9326a5db1cac38e87250e623c5402a942d00ed47ee395871d0b361af47e7803d05a23fc4a1480c30e661cc49198f6b25fa0c048fd9355038a4b260a58076a3f73fc40f180e1255e47ec1518d1916ee365c09191032a1147ee6338c4f166644ee3a282cb824650da028c71d00a200e4997950f03ca4d5c4234051a3f600e42b1855f0e661cc47f8942901be036406e934100a244ec7ee92fd1c9a021c0e282cb0256551c879c23b045e43ca89dc55f1ed6523ca5d913b0b320edca65513ba9761c7439586bd0b3e3f3c89d86b12959014601c85630e661cc4890825b21f23dac043805125fa00a40e2812900ed47ee2ae871d0e5647ec997950f06924b2494f51fb85a21cac38e859b0d7a00e42b1855d0e661cc47f894291f9e037c06c80dd25da56640428087038a3f74aa7942d2aba0aac1538c5d23f6316aaccc7330e621cacac892fd0602071409588a2ab231c94398871d0e563c5402a8be2a3f7179c20f91fb25154bb67f880dd01b2037c395871d0b361af47e7942905a200e42b1855f0e661cc495795911fba4bf41808e4d010e07141a28343023a04ac09b92ed16ee0a8c59952edaafe319c6c48bfd1a32367c0e48739028a4bb43be82310f820bd2ac8cff101be4abc395871d0b361af47e782d10e4a1cc47b58f152ad650b4181811d22060a8c599957f8e8a50daabeccf905262c32abdca9b055a326a919d56d20e609648c75075a0ea099c9195571aa624482ab6c26704b640ea93ed32f2a1e49f2ab5d22504b6462a964c1ad0086029c96482d100320c0c1115439a8720aac156829515454abe95792250c2e488aab1cc5d08523192aaed55705460c6c5bb555796660c64633554f80ba088aaa3cb3318ce0c2c62754918bce316a7e7cfcf05460a9c6ce5029a92240a2aa2c5e91ea550de0e99436aa47157ca915541a8a210bca9fcd6f05223352a9ec4a3072d532ea659128a25f43f412d912ea71702149c5552d811202aaa93cb0d055236727cfcf9f225151ae02984cc9f9751ac7a683b31f963e7e133901e99272ccc64e8f9f192a324ca92c1d51ea551ae8108267225d4a7ea3582ad052a0a9c5454ff19fe24a7c15582ad1521548e2ae860ea9f74e049b954df80724e02a6ad13504ce408a866c2ab052a4332a65c25b21f54bc66ce8d191b2e1a549785429a8520aac14a82a7186953060b7833aa97752ec89c5429a852319c1488c408443018411051039aee108c6cb5029a206096481454bb84b64402a56c25b22094b4e06292d2a93f0d24056549184ce096c80c548fa26a522c133827f1842408a971c74503a64b8aa45d13504b643faa3dd47915e6106c57454798552109c6bb4d37824a048c69b54758d2a39eaa37c2a91b2e35dc6ce81d9016e10ac3a1841728db52f42a852fd836e4bf4142546ba8d62a641478aaea8d70a4c1528c40a8cf29cc1498b46a8c3017c26483ae85970b2c0de94c085971ccc398872b038a0b2c18354519b2e0a446795439ab3a2b741488aaea8530a8c1478cc6a7ff32549328c669fe33fc494f8a98a1cb185c92350dda1ca4372866c5e719753a2e8668e8b21cd439630e861921c9437686e861721b54fc6997950f03ca01e29e8c69502464d7a9e4c1d3084649929e0c05500a60c1a9dbc743276707542a853a1883a4bba7e5d1391f9644ba9c5c185014d4e160919446a6ab1ccc398801926e64d547ee5341a70a18649a05385a272187489a538380c20eb29c0c085030a02ba9aac33328814d0630b91329f8b00447e2533da8d6202299cc13909b94c9e1d093d9097e20843f652e3aa6a54b41b5513ba5c61ac489d530b89ba137c24b82baa6031c74395867f0d794bfea268550a5fb0ccc0469440a5f30ccc12952f18e863ffa977c1d324c94b9e0ed8ffea5bb073c7ff52d3810e0a12964c1af031201ec14252aba7721542952c3a1097d4a360ed9264a4fb0784056526da7464c843f152658e9650143f151fba44a1ac49475123832202b2870c0f708f540162859003878249f27ffc00b0aa13fee108941e9fef1a5435b4ff382de13e27f8c2a9054a319a7f4c7411fc71a5430f86b71fc322144354fdd81860a127ebc8431fab21b430f4fd19b3a0a4467c4fcf99360aac6344fcb876644a27e3c08701553f1600c80729f77495c94083e521413ece06f8fad807202aa7cfcc770bd232727cec05707593dae2af855d1ed53e2e0738b889ed709fc110801904a13d9e04682509ec709fc127476189121d82731c3cf1cc53d860ea93b69ebf1c94a7d4f5d83aa4e027aac1d727fd223e2c0888e8aa700dc2a94ddf806a377a73dc7391cf53d4e2809522904f109c4134f518856523a7a6d53323f53d1e39d95269a07073c6814f238e7a52ea78fc1d128fd3c56a9c92f89daf0a4c76b4911839e244272ec1d91cb9388e2818e229e2700cc0fd4e6f86ba39ba788c3592ac53c3e05e94749e1b0574a1c4f0783ae519a2a6c53d0a993c1614a92e6842f1d5c9974135826a085a489c6a91225225e28f88969e07126caa24eff839e51823f1c74b0fc53bc62a292c89ddb07cc0fa8ee1a33e09cc8b24edf835606dc07149e393c6106c4ef4ed9876a0edc8914ed7851e22e2768c015002e4e42767cc6d085631d2028c08700a2015497e944104993afe2948ebe9d9b1a541794ec5810e020c96f4ec38a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x34b470494e11a865746185812325d134b66968319227634f2696c31925de108c89d8d2ca5df0c6497755cfab920584a28829119f20c6414892ef2b9b10bc66a55cb9cf244caae4c04d0b261c7439586bd02c2365c0268d9d2a4635dc2118c2b28f63462ae3c1252b764c2698481449faf146c9364161855605847f8942901863f5c02655c58d625422a43c1df290e038a7ebc2a718ba164c2f085650aba1c742fe872b1f3a3f5c59681e3074a3184adc87d5884a1d042de861f0faa4f627ebc71d0e5656e415385e10bfa16f4632842903aa3f5aae1c30d1fed545e922912701be098c83e4161809a165c2c9871d0e560584a8b86bd2995545e15682ab15b650e45698429089616f48998257048209fc8cf4161855605847f4c4392a2d058602681610556164c395871d052a331435e806f16ea17842fe8d990b7a51ec68b83131fd1058602681612b83164cadfc72b0e3a1af20b0c06b00de01942f0855d271a030c7ce8160a8f7165c993c211048105862f0938d0e8e14f415585970aca158c39987250bfa090413f821128f62d3c5b68b7906ae1a542de95a30c3e06640cb81c7039e21c44339327162e2114406885116e21eb4ad2841509ca058427d83bf09ee2dcaa3dc5e128f616542cb84432ac739e412b9197076646429c6d38d2ac556f673892489cf339e489255bb824a56aaaabc71d0e56555cadcc6bd1f9d56de28c95b2ab6b048c76655b3839e4fbaad8c5e1013e146420183bf0782318cad881531c2956c638284f6ab5f2af41548d18ab5b14646e755a9ab523462ad5c3a10d2612faad4cb5925de34f2ad3c7470aa156963a385488eff07243bf8142a25f040c89744478e82111aa43c5650ac6521a72fc5bd1cbd4e3614a82ab271a51ec66255a38b7a3f5aac8d50f2a4b5494ab1c29505562ceaa92cb7705222d1a8ccd2fd0389086e211928c812b00dc1c8404d8aca086c026825704ca07e404a855d2a463e74120827f2572469c8cc80df076a46827f4cd991fd2345aa8bc4251ae952ae19c81c4a8f707542fe84391fad4fc6155829519894e3615582950b7a33227ebc7471fae154298bc51d0ddd4ba63a59446a5b703e40e252cda62e1f62963c7470872511a956d2ad20e641941f19068a2bf1d2ca1b5085aa2e137a81ac14525d21ad210dc04d012a086c0fc855f0aba183c95c827f04813f8e09c83049ed7125c1cb4e5f8e824b1a649c03703f51f563ea8870982b42749f8907e8437527c10d44478b7a3f8a10dc4470ac6013404a8e5f03f250e413282570436019c60a947b1925397ea1c804d04ae099404a81f90ac60aac1568ad3084a086c0338c15088e324e01c87330e6246840438281108e4b6a60ac039010a4e34a684bef83b215444bad2cd019d17ee2d48e5e843700e403982130481025660a95a1012a305402682652572098ca148f6b05024bf481a82290436098c13282290556317462d841f0886425a1d2c5630ac21ccc398872b025e22ac26684d101ee11e210dcc7f18ce1ccc3988c951b7a425c98280e1210a07141d08c8d103204e459995472791025604a95a11829057e0ad94ab29910256026825704ca30540af821b012a08dc11482a301be0e94043910323410e9601c916b0ac6564204ac04d02be086c04981eb0afa17f46338c7f12ea32545e581db0e9631dc28c841d0a9e20fc3658095030205fc0198f13033e05543cc8ec3074a1d6a10dc265012607e42af872505560a9c10d8c65177e1d1c0e7933318b614642a7883f0d961ffc711817f080a318c0a9838509ee167c32c870317de31aa10dc2ab2ac5057e60a94290186013413285630abe157439987250e62077c05180a502be4ccc10d81850322062c0e284f70bf6553ca928c93046a08a48af4c9398fe31dc64a841d1925549615582a718ca31745968c6b18c610a4a9255a18e3a543aaced3e51c4549f606f92248437030c2b1855d0e661cc40ef80a3014a06141a381c502be553ca204181830206540c1415f8e661cc496594ff038a51040af821b00513056026927d182a08a413292b904c63dac81a53f187664212897c159272d05f60ce817c982b3fc438e932f038e07847f8833d06964fc4897826504c60ab45478a97153a1d1c60a4f478a363bfc9e18f46ab33146c77f86cd03054fc663f8a99193a31645e58c9504ca10ac363851b283149f6a4f8ff0a25f0a9c1568a7880a30184749404d8abe1c74028804d2a1e4d940ff912f20523f1460b512f8e3a49f2026c051225e07fc9f8806500de01327b1c4b509b90136814855f0aba1c74395824104fe3d8c112832f0fea0ebc7e58599009952ee26f84dd092a1332a47d06b04ce48929aac0f905c944be9f880dd01b2037c028806503fe00e42b1855f0aba1ccc398872b0482523c9aa8c21044a52ec1da912f28c207140428be2a6ab090413f83ad26aa52ea9f8c05103fe4fc2ab8c2ab055a2b529f8c44727e1532e15582ad15bd4fc6a1c824104fe52ec02a855f0aba523c1d69355876a44ba8fdc167257d014638e805127e247ea976c32f05c947ee38e872b23f63d34ab893051f96166435e92b30d623f3a8fdcff12852030c39987310e3a1cac2cd803d0d7a0b447e791fb25da4bf418088a303c6206407181c5083204749aa94ad05460c4468c54ad98ce0c34627535585560a9c2de8c5d188e) (ReplayFast.packedGroup 6 0x182489b84f51b320a4467a44f5a26e579c547804d0c4e157c2ae87250e5644ec1488d6d1aea17a40ff8f9d09ba137c344859f092e128c26681b509ea0f448028d8ea2771ce489b95e7151e013431386090aba331466981d3063217a41b587d910f24c5c67381ff0d123e742cf930b227632a2af6c1ff09be1a24230859f094613c289bc04d08321cf40ea95ed0a2e153c41f87ff0bd22a3c31381ff09be1a242cf8385094610141319136abdb075439e95e7151e013431384190c1217f4af582911ae235942a880bd107a201420b839f03fe137c344859f261630ac68655eb9976335caf4cccd06324f22a58c3c10d8a5324a58889a951f01343048a8f2bce5796af282a3051e2ceaaf2cb2905222cb2547d301151d54261488c64a8930e8434b944898c7125427c4a8f809a189c20c86092bce2a3c595cb2b05460a3c6644b2b98860a446344a8f8bfa1cac39c8b2b06361704151828f198a32f465d950903aa17a428b81a1023a3b0c547929896571ce4af28b2b0632318c61a55e58e7257a414884df18ba319462d80bd03aa17a428b8ec3245e48b41d984a3241d318e62e8c6518b602f40ea8517277e3b0c41e839f100a3c3c63183a12bca3182af4cc3518724f2461f55e7ab42033aaf2d5e309bd521e31785970c121574a0e90f0853b1cf4a2342078d86081c14e4be38aca158c399872b17c6137405f87f5290e0b041a85215a44648541d9920894c7164c7388a62922715742cf8f9d122557867389255076a48da878d0f12bc1578e23082baabc344cc1149164abbf145c0ea8e96a7a305649e850f1846e08c487855dda6022ac2aedd30115bd4c5e39c865f262d571e04f81032b8d4ae643c94c8a0534ae481455d98a3a0e1c2024a818fb60daa531c5930b2a189c92440cf9502013430480cf184a01343048a81019e2bb40ea8a6305222a94aee930115620c649324a63809a2a040678ad11ec25754540804d15a6182455180bd0bfa2bb40ea8a6326022b7ca34883d100a105c1cf883f0ffe07fc2af85e10b2a17bc3138ae10a2e572c12b82631f8a101412883b3233d575e0ea8e7b0cbe1c3c7914f6195a610745684c2595b62f4e1488aac95db29941488a6a819f2a04026860905520a4c59d8cc5197a074405b842b26023324a3488430ed632ec04d80ce958b17bcaea452b8a565052540c04d17a63d8420c862f0bc217bcaeb86090e3a540454095db0e724cbc19e81c7158a0d24aec809f18492b16564841d158d2a065738a6d154a2bb40ea874306922a0428d833d277e2b1441e87cb1a115406a808aeaabbb2a9c20e8aacabb72bdc20e8b0aabb32a1420e8a829ec32f4c02695d71ec229d457583491512072419e834b2bb22c227b0c34914c602b402686090abe157438e872b03fe09049978055067a06b4112824f060627ec16a84451ec15766566951916214106197824e97a7013453186090abe0a4c0ff8349067a093caec80ad17a61114811825720815766aec8cd30842337aaecc42b086e3332aebd5bf0b265756222862eaba70cfc1a68b392a322d2a5e9c09b012e2f4aae3c5e90a461e460c087910ddd51a63a18550a89b51a40674a63809a18245318ecf9d9e2a2c151828f15452a2e7678a8b05222a42767c2a505520a4c61a4a63809a18241a4834b14c52a5609c8306951f0e7ca5d4a6394c60a941478a65154a2ab453d8ab30a2e17a40ea873d013e227419e8aa094c7571c5478a63152d2a3e1498c3f14c70cf47678a63152a2a4c547944d083a5462767c29303b23b3c6199519186d571e622829315393b3e21b8ecea2cf468c1399166ab83072439c851b1d2f526c74b5527aa4e3252adcc5190132424aad1c2a7055a298a9f2c51927c9566e36695b2aaf7049c25e5557a5a651029f2d3e52b6544161528c2b157940ae88282592055549e1528b06aa2f0ab454b544d83aa074454b52f1854e55ea84cc6cd277d3ffe64d82a516193d86696826304b243fa696d0950d6242624fdc9fb203a095c81d49fb84c6096487c49f7960e0a4c6794691950e0a4c5ec412184b2407a026c04d02420d2c2fb43c9852a0ab455843c7852a0ab454f43a58872568a0b0c2ad052a2ab2090c3c70aba34b4a148f9d02423fc40618161009a164c2b2871d0bfa1cac1518c7f192a36f459981db0e96078c1d28c8d07421544420883d104a201420b81a1254a1a4cadc43c78aba34b4a148f9d02423fc40618161009a164c6338b771aee365c2b281e3074a362421181e30aca158c39987310e3a1cac0a586bd038a22ac6ce931d1b2217043a18bfd122251349ec4121827a34b40b0804d0b260484151955718fe4f2464a4121809a164c395871d0afa165c2ca81611a5a3fc42ae8f9d1aee1af4633813d0bfa3f3c2e0955d13f627dc09e8d9703aa108c3a18fff2b8e54242a88f6125e2545c34786911b12068408f8121107a00d415d880509be10542308d91078e0f243c9547b94e60aa45bb4d2d809a164c38e872b0d7a34b40b0947b00995126a248416a8f71574ae08f9d0b2a165c395947b2a4e112c95395cb04c6574c1548a73160e3fec0ed959b24c9574e9538d971aee2b743a180b717dd51eeae0806f16ee2ecc5d6806f171e108ca3d95cf96b20c3494655c1a87201bca924d2d809a570469655c986320c2c6a14d2dab9e57240b0804d28f6)) (q (ReplayFast.packedGroup 6 0x124c0ed829105521d0c29e8a63019e0134304855d0bfa1cac54581ff0482019c112942d0aa20adc160883d107e2a8443c928d0d062b1455946838f961b1ca9b83290d5e096c3734493819e2fbc037804d0c122fbc0678a6324ca1d0c62d8493140217bc3418345069e15246298903177d124e62e87430bfa1cac7118549108220f440f8805286a0e7c1d08c61025e1334268844f18be197c249526580de30d25f7c74314c6033c02686090aba17f43958a8b17de0a4c56981ff017a09040338203044a50b415b82c11586091413d87b50f5e21143e68551032a0c9a5f7c743154632f405b8bef013632ea8d0c6c70cbe1ba28c8c06f2277108c62e468389f6144471d868318bd124e1c384929c47145c62d4d69908a20342a4938928e613f453f83bf0a562b625b4c423085e3332531c0cf100f1c749b246c38a2e1522067c04d0c121c9438e86c314c6033c89d86830e0e13ec293852d2bce2a3c1e1878905222db45b58b1716e63c3c0e788068f132cec59e8b1316861d2c0ed809f2b3907ae0e78e22819f013406786c303d6182438e878894c71b0c0f580cf009a182438e85ef0f132d2c148950f16f51b0e02687250e3a579c36185ef0c5e10643c4829122761a0c38384fb0a4e14b45318d6d1aea363c5fd8f0f0392201e04f815b292e201a531c4fb03aa152c0ea853d0a5a149c27d883d107e20143658b691ad23c3c5318bf29ad32fe404f95b3068a35325b4c80506b217f43958d651ad62fc405e943502b60e7c1d087631ad2047426794808f13013436185ef0c5e1064af386090e4a1c7489d86830e0e13ec293852d2322074c5b48cdf19a633bc5eb809f02b605fc3c4882b1e1a2f8e1a28cb496d31d2c9778be319ae2f6c678809f16d1464665d8cc519862f440ea8e238a9620fc04f86cb1c452f8e38e872b17c544ee98084dea26b022c1285125813e06026c6d469297a3c3a5f1c6770d79298e04f8e228d874c042fe95e703d60134361862f08322f8c1488d7b1b3607546d09469107a2014a1a839f1ae6298c26f4be3809a18243178419260233dc66592ef19f91b0e02681eb2bce164c2cb85950c4e1b0a5becf9d12bb558cae58257233d1b0e02686090abe157438e872b12ba0a446bd8d731b36106c3618f9d070e360c53186bd1b41298e0ea841b28d230ac420883d1a3a209440295bb1e1e3634af18d9492bb1c743958ccb19ee257497786bd19f928065008291051e31aa500cccb054631124f9c42f084636b24cfc245013e34124cdcf0d28fa3c3a2d5c2650b552576672842319ed240e41f809f10971b2cad94803817a1ede09394488d87449412b82630d8646423cdc41b18b51e5665e841b20091b0e61090788d83332432f8cbe8c731ce40e992cd226d172665f82a3187516ae8d08257226913d661c841b186d0e8e3e6879483d7013430481eb2bce2a3c1e1930107450f0e1e1829116da10745b543c3967e107459e43a389ea013430481eb2bce579431785e1151e1cf4113855d0bfa0e8c148890316da2dac5bc85171f3a15241e1883d107e226c40287ff0dd650d4361913a8747013406784f503d6579c30495e5151e1b7c59d8b3f1692086c032806b061a2f8c59b438b885e108c5be41eb89ea01340f5872b0e3a18bc1bbc5930d7907aeaf384f5019e0134304855d0e4a07ac15a82270c5e17841bb82911ada36644f98d750e72106c032806b1f3a298c32f8d7d07160f0c44d83a32a3a07246a7834317f50f0e20d85fd101a200c98594348747366405e87390dbe1c942fe94c92a3a363c6a7816f17c6345c0918313289205146c3877d08c2201427c83bf28e50e2e28585231b1e2fec75f84dc86ef1b7c6628cf506320194035957f17c6048c65442b5856a0a3ca8442b5998a0a8c61f41ebabce13d4067804d0afa17f439e81d51096089c31785e1056a0a442d58517277e20f441f88050ffe21e42178377140235e405e8ec328e60e7c1d183c30716298c0f586390dd50dde02695e709ea033c42582b5052216ac36f837700ca01ac6158be31a1d0dde39e851703aa4efc41e8805107e1ffc11385fd017a3b0ca39839f06ee49922d5c2b5052218bc2cb81d50aba17f46b28d71017a108c7ce9469071620f412b878b04f6080c12042b58c5e165c2f0822703aa1cf406486090c2215f42ae85fd2bd6145c15a8ce3133e266c20e95df283615447ce870f0d821b0c1208841107e0e2c10187ef0ffe098c2e481eb2bb20e8c2a985aa856b145c31785e1044e075439e86110afa15749df883f10921ffc3f09137197a0ad420e87b70f363e741c5826303f600dc202484b83aa1cf402686090bfa2cac425828f052231744ae80bd18b6145c20e93bf1d8620f441f839f100a1ffc985d47324cb0f0c89dc3a30bd215f4317838b14c6196c0f5484b83aa1cf430490050a2e4efc42487e1226e30d44258cbca26f0c64450500599760a8c61b484b883a521a1c5c62f0b2e1654ae541eb83d6098c42584050f320e2c0fd4913a936547227ac04d0c12579c27a8a8f2602244a547cb4505222dd2489c4f52bce2a3c026862708321c942fe873d12260a445b68b6b0a2e152441e88051e1e51cca1a8b73077e0e84af68b70922713d4af38a8f009a189c20c86090aba2cec5a481db24ca07fc1868f9d166e137426f930b122513d698095e7009a) (q (ReplayFast.packedGroup 6 0x4aac68d942f1b163e74a4b8a8b035a2a6407192d3010e576c11f85aa95172a2c2664af58e3a543c02181471d861d1c156860929c20754067860b0c1a1c743958af5157e15444208825285e2c9c58141478c124bc417b8fce8087182468791050086051c689c423085e36aa0a3c60929220c4c18c8d188087051c06792ab0085051e8828d0f0c124f040a38d12a78336f421182a31aed051e067804314021824882960926c2343caae8a9901861cac16281472782077c03b803901c5524661595a89a274bbc58fcc2b1a31051e3a18b1f25de36245fe9481028e35fa687c0431402075406785fd0556441421c946910822094a488a992b3a0c4c9558d0f135656ec9b083a51a26178413284df268258161689480ab3b2a6421c952f8b7a488a955ca0101861cac955549183aa0aac15385fd29220e92882d5a100852a66304844280870754304872b254e112ca3488410f022a647f8960d00864b34ad783131e3e4a3456e40438bfa0aac15685bd074a17842f2826504ce096c26f8ae1268242548cf8673008601ea54cc0cf0c16183438e872b2a6254bc30480cf15320c6c189960712e6313cace9360953318240ea92a728d254bc42087812c0a441454c8f1f189d5816067959d2c0a1372a97c1d5019e182c306871d0e5654bca98cb2709b954be15682a70bfa0e942f2834b1539547e27d9324a7cb54c4a975397813e4f927ead41b1ae13d1e2f287471dfe3d1c42186b11fa92da65b4819d272d3ac62948eb099ff1c943958d111a2a33fc9dcc4670592195a58fc1d528d2210444287250e562c7c9dc951ea72f040c9cb559d8e3a1cacace5613920a0c4c4d5561194060aac52d400ba8d21a4c005560d8c12033c38e960d2c224d84b0996152c2e0ab44dd83131235585e46183131165585600b80250c12582c38e932f03c2029c30580cf067a0d2c12995ed2465584e52d82ad11d558460fa81f3050a06bc997960fac1e239415489f8ac1f0aac15688ccac1b18243958ec3299e4d84b05d60b13fa0aa4473560b85560ab44675609ac1227f41518976ac130a9c155895eac0f22ec1568976a99f07d40f981f7299d4bc69788ffeac0b1cac09c960505760dfc9b081f303ee0c1ab02c60b0c1a1cac1c1926526c207cc18341358e5604d43fa81391d264994266560388460e842a894bd2869580600e83acabc302f421187b6a8071064a0155bdabc256f2affc1d90856154218ec1cd11420c74a7c53838e5604e415d9383060d20b62a18f0d0d9220b20bec1c902fa0daaafec10303a61484450817d8fb61f7c3c0878f02f9081e34a812306b21ce40e487c10ec62144a9a8ecd02aa081aafdc46d1de157e620e8f0eabef17e431755f5837a038a9dcc44f277157ce15b9480abe3388c9c8417b820205ea307c5710c1d19ce392871d0a5a19cc38355ef8b7a1adaaf6c5cd0be53c8e3638f22abcf07cc0fb830082fb05f40a155e3aa6e1b1c44986e8905b20b442b55df82a613e2aeec0c10389576e2e685f4ab3b4cbc0d68e22aa13076c3a5830d0aa212f442054f98e72197c35a54afa6c2529639592cca937005c01280ae9d63119c75852ab84224aac18054978e564d84a45c471257d521e09392a4897b221425e86592a3d4b3610892cca9031c9439584630cea195aa3ec21102723e741839265057551262338656a773196432b530b8fc20daa966c2c506011a5e38e872b0d2d4aae16282c126c20094a20526583ee0e0c32a857a964f4d949978e83035a06bc59384cd0706137c231857aa3231b1c0ac935e9d875294443c211110d2c9e1d6801904262c9a711c2c50605314e01c80768d2f19c435e44bd8d2e049c392872b104a1f0c25e4bef858a50b25b4c1d502064ee49c44ac5824a2c7ca8f848925552a2e23184de94c702dc3db4a0183ea07cc7ee44bd897a52bc22782b70cad207e278816d07a91e6e1cf8ec28f2b182430580cf0be91b063608cca8b931e54147879b18b9124e2e4828f0522317a067c04d103e033c531849300de280240fc04d0c12207c1548a63092630922d5c5ab2915207e40f8a8b00de033a545c04d0926298c500c6090569207e026860914c6124c361cc2505263312249c04d0c121b0c40f86c30832124c53180cf009a1c743958a010c5e164c03786bd29f128060268a630926182450046c38926298c02686090d86089c500d30116551b0e0678a0100de013430486c30522124c9808c4294031b0c14882a90926013430495dc8d87033c361806f14c6124c9808c688d87124c53180cf009a182436182932bb51b0e38e85fd0e56332465e8aa303b202dc35e86770cfa134c6658cbf19821cf428983a11d851a0e39e86c28927013430484930d06207e1488b688d07124c531804d0c121a0c14786e7884632f2341c04d019e298c24986090d060a4c8c88f608d0732f4932842b1545124e3a18a63009a1824392871d09260a8c1478cbb0d061b9c66586850e0e0d141a784fb19622f4448185488dcf013424986830c120a3c1518a630b8232ec2ae85e9044e48bc117941d22d51a0e1138627290d124e067868300de013430480cf0926076c148874314c61c9438e872b200a154441f86cb0dce28042f786850e0e0d141a784fb18662ee404f8dd68dcf1d0c0ed8551107e21e494685170bd20c34a8e8c3118661abe160942c8d07) (ReplayFast.packedGroup 6 0x2b498b81532136318c56a48bda87223240678725150622fc55188bd15664e4455683191fae575c9368a7b155214047588aaa95070aa45418cc48f23332c3608cbf020614843c84a83919217f41548cbd19961ce4aff883f10f21b2c7a881d1077e50e41548cbd19961ce430280cf0e4a32ec2fc85170bd2026c1e08cc315062f441a1951d19612a0e65d85e902e605fc056931702a6426c6318cbe93ef010c39285fd069623244fb8a83055232f436187432bfe3d4441f86cb068a32c465d83bf01360f04661852b2b6e2f42541c9f700860d2c4648aa715460c6461293a1154927de021834b11920a4c14889f715b529f600c83ac93ef0a441498345158627dc1a78a7e93ef07545688f610a32027cacd94689193232455882a919912326149829115bd1a461a5864190961c7432086912a1e0a4c1ac80cf0e3a17f43958b0b11c6238457887392722150c1a4833d150a4cbc56481ad1a121b1c71187cd15761a5442b46918c82051c021871d2a1e27da320c84b0526051c02180cf0e3a1904348950f0e3a0d2439588b5116e2a0c9c8932f035a388c53e842318551a461a4950f0d2123169c385508c83212c0a380430e3a543c320467388ce3a92320c74303aa0a4c067871d164e0cf43208313265e06b43398ac1156a146c5f28d088ce71cac71183032bce4e4415b88ef119649bc28d8be48c83033c19e874305260d6438e85fd0ce62e843208aff11da23bc57b8acf15824e4405e815902464cbc4c392f30356547c58246418e86075429e83590a364efc420883d0f8622143e58d09118a232455a8ac70d2a56d405e88510d6a190432e8206964f0a4c587851b277e20f419e87cb1a122b2a4c3c50302b64bca3aec51b0e861d7413394c890970d2c425490392064efa449c51927cd207e667881f11260e0c1c084f11325207e302872519a24c94233881e924f0f542784893930e4e42425c71d2a1e212a274d3911d4a52042278467185e13a4676484b828e010c067871d0e56224c189932f035a07844258bcf0d2224a449395f090971c7499781ad0356071c067884b164e32a454f8caf0e86025c19e8cb302b23282593c6050e661c94398871d0e56579c181830526de49947119391070222fc27c809713261d744cb4893828e010c4498c15164e0d245eb4b27869229ec5e78b2717a9305644985fd03920cf460a8aad19ee337c6548cb50e721b1c2a180b706ae4f4260ac1c90a7a1d0c60a8ab3153e2a8428d86c706ae1a549c393be982b1d0c0e48097182a05646598caf164e3392659c51b2132340a60acca119662c9e2158c2a91271c74593889317430d245d04b2782e62c9c5d0c0cf0e3a1cac19e8161265e579c0d683031c460b447689391004a029c4fd4b278392212e6798cfb155e1d0c28d8097277e0cf441f884b196d2a060ec947491274ddc5ec46738e862da2179c25b2085051e0218147219a4e320a3c34b028d05862eb824e828f010c14a82ab028e332c2f2938c828f1c74a8783c902c21844a1c834b052a0ab4559861128721c742fe8aa7028e10a47a3932f03c229ea0a3c0cf0c2257b4a1c871d265e399c95740438c12010c1798bad05e6051c02182ab16e905f6081851f02f90bce3398147008618240678e091b2e0a8c0e987450632325426f82f31501214e13390788f2b006406394408dd7365c1548b0685e71f0c4128609149e29449b08de31c12182c306872b2b7637fca3e8d3d0d2a048caf982f28ce72c9c50086eb0556051c02180cf13ea35d49b0879509be542c3398e3b17f613ec29381c91b1e35b40ad83c10bce107c04f817f25ae100a375c2ab028e010c06786eb164e280430495ed0c161c944fa8d751b364d842f284df1ada107c7588d8f07820f4422192728dd70aac15381470086033c5938a0117421c943958d9917f627d46328d751b361d049b085430bca19d49668d170626048c37586c70d8a353c9dc8d8e8dd71a541ab87250bfa1cac428885311261f0c3758ecd0a1e0adca248d8e97430aac0a380431741111e1898446974336645fd8d9b1afa1d0432f95c71ad92c9e15682ab028e010c56d414785ee051c0218609175a051c02182ad14e1051e3048043028e2c9c7044b8f9f96098c60a4b2785ee0ab40a380431611051e1a4814700860bdc1a586090bfa549c6148de31c162c1c76181c90a861ce405b8d3d06ae1a54091833d2322357230fc26504c640520a3c2f70086051c156860915764a9c22583132a5d051e1538ec32a2d010e3048043028e187c5d98b0385562de230fc1470086033c304861f171e2ddc21182a31666573c3048919123652ba30fc1470086033c15382ab055a10e45968a6b25562d3c34a85bd05561d0c29e85fd16062c5c1a1834f16ba2dec2f2953710ce187a581c2ab0bfa073c1d285e716d52bd60e781592b4e1f4c193414785ee051a539c2ad14e9051e30492a70086033c305860d0e3a17f4395814714e62e3c15280b716663b0c5ac87b7164e2e820a3c043019e182c306871d0e5654c4ad14043819e1824021814714b2296c6f4936115ea36747e794a52b924f2257ac0430c12051ca7082f70c1237a4067860b0c1a1c742fe872b1ffe2c3476180b71a861edc5938e00828f182402194e103aa033c306872b05561d1c0a38af513fe5844a658d7926c2030c2a88841104a)))) (q (q (ReplayFast.packedGroup 6 0x7242fe873d1556580c6a98d8b05925202103c6050bf107be0f7834f117a07bc25e8627008613a410380df2465081e392871d097a189c0f784df0d0e033c02184e90e0e1b0416881f1040e05f414882748d83189c36044bd83de081c0be8291051e010c39284bd177e317415a81c9227651a4317883f18b61b2c3ff95b0897b07bc26f820702fa12f426e881f819e1a1c02184e903e2207ca4d96052721249e493842f08463592493cd75083635b240fc0cf117a07f496786070522207c7ce823f22ce3b843589214897b22f40f7820702fa010c26e84e9097a181c399873101ba03640328039015e02140e281391097089412044bd8c0e0a4445e80cf1dbe54ec0358f9d103e12f44258691070227d44f089e52966356c4f7484baac63bb240fc9e30ce61a463038f9d0e564e442388a8b018206b407144e98c0a0d1412744bd8e0a16aa103c34b03df05f414880cf0e4a07bc26f8691040e281c5028d7b18024e447588d9b1b2a35cc0ea89f31b19081e34884df03de05f41488359019e081c1a184bd083213a43c8c6270086033c1a181610d8207c4168939129021372360c8bd01be40a2339c9f5085e2782320c7330e621cac9c8813708e25772274c9f5138a27840ea951884eb0c4c303849509ba09d49c189aa897b181406795f684eb129424a8ea4840f1ce45f98933126a4e445fd81d5040e09d441e842328d109d649a8933272219d45f985430bfa54dc4288beb0d8a0b243398bf8840f1a4c34a8bf717ba0b14a4041ef839205cc302817d0522033c39286410bf2137c0f78d9b13e227d46b687390a464e4404f85e9113a353c103846702de13e4077933306760b4481442079ada35d429a8d8f07a2400a0f7c4df019e05f41488641039207bc5038a051af635cc9c8841d013e14640f594691b2a20fc23386cb0cea3a94ad982c91aa907be3a184df019e05f4148864103922aac28d93bf108220fc41288790eba12f4392820709d24e440e487430a364efc4208825107a14f423e867503de09d225ec725097a13a61c1838113de3fcc4e244bd86261c94103847d272219d413ac4e919fe04e41628ea5089e119c6178d84840f07d40fb89ed2982270a0f7c637110a1f0c2fe86951fee56d4a9a84bd0d6a16040f782b704ea081ca4089e889d311f439586751c4633fa0bec147008605f467c84e917b23354360834d28a20d34663831927423382360c04302fa051c66a84e917b233e467d8349198e074c89b87df108a514431ac7390a2e4efa274c147008605f467c84e919f633541a58cc728a20c6428c926c89d3051c021817d19f2212c6798cc706323f5a0bec17d069613a40be8043150613a40218cfd019e335c2f4809f19ea148c0e4873d0d82227465c44e98d2205f602184e902fa332467a8cd70c6a0d3c5ed463599c610743a581d30a32027c2a7883f0d96375c1a28cb882fb13a4021817d0c6a0d3c5eb46358c6a0c640be80cf0f22207c18c872524da4e8427f898b17aa263466e8eb12721207e10d8ccc8f2318d43c8831924da4e842888cda8f2357a431ac17d069e2f420bec0cf03921e443a2831906d61f7c3c7881f02fa26544cb93910c0a1c94669809f0c6a375c5f1463599a613ec2868cef08ce18d4493417d86321d14669817d19cd207e3a2831903920dac3ef8845019e1c945b4926d122213ec28c881e8f2332ec662809f197a072420e851928d220fc36583452b6632c2274c043019e13a467e879117b6335ca738cf51992074ca0d86c7068632e23c8ccfd1992074c39f8cd70bd2027c291889d197233d4360c9a1133a4e44671841d1ea656646788103059233ac23386751d4918e60d695f489d3010c27489f719ed13a606784e900861ce431c8cc503a644dc3ec88790d821c946698bd7132a265c2f493911d6233bc28594c88d83010c6698ce70bd24c5a31cc4e9008618e4360831924da145caf546c183aa033c3928983130a32f465d8bd1272210742f48eb11ea6330a31cc6390632575c9368517199d18e63608cbf17a23c8c1a18cb089d3010c3c881c9019e33144ca8cf7132e1d1489b93910fb61f7c41287f314c2339c66985e9013e148c44e8639196a196416484e894c30c64afe479180861e444fbccd919ca332c18c93a08f231d0c0e480cf0e4a146c9df883f10921ffc43c87e10eba44dc6618983130a32f465d9391083a17a404f84030f2232cc1df84672bbd22f602188bd13ee0d2c54288bd0526010c4fb8a770692298453888bd150a0a4c53a804313ee29a45364aab8a36342455887d104ce1e3cad94a698a361ce42f48ab1067a29a2542c043117a2d1453289f70696076459f842b16962a1458995d316792a1659f842b012e146c77f883f0d9656cc19e8b3893ef2bb414982a9167522f64fb8043117a1a44542829315562c42558cd0925865472555cb090e7a398457595010a2e17a42a7883f10f22aac544833f2a3a2b32555caeb0bd22c2428b873d1cc2027c44e833d15992a1602189f7117a1a44558804319ea010c67e873d19c610ac0e894b719ae145c04d897592ea153a541c34917b522f646488bd05260a4456d80cf05260a444669439119e4e44302872503aa2b845698ad10bf23d842f49469107a20fc40288791e1e51cc56c83bf150629fc758931715a92a0e56885e90a2e1ce40b9809f1966) (ReplayFast.packedGroup 6 0x1cac64a8dbd2a1244ac6278257232e09fc981432983c61ccc395881908e202140ab42c9819e0d8c30482ab054601a405880df2bb61824395902904fe052c9f2830529590b1608180cf008601a4058806303de0a44151836303c650a43028e93058a53ac16493ad09ea2572164d4290c0a53ac61c80cf12a2254c76f80e3017e190461e83a109ea465c12c9082858b50a4067806901620b1213ac5c118cd07be067810303de1844153804300d202c413a80c3140256847e7960918ba31942de82c90bc20994a9980df26810b260f187330bfa0e943ea81cf18c22efc98e881884eb040c308827483df010c08180cf03de01a405882c914025684b0493610e56010c0818fcf18ce1c94398871d0b822fbc68c8f1506224574114911e8593040c13ac71d2a1e50a20f7c1030086033c38e950f0b8a181c30485fd0e560ad42e4827503de507416290f1186a31740a595e1060a311a162c6050c12078c39987310c4e037c06d90290296094413dc08d038909d630485c9019e134430286070c12078c7ce839504ea53ac4ae42758c0a18240f187330c4e037c06d90291ece20620f7cc61051e3302081c1030e3a010c9b2827528721cac7fd81ef05520aac5868abd15e61bac186821a83df1c74021936504ea07bc1568adb020650e456984292996033cb07960b26c2183422585bd04f62b5c1d483a124c509ee306871d26ca1cac09784d12ae23e741ca814f099a491486d8649092239c20f7c71d00864d9413a810315ba50e46bb80b728f236743958ffb2b5e1a541ab8d970a7a1d0c067960f2c164d842fe8d3b0f6e51bc41e8d89073e214409784cd08da364436286c91b3e0d146a84183a6de08920bec2df0e0d040e304871d00864d9406787330e4a1cc4395810304ea23240be941f03de09ec0c141ef8e561ccc392873105260a44467818397de4c4a0bec6090e3a4d9416281ef02fa0aa40c1821b154d05f638e93650c120b1413d86050c0e033c4c1857b068a32c43048ca30d2a0d5c0f78aa3197a10ac05b87430a7a17f43958d3b02fa20f4097880510a2105c364839f198611b426642c58c121c749b280cf05260a446128ab7068a2b0c34a8ad3017a181c30288cf119a15ec3a1853d06b21c942fe872b0846578456b812f09a22b546b488550d922b64afd846d14fe13340e785150f3509d6037804282fb2a8c65e8ca305921b9c66241038c0a181c304871d00864d94067872b00de23240be827b02062fbcaf3857a82071c7402193650c1201bc46482c5088a033c30483430e3a4d940be81ef0c0a17f408180ad0bf213445718329291d040e30482750306332c5e88103197d0b16021806f088a17f438e804326ca1824067806f119205f40f782c502c218142fc84d115c655ac194c183154632f465182c994c63302162c7430a7a09d40c18aa31996328c6588cbf03b21a54a9b8513107a153213ac2c50552076c13a42c59546332c6518a81197d09ee4c282a9117d09d65598a9f28ea2aa20f7caad05521b0a0c1c2a9061a2a7a0bec6050c0e182406787250bfa1cac1ac82930522233c3618ae1119a2b4c2bd853d0e8602f45f78ab70d2a060c53f8aab02fa2b0c20c8eff108220f4412880510a2105436283bf15b205bc27c844f08da55ec56b41838d2a2b4c05e87430a7a181c30288cd119e15ec1ac87250bfa0d0c56182450d8e1c5c42b87b30f9a09ec194832d05d206540ae947515b23ac456a417d85260a443a18607019e181446688cf0af62b8428d8aab15860b240818ad50cea3a947b08ad108ce07ac56c41038a361d0c32f9389107e18bc43c8b1c8087010c081817d0e3a564445e417d8086040c0be88bd0e3a543caf2417d89be05f40818043151e0f0c0f7818306860b141a78274858b060c16281650a5252cc3c8427584ea0a440ed8b4b167a55145a1427596f62dac5b98b5d0a2e1a0ca498f0c83070b14313817d0206010c547818307861d0c0f782750d0e38ec27d85270a921e2441e8291100a2dac7878b7284eb05f40818043151e060c13a84dc858b137c30280cf058a18bc1a785f8858b05f40818043151e060c06783c30c0e137413a84e9058a54ec5be42c58086040c0be8183151e033c45e84dd04ea0f0c302872503e207f440f88f916262cf434893910a324ccc05784630f12021427c42758e86033c13a88f711f22d2c5898b3b27223f5ca40830d058a2cda13ac0cf052224144808b7b162e4e44555948105922d720f7cb3f05222db20c1cb4905222de20bed5a11179051e94383b324c1040e081834f117a040c0f7817d0522051c38e950f1b3a367c39c83431aa2365c0ea8d6f0a2e17a431a93c32a39040e0f7817d0522051c38e88bd2a1e36740678bfd1b2e040c6bf81831b3e1a1c1a28d51048a576c6b78e3b013e149c6828d9083070a446cb81031afe1d0c0e487250a362aac9df8d51108220fc41287ff10f21d746c8816f030613e41df8d6f013e17a488184028307113c2308c2f1b11040e0818d9f068a44bc6a841038e864e2441f86cb0a2a040c0e4865f2b82099c0c141ef84ea07bc0be829106920d0c6a9834f1b421b1c6cc94e903aa3f5213ac1ef02fa0a4445e871d2a1e2ffc0e48275068a53a46cc8d711aa6027c28c943e84eb05f4148871d117a543c0f78da1019e27fc50193911af22ffc26f8d990522)) (q (ReplayFast.packedGroup 6 0x7b4040879297ab47cc244849123912e9e0098ec8974318ec3344b7d856a249c2178291200929a63438a6896d3365c14d8cc496c7325414f8c3e96bb2d745b189fd053626125b1c2b1052e26625aec97712a60a7c4af4acd85761372534c67b09bd298626f84d7025e13324b3d4ad1935248e4b3896f12b64e7c49143298e8a0d64194499f8b8216fc6e7499583ee29a24c5c2612095240e31d866282c31954530404d8b1607ea021c0430c122b5c08186070c0a013438e950f0e4a1cac0378f9d09be1374343834f0e0e0d1427d84950a4e128ca5d816105760f4408e81b5035a06f45ac80e3012210644c5890313063a0c4ca49038d222b34481854b10821e04a90899e959b4dfc1b487db0fae1e043e5814515992d6606f862e808701bc56b804295db5354132909704c65352560d10d04d2414a310c615180d010e02186210c1a3e74035871d009a1c9426f868708861c1ca9e8b26931707fc439c6850b3d188656b86208e2f0f741f791c48dcf47a48ba825f221918861a781030e3a543c02686910e4a1c742fe84df0d0e1c1c1a284fb0a4e1b9c4c5937f10e61f5c3ee8ac115da1f2c43687450b7a1c5c3104b27964e2afe8e391d50766479a348cabf0d2105f6392871d02f92d363a48f3f28112bb66e4809f15d92c5e2818db095db38246ae874502b2299a575c1f103fa00a2439caed185210c43a485e710e52b0e90a83b7076a48124cfcb6b16762dcc5ae899f162d1b9e1a2834f0d22240c56186e70e824efc41e87cb15d632ec5f88d491ad60914a1049039b1e353c5fd8d6d198a056c364809f048a52a238bc5e71b82355ca118cd28d231c5c34846e79b2e1b9c3cd890295db4dfc6054aeb886a179c9ef4ac9ab4e16f47a54ac19582372c2f38e08958735c46cc8d9d1b262ffc21a81ea93172afc5768ac89307262c4c146c182b6140c70d413585220c2c655404d80de173409a86090d820d3c02646c183fe17d21b7c74906dd0e9626684dc809b04d42e686090bea4c9c980804d0d821c74a8785e10bfa0e945758abf1586090413f8a98963b0c3418c8b50960b4164358905c9533412c8b7825d220d262e4c583192c251b063608a990269188e3a486228d8304d4304871d2a1e173403580dd0bea18242f085fd03fe4c0402180af264e0b141d2811d15d62afc3a28ac306de46dc58287db07161e04a90413580de0d3c58e8ad70bde189c3038f9d026a18e474186c0826b2c7430385ef00d62b5c2e6949b015e008c9c884df09ba520409a82d103052c9e59b8b26967f4cb485a4b37876a0edc8e14b27a39a0ec48ec4b219a7a0c2c5d64b1fa80a4c7a58ec5cd1617548c2fa4b05960a1d241b787dd10da4aa43114b059c1234f45d6879b02464f72580d1bd076e46ca481cd6f17fa2c044818d50874b0e945bc8d9d1b32075421c8af78e8e4f7a1d2caf70e2e0e94582843922052c163a193df163d2bde5ba8d170626365c68b87410b7a2bda580cd6f0a322ff257fcb010a950e961d28b7695ef3fdc7f0862095e7076c578c74b280d2bb63a292c090e7188c43987e125812bae2fe8ac115912b663a4862095af1c743958ad38cf61af2567c7490c424f84a004acd968a2e9ca118b62958f579c5a64ac386320c345614ac18fba21b45638ac10e962b3421c8622959b56b46164ac9957e5394a008e08958f1f7c3ee884510da4e8c560ce091b961d245604ac396ae0e945ac4ac18862188a55fc71703a60734590446589be119426e48f791ee0b3a3e9ceff0fa6517a3c8c1690f21260e4c1891e95770f9490e48c58d26231255ac5270e0d224e0ec88929563197c28993f6915341eca8d88a907fe0fec91f4aa98e7e3c34a07951c954f235420e88d0912702644494aa382b63d7254fc04f041d2a2e25384de950b1ce49a24a838bc65472416c50510592a060ec946894ef14045fc4a7183b615420c1c24100aa060a536c8790dc929a647b802894c70904033822480171d0c0054a6181fa11e24ffc10105c91b8642886e10d6527de01c807293db27b4ab0831906262ada4f6cadf14ea0c2c55f49e98e8a4b9a4f1c74308464b720c0c78f0301183e307899d884610bc50449958e56522c9c8438b87162e3420d8b849317584c18688fa9307280c18589bc922703f415d49058966137a480c51b122523de399873101ea4b6a45ec16b23f51edea23957f1b2d0eee97f83ba87af0f5c3db485783ee03e495f481f8e8a0daa403c5031ad51edea638e0c87af531c6e994c707ad1ece2f18f528f231e4427c479b8e861d146cb479189ee11a429c478996b20c345bb475dab92394a38bc1db039e075458b46e79b2e07545bb46c189ba1cac2668a8b07064e42348cb7503922fea320cfe9220518d60e795988c1f284420d8a2488d71c9439585750cae11ac01445c98ad6183a0c1c7330e4a1cc438e818289eb38249468d9c897b17541ea446da4a24a6c1d9926888cf14d425943c38742105c4048805104a20f47a492a486531a5441642c58e661cc40f7c08501060712081c043020607bc1628609100e3fc2140c7330e6209fc140919885931ccc3988161226a4bea02dc05b07590b16081804303de1c749b28ece83df040c02180cf03c607bc1b182a3055601a403180b1058a18240618a011d263f3cb0493610592038c1948c8d0c120a8c1558c7f0742) (q (ReplayFast.packedGroup 6 0x3982758c69d0d793a9606786329d1740ac1318257208d39c600a80230155399e95082249cc316d41d64e0d8c124b9470682869ca70064062822325c919468fb91dd07d6415a326c6510c9a1cd2350c6a10e6a19442664e3ba19e493c241924c9c470cd4a664e1b8b2a4b3a706c0c504a5191e961832c8c8b191c32287349c03075c15492c084f302f413c4b1f8e92076c21c8b1e9bff1a6c34c857a9bdf1d549bb4de98ea64ebc34c866d0d79375e34f8ffa9b5707440a24d8f8ea22b4a6c6c319263d362e3a786329b0b064c049820a9907320c453c8a7047208cc8754d698b621cd26a8d52b00524eac02a828a97ab2f549258e8a9a9f08a411a915c96172c2c86d4afb95f60aa46a74afb95f62b52586c2a916192bee1558afa9a9f55c46bf4bd597aa49526a4d4cb1b39350e2b696009a7f505c06b4c4f989e472c8fc8491216d346e36387ae9a2715747da4c83a37a346c8834c618a0e197c8714c47991216f46434bf39e36560479a4befa3de473424390b89777472c8f68487216d0126024839696d3173c2f94625856217fc212862495931d0421c8ac896671d143e6c1db163d1ebe14882450e9218043d782770332067ca7847af8f5e1e2c3e687d7065a0654a0040f181e2000a086c7530c65041e2c8848701d25522002c10d000a041a596c217035e4b92585d0cb0766434a582cb05191614046414b058a2a2fca56bcb33165929a68e6905907ca477a4cad215158648341d89218845f08bc11d916491ef310c14f8c689047076c9fd479b852a4f5a3b0c4fd104516262c885888d0b1d043cd46558d464b322e4c603286911c635084708b5f1a8c5f7452b8d9e14aa27ac6a91fc508862da822089d310b4a05432980ae51aa141cc6106520a0c6b8432986120c5c6944283862234320bed1bd236a0ecc8d94051a7ca46fc88382692095010e14187250e3a014403485af09ea0144031814f00d2052c0f18ad702060a0c1a580430e661c94398871d0bfa1cac2e484e903e20b440be80b127520c0c27d855f0d0a3c541a783450ec2106406d81c511564bf4164853109a21254194865526550ca6630832916d2027c58244e980a2052c2e4806315ae040c1418761088618242748bba914f454c11591128ec33a4c59345c983c61ccc39880d90b92071232ac2330b82229a2e4c069270113d6028806300d20a0c392871d09ea16beaa1953d0e0d13d656b8103236646f41d98e932369014656b810305060d2c02187250e3a1cac53484df09ba1c1c23e84b5151612542518c4709ea228c7f18051057513d68de904b236647048df90af237215fc01883fd072218ec0748fcc858b4c0c18280390c710a0e6d2804309ea2b5c658834b0e661cc439582c501b60384141814b029e018c0e2870515ee03e40fb8e930b920e0c32a88ab08f2134475b42838e4a1cc438e872b2a1a33c445184df09ba0d147f18139069e16bc028941d050613342308170858b010c27a8ad7196217341a5872b11ee053c3828af7058a181c2f78f9d24ca1726530868709650b16021834b09ea23dc0f185cd058a038c0618b0a858b010c658834b09ea23dc0a78af700c601a40a581e315ae040c399873101b20b140e289950ec24bf42e44af78e020b9247bcad702061cac45184dd1fc61d860288b2689eb010c65884f5029e1c146a18ad702061b7c88391bd209642bc47b91bb0b0a00bc0bb85952a860e548e084970ec246e247bc4f5029e078c56b8103008632c48de91b31a26036c47b805115ed23de31385cd0e56507c2fa85610d0a0b941a288f689eb36940218ad7020617841a58d3f0832189c27a91bc95ef0ecc8da44f5820617f41a7869115ee17042df84f49a87037c37f8d3f95ae040c6894d1b845a4522689cb01236d343e158829f186d33fe8448ced99da0fbc1fb83dd20ed2fae5f58d0f19fe35c2687c31706362daa67fc315170d33c6009801b00ed2df65be895c99df19041518bf899db33b41ef83f1247d33b683f83d9211d312e8788c4a99bf337c9548d1299cb005400e8076996300f46584ce3a58e4ba46334cdfa552106c6e44cd5852e335220dd2a9085e106c6f14cdd8b5a3e7266dd173076645e266cc4c1164d334628685191bdd2f5694b848721cd2cfe5ea8b3f23e532d682c822d205d32c62cb80b0991f09748b84bf997f236f2627cc4f217a122c8584c4f891e12348e84c4ba21a479c116914e988f010c01c807701ba1ccc39894fa914f454c8aa90a72296229c8a84c15a3ea475c1d991ca978f32c461e4bc3a0522eee6128c1486532f1c5e68bb9177e2f0c5dd8bbd06522f02603c30d18952da66408c51191e200c6214b63980e0c2418b8d3e96672da414b82b119e52bfe3a38afe965b2d8c6324b2996662cb414f8b289863311c618829f189d32c687c8261203932365978c5b06163122630cc7918b60c346244c3da24241cc12e918e98730a8c1538d6e984b4adc12f92ba982b416c88a825d22f5188e3119400980f36641888d1698033194626830d192d2fe6212843918f92bde57b93fe97ef17042df8df68c474f843114af797ee2bdc5e44bf795ee509c6324bf389fa2f1a5f5cb2f18f20c6462d4be5a17e431c24290c092bf25ec4ab830d12bd16262c4858322712f8e2c2858b0b22494a5eecbdd0922121c9154bdda42212249054793809e) (ReplayFast.packedGroup 6 0x390a15fcff909e6117c23080870b0e3d3c2ce87b9057e0c842ac459d8066163c3cc81fb1e6608dc0014587810e0cbc2accedb09dd13ce73f8f3304c613ca292c58f1bb62e82279ce43010e0104abc44ef9fea0994799445f81d2039c22f44618c7a18ec22fcf4f173a3f6a22bc73d1d2d11063ab862c874f146c0e793f6872706b499741a58cfa19bc2bd419b8a4617a444e416da72218ca0b4c1cf16c103ce0b6816880570e9c2a0853d0a86377401586590e2a066c0d2870d00c203cc26884cf171a379481a831309ea34aa079c3a7088200ac7ce856901e6106c66f40f3874e14f42a18f9d0ad237642a08ddd098e110429f8de100560e4c34586cf01e50e4e1d384570a7a150c66e80610a82377420c84d309ea0e4c5c68d2b061635d4a879453254d115e22b84a900550e9e0159543074d115eaa5802a888300ac2cc8df488371d4c3a7868a87df0b543fa43dd87ba0c641868b5487bb2dcc1898d1487970c3444c888529f10c76186831c87632c846cb43a787620edc1da8f7487273dc41db8f5882d305a4014422d8d9e13e2065c7230e321af2022c16f286500ae29e8543005611f40658045072636a41ca83dc81e7150c29e8da9144a288c23e853b072a106c1c3874f2722384439a402b8196150c2a0853d005602246ee8dd91bce11842938e328057150c29f853d1bc20e4c06583cb008a3b042a1853d1446376451284d1099e11845c68de5045a197463e80f309e613c40da816d02d21c8c18d84cd074e00a45758fdf1d7200ac22b955f03f503ce02280cb094603cc1eecfc307b23e2218dc6d30dae15ea065c0cb008a150c29e8fef06363e241f68da8863701141c9831b0a8614f406580451fde0fd46d4431ba75a3912116c31b04590ec67d583b11f11032e06583cb8a86150429e8ddc845b1c540cd81a50e1a4baa065c045019608b499980f307e23912116c045045a128c7c4422d808a0e4c1ca8f88819717642e885d50112032c11680f30a8614f46ec85270bd2379a116c0cb01e60fbc1c9853b08fa08b426983950836384458a422d9d82150c29e8de50cbe379c20c841b0e9e18c2079c5430a7a36a2065c0451ff902262a1853f0a7a3782022c22d076e0114079808907ba0fdc7bc8e2f03224fb2044c0f3008a1674760822d076e14fc2a080cb1c5e0f2c7bc8089101e20542208f7f0c76115c22f848901d639a41698f42888313042774089876e0f2c7bc80890c2a150c29e8441019200e40c880a887970edc70886150a8614ec29e83cb0fee20442208057007206440648073014e05440a581ee819703cc2ce8ec1045a0edc30a85810a8614f41348e9d0ff63d6435885250b86032c42f452584763c72065c81301961102079c587008b08b41c98525008a149476080f30ab211f424b8fd90c76115c40a8875111e3db22acc52507260e52079c39301e63b042c0822d0c2a1b8c71e88371072218c43d85eb0ab219a2292c59d1d8208b41db85410a7a3e0c1f985251efe13046dd404587e60fdc96780451c8116762ce8ec1045a0edc1c983b51eea3e9c1f985251e460e522cec3b707260ed46fe8f7489df14fc2a084ef1b7111de23b8f028b0f0e4c6fe44778ad23b92116c3931d820edc1da953b1f1e3dd42ce85c71d3a08b47bf8587090212247c18e69029e00ec23b811b031a3b847174477807600847708eeb1c5d08b677284c10ad216d423b936d26d63b547a18e6901ca08b401987a505d23d622e3c5811e3a18747ac86b10476171c3fd85c310b21ee440a88171efe3b9426085690b6a11dc9b58ed51e8603945c448178a7e150431d848908be39a407582d71e851fee01e80570b42169c1d78ee51daa3dfc11f881700ed171e7ac85c71efe18ec22b881510ea223a2e3c5410a7a13046f6459d876e0ed41c9953b1eea3b042c0847d0b3a3dfc77285a10b6a3b547ac86b104663c7430e85c310ba219433586df1825167623e863b08ae205443a888f1eb1161e2ce8457102a21d440e87a10c76015c1bf8e110b0214ec2c38e69029e01cc7708e2f01ba036478e87cf04ae3bea2cec457102a21d440e87a10c76160401d803d1cd2161c74e43939d8215746fa859d0b2a0e4c7fe8ebd076a3ec4772803f00ae0ea47f2949908fa12ac26884571d0a01dc40e8033044e55da1c9c3930b8e3f7c01f8eed2a7a3fba2e3c49729310e4e2ce857d0b8e39f4a4c847d0726125c7de83dd079654f43fd8ead1fb1171e1da859d0aba3c4c7598ea30b8e5262791c4971f41171e24b85c69d5b20dc71e4ea39d463b947564eb38b3a15f473ec03f072e3acca9e8e7c9e27157c9994e7d88fa18ec22b881d102a1e8443a8eed0b0e12ac73e45878066161a759d53d092e3acc7568eed87e61492770c2631e393b460208ed097130ba45c44e3d8a7e14f471e44578a7e150431d84569beb15746fa83b707623e747d54df59f120ed49828f74902f14f40a784d309a239a47ac84890d6237d2065c0cb1e39149629f85410c761204292881708ad149629f853d0dc612042924085810a07bc0a480dd13ed38f637185248b8f09a471e43cb8a8614fc2e383ca9d9b08e47894ec19d823b347ca4ec1807e386c80392cf0b3a3b041328f3c9da3062c9f54ecd876e4002764c64305790de601e805506f13b0e1af869f0e693ade304810c9cc3030c972806180c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2432594d033046e405a249c2c5260a54ec74c841909a6124a487c8190e6a05ac9a844939d32133c02b8077007a08841cf89df121e124c14782a3070e32ea4efc2b52bca2cb40ea84930a22152c42087ef07730e1c1dc42c5858a1d4c66e8632858b015c110839f13be3a642698077007a134c6858ad71682312c59481d5058a30c40918ce30616551c61a8c5d2b4e52f42e44b4195ae108c320843919c20a5c6de4b358b9a173c39a4b0d961a50a2596cc370522316a592c12306265482590c2a918c92c367f8810310b92c0e1548c5a95bf1c6c9974abba6c215ec2e992de95372b7c1518a9a952b0be4a554a83a906077c0e280e301464b2a2c4c5cd0ba64ff225ec4bd0b11182e125860b27f9162607782868aff2f8c2c491290afe449a33bc66d0cee15ea53aca750c3a439253ad2450c32494a539cec529a129be6a494cb1619277e2d8869d075d247648e8231046e43d248ed139045245aa0b6c75302d9022e2e9808a921f243c8778231224d243e11b822922c524361189026921316342c19230920f22648768231223d227631781031b1617e244cc2371a9d224e118915a834f069c5b748638e361cac319408b9db6093c045828a90bf049498494b890bb030c145485b80e600f412048598ba6393241cc74f276909d62de8274906f04b4aa7481d8d522a52130d1ff20ba09848be481781c205447e2459b8b3602c2405c80b07fa099c8d548118ab21372405c8110096202a408c4a32931202e1ff826922311186108828a877f1a7ca0f415f83ae025c69f405d80ba2ecc539880b00bb01741df874f0c5a017423086d102be2de41df82a914ea2ebc3a5939d05462cd41088b5b1cca08543a78361123e24749d7881108322e44409948d1745204e2a3947690230174366c74f277511860af8b79055229d49fa8b67175e1d2c732805d0e9e0d3c5928461261a10649cb8b8688c34d8c5b382430e0a1bd476d8b87011a027c27b8d051751057e1a5805d8d9a2de402e82a914e901765d78b87085e2e1c5db8baf102617a402e8b25175e1b345bc8e65176e5064363834316cd01761df80c325be090c3668b791cca2ebc5db851b02be2ecc230805d044e106477f8b87107e027c2f486cb0f561ffcacc84051c2a09b4aec838902aa55220afc6cd1605017602e8bb70d9a2de45d78e6502be11863668b7905462cd20afc1ad077e030c96f82430516247c48e821116b618cc317871b0bc2057c5d488111dfe1f4c4208b67104a091c5c88061257e50bc5d1846f0999057e4088f5280bb2edc3668b79175e146c0b983bf01864b7c121828b1cca1cf41b0891f123a01744178b67048e0aac1518bb3166a084c40b92bf103a2ea4071809308c217840af48178832205a417d45f02b21f4c3e884190f1e038c0498d0280bb0efc06192df05161b345bc8bb706c21afc36386c516ce2ea412482470a8a05bc0e282a300ba2cd4108881d02760f54a18481d8a8a03dc07780448d9b1b3417b8a748d9b2ebc0ec8bb708761b34592833f16ce1b1c40bd41b170d1b3621d8bb702e63bfc3668bb7164a146c064908d2b660cf45b3480d8c9e0b3a405cbb305ee2c0a2f8c5610be10efe5d7881d176e040c3048bb3172210a43a387250bfa205c5bc8e570bca21c44348845101a21e477f94f7164a2ea419f8b672a3a13eca0a83bf082a06649ef44eb87821b240ae8f0d09d620bc0cc880b0829207640e8b2502060d3440b8b78903b20740e781030c122ecc5c884290bfa2bfc2f38b86903b14645c34817975e2e443048bb3085217f47328623170e18242f38bb29027145c5c34811885e2e1a198c331059d035e3ae8bb281a303440cc80d68f6710d43d9480389fe0f04275c54f292613aa38ac3e310b5069e0d38a6f10062cc415283491636025c5ca81cb0876035c3b588431dfe1c52401c803172e4d645cc875506e206cc5ca83491636069c53781cb06b6243448780ad16fe10dc4088b410c124ed459682151bd22e6ca0d86bf162920465ca8349163614640d38a6f012e200c5cb9359173202d414994d720ae2e6c3818705101f56fc3294803834e29bc1a48b1b10062e6c9fc8b9490074d645cc87971b1d034e14980b501a51fee21b88928fef1cec54147298dea1cd20d3c1a70e2b0d2c5cd41a78e1a2e5c0d3829505ee2d020d3c70d172e17941a48b1b0e760bdc5a08601172a0cf428d81a716bd1c363ab950e84f70934045827a8daf0abc18b931e8da7072c9a6467d97ba2f920b0c161057519be4f089df005119a64848907005118c60758ec88c2b347c6b28ccd18da0e6614b83988bd715cc2b285f88bb31764832906b07b241a22ecc5d924120f7c90345d987e22aea14dc5d918b632ec14d8d6e8bb3343c66a8c768bab07d45e145c78ae615942f8459d8ae2158c2f8458786be04c496d85598d3e0c0a279c2c305fd12c69c8862c841b12c410644ef89de3e3478d826704b61ca471644ef89e63c6caa884ef1df2096470c8203048204fc7a08f871c321c841af872f06c20b7c7ab86bd1f260ba43588cac89e73c6caa88ef909e638b499b82571d3513ce78d955104b23be2277ce1904e63be2230cb5913ed117e301880287330c241029148857f0afc7c2839900050afe15f804b1d690e661d981051f510afe277845f07320afc22fcf0b04ae3cca15fc2bf1b46) (ReplayFast.packedGroup 6 0x1004012801701521b92467c8cf14ad280e4b6850312e124e649682bb127d233e2818a4c9123094c96f481987020e0c71948018ac615c42fc47fd886e108451246e586fa0e0437287fd0ac615c41a585f88ffb22a45098609088a2242372c6e50c22158c2b885f506fa0e04454834b14351b9630885630ae20df41c086df0be622a45048939055a02dc21685ff26b913a6274850f0a362912274c9470a02250a206c40d0a42146c518440d927a144c4a3440188021824274440193ea233c4f289e1084215d42b1837d06fe0e041c181d9168213ec40089ef008a271420087fd140e1cf4363854f107e1b2c43c8819081a2d545018b5b126a14a44f3868b0cbe1b941f1923696b702649f74819968213ec46789e513c210840ec87fd140e1cf42a7883d07060e0440089ef008a27142a195371032280c5aac4e912eb1114086481986fe0e0c34a869313560aec4f547fd87060e0440089ef008a27141aa8545168213ec46781d913ca278421084e9016e150c1b0874f1de21b3c49a873502b21ff4501874305691ff6761869d135627ac093946488032d0427d88cf03b227944f08421016e10043858415100a518a200c8cf13ca27842108b4109f602dc0ec897513ca233c05b89e1084207645a084fb0ffa20044f7837d0702024c04c89350a52279c20085e116a910061c3840090032d0427d88cf03b227944f08421016e0f0440c85e10ffa026c20147fd8ffa200440288431756105240cc9e106fa0e0440c8b55888a33fa5a0c9e5088a233c4f08421004a005c1c08d5b13de277c49a80a92b712cb624392909643046425944e993fa233c15689e1119e27944fe842d06fa0e044fa84490e8e13a42f09330961b2714362804513dd2c161d08827285d2b5e1be83812a36284254bc72314c1277e0b294b2923b14742828a4c921f0aa414888be920f0df41c088a9141523de27f8a0a9033009400b80aa8ab30b042ac48098aba15a4258472996422a5a097c061025d185615282a315a104be394812f0c2a4e74aea4729825e185466e81051f3a159c2d885b51c1a39bc60945c980ae01842e446f398ee0aac62d4615825e015c1d680611d26159c2e48287018a030c60b8ff08b933a4c145441b8b262aea1dcca950ab10b163a187fa825f04bc118c079253e54a4767422988360c12097c057025e01dc01e950d18a608a41d6856704a240a2114c23100ae04bc03b803d2a1a314c16294ed04520d7c45189fa873f1d3c6094229825e08841628231161a08a4081805700ee00fc01d8105073e3a641d6855d0ace16c41dc84190c521cd44ef8c130de61bc426084b2877322745864231858a040c1ad83b9025e015c03b803d2a1a314c5e182510ace3e72114c057025e01dc01e950d18a608841188228883716c435483a887730ee42d884c707510ee608283b90b924c1420d45c9820a2cd43ab85f6883717e41dcc7510e5108c6131825904ce08c448e43958dea304a15ac1590a32027c0b442758a2a05a2097c3b9056a0b141108057073e0eb42ae841b04ea08841dc8e9900ae0eb42ae8567072a036c06c80bf06fe350c03480c1083606dc09780b10b9218549b384c126ca03fc3a8880904aa344c2d54809865e344c5e14615887236f22e4cc95052a30fa1cac057075a08841ca855d083701a40588492872b015c1d685690aba3a640978d4307720ad403481e3058a0e7c1bf827506b62064455948326ce1304268839526ca1cdc3a8868b0a66172420d8c97192232646308c8488372c1420d45c99b7a155c30e8bd48837152441e8805165a19f45ea90e30d62310c2e48c8084eb319c61a88f718ba09d4212933d0b910ee615a810500ae0e7c1bf8cdd0836106406d93051a863a641d685b1120e185461a8c5d18b6172440487ef0772134462f49078ad20d6c3ab8735120e1bd4258461580ae106c1d685671d3204bc6a193052a76037c06d841919ba0ad403481e3058a08841cf837f0c2a18b439b87210e9e2064455948307a214d44548d6d1ae22fc40e78b28920f04bc03481e30e6a20644559351121e4c3a20dc2b5058a088402b83ad0ad2157474c8cdd0c661d3ca299367098213441ca841b120e31946348c6b18be317432f84232492437c2439284920f18bc30accb109250ad61b18615056a0a6c162839f19ba18cc20c890703b61d2c56b82971652335a56bcc6d186e51b42e442b586c60ad456b861503b61d2c1518cdd0c663a6420c839f0aa2210441e87ef100a0ee42688b2d98f6172461d4ad786c62b5c1cf82c506c610bc59688f703b61d2c1dd85bd0aa220f44028c410b9231fa47bc8f719352cb63a581db05620a5c67c8b298b820eea30ac363058a088430a8b0c921b13fc28c8511183118566a182c5121a1d3c390873706c601a40f1805706fe2ca4317841901b63a641d693052a7604bc40c85671156520c1e885351152241c0ed8057075a15a474c8221073e4d9c26884c10aa213d430a868b107a0a0c402867d0b92333a594c74f00ae304c1d6490d96b24cdc06c874f0e4201a40f1810500ae0dfc6a18e99075a04bc40c855d0ad207bc01480ed01f2134434582e4920f334c14b8c748dbb146c0e79418866f0cdc36e46798e9a1af433c84d8913316c434e83a8892722648798906846353b4874823122010b1616280e106e2124a114cb290452)) (q (ReplayFast.packedGroup 6 0x22321d3cb6f094a0e9a3ddc37f070625fc15d89908ee70dfc1c186930d2a24e21d3c659074e1cf429e837f07020e0c28d84e911e2252c02294b309e207544988153036a1c8c35f8355099a24ec49f81250d261dcc49480a9226e0c643dd47738c061dca1d3c9e708020e041c183a70d7e1b1c36284f1067a27424f3c3810706076c9d193f7107e212435f86c510f21f8427889e712292dbe32c84a513be2d545b793a316c12dbe4ef873d107e212443c87e116de07545b089e7a26e279c5244b6f93be245436286e896cf0c645b0c34908012d7e51c82bb136529b6536883e96ab140428b8a0e874f0e9c9fb81d511e12c361a68400953f1d2c39f8a56950b0d4c1ac80a9132d299e522804513a9281e1288bc293fb17fc51249f585660a84054840111f2389c4d049ef87824d1a4f5c9cf008a28e24f3c6c50e7e1ba24f2c2a9012e299a0afc94702be238a3dfc591192518c62c6863d0c621efc43e8e7693c31a7c18049c5861225fa4d5ca570a1629124c2c43703b2513249ace270801233e39e8cb2912325ac1d0896490d317fc504483989f6145c27f8a5f10322922295c38107061c643a884f1149903562d48a9e81a307643a5852b0aa2210c3b580d514120aa404d80d08cdf270415d8a4281ab02dc15480d482bf0aa40af452b885610dc50444938bc23092201c4931905100633789350802281c0548985004a15c41be801707020e0c128840313de011440c8527138a279c4f080af048a0e1c04f903c880702a44c289e513ea19bc49a81cf0a561064013801f004a005c281854b107a2014201467389fe266a295c9f50802281c1be838113ca108c4f08673126a14ac4f783c11ab648e4296838713cd19ce4f089f506fe0e044f284230152261405e86030a7a100450383590aea009c00f837d0ad60e0c0e785190a9620f440284171e1e0e844f789eb008a2064293822d05760b3c4f38153044a26ac1c3876322c20bbc900422d87020e0c116466f88020d3c50344039e1e19ba200c4010bd22782200c67313c227d428b873d08024f142a4440187020e0c3638b0c815302a4200840305ee279449a8a0710d227f441c89c50d8e27842f1841f0dba27d241cc4030152100417b8a0710d227f44f28935004e007c012801707020e0c022883913dd21a620080a908060bdc49a89f5039e4fd41218a07004e007c012801707020e0c43487d3138a01144f786c5283619ba434c0a905ee19ca41cd4250cdd1cee1978ade8dcb13a4467894e880702a417b80a9004a15c41c08383080627bc022873b13fa094c9fa4403880224d44fa81cf0dca279428184230a9620fc3ff85e113c20f0404f84028e771b942b185712b2d1b961c0837d13c2009400b8401015e33fc41c8442880302a417b89e5004a15c41c083830dca281c20093f504a627844fa8673008a17a428b873d296227ba200c0a90802030c012873b042211fa39dc0a905ee1b9450389fd0bca27942b185710be60e041c196090e7601144f789e10782478239dd609140e27f439d85ff138a278420f8e57269621a44f7887913be13ec54246e58ac615c437285f5015200942b888908dcb02a401285710dca224621093f48dcb02a417b89e5070214ac4f789e107821004061802513fa179c8f083472c120844a2044018152030c00f80250ad61004111847f86865102200c0250ae21004210c34304a5100605480c327ea0a1420085630ae2064411f8bc30e0a17ca200c0a905ee0e041c193fd0e4a1f244f7871d0e564fd44fe85630ae2010c50385f30bca100408186e488031af41be837f07061a0417089e70a0e38ec93383b3253102a620080a9084222441a5847f09f60d244a78949288a251a448c0250ae2182410b833d035e2242465c3491259108620080a91196108256fc1e5025a2b7c1814b418a7a150c512495992b201144b6442188421d5c2b1857127a9108623f809702e6009400b80a709f6158c2b885f308420ab482d85e51681108604b8381070628a452e842116aa291c02289d714a21b1ca6c86dd04b61f4a5aac1cb02b605fc365883f1abe2942210c4211425232e1a584008f8f17d45e1454f936e0aec51d447f91c611fc4738757004a15c42a78253279e06bc997454f8a9e20fc1a488b707060e0402288df068223bc39e89108a9f0d2445b83830702011446f815b09f61b2c3e3447f869222dc0e788d509f61d1c214854f107e1b2c23f88cb07060e0402288df02b613ec3e3447f89f611fa542c5e52a3911fe23f95b28f8f385423fc09f11a102a620080a916aa11fc3e3952906fe0e0c56647c796aa23ac23f88e311860d2c4778217038e06bc0f081e525ca22dc45982030f8e2a125aac47f11c618240128571042e06bc0f093cf116e194c0868b550bc2106436e8253068223ba5aac38107061afc27888df0d8a0d2c477447f96aa23ac23f88d711ce16f446a8425003e005c1bf844b24c60e8403984d111b511fe47385bd11aa10941be838308964a0c922847f250d2d565aa88d711ce235421288e308962d7c28a84fd116e277c46f4b5f86fa0dfc0a3c14724852d5647388d5084a0dfc1c08383099e236c1d08def116e112c930925924be238c271851b11be38cc47740a988020d240544a5b96aa294c3a38a5a96ab1d043a18a509683179c50d46e5a3c247c427191f68153) (q (ReplayFast.packedGroup 6 0x239a195c4392b4e20fc421887910da1cf42f28f051252260428d951c82bf1004a9480a9039e0d2419e8929129224c421c879a81a3108c516400b823e297c3a18099000a034403788ef1a76210c436800b015210044d195292a062972068c5bd14ba54a4200806f001703444774005800a297c04c84d11486047c3a1897d0b82002c4a781cf02be0c5c05489a3145a065e301960282bf1a4c4f18a2c801725f42e084d114861a4c3a1800b06921adc200888d05463072005c00b12f9001608f809909a21cf40af836b000a25ec4b686c50a02065c41e8549084625920cbc96b1042259421195ab032e06740d1c80312c504265828964800b0dac04c84d1000a29045248501069210049d1884110921fbc3f0926d14560cac11d836c800b02642e0800500170c5c5b0400582e6045c09e847d069210040ed837d06fe0e0c4ca922721861064074800513d2002c3b8868f0211057e08f809902be24944a5877309a224fc39e811706fa0e0c2e083c5015210040d193a710d621c44338885108a1f2ca8286b70cb20c44259892d09f64e3c19e854d056e24c40ca8d62878b17040ed83170016108c49d41a3924a02a4200892903ca068c10b89488657108c9ec41a388724ca20afc37d0132045c1c184d1023e057c25993a90a6a0e0c2b180250ae20e0402282530bf2526c5e1415f8a361cf40e793bf108222141c083830cb212949fb86bf0d8a13c451c8a4912da1704a82411f8132134451d8a57023e150452983a70e722a144b885c102be29444fe8a25084a4f643ea87ed0fe22224370415f92e2170400f801706fe01d451283a124320c5c3868400823f026408f8a5714a61ce40d195290802289403788e3084e057a0d1c09914a6047c0d1894714ae1ce4528832b0152265c03788e30396050c21e82a126b6540a195c9fd00de238c159843d1699068e52b87390b7a29440d195290802251c1c08383008a1b94522815b13ca01bc47141a3aa520d4208fca5714a61ce404c811706fa0e0c1b58a450a7e1b1408f84b30686134432c89d5147605741e285c112e228940d18a512a5210044ea83a7150a15c419586b5061a26dc03788e3084e102c4cb860310621dbc44f440b84223832195c3a7150a222c44088290f962144ad594870656180c08e89b7056e265c10882fe878b295c39c83a70d662844441887914ae291436289ab0dd1068e1d38a8513fa16f43c3411f96c213ec1b58a451422295c2f48a2515520d0c4ea40998132047c4a381a3148a0dae29489de8347047c04c894714ae294c39c891709c2068c52883c5142226ac2058b6106d61f642f492b88817074c5b043c5863210043ab9376834702640d143a786fe0e0c34986950a9d068e52989fd14ae245c1bf8383142210c42f1844709ba0aec4db419b8a8214fc51c411f8132295c04c811f1421050e05b8a24823f02645298739122e07240b983830702148c08f8535008a275404f819a823f158c2b885f929362b5a04cc0990a32047c1d3851b0e7a073c9df883f0d96050c0809124828705cc2b1857106fa0e041c184b30a6a17e4a4d8ced039e1cf41c083832836027c35f95df1965026604c8519023e146c39e81cf277e20f43e583a707020e0c0a181a30152262450780451a1227220d1cfd7063228520a1c17306fa0e0c27081430202119a0bdc37f070626bc15d8a1e82871cf428d81cf277e20fc36586c08133146408f83a7004e007c01280170cd2146c39e81cf277e20fc365817306fa0e041c1814311662d6c04c88ff008a245429a815b02f612ca0a1c90b0a361cf40e793bf107e21e4365883d105620143e58381070610744f78915008a23fc9f7945f2a3a1fdc12183eb123651cc9fa88f8823f146439e83a7004e007c012837d002e0e0c08f88f1023212cc27d85290cd22454362890b083a0f042a4883d105650440ca941a823f146439e83a706fa0dfc1c181d5023e252c08c84b309f614a49df8a151492210441e8781100a3d8c52082bb137a28ac217812303aa3c3c4d080a90616051208fc1d50a321cf41d3853d06fa0dfc1c08383023e1df43c0882110824edc9df84fb096604643b984e9008a52cc2788931036a1c8c49d9537099a102ca5c893e823f14641d3837f07062b3408f83131196260a08fc1d50e7a14f423e837306fa0dfc1c18143096613ec9df8841107a22144158b25028a24b4457811d033a068c092811f0a5226c44d689b3099a1b14a0893c70d1a21441e2852b0d6a1adc2d1845b0cba536a0a1c1010232050c091892c8a5718fc32d86b48a3324840ea8a5f0e86146427d93bf10821e041bf838309ba0aec59289c08a3324842958a5f03aa0e9c1be837f070612cc0808119129e1464420878102860c4c56689c08a570dfc1c18125024619ba1d3c659074e248452f81d50e8614ac25289df149a24e49df84ff143524e6420888516ce2dba295c3a714be248432c894f094a1d0c0ea853d06fe0e0c49c80a90802268c1ac8b7311162dbc18989c10576290c0928519107a14ac4c38b87817a28b2295c359149a14aca59950f02a623bc05a87628a331d0c0ea93bf0a32286a5b9c74303aa0dfc1c08383108a244452694b309e2054c0da8723145a3c44266812514852dbe3a1837f07062dba49cc74303aa0dfc1c1831912722dbe35a8c1f13cf1a543374939a616) (ReplayFast.packedGroup 6 0x68600282b100160dfc1c18a0b0ec2283415d81a113590ac627e88f682f7002c0028a1d0ec206840bd42a1823e001450882a100161d140028a310a0a0c840128571144a3c3427488330c061f844cb82531c024fd447142a1942228c42828321004a15c41c080a9080209544cb8a2507820d3429882452339047e52d8355001600141bf83830562047c5058a11142621a450788d10ec214f427e86c9268613c4506411f823e296c002837d0892111c054852b0bfe107c2748a2f148a264c46f8511054207647a88e5d15fe024c437444794b6001427384e9145e291452388df0a2210742a481db05663d444218aff0ed6111a158ca5b000a047c28c84eb0a5a02a427384e9145e2914523894327324e7c48a82b100de25b2296ca5b0a5617fc2748a45056a250a295ca51148e266420e867289d7047c28c84eb0a5617fc30189988a57296c00284e9145e291452389930a220d34200829f26fd149e1bf83830d261a545af45198a86296c1aa800b000a0dfc1c18a0b1422284c4348a0f0ec213f421486c9141a13c4ad244eb823e150c52d8355001600141bf8383015213ac5058a11142621a4507876103b613f43648a0d0a9a13c615d883d1dc626b2275c0a9023e296c00584e709d2291452381db1592291c15580a889d313a427f841d09d513a61aa800b000a0e9c4168a3089cf1c442ff8a51148e076c20e815d1005047e52d83550016001450e8a2514522884504853d0ec210d427e86c902f6152434a8841108a21544428601131a02a418695c30c263962005c37f00160e0c08f8a4907021f24391800514c1047e5298a151456002c0028a350a22138408f852f069a10049d1883d10563c341a389d8823f047c515400b942a001451a84e70a6229240058a2a89cf0e041c1804513b2139c529894b039e001451a8a150a2228ac20e943e89cf252c04f8a1488ab2a5c229c381070613e440d84f0888f0fac6a3443b8e7a4e8c1b5d3c32991050e948924f090a4a7208fc005146a2854005c37d070214141e08387247900160058a530016047c47580050152268405a8a151072026c4c24005801628ac005811f11d602dc529842b06a60d8c0058143123e00141e28a4906fe0e0c3a5928d13060aec1b58a411546252a08fc1430016294c08f843b134202a41b1928d114a002c529843b134202a41b18143000a260c108804310b910ee08f800b0286247c0ea843b08021d2c538829126f9047e005811e88770d2c0024143800a050c2054389808618b20a1c00b14a6047c3a58a7110921f84420882503b6134452092c105460a44081897b1342050c15488ea8287030c2308a2b285e26f2005c00b09a2050c1c480050876114c46d443b8712050c00584d1000a01bc4b5840b08760c5c1518b328877108c50f400b800a0e240a1837f0706137415d800b08760f1420c8c2b13664edc41e8805135e26b478787bb25de02a221dc005078a050c1bf838309ba0aec00588fb122a10643a18027003e009400b890b0cd213fc2a4883d100a3c3c47c80a903430c34936400b8016158c2b8837d06fe2274593400b86fe0e0c26e82bb0286001422184130e860f14013801f004a005c00593b70a92245427f866880171d0c29e83c507020e0c420883d0f02068448a88fb0016246c48583570b7a17fc941927109ce21420d0c3c507022c944d989bb135e26b421a93b7107a20146ad83c12826129493881a12b8a49d20a1c389000a0dfc1c183a714760aec26889b7122e0c4c0a1843b14b629441b58947088e1e1444595ee888f134448b81c906fe0e0c15d947f136d10ee21d81c903a62c344a3443b944a0c4c09183c5148a14fc54284470f8254d4101939d132e02f421d44478fae0d2c40f84008287134448b837f07060aec4db831302460f1452288e303a2050c3be8f1e8287238c0a1853f150a10ee3b1815d068a27521c4c005078a0dfc1c0838908762914471844708aa28449ed8a2488cf0df41c088a9142111561c48444888f1ff4508443b8712111c21d8aa6888f111c00284538e8634ec42487e10696100415494e4888f0e2400283c511be111c27d852d116e07ac4684447800a3d8c1be83830d0e045c25943898c1e0e22209c423087228a21c4c413000a0f147b18a45027a1b7c23e837d06fe0e041c18687022e289450883a10782496c92e90d1246a114c22a803507122e02209cf63000a1d0c1e2837d07061a1c1b5834b022e010c20084b303b629c427d8841107a2094402844708ce07ac49d83c12b560e840d0841288cf1d0c3498a21032e0e84a4389931366030c2308b2912d9111e3a186931412065c1d09487131226b406184611652258a218c7431221102e1a58400878b149c40c436b8a5a0df41c1868716410cae1bf83830d26279a0afc9fb1531047e2118a2a81330e041c188512a6e1b14533400b8aea158c2b8856b06fe0e0c3498695106a0aec47d40058132047c002800b02be0cac2b8836d05520aac1b5806f11d6235410d830d118608449c782c11c190cae08b832a86db076c39e837d06fe0db459394030fbd0cae268832b00de243a195c73d06fa0dfc1c1836d26fe1f6c3ef84fb110a21142598a710cb2108c59b8a2b2a0a287a0afc00b0132001408f815f080254a40548349067a0f14195843b129226644eb82450fa50f16195836b80de)))) (q (q (ReplayFast.packedGroup 6 0x27aa002c1690016047c0138a1101a6001401380d107020e0c4e48045141d00160b4851309c215d42b180050d160df41bf852f08d905a601380051415047e32f80d39436009e307811f000a034c013811f01a2002c00285750ac60df41c0838302d21a2c0ca852f0a7201144ee865f04aa49ec9209091090e063486c416981a2047c013817b032a0df41c08383034248ec9208489219205a483b809f068a0d3c49841a187020e0c0d0927b092243540b4908b07fa1c1493c41a186fa0e04242848721b205a4382832a832b0df41c08383247a49dc242927e82f7009c08f870305c206820b4c18d2935050e52683c11459009e08f8005004e034e27d8195103205a2013c0d107020e0c013804513aa034c1c18381008a03447788931039e08b40a9800b0e86152441f86cb07060e040228931013e05fa069c383004e00141bf8454804f03440028209004e272c51083a700161d0c08f80050aea158c1be80d30d1628b432f86c503564942069c0d1068a272a013c0d10782274415889b302f6050c4a183450016149c013811f149a0c74200870d01a5050e06889d1023e00142ba85630ae20d1c3458a4d0bf217a40a1417b81a2274400283a681a7002c3a1854910861dac46f80d30136264c0bd8d46841329141e08a24804f047c06883810706009c4eb8045148e2944221837d070228a420e943a82d30ad428e82a1129d009e08f80d10ac615c416283e302d2009c40c89d10a0a0e3a013c4fb07c60b1408f80d100160df41c18703167e009c1c6834d079610044ea836b061a3a02013c005004e005c1c18ef104110f8e162834507c60e0c1c08045000a14ba1f1c11f0ac615c41f1838f8bea0e3a1f1c383070201140ca43cb896a001408984da874f0d0c298438f86fa0e048fb871523b90e36002853086d70dfc1c189cf0576269a162c0d102d20aac14a80a908020d044c041958a2214145224169823e00142ba856307020e0c345859d02d2011448e852f0bce050e1be8383028505a62ba8563000a1a2c0058741023e03441be838113aa277428b865f0bc64a0492b929d035614bc35f8452823f002c0ca8745000a0e0c1c080d1139a0114517811f127a056c286809f02d228c208fc005023e28dc068834713990656002811f146e03444e681818682100208fc00501a2273400587390bd20e0c1c08045145e142c518811f06d610c208fc00501a227341a1893c81a300140c080d100161ce40ca811f1462145c2f48a31127a2d84a8e93c3274509561c08801250106ae28b83d907c629b4341411f832a03442ba8563000a047c34583210016009c00f80250ae20dcc1be856b06fe0e041c1865f0a3a0ac416781ab0152095411282c5001603440ca851d056206ac2008005023e0d2429c41ab83560e9c39c81ab23420f2c4db432b9f76424492083eb21010b1693f929324a249a490191a522d2190c075838d071e16a42e5879285630dfc1c182bb000a135a0cac2b10302002c0688947000a24f432f840d0e721b1c1628ab10dd2065432342c58302002c0688947000a24f40d580a9048a24a2158c005001603445058a1116c206ae36381db1561034608f8a1b023e0dfc1c180d10576290c0058005146e06ac526876114ad06ae08f8005146e06044a782a106fe0e0c06882bb148615041af81ab00160cac1aa83810a8a1f240b28a570e4628b43a1841d0a92210441e8849110a21443f08603134602a4158892103ba04b47fd81c512fa030c36b88ee8563076c3a1831915890a8627d89df1239034608f89c10302253c0d5800b06560d5406889df14ae13ec29e8743143628b420e8549107a212442887e10c060ac44d140d1823e295c08f8a4d02ba27040c0894f0356002c0028a3709fa034441e88490f960cb415087e1056302a418687e2854309144d140d18e8603442a441ab87020e0c35f86c90f9229320c0c11f058a1b1c15082c50d8e047c0b98005056214dc15a85750ac61a2c0058181058a002c39c86c702b2001451881cf120232cc2f080930355060639c837d07020e0c32f927f2526494437483e5090e060444d42c5823e001415882b50016286c5268a57086220f44158f0d14590ad615a85230a3e28da15aca1b0a42282a158c11f000a0dfc1c184548543002c0028a111436282c0e78ab08357001408f81730a72002c1be838108ce241c45481cf1562286a08fc11f07063bc4158949b044e0a8411681b7035600141bf80e314c2135c38d872b0576110c2bc862d1962100a158c11f07063bc40128017015e0a8408f822d036e06ac40c80050aea0df41bf838301c6137c53084d700de053c38d872b057625a4997844312be18b4ac3867c8543047c40c84fb07063bc400582a1128e22dc3a181d9277e21243f0874305690a8600582a1056228444688743271221243f082b58696380420042b180160ac43a2840a85630d2c200811f103213ec116815313ca0ad447142a1823e08b40a9800b000a28c450582c511ad06861be8381070648f493b848721ad05ee15480a8823f002c002811f02f628bc5228a0f0e860ad428889430342237c21b81d901a615444c9884901521f8470041a1864200942b88253069a4fd451084011326107414893f282f70a840bd840a81a710dc0ec8a810136210c3b580d282f7001415893a3107a20ac0d08f0d02f5) (ReplayFast.packedGroup 6 0x1f0c17a8a3b09a61a742668917023a074c0a241d18802007c00b8075034200120cec005016e24d40ce8a508213005c00f80c900e9009e00f80990ad6088c4bb8957004e22ec084842712c90426005810911ea048c6d581d10f0221044b8800b053a4ba42a5897d080213ec1a6881914062492084c00509a625ac0848970804f4e744a982a111ea048c4b280bd0c06150c1ab800b000a25c4a9081d50846578414e877d0f024ba44b5897d0ec6210420084cf069a054c2a58969045a009a150c9650c060014269896b2bc225c212ac6032bc1082600580d083431d4ca8741978fba0da2068c74b0f9902de00f801700ed026604c80050d3e0dfc1c182bb034229445148423016e002c94640b7800a100404c801f002e342c03940998412026400283bf016e4e9c096801f004a15c400b8075056a4fd205bc0050412375c005837d06fe01bc487817c8133294400584132519002e00580b7122e02dc04c819701a2001400f80250ae2005c4b88309136e4e941df82c1274e094c9fa8074816f03440ed80b7133a2bc204cc0990542095452b42a1832e0954068800512e20c244db829f8d3e066a04cc563032e15c436f85f304aa034439f8353016e002c002837f070625c448b8a5109a616fc4fe85e514764a5456c8ffd24d6219c25b809884ab034405b819d83b6104c5784197832e034405b800b033a183c0378af3122d067606880b711c623440ed842f15e1065e06480b706fa0dfc2228b268303113467f40d1800a100471380d10016246c20080051a1622cc21e80a911f2060447f86d30f3623c41a6892083030344005891b0802001468588b3087a02a447c80b50c0202dc0c0833f12424d7447840d1880200143aa950f003e005ca948072816f002c00280b7015210043aa950f1c4e22cc14988f8816f065c068800b16820d9c1b2800507020e0c15788f512ca134c26a8427016e22444b5897112d2209c582855112ae20f434f8805082e1c4c38884bf0972067422894a712b1065e002819701a20d9c1b2800b116622ec46a84d30476236c47183a1154e0eea068c255032e0d9c1b2800b000a1ab406892a7053e27d448d8a2909a6375c158429fa54e002c00288b311aa238c47384d31bae569c46d82a11185034612a819701a2001212ac90f032f0d9c1b2800b000a0a7c12a82c509a60c744b5896512e2065c4a9431d853e09549d3800500160b141df829713890b1647a829711f1095614f836706ca002c2ba85630ae215ac1bf8383058a23d4485891704760c2421183bb11f60e8412a42c586c60a7c0f180c306c2001401285710ad658243a9939d27ea080c2bc883704a61a7c1dc80f10d790ad62ac8252853f01bc14f42b193762944a468a3e85435254a17429f800a002c2b180250ae20aac148891b11f21d4c9fa93b504a60d142fc4255857620d2104c9350009068e3a986bc82f7342c200400b827a05ec0028d0b0802074c185800b0346005c00f8077000a342c200820904aa00942b88253000a342c200829f05560a444dd94a113310a7e0028d0b08020a7c528836d14b9095600284cf004a15c41298d0b0802095433c872b27f90a7e012857104a600146858401053e528415089d5132e346c52b42a188722bc214fc9b706da2702104c37f0706082426c82bb137626dc4e082ab06d9068e00580250ae2094c09e817b000a342c200830b27ea068c1048255800a133c1e286790d3e269c4bf89b7104626ca104c00503571e5c0cd41a3800a04f43a9817b1a16100418585630ae20df41bf83810706068c06f85f90ca61cac39286bd0356136422982bb0a5e22a44d641ab8d0200120d1c5710ac657da0cfceb109b1066e3a68ad2832b091481b417b827a007c00b807282d340e4174902c81a318244ba400b81a20c2c00589b701a20c2c0058383070201144d989af02d205ec0ca89bb0bfe074c21495a7107a201420a83c1135905ee4d781d306fa0dfc4bf8291164e10644db89ad0e96154441e88052bf1002e002816901a20d4c1c18381008a15641a2811d00162a7c1a18a21144a261c49d400b81a20c540b4819f000a0b044f08211068a0dfc1c182bb03a60e040228321153e05ec4c98a45032e002a0bdc005068a0b044f082110ab204741c18381008a0dfc15d819b03a6068c4cb8a570686251c148817a834700141a28a9f0ab204740e98353130e068c53893bf083a140450d41a3800a0b044f0821110921f841a194e5052224a20cfc0050ab204741a2838306a60e04022896d12fa1cfc4b88987068624920bdc35302b61e320b4c17b01a20c2c4db817b01a20c2c09e81d302d206544dd89af084a1d241c18381008a26cc0cf8551107a20ac4d683c109fe50441a289c0832b0e0c1c08045136600142b185710c123adc4db8653083226b42fc84ff03d60d1c496417b827a034418581d3062a05a40cf836307060e04022800505820d144f0821126d225f44b6873f0d8a25c421181a282d30d1400281690d3e0dfc1c182bb032a05ec0d0c7530eee1af20bdc17b132e02f45124195970e268a0bdc17b133202f4514417b87060e04022817b13261ecc4c4417b853e0e0c1c0804516aa4dfa0b4c97f017a26ba08fc69f0609034e685800481a30cf42004027804e13f428a8942804f251c2848a44800b009c06889c9068a0012005c3810706)) (q (ReplayFast.packedGroup 6 0x3a3a22ac2ab0c45114e04b82a91ea9114604785dd04a111360ec8ab0888f35d46628d1708be361a21fc71f0e3a080c70c81c5254604b40958ec5044905b62d68d68800b00140b6443d800a2aea218c0051505106e002841a885b001433b442b800a2022213c0052969069600281a48637001418d4425800a12c2079c00501e5108e0028d50883f0014a424417800a520a20ac0051bd1104e0028dfe881b0014563440b800a2baa200c00511790fae002948887c7001442b43cb800a22aa0abc00502ad0f26002931c8183001406043c5800a1f3a1e1c00526c10eee00293ae877300149c843a7800a4cfa1c9c0050f5908060028200871f0014965412b800a04aa09bc005026d0e3600292be805300140144383800a15ea1c0c3c92af90dfe1bf825728b10dfe87f825920450db61b692b286fb09fc814437384c6099483f436d84c60994850436b83ee07cc4f0436783ee07cc9c7435783e207d45e3433f9146057a178c1cf05e10cc60e788ce858b1b3c55a428185020b12192c60908c10c8e07c8330864316147664131826213ca18eced701650c3e0438e22805700ac79542f588460f0a178c73d12010b262bb846a83d713fc0f542c58bae0b2215ac73d15550ace76c8e788563192473142af8a3e3342150c30b25c50a7608c8192852f07c40fa90f6850b270c0ac893284f302cc1488293119909ce2868a18847b0a5c0e69454833b24bc04b88c6816706740f981f51fba02ca116c8f3271e2552059c0b3033a09cc22440b3833a02cc11e8a01045a0a74215827311c908f6059819d047a07cc0fa8a012a564c6c14285fd0e3a23940d7932f03e207d446681db055645d4886825f0c4508f613c80c9047a06740f981f526363a0c4ad81f10aca008c2b981f5002a0d241a580a70be62f0a13cc0b303b2067413c829d04e654ac39594cf13724a34185830d123229642698b0514790a760f981f52636289a13cc2b315e102ce0ce8a2304e6293c2ff854303ee07cc0fa8a012a560a14470822d0e561c7439280b3036e06bca67833b136a274c13c932f13e109e61ab81f703e607d4159874903ae46b48ba914f06460c9417782f126bd09ce0f981f5263508f60ce81f303ea4c6c0ce8a01047a09cc11688e50856289a139c1f103e6312a11ec19d140207c40f98a4f189608b611e822d11c108f621f842d144508b621488d2841b076c21a8af0841307c42ea419d83e207cc0ce824112a1074618082ff0e360e4a0cec1f103e6100a0c1c1f703e205ee08b82e4828717ac5e1402582de0092093c6ef0e121bb2084c4c126f5034e01a858d061d02de35c86bb0e6902a631386290c8902662c885832225020601f8074804f073c0e681cb15b500960fb81f50db60cea00fc1cd0396233200bc1390d5252ea005d051238a0ff48f04005816e002c00282ab02f6002c14a82ad055602a445f400b8016158c2b8837d06fe0e0404086df132a106401385f3002e284c95685e924f9005e013800b06fe0df400289950832007c012801711ce02642008def014e252404b90710766419a013c005004e020436f81a30e5600143a985630ae24f2a013c0050d02007c0138a33070e284a04cc00b251a2942013c0050d76020436f80270132158c2b885f9276a194c16f81828103007c00280810cf61a0451b83871435020604080050132002c1be837f132a106406989a314ba27043a98eb1145a117c52140d3800a1d34758840b00160dfc1be8027132a106404c8081016e243c148897f132201bc4cb812725d223e205bc00b06fe0df40be4081803e0014013800b0d5a0e0c04080d30212489c05b89092462050c48140b7800a002c1c08109243e19ec05b414384e2089c005887510fa1e8c3d085fb1926457411f911e8213034c1d9801e81a7007c0028027044e002c356837f0706486490b858301a619ec90d863b0cc621dc3af85c306fe002c1c19217090a169c2a99159047e446a069c37f00160e0490980b78286286a040c0a9001600942b8837f07020e0c022825301a6297405b93f5010246d2069c00b06fa0dfc11681b7279e110c4ca40b78152007c0058a5d07664fd48de8081855223ba00fc081003e02a400580b71452086c52840b7800a158c2b8875327a90206005837f06fa00140139205241a16941c1920b044e1ab436f867b242218ec2c088950cc5007e012857104a2002c1be801f06fe48348c380811586563c8328259236502061be8027001642fc8c38381240e020404c801f0ad608948ab837f240a48342d28ac301a602dc1be800b0706482c074837f240a026400f856b044a455c02781ed004e089c0028373002e263c10684d5005a01cc06f906481a7002c1be83830cfa0b7c12040b784e605f2013c1090132009c0ce81d111ce007c2b58223001600141be837f01a610045ae80c314520a2c395871d016e265435e84d3083219ec5288a9f03b60ac20e8c20905460742104c0050ea6007c2b5822300164e74a878401052e25fc4c6899703b61d2c2118551270a2104162882509a650bc4c841d1800a10047139374833b0674013801f0132005c0e88075003e15ac111939d047a26dc10489ae847b09e4102823c84f3265c4c682098846082211ec23d04f2265a11ec00b06fa0dfc104931f0fb61ea459b823c84f3002c002837f0706289413c87b10f02) (q (ReplayFast.packedGroup 6 0x6740e58dd10a8a02ec0eb81f70a02369c6048429069207a46b541f79b5a304421483491ae607a61558af283af140c28d8dc683971c9c38f83cf0e0d06760758545266a13ec393871f033a072c7e481d70a8a4cd405d933b1ba217946d684291bd5072e075819d039602ec2a284e31b8637046d3842903d2371c2f284431fa507a627d87270e3e075a0e5c4fb0e4e1c7c7f381cb03af1a1c38341cb8176151499d8dd10bca36b4214884e833b03ac05d8545039606747f381d71fce02ec27d87270e3e1c1c7f586e3091e36da0ebc5450176067416f8eaf04ca3cba0e5c0b90a8a4cd405d8fbf090636c46d98db50a0236dc1a68d6705563c9a075c5f7069e03aa0cec4e3090636c2075c0b901d613ec5d385450a8e05fc23d86ff0965065e2148c0d0a06370a05cc0bb0a8a02e40cac1950a2a2c5a0cacc0909fa30120bfc56f0ac217d2075c7010bed033605d85451b4e36a42818c02817702ec066817f07b60f8477380eb017605fc066844307d20f6c37f8e3881d702ec0bf83e107ce03ac2ad8f908177151475580bb07a105fe066817f1ef60fb46f5417f819a110c0758fb90dfe0fd471b414d8b2a17d2066c7310e3e18b4398871f0c6605342a280cd07a205fc6d28f7a82ff05342a280cd07a20fec6528e36829b0f841f483db0e621c7c3168da51c6232947be40cd819a050e398871f0c65033606685d10ace050c23a8f9b019a17440a185d31e023c9c0a680030abe4eb41d98f7a829b096471b4143819a0fa46528da5174904c631d863d1f022e747a240cd8e3e0332075c0eb07e60f9c7dc40eb9f920f6c7e940cd8abe15cc2b784248177157c2a2933507a6053405d8f9107fe38c205dc3f907f6392205cc5450172306c6058505184502e62a28897055e36ca05acaef15c9029e99382110caa07f40ff81310786109a04ecf0d083a20ac41e8682813735c41558dce80e319fc3388382809b043434b83b880671c34451402590b601e200fc03913ee00a406e81ee803b03a4243845a802b013401980b3004a0a640f8802303e607d400a801d067a0d2449780a7033a026ca6e401d803e00740498208803b007402680330166009414c81f1004607cc0fa801500e20d0c053901b013740bc115815e80e302cc0f989c311fa0d9c1cc89a4803b00cc113801d002a04f4038404d806602cc012829903e207cc0fa8245227a43dc115916e804b013400f88ed0066089c18e80b303e2008c0fa8015048a231c0128343067a237445a80a7119a1b142878493047901360198227063a00740f981f5002a02d200fc033044e0c7400f8033044e02cc00e81f303ea00541a2834f125e091489e8205013a24aa00fc033044e07c401181f3002a05cc1a58345063a029c00f804d02b20a14463819d01365374817876b0456065a026c033044e02cc00e81f303ea00541a2831d009a231c12280b5a27a11ac04ec36700e101361a58345009a1db404dc0b3016a00cc113831d257901360118173002a029c0198227063a02cc0f881f30fbe013405a94dd012e11b481789c304560da2026c7df0fa200cc113831d0166233402688c6806702cc0a1809b11da0d2c1a2834f119a231c45a81cd02b209e401987d10fbe01369f1944a8067026c0a188ed068a231c0fb81f30f1e20a40268033057203ac460881d06ce0dac46c88b1185e23a2026c09b028623b41a5827901660d14463824503ee07d48b6403383d2026c0a188ed069e22d40fa81f103ee22b40118015014e0d2c46681cd01660d14463824502b2033405d80b90066027400687bd0f4e1d6c3cc81f3009a05fcab281fb0aaa0af40ca8c3d05d245120cac09b028623b41a5827901660d14463824503ea1c048be417f8136050c476834b04f202cc1a288c7048a0a5a026c1f103e607d42f0826921d20d5c1748d27041d00ce80c903902f2040401980e715ee1d6c82287990099033604d814311da0d3c45a8345118e05641a5827908da02cc12288cd039a0d640fb81f303ea0334460817f227e3bcc176417f81660d640f981f502fe0bac0d4417f83e607d476382e91ded033604d814311da0d3c45a8345118e05641a5827908da23340e680b306b207dc0f9881d05fe236408e85410351026e05980b50046005404d834b068a0d3c05380cd02fe065449b8433289d06561a7874b128905fe04d834b068a0d3c0118015014e033423080b3012e05fc0ca87df0eda3c1c21989c6832b53944e9417f812e026c1a78023002a029c23080b303ea0652066c0cd08c202cc05a835903ee07cc0fa82851266270c04b824508da387c81c902d03520bbc08e82ff135103360eb81cb1265026e0a1809b03ae072c50283491299026e0a184610136276c0128343129a02cc05a92bd149625340ad80970ed21b2c139817e8137050c23080b3016a09141938159129a0d24502809b0ece1dac3c587dd04ee1c2c700409b8166118405a809b01990c9e0598245016a11b4193853d14a90c9e059835903ee07cc0d4811d064e0bfc4df432783e607d419382eb85d60bbc8a0446d816609143da87d104ee1c44a25432781660d640fb81f303ea0c9c89f87d105db06a4176917e82871b7c0f881f51ce2050a235c0b311720814460446787fe473a116c1f703e608b2104c5eb0411026e04d8a1888c30a4c05941b9837206c46c2405f80be) (ReplayFast.packedGroup 6 0x70e001880c810b000c04241bf8006161a0ddc0030d4106ce00181ee8353000c326419d800619120cbc0031ccd063e00193d282f3000c7614149800605220bac00316290576001864e8287000ca7f413180060f1207bc00301ed04960019372820b000c9b740f180063c52076c003074d035600180ec819b000c39a407f80060712027c0030c9a4382023cc270339003619782c10b71000e0c785471d32003402382bf0e3e1cb47238003006a3aec1d98ca5009e38d47cd807f09b24e4c09e86bd093a3e8c24380e9063e05d203fc00d00063aec65285471d320ecc71a804f1f360f942c1818f1c8e00d402382bf08fa129424a80cd1f6e3e8c3f287eb0fce18ec07488150ef6219444780bb003a4bd40cb8666801b01fc0068047057e1c7c2a3872d09461af426b407f8e621c7c03f84430c5a01fc6528e31031e39ac016800d1f2e011c15f8ea7092a3e0406a887b0ef24bd40b9815c81ab011c15f8ea708fa000c0068f970262223c7ad407f8286337c7be404f8e621c7c75584ae801b550c0068e310ff23dec02382bf0e621c7c0018179128204147c88f77194a3df43158620801b550c0278375005a0032027c07f00fa0492006c047057e1274aa18f8101d204147bb80f1009e3d6c001823303da0dec3ad800d0f321e9c19080d51d3e0ba416c8f44833318f41748f8b25c2223a0cbc1c910bd05e602384a5057d05d62c18dde82bb011c43082be82b74b6440a847281cf4bdc3f287b901ce18f47c5858d25ee02ec3f383132b0904967bd8bb11df903ae2de85bf179903362c18035072102ee97b8035063d02563df8591287a025205cc3172b1502d63a1874b1c0e37bc6ca4047817606fc3968545008e02d46e080eb089e2e7405c8125068a0d3c1a58687019a355c6058d6d02ba056c1818dcb1a4a13541858b8482bb1c7c396815d0d7a372a0aec1cd0a8a370436483551b52151c6dd853b0d261d1440f87df0fae1fcc3e5885109da508c19684090822334c121845327ea2b9a092c0b5017602e40758b9d089e15146e084fb036606ec0e58dcd02320d241a181931ada355c0ae8125170a13546e5815b092e3294082899482b706fc396830d02e904961a985451b821b146d485471b7606fc29d872d024a074c0ad88a1061605d61818d2482b71f6c3ef88250fe606a425d840f09d902e605c834f038503ae0ad80b5017615146e085471b7606fc39680cd069e0d2c05c8c0b1ada03ac080811705a60dd45c28303024a1dfc1858d2481d702ec05a815b0e3e1c9c27d834f01721a1c38380470bde302c25980eb017636a42a38dbb1caa0e8473681771c69056e05a80bb0a8a370402384fb037e06cc0dd872d0396070c08c8349032635b499a80eb05aa1a046e583031a4a0c343308f6881d71cc438f80eb096503360ad815d18160d1c6ab40bd86aa02f41d1944a816b05d405a8545017603340cb81250396011c1a581990e9605e4a1b4199900e2fc20cbcb8b163105e60e5871f0e4e13ec05c86870e0e17bc2f680bb0a8a0c2c18c831502f231cc2818bc082f306fc39681a3081a34a20bac0cd008e02ec38f872d0a8a05e41a781c302ea4ddc0bf8319032e1a040d140eb8dfe156c31540cd81d603320bcc349069e02ec2a2817f02f24a320cbcbe91ba505fe6b585011ae505e605d8545124e27cc280821b1b4d03ae05d854501d60d3c0bf40eb808e13ec0dd940d194a050a066c0eb008e02ec27d8727037e1c7c39680b9039624dc26a8c0f019a06645f88317061a2f045ef86870b5e0c1438382190775033607580bb039603341a58bf0819b086c06640eb808e02ec27d854502e6075c28180cd017203ac6b5817909aa37120bcc5450e4e06fc38f872d0d0e1c1c2f685ef04360c5c1868c73081a348a075c54501760d2c0eb4047808e03ac0b980b9022e03ac0238101017615140cb8dc11b922e140ad81c903d235b472787df0f1e0dd40bc41e981d605cc0ccc34b0395065e0758173019a02ec38f81b30a8a065c28181cf1b86569c42487e11c9e4cbc6b540eb808e03ac0cc8119038702ec2a2817f1b8237342838db283330d3c075417f82fe144c27e8dc682ff36dc2808db082eb16ec5c140eb817615140668c0b181a065c05d8c0b02fe07a45f84047817613ec393871f036606ec2a280eb032603340e58047032e05d460685ff03861c1c2f081991632075422a932f17e1066639381cb0e3e13ec06685ff0e8e070c38385e10a8a02ec60480b5017214ec0cc845517e20d045f683550d9213544628c0e833302ec05a80b9019a06640fb84d5181d07de34982f48387072c34380b882ff1c7c0d9932e82eb13ec0dd81b301d6064c0238545017603340cb8e4702ee110c71c404789f606ec0d980eb0326072c72380cd01761cc40e185470a8a37046e48c0b0bfe05d40bb81f70bc23aa40bf8e3709c6139471f847b00420d2c1a28d6d1db6355c15587af08aa2b3c6698407051a080c02341f79c8e13ec0dd81b301d6064c05d8c0b02ee3724724849f0005072e05d8545033a37346e0850f181506760eb8c110a023022075c4fb0e4e1c7c075819d1d0e072c38382df094239420e5c0eb033a3a1c05d85451ba24cec2f28dad085239d20cec0eb0a8a02ec27d819d039637440fb933b1b9a37042878c0b069235b41558f3883ef151405d84fb01d6))))) (q (q (q (ReplayFast.packedGroup 6 0xd841db8aed01c20bbc305824706a221cc07642ef818609c40598361071a388c06a80b705ca0afe17782be86e70dcc7cf430f80ba0e84032806f018609c4059836101ba021c187813106ea0e340c8841f01ee090413f80b7096613621d0c2710166070e1ef93fc813709c4059832f049201c4172405d80ca01bc061805f06c2040c42e93fd042a08441d08f4d27ca035c155861d0b7a186c576805d01c2103c010860b048e023c0468d5300fe04ec0e1834f1b421b1c6cc81d52836026a0e1c27101660d841a8887304020e0c40986fd09ee070a207caed01c201bc02e810327fa01ac061827101660e34121827101660d8426e8d99026e13ac9d98e2b049220f46c994e31aa50e86081885d04224ff402f857f00ca01bc061822704e202cc1b080df01ba021c098838d01ca03dc1d081730322107c74c899501ae29d49a090dd04ca385c2468b2c8743040c9fe8375810e0ace03580ae8387070c2de8bff1b2635c40f58d9883870fcc6b7414d8c3e402413390a480bf017c0a681c309b64d920e1c27101660e841cc850b1f8a3c2202fc05f0482084c108821504e202cc1d081c325be0314159806d0156142a159c9f70a150a8614c82a104ae098c82183b720790a8615984fe838709c405985d304fa0dd415081c309f90a867e280731db600ec976405f854209041098211042a09c405983a106c21624037840f0b2a017a150c2410422053410182a104e202cc1d085f7069e29cc28581c3868a1bec1b084e904fa3b6c0a4802103862bda27ec27101660d842e984e904fa53f41ba81490ac21036172800d059e008476d42a194de103420482a0829b0534120821500de084c108805f8bee09c405983a10df60d8437a80cd27fa13a4061858906ea140c1a2805f01c213f403f405f80be337c28ad5cb04c6420c83c83b3212913f6265850085430a8427e8e5f2a6a048c56e87c50f0a36aa288c08b050d142e953844b06fd141e9fe80c30426085413880b3048e00341c6811105c9140e06e885902620034172450186c209f42748edb00fe008409d44ffa202096481344fd956e0ab468c44f3855a2b6a150c2a905560a82278c4cb09b913b65888b090dba2a22275c27101660d84129813709cd13a6199808d1db5139e199807e89cb1bd437d80cc89b71bec2fb44bf811a122210ec361007a0de49cd8dd50162030c10e8837040a157c06792df011a094c0b38422897700f405880cf084e0a2c00d93cc89731fd426e44b786c204ac10244b187da559c68644af86262dd200ec8150039129624e83d0894306d420081c4893f0eac7ce84c9262201fa24ec4f509b9124e0eb85f8891f0e3406080908913205c1964485852239cc656830b1691120e0a581b288eb1c84399862c87a30f44a92447380be066c6898f9c88db461c8c683b7231511ae0268102858f0eb41d585670982094c16380fe874b11941d244618ea601c422dc4130d791156696906a88a731646208bcb192a0ad464e444fa45e483c1db9224886733ec5ec8cb705e233ca218ca8715962c1c58782b5155d0e8e1d182a9055a35ba216c3a1050e106c1a2808a874318341d04429a5a6534220ecd1d06262dea20dc59729f9025e15482a5012e2efa1dcc74f0c5a033c08183b90cda56fa208c6b1208d103e07685f2881b1034155947a881b29ac1568b768813035c15689ec82bb080c70c815d05f6075c1c1436986d20aa41498cba880f30e437943f58a6a14e418d8c6287e7365c5fe81eb1b210f4606b82ab07a10fb65b5829116790f461a6829507a10f8e1018e1900fe0e3c0cb43df819e0f121edc62f2a4a035c1e9c2ab052a4abc66483d18626328a1e7c16700fd0f16081869707850e9e00d8422829b16240a643a395d20aac56843a18e561c7406781030b9a57b421686bc87333b147d6437586c2164c20d83750be50dee2fa86cd0bf10a861508abc8153164c05485f8868f2c0c54940a98bde1d3c05486f1068d03b620980ec86eb1be40ce436baa7e0aac14a8cba86d32b441488aa486cf132474c435983ce038a1abcfc506ab052c0a8807e86a70414112434d99920a546ce4347820a0e0a1a0c8171f8a0cb60a5807e863f0f747014317862e0c7a193d117256247fa18bc31706390c7e8859111221e056c80d431da3ee478482d815b23e10c5e2c582692a9203a482a430595da2b048f442f5a04a544c88841b18362070407142ef811a0f8a176c0f502750bae01f849709ba1334194863900e5035e3ae878901ad0b4e6bc830b1a5d0afe07a807e857b428c805826921750ae60218350853b16ac3734299a856024c1bf910d04ba45d20bbc29d06a1056e0748177005a056c3b8810a852f038c76f80ff01810a360b5816700510a1618583191a5109ee82691c707be471213cccdd164d09de0ff85f884e73694317423da6621c5c8f083d9239d08ae21c945684370d7c096807e84134edc9908d8c840b078c061807e83df1d540f7868107de13620fdc0f300fd07de3148638803b18ec00e41cd807a166a0dfc0e101b604b49d2807f079606fc0e683c9011a05c20f7c69f0d7907b60968adf03ce0d6c06193fd00fe023407c815680bf16c41d640038006017a0f4c0032939007e001801e82db000c0b640a9800602a205bc003016d075e0018b34839b000c54a41cb800610c20e2c00304f5) (ReplayFast.packedGroup 6 0x2b4404f8ada812f01cc3948097055229e4549809f813e27fc31a40978e7a316c5488bbf0a461fec04b8eff02aa18d441f87ab0ffe21e41368405024e1244aa4402786a20cbc09082c70ba617e42c985970afa17dc304801b0c661cdc38d8753285a0bbc15182a515c229fc56d8a9b156e009c188947502f62b52177c13d00e61ca417782a914f22a6c546830d1fad0bbe0568c5b15222efc63484370ff6025c6968155204618d41779548858f048400d80788243304c2fb84e900360d849ce8121029b20dc1024121803604841a1950d1db504862fb81210c524e740618609182613a400d836106a20cd4066937101c20bf403f4121818613a413880b3029a0d44123812100d212da090c0c3024205361a181df10b2038a090c5f700364e7402a8c1326e21824319871b06a20cbc6298639060501ce63582a9153901b6066810500be088a02cc14d203d009609090fa803b408412c90fc8037006c00e93cf018a0164036802527ea2b8c22280ab06fd016600d801d263600949e7805927ea01cc03089f7058d0e9e237852e858f00fc150c445054106a62e786d50705007613880b3003600743a793b50bde174c30483610dea033402f84e90d9a06a470692b51db60854109843d10261224125cedb002201cc070850083530d1400e400f801e0e9a00ec01b0c120074a298441067a3b6c40b82168293204c3528382803b007411f801b273a07fc70995d480cf2b5457c82c72519007600d80670c5e00742224067a64e006c30481490352019c08b8241042a09f41eb41a9803a006c3048fc51db60d0c5398c1303523e742228ae30a2905262749327003618241b0824b00ce090410a827d02920f5e70983738ac2164c206424b803a3f14711801b0c120d840ba414da0420ecc813401d803601bc1eb86090ca62d6426f8f4d276a1c6c3178e6101c2030c192939d042a01ac3088271016613741ef953b0afe0dcc00e867509320e0c266824b026d007625a847d27ca01ac03280c3044e09c4059836106da141c3588351082e04641c9807f05ca053401084c5059e18dc4478a17076621d42a9801d22590f7e03580c30abe1a24275859f0a0e0234a9e817687af006c0618325273a18242e985f90ac2164c1ef850706a23b6c08c83d687bf006c2e985f90b2601bc1e28629033d0f5eacf82e4833f067c26f43c59d6e137a1d1c41d1b410e863cb84b309861372177c1d9089a1c3c73d42c795aa2bf41868ab8857f345c2578d98813b02746c941fd89e203320d4c5951c25027628b809c82b7204c1a285008253132c03f407b835212ca02ec04724d9006e02e801b004b09c4059823f07be0a1a00dc01b0692006c15f805d04e202cc16e82d103fe07f417b834b067a0f1416f807b26c600949b28e270e320b1c97e8427004204a422592a704a603fc2b38daf07ea1e440ad8267089e4a2417783d682b711540ad42efa51e1ac4945402580360cf417b82c70f2a00920add4f507ae424a09dc13b20ea0bbc133922d2442056c91442efa0e641a4837907120da138c371884c858f08fc02e4181a0fa039c831401b857e017413880b305ba0b440ff81fd078a006c1a2834f26c608fc97e84270516217421481bd01fe36bc0c083a2850b03dc9b541478dfa0332098c285026104ee8068267218904c61898d0c8037017416f8271016607fc1e281fd05a20b7415f823f25fa109c145885d0042006c0de813b01fe0b1c6d781310742112424a95bd15f64a9c585849110a6491a098c13115f611a45c98fc705dd04c6098844b254e144c0a343a1832229ca09dc13b05520aac5874399a15a09648094397a01e0964854437da0ca09648c34375a31a0964838416d82da0eb215fc05d04e202cc11f842c81370cec1a28b6880bf1a9c351838280bb09c4059805f00ba026c120821504260e5c15f8150865b09c40598361048e0ccc18dc12b00fd0afe01c89f727164d940f2843e82a3112c9538aec81e70c6c05bc0f309ed026e02e805f057e0cb48148241042a0844109837d04fa09c40598361013601b40a7814b02a201fc0468e23005202dc9aa409b86c23f140398e23002600ec05b809b05ca094c2b782ce865b017402f836100724e2c120821306ea06244fb832d072f09f422592a70b550dd613880b307be29ca15fc05d00be09c4059836114de0afc7a6902904824f94108821304fa1024358806d06da550c0a5815100fe0ccc20b835126c61c0c177c8a907450afe081805d073104ee57082ad1b3d04c637582ab09e5017617b805c81af128c9bc405d8262017c035806f00ba09041088f4d205209fc06b82ef00ca030c13880b306c20afc1f5834300fe0dd4010813b099e0e5a1bac45d04a50afe120827f04220854032806f00d6030c13880b306c20afc211860b048e0234038835100fe1d34758813a857f030c1b080d5057e026c172867b06a10bbe0708cdf15d9035e9f2902900de01ac061836101ae18742de8aed01c20bbc2118247011a01fc1ba83a12a7a3a821d0c11900910dd61558d532052090c5ff83752a860b946cc82b715e90dd6255811a85df40a406a82bf2a860b92098c05d00ca030c13880b306c203741d08131010e0e3415f82ee861f13ac26e42efaa220b9202ec2f7061e01740ef84432691017602f830f06e601741d0824104fe08547a682710166)) (q (ReplayFast.packedGroup 6 0x129426e84f5014a055419a8fd10d0a048c00b801f020a02940aa8335068e08fc25282ac814b041400f8017068e08fc252812109ba13d426f82dd05be5494741806502060a9406b841901c2036c250812900fe0d3c08e84c509961a440a280a5019a1e0c25987370fe20e14a1b9447077a0cd46cb41219c52099c7b940d7802e137c0d88edf02420d1412785671f3a265406b82ea8243005c152845109ba137c3ac812102da130c25184f902750d1e00b801f020a4f947a683d1066a3f44358836d07de1372091c4190f6e048c69e928d1a3104a60fa84a102520482152c5db05490cd615585bd06990cb67a68aed0c3a0cb200fc017003e01bca4f9438855b0cb4ab5401f803e072601c801728724e2c7e289f706b6211c092401f820a019419a81f1047e0b7c156834706b6543c38d871905a207fc1a4801e817b35747058d3d1852378c3638123039202f200fc4dd01ba007c32b803902064fb42ef83830b6e1324150401f88ca131400f4347855a0cd411f8105093a005ca9280df07b60f4c025832d08da096c91242ad866a019400b8087049a0ab42054335820a005c7418241024e037c197ccdf0b55049e1018e1901b2037401c84a11842021c0934137880204dc03f414d829a16ac196c0172a810bee059829113f10bce1ae840100fe0cec39186d90daa0e0c1b385b6855b0d0c5d34105802e0414a1c834b002e0414a1c85e106920cf40bd41059b4a005c2fb86fb2a1e1bd43808705055a01bc082823f05ba0b441a2945d0742040c066830107a238a412c8ef4820b0194037824104063864082401d854600941d9801c820b040c06680170482041411282fb097106060c082f30766427c12c91a885e7465412c90808303421c12c919a81cf0bbc1cc818104b2464c073918485df0bbc1cb82f304b246040cc914285e7417c0cc903085df0ecc17780e72306096483042efa156096480842c786fa0dd41d9906704b2462200ec01d04ae098c81f409ba9fa026a156c2ad2a1e1d442fb42ad802e17dc06f86fb0dea1bfc06e806b00ca01bc1a782ad094a05b64ca816d1eca3dbc1db84ee855b1bd437d80170dfe040c10180611c32265406683d105fa0a82154c2d1067605ac0b3840a82a3114c0a882950bca3112150c1b3015d0546229829502a106f61af81b5037a18e40e594ef05410766154829303b2332caa28cc283f707ec29a415f9d160a8c358815e804b009412b826320790a9619a824e854713fc12b826320850a8619d8350850f556c3fa937a84fb1b0c1548bd284db35b41488cd2843b366c1488cf6840f18cc752820683db1d3c1c441eb82da0e541d641e98e1a0d420d7c3c7035d077614a8c428387519c156829514c906be55e8293195505ee0bd8431052610ca0bdc2ad052a29ec5598aa105e22ab20aac15505e642720aac25904ce469a0a8cc33188a2ee41788c3e829b0a749a086190c3a095c8d34147808e2f5c669852319ed04ee00b847d07a2125c09d414383be064a093c56707c5048608187590199031e1b580c707e60a4467995d11955031e1b582ab052a031c3208cc503d6330a063c2ab052a2f42052c6f7028d0206aac81af226a159c0cb401b85560a5465f40178036029400b931b27ea0de4304800f00ea00e4040812f0541029600d8017014a541c03c8e270206003c143807506f200e428540a58036005c13880b303863fc2039c05f0199009e03886bc802f09c40598027002e01cc71381e5020611040528adf03da4cbc38d941f04fa086c04680f9084600e401e8150814b005c0398e270206003c013801b025e029403a8081007200f406240a5802e01cc713810303ca006c1b080c300d20cb414593710ace393412984bf01c5022e2b39370801f006400740738036005c17b80788007000c1d54017804e006c13880b301164ed438d874f014a005c063827d00aa01cc09081dd04360f2420b803d024d031e304801b04e202cc145939d018e12ec093c12f010203165c7805984ce099402c4073803604bc052808b004e4ed43a7827d26e24e6c2ae8567024e01cc062953b0bd22e3a093c0170116009c9da874f0c5e09c4059836100d20384196835104a60f242444017814a022c01393b50ea61c6c304801b024e528c00d8027011618249da8753014a049ca699515025e03bc10e84dd002e22a45f593e4824f18241b088a327ca4e6c01e92fd05164e740d781e882430d44197942c808b0d4429c8535092a0112039c07305460a9457040c58c2a0d1a052c08b004e021c7d9862e813f09c40598185014a12da04bc14300fe4d8c0c388a88117006c7f880c30116077c04b844301c5025e043801b1fe2022c061847f010e006c7f8808b014a09c405981df06c2030c0c2807f071e553c2b384208117006c0138097010e022a04bc443080e33bc0778aed26a633fa045c039015d01b63a68178804f13a42e9801b06c2009c1a286fb0dea0d2c76d801900da3fc46808043012e15740a6808a80db09c405983610c1217bc0368e0c812f0d1476d80190dea1bec1b0804301160334082822305f61aa417e8810804f006c2fb802705ee0cf43ab8edb26ca00449ab4027982617dc274801b058e009c1a181dd1db6031410d8e52804f0b1c09e81210ba617e42c985970afa1784121801b06a20cbc0138419012e0a8c1528ae114fe) (q (ReplayFast.packedGroup 6 0x6c00b85e10122114415294ed09d255442e980bf2082137408781290e6e1c6c3ab862903ee0c0c00b8045286203fc02391310716249c148805d024d011e0238147043a09b4148852317f504a631980cd01c213c403f410f83be043c0fe807e8123027402c81030036005c09481e901221c643148edf06760b04120955b003902461ae806b00de18cc07080db09ba17ac09b8401012201fc75484f1263104a604e805900d60194037801b021e04a41ad81eb0039043e0ef871b0c5207dc07184df03be17ac60980c11f3a52ec08741298036077c04e8059020601ac032806f0c66036c70d84dd0bd6137c06383eb072601fc04884f11d524c642948176813b0164081806f0036005c0f8823f05be1c34094862f08ea18b420c80e101b6137439b87190096137c27a809d08a2128403f811d098a13e409a82dd02660114259413380de016400b8343024213ec0994135802e4ab4136944707d904ce24283a3057e152441e883f100a21e425885e9003d027602c8103003604a4316871900ca027415481e8813b04a40aa805900de006c31784df08fa08fc26e84f50096040c316871901b6038423a870d05be07c403283eb1d7e01fc26482d105ba0aa400b8181058e0bbc24286b11aa60e8c15f809d1af104a600d80590206165c70980e681ff1a4424280ff07460afc28d8a76824f0b2c65440ff890a0e8c15f93bf107e21e4a6483dd1b25039e16882dd03e201ac032806f01ce3d7c31c82a903d2137c0ef8121092a0a5a073c2d10b2e0b7411f81f100d601bc07080db09ba17e417984df0ba207a41f58121091e125409980fe818f031c12b82590001031e74882631c3900768148da50039016600d8e83002e01943a98059048202241018e190d72029205ec1a509b102963a9867f0ce219ec249842480b3342c00d875300d6019403781f1047e0b7c40781a32b7e032c75885e105ba165c34d869f1132043423082d1082a106406f80e101b6386c2e985d1033e02dc154804508fa13ec2948017058e06040738059151e026c148836516963d4c5a1409b969e2dc459d825516d9016602c844705220c2c654405983aa152c41e883f100a21e402c801f0e7a02d466595f91af50166148830b195e10ec653401f80b2532400f8cca80b33654a8e8d4c803f57e4a648d7a8037005c00f801b00de389ca1c401b803e005c04d94391bde1d5400d80a5048201540449543002e50e41a5833d03de05ecaad8058814b007c00b809b28720dc40d68def1f8a006c11f811f017a06bc1a5833d05a205ec126826704b605a204dc4430136007c685801b065a006c31c801f047e047c76f809b002e342ca92806505be0b740658127014a050c1a882a908a213dc0634127802e54943a6834f033e0b1406340a5803e0b7c0658d0b002e006c16e82d100d6019405281df06a2011422882a8814b18e405280e3052e030424a83a709b1026e00b801f00ca026c12085f70df61c04044409b803e342c05280172a4a006c09393071dbe08fc00f82d113c2165c16e8d0b028604a40cd809b06a104a62cb801f1a16029400b806b00ca1a6c20985d101e6031e66f80c6824f01ac16f859705ba342c03280e101b6386c9838121016e1c643a6841b05520d4205bd5bf033e1af475884b30e461cbc209804f0ba202da090c3eb032504160eb85f2814b02cc14a82fa81134ec435e869f0449006e00f801703920224052823f1d06342ca9280df05a2278400d810502420ec409a81268243005ca928d370242365c093ccc71a32362412a8d768243005c148915f19e5041616f8d0b01b20374032869d1d62066c38c8721020a02041a8410581b2037403280390552021c09b401b802e0aac14a93f119461d1c21c81d50aa22104412801b198250bc65e401b85ba437414a82ab002e1a74267819b2aaa006c6658a75091a17942488456814b3a0c00b801f0392342c06f8241024e0532044ce8301b2037403280390dfe17dc37d87050e021bd40cf95bf0d7a3ac40bc872f0d361a641a982412b120b742cb84b301e603dc23d40818146107a00fc017020a007c044806f28720e049b287510102005ca1c8349067a0b7c00b943903ca0d6c0a5817b038a099c12d8155082240ea040c1e506b6005c81482410296071439d8333010201fa044c01701120e040e18fc52872007c08280a5047e02f418981af05a2074205ec01728720d2c1a4833d049a55b40bd40a5a87240a419e824c8113029419e83490696079c1ad8e8300d6007c082801709ba035c11f82d105ba13d4090841901b6022405e813b02460c4c69e8cab1a8a2f9c15a8d06824738246168d611c1e0ad467c40bd802e0a540948155048602f4091831316722c4c5a5882f1689048e6548caf19422f3c2f282f0817b33d45ed8cfd0fa632e2044c01f00d63a0c052810506b6079c19e84dd01ae0b4416e8121083208fc27a81ff05be137ca8787190e6e0d241a58065002e048c09480892a7602f209dcb2316ca2d1c5d682b5176902f606d82c7098213240fd84b28113090c22881c50942047426284f9011202f45918b65175a1f4c5da40bda88e33cc6ae8c2902b202f2094c017052a16f430b8cf517b633f41788cb8824741c4133922e8243079c31c8359052e119406040d7802e40a41208faf02720712052c347047e005ca92801f020a) (ReplayFast.packedGroup 6 0x8941ca8352819f09ec1f883d920a1031e0058bc30c22089c006806f00ca08fc16f870d297e4cac06780ef01e61ac42c082d10602031c06b863d1da6285a079c5a10b4e16941d6914c81df003413040cf801a45bc4c591be8017002c06794ef0186021c2e9806f00d6037418740cf80de033a06ac47d02e9033e00585d303ea019406780c3273a18241928215047e035436680e303be07a4123837b071a0dcc08883c481ab002c06786090ba64e740fa955101520384314823f042a030c192806501de384c1b980d501e604640cf40f3a73a08fc304806b03d2141c08d40ef8c1255440fa86f502b60eea067c065001651740678241068a011a067c5d320820a94aa880250c72033c112839f06a5033e4318302804b0a94aa886290c4e03841a980cd05fa0092005cb59019e030c037939d064a07d4035823f0c5e0384077800b0492091c187400b8e1a014431780e1083207b426f800d03d204640908529094655d400540cf8e1a01bc06740d7a092202c8d840cf96b218bc23a80cf0096106422882a503ea0034032806b047e0b7c06d80e1094201fc26e849f09ea131427c817d0017031c534800b06561ac406b82d307820c7c5798d9281af2ebc5798b78818f55bc0638b1d16d5033e317847508a20a940fa8227001a090402884df01b6038423e84a100fe033c26e8139098a3ebc0cb84f903da0d0c2ae85352a760af474480c7062d033e26f8f4d001a2a2c26e84ab095a04e474483270d6255ba063c1312ad1013606e804c818b023497c40bb892202ea03dc4d10d56067403d40ab811a094a027c7430e72382a026c0d901aa0e3200dc04f0965005e19d82b8801b005c006801b0072013403c8ecf27160d6c0f2818e812304ac1e7404d801a005c00d804d16b250a404880df067a5534197409d81b2037401c83c901460c6a048c00d002e006c0268b592852024471380df025e4d4ca87834b132a0b4419e83490e3650b40a882a7051e048c1888caa8123003400b801b009a2d64a14835b00cf037401c806718a5013600d80df001a04bc00b804d29de1bfc658809c809b024400d80df009a389c0819452813b25745fc82a7051e57346794091803600e40068c5301be0374026835b00cf4e04092404d801a32c400d86ff002e53bc0978b7c8037003400b801b0461007627381c4803701340068017012250a41ad801b003a3d3481481e300ce4f9406d823b17f22bb2048c01d0036005c02681e3205211d431780db00cf052c1aa8333038900760268069003600340978017039a4d4c058855f003a50a4713833d06960d241278155013a0b1c091823b03b900760268069001a02c4067855f26a6073400d80170c5e11d400e80db04a202341aa404d801a543400b801b009a40a4128855f025e54ec062404d801a543400d812f002e073401e93530162157c067825102aa0074a14834b06920cf4163823b02a1007600d8155001a04bc00b870d0c5a1d4c04e8b2a8037006c0f1800d196204bc00b814b003a0096a7684e92aa202fc03f401b801a005c0978cb12a1a53b400e400d80360034012804d08ea0242026c00d004a37ec006802500724e2c00d8017009a040c03380c70c661c84048c039015a02ac0c484831f89019e00b800d003602442cb8025009a040c01c952d22461bfc9c58015015a02ac6098369031200647e2808301e6086c1aa872109de18cc1c3841901fe0ecc06b83a909a209f40ec806681ff3fb41f08fc081af3e941f08f98809b00e49c58753009a081c063cfb318263f1404188170436298a026c75300724e2c00a82df0b2e1af4026872f1f663f140418488804b006c012800d002a0ee40068025003617bc00a874f0e0217b422d84451139016612087f52ae5009600d802500b218ba04ec2c70d620602048c0150b2e11142359452804b003400d80170122027406b810d0c661c840639453004a2322063d4ed09d2174c063402585320a8c1db80252a86057a06bc00d0036005c399860519ba0074a7684e9018f44d41ab409d8122003400b8da5013a035c00e80c7003600346d2809d01fe005c06b86270c5210642f08c130752131c0eb80cd0bf21afc2c9800d0036005c0af8217038e0784276829319ae33d4a0d8cfc81ff18a400a824111321af42da81d700e1031e0068091002e369404e80d7003a031c4648017001a369404e80d7003618a460983a9098e075c2fc859302bd031e00680171b4a027406380d7a9da13a42e991350681031e6d2809d003618a400e889903ae17e42c981a28123012c00b800d00b2006c2cb8015009a040ca29827d11920b7c00b83691c2617e421785d108aa176412c919f0d62468a02cc00d0889011e60985eb0b2e384c0d482a8801b0164081806b00ca01bc00d8017008e2d6406e80df01b253bc7af86330e421d3c26e809103d20aa49c08c13067600341204091814617ac20f404780b2040c035806f0036005c023874f0c5a1bd470d84dd00ba024404ed551018d024603784dd00ca033435483530481017626f87050e0207c411f82dd09660e8426084630b6e0eea023c059020601bc00d8017013a0174814862f08ea11040fa8451054a038406d84dd094201fc26284f90122011402382f504ca098c84d4091813a017402c806f09ba006c31780e108ea0d0c06b405d813a0164081806b00de)))) (q (q (ReplayFast.packedGroup 6 0x3be006939e809f1d0402740e786c20812042ca010029006600c808481bb16fc31240cf819e09ec8ed83e520a5035e88491cf04d2413205cc0b91a220c446c040d5990a322c1988bc481970c8c17240a9a62a02a2064c0c920b64fa482940c98192471c1fe91e881930fdc1f891ce818f08dc91140bd861634c205bcc89180e317a05ac0f900fd02a65b5830916a1029679b83fd1c410286a868cf100ee13740928329210a05c204dd223112646da04cc5170e7a4f14341409181c2036c03f40898292033203dd50d01e21b4476d406d81ee11e202fc16702ad01161ae804480bb0884114400f882e026a005c3c906a9001600780050b2e002c2e240398072314c0488028808b01dc146835480470b84105401786be0e3c014807f01f20c1a002c0170342001200dc639052d001600d80df0009006e022800f0046001401285eb00d2036c00d4005802e003c0118e050bd61d4c4318377000901160078023002e1d4c012804503ae0ddc2fc4045801e002ca8680070046304c7ce8da5002e1d4c391869f0d3a03c49ce94ed014a003420180b50111008e0118017001e1c043a986bd01be218a011c045001e1c0400b875300c6008c43186bc8047003c6d286f50bde17b400b875300160034313802500da03340f580f1082607d40118403014a001c05a8960808b003c2f785ed0e02005c3a9800b19ca116a019c6af06a100c60168dc11b661424605402d921a065200bc01701b2537c0168031002e036406f94df005a18cc390835480631ccc1aa402d802e037ca6f80dd001609cc0544017801e005c313800d19ba00b200bc00f002e18cc3a78044803f00345934017801e009406d8031002e15942f780692a52006e0508354802f003c01284190c52369406d80e10062018c0f58017019a01a4007800d02fa54a41aa801b0bd6028200dc00f06aa13a49fa814b029e002c00687010e0a313c00f856d0d4a0f2c00d84d6803f053ca94813d283a229c01982e7045a007a019cc0100f62bcc62f403180624c1400785ef0ac2157c07080db0c52009426e80330d520aec09c80cd210a0cdc03f4033801a003c6d28031260a002c019817c8063003c005950d000e339467880e101b636943148419004a003400b80cd00ba17e47098c130b12137426f8f9d283a1aa423e833f067a0d24265807f02e2138400680a5013202d402f8cdb006232d480d4031801a00c41c887e525b2097476e910a816b29a41d9904f07ca474a02fcc79165e31246158c7480bb17b4382805f1d1203c41a5840300b902a601c80932a1a314c05781250316082a052c00d209a323c884400f801e18ba050c0630792026e1468350804f15742b4868a801f037c01381f1001d025e2cc92ce804f009c5e14089989231d46368c3704aa31c2013c1f5001f003c3a9842b297e18b4302802680fb00347108f3704d23a52008c24f049a157c00880b080e7003463a8af318b501765978c7518f2082462d4047801a3bbc79b825f1d29003e00580db01c2003c01e94bf03da02c42af804700ba085c01e80b101be003499593050abe4d4c0f8841900fa05ac0b7816307aa14d4454807280fb037c0da807d07920d4203ec00d26561064a8683d509ba52ec26688a9210a01ca02ec08d04a609440b386090845011e23a8125259201fa007c0df1786003c1ae8333067a038406d807f00160172007c0df1786002c06d80e10e1a011c7a6847503ea106400681ed06a2017403f8281038a061c0b283c9001e545404b8073982a01cc63a85c11b9501ce579817e80bb017402840479cc2011a02ec14b2672228a02cd1f523761ac48fc4047849e09342b38a7c808b00341398c131f3a2c9a016c273164d0096aa880f2803f17b42f7820100e5002e037800a802f1bd42e785f88017005c0fc81f100161d4c68580c900ca01ac11f82df273a56fc4078eb101961af408685e105ba165c0bc872f0d36226420c80df01c2369406d80d508b602dc20a8047033e174c2e884fb008a14a41f5807f091e04740728173001a05f40128447013607542a58841107a20fc3c088050f5621e40a0826b04de01f4016810b0eea1d94050801f0e7a02d46658d7b13363552012caf3004a0c2c0e98d411d1a34e2012cb57171a2d1422f8b9e802f01bc005801716b2003406f86ff04f2043200bc02501e6002c00b810d0e563a0c05295be802f019401280f327ea005c00587531d06090404486b903ae02a2012c01700161d4c2e980250c724eec086806520821cac30383031095009600b95510016019431385d303ea1d4c12080250152067c1088eb10a0e092a00bc00b0ca62f0c0fa85d70ea64ed482086530c0e1d4c9da880f00b202f2005c06f00ba002c03280df002e0b7c3178f5f0dfe0b7415480ff03d2028c0c8840b08ca241200bc00b00ba037c06c80dd00d60194741870d0482080c70c8f5f0c5e4fd49c0807f002e1d3c609822505f206f200bc2031c323d7c31793f50c66035c0e582f9002d017603780ef018e017407f800b04ee173407340ff8e9e010c319405d81de031c005862701ce3694313805d09b903be12080ef001a09cc0308b2681e7003477794f31c4103be06d80e1018e189c314806500164fd474182410406018470c80d70432137402c81390d5206ec15d815d00fe03341dd908508024d3a06bc2031c32) (ReplayFast.packedGroup 6 0x7349a980b1008a15742b0801109a6389c03b83a9050a017c0068b3f017e01640be405f80de01a405893010aba07c49cd941d02424ff202cc3bf01ea01ca008c06f0296003c26b80112a720232008c00d00de01a401480b10ac2018c06d81f1008a4d4c65881cd01be10640a7814b001e0014012805f06b60d2c17b83cb006600442998b3f01e601645fb806680bf003c26b800d00de01a401480b10ac2036c0f89353039a10640a7814b000a00b459f84c117e600ce00781e3079601b2016c00d016e02fc07691bc805300a471380df029601f4048802d03e6017c05581210d3e2f0c07c8032805b003c03480df029601f404880a500520014201802d03ea15cc2b287c6805b052c0068e2709a6036c20c814f00de003c0f183cb017e14c4016809e817f32140788c5e811b024406d800f017d00a600780df029601bc0348005001a01f404880a500520d2c2fb85391e9a033c06940298296037c03e8091001a003c26b80db03c600a40f9805f079602ac298802d0fea415c888808d04ba45da014c00f00d2037c0a5807d0122029400680db00de00142018025018a14c401691f5239600a41c380d2818b01bc0078923079502fe0f9806100be0f2c05580b982c21fd2052cda525a22f0c2af80c48143321463d8c89178a321c0e785ff1591027e62782b117750166006805901fd02760079442809f035462a81591789011e28d8be0807330fc6268c57192e326464a8bc90c021a54027865f014100a605b810a804b13d41df84d6801f0014037814b004a0364049800f022a011c23e8191013e01fc1ad8e19037204fca1482df1e2e396c78c8f3503323cea007c1e3004a003c1af812d0366018c034806f01b202740f88029007202d405c8303021e017204ec02501b201a4031800f025a078c1af81b3013a07cc5d38028813b01bc17381e3027a035c201822d02ad007e74c8b26801f045c0f1800f004a01a41ad814b0541003e0128093008e018c034806f01b2037c268800f016200342ae83af164d003e023820b00d2018c02384d106aa003c1d7801e801f15a42b680cb0d0e003a02ec2ff060616cca0e4025804a0d6c04e804703c613440a580030122007a012c06f013a011c002802506be04b4073809128520174593402580de027402381e3000a134426a814b01ce50a40528025036202fa012ccb1004a0242052c0052852029404880bf80062c9a052c4ef1e320294141409d800a110c76f40478096038405f86ff275a159404e8ee9008d038602584ab029602fc06c806f00d2018c25481e303060b94022953b05422e9c2b0835f059d02fe00281e32a763694025855f0206038c05f80c304a2337c14e408d86be086c05a808d01c1040e002844281db17042df80ec815701bc10f93710206039c2b380aa80cf019c09180ea80bf05ac02f41238a1e146c64840a18a42578a017c123014200ba091d1e7221a08e48db410f8e564b7a042c085021d029e04280a680fb009403e4015802a00144b9403986ba00e2090c1bf077d047e5b18c0081ff33ac6ac8df90f3637da041cd1301fe020a08ec21109e903b670480d11b39022638d8088806307d410a827f01d900b6016811d0061019e64f8c9c806300b40338030823b00c4282851f18450226391872b0e5e022205cc01300420f3405840b7817202da08ccd3306163602088c31306323442086cbb9048a2ef2085cc5f1d02321204cc5e90d8e0262008c33d002103de002844481eb02d416740e1867205c203cc66b0aaa1992033c2af1835001e0068067000e314c02b807901be3ca479083b51e69019e03c8067000d01fe0c4818500fd035e1af94c3016b03d405a40778e5e1c8435e405380ee014a069c99f18ee16f463c40cf819e413423391ca819f033c1fc83fb20b5033e8fb83fd20ad031e2438094814308ec11a9132805f031c88e4007801a0284003803f005e54eca4c950d009637542af847d25aa54f424b80cf097a281a067c651019e0ffc1f39050819f0c7485d40a19b4a001a045d05323b60fa48f240778b8204346ce4007801a001a029c10d18cd001e085950d005e032400380ce8087010c2fb402f80a60d241ad802f00f25434685950f05ee079c38d833d0142093401e8bc280e704448e691fd2172034c8d74053801a01cc0258073007e375408e807700a6047c01780f701ae00fc03b805300f22f0c03e808a81af100c5fc830480e7047408c80d7007a01dc6ea80728117036c0708091003a031404592fc81af042c06b4119805e046208ec00d005e04745f5804b00a104765f5811982fa015c03b803d00a1044611991472296429c069915481af00bc1828f4d076e035a085c0f7088502a628d8b1a80f746cc8578487237101ce029811f01523232017c111083232c4017807901c20dc4085829f0e9a01ec201807280f701e403d8102822300346d2802f01ee2c9c02b847281d703ac61685c1179500be017834b0215043e1e1828a805f32c403c80f717d6564c2fb800d0dbe010c38286f50df61c0478c904b220e46ec06691c1005e137488386a909864dc48dc840309021492086c5bf0b7a31a2085c0f70bed040ea9c8055043e030c14440ff8ade17c207cc04309c903de00280788107021421e401981060062079c00d2655027e051809e81e3003457940d38922034a06ec74901b9)) (q (ReplayFast.packedGroup 6 0x40058009190a000c59881d3000a321c3a4800d28021f7c4228c6f086a1542004c005001600340018009172e37cc18a80d1085e36d2004c0030016003c0048315172a10e4078400f83b6074c5ca4009801600341b787dd10da1f7c422822b01ba3762000c00b016600b4000800d0012552c580801d236d002605380090832000c02340098052552c0618363000600149a480170012003c338867f0cf6028c01280850106013c01b85dd047900a600181df110e003e1b180530012539433d8050800300b40058363000602cc000801d001a003c021805300121e5c9bf819b0051003e00791b680a31f7c0149394802f030c108885d25a61cac00b404f80062dfc18580a71a41010e001811d09b100061a181df01860004aab801d269100060ef80c3000608441098043269208fc027818b00020bb41724043842208fc06f80c308320014028801b00864b7a028c00300a2011e0788052802f0194035801680530d8c02c830b008e00a202cc0a91735014e05e8b94805b0034673800519d2002c1068cce8017002c0168d0b000606ac6be8053000a35fc6c18d67086a02641a18d4a80a700146bf8d83001a2fd49918d6680171ab4005402d9b020bdc6754001800200b2027c00100fd00de0fa8251042a01c2012c3c327f900860128cde801300240888b53061a069a004c119173100060068f191e6a002478b82d500123c5c0108e5b1d963cb40008f3b0b021ac4015887d0f420c840258e948043008416b807c80130004004839b00123864174823304060d7c79d80770d62314416e82408013386415b80011cb6002479d819908fa55541724009aa86000670c84ef0012003478c8233006e04fc71080011e2e008472d804d05be3cea01bc03705ba0b7c0068e5b006e3c6400484ef1c323cec248819905a23c5a01bc09300f9008e02b958c8013003479a40019c32169c277813f00460004105803710fe00843cc8e4b1c4a1e8c1748008809b12440cc40458982560a004c7a50012083a020c63b111d00c6010804c8033008400c401b800a006a016c1df010100960028ae28037003400e80530036021c012401b80b217dc1b080530006174c0fa93bd0082089c00d8247011e003c37a87050df60ae404580cd0a2200b43cb823f0b2a11f402d401b80b217dc0618045003616542e48b26803701040fa838d1db60194035863901860d8400185d3005a17241d28031009e0b34238801a80b7443404a91c680b317dc1a2945c805b02240164053869e17da027c0c3010901162c98d008083000c003403980aa007a019c055047e007a016c41309b900a669a830b1b050086014818d008202bc05680210006129c08d402981264b5427782e100520b74000800d1e763cc4245809507c23b447924029844e00a2015c63b1be100a60a78006804f0904003401b80361362012c0030566001a00fc007000601d200ec0f70885006e061885d05920212007c00519bd002e26f80038006044c00587210e5e003c002806900de007404980df0036526435e8026803b01bc005800f000a003472d807d0e421cbc0e695550d7a3cec27784910039006e16f945b0415002e001800b01b206141aa400b829e000c0f18343001618e403780e3018600a400d81cd038a0d3c002801f0cfe1ae435d81051785007e00780052b2a2f0a00dc1e3001618e4002806f000601a41a480e3018650a41a7802501820d0c007801f05ca0b0c07e80ab167e100c00d401f80d2001403781e300060d3c012800b01c603040728349018650a409e8cb10192337c00f400b81b6000c002834f001600960fa81f1004900a60079498804f13bc0138f191ede04bc561402786be0d6c00e83870505007e14d91c7216602ec8f5401d86be0d6c00e80b71edd005604d822f23ce08cc8a7401185d218c2001c01509a6004403781e3001a007c0db81c10006009c00a801f09a6078c0e081b700060364061800d002201a4007802d164d007e00881e301c6005404e800d09a6007a013d353164d00962e38bc2803b2fdc62340158296003c26b801500de01a40f9801d01860304030821f1226017200ec06f2a7207cc03183cb003a088c96285690b6600cc266401d801e018405c401b8aae02fa00ac00d0022053c0a5806f002a07c40e693530b8a15742b0801b05a20cf400e834b06b60014037800f06b200cc0498b3f009e2fdc03991bc803b016c593401b80de004400a9353039a003c012800d09ae00140a7801b19b22cfa00dc00d016e00a45fb91bc802b003400784d7000a01bc008814f00d2100c00a834b2a1e1c7442e801b01b202840168b2700b613040138b3e80370054a87871d10ba1cdc1a5835b000a01bc2018011001a00ac00780250296078c1ac8355003a024c0a9833d01aa00e413a80eb021a45e200ac00500de100c0078025001a004400a8f291e32047c21c8966802b00140378403001a003c26b8011029e01a400a80c301b202840168b2700b6131c260855d0ace2cfc89a8bc31a86003c0f1801b01f2192a016c39d25a22f0c2af9134802b01bc201800d027a00b400a822d12de256c4bc830d163d00b61aa814b000a01bc201801103c6038c0d9800f004a00340a78157016a03ec172954300522fbc03d805301d603bc08f40298aae00b2008c14f00de01a4031800f03c6106406d802903e2) (q (ReplayFast.packedGroup 4 0xc01e80350922000411380390029001601d91e7000e47ac005849b0956478c8e391b700061ac4002914f00220022005c00b000601248e3400b8076001c8f591e7000a55548a791b7238e2c9c35882d7235a0ba4318847723c5001e04b91c705c6000e88683850006053c00380271d06015459394c50b6a5184005905304ba45d400d8304801700640184003805e000c859400985ae46b2000c00121662c9c02b800f23d646dc00181f9007a007c0058009229d003e00090b3164e015c8db800303f200f416c801f0016005c8a74001964e008c0a7800f23d612b416d82e30002009c1388287164d003e0a78b27001e0b74886400fa36e07e443f80270f3a0424432804123c500268e3804d05a246b2001c003221a471c3df879d10ca00248f58799102a16440808abf1dca0ea48f184b501d2121c00784591c2e13840b9850d1b7e4792004d1e7236e471c88685910d6200ac55f8ee523c5000e8f391b7221a471c3df879d10ca1e7c3f48591006a168400491eb0d62000c97b849100f2184436f85e31a2647a2004d10d238e2afc02b85b50482009c00f813d0026041c00491e2802f080c12091ad007a479c00b82df23d5005e0268199238e11f4aa9400fa21a031c859400b847e4432004c4990089001601e803280071ac4a38883a8003) (ReplayFast.packedGroup 2 0x42003400e80012a8647ac001910d0b1e001485991b7007e479c19086b10f3a21940158f6b23c5000e0258001a36e001485991c70006479c01e8001235a001c8f5804d0066453a003d1c705be000a000d1c70006000416c91ea8003471c00290b323ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35714 : (runProg 6 (evenMask 217) (s35714,get4 s35714 0) p35714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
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
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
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
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h68 h86 h88 h90 h92 h94 h100 h102 h103 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R Z6707 u116 116),(R u1 Z3 1)⟩,⟨(R Z913 u86 86),Z4547,Z7590,(R Z913 u86 86)⟩,⟨Z1945,Z5147,Z1945,Z1945⟩,⟨(R u63 Z2815 63),Z5860,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3858,Z7000,(R u1 Z213 1)⟩,⟨Z1171,(R Z4759 u102 102),Z7817,Z1171⟩,⟨Z2142,(R Z5290 u103 103),Z2142,Z2142⟩,⟨(R u90 Z3007 90),(R Z6160 u116 116),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z459,Z4078,(R Z7199 u116 116),Z459⟩,⟨(R Z1389 u92 92),(R Z4890 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2351,Z5591,Z2351,Z2351⟩,⟨(R u94 Z3221 94),Z6320,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z696 u30 30),Z4324,Z7413,(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5023 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z5736,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,Z6548,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,Z6908,(R u65 Z28 65)⟩,⟨Z966,(R Z4632 u103 103),(R Z7665 u92 92),Z966⟩,⟨Z2034,Z5182,Z2034,Z2034⟩,⟨Z2881,(R Z6046 u88 88),Z2881,Z2881⟩⟩,⟨⟨Z269,Z3881,Z7036,Z269⟩,⟨Z1192,Z4801,Z1192,Z1192⟩,⟨Z2171,Z5431,Z2171,Z2171⟩,⟨(R u127 Z3056 127),Z6198,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4120,(R Z7236 u92 92),(R u15 Z517 15)⟩,⟨Z1447,(R Z4917 u112 112),Z1447,Z1447⟩,⟨Z2367,(R Z5618 u102 102),Z2367,Z2367⟩,⟨(R u127 Z3252 127),(R Z6366 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4364,Z7472,(R u15 Z735 15)⟩,⟨(R u36 Z1770 36),Z5044,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2594,Z5752,Z2594,Z2594⟩,⟨Z3496,Z6579,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,Z6939,(R u65 Z66 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z4688,Z7747,(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2054,Z5219,Z2054,Z2054⟩,⟨(R u49 Z2930 49),Z6087,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3998,(R Z7112 u92 92),(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),Z4837,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2217 108),Z5458,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3125 63),Z6231,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4169,(R Z7295 u92 92),(R (R Z587 u4 4) u44 44)⟩,⟨(R u94 Z1530 94),Z4959,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5649 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),Z6410,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4468,(R (R Z7511 u88 88) u92 92),(R u79 Z754 79)⟩,⟨Z1873,(R Z5064 u102 102),Z1873,Z1873⟩,⟨(R u36 Z2667 36),(R (R Z5807 u102 102) u112 112),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3572,(R Z6618 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,Z6962,(R u65 Z130 65)⟩,⟨(R u22 Z1086 22),Z4733,Z7778,(R u22 Z1086 22)⟩,⟨Z2110,Z5262,Z2110,Z2110⟩,⟨Z2986,Z6120,Z2986,Z2986⟩⟩,⟨⟨(R u68 Z397 68),(R Z4034 u112 112),(R Z7167 u116 116),(R u68 Z397 68)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4858,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2295,(R Z5485 u103 103),Z2295,Z2295⟩,⟨Z3182,Z6272,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z646 79),(R Z4218 u102 102),Z7355,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4997,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z5705,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R Z6462 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z787 79),(R Z4520 u102 102),(R Z7544 u88 88),(R u79 Z787 79)⟩,⟨Z1929,Z5120,Z1929,Z1929⟩,⟨Z2753,(R (R Z5828 u103 103) u112 112),Z2753,Z2753⟩,⟨Z3619,(R Z6664 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3683,Z6884,(R u1 Z9 1)⟩,⟨Z938,(R (R Z4592 u102 102) u103 103),(R Z7645 u92 92),Z938⟩,⟨Z1980,(R Z5160 u102 102),Z1980,Z1980⟩,⟨(R u127 Z2841 127),(R Z5869 u112 112),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3862,Z7009,(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),Z4766,Z7828,(R Z1179 u88 88)⟩,⟨Z2146,Z5296,Z2146,Z2146⟩,⟨(R u90 Z3011 90),Z6166,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4088 u102 102),(R Z7205 u88 88),(R Z483 u26 26)⟩,⟨Z1399,(R Z4899 u112 112),Z1399,Z1399⟩,⟨Z2355,Z5596,Z2355,Z2355⟩,⟨(R u63 Z3232 63),Z6334,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4336 u102 102),(R Z7425 u92 92),(R u94 Z711 94)⟩,⟨(R u36 Z1724 36),(R Z5028 u102 102),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u49 Z2547 49),Z5740,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R Z6559 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z6915,(R u65 Z34 65)⟩,⟨Z971,(R Z4640 u103 103),(R Z7676 u92 92),Z971⟩,⟨Z2038,(R Z5187 u112 112),Z2038,Z2038⟩,⟨Z2899,(R Z6054 u92 92),Z2899,Z2899⟩⟩,⟨⟨(R Z295 u102 102),Z3885,Z7072,(R Z295 u102 102)⟩,⟨(R u22 Z1196 22),Z4806,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u108 Z2176 108),(R Z5439 u112 112),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3063 127),Z6206,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4132,Z7255,(R u79 Z539 79)⟩,⟨(R Z1469 u30 30),Z4922,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2381,(R Z5623 u102 102),Z2381,Z2381⟩,⟨(R u127 Z3256 127),(R Z6374 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4426,(R Z7487 u116 116),(R u15 Z741 15)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5049,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2610 49),(R (R (R Z5792 u102 102) u103 103) u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,Z6588,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z6946 u88 88),(R u65 Z70 65)⟩,⟨Z1064,Z4704,Z7753,Z1064⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R Z5238 u102 102),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u113 Z2946 113),Z6096,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,Z4003,Z7129,Z353⟩,⟨(R u90 Z1268 90),(R Z4845 u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2224 108),Z5462,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3140 63),(R Z6238 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u68 Z593 68),Z4180,(R (R Z7308 u88 88) u92 92),(R u68 Z593 68)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z4964,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R Z2475 u44 44),(R Z5654 u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3273 63),Z6418,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4480 u102 102),(R Z7525 u88 88),(R u15 Z759 15)⟩,⟨Z1886,(R Z5069 u112 112),Z1886,Z1886⟩,⟨(R u49 Z2707 49),(R (R Z5811 u102 102) u112 112),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3582,Z6624,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3827,(R Z6974 u92 92),(R u68 Z178 68)⟩,⟨(R u22 Z1095 22),Z4739,Z7793,(R u22 Z1095 22)⟩,⟨Z2116,Z5266,Z2116,Z2116⟩,⟨(R Z2990 u26 26),Z6131,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z4042,Z7173,(R u1 Z415 1)⟩,⟨Z1343,(R Z4873 u102 102),Z1343,Z1343⟩,⟨Z2318,Z5491,Z2318,Z2318⟩,⟨(R Z3200 u30 30),Z6286,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z657 79),Z4228,Z7394,(R u79 Z657 79)⟩,⟨(R Z1627 u30 30),Z5001,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2531 113),(R Z5719 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,(R Z6472 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z811,Z4531,(R Z7550 u88 88),Z811⟩,⟨Z1933,Z5126,Z1933,Z1933⟩,⟨(R u22 Z2773 22),(R Z5835 u103 103),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3639,Z6670,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z6892,(R u65 Z20 65)⟩,⟨Z948,(R (R Z4608 u102 102) u112 112),(R Z7651 u92 92),Z948⟩,⟨Z1993,(R Z5164 u102 102),Z1993,Z1993⟩,⟨Z2859,Z5915,Z2859,Z2859⟩⟩,⟨⟨Z244,Z3868,Z7015,Z244⟩,⟨(R u22 Z1184 22),Z4773,Z7838,(R u22 Z1184 22)⟩,⟨Z2156,(R Z5303 u112 112),Z2156,Z2156⟩,⟨(R u63 Z3023 63),Z6174,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4098,(R Z7211 u88 88),(R u90 Z495 90)⟩,⟨Z1403,Z4903,Z1403,Z1403⟩,⟨Z2359,Z5601,Z2359,Z2359⟩,⟨(R u63 Z3238 63),Z6344,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z717 94),Z4348,Z7446,(R u94 Z717 94)⟩,⟨Z1737,(R Z5034 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2551 49),Z5744,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,Z6564,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z6922,(R u1 Z42 1)⟩,⟨Z977,(R Z4660 u112 112),(R (R Z7686 u92 92) u116 116),Z977⟩,⟨(R u36 Z2042 36),Z5209,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2909 u88 88),Z6064,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3974,(R Z7085 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1200,Z4811,Z1200,Z1200⟩,⟨Z2182,Z5443,Z2182,Z2182⟩,⟨Z3086,Z6218,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),Z4144,Z7274,(R u79 Z550 79)⟩,⟨(R u94 Z1479 94),Z4930,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z5634 u112 112),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3260 127),(R Z6386 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4448,(R Z7499 u88 88),(R u79 Z745 79)⟩,⟨(R u36 Z1819 36),(R Z5053 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2634 113),(R Z5797 u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3539,Z6595,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3771,(R Z6951 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1072 u86 86),(R Z4712 u112 112),Z7765,(R Z1072 u86 86)⟩,⟨Z2084,Z5245,Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6104,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z376 u4 4),(R Z4016 u102 102),Z7137,(R Z376 u4 4)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z4850 u102 102),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 Z2272 108),(R Z5476 u102 102),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3154 127),(R Z6248 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4194,(R Z7314 u88 88),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z4982 u102 102),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2479 u44 44),Z5660,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3294 127),(R Z6440 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4496,(R Z7530 u88 88),(R u15 Z763 15)⟩,⟨(R (R Z1918 u102 102) u103 103),Z5091,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u113 Z2732 113),(R Z5815 u102 102),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3595,(R Z6644 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3831,(R (R Z6979 u92 92) u116 116),(R u68 Z188 68)⟩,⟨Z1129,(R Z4747 u112 112),(R Z7800 u116 116),Z1129⟩,⟨Z2125,(R Z5279 u102 102),Z2125,Z2125⟩,⟨(R u90 Z2995 90),Z6140,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4052,Z7181,(R u65 Z440 65)⟩,⟨Z1356,(R (R Z4879 u103 103) u112 112),Z1356,Z1356⟩,⟨Z2342,Z5501,Z2342,Z2342⟩,⟨Z3208,Z6298,Z3208,Z3208⟩⟩,⟨⟨Z669,(R Z4240 u112 112),(R Z7401 u88 88),Z669⟩,⟨(R (R Z1657 u88 88) u92 92),Z5006,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2535 113),(R Z5723 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R (R Z6483 u92 92) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4538 u112 112),(R Z7555 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1937,(R Z5139 u102 102),Z1937,Z1937⟩,⟨(R Z2800 u102 102),Z5844,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3656,(R Z6692 u116 116),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,Z6902,(R u65 Z24 65)⟩,⟨Z952,(R Z4618 u102 102),(R (R Z7657 u92 92) u116 116),Z952⟩,⟨Z2030,Z5173,Z2030,Z2030⟩,⟨Z2875,Z6038,Z2875,Z2875⟩⟩,⟨⟨Z262,Z3876,Z7021,Z262⟩,⟨Z1188,Z4781,(R Z7849 u116 116),Z1188⟩,⟨(R u108 Z2165 108),(R Z5309 u112 112),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3045 127),(R Z6186 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4110,Z7223,(R u90 Z504 90)⟩,⟨Z1413,(R Z4912 u102 102),Z1413,Z1413⟩,⟨Z2363,Z5605,Z2363,Z2363⟩,⟨(R u127 Z3248 127),(R (R Z6354 u88 88) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4360,Z7459,(R u15 Z728 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5040,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2575 113),(R Z5748 u112 112),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,Z6570,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3747,Z6933,(R u68 (R u65 Z62 65) 68)⟩,⟨Z985,Z4676,Z7741,Z985⟩,⟨(R u36 Z2047 36),(R Z5214 u103 103),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2917 49),Z6076,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3982,(R (R Z7092 u88 88) u116 116),(R u15 Z314 15)⟩,⟨Z1247,Z4831,Z1247,Z1247⟩,⟨(R Z2210 u44 44),Z5452,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3100 108),(R Z6223 u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4156 u102 102),(R Z7290 u116 116),(R u79 Z557 79)⟩,⟨Z1490,Z4954,Z1490,Z1490⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z5643 u112 112),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3265 63),(R Z6396 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4458,(R (R Z7506 u88 88) u92 92),(R u79 Z749 79)⟩,⟨(R (R u36 (R Z1840 u4 4) 36) u44 44),Z5058,(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R u36 (R Z1840 u4 4) 36) u44 44)⟩,⟨(R u36 Z2655 36),(R Z5802 u102 102),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3553,Z6604,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R (R Z6956 u88 88) u116 116),(R u65 Z126 65)⟩,⟨(R u22 Z1079 22),Z4722,Z7769,(R u22 Z1079 22)⟩,⟨Z2105,Z5255,Z2105,Z2105⟩,⟨Z2965,Z6112,Z2965,Z2965⟩⟩,⟨⟨(R u68 Z380 68),Z4026,Z7151,(R u68 Z380 68)⟩,⟨(R u90 Z1323 90),Z4854,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z5480 u102 102),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u127 Z3165 127),Z6260,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4208,(R Z7334 u92 92),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4988,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z5691,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3316 u112 112),(R Z6455 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z767 15),Z4508,(R (R Z7536 u88 88) u116 116),(R u15 Z767 15)⟩,⟨Z1925,Z5099,Z1925,Z1925⟩,⟨(R u113 Z2743 113),(R (R Z5819 u103 103) u112 112),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,Z6659,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z3847,Z6994,(R (R u68 Z192 68) u100 100)⟩,⟨Z1154,Z4751,Z7806,Z1154⟩,⟨Z2134,(R Z5283 u102 102),Z2134,Z2134⟩,⟨Z3003,Z6148,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z449 65),Z4064,(R Z7190 u92 92),(R u65 Z449 65)⟩,⟨Z1381,(R Z4885 u112 112),Z1381,Z1381⟩,⟨Z2347,Z5506,Z2347,Z2347⟩,⟨Z3214,Z6310,Z3214,Z3214⟩⟩,⟨⟨(R Z692 u30 30),Z4246,(R (R Z7408 u88 88) u116 116),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5010,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2539 113),(R Z5730 u103 103),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,Z6539,Z3418,Z3418⟩⟩,⟨⟨Z864,Z4542,(R Z7563 u88 88),Z864⟩,⟨Z1941,Z5143,Z1941,Z1941⟩,⟨(R (R Z2804 u86 86) u102 102),Z5852,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3665,Z6700,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R Z6708 u116 116),(R u1 Z4 1)⟩,⟨Z917,Z4548,Z7629,Z917⟩,⟨Z1948,(R (R Z5157 u102 102) u103 103),Z1948,Z1948⟩,⟨(R u63 Z2826 63),(R Z5864 u112 112),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3859,Z7002,(R u65 Z221 65)⟩,⟨Z1174,(R Z4760 u103 103),(R Z7820 u116 116),Z1174⟩,⟨Z2143,Z5293,Z2143,Z2143⟩,⟨Z3008,Z6162,Z3008,Z3008⟩⟩,⟨⟨Z472,Z4079,Z7200,Z472⟩,⟨(R Z1390 u92 92),Z4892,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2352,Z5593,Z2352,Z2352⟩,⟨(R u94 Z3222 94),Z6322,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z697 u30 30),Z4326,Z7414,(R Z697 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5024 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z5737,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3436,Z6555,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,Z6910,(R u65 Z29 65)⟩,⟨Z967,(R (R Z4634 u103 103) u112 112),(R (R Z7670 u92 92) u116 116),Z967⟩,⟨(R u36 Z2035 36),(R Z5183 u112 112),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2883,(R Z6048 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z275,Z3882,(R Z7039 u88 88),Z275⟩,⟨(R u22 Z1193 22),Z4802,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u108 Z2173 108),Z5432,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3057 127),Z6199,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4122,Z7248,(R u15 Z518 15)⟩,⟨Z1464,Z4918,Z1464,Z1464⟩,⟨Z2368,(R Z5620 u102 102),Z2368,Z2368⟩,⟨(R u127 Z3253 127),(R Z6368 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4368,Z7473,(R u15 Z736 15)⟩,⟨(R u36 Z1771 36),Z5045,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2595 49),(R (R Z5789 u102 102) u103 103),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,Z6580,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R Z6943 u116 116),(R u65 Z67 65)⟩,⟨Z1023,Z4692,Z7750,Z1023⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u112 112),Z5220,(R (R (R (R Z2077 u100 100) u102 102) u103 103) u112 112),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u112 112)⟩,⟨(R u49 Z2932 49),Z6088,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4000,(R (R Z7115 u92 92) u116 116),(R u79 Z334 79)⟩,⟨(R u90 Z1264 90),Z4838,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2218 108),Z5459,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3126 63),Z6232,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4172,Z7297,(R Z588 u44 44)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z4961,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5650,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),Z6411,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4470,(R Z7522 u88 88),(R u79 Z755 79)⟩,⟨Z1874,(R Z5065 u103 103),Z1874,Z1874⟩,⟨Z2669,(R Z5808 u102 102),Z2669,Z2669⟩,⟨Z3575,(R Z6619 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3814,(R Z6968 u116 116),(R u68 Z172 68)⟩,⟨(R u22 Z1088 22),Z4734,(R Z7779 u116 116),(R u22 Z1088 22)⟩,⟨Z2112,Z5263,Z2112,Z2112⟩,⟨(R Z2987 u26 26),(R Z6122 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4036 u112 112),Z7169,(R Z403 u88 88)⟩,⟨(R u90 Z1334 90),(R (R Z4868 u102 102) u103 103),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2300,(R Z5486 u103 103),Z2300,Z2300⟩,⟨Z3194,Z6280,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z647 79),(R Z4220 u102 102),(R Z7359 u116 116),(R u79 Z647 79)⟩,⟨Z1606,(R Z4998 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2528 113),Z5707,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,(R Z6464 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z789 79),(R Z4522 u103 103),(R Z7546 u88 88),(R u79 Z789 79)⟩,⟨Z1930,Z5122,Z1930,Z1930⟩,⟨Z2767,(R (R Z5832 u103 103) u112 112),Z2767,Z2767⟩,⟨Z3620,Z6666,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R Z6887 u88 88),(R u1 Z12 1)⟩,⟨Z939,(R Z4596 u102 102),(R Z7646 u92 92),Z939⟩,⟨Z1983,(R (R Z5161 u102 102) u112 112),Z1983,Z1983⟩,⟨(R u127 Z2847 127),(R Z5870 u112 112),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3863,Z7010,(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),Z4769,(R Z7830 u116 116),(R Z1180 u88 88)⟩,⟨Z2153,Z5297,Z2153,Z2153⟩,⟨Z3012,Z6168,Z3012,Z3012⟩⟩,⟨⟨(R Z484 u26 26),(R Z4092 u103 103),(R Z7207 u88 88),(R Z484 u26 26)⟩,⟨Z1400,(R Z4900 u112 112),Z1400,Z1400⟩,⟨Z2356,Z5597,Z2356,Z2356⟩,⟨(R u63 Z3234 63),Z6336,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4338 u103 103),(R Z7427 u92 92),(R u94 Z714 94)⟩,⟨(R u36 Z1725 36),(R Z5030 u103 103),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u49 Z2548 49),Z5741,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R Z6560 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z6916,Z35⟩,⟨Z972,(R Z4644 u103 103),(R Z7677 u92 92),Z972⟩,⟨Z2039,(R Z5188 u112 112),Z2039,Z2039⟩,⟨(R Z2906 u116 116),(R Z6056 u92 92),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3886,Z7073,(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1197 22),Z4808,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u108 Z2177 108),Z5440,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3068,Z6210,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z543 79),Z4138,Z7258,(R u79 Z543 79)⟩,⟨(R Z1470 u30 30),Z4924,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2384,(R (R Z5628 u103 103) u112 112),Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R Z6375 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4428,(R Z7491 u88 88),(R u79 Z742 79)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5050,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2619,(R (R Z5793 u102 102) u103 103),Z2619,Z2619⟩,⟨Z3528,(R Z6591 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R (R Z6947 u88 88) u92 92),(R u65 Z71 65)⟩,⟨Z1065,Z4706,(R Z7756 u116 116),Z1065⟩,⟨(R (R (R Z2081 u100 100) u103 103) u112 112),Z5240,(R (R (R Z2081 u100 100) u103 103) u112 112),(R (R (R Z2081 u100 100) u103 103) u112 112)⟩,⟨(R u113 Z2947 113),Z6098,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z369,Z4004,Z7130,Z369⟩,⟨Z1273,Z4846,Z1273,Z1273⟩,⟨(R u108 Z2225 108),Z5463,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3151 127),Z6242,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4184,(R Z7310 u88 88),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z4965,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R Z2476 u44 44),Z5656,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3274 63),Z6426,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4484 u103 103),(R Z7527 u88 88),(R u15 Z760 15)⟩,⟨Z1892,Z5070,Z1892,Z1892⟩,⟨(R u49 Z2719 49),(R (R Z5812 u102 102) u112 112),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,Z6626,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3828,(R Z6975 u92 92),(R u68 Z179 68)⟩,⟨(R (R u22 Z1098 22) u30 30),Z4740,(R Z7794 u116 116),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2119,Z5267,Z2119,Z2119⟩,⟨(R Z2991 u26 26),Z6132,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4044,(R Z7174 u88 88),(R u1 Z426 1)⟩,⟨Z1344,(R Z4874 u102 102),Z1344,Z1344⟩,⟨Z2319,Z5492,Z2319,Z2319⟩,⟨(R Z3201 u30 30),Z6290,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z658 79),Z4232,(R Z7395 u116 116),(R u79 Z658 79)⟩,⟨(R Z1629 u30 30),(R Z5003 u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2532 113),(R Z5720 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R Z6478 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4532,(R Z7551 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1934,Z5127,Z1934,Z1934⟩,⟨Z2774,Z5838,Z2774,Z2774⟩,⟨Z3641,Z6672,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R Z6898 u116 116),(R u65 Z21 65)⟩,⟨Z949,(R Z4612 u102 102),(R Z7652 u92 92),Z949⟩,⟨Z1999,(R Z5167 u103 103),Z1999,Z1999⟩,⟨Z2866,Z6030,Z2866,Z2866⟩⟩,⟨⟨Z247,Z3873,Z7018,Z247⟩,⟨(R u22 Z1185 22),(R Z4775 u102 102),Z7839,(R u22 Z1185 22)⟩,⟨(R Z2157 u44 44),Z5304,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3024 63),Z6176,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4100,(R (R Z7212 u88 88) u116 116),(R u90 Z497 90)⟩,⟨Z1404,Z4906,Z1404,Z1404⟩,⟨Z2360,Z5602,Z2360,Z2360⟩,⟨(R u63 Z3241 63),Z6346,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z719,Z4352,(R Z7450 u116 116),Z719⟩,⟨Z1758,(R Z5035 u103 103),Z1758,Z1758⟩,⟨(R u113 Z2572 113),Z5745,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,Z6566,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R Z6929 u116 116),(R u1 Z43 1)⟩,⟨Z979,Z4664,(R Z7687 u92 92),Z979⟩,⟨(R u36 Z2043 36),Z5210,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6066,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z300,Z3976,(R Z7088 u88 88),Z300⟩,⟨Z1202,Z4812,Z1202,Z1202⟩,⟨Z2187,(R Z5446 u103 103),Z2187,Z2187⟩,⟨(R Z3092 u44 44),Z6219,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4146,(R Z7275 u116 116),(R u79 Z551 79)⟩,⟨(R u94 Z1481 94),Z4934,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2397 u112 112),Z5636,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3261 127),(R Z6388 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4452,(R (R Z7502 u88 88) u92 92),(R u79 Z746 79)⟩,⟨(R u36 Z1821 36),Z5054,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2635 113),(R (R Z5798 u102 102) u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,Z6596,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3773,(R Z6952 u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1074 u86 86),(R Z4716 u112 112),(R Z7766 u116 116),(R Z1074 u86 86)⟩,⟨Z2095,Z5247,Z2095,Z2095⟩,⟨(R u113 Z2956 113),Z6106,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z377,(R Z4018 u103 103),Z7138,Z377⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4851 u103 103),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 Z2278 108),(R (R Z5477 u102 102) u112 112),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3162 127),Z6254,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4196,(R (R Z7317 u88 88) u116 116),Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4984,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),Z5661,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),Z6442,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4498 u112 112),(R Z7531 u88 88),(R u15 Z764 15)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5093 u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u113 Z2733 113),(R Z5816 u102 102),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3596,Z6648,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z3832,(R Z6980 u92 92),(R (R u68 Z189 68) u100 100)⟩,⟨Z1130,Z4748,Z7801,Z1130⟩,⟨Z2130,(R Z5280 u102 102),Z2130,Z2130⟩,⟨Z2997,Z6142,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z441 65),Z4054,(R Z7185 u116 116),(R u65 Z441 65)⟩,⟨Z1364,(R Z4880 u103 103),Z1364,Z1364⟩,⟨Z2343,(R Z5503 u112 112),Z2343,Z2343⟩,⟨Z3211,Z6299,Z3211,Z3211⟩⟩,⟨⟨Z671,Z4242,(R Z7402 u88 88),Z671⟩,⟨Z1659,Z5007,Z1659,Z1659⟩,⟨(R u113 Z2536 113),(R Z5724 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3413,(R Z6486 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4539 u112 112),(R Z7556 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1938,(R Z5140 u103 103),Z1938,Z1938⟩,⟨(R Z2801 u86 86),(R Z5847 u112 112),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3658,Z6694,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R Z6903 u88 88),(R u65 Z25 65)⟩,⟨Z960,(R Z4620 u102 102),(R Z7659 u92 92),Z960⟩,⟨(R u36 Z2031 36),(R Z5174 u112 112),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2877,Z6040,Z2877,Z2877⟩⟩,⟨⟨(R u22 Z263 22),Z3878,Z7032,(R u22 Z263 22)⟩,⟨Z1189,Z4782,(R Z7850 u116 116),Z1189⟩,⟨(R u108 Z2166 108),Z5310,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3049 127),Z6194,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z507,Z4112,(R Z7229 u92 92),Z507⟩,⟨Z1414,Z4914,Z1414,Z1414⟩,⟨Z2364,Z5606,Z2364,Z2364⟩,⟨(R u127 Z3249 127),(R Z6362 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4361,Z7460,(R u15 Z730 15)⟩,⟨(R Z1762 u100 100),Z5041,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2576 113),(R Z5749 u112 112),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3489,Z6572,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R Z6934 u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨Z988,(R Z4680 u112 112),Z7742,Z988⟩,⟨(R u36 Z2048 36),Z5215,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2920 49),Z6078,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3984,(R Z7093 u88 88),(R u15 Z317 15)⟩,⟨(R Z1256 u26 26),(R Z4834 u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2211 u44 44),(R Z5455 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3109 108),Z6226,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z562,(R Z4160 u103 103),Z7292,Z562⟩,⟨Z1499,Z4955,Z1499,Z1499⟩,⟨Z2401,Z5646,Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z6398 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4460,(R (R Z7508 u88 88) u92 92),(R u79 Z750 79)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),Z5060,(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R u36 Z2657 36),(R (R Z5803 u102 102) u112 112),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3555,Z6606,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R Z6957 u88 88),(R u65 Z127 65)⟩,⟨(R u22 Z1080 22),Z4724,Z7770,(R u22 Z1080 22)⟩,⟨Z2107,(R Z5259 u102 102),Z2107,Z2107⟩,⟨Z2966,(R Z6114 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u68 Z386 68),Z4028,(R Z7155 u116 116),(R u68 Z386 68)⟩,⟨(R u90 Z1324 90),(R Z4855 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z5481 u103 103),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u127 Z3166 127),Z6264,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4210,(R Z7336 u92 92),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4989,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),Z5699,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R Z6456 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z768 15),Z4510,(R Z7539 u88 88),(R u15 Z768 15)⟩,⟨Z1926,Z5100,Z1926,Z1926⟩,⟨(R u113 Z2744 113),(R Z5820 u103 103),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3616,Z6660,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),Z3848,Z6997,(R (R u68 Z193 68) u100 100)⟩,⟨Z1155,Z4753,Z7807,Z1155⟩,⟨Z2135,(R Z5285 u103 103),Z2135,Z2135⟩,⟨(R u90 Z3004 90),Z6154,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4072,Z7192,(R u65 Z450 65)⟩,⟨Z1382,Z4886,Z1382,Z1382⟩,⟨Z2348,Z5507,Z2348,Z2348⟩,⟨(R u94 Z3218 94),Z6311,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z693,Z4248,(R Z7409 u88 88),Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5011,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R Z5731 u103 103),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,Z6540,Z3420,Z3420⟩⟩,⟨⟨(R Z888 u26 26),Z4543,(R (R Z7564 u88 88) u116 116),(R Z888 u26 26)⟩,⟨Z1942,(R Z5144 u112 112),Z1942,Z1942⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z5853 u112 112),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3666,(R Z6702 u116 116),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,Z6710,(R u1 Z5 1)⟩,⟨Z922,Z4550,(R Z7643 u92 92),Z922⟩,⟨Z1950,(R Z5158 u102 102),Z1950,Z1950⟩,⟨(R u127 Z2834 127),Z5867,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3860,Z7007,(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),(R Z4764 u112 112),Z7822,(R Z1176 u88 88)⟩,⟨Z2144,(R Z5294 u112 112),Z2144,Z2144⟩,⟨(R u90 Z3009 90),Z6163,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z481,Z4080,Z7201,Z481⟩,⟨(R Z1392 u92 92),Z4897,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2353,(R Z5594 u112 112),Z2353,Z2353⟩,⟨(R u94 Z3223 94),Z6326,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u94 Z705 94),Z4328,(R Z7420 u116 116),(R u94 Z705 94)⟩,⟨Z1712,(R (R Z5025 u102 102) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2545 49),Z5738,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,Z6556,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z6913,(R u65 Z30 65)⟩,⟨Z969,(R (R Z4636 u103 103) u112 112),(R Z7671 u92 92),Z969⟩,⟨(R u36 Z2036 36),Z5185,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2884,Z6050,Z2884,Z2884⟩⟩,⟨⟨Z284,Z3883,Z7051,Z284⟩,⟨(R u22 Z1194 22),(R Z4804 u102 102),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u108 Z2174 108),Z5436,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3061 127),Z6200,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4124,Z7250,(R u15 Z519 15)⟩,⟨Z1465,Z4919,Z1465,Z1465⟩,⟨Z2369,(R (R Z5621 u102 102) u112 112),Z2369,Z2369⟩,⟨(R u127 Z3254 127),(R Z6370 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4422,Z7485,(R u15 Z737 15)⟩,⟨(R u36 Z1772 36),Z5046,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2597 49),(R (R Z5790 u102 102) u103 103),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,Z6586,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z6944,(R u65 Z68 65)⟩,⟨(R u22 Z1025 22),(R Z4696 u112 112),(R Z7751 u116 116),(R u22 Z1025 22)⟩,⟨(R (R (R (R Z2078 u100 100) u102 102) u103 103) u112 112),Z5221,(R (R (R (R Z2078 u100 100) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u100 100) u102 102) u103 103) u112 112)⟩,⟨(R u113 Z2940 113),(R Z6091 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4001,(R Z7116 u92 92),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R Z4840 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2219 108),(R Z5460 u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3127 63),Z6234,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4174 u112 112),Z7305,(R (R Z590 u4 4) u44 44)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z4962 u112 112),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5651,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),Z6412,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4472,(R Z7523 u88 88),(R u79 Z757 79)⟩,⟨Z1879,Z5066,Z1879,Z1879⟩,⟨Z2700,(R Z5809 u102 102),Z2700,Z2700⟩,⟨Z3578,(R Z6620 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3823,(R Z6972 u92 92),(R u68 Z173 68)⟩,⟨(R u22 Z1089 22),Z4736,Z7781,(R u22 Z1089 22)⟩,⟨Z2113,(R Z5264 u112 112),Z2113,Z2113⟩,⟨(R Z2988 u26 26),(R Z6124 u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z406,Z4038,(R Z7170 u116 116),Z406⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z4870 u102 102),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2303,(R Z5487 u103 103),Z2303,Z2303⟩,⟨Z3198,(R Z6282 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),(R Z4224 u103 103),(R Z7380 u116 116),(R u79 Z648 79)⟩,⟨Z1623,Z4999,Z1623,Z1623⟩,⟨(R u113 Z2529 113),(R (R Z5717 u102 102) u103 103),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,(R Z6466 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z790 79),(R Z4524 u103 103),(R Z7548 u88 88),(R u79 Z790 79)⟩,⟨Z1931,(R Z5123 u112 112),Z1931,Z1931⟩,⟨(R u22 Z2768 22),(R (R Z5833 u103 103) u112 112),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3632,Z6667,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R Z6889 u92 92),(R u1 Z18 1)⟩,⟨Z940,(R Z4600 u102 102),(R (R Z7649 u92 92) u116 116),Z940⟩,⟨Z1989,(R Z5162 u102 102),Z1989,Z1989⟩,⟨(R u127 Z2850 127),(R Z5871 u112 112),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,Z7012,(R u65 Z237 65)⟩,⟨Z1181,Z4771,(R Z7831 u116 116),Z1181⟩,⟨Z2154,Z5300,Z2154,Z2154⟩,⟨Z3018,Z6170,Z3018,Z3018⟩⟩,⟨⟨(R Z485 u26 26),Z4094,(R Z7208 u88 88),(R Z485 u26 26)⟩,⟨Z1401,Z4901,Z1401,Z1401⟩,⟨Z2357,(R Z5599 u102 102),Z2357,Z2357⟩,⟨(R u63 Z3235 63),(R Z6338 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z715,(R Z4340 u103 103),(R (R Z7431 u92 92) u116 116),Z715⟩,⟨Z1729,(R (R Z5032 u103 103) u112 112),Z1729,Z1729⟩,⟨(R u49 Z2549 49),Z5742,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,Z6562,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z6917,(R u1 Z40 1)⟩,⟨Z974,(R Z4648 u103 103),(R Z7683 u92 92),Z974⟩,⟨Z2040,Z5190,Z2040,Z2040⟩,⟨(R (R Z2907 u88 88) u116 116),Z6062,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3895,(R Z7079 u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1198 22),(R Z4809 u112 112),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u108 Z2178 108),Z5441,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3071,Z6211,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z544 79),Z4140,Z7259,(R u79 Z544 79)⟩,⟨(R Z1471 u30 30),Z4926,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2393,(R Z5629 u103 103),Z2393,Z2393⟩,⟨(R u127 Z3258 127),(R Z6378 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4436 u102 102),(R Z7494 u88 88),(R u79 Z743 79)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5051 u112 112),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2632 113),(R (R Z5795 u102 102) u103 103),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R Z6592 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3767,(R Z6949 u88 88),Z88⟩,⟨(R Z1070 u86 86),Z4708,Z7757,(R Z1070 u86 86)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5243 u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2952 113),Z6100,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z374 u4 4),Z4006,(R Z7134 u116 116),(R Z374 u4 4)⟩,⟨Z1280,Z4847,Z1280,Z1280⟩,⟨Z2241,(R (R Z5473 u102 102) u103 103),Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z6244,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u68 Z602 68),Z4186,(R Z7311 u88 88),(R u68 Z602 68)⟩,⟨(R u94 Z1542 94),Z4979,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2477 u44 44),Z5658,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3291 127),Z6434,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4488,(R (R Z7528 u88 88) u116 116),(R u15 Z761 15)⟩,⟨Z1894,Z5071,Z1894,Z1894⟩,⟨(R u113 Z2727 113),(R (R Z5813 u102 102) u112 112),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,Z6630,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3829,(R Z6976 u92 92),(R u68 Z181 68)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z4742 u102 102),(R Z7795 u116 116),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2121,(R (R Z5277 u102 102) u103 103),Z2121,Z2121⟩,⟨Z2992,Z6136,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),Z4046,(R Z7176 u92 92),(R u65 Z434 65)⟩,⟨Z1349,(R Z4875 u102 102),Z1349,Z1349⟩,⟨Z2321,Z5494,Z2321,Z2321⟩,⟨(R Z3202 u30 30),Z6292,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z659 79),Z4236,(R Z7398 u88 88),(R u79 Z659 79)⟩,⟨(R Z1630 u30 30),(R Z5004 u103 103),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2533 113),(R (R Z5721 u102 102) u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R Z6479 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4534,(R Z7553 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1935,(R Z5129 u102 102),Z1935,Z1935⟩,⟨Z2781,(R Z5839 u112 112),Z2781,Z2781⟩,⟨Z3652,(R Z6690 u116 116),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,Z6899,(R u65 Z22 65)⟩,⟨Z950,(R Z4616 u102 102),(R Z7653 u92 92),Z950⟩,⟨Z2001,(R (R Z5168 u103 103) u112 112),Z2001,Z2001⟩,⟨Z2871,Z6032,Z2871,Z2871⟩⟩,⟨⟨Z256,Z3874,(R Z7019 u116 116),Z256⟩,⟨(R u22 Z1186 22),(R Z4776 u103 103),(R Z7840 u116 116),(R u22 Z1186 22)⟩,⟨(R u108 Z2163 108),(R Z5307 u112 112),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3025 63),(R Z6178 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z498,Z4104,(R Z7213 u88 88),Z498⟩,⟨Z1411,Z4908,Z1411,Z1411⟩,⟨Z2361,Z5603,Z2361,Z2361⟩,⟨(R u63 Z3242 63),Z6348,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4354 u112 112),Z7452,(R u15 Z726 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5038 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2573 113),Z5746,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3462,Z6567,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,Z6930,(R u1 Z44 1)⟩,⟨Z981,Z4668,Z7733,Z981⟩,⟨Z2044,Z5211,Z2044,Z2044⟩,⟨(R (R Z2911 u88 88) u116 116),Z6068,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3978,(R Z7089 u88 88),(R u15 Z308 15)⟩,⟨Z1207,Z4826,Z1207,Z1207⟩,⟨Z2189,(R Z5450 u112 112),Z2189,Z2189⟩,⟨(R Z3094 u44 44),Z6220,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4148,Z7276,(R u79 Z555 79)⟩,⟨(R u94 Z1482 94),Z4935,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R (R Z2398 u102 102) u112 112),Z5637,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3263 127),(R (R Z6390 u88 88) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4454 u112 112),(R (R Z7503 u88 88) u92 92),(R u79 Z747 79)⟩,⟨(R u36 Z1824 36),Z5055,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2636 113),(R Z5799 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,Z6598,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3774,(R Z6953 u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1075,(R Z4718 u112 112),(R Z7767 u116 116),Z1075⟩,⟨Z2096,Z5251,Z2096,Z2096⟩,⟨(R u113 Z2958 113),Z6108,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z378 u4 4),(R Z4020 u103 103),Z7146,(R Z378 u4 4)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4852,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u108 Z2284 108),(R Z5478 u102 102),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3163 127),Z6255,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4202,(R Z7319 u88 88),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4986,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),Z5662,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3297 127),Z6446,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4500 u112 112),(R Z7532 u88 88),(R u15 Z765 15)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5094 u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2738 113),(R Z5817 u103 103),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,Z6650,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3842,(R Z6981 u92 92),(R (R u68 Z190 68) u100 100)⟩,⟨Z1135,Z4749,Z7802,Z1135⟩,⟨Z2131,(R (R Z5281 u102 102) u112 112),Z2131,Z2131⟩,⟨(R u90 Z3001 90),Z6144,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4056,Z7186,(R u65 Z446 65)⟩,⟨Z1366,(R Z4881 u103 103),Z1366,Z1366⟩,⟨Z2344,(R Z5504 u112 112),Z2344,Z2344⟩,⟨(R u94 Z3212 94),(R Z6302 u92 92),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z684,Z4243,(R Z7404 u88 88),Z684⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5008 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z5728 u103 103) u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3415,Z6535,Z3415,Z3415⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4540 u112 112),(R (R Z7561 u88 88) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1939,Z5141,Z1939,Z1939⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z5848 u112 112),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3661,Z6696,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,(R Z6905 u92 92),(R u65 Z26 65)⟩,⟨Z961,(R Z4624 u103 103),(R Z7660 u92 92),Z961⟩,⟨Z2032,Z5178,Z2032,Z2032⟩,⟨Z2878,Z6042,Z2878,Z2878⟩⟩,⟨⟨(R u22 Z264 22),Z3879,(R Z7034 u116 116),(R u22 Z264 22)⟩,⟨Z1190,Z4783,Z7851,Z1190⟩,⟨Z2168,Z5311,Z2168,Z2168⟩,⟨(R u127 Z3050 127),Z6195,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,Z4114,(R Z7231 u92 92),Z512⟩,⟨(R Z1415 u26 26),Z4915,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2365,Z5607,Z2365,Z2365⟩,⟨(R u127 Z3250 127),(R Z6363 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4362,Z7464,(R u15 Z731 15)⟩,⟨(R Z1763 u102 102),Z5042,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2577 113),Z5750,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3493,Z6576,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,Z6936,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z995 u4 4),Z4682,Z7744,(R Z995 u4 4)⟩,⟨(R u36 Z2049 36),Z5216,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2921 49),Z6079,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3990,(R Z7094 u88 88),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),Z4835,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2212 u44 44),(R Z5456 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6227,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z565,Z4164,(R Z7293 u88 88),Z565⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z4957 u102 102),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5647 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6399 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4464,(R (R (R Z7509 u88 88) u92 92) u116 116),(R u79 Z751 79)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u44 44),Z5061,(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,⟨(R u36 Z2664 36),(R Z5804 u102 102),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3560,Z6607,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,(R Z6958 u88 88),(R u65 Z128 65)⟩,⟨(R u22 Z1082 22),Z4728,Z7775,(R u22 Z1082 22)⟩,⟨Z2108,(R Z5260 u103 103),Z2108,Z2108⟩,⟨Z2976,(R Z6116 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u68 Z390 68),Z4030,Z7156,(R u68 Z390 68)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4856,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z5483 u103 103),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3175,Z6266,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),Z4211,(R (R Z7340 u92 92) u116 116),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4991,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),(R Z5702 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,(R Z6458 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z785 79),Z4512,(R Z7542 u88 88),(R u79 Z785 79)⟩,⟨Z1927,Z5116,Z1927,Z1927⟩,⟨(R u113 Z2745 113),(R (R Z5824 u103 103) u112 112),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3617,(R Z6662 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3849,(R Z6998 u116 116),(R u1 Z200 1)⟩,⟨Z1167,Z4755,Z7813,Z1167⟩,⟨Z2136,(R (R Z5288 u103 103) u112 112),Z2136,Z2136⟩,⟨Z3005,Z6155,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z452 65),Z4074,Z7193,(R u65 Z452 65)⟩,⟨Z1387,Z4887,Z1387,Z1387⟩,⟨Z2349,Z5508,Z2349,Z2349⟩,⟨(R u94 Z3219 94),Z6312,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z694 u30 30),Z4252,(R Z7410 u88 88),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5021 u102 102) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,(R Z5734 u112 112),Z2541,Z2541⟩,⟨Z3432,Z6544,Z3432,Z3432⟩⟩,⟨⟨(R u90 Z904 90),Z4544,(R (R Z7565 u88 88) u116 116),(R u90 Z904 90)⟩,⟨Z1943,Z5145,Z1943,Z1943⟩,⟨Z2806,Z5856,Z2806,Z2806⟩,⟨Z3671,(R Z6703 u116 116),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3682,Z6711,(R u1 Z6 1)⟩,⟨Z935,Z4552,(R Z7644 u92 92),Z935⟩,⟨Z1978,(R Z5159 u102 102),Z1978,Z1978⟩,⟨(R u127 Z2837 127),Z5868,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,Z7008,(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),Z4765,(R Z7827 u116 116),(R Z1177 u88 88)⟩,⟨Z2145,Z5295,Z2145,Z2145⟩,⟨(R u90 Z3010 90),Z6164,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4086 u102 102),(R (R Z7203 u88 88) u92 92),(R Z482 u26 26)⟩,⟨Z1393,(R Z4898 u112 112),Z1393,Z1393⟩,⟨Z2354,Z5595,Z2354,Z2354⟩,⟨Z3224,Z6328,Z3224,Z3224⟩⟩,⟨⟨(R u94 Z707 94),(R Z4334 u102 102),(R Z7424 u92 92),(R u94 Z707 94)⟩,⟨(R u36 Z1723 36),(R Z5027 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2546 49),(R Z5739 u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,(R Z6558 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R Z6914 u116 116),(R u65 Z32 65)⟩,⟨Z970,(R Z4638 u103 103),(R (R Z7675 u92 92) u116 116),Z970⟩,⟨(R u36 Z2037 36),Z5186,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2888,Z6052,Z2888,Z2888⟩⟩,⟨⟨(R Z294 u86 86),Z3884,(R Z7054 u88 88),(R Z294 u86 86)⟩,⟨(R u22 Z1195 22),(R Z4805 u103 103),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u108 Z2175 108),Z5438,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3062 127),Z6202,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4130,(R Z7254 u116 116),(R u15 Z531 15)⟩,⟨(R Z1468 u30 30),Z4920,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2380,(R Z5622 u102 102),Z2380,Z2380⟩,⟨(R u127 Z3255 127),(R Z6372 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4424,(R Z7486 u116 116),(R u15 Z738 15)⟩,⟨Z1811,(R Z5047 u112 112),Z1811,Z1811⟩,⟨(R u49 Z2598 49),(R (R Z5791 u102 102) u103 103),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,Z6587,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z6945,(R u65 Z69 65)⟩,⟨Z1063,Z4700,Z7752,Z1063⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),Z5236,(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R u113 Z2943 113),(R Z6092 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4002,(R Z7117 u92 92),(R u79 Z343 79)⟩,⟨(R u90 Z1267 90),(R Z4841 u103 103),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2223 108),Z5461,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3128 63),Z6235,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4176 u112 112),(R Z7307 u88 88),(R (R Z591 u4 4) u44 44)⟩,⟨(R u94 Z1536 94),Z4963,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5652,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z6416,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z758,(R Z4478 u102 102),(R Z7524 u88 88),Z758⟩,⟨Z1885,Z5068,Z1885,Z1885⟩,⟨(R u49 Z2706 49),(R Z5810 u102 102),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3579,Z6622,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3826,(R Z6973 u92 92),(R u68 Z175 68)⟩,⟨(R u22 Z1092 22),Z4738,Z7792,(R u22 Z1092 22)⟩,⟨Z2115,Z5265,Z2115,Z2115⟩,⟨(R Z2989 u26 26),Z6130,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4040,(R Z7171 u116 116),(R u1 Z414 1)⟩,⟨Z1341,(R (R Z4872 u102 102) u112 112),Z1341,Z1341⟩,⟨Z2312,(R Z5490 u112 112),Z2312,Z2312⟩,⟨(R Z3199 u30 30),(R Z6284 u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z656 79),Z4226,Z7382,(R u79 Z656 79)⟩,⟨Z1624,Z5000,Z1624,Z1624⟩,⟨(R u113 Z2530 113),(R Z5718 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R Z6470 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z792 79),Z4528,(R (R Z7549 u88 88) u116 116),(R u79 Z792 79)⟩,⟨Z1932,Z5124,Z1932,Z1932⟩,⟨(R u22 Z2769 22),(R (R Z5834 u103 103) u112 112),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3637,Z6668,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,Z6891,(R u65 Z19 65)⟩,⟨Z941,(R Z4604 u102 102),(R Z7650 u92 92),Z941⟩,⟨Z1990,(R Z5163 u102 102),Z1990,Z1990⟩,⟨(R Z2855 u103 103),Z5872,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,Z7014,(R u65 Z239 65)⟩,⟨(R u22 Z1183 22),Z4772,Z7832,(R u22 Z1183 22)⟩,⟨Z2155,Z5301,Z2155,Z2155⟩,⟨(R u63 Z3019 63),Z6172,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z492,Z4096,(R Z7209 u88 88),Z492⟩,⟨Z1402,Z4902,Z1402,Z1402⟩,⟨Z2358,(R Z5600 u103 103),Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R Z6340 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4344,(R Z7432 u92 92),(R u94 Z716 94)⟩,⟨Z1730,(R Z5033 u103 103),Z1730,Z1730⟩,⟨(R u49 Z2550 49),(R Z5743 u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,Z6563,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R Z6918 u88 88),(R u1 Z41 1)⟩,⟨Z975,Z4656,(R (R Z7685 u92 92) u116 116),Z975⟩,⟨(R u36 Z2041 36),Z5192,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6063,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3922,(R (R Z7083 u88 88) u92 92),(R (R Z298 u86 86) u102 102)⟩,⟨Z1199,Z4810,Z1199,Z1199⟩,⟨Z2180,Z5442,Z2180,Z2180⟩,⟨Z3075,Z6212,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z545 79),Z4142,Z7263,(R u79 Z545 79)⟩,⟨(R u94 Z1478 94),(R Z4928 u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5630 u103 103),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3259 127),(R Z6380 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4440 u103 103),(R (R Z7498 u88 88) u116 116),(R u79 Z744 79)⟩,⟨(R Z1817 u103 103),(R Z5052 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2633 113),(R Z5796 u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,Z6594,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R Z6950 u88 88),(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),(R Z4710 u112 112),Z7764,(R Z1071 u86 86)⟩,⟨Z2083,Z5244,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6102,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z375 u4 4),Z4008,Z7135,(R Z375 u4 4)⟩,⟨Z1287,Z4848,Z1287,Z1287⟩,⟨(R u108 Z2271 108),(R Z5474 u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3153 127),(R Z6246 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4188,(R Z7313 u88 88),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z4980,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2478,(R Z5659 u112 112),Z2478,Z2478⟩,⟨(R u127 Z3292 127),Z6436,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4492,(R Z7529 u88 88),(R u15 Z762 15)⟩,⟨Z1896,Z5089,Z1896,Z1896⟩,⟨(R u113 Z2731 113),(R Z5814 u102 102),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3593,Z6632,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3830,(R Z6978 u92 92),(R u68 Z184 68)⟩,⟨(R (R u22 Z1102 22) u30 30),Z4744,Z7799,(R (R u22 Z1102 22) u30 30)⟩,⟨Z2122,(R Z5278 u102 102),Z2122,Z2122⟩,⟨Z2994,Z6138,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z437 65),Z4048,Z7178,(R u65 Z437 65)⟩,⟨Z1355,(R Z4877 u103 103),Z1355,Z1355⟩,⟨Z2326,(R Z5499 u112 112),Z2326,Z2326⟩,⟨(R Z3203 u30 30),(R Z6294 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4238 u112 112),(R (R Z7399 u88 88) u92 92),(R u79 Z660 79)⟩,⟨Z1631,Z5005,Z1631,Z1631⟩,⟨(R u113 Z2534 113),(R Z5722 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R (R Z6482 u92 92) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4536,(R (R Z7554 u88 88) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1936,Z5136,Z1936,Z1936⟩,⟨Z2790,(R Z5843 u112 112),Z2790,Z2790⟩,⟨Z3654,(R Z6691 u116 116),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3701,Z6901,(R u65 Z23 65)⟩,⟨Z951,(R Z4617 u102 102),(R Z7654 u92 92),Z951⟩,⟨Z2002,(R Z5169 u103 103),Z2002,Z2002⟩,⟨Z2872,Z6034,Z2872,Z2872⟩⟩,⟨⟨(R u22 Z261 22),Z3875,Z7020,(R u22 Z261 22)⟩,⟨Z1187,(R Z4780 u112 112),(R Z7841 u116 116),Z1187⟩,⟨(R u108 Z2164 108),(R Z5308 u112 112),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3037 63),Z6182,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4108 u112 112),(R Z7214 u88 88),(R u90 Z501 90)⟩,⟨Z1412,Z4910,Z1412,Z1412⟩,⟨Z2362,(R Z5604 u112 112),Z2362,Z2362⟩,⟨(R u63 Z3247 63),(R Z6350 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4356 u112 112),Z7454,(R u15 Z727 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5039,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2574 113),(R Z5747 u112 112),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3465,Z6568,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R Z6932 u88 88),(R u1 Z45 1)⟩,⟨Z983,Z4672,Z7740,Z983⟩,⟨Z2045,(R Z5213 u102 102),Z2045,Z2045⟩,⟨Z2912,Z6072,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3980,(R Z7091 u88 88),(R u15 Z309 15)⟩,⟨Z1235,Z4827,Z1235,Z1235⟩,⟨Z2203,Z5451,Z2203,Z2203⟩,⟨(R Z3096 u44 44),(R Z6222 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4154 u102 102),Z7288,(R u79 Z556 79)⟩,⟨(R u94 Z1483 94),Z4953,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2399 u102 102),Z5640,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3264,(R Z6394 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),(R Z4456 u112 112),(R (R Z7505 u88 88) u92 92),(R u79 Z748 79)⟩,⟨(R u36 Z1830 36),Z5056,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2645 u116 116),(R Z5801 u102 102),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3546,Z6600,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R Z6955 u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u22 Z1077 22),(R Z4720 u112 112),Z7768,(R u22 Z1077 22)⟩,⟨Z2104,(R Z5254 u112 112),Z2104,Z2104⟩,⟨Z2961,Z6110,Z2961,Z2961⟩⟩,⟨⟨(R Z379 u4 4),Z4024,Z7148,(R Z379 u4 4)⟩,⟨(R u90 Z1322 90),Z4853,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z5479 u102 102),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3164 127),Z6256,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4204,(R Z7333 u92 92),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4987 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z5676 u102 102) u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3299 127),(R Z6454 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4504,(R Z7535 u88 88),(R u15 Z766 15)⟩,⟨(R Z1922 u102 102),(R Z5098 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),(R Z5818 u103 103),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,Z6658,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3843,Z6993,(R (R u68 Z191 68) u100 100)⟩,⟨Z1153,Z4750,Z7804,Z1153⟩,⟨Z2133,(R Z5282 u102 102),Z2133,Z2133⟩,⟨Z3002,Z6146,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z447 65),Z4062,(R Z7188 u88 88),(R u65 Z447 65)⟩,⟨Z1367,(R Z4882 u103 103),Z1367,Z1367⟩,⟨Z2345,(R Z5505 u112 112),Z2345,Z2345⟩,⟨(R u94 Z3213 94),(R Z6303 u92 92),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z689,Z4244,(R Z7407 u88 88),Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5009,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),(R Z5729 u103 103),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z6536,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4541,(R Z7562 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1940,Z5142,Z1940,Z1940⟩,⟨(R (R Z2803 u86 86) u102 102),Z5850,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3663,Z6698,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,Z6907,(R u65 Z27 65)⟩,⟨Z964,(R Z4628 u103 103),(R (R Z7664 u92 92) u116 116),Z964⟩,⟨Z2033,(R Z5179 u112 112),Z2033,Z2033⟩,⟨Z2880,Z6043,Z2880,Z2880⟩⟩,⟨⟨(R u22 Z267 22),Z3880,(R Z7035 u116 116),(R u22 Z267 22)⟩,⟨Z1191,Z4800,Z1191,Z1191⟩,⟨Z2169,Z5312,Z2169,Z2169⟩,⟨(R u127 Z3051 127),Z6196,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4116,(R (R Z7235 u92 92) u116 116),(R u15 Z513 15)⟩,⟨(R Z1418 u26 26),Z4916,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2366,(R (R Z5617 u102 102) u103 103),Z2366,Z2366⟩,⟨(R u127 Z3251 127),(R Z6364 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4363,(R Z7471 u116 116),(R u15 Z732 15)⟩,⟨Z1765,(R Z5043 u112 112),Z1765,Z1765⟩,⟨(R Z2593 u116 116),Z5751,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3495,Z6578,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,Z6937,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),Z4684,Z7746,(R u68 Z999 68)⟩,⟨Z2050,(R Z5218 u112 112),Z2050,Z2050⟩,⟨(R u49 Z2926 49),Z6080,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3992,(R Z7108 u92 92),(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),Z4836,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2214 u44 44),Z5457,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,Z6230,Z3124,Z3124⟩⟩,⟨⟨Z577,Z4168,Z7294,Z577⟩,⟨(R u94 Z1529 94),(R Z4958 u103 103),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5648 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R Z6402 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4466,(R (R Z7510 u88 88) u92 92),(R u79 Z753 79)⟩,⟨Z1871,Z5062,Z1871,Z1871⟩,⟨(R u36 Z2666 36),(R Z5806 u102 102),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3561,Z6608,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,Z6961,(R u65 Z129 65)⟩,⟨(R u22 Z1083 22),Z4732,Z7776,(R u22 Z1083 22)⟩,⟨Z2109,Z5261,Z2109,Z2109⟩,⟨Z2977,Z6118,Z2977,Z2977⟩⟩,⟨⟨(R u68 Z392 68),Z4032,Z7157,(R u68 Z392 68)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4857,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R Z5484 u103 103) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3177,Z6268,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z4212,(R Z7341 u92 92),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4995,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),(R Z5703 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z6460 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z786 79),(R Z4518 u102 102),(R (R Z7543 u88 88) u116 116),(R u79 Z786 79)⟩,⟨Z1928,(R Z5118 u102 102),Z1928,Z1928⟩,⟨Z2750,(R Z5825 u103 103),Z2750,Z2750⟩,⟨Z3618,(R Z6663 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3854,Z6999,(R u1 Z201 1)⟩,⟨Z1168,Z4757,Z7814,Z1168⟩,⟨Z2141,(R Z5289 u103 103),Z2141,Z2141⟩,⟨(R u90 Z3006 90),Z6156,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z455,Z4076,Z7195,Z455⟩,⟨(R Z1388 u92 92),Z4888,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2350,Z5587,Z2350,Z2350⟩,⟨Z3220,Z6316,Z3220,Z3220⟩⟩,⟨⟨(R Z695 u30 30),Z4320,(R Z7411 u92 92),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5022 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),Z5735,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,Z6547,Z3433,Z3433⟩⟩,⟨⟨(R u90 Z905 90),Z4546,(R Z7566 u88 88),(R u90 Z905 90)⟩,⟨Z1944,Z5146,Z1944,Z1944⟩,⟨(R u63 Z2814 63),(R Z5857 u112 112),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3672,(R Z6704 u116 116),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35714 ok35714)
