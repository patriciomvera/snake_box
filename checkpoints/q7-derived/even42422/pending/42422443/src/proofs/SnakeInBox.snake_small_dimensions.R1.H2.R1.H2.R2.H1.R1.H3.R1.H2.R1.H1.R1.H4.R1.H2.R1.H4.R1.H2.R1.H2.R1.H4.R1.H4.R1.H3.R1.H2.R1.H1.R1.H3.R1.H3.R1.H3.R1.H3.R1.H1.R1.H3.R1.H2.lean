import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s33833 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260777) (lf 1062970465587003452) (lf 155653)) (node (lf 417827) (lf 8855392002071987912728) (lf 417827) (lf 417827)) (node (lf 51132458688525) (lf 122606955561002) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960495) (lf 9002758786880050085908) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885787659) (lf 878294296783290396) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578863022218) (lf 8855256902879259574312) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605092925651) (lf 108864469516356) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664461525) (lf 945846087204700196) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422724115) (lf 954870335869190202) (lf 3422724115) (lf 3422724115)) (node (lf 102816619585683) (lf 8855392018564662329398) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733373595) (lf 747672308692598792) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975724) (lf 93465468239914) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805780617) (lf 8855220860888101011472) (lf 10805780617) (lf 10805780617)) (node (lf 1564859) (lf 105012756152332) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 747674510937079820) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 1062970465587003440) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 114356189265988) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 9150341751067296202780) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523139655) (lf 14965768240) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722499121) (lf 1098959680723943444) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5167521805) (lf 878297596123529256) (lf 5167521805) (lf 5167521805)) (node (lf 7315365937) (lf 8855392010868080934952) (lf 7315365937) (lf 7315365937)) (node (lf 46734814781461) (lf 108864469794886) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 936838889426518052) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 954876383787122766) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512781245968695334) (lf 1080980466318344268) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 68725718605853) (lf 74773770403848) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 4563861552) (lf 2056415) (lf 2056415))) (node (node (lf 14698111115) (lf 9298239956233342550032) (lf 14698111115) (lf 14698111115)) (node (lf 5167947781) (lf 860280997248581652) (lf 5167947781) (lf 5167947781)) (node (lf 7449944167) (lf 76972793659404) (lf 7449944167) (lf 7449944167)) (node (lf 3277113) (lf 111055641018424) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 878301992559493136) (lf 936859780147445834) (lf 2617319431)) (node (lf 31339370061863) (lf 7600896313666168111132) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092016033906830) (lf 105015306321970) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896979) (lf 747687701318516772) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956875) (lf 837765199141748782) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 7600896323561772761134) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1098999268176199772) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 936839987327336486) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312389) (lf 1135024766928781398) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136297) (lf 9298276025712291807322) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510666338460) (lf 1098953083654209544) (lf 121510666338460) (lf 121510666338460)) (node (lf 3293443) (lf 129749620326448) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 9150341748868272947224) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047094343) (lf 1004396186398179364) (lf 7047094343) (lf 7047094343)) (node (lf 8121032745) (lf 990868890009960460) (lf 8121032745) (lf 8121032745)) (node (lf 3342661) (lf 945870276460675128) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2751602697) (lf 783715955561054232) (lf 1099008059235991656) (lf 2751602697)) (node (lf 89464347826477860678582280) (lf 8855419025868775440412) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965201) (lf 14966128696) (lf 7583965201) (lf 7583965201)) (node (lf 112434676557187077582389332) (lf 909817289648767012) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10035389090457605734408) (lf 1135002774548742190) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7583703081) (lf 9150539919346505515054) (lf 7583703081) (lf 7583703081)) (node (lf 16644751572) (lf 8707493781512778776584) (lf 16644751572) (lf 16644751572)) (node (lf 68727329366077) (lf 1062942977795948586) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 702640711807500304) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 122604673859592) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 666609713886167052) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 936859778536783920) (lf 3522841) (lf 3522841))) (node (node (lf 1564833) (lf 8855256894083166552088) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 1004400584578973734) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 8117477196528920117260) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 134148203774012) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 909835981346619460) (lf 1204357)) (node (lf 1466531) (lf 9298140881439586730008) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 1004418177033715754) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 936830091722620948) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 837759151358033948) (lf 10403029131) (lf 10403029131)) (node (lf 3288686605) (lf 7822257249148155150376) (lf 3288686605) (lf 3288686605)) (node (lf 133604958691475) (lf 122609640030276) (lf 133604958691475) (lf 133604958691475)) (node (lf 9298276040563618513108) (lf 1098968476816998436) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10403094675) (lf 1080966176089964602) (lf 10403094675) (lf 10403094675)) (node (lf 12013838485) (lf 9150666024534118629430) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029675162) (lf 765686706665242632) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609204256988) (lf 8707755008982864412714) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6107144219) (lf 8855256889685120040976) (lf 6107144219) (lf 6107144219)) (node (lf 21475328056) (lf 891817738975625228) (lf 21475328056) (lf 21475328056)) (node (lf 7047258149) (lf 765688907030675468) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 1099008059235991600) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 1098993765584617540) (lf 4630618117)) (node (lf 100617059360903) (lf 7600842270470639566876) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920481182758518798) (lf 122608834625584) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577312605488242360368) (lf 909808493555908628) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 86321394720901) (lf 878304193193394216) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315169293) (lf 8855419032465845207080) (lf 7315169293) (lf 7315169293)) (node (lf 64327672045589) (lf 1004417079669555274) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 801731996492890150) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 1080977173353726030) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 1117012562409111628) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369933) (lf 891787497708126216) (lf 8389369933) (lf 8389369933)) (node (lf 2023615) (lf 115454224302128) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 6862891440528599253016) (lf 33537050976269) (lf 33537050976269)) (node (lf 6912860231) (lf 105013293023252) (lf 6912860231) (lf 6912860231)) (node (lf 108203214782563847118569510) (lf 76969840934924) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391803) (lf 6979878968) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 927831143100301328) (lf 9002956974950468698186) (lf 10134560903)) (node (lf 57728185999399) (lf 9297996768450533867548) (lf 57728185999399) (lf 57728185999399)) (node (lf 663631) (lf 1004423675128807474) (lf 663631) (lf 663631)) (node (lf 16443662547) (lf 765702099828031524) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 927837191689322542) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664227982) (lf 9297996778346138517550) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134471) (lf 1099008064269221996) (lf 14430134471) (lf 14430134471)) (node (lf 16980599027) (lf 1062940778772791334) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 1117024659922944112) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 860268901815189512) (lf 8120639513) (lf 8120639513)) (node (lf 1827031) (lf 74773770567688) (lf 1827031) (lf 1827031)) (node (lf 3383707) (lf 114354578554928) (lf 3383707) (lf 3383707))) (node (node (lf 8117288054694580748428) (lf 783709903146827800) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5436383241) (lf 122606552842276) (lf 5436383241) (lf 5436383241)) (node (lf 7315742763) (lf 891789696731480076) (lf 7315742763) (lf 7315742763)) (node (lf 3293515) (lf 115455700910136) (lf 3293515) (lf 3293515)))) (node (node (node (lf 92918464454791) (lf 89620398833688) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919873962120) (lf 9298275991627431346204) (lf 92919873962120) (lf 92919873962120)) (node (lf 14027440272) (lf 108864469516348) (lf 14027440272) (lf 14027440272)) (node (lf 13724936101522781798484) (lf 1062939679261065252) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88520417976457) (lf 927848737836482614) (lf 88520417976457) (lf 88520417976457)) (node (lf 3288670225) (lf 9150666020136072118318) (lf 3288670225) (lf 3288670225)) (node (lf 16644751512) (lf 9002677715489687502856) (lf 16644751512) (lf 16644751512)) (node (lf 14020088513050675347516) (lf 93463052222506) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1253401) (lf 9297861653864642740240) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 1004417075240370184) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 6272631652368769122316) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 1062960569982206000) (lf 3440927) (lf 3440927))) (node (node (lf 1564827) (lf 7822257240352062128152) (lf 1564827) (lf 1564827)) (node (lf 981897982089117834) (lf 1004411579695415334) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389501005) (lf 936825695286984716) (lf 8389501005) (lf 8389501005)) (node (lf 3408225) (lf 1062958370958917692) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1062958370958917700) (lf 1204359)) (node (lf 15369314469) (lf 6715371533333206204444) (lf 15369314469) (lf 15369314469)) (node (lf 51132458639373) (lf 1062954526829281322) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 1098959680723877908) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 927848736091652124) (lf 13624270987) (lf 13624270987)) (node (lf 7315218469) (lf 927833887450169384) (lf 7315218469) (lf 7315218469)) (node (lf 8929188018558074372242) (lf 129757338239044) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 90166933356580) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 113262784528460) (lf 14161207443) (lf 14161207443)) (node (lf 11946721428) (lf 1116994970222952506) (lf 11946721428) (lf 11946721428)) (node (lf 6241869909) (lf 765686710423339016) (lf 6241869909) (lf 6241869909)) (node (lf 210014909153390) (lf 1062942977796407338) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 6107389979) (lf 9297996761853464100880) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 936853735249412108) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8707628891700623392780) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 111055640952888) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9463472261) (lf 107212852977692) (lf 134148204068932) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 9297942725255005323292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405666967751) (lf 122610311200816) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731837136) (lf 7748524305053594992660) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 85771571798154) (lf 954870334661230632) (lf 85771571798154) (lf 85771571798154)) (node (lf 1433647) (lf 9298275998224501112872) (lf 1433647) (lf 1433647)) (node (lf 16443416787) (lf 1099000918181838922) (lf 16443416787) (lf 16443416787)) (node (lf 1693419988264583272) (lf 891803990382477350) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108257235091) (lf 981901280086278228) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 1135043453861691468) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51132995575837) (lf 1062924286098341896) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050873) (lf 134148203675696) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164980977407000588) (lf 9150287705672744402968) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035945575865442498) (lf 1004411578487455764) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781927) (lf 990868890009927692) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 936857579513495608) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355835527) (lf 981891930814890000) (lf 945870277937086544) (lf 13355835527)) (node (lf 57727649128485) (lf 981870486714155036) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465169) (lf 14965833784) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 7305676355290286866468) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 981880387217866798) (lf 13892968591) (lf 13892968591)) (node (lf 3288719377) (lf 1080959575597350958) (lf 3288719377) (lf 3288719377)) (node (lf 14430036119) (lf 6272523563778688778248) (lf 14430036119) (lf 14430036119)) (node (lf 16846315739) (lf 9002956955159259398182) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838659603) (lf 6198790635077291409424) (lf 5838659603) (lf 5838659603)) (node (lf 33539064487979) (lf 860280996443275272) (lf 33539064487979) (lf 33539064487979)) (node (lf 2883676) (lf 7674737322161552801800) (lf 2883676) (lf 2883676)) (node (lf 3522833) (lf 129749620391984) (lf 3522833) (lf 3522833))) (node (node (lf 990879889489035404) (lf 8043564126041450856472) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1477237857751449608) (lf 1004411579561197604) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 15906726091) (lf 76972793823244) (lf 15906726091) (lf 15906726091)) (node (lf 3457359) (lf 134148204068920) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92919001325701) (lf 963859940656201752) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 7600842277067709333544) (lf 1400875) (lf 1400875)) (node (lf 16107839632) (lf 120959097602108) (lf 16107839632) (lf 16107839632)) (node (lf 139104664576213) (lf 891802890870915108) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 720655664502898824) (lf 1080963977066709046) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289668611578869858322) (lf 9150422830154240180278) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 67626072694859) (lf 738665109437841416) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 93463052255274) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1261038683667218440) (lf 7600815242275805528080) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8389107771) (lf 105012488110088) (lf 8389107771) (lf 8389107771)) (node (lf 1892515) (lf 738667309266403340) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 114356189265968) (lf 3178789) (lf 3178789))) (node (node (lf 1826967) (lf 927825091357147160) (lf 1826967) (lf 1826967)) (node (lf 44535388921925) (lf 122606687420454) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135039063399416036) (lf 1062926485121990668) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3514795) (lf 990902974870536252) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1062960569982206020) (lf 1335435)) (node (lf 88859811120685952419553314) (lf 7822176177757792567324) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100344237589254090412032012) (lf 105015306240048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974385) (lf 945837291111645204) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 1080971123422527516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094042149) (lf 1116985074618302504) (lf 4094042149) (lf 4094042149)) (node (lf 51132995625029) (lf 1004417079401119814) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 8707755005684329529380) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 131952334995532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152365310100) (lf 9298239979323086733370) (lf 134152365310100) (lf 134152365310100)) (node (lf 51133398294605) (lf 74771354484744) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105567) (lf 891810587452260400) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 1116971880478769168) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 122604942589964) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 891789696731316236) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 6979813432) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 878287698908119056) (lf 9003002008747719229510) (lf 11074117765)) (node (lf 26940786663461) (lf 8855256896282189807644) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297862) (lf 129757338239024) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663525072) (lf 8117513229723985657876) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 3154255887) (lf 1080971124227833896) (lf 3154255887) (lf 3154255887)) (node (lf 11142328842871013457934) (lf 8855256906177794457646) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14832803989) (lf 115461539561554) (lf 14832803989) (lf 14832803989)) (node (lf 17249018101) (lf 91266444820518) (lf 17249018101) (lf 17249018101))) (node (node (lf 117108525703317) (lf 981902379597906006) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655849) (lf 9150666041026793046100) (lf 3825655849) (lf 3825655849)) (node (lf 121510733455517) (lf 936823494652952584) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162371) (lf 114354578489392) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 6862945483724127797272) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 1004418175557320724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274537) (lf 891789696731414540) (lf 7047274537) (lf 7047274537)) (node (lf 3178821) (lf 936859778536783928) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 1135014318145765392) (lf 8707854110164899299410) (lf 1122313)) (node (lf 31339370061833) (lf 8855364982673246896156) (lf 31339370061833) (lf 31339370061833)) (node (lf 7583965261) (lf 115461539381304) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 90163711967268) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 1116988373152940067) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583703087) (lf 8043708253324154880046) (lf 7583703087) (lf 7583703087)) (node (lf 16711868629) (lf 630578719186059272) (lf 16711868629) (lf 16711868629)) (node (lf 16846119099) (lf 93463052156970) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282175639) (lf 8855121781696298680336) (lf 12282175639) (lf 12282175639)) (node (lf 11585104750433446215706) (lf 122604673761288) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 942181) (lf 936823496263729160) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 990900775847247920) (lf 3326229) (lf 3326229))) (node (node (lf 157231907782670) (lf 6863008534118911098904) (lf 157231907782670) (lf 157231907782670)) (node (lf 58829979623499) (lf 1062972118612672548) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846250187) (lf 891789699013197836) (lf 16846250187) (lf 16846250187)) (node (lf 3359063) (lf 115454224400444) (lf 3359063) (lf 3359063)))) (node (node (node (lf 756683911430455428) (lf 1080971123154092056) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129204361715851) (lf 9150368779262130241576) (lf 129204361715851) (lf 129204361715851)) (node (lf 102157552558725185994768402) (lf 129755190755388) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028053) (lf 90164517371940) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 936836693155217544) (lf 102265520750650) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12282388627) (lf 1116992771199696950) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439179) (lf 7674584199774221926408) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 1062942977796046890) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268893321) (lf 6715398548333900709904) (lf 10268893321) (lf 10268893321)) (node (lf 499741) (lf 1004384090159480844) (lf 499741) (lf 499741)) (node (lf 1990851) (lf 738667311682322444) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 115455700910128) (lf 3326245) (lf 3326245))) (node (node (lf 10805813393) (lf 1116976278525280280) (lf 10805813393) (lf 10805813393)) (node (lf 51132458688581) (lf 860285396771553322) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554573168868) (lf 7748371182666264117268) (lf 138554573168868) (lf 138554573168868)) (node (lf 3260771) (lf 114356189265980) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 129749620686908) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 9150539907251877609496) (lf 1351843) (lf 1351843)) (node (lf 59928551710733) (lf 1004411579963850794) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 81367618945044) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 783715955829489692) (lf 5033271307) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 9150404808059149271080) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211795902611) (lf 122608834625604) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549861) (lf 990882084149493796) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570207763) (lf 963877535123947578) (lf 5570207763) (lf 5570207763)) (node (lf 133603213631667) (lf 9150539923744552026166) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855819) (lf 747672308961034248) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 1062942977796112426) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 720660063086346376) (lf 9150368766067990708240) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564855) (lf 105012756185100) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 765688905688498188) (lf 7315726437) (lf 7315726437)) (node (lf 3424553) (lf 1098999263142838320) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1062963868517138500) (lf 1409359877)) (node (lf 127005338443943) (lf 9297915703657241051164) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028331806791) (lf 12818350128) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129454063665) (lf 81368424349716) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42333143932933) (lf 819747502097350696) (lf 42333143932933) (lf 42333143932933)) (node (lf 7315267597) (lf 9150539916047970631720) (lf 7315267597) (lf 7315267597)) (node (lf 64327135158293) (lf 1062958376529264710) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 8707800041680603316260) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182728842672787832836) (lf 963883583041880142) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512781245968695318) (lf 1117009263874179148) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6241820749) (lf 1062924286098276360) (lf 6241820749) (lf 6241820749)) (node (lf 2056383) (lf 108856349229104) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 6198808653873847435288) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115943859833552900) (lf 1004396185324437524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 1062926485121531916) (lf 7047274567) (lf 7047274567)) (node (lf 3309881) (lf 114354578554936) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2617434119) (lf 837759150552727568) (lf 8707800062571324244042) (lf 2617434119)) (node (lf 26940786663433) (lf 7822257242551085383708) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 122607492431922) (lf 1712209) (lf 1712209)) (node (lf 7718199347) (lf 747687701855387684) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 878304193596047406) (lf 9731956871) (lf 9731956871)) (node (lf 855780147877691534) (lf 7822257252446690033710) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1540295949585891398) (lf 1099000919389798492) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 8389615707) (lf 91266444886054) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295474325) (lf 1080983770423492698) (lf 14295474325) (lf 14295474325)) (node (lf 66524279136281) (lf 9298276037806919712880) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553297944732) (lf 891787497708224520) (lf 138553297944732) (lf 138553297944732)) (node (lf 3318163) (lf 134148203708464) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 9297915701458217795608) (lf 121506840682637) (lf 121506840682637)) (node (lf 5436399625) (lf 105014366699556) (lf 5436399625) (lf 5436399625)) (node (lf 108807751488355205487820840) (lf 76972793757708) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424585) (lf 990906273405468728) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2751668233) (lf 878297595049787416) (lf 2751668233) (lf 2751668233)) (node (lf 92919941079177) (lf 9298140883638609985564) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965201) (lf 134153237332024) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250681444) (lf 936838887815643172) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 79724190736521) (lf 1135014320159031342) (lf 79724190736521) (lf 79724190736521)) (node (lf 401425) (lf 9298113871936450363438) (lf 401425) (lf 401425)) (node (lf 14363033752) (lf 666607515668217864) (lf 14363033752) (lf 14363033752)) (node (lf 68727329235005) (lf 1098971775351783466) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 7822122127965194256400) (lf 14429642887) (lf 14429642887)) (node (lf 855786745484361882) (lf 891817738707189768) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 666609714423037964) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 945866977925742640) (lf 3391773) (lf 3391773))) (node (node (lf 1826977) (lf 9150404799263056248856) (lf 1826977) (lf 1826977)) (node (lf 120410416439435) (lf 122606687027238) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 8707773006888699510796) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539291) (lf 909835981346619452) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 936857579513495620) (lf 1335429)) (node (lf 1351717) (lf 9150666008041444212760) (lf 1351717) (lf 1351717)) (node (lf 51132727140365) (lf 990896932791222314) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194287) (lf 945837291111579668) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 878304192388087836) (lf 11476770955) (lf 11476770955)) (node (lf 7315267627) (lf 8855274917277769089064) (lf 7315267627) (lf 7315267627)) (node (lf 133605092909203) (lf 122610311200836) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 891802890871013412) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 1080971125435793466) (lf 12013707411) (lf 12013707411)) (node (lf 16443138213) (lf 9298239977124063477814) (lf 16443138213) (lf 16443138213)) (node (lf 9224371956933029609626) (lf 765686707470549000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 8117504234619358806058) (lf 1007735) (lf 1007735))) (node (node (lf 6107127827) (lf 9150404794865009737744) (lf 6107127827) (lf 6107127827)) (node (lf 21475328048) (lf 1004411577950584844) (lf 21475328048) (lf 21475328048)) (node (lf 7852630117) (lf 7305676342096147333132) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 936846586007912498) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 1062970465587003460) (lf 2483200005)) (node (lf 127005875364007) (lf 7822203199355556839452) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300615) (lf 114362027737136) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312604388730732592) (lf 945837291111743508) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 702640716170477700) (lf 107213658619944) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7315365901) (lf 9298140890235679752232) (lf 7315365901) (lf 7315365901)) (node (lf 64327135043605) (lf 1004418179181199434) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393833) (lf 91263223595046) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182981046451145187332) (lf 1117005970372755534) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135801968418983) (lf 1135026961187029068) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241755165) (lf 936823494652919816) (lf 6241755165) (lf 6241755165)) (node (lf 1958111) (lf 120952453529648) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 702645109854011416) (lf 51129237020685) (lf 51129237020685)) (node (lf 5302181895) (lf 105013293056020) (lf 5302181895) (lf 5302181895)) (node (lf 16040911047) (lf 76970377805836) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 129749620391992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 927848735286345744) (lf 8707854105766852788298) (lf 11208302727)) (node (lf 57727112241161) (lf 927827290380402716) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965263) (lf 1099000916571226162) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 765702100364902436) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 927848737299611694) (lf 13892706443) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 927837185985052718) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650899) (lf 1099008066416705644) (lf 16577650899) (lf 16577650899)) (node (lf 16980599019) (lf 945847186716393510) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910035) (lf 1117024662070427760) (lf 1677910035) (lf 1677910035)) (node (lf 66524279021593) (lf 1004384089891045384) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827023) (lf 1062924286098440200) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 115454224400432) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489084564) (lf 7600842268271616311320) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7046995977) (lf 105014366863396) (lf 7046995977) (lf 7046995977)) (node (lf 7181262891) (lf 909804095509397516) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 1098993765584617528) (lf 3391821) (lf 3391821)))) (node (node (node (lf 92919001325703) (lf 107212584878104) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919873962120) (lf 6715398561528040243240) (lf 92919873962120) (lf 92919873962120)) (node (lf 131955422773392) (lf 122608834625596) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936103172250566740) (lf 7674647265562168016932) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 114908697043081) (lf 954870335600754742) (lf 114908697043081) (lf 114908697043081)) (node (lf 7583703081) (lf 9298239972726016966702) (lf 7583703081) (lf 7583703081)) (node (lf 16644735128) (lf 6125057697579801018376) (lf 16644735128) (lf 16644735128)) (node (lf 14020088513050675216444) (lf 936842186350592042) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31337759285257) (lf 6420223621556246741008) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 945860934235734024) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 738667307924226060) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 1098989367538040880) (lf 3473695) (lf 3473695))) (node (node (lf 1826971) (lf 8855274908481676066840) (lf 1826971) (lf 1826971)) (node (lf 1053955576127045770) (lf 1004413778718703654) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091627) (lf 8707800028486463782924) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440993) (lf 1098987168514752572) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 936859778536783940) (lf 1335431)) (node (lf 1026913085091496068) (lf 6862945485923151052828) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551661581) (lf 1062972119015325738) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 81367887446036) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 954870333855924252) (lf 11476885643) (lf 11476885643)) (node (lf 4093992973) (lf 954855485617045544) (lf 4093992973) (lf 4093992973)) (node (lf 8929206032956583854226) (lf 134153237332036) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 1062939679261229092) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 116561319460940) (lf 12013756563) (lf 12013756563)) (node (lf 16376021156) (lf 1135009369000869946) (lf 16376021156) (lf 16376021156)) (node (lf 6241869901) (lf 8707628889501600137224) (lf 6241869901) (lf 6241869901)) (node (lf 2105595) (lf 97860293378096) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 927820693310636048) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 945860934504169484) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 76969572433932) (lf 7852564517) (lf 7852564517)) (node (lf 3309875) (lf 114354578489400) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000343173) (lf 107214597963811) (lf 1099008059235991620) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 6863008536317934354460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858267791) (lf 12818645040) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663541484) (lf 7748542319452104507412) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 85771370446980) (lf 963877533915988008) (lf 85771370446980) (lf 85771370446980)) (node (lf 26941189349415) (lf 819750794793762862) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295916693) (lf 945870283775557712) (lf 14295916693) (lf 14295916693)) (node (lf 1693419988264583224) (lf 936839987327270950) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10537312403) (lf 1080980471888609364) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161174) (lf 9150666037728258162766) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718556701) (lf 1098953083654176776) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050865) (lf 4563894320) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164998020038606868) (lf 9297861658262689251352) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 963883583311200390) (lf 1004413777510744084) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15503777959) (lf 76972793724940) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 945864778902454328) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 1080953530431176720) (lf 9002956978249003581520) (lf 11208417415)) (node (lf 31338833158153) (lf 1080949679992700956) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843434513) (lf 122608834625592) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 7674611236765148987428) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 981891932828155950) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703087) (lf 1116988373153185838) (lf 7583703087) (lf 7583703087)) (node (lf 16577650839) (lf 630578717843881992) (lf 16577650839) (lf 16577650839)) (node (lf 16846315707) (lf 1062940778773151782) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 6420151563962208682000) (lf 5838921751) (lf 5838921751)) (node (lf 67624059232307) (lf 105012487651336) (lf 67624059232307) (lf 67624059232307)) (node (lf 23623073872) (lf 891787499989942280) (lf 23623073872) (lf 23623073872)) (node (lf 3178773) (lf 134148203774000) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 8855220865286147522584) (lf 221207) (lf 221207)) (node (lf 1477237857751433224) (lf 1004413778584485924) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 15906726059) (lf 1062926485121695756) (lf 15906726059) (lf 15906726059)) (node (lf 3162451) (lf 108856349327420) (lf 3162451) (lf 3162451)))) (node (node (node (lf 92919001391241) (lf 963877532842246168) (lf 92919001391241) (lf 92919001391241)) (node (lf 3959808043) (lf 7822203205952626606120) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 122610311200828) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 936838887815708708) (lf 16980549875) (lf 16980549875))) (node (node (lf 936828446616682632) (lf 1080971125167358006) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11289920813158002606098) (lf 9297996782744185028662) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12765696388745191374874) (lf 738665109706276872) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067245789) (lf 891806189405831210) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1261038683667202056) (lf 8855193839290336739344) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4094124061) (lf 1098983321566609416) (lf 4094124061) (lf 4094124061)) (node (lf 1990891) (lf 7305649320498383061004) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 1062963868517138480) (lf 3195173) (lf 3195173))) (node (node (lf 1564815) (lf 954846689524023320) (lf 1564815) (lf 1564815)) (node (lf 51132727140427) (lf 1062954526560845862) (lf 51132727140427) (lf 51132727140427)) (node (lf 131957302051044) (lf 9003074034455920082956) (lf 131957302051044) (lf 131957302051044)) (node (lf 3539297) (lf 111057654333500) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1098989367538040900) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 7895963154052764991516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947084) (lf 12818251824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913457) (lf 990873288056438804) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 1116999920441557020) (lf 1155085) (lf 1155085)) (node (lf 3288637453) (lf 1134999473396219944) (lf 3288637453) (lf 3288637453)) (node (lf 64327672045651) (lf 945864786217418822) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 8117477209723059650596) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 131954482479180) (lf 1220629) (lf 1220629)) (node (lf 16375906452) (lf 9298276008120105762874) (lf 16375906452) (lf 16375906452)) (node (lf 51133398294557) (lf 891787497708060680) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 936846584397054000) (lf 2105535) (lf 2105535))) (node (node (lf 12550627475) (lf 8855364976076177129488) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1062954524816015372) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 909804095509233676) (lf 16443547813) (lf 16443547813)) (node (lf 3506487) (lf 129749620326456) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074183301) (lf 878294295977984016) (lf 1062958370959196230) (lf 11074183301)) (node (lf 31338833174565) (lf 9150404801462079504412) (lf 31338833174565) (lf 31338833174565)) (node (lf 8191291231262545068174) (lf 134153237332016) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 9002956945263654748180) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 1116999921246863400) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 9150404811357684154414) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416725) (lf 1098993770618060882) (lf 16443416725) (lf 16443416725)) (node (lf 140754200477940) (lf 1098969576328527910) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10268876933) (lf 1080981569252753494) (lf 10268876933) (lf 10268876933)) (node (lf 3825655833) (lf 9298239993616737894484) (lf 3825655833) (lf 3825655833)) (node (lf 139103053766813) (lf 945830694041911304) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195139) (lf 115454224334896) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230805) (lf 756688305382555672) (lf 121506572230805) (lf 121506572230805)) (node (lf 5436399685) (lf 1004423673115541524) (lf 5436399685) (lf 5436399685)) (node (lf 8121032805) (lf 909804095509331980) (lf 8121032805) (lf 8121032805)) (node (lf 3195205) (lf 990902974870536248) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1677795335) (lf 878287699444989976) (lf 9003002015344788996178) (lf 1677795335)) (node (lf 57728186064937) (lf 8043735265026314502172) (lf 57728186064937) (lf 57728186064937)) (node (lf 5436448785) (lf 122609640030264) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867123) (lf 90163980402724) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035389073414974177288) (lf 1116988376039227438) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 62125695688721) (lf 9150512897748741242926) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430150809) (lf 7305541231908302716936) (lf 14430150809) (lf 14430150809)) (node (lf 9298289549712696230074) (lf 936842186350526506) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429659287) (lf 9150269686876188377104) (lf 14429659287) (lf 14429659287)) (node (lf 102816351084699) (lf 105012487749640) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 8707800026287440527368) (lf 942183) (lf 942183)) (node (lf 3375385) (lf 108858631045168) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 819738700165857304) (lf 1319067) (lf 1319067)) (node (lf 99739700883462732043010058) (lf 1099000915631702052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250155) (lf 8707754992490189996044) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 120952453627964) (lf 3424599) (lf 3424599)))) (node (node (node (lf 756688309476966532) (lf 1116999920173121560) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 837765199679471754) (lf 9297942731852075089960) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438002440724053245970) (lf 129757338239036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980582645) (lf 891802890870947876) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 107214866579514) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 1135007169977614390) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139091) (lf 738665112659066888) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 1098971775351881770) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88520954912905) (lf 6862972500923845558288) (lf 88520954912905) (lf 88520954912905)) (node (lf 1024061) (lf 1004393985764278284) (lf 1024061) (lf 1024061)) (node (lf 1990819) (lf 8707601870102859120652) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 1062964968028782640) (lf 3162407) (lf 3162407))) (node (node (lf 10805780625) (lf 1134990677303197720) (lf 10805780625) (lf 10805780625)) (node (lf 59928551710789) (lf 105014769418282) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 747678905225494548) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 1062963868517138492) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 134148204068924) (lf 1106053)) (node (lf 1368227) (lf 9298113859841822457880) (lf 1368227) (lf 1368227)) (node (lf 51132727140421) (lf 936853737262678058) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194347) (lf 81367887380500) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033287691) (lf 878297595318222876) (lf 5033287691) (lf 5033287691)) (node (lf 3288686629) (lf 9297978760649094119464) (lf 3288686629) (lf 3288686629)) (node (lf 133605361361107) (lf 122609103093828) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549845) (lf 90166933291044) (lf 16980549845) (lf 16980549845))) (node (node (lf 5570453523) (lf 981886984287633466) (lf 5570453523) (lf 5570453523)) (node (lf 133603213598867) (lf 9298113876334496874550) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 747672311913824264) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606910172) (lf 7674737340853250474026) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269787) (lf 9297942718657935556624) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 105012756250636) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 765688906225369100) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 129749620686896) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 990907372917112900) (lf 2483101701)) (node (lf 100616656707719) (lf 6862972507520915324956) (lf 100616656707719) (lf 100616656707719)) (node (lf 12322785372643846045710) (lf 14965833776) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13577312605488510992464) (lf 81370840268820) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5167620109) (lf 878301994170105896) (lf 5167620109) (lf 5167620109)) (node (lf 4093943821) (lf 9298113868637915480104) (lf 4093943821) (lf 4093943821)) (node (lf 64327672045637) (lf 1062972120894373958) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 1062939679261524004) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046451145187346) (lf 981897981551394894) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11437512781245968597014) (lf 1135023662652096588) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8389369941) (lf 1098953083654111240) (lf 8389369941) (lf 8389369941)) (node (lf 2023663) (lf 111055640920112) (lf 2023663) (lf 2023663))) (node (node (lf 8043618171440365453450) (lf 6420169582758764707864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 105013292957716) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1098955282677366796) (lf 7047274535) (lf 7047274535)) (node (lf 3326265) (lf 115454224400440) (lf 3326265) (lf 3326265)))) (node (node (node (lf 4765048839) (lf 878304191582781456) (lf 9002947967751213940810) (lf 4765048839)) (node (lf 57727649128487) (lf 8855274910680699322396) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465229) (lf 1004411580500721714) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 747687705076613156) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 95668450983982) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260774) (lf 8855274920576303972398) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1540295949585891350) (lf 129755190755432) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8389615675) (lf 1062940778772758566) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295408773) (lf 1117012567442522202) (lf 14295408773) (lf 14295408773)) (node (lf 3825541145) (lf 860264503768612872) (lf 3825541145) (lf 3825541145)) (node (lf 138553297895580) (lf 936823494653018120) (lf 138553297895580) (lf 138553297895580)) (node (lf 3350935) (lf 108856349327408) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 6715398552731947221016) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047012361) (lf 105014366765092) (lf 7047012361) (lf 7047012361)) (node (lf 1925227) (lf 1062926485121630220) (lf 1925227) (lf 1925227)) (node (lf 3457353) (lf 114356189265976) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79790579942186610048679940) (lf 878301993096364056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919873962120) (lf 9150666010240467468316) (lf 92919873962120) (lf 92919873962120)) (node (lf 132505178595473) (lf 12818350140) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724936103172250681428) (lf 990882084149395492) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 114908697059469) (lf 878304194132918326) (lf 114908697059469) (lf 114908697059469)) (node (lf 925745) (lf 8855419035764380090414) (lf 925745) (lf 925745)) (node (lf 136353804877976) (lf 666607516205088776) (lf 136353804877976) (lf 136353804877976)) (node (lf 68726792364093) (lf 801734196187250730) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 8855139796094808195088) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078634) (lf 1004411577682149384) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 666609714691473420) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 990902974870536240) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 9297978751853001097240) (lf 1269911) (lf 1269911)) (node (lf 129206509461643) (lf 105014501015590) (lf 129206509461643) (lf 129206509461643)) (node (lf 8389533805) (lf 9002920912068589207564) (lf 8389533805) (lf 8389533805)) (node (lf 3318163) (lf 936857579513495612) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 945864778902454340) (lf 1597573)) (node (lf 10773348921001831055364) (lf 9298239960631389061144) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928820162573) (lf 1004423674591936554) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943823) (lf 990873288056373268) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 89620667269148) (lf 13624254603) (lf 13624254603)) (node (lf 4093992997) (lf 9150422822457658785832) (lf 4093992997) (lf 4093992997)) (node (lf 8929206034056162730178) (lf 12818645060) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147507) (lf 909817289648930852) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 1116999922454822970) (lf 14161191059) (lf 14161191059)) (node (lf 16443138197) (lf 9298276005921082507318) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956382669815962) (lf 765686708007419912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 936842187961401386) (lf 1007727) (lf 1007727))) (node (node (lf 3959644171) (lf 9297978747454954586128) (lf 3959644171) (lf 3959644171)) (node (lf 21475295280) (lf 909832137485139980) (lf 21475295280) (lf 21475295280)) (node (lf 7315693637) (lf 7674611223571009454092) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 4563894328) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 1098999263142838340) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 8855220867485170778140) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405666967755) (lf 115461539381296) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107217) (lf 990873288056537108) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 702640716170477700) (lf 927848736896958504) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11068316686594471133196) (lf 9150666016837537234984) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 12544308438262509879364) (lf 1004423676739420234) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528440393785) (lf 91263492030502) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86321931657363) (lf 1135020368882270286) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418967) (lf 1117024657037197388) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369885) (lf 945830694041878536) (lf 8389369885) (lf 8389369885)) (node (lf 1958079) (lf 6979780656) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569877) (lf 7822122132363240767512) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023109831) (lf 122605479100436) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 909804095509299212) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 134148203774008) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 954870333050617872) (lf 9003002010946742485066) (lf 13355786375)) (node (lf 31339370061861) (lf 954848888547278876) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465169) (lf 12818284600) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 765702100633337892) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 954870335063883822) (lf 11745222791) (lf 11745222791)) (node (lf 3288719401) (lf 954858784151928878) (lf 3288719401) (lf 3288719401)) (node (lf 14430134423) (lf 6051162634893771505672) (lf 14430134423) (lf 14430134423)) (node (lf 16980599003) (lf 1098969576328691750) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 1135039060579942512) (lf 3691192343) (lf 3691192343)) (node (lf 11511308765289750265880) (lf 1004392885984198664) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 23623073872) (lf 1098953083654275080) (lf 23623073872) (lf 23623073872)) (node (lf 3457297) (lf 120952453627952) (lf 3457297) (lf 3457297))) (node (node (lf 990879889489084556) (lf 7822203197156533583896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7047094281) (lf 122606552907812) (lf 7047094281) (lf 7047094281)) (node (lf 16040960235) (lf 936825693676273676) (lf 16040960235) (lf 16040960235)) (node (lf 3359055) (lf 1062970465587003448) (lf 3359055) (lf 3359055)))) (node (node (node (lf 84122371432581) (lf 927848735823216664) (lf 84122371432581) (lf 84122371432581)) (node (lf 11342758024) (lf 6862972514117985091624) (lf 11342758024) (lf 11342758024)) (node (lf 131955422773392) (lf 122609103093820) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104933028083) (lf 90163980468260) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114909770817677) (lf 963877534855512118) (lf 114909770817677) (lf 114909770817677)) (node (lf 7583703057) (lf 9298276001523035996206) (lf 7583703057) (lf 7583703057)) (node (lf 1794139) (lf 6272631650169745866760) (lf 1794139) (lf 1794139)) (node (lf 14020088513050138345532) (lf 93465468141610) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1261038683667218452) (lf 6715371526736136437776) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 499771) (lf 1004418174752014344) (lf 499771) (lf 499771)) (node (lf 1990887) (lf 738667308461096972) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 945870276460675120) (lf 3490079) (lf 3490079))) (node (node (lf 1237135) (lf 9150422813661565763608) (lf 1237135) (lf 1237135)) (node (lf 1053962173196812426) (lf 1004418176765280294) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091621) (lf 8117513225325939146764) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473761) (lf 936859778536783932) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3342709) (lf 945866977925742660) (lf 1597575)) (node (lf 1368103) (lf 756690504405811228) (lf 1368103) (lf 1368103)) (node (lf 59929625468941) (lf 1098983323848310826) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040714415) (lf 81368424316948) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 963877533110681628) (lf 13624369291) (lf 13624369291)) (node (lf 7315365931) (lf 981877083783921704) (lf 7315365931) (lf 7315365931)) (node (lf 8929206034056095482002) (lf 134155384815684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 7674737337554715590692) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 117660831105100) (lf 14161240211) (lf 14161240211)) (node (lf 16376021140) (lf 8043735281518988918842) (lf 16376021140) (lf 16376021140)) (node (lf 8389369947) (lf 74770549178376) (lf 8389369947) (lf 8389369947)) (node (lf 2105591) (lf 97860561813552) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 954842291477512208) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 990896930777956364) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 76969840869388) (lf 6778560549) (lf 6778560549)) (node (lf 3326259) (lf 115454224334904) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11074084997) (lf 136352529055779) (lf 936857581124190278) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 819740899189112860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 14966128688) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507124990160) (lf 8117477200926966628372) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 85771571798148) (lf 981891932425502760) (lf 85771571798148) (lf 85771571798148)) (node (lf 61026049777679) (lf 7822239238048180518958) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206611) (lf 990907379560972370) (lf 134705007206611) (lf 134705007206611)) (node (lf 1693419988264484920) (lf 945847186716229670) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 86321931657349) (lf 1117009268907638868) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107989974220062870) (lf 9150566961834990714964) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718491165) (lf 74771354583048) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018097) (lf 108856349261872) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164998020038606860) (lf 6420223625954293252120) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1035941177349128326) (lf 936853735786283028) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720617126) (lf 1062926485121597452) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522881) (lf 108858631045176) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 1080971122617221136) (lf 990906274210873424) (lf 13355901063)) (node (lf 57728185999397) (lf 1116978477548535836) (lf 57728185999397) (lf 57728185999397)) (node (lf 663629) (lf 122609103093816) (lf 663629) (lf 663629)) (node (lf 16309182643) (lf 765702103586127908) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 1080959579020197934) (lf 1187857) (lf 1187857)) (node (lf 3288719401) (lf 1135002771931103278) (lf 3288719401) (lf 3288719401)) (node (lf 118211661586583) (lf 630578718380752904) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 93462246850602) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893331) (lf 6715299469142098378768) (lf 10268893331) (lf 10268893331)) (node (lf 11585104750433446281258) (lf 122604673695752) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 2883664) (lf 8707754990291166740488) (lf 2883664) (lf 2883664)) (node (lf 3277077) (lf 936857579513495600) (lf 3277077) (lf 3277077))) (node (node (lf 221199) (lf 9150368770466037219352) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 1004423674189283364) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1098955282677530636) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 111055641018428) (lf 3277139) (lf 3277139)))) (node (node (node (lf 6198790635083801870468) (lf 981891931351760920) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102816082649227) (lf 7895990182247599030312) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 12818645052) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662549) (lf 90166933258276) (lf 16443662549) (lf 16443662549))) (node (node (lf 936836693155233932) (lf 1116999922186387510) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11289920815357025861650) (lf 927841584031563830) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12765696388745191309338) (lf 738665110243147784) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105067180253) (lf 936842186350624810) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 84122774184073) (lf 9150341744470226436112) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107771) (lf 1099000913752653832) (lf 8389107771) (lf 8389107771)) (node (lf 1925315) (lf 7453223273088327909388) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 1098992666072973360) (lf 3260709) (lf 3260709))) (node (node (lf 8191210140627507527822) (lf 981868287690899480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928820162635) (lf 1099000915765919782) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554573168874) (lf 738671706776043540) (lf 138554573168874) (lf 138554573168874)) (node (lf 3162467) (lf 1062960569982206012) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 945870276460675140) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 8043537106642709839900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114897932) (lf 14965735472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695761) (lf 81370840236052) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946296333) (lf 1135014318951071772) (lf 1946296333) (lf 1946296333)) (node (lf 7315267621) (lf 7822347321140702724136) (lf 7315267621) (lf 7315267621)) (node (lf 51132995624981) (lf 1004418178912763974) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 8707773020082839044132) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496403) (lf 136352529055820) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 1080977167783411788) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 936823494652854280) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056439) (lf 97863514603568) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 9150539902853831098384) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 1062972117002059788) (lf 1728707) (lf 1728707)) (node (lf 134156258156708) (lf 936825693676109836) (lf 134156258156708) (lf 134156258156708)) (node (lf 3522871) (lf 134148203708472) (lf 3522871) (lf 3522871)))) (node (node (node (lf 738671712145571973) (lf 783715955024183312) (lf 7748569370736682729546) (lf 738671712145571973)) (node (lf 22542605918217) (lf 9297978754052024352796) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297806) (lf 134155384815664) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679251) (lf 9003001981259928535060) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239495) (lf 1135014319756378152) (lf 3154239495) (lf 3154239495)) (node (lf 131403384971431) (lf 9297978763947629002798) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206549) (lf 1099000918718709842) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 91263492096038) (lf 2056315) (lf 2056315))) (node (node (lf 117108257235077) (lf 1080981571400237142) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120639543) (lf 9298276022413756923988) (lf 8120639543) (lf 8120639543)) (node (lf 139103053717661) (lf 74773770502152) (lf 139103053717661) (lf 139103053717661)) (node (lf 3219847) (lf 120952453562416) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 7822176175558769311768) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047012421) (lf 1062972117538930708) (lf 7047012421) (lf 7047012421)) (node (lf 8121098345) (lf 936825693676208140) (lf 8121098345) (lf 8121098345)) (node (lf 3260741) (lf 111057654333496) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1677795333) (lf 756694357796782104) (lf 1098999263142936668) (lf 1677795333)) (node (lf 57727649128457) (lf 9150539909450900865052) (lf 57727649128457) (lf 57727649128457)) (node (lf 925777) (lf 122610311200824) (lf 925777) (lf 925777)) (node (lf 68727597867109) (lf 90164517273636) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035389090457605750796) (lf 1116988373153112110) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 401449) (lf 9298086850338686091310) (lf 401449) (lf 401449)) (node (lf 16711868569) (lf 7674476113383164837896) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 990885382684278826) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 6198808649475800924176) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 122604673794056) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 9002956938666584981512) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 1062958370958917680) (lf 3424537) (lf 3424537))) (node (node (lf 1319063) (lf 7600878297068635340824) (lf 1319063) (lf 1319063)) (node (lf 99740291179273090748661770) (lf 860280998456541222) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 7674755338759085572108) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 6979878972) (lf 3359067) (lf 3359067)))) (node (node (node (lf 756688309946753158) (lf 1135014318682636312) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1053944579064422562) (lf 819747496258879528) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020455122562727954) (lf 134153237332028) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114405) (lf 909817289648865316) (lf 16712114405) (lf 16712114405))) (node (node (lf 1543675923) (lf 927843788759089210) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8855364996966898057270) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439131) (lf 8707601867903835865096) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664527069) (lf 891806189405896746) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805780629) (lf 783705505100316688) (lf 10805780629) (lf 10805780629)) (node (lf 8389107741) (lf 860280996711710732) (lf 8389107741) (lf 8389107741)) (node (lf 1597603) (lf 747674507715854348) (lf 1597603) (lf 1597603)) (node (lf 3211559) (lf 1098993765584617520) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 8855364980474223640600) (lf 303139) (lf 303139)) (node (lf 42336231399437) (lf 105014769451050) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 747678906567671828) (lf 7584211023) (lf 7584211023)) (node (lf 3424615) (lf 115455700910140) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 1138821) (lf 3482023) (lf 1099008059235991612) (lf 1138821)) (node (lf 1400995) (lf 8855401009271242670104) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 945860936517435434) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 81368424251412) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 878301993364799516) (lf 9597722763) (lf 9597722763)) (node (lf 4094042155) (lf 837761894768394280) (lf 4094042155) (lf 4094042155)) (node (lf 120410819158163) (lf 122609505796164) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443547861) (lf 1062939679261163556) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 981891933633462330) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 9298140897932261146678) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 8707610875103090622472) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054703836) (lf 891806191687614506) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3959660571) (lf 7822239221555506102288) (lf 3959660571) (lf 3959660571)) (node (lf 4094107697) (lf 122604942295052) (lf 4094107697) (lf 4094107697)) (node (lf 7047258181) (lf 765688906493804556) (lf 7047258181) (lf 7047258181)) (node (lf 3440941) (lf 134148204068912) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1062964968028782660) (lf 1409392645)) (node (lf 127005875314855) (lf 783712102170083356) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322920481182758551566) (lf 108864469516336) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510795824) (lf 1098959680723976212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 86321394720907) (lf 837761900606865448) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315365925) (lf 8855401018067335692328) (lf 7315365925) (lf 7315365925)) (node (lf 51132995510293) (lf 1099000917913403462) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 765703200144965670) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981044251920580612) (lf 1080977171206242382) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512780695877238806) (lf 1080983764853276748) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820701) (lf 74771354550280) (lf 6241820701) (lf 6241820701)) (node (lf 2023647) (lf 114354578456624) (lf 2023647) (lf 2023647))) (node (node (lf 1286173) (lf 6715317487938654404632) (lf 1286173) (lf 1286173)) (node (lf 5839118407) (lf 122605479002132) (lf 5839118407) (lf 5839118407)) (node (lf 6912794663) (lf 801717703512834060) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 120952453627960) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 107212048007184) (lf 8117513259410799607882) (lf 9597689991)) (node (lf 31338833174537) (lf 9150422815860589019164) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465229) (lf 1004413779524010034) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 8707610890496253411364) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 107214061273134) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260750) (lf 9150422825756193669166) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1540295949585793046) (lf 134153237332072) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 8255135803) (lf 91266444918822) (lf 8255135803) (lf 8255135803))) (node (node (lf 7822122132367603810436) (lf 1135026965952036954) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639529) (lf 1004379691844468744) (lf 8120639529) (lf 8120639529)) (node (lf 1827035) (lf 945830694041976840) (lf 1827035) (lf 1827035)) (node (lf 3482023) (lf 111055641018416) (lf 3482023) (lf 3482023))) (node (node (lf 720662262378037388) (lf 6862972505321892069400) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7047094341) (lf 105014366797860) (lf 7047094341) (lf 7047094341)) (node (lf 7315742795) (lf 1098955282677465100) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 1062963868517138488) (lf 3162443) (lf 3162443)))) (node (node (node (lf 84122371432583) (lf 878304192119652376) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342758052) (lf 9298239962830412316700) (lf 11342758052) (lf 11342758052)) (node (lf 16107839694) (lf 14965833788) (lf 16107839694) (lf 16107839694)) (node (lf 13724918087124272316500) (lf 90166933192740) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 114908697059465) (lf 107214598144054) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583703057) (lf 9150566940944269787182) (lf 7583703057) (lf 7583703057)) (node (lf 136353804877976) (lf 7748299118475156291592) (lf 136353804877976) (lf 136353804877976)) (node (lf 14020088513050675347548) (lf 93462515351594) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7896026202252887867526) (lf 9150287701274697891856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004372998078618) (lf 1004413776705437704) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 6125057699778824273932) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 111057654333488) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 837753098675372056) (lf 1269903) (lf 1269903)) (node (lf 1053962173398212802) (lf 122606687125542) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584194637) (lf 8117504218126684389388) (lf 7584194637) (lf 7584194637)) (node (lf 3375457) (lf 108858631045180) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 108858631045188) (lf 1138823)) (node (lf 11342749829) (lf 6420223628153316507676) (lf 11342749829) (lf 11342749829)) (node (lf 59929625468997) (lf 105014769811498) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943791) (lf 81370840170516) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 107212853313564) (lf 11476787339) (lf 11476787339)) (node (lf 2885984269) (lf 9297996775047603634216) (lf 2885984269) (lf 2885984269)) (node (lf 8043744303020015894674) (lf 129755190755396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 936838887815807012) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1135014320964337722) (lf 12013723795) (lf 12013723795)) (node (lf 16443023509) (lf 954865381221695546) (lf 16443023509) (lf 16443023509)) (node (lf 1810525) (lf 7305676339897124077576) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 8707800044979138199594) (lf 974959) (lf 974959))) (node (node (lf 6107127819) (lf 8855274904083629555728) (lf 6107127819) (lf 6107127819)) (node (lf 1597507) (lf 1004413776973873164) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 765688909446594572) (lf 7315693605) (lf 7315693605)) (node (lf 3195187) (lf 108856349261880) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 129749620686916) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 9150368772665060474908) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912858300559) (lf 120959097602096) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419347153) (lf 1098959680724041748) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 79174300680324) (lf 954855490918711336) (lf 79174300680324) (lf 79174300680324)) (node (lf 11068532865973654683660) (lf 9298239969427482083368) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 14832804051) (lf 1098989372571549770) (lf 14832804051) (lf 14832804051)) (node (lf 66528306077753) (lf 91264028901414) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876947) (lf 963886881576763476) (lf 10268876947) (lf 10268876947)) (node (lf 855784546461073558) (lf 1135039055815114828) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718556749) (lf 74773770469384) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445859000902036996286) (lf 129749620293680) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 8855139800492854706200) (lf 51131384569869) (lf 51131384569869)) (node (lf 127007486173319) (lf 122605479165972) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781959) (lf 936825693676175372) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 909835981346619448) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 963877532305375248) (lf 9003074068540780544074) (lf 11208351879)) (node (lf 26940786647049) (lf 963856087936237596) (lf 26940786647049) (lf 26940786647049)) (node (lf 7583965263) (lf 14965768248) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 765702101170208804) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 963877534318641198) (lf 13892706439) (lf 13892706439)) (node (lf 401455) (lf 981880382318805038) (lf 401455) (lf 401455)) (node (lf 16577650887) (lf 6124949611188743929864) (lf 16577650887) (lf 16577650887)) (node (lf 16980598971) (lf 936839988938145830) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 1135043458626453624) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 1004393985495842824) (lf 1531963) (lf 1531963)) (node (lf 23623073872) (lf 7453376393276635529224) (lf 23623073872) (lf 23623073872)) (node (lf 3490065) (lf 6979878960) (lf 3490065) (lf 3490065))) (node (node (lf 990878240020267148) (lf 7895990173451506008088) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1477224662940811272) (lf 891817740586237988) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16846266603) (lf 990868890010025996) (lf 16846266603) (lf 16846266603)) (node (lf 3440975) (lf 129749620686904) (lf 3440975) (lf 3440975)))) (node (node (node (lf 92918464454789) (lf 954870333587488792) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342741640) (lf 783718699239850024) (lf 11342741640) (lf 11342741640)) (node (lf 131955422773392) (lf 115461539381308) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712114419) (lf 90164517339172) (lf 16712114419) (lf 16712114419))) (node (node (lf 114909770817673) (lf 981891933365026870) (lf 114909770817673) (lf 114909770817673)) (node (lf 1466419) (lf 8855274924974350483510) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 738665108900970504) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020088509751603462204) (lf 1062942977796014122) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10330428896601853558792) (lf 756683907336044560) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094124061) (lf 1004423672310235144) (lf 4094124061) (lf 4094124061)) (node (lf 1892547) (lf 738667308729532428) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 990906273405468720) (lf 3522847) (lf 3522847))) (node (node (lf 1564823) (lf 9297996766251510611992) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 1004423674323501094) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 8707854071681992327180) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490145) (lf 945866977925742652) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 990902974870536260) (lf 1204363)) (node (lf 30239724216359) (lf 7600815248872875294748) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114947140) (lf 1099000916034355242) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855513644349823500462) (lf 936830091722686484) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 981891931620196380) (lf 13624500363) (lf 13624500363)) (node (lf 7315218445) (lf 1080956277062467624) (lf 7315218445) (lf 7315218445)) (node (lf 1744981) (lf 1004413780866187334) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 891802893152731172) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 119859854393420) (lf 14161436819) (lf 14161436819)) (node (lf 134152365310100) (lf 9298113878533520130106) (lf 134152365310100) (lf 134152365310100)) (node (lf 6241869853) (lf 74770817613832) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 97861098684464) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 1080943082922934288) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 1004423672578670604) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 76970377740300) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 120952453562424) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 878285499884830736) (lf 8707800060372300988486) (lf 10000375941)) (node (lf 1384489) (lf 7822239228152575868956) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 129755190755376) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541456) (lf 9002920916466635718676) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1171471) (lf 1080956280485314600) (lf 1171471) (lf 1171471)) (node (lf 11142049619144025096206) (lf 7896026214343152943150) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 16443482325) (lf 1004423677276291154) (lf 16443482325) (lf 16443482325)) (node (lf 16712130805) (lf 990883183661023270) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537345173) (lf 1135023667417153620) (lf 10537345173) (lf 10537345173)) (node (lf 9076653868811560468630) (lf 9298140914424935563348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766869) (lf 891787497708158984) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304157634800) (lf 111055640952880) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 10478164998020038557708) (lf 6715371531134182948888) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1035945575395639430) (lf 945860935041040404) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032807) (lf 76970377838604) (lf 8121032807) (lf 8121032807)) (node (lf 3547567) (lf 1098987168514752568) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 1116999919636250640) (lf 1062963868517335120) (lf 13356032135)) (node (lf 57727112224777) (lf 1134992876326453276) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965261) (lf 114362027737144) (lf 7583965261) (lf 7583965261)) (node (lf 9224480056519836713138) (lf 8707628904894762926116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175837705) (lf 1080971124630487086) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288719377) (lf 7822347324439237607470) (lf 3288719377) (lf 3288719377)) (node (lf 9076798001593970114710) (lf 630578718649188360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 93462515286058) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893319) (lf 684626313297985552) (lf 10268893319) (lf 10268893319)) (node (lf 11585104750433446281242) (lf 105012487716872) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 843877) (lf 8117477194329896861704) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 945864778902454320) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 9297942723055982067736) (lf 188431) (lf 188431)) (node (lf 50033081294923) (lf 105014367158308) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 7674737324360576057356) (lf 16040943787) (lf 16040943787)) (node (lf 3424597) (lf 114354578554940) (lf 3424597) (lf 3424597)))) (node (node (node (lf 684626317392527492) (lf 1080953530968047640) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129205167055019) (lf 8855220874082240544808) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222141603906) (lf 14966128700) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 1062939679261130788) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 936836693155233928) (lf 1135014320695902262) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12550856883) (lf 954863182198439990) (lf 12550856883) (lf 12550856883)) (node (lf 12765696388194831515674) (lf 7305649318299359805448) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304224719085) (lf 93465468174378) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893333) (lf 9297915697060171284496) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860061) (lf 860268902083624972) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 7674584201973245181964) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 990907372917112880) (lf 3309861) (lf 3309861))) (node (node (lf 10805813401) (lf 1080947480969445400) (lf 10805813401) (lf 10805813401)) (node (lf 44535388921869) (lf 105014769352746) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554371817700) (lf 7674584206371291693076) (lf 138554371817700) (lf 138554371817700)) (node (lf 3195235) (lf 1098989367538040892) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 990906273405468740) (lf 1597587)) (node (lf 100617059377319) (lf 8855193845887406506012) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 12818284592) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 1062930883168108564) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 42333143965709) (lf 783718705078321192) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094042125) (lf 8855364989270316662824) (lf 4094042125) (lf 4094042125)) (node (lf 64327135158341) (lf 1004423676470984774) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 8117504231320823922724) (lf 16577880247) (lf 16577880247))) (node (node (lf 46730922074131) (lf 138551552344140) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772796967) (lf 981901273039798348) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398229021) (lf 990866690986606600) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056431) (lf 4026990640) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 9150666003643397701648) (lf 12550627467) (lf 12550627467)) (node (lf 5704884293) (lf 1098983321835044876) (lf 5704884293) (lf 5704884293)) (node (lf 1892455) (lf 990868890009862156) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 108856349327416) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1006706695) (lf 878297594512916496) (lf 8117504252211544850506) (lf 1006706695)) (node (lf 57727112241189) (lf 837755297698627612) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125265038) (lf 105015306289202) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 6272640672762163413028) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 878301994572759086) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971407) (lf 837765193303277614) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653364884) (lf 1062972122370768988) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615731) (lf 891803990382542886) (lf 8389615731) (lf 8389615731))) (node (node (lf 14295441557) (lf 1117010368419266646) (lf 14295441557) (lf 14295441557)) (node (lf 31339772715033) (lf 9298239996915272777818) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553297944788) (lf 1062924286098374664) (lf 138553297944788) (lf 138553297944788)) (node (lf 3285391) (lf 6979813424) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 8855193843688383250456) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294601) (lf 1098983322371915796) (lf 4765294601) (lf 4765294601)) (node (lf 7584161833) (lf 945832893065166860) (lf 7584161833) (lf 7584161833)) (node (lf 3293509) (lf 1062960569982206008) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1677860873) (lf 878294296514854936) (lf 9003074078436385194076) (lf 1677860873)) (node (lf 57728185999369) (lf 9298113862040845713436) (lf 57728185999369) (lf 57728185999369)) (node (lf 663569) (lf 12818645048) (lf 663569) (lf 663569)) (node (lf 68727597867093) (lf 891802890870849572) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035389090457605750792) (lf 1116999921649516590) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288670225) (lf 8855392014166615818286) (lf 3288670225) (lf 3288670225)) (node (lf 16711852185) (lf 630578721601978376) (lf 16711852185) (lf 16711852185)) (node (lf 68727329366109) (lf 93465468076074) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 6715317483540607893520) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 105012487815176) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 1062924286098735112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 1098987168514752560) (lf 3490073) (lf 3490073))) (node (node (lf 1319055) (lf 7822239225953552613400) (lf 1319055) (lf 1319055)) (node (lf 99740291233316286277107722) (lf 105014500917286) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9224444023324234301610) (lf 7748542315054057996300) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391835) (lf 129749620391996) (lf 3391835) (lf 3391835)))) (node (node (node (lf 756688309946753156) (lf 756694358065217564) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1053937981793255562) (lf 7822239234749645635624) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410953392339) (lf 134155384815676) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114389) (lf 936838887815741476) (lf 16712114389) (lf 16712114389))) (node (node (lf 1812111379) (lf 927848738104918074) (lf 1812111379) (lf 1812111379)) (node (lf 16308986035) (lf 9150512902146787754038) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139083) (lf 747672308155727880) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131228) (lf 936842186350690346) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268876937) (lf 7600842263873569800208) (lf 10268876937) (lf 10268876937)) (node (lf 8389107741) (lf 105012756086796) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 747674507984289804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260711) (lf 120953259130928) (lf 3260711) (lf 3260711))) (node (node (lf 319523) (lf 9150512885654113337368) (lf 319523) (lf 319523)) (node (lf 59929625469003) (lf 105014769516586) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 7748380189865518874644) (lf 7584210991) (lf 7584210991)) (node (lf 3211625) (lf 1098993765584617532) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p33833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe6c1f443e787360f9a21dc54b087510e62a58438887f152c21f433187060cc219ac38306690cde1c1833686d70e041b5436587020d921b1c38106c508ce1028232845f08141174235840a08d2140c207050112561ce8494891f0e74247422d840a08b21dbc399076d135e2a484d6865f0e0c197433387060cca183c209060d0a0e103828287730e641dc43b587320ed21d8c39907610ece1cc83b287d70e6c1f543ed87360fb2249c39d092514362a3850c8a13151c28445078a8e141a285c5470a15455e1cc9156a243166486d448d873a123287dc20721f515f62be91208f8f0e0c3e351718c1618da8b7c0f7009e08c28b6c16d22d71fac3aec81b0eb90b1e11682330b5a0b1a8b4c525224d1e0e40d87828f33206c3cc5167809e07d28b2c60b0c65458e0fd80f6a2c3065c0e34e018f7e204a6fecdfd1c01457e3ab8812a2bb16c435d515b8bd617b42bf5159834201fa160c72f058207d28abc0570b660ee28aac2090d9e1b241835153819a03240105151801a159c05a514f8ade0054118514d87061a6c0ac8332a293383479e81a91b3d3b2e1b791489bff1b3429d870289230e742484dfd9bfa37fc2558eca9bfb128c24f8dfca2970de48a4c527224d451e1c280c52129451610180352226158405a514386de061c0d951418946409289fc1a1018207d289cd1390fba20b489ec7e70aa144ee2938fff0fe606cc3b2c7b70ec944e60c886c708ea13ca89bc1fb030544d63678364a267152427051318c0e18142bf512f87060564197505b8fd6206640d88189fff149c2a849b7868e0d2419e89b69da30d1c1a4885e9d9b0fec2098de4950738f481684a120b5124632a849093832a0c4e04a4786f20db45234e019c023b442508ecc9c4f389c7ff84a11fc144b67a98e1109423df2248c117092144ae39990bb222215fa894c8bb068a21ea893c551224b430c1c55123873617742bf51218ade0054119436787020d9a88fc1db03ca060a541c34506762a0a4f1c1e303e2060a4e0c9e30672270288ed10f03ee07940e5511b821a124a03ac00d002a01d288cd1112225445e2a484e4a22b0c1c0108275033e0da2889c04b046512362a38549091944462d885ad0e5d0bce10082f2a21f07dc0c1510d85420aac6b5510b873a043424851098d9e0d9a85dc7332175441e1ce84908e971f943a55105915a0d144365103806605fc03d5101866a05640b0807a86d30e041b450ff87021b3c1b450fd832e073287dc5dd012e0a02164c385059143e687c8d911b0e0a2c6e24d91a0ca0a1c6c850f99b06365414a8da2a0f30a7c83c50f7858a43d6309860f0afd37be87a90f71b9e0fec6f750f7a1ea43dc1fc8dd2a1ef0ffc87acde31bc2103c6e550f3881610241fb9016964f2c9c28a8b2ea1e310041fe902aa1df00a42c683a28f7f1f943df47578fca1d5a1a5c34b0ccd43b63e087598f561d62875c5630aca1b6a3a4c5b30e9143a62ff82db01720ae2873c0c501e943961bd838aa1c7118c2a950e184261cc4397478d8732152c2a483b881f320843c640f381f2077c07950df8afe19b42f750dd822e125286dc0390169436604683e8a1af15242fc8021032607d23c4c82d0f1143562a981b121a71fa43b1c8270ec5084e36586c90afd02d61018212816302c400380b48463081411850d1811a0faa3a4c2050e9143367b983fb1ec1410e8219023219a404a821d04307fa0fec6f55043a086104c6ee50cf831213d2866c40307f6373221ec54b01a210f2865c08d07d9432636884850a11431e1c690c58aa6430e3d987ef8fe21fba860c037020e008285fc6c703220d5a85ec3810dae42ee302872ea173151c1c086d90e5d074633c8702839f073c0ed81d0a16f12ac0808128a16b162410650b3812615c42b7856b0506066c01050b181d602b2857c6cf0e5d42b63ec882d0eb542ae2b38561076942a60d38128a14f05a409350a5815606e40df81f4a1471b84334473f8e7e204433447c78d4a0594199417b8f8e20843dc417582f605d40fa50a18b2200b425583a2a13f128c0818128a13b04a43aac77510061d5284dc14f0d1e05c435a90998ebe1fc440e509783be077416487250669425630582c880ff1b34284407d80fe001403e46398736425231ac6350e2e18e284ac5dd012e0faa084c6d706c9041e084810703e9424e3c68821101910f630a843ca1230e1416347098a96185422047078e0e1c4c384508f82b2060a846c54b0879208e41087c68fff0ffc7a647a582b607d23a2c7450f491f5639f87d48e7b1cf43ff47918e7e1e423bec77d10461e3a3e4c8230ef90b0e1c282c28e871d0c3e4477b90421dea845c0e121131fb43a6c8070e9917e60af8163004117d62fc85630be9421e0b0815d004105560ab81550041421636681990a11420e05c82d701bd1d2602b82328e8f17fc22c80b90aa61f9c3f687490e8e1f743a6880509ea03742018626a10301a40378020a0ff41f46c182a91dc141f614e829b050a364283dcd6b1cd20a5c724507985460a2477c507783ba07940e65075a0ea3e9c1fe8fbaa0eb10042088fa0a0e741cc7df84131f4141ce20183fd1f5541c610280150ade08d2837c1df03ce0732836c71b0e26065c1b3506b88ba115422f8996a0d31c6c38c9067809e014c0fa506585560a8414a8d82a0c70a5415082a71c91) (ReplayFast.packedGroup 6 0x49b687d82070a1a024c0ce82810aea0082935c16509ad49a63619128a4cf1a3c3595265829a4752931c193038d412e6f7881b202e104c8254111822a04440fa526188fe13a2531c5290a56144c531525ba4b6179c506525f8882119a92ec143038d496e2f485e513ed49660e690fd032a0a0292bc5290a56148c52f5255800e003c03d5253800a003c05952518702065c0fa524f832e0da2926c7130c6d47f602f91fca4971854068843ea44b0a3c5e147ad9cb636541478ed68f53054c912435984e60db4363819107160d643d487aca493022c923c5d304fd491613f808f011603d2921c44915b5490622a845f13312cce22e8b2d088e2cca91fd1e5027b422406e4131826204f401051cba396037a91ec031015543de0a790f70aa948a630a9228a4770b0c0f68336a4731b0c3765237806601da91ac15d065d48ce21387d18fa21fb2918c5252233154488c86eaa45f125425f522da2a60b22915c39d0736141a914c0d10591489e0cb81caa44b1a4c19151d7887a43ec8ba47cfa3ae1f3a911c19d03e91d960c386c50eca06d2910c7a70e820d5c0a482ef0665487e0f3850a8feb1cf43fa521d843e0b141618725243707b419a517581a245d23ddc73d0f7547be1c091eea43344642a8521783ce03da90ac1a306cd43368668f48a4271f6c3f547df8fbe1fa2908c0bb01b91d462fe80bb0ea1483e8dd87d90fce1552906c22906020082905c64f0d4d48260c981952101481e05392058152435a8f0c18723c1480e02c8170a403064c0ca8020a3ff066c0fa51e186ee47828fec14d02e145ae0cb90fe82e715548b581728ee717fc05c87e70fda1e243a687fd21d21dcc06e51fb8e2a1c7438251f99b3e365c1fc8d9aa3ef0ff47a851f58d3a1cba8f9c3d723e3180c21351ef8da60d9c8f6c64f0e5d1dce14b86268edb1cf43b947438e861db28f5d1eb082210047a351eb9e9a0ff47b251e9817217fc3a851e7830e0dbc0da51e58a5a154a8f1c71f06d147863628358a3bf174c13e4d8d853636323d2c5490f4947761c586ed0ff61eb23a7c2e301421d3a3e2c7c50fd9476e09a812d0041476629c84e0a3af1f6c2635199816e07548cc51d58aaa45ac0b851d385860b243078280a3a31de43e051cf80be473607091cba11215528e4c39f07ae404a8e3c07303f646d48e2c1ed0305470e36383d709e945fe1c4917f02e147068438334a37f02fc21451bd8db214328ddc3a723731a4c8dbc153098d46d603991b383f603c28d8c159066546be6bb8d8d050a36723a7c38b0e9e0372414c6d303360c141b547658dda1d9441451ad832213d28d5c159066946a60258230a34f09fc1b551a58a5217a4894d1290aa5468e3a7838aa3430664285519f8bfa109a8cec5b3076d466e36184f4a30307dc09c81c88fc7460431347618ec21f8a8ccc35904e242428cbc38b232b1ecc8c9c7ef0aa91d3e3a787b2a3230314848518fa1a606d28c6c0c522ed4316862838aa31700c48c4c08d0165461e2038d96a30b06d48698552a30717f41d3842890171ed44055181901215528bfc75f0f6545f61d383d0a2f717dc8b25179a1e201e2404c7ef101145de3059090a2eb18548485173818a01e289fc7d50f7913ce36184f2a2571fac3ed84c4a2531bb488cc7fb0fd144563d9910d8fde1542880c7f70fcd43de3a087e6a117116c050908b0aa543c6023804903e91d4606e86270ea2202a877c609087d437e36190cea177127c70350b79b423e1414b8edea16b182c16250a58dd6162c3765097840a44aa768c20922290b061c282c09b2300dc85249c18b2e437a3a3c5130e8d0b1e10282c6905f0e0c880482d870a43da415c2052231209e14f8d90904b164c85148218a8e44fa40dc40321e1204620990ee900f1b2c85d48059da244a2401c2a722191fc64db89c08fcb078484b47e183fa42d23dbc02d216d074639881d085e30804178421d83fe087210cc1ff0431086e0ff821a87bb0e541ee420d83fa083217ac20105e90e8e1c883a288f70e5c23d4477872e11da23cc39708f11da63db87688f6b1edc3da479d8f6e1e723b0c7b70ec11d463db875083b31fc40ec47ab8fe21f823a7c7f10e9d1d7e3f8875e8ef31eac3bc47958f561e52001c7e500051ff640388048fa3201c3e847c5900e1f123c5c8070f1516a640d85a88faf206c3eb47db90361f6a3e1c81b0f851fee41388248fbf209c3ef47cb904e1f2a3d4c8270f511e1641387848fef20b43fb4741905a1d023eec82d0fb91f6641687d88f9b20b43e647a7905a1e9a3cbc82d0f2d1fe640188108f43200c3d0476f90421dba39cc8210e711f4e41087d28e2320bc38847f790561c422d4c7fd0b51157e3fc855e8feb1fdc2af476f8fea157a3b6c7fb0abd07663b681d88ed71dac0ec47698ede07623b3c76903b11d063b381d880071d04001473b8e76000a39cc73900050f6e1ca83da87bf0e541ef447d872e11f28acc54722b145161319144a26b0e0489a407f8a8e01fa889c2052225448e1039122a2130e04884511b873a446a86cc39b21b1437632a90dca1970e6c86550a187224282855c04d215543461cd90d0a193151c8645095870a4252084c3810211421629d9084858b0e1416242cb870a0b2a220c54b088109ee103827a84ff081c13f427d840e09f2282c5470a090fbe1cd83ee87d3)) (q (ReplayFast.packedGroup 6 0x2ffa2e5cb5f005e172c40a8779041a08e411d8c1a8b974bf42b285730c760c3496485cb17262e7c5c1849f0cd2209436e85f71735172e97e85730c76042c18692c9006e172c4db8b6b16e619a45c68bfd0dc62d246054b8d851a0a1460f4b89867a0d244e24b7398fa0a3460a4b6b87020e149754b49838a12e40bf8146936f00dc24b89b7197612649798cc0936f125c01b849f094a4bcc65a45cba5fa18ec18692c9169226dc2e58b6b16e6127c637838718592dce63e838718752dae3338cc68b974bf431d82ef191a172c3334b4996be08ec11e8b56936f4bf431d830d04164b245af821507020e0c65c8cc718be31d4135849f0cd226dc09f83711511172e96482ef191a127c62c45c984164b245af823f260600bc2e4830d25fa18ec3f087750ff22d242e583cb16d62dcc6628b51893e199a5a4cb93173e2d245c045cb878e1c6c39486bb16be085413385ca9693127c3b0c6af0ccd172e1c185cb01d6315c0bf87f08b9705fc03e45c9a6062d7c10592c9042a0e041c185c9176e2ddc3b0849f177e192c183800900220f2c2e58b488ec31d841e58b488ec32d7c105821507020e0c0188761177e192c18380110b970f1c2e58bb48ec34b245db863d005e2d7c11f87e10eea1fe433386af17511726981802f07222d7c2d2823f259207fc1c083830fc21dc43bb87750eae1efc3fc85c9095642841e583c7077a2d443b08b6b1966326c01880eb009a01dc0b4812718b203ec35783070c76199a3b0c7d3020618f484f81270ede11ec23e86670cd2053c1ec86c30a3e433c357876102e12d463e98b5f03fe2e4c5a28b911712040c31e804d0ede11ec23e84c107b20ecc2158b8c8b9300bc5af823f0fc21ddc3ab820b259208541c083830b922e4c5cf81030942192c1e58127060e2d140b480090022099c03d45c9805e2d7c11f87e10eee1d5c2e48bdf25920e041c18c07182a040c250864b02520f2c18381a716a20f1c0048017015a03ac60245c9805e2d7c11f87e104164b242e48bdd0012004465783cb16d532be5af8215078e32cc2e5c0eb04ce01e22e4c7770eae2d7c2d283810706040c2508127079605a42e48307002200245af821504ce01ec5ab8b5b070e2d4a2e4c63b0c960e445af81ff0ee21f4c3b7847d0b92172c2768cc925b632ba981cb8517be4c0a983d30307020e142e992ea87bf13bc1ef4359859e0d62982c33d13114b7e02592f6994719248834c8d98c60c3461f4c818ae60a0a613c4b709d52f761c0838325920c1c3258cba979f1aa43334b5f97ba2d7c5e74b638962441a5afcc8d16c64b7c6408c2716bd2d8e6138b629943001405a4c8d991a4b7c6509307184f098c9564bcf97ba328c5e78c2726094c1e1df8b70a60b30cc9628285181d31a62b585ee96c74b7c1de83cb16c5309e5ee8bcf184e308c14c8c64984f4b7c1de8c69184d4c0e5ff828d18c94c062b092ff8ad617ca97ec38107064bee0858306a5f303ac97bc03302fe01da84cd09902d92f3e96f8bcb179e2f5a97ac33916054bce0bf81c5028d4bbe2cb86fd0d114bb62b585f6998b2dcc3578b5698d30a646344b5f878a2d7a3b6c76d0b85328e6518cc517ad4bae0458282a5d300140574cc5998a0a746194ca3a5d24bac6518c8f053a308a651d2df25da0ef465152eda5be4bbc1c18385009608d42b592eca5e30ef461352ef877a2d8a976c381070a0a74148827d17ed4bae96f8bcb179f0ef45e752e9a5be0f141e58c80a5cf0e041c292e58bba025c14152e393f20cec57c52e18ad60faa3a3c1910d8e1d1a4aac33d12a94b7e1c1838525bb16cc02b8234a5b7174486552d980ee003c05652d7826e13aa96ac42b0c714b4e26492d1809a0eda967c4c909c54b3625b8544a597192434452c987020e0c963c1170caa0c1a5f9c5d10bdd2f9619d82cf05c6260c03989d497bf0e041c292ba97bb2f7c5f28bf3258a0a1c5ee52c587020e148ef4bf397ca0a845f952c38c7e040495f82f30f2603e43ab880d2583049c1a48666a57f0cf419d92bc869718fc08092bf05e61e4c07c8757101a0d2c09352bf867e0d0495ec12722be199a95ad2b504194aee045827a8eab00ac093875504194ae6264910aa56f190c082847aa56b199c959c7f90ee944ae25384a122561542958d083255f422494652ad87060e14955c04b045943be23290eea5531b143fb52a79c9e0ef4728448b8ada0ed424552a5840e0814162448b8916135a951c7350c6547b632991ec8ddb1b14376474785b61d1a950c68f0d614a7e2ff846105b618a28f8c5d30bdd1f5605f91f08abf1f542af529d8e2a1c94319529b8d1e053c2635233817648cc2aa52998fb21f9c946529783461b6428452958182030c0105293832a064c948c06d00ce00821abc1870d8a0d5a947c51307ae111c81f521188a24842946c45f0aa94a2e29681b4a5131a3c26252879eb60efc7a7528584a6399a3b2c3770ec94a0e94192851cea093c796528584ba095c72c52839a2a34bc1288cf08f3b155493b879d0fe54a06843802105f20cca93fc2fd06cd43060458207218149f604580b2a4f700e41374a5988ba112452c518fa31e154293cc34324c949de1a1814d0d220c9293ad27505520a8c73352759b420a746bc5273a4e6364c14e8d6ca4e70aa41518e58a4e336d414d8e76a4df3a947c2829b1be1) (ReplayFast.packedGroup 6 0xa461a858709320e8c3dc87d30e3215243938b4502a2312c1848bdb02de2dd40bf91f882df1f043bc8029172905462ae8bb9179e2cd424c8411005230d42c383a30f721f4c277847d08ee0544411808307b61ef43fc816f0cce1abc1e58b5882df151c02c817f0cce1aac35789f523aa05bc210875b0fb2131a976c4510176472a4dbc66702fe26da59acc35190a325459a86af18a1433e5f3915719052cd664a8b991912126c27787190e4e1aec2a48547166a04fc2744cb7809601ea5fac5490a962fd48ab8ca6993715242a38c9a979f2f3c5cc8cb6979f32b45dc90cf186a330c9768c8b07fa161424b83a30f7a1fe431e8bcf186a322c2a483cb09d205fc5b752ed8052322a867cc352606322c1e58b6e97df1c6439390ce97ab07f41008bd5061231225ebc5490a9616942d18bef22ae327a5dccc3525da2ee45eb830f17aa0a946394bd7a5e61c849838bd7091a4c0c1e58b6c97af12645eb53078802123404d872103c607ac2a38c8909de2f5c29381cd14a14c0e2a4817f09c54bf614d8c249013202431352f3891a026c6558cad190a104424c81e303d6151c58f8517039a29325dcc48d0136078c0f5854717762ecc0e48bb909de4bcc52d8499175d4bce5d98bbb091a2ee4390852717ad4bb625d92d8a5d709543f052d9975a0a7c5d34b4589de2d12964c5470a964362960c63d1976427a95fc0eb08d149ae38c85490e4e47e635d84e8a3d7416c35a519d829e45b42a84b9989662e628afc56305011e36026878ca1bb010439c50cf8d7644ca857c5490a96315a854c56125d932362a38c8ca1471bf42a384bd0a7d426e1fe83a29d33078c0f5854718f9049e09387c099930c3c38043ef8a8e152c04b85dd07dd26de2a489b6998f15242a38c64998b15242a3854b07620ecc2b5800f07dd33062a484e89977457c3344cb98286072a65ac333066a0bec659c2270afd31de34287210e321c0a630d121063530d66308c77070e30d2657c8090c51326e086849499271fe44004c8d8dfa14fa5ccc5490a8e31ba5a3cb4717311236324848c98fb071c2a04c6f821a123a632c39d21b92dee5c5915716f5317e2a3854b18b317441f34c57809a0eca5a3c5490a960ef45c583cb076601345a34c2d8db2068c1b44c15a3d647e2608c2050406099a607c0572339301e39990ae96c704445b14c05808a086a1efc08308020f7a5ffc55d08f92f5e239850f17ad2f960d4909e97bb1b342824bd78a0a13bc2008b1e979713bc58f4bc58ba617ca5dfc5d107d52ede13f856b04612ed62ee83ec975714fc0cc8544975314fc2a28ba1833214325cfc4eb0d32138a5cdc73109d52e5612b87e087bb020c2e383dc8eb30f1474c473b8f921cea1eec40307b9049e3ac812697271a0c3804b91812a025c1b44b818d4a49aa5bec5630ac210ac1da800f07d52dde89f83a296e3163c3594b45820a190c23e482580ca0c422e5cbdf17fd17262e885f68b1f1ed440f40858ac615cc344406580ca02145e38bc5070e2f0a042c58f0b920c2c18480852592172c5c28c6517be2d145ff45cb8b962ddc5d58bdf17420a1c5d245cb8e36178439187010b962dc4081863d095600b40f081e91706071c412880d10261f4c3ab847d213e13b40d6854317292dc65ef8b7117fa0a845fb4b71852a0a2c60f45cb972631bc5ef8c2d050e301a2c7c30b173e31f45ef858e8b930c2c2e485cb16e22e6c63c8bdf18220a1c61b4b71810a2dc45c192c516fa0a1c5bf4b738d5e291a5b8d2c525920c245b88ba1180e2fec5fe802d16e60de484f4b738c7a12ac3ab88130cce1abc6074b7196e231341438c1a96e344845b88bab18de00b4255863d0206307c5d58b5f03de07841c1838505662dcc0c18b5b02d64afc4e24b738cb21c6c1c18729070a1aec63a86af17ca2aea5b8c287174a30b401684ab0c7a040c61986af06f2199c8af8128968b0a1c6114085810a16442c585cb991e07669628c2318ca0a1c5ff408580ca02142c681d90b9333249628c7d0b1f30ec1438c1483b3161c1858bd6810b2f2c1858c9280cb01942ca858f170a4c1c6474065a5922d7c1c083830b92172c981802f00ca07645c98b77020612840428b9f0c960c1c5c08009002208ec10687770eae049c0b4816b00ee2d12042d3030b96172403281d916ee4b245c984a1020600bc31e8b71041a02143bb87750eae1fe49604b7196be08e45bf41d9a5922d7c0ec8cb916e62dc411c8c3296e31284081802f041a02143bb8757024e04a40b4816b034e1eac5b84b73a59232e42508103005e2d7c1c08383198e192c1838c5f0012004411d820d0eee1d5c093816902d601dc5b84b6b802e00240574b49801e02ba3d5c03125b11d2e89f847a80cb172c0328b7703b32e945ef8285174101960ec93030b96172410592c90f562d2403284a1197101965af802f01aa08ec10687770e9601943ab802f07020e0c5b88b6b060e2e4407d90a896d715cc3258b6b16e52e46018838107060c1c5c6c01701652d2632c831a936f1aa427447ab97060a645bf41d98b92317a042c20d0c7a128c081839716be07fc3b887770eea1f4c3ab87f908f611f484f81270cce19a4347814f0d8614840c486b52136207402087ab03b21ce404284f480cb01040b58064904b128c31e90a28b97172497e85730b962e146328b6b051a))) (q (q (ReplayFast.packedGroup 6 0x2fd6941824d04b633ea5f7c4f907d92fb68e9827a97d71a441914be98116021c84845098332142219fc063067e05c25f3c7250e3e195c898448b80aa0eca0afc01102be122a5f1c5ab07692f8602881f49327115422f844913252f6e112833497ab096412f928497a707e406181f497a32f6c5e88bd5078a2f4a5e8cbdb17a235141e08d4897b72f845ea8bdb17a52f865e88d4297b72f541e6900a97a72f4c8104bd587922f525ecc3bd078e3a525ebc5a504352f561e583bf20692f4e1e683c3201d2f465e88d59077a35425e8c3c70776354a5e7c54b018e07d25e5c205073216cc10948738a2e1542438c87110e615fa5e4cbc9081e0fec7f84bc99fb60ffc7ea4bc18bba025c29d83ec977b18342bf413d85b602e4231813d21c52eee172838a8a03025428083ec9773022c140482183f62084948854724452ece1b381e5065d1fd60fb91c700e602a4053815503050f4e1e983cf0b461fd25d8c18903692eb63da838c974f0fd42108b1c974718fc1794b278a2a27ea355c7d308f5156e59386ab179a156c97e8b86973300ac84e820c8ab72c9c2ad8b990782321a5ccc55b0f1a2e5e2a592be96f712dc2a046ab964e2ca4355855a96d3166c86d4b4784c601e2594cb290ab50f7e2778bff07bd2ca61de8be6964f0ef42ad46ab8d561e361e28b608d57166c2dc455b8ab62d1c1e585490a96433a2add0af0ab62f443558c990f1a03ac593829b18511e3685786ab1932152c234455ba15e156a355d0af088611f4641455b97d2156c2b085b984c600d405a455b8f1a2fa402585b90ab6331c5b48b2916f62f443558263006a0c2c5fa86af19062e5631e81030b0e00b42508667102601ec3ab90a696f71e345bd8c03051a31aa5bdc78d17d2012c5bd815102f62c9c64192f908f92dee3c683ef192e16e42ad8b2904aa16246638b690056040c10687770eae1efc64184a1025211f40d38b7b16da0dd25bdc031011642c25bcc4a30ccd2db6250909a8b731e345f4804b03e21c9c177833304662fa41318bd118520a6463545b788922a7a2adc5490a962db22abc5570ab616dc2dc92b496eb4acc1064b6d988a455c5f04b698a92152c5f6915719392d9e2a484e916cb19fc2714b3f82fe2cfa5a7c5490a960ec25a3c5490a962d948ab8b4e967f152493584bb09c52ca62a4854b18a6455c5f14b278a92152c5bd4b118ae615942fb49b7811609fa408c49907f22f2a0bdc17b18691aae61a816f02f5171664985c2872307142a384b90a8105be0b78391038a151c2a084b902dd0e563198466872305441bacb47170d05be390871902de1c141ba816f07220c3c1ca8ccb19861b9463f4395872a1b7c3718c7a872b32fc3708c7287230dd40b7872b0e3218cc61a87270a8e0c3c35d8395072230f460e86af1682144c598439185ca0e542a38391167d0e5665f8c311986317430f86af16850e462898b2686eb05bc0a88b7917762ef42a5854721b22ecc1ff87210e32078c0f581cb175a1c14372837914ad05be0a881e303d605bc5bc803903962eb4059808b17460a1c5d3416f8e421c641ca8375061e1c0c0b78c350e321c9c62f8c6d19621b8c35d8c550d5e2cc20b7c7190e4e1aec390870306ea0e542cc8c35072217dc2b985d3193605bc63f8811182d05be2a384a502de1abc3558c4f09de1b8c595416f8a8e2ca40b7814316450dd61ca8c350e421c640f5872718e60c3c184870319860d9c35d8c5d0d5e2c441ba8b30872b166461a87210e3226dc1ca8b67172e2f5c5ea9121061e0c2411b87031986312462e85f50bee161431f86af0c3217143fac7f50b852d9e18787210e321c0c4db83f9072316642fb85d307212d660a180b0936f317c61a87210e321c9c2a38cad18da0c3c3818cb10d76315437186af0a262d02246c4b1091920461438c3c872307ac3908369186a1c643938c011916319c1878309192a1aec3818c4318a21b8c1a886af163505460a88c5f16b20e440a883ef052e2e8a330c4b509190e465ac89b702a20e441f7829717810e4661a8b5902a20e441f78b6909724c0c1de83cb198a2d921c8cc350b060fbc5b38297181a30041c88b991812126440887bd0ff22db431e866096db0fbc1878c168cc31b7c3304b67986a0fbc5b38b69852e30025b3c6a90a920ef41e58cc509d205fc5b24b59986a05446628ca5077a32424dbc15107de26dc154828f182526de62f8151936e0a6c0a892d9136e2d641548c3896b312e48518bee9697119c64349b782a24b644db865909722fba59ac467195126de4db92d902a22cd45a590a318792d2e96c829f18fe0c3c5e44b3597b20c3c66549b785460aac61047c18d221fda355ccbd0d5e316a2aec5d3050111f61e583bd078e32648578b6888ef44541c64151986a05440bdcbaf02f62ec485783cb169505ee1de8bae82df145c52a4151979e2ee461a8b99166a0e442c38029082205440b78cab1962126431e83a30f7205ec3b781fd04022f4c1848c4682f715242a585a50b462fac8ab8c9682df30d42c3817b079605ba0bdc411005212641ef817b074505be61a8b9902dd05465e78bb9166a30d45cc8151079605be5b690af077a32720a8cbcf17722cd461a815102de0f6e1e58b6682df2ee40a88cb1179e2cd461a855d082200a42c3849907461ef43fc89b682a32f3c5dc8b350822) (ReplayFast.packedGroup 6 0xed26accea1049e356299ed32f0ac24c6c99d861526794d1e1718988a68b14ac5965343874e4d0634784c6947328e499fc379201d481e2b48567240d4cf62338bd0a6774a14997c9811e1316641374e8b87960f147454c5399f23a3c1e58ea08c4b16f431249d385ca0b3c4e94bb3805e0e8a4c0c56913022ecc142829d0416314c2b0932f0c2a09bc6398267057a41f47888f0901d60f04787532f8ad226045d9829b053a0a641058c5304de099c6e280eb01d24cba99cc10702cd4cde1ad81f4a66b1a441a186b48c4b18942aa53338d0e1672997c0e300de01a42b485670ac61584396872b0e4a185c11a932f2102421c1999331822607d2997c0c7011202345e79233087541ce8398db51b560fec6d65261a4c213aa996c1a30336124a995c1650669362e6688d8b078a363a994c02f04194c9e0088076a06f3c4478183bd1e11376e6f88ddb1ba5356e6ad9057078a40da992c45f263d4c8e6af902f077e40ea4c0d2230c2a11ac5d982e524460a6414e861513023fea990cf111a260f2c781531f8aaa422684480da980b169c6024c5398a64c7c5d94fc788ce03ca764c5670aca1cb4395872502b6208426b84db0222124a629cbb3241a3f1c94280c50c2a0a1414e82991df2314c0458ec904724c84059803119954c860768ffb05ca16da7e3d20d250a03145d98285053a0a642b381f9014e02a499080a903f203142b385650ac61c7c3958ef9177249440cb8367021e3b4402491f29a633f1c0758d30a6431cb4395908724a207d48e98193045200825c9c71f0e2e2e4a6edc3bd1bb54c7e14c829d053637128f2c79917d506de29691e521a606da98ec3b5019a0b0a98dd27500ae4c6630a8be2a62f1304274505b8ac61584873905aa62b13ac27484af09ad4c4e6d782a31f8d2c0659c833d16014c460cd9080a57f00c495f803119620b0a987c33d15014c360bc807aa617096c1208e44a6133af494253079f8e0a2c775522385ca488a981c21104dd4bf616e92f3869226fa96cc053046549be9378d2f048a3402937c25d04863b0a728c9bf06762a0267ecea51ca233f26a4c2dd1a9149ae935926ea0b7416c07a52c18bd2311274eca07074e27f26bdc2cf15a10b9e04680ae85c30b8c4cf42d39d2635ec1fe8e9c859b0b3417382d305c225aa906c2e524194afe06480aea5733a8c1518d76a56b2c842f28b24a50b0b9494252b383460daa942c2dd059e29da93ac057046139461e58e9299db17942f38a9a8eb333b43ac828b1caa0f14728526f9cae0a246bd50a38192428a676ccfd051633b2935c2a3051635a2934cea30516394a4c0c2e3133611144cb49738fa21552166d26912e60b344c0526985a20b7c53b523380aa13441db522385c60b3c4c0520d85c60b744b950238c3e408a8f9c0c50c2a354a8f4c46b17a1470e224900ea307012c0248336a2af111c8075101886243be02b83b48eb33a943ac8cfc995b001c65650cf83f6332a858c16509d1429e38b87250cfa1aea3e2c7c50aa9428e04582c2a13b45b42aa509b874e131a842c1ed01e1416e0638616a0230f141e59010a06b15448618388a01f46541c44dbb8d8e4402636c11109292ece6368dbb05423a1414582a105461c5c2b1871f0e4a166c35d8f991b863bdc5dc808b04fe0af4763824105ca08446a4833d15020bdc5d9500b81d609b2803c13f06353f3e8f585549ddf087c8d54ec58d221ad275ec61508cd3a3682d85549be7065c1b34dbb98da400c1c38fce9aeb10c42334d5383f2332e23380f69933031416146258fda1ff43124c6d8ac631b430f82a10516332c2cd8c6b1cda3934045825b04fe0af41338c989aa339fc0758cf2999731b414582a10c3e158c38f87170e4a1c0435d8ccb18d63a247368e4d01161abc12d827f155a0af41334ccb84221c9438b86bb05160a8430f8ccb04b62ab419e83490d5e2a044df8efb02b2314c19a4ccb85160a8430f8ee718a63af41228c7e98db31b42cd8cca98db31b4665ce87070e39da636c2111aa20a1c38f87170e020b94636825b1996314c7774d518e4a1c5c35d90071f361abc12d82111a930b945564d45857a185a665c24504b63b12662cdbb07f636da661c0c503f203da65fccbf1d1a100c6b84cbf88260fec6ba4cbd87fa3712658c08b015d3156348879718a932b600780769957076c0f380f0995340cc82783fd1be532662b18a9718d60a841458e791c9a0fec2038bb91cfa326473f4ca581d6326e01880ae99331c7c2168b9107d5324e0fc81c698ff2a5c2f48aae98f710b48684c73809a0ed2636c37b155d31ae63582a1053e35ea635cd6f05463a1a62ec4312155314e2b1856118a5316e0fc80f0974704045d14c55902e1aca629c2bd0462003c13f4c4f989e0a841438f0e989f3fec1458ef496c7128c960448d891a2d8a625c71f24993126104920c988f0b6c8f4477385ce1dca3b0c5850ec1155e017855696db00b45b64c458a2a49a261ec451246530e693a926e8ea3114c3a8482ba55a20aa5d8c517176100ae015820c986300a484d4c078702301a5f2c02717c930a605f91f2984306448e14c1d8896460a5edc16117b52eee1bc8bba86af0ddc1ab4c1789664ae20b7c11b02dd304e06390ee97e3151c8424b2996522fc2606c299050a3bda604c1db03ce03d2601c299050a3bd25ffc3bd1a5d)) (q (ReplayFast.packedGroup 6 0xc9419193510712047c020835317ae1df417a4ccb83f601cc6655359843e09b299ec2fb0661426638b872521314cce17d82f721ea006c8e952f384120e7432a857e8fcb087c3f25269800a003c903c1bd016545b617d8332a1a700c403d50998cde1aea262c69302a61c7c39287db0f321312787c2fb23613b26338870286070c0c1b34e97824245b47ff4bf58be61c02536ce97077e3a424c2c48109d51ea610382051931131626287a908e60bbc32b496b8a0a06841f548dd8d1e1ad2377c1fd0be51b065fa825925050e8616786ee86ab1b0493441fd86aa05cc30581fd046e429c9ad41fd83fa0e8484c81730c160b3c1aa90a714f10e8616782e306aa05cc305920686ab05cc304860b06aa0b3c787435585ba07f41aa909907411ba6150829f08390e860b9860b03fa0b3c39283a111ba15543f487fb06f616a429485e9067a1bb45358a6d0d5b0bdc8d84355859e0b8c0fe81730c12182c2b085fb0e4a25ac108930304ce01ac11a91b10aaa0bbc17b87e70fd225ec3fd836d201e0d54764898486ab1e9c36292a906aa1ab414586e891bb434c46e51f38332072284cc0732605337666e8634895b0e7c25640d381a607d2787c44908aa2b2a53dc5290a9907f638f871723e607f453d8f0e91b327244d28bb113a107f60b988d903fa182c84c51f391b207f40b9860b0bda426616789d69763153c3f480a50ec62ec2787d0a709d52f66047827e91b305cc46c85ed0e3e1c5c5ec86770e012f660b988d90bda1c7c38b84eb14f71a0438048d983fa236416781730c1618d422190a711ba158c576935f05420a641438211213123660b981fd0b2e166431688d893e331cc4e5d33d17b20a1478648d982e6182c46e86090ac20b3c38b872511b243bc6398bd905324d7c35d8aec91bb0b3c16e8a7a8d830a7436048d988922b7219fc14d067d1f3e05f870b82a61f3a377c2dd14e51b0678782851d451116538844514dd07f685381fc8d7f0b3c4e58447139107f61678173266607f430589b50c6a16642cb86090ac2272c4ea837b21de470c639833d25e627122d4c37b201d0f4e22a844913e107f6999817307a607f22c0c005001e07e405943d38e4a1c5c31a820d8b2e1aea0fed33302e64d6416786350b32178411b86090c1618642c085610bf64d8c294936f15b6237446c837b088e43bc37791a50aaa0164639870b0d7e1b0413387eb0fd2083410a87c30f960a6c1e981fd23e60ea42ab85a8a6df14a49b6c5510fe61ed49b5c37b06920e221d0c2dd14dd083631a859917b107f60fe829b0ede10743b883a104194da690c86eca6cf11245485333a14e4cca9b2c37b26bf0d248075333a6be05cc3168211266613aa9b1cad315960dec9b0c34923854d7e0b9860b26be26d616e82cf13694d7e85393588f9f0e9c34987cea6bb12bc286535982e61824305935926b70b741678a78a6b30b741a482cf14e24d3e1bd91c2a69713a493284eaa60b26dc13f808f01e14bce275935909d13ec67e28fb1077a3e8a953c103173149ae8808c7304d1499623f8b80a2df46a48b746ef8a521bba903d0a7130543be5e890ef04d141f683e926aa3e714bc1cf841ca2ff012c03b50d38bda2e4a84ccc6b136e395a4a9c2cf12a53b262f68c5c9d3b14ec8d04d59a1321aca66ec60908d13176234863496130b744b5c2e3059e25aa57ec2f70f8d2bbe28684af0a891bbe90c86ee940f054c26249eba146474a4c0d0d30aa125664ac8d6d050a36124acc29b0512392a21accdd1bd20f2c6e642e188ba18920b9c56123e60b84942861518e605cc90680c505ca26042cb85690e2e17ec39282dd153e16dc4df81fb1d922a9c1d385550fd61f9c3ed87cd0852075c84d868f1ab105ce0b482e1250a185417291f300b226042cc859705ba4bcc54f85b7238647540b9836d029a046c5458a8105ee0c62170c9810b2e1c5c39286bb23e610d417282e113011f3e3e7842885c31584577861518e6166439289eb05c211bc8358bd905320b8c4ac8eef260a403a4f5c56115de185463985fb00e627f450584490aaa1fac3f387db0f9a27ac74e8a0708521a3c0eb909a93d7185403989fd089215543f58819018a01bc03485990ad2159c396934b13c20cf4762900f06da0de414c828713d626bc953827503f2435a577d22300e6274a21ac981269e0b948f989810b32158421a92230c2a2bbc63982e3133611bc83591c305322f62577d34914b30d2419d8b08886b10d417291f313021854062806902d20164274934b14b22ccc584833b24c929661a4872d0e562b942218449240e2bf452c814d06f245fa572c349201e475493c836d029228e457781f924a110d68f982e5130216642cb82cf15d20d242b185610c2e031c034816900b21cb438f84eb09d24d6c55c935918ba10d42649207145a0de481a850f0a2e1414572535b8692053493c917f08860de49038a2ca6b34d645c04bd997b23a829acc4b3063542b68568170a6af14b41be9034a6ab14f4381503d87ae40f29a9c6af23a9481e0fc920701e94d4619e8ec4a69f165c9a6c7250e2e1aea9a5c5992693087c133533d97b20a1499dcf05077a3bfa5eccbd91d1d4bce38b872525e6356635d8d4899f30bdc884425d9ab209741288cf8a65f05345f551f3a65e4cec30a933d241a15848f98ebd01e62f4485180b3000a) (q (ReplayFast.packedGroup 6 0x12044f8826e8903047c0d881fd1d2e182427486bf0c0a1c7c101820f059e218c4d289c912d644c4295837921a202cc24088d901121432191c1fd059e218443189d7134a44c49ab8323067a0bec4e24ac5859e2752560c1db242d2afe17b9109145f07941994a298d0a1c0a512c6850e0125ae303860901e631cc392913102be097494a81dd01e9236e302827d04fe024c9cf4765980639fc1438e5283630b3c0d844f79d2e050c0fc81fd039e072c07581e509ee080c8988675097e120427444f78c0e18240fe872524d609a4274820504ba44c2242c1e706d506c61728e97023e07f40d88ae9090a28b49c08ad109ee1c7c38b876515be14f43824765869207e42918551206a1fac1b6875d158a45ac0cb85d715c913de08f81b105ca2b44574936f15d51216172811f03622ba45688379036f0d2429590348363047c0fe81b703622b4c3b28a2f09ee0db424244f78c122b6c22385550fce1f743d388df11b644c438b93a90ce62b1c6ff84f715cd1d963048adb088e237c46d91310a5602942a987e90ec6479c85f8ac6836306dc74b811f036218140fe896b157e28a41b68a250eca2b540fc853d22d626dc87e4a258e3e1c5c7648a2494530d24304871f206a455c28988c91452232c56c937322612afe0fe871f0e2e231c4628a271d9244c24b5c1b10c1207f44b58abf050e0db4560876527522b5646188c122612b061a48a250c124ea433989fd15824e14223862d1dd5289685f8a24957f0d2481a91570a462b5a4b5c1b10c1207f4513896b06da4ea455f496ba6c22b2a0d8c34906f20e243d987ef03fa1c7c0d8903510e6143c295896a8ecb220c4429130836f182408f81fd15aa2bb40db8a2f15a6490c1bd91a50d8a12169d48ac6836f2bb41bd8ad30bd2029429a8765158e237c46d91310c122b6c2238c45036e2b9c09082ff15c2121433a8be695bb07749d04ad5823e07f476290c914620d243048add15aa455c1b693a915914326304811f06920dec81a852926c5106e14f841a9d8b047c3048ec515aa2b741a4837922ad3b16296936c9d2f047c74b895385c6254a74bc2e3059e047c4c192230c1207f44bf883f107a44c41a48dbba17e25ec1b6915712f92cce00783b493070b3c1718982963b36ec4394ae58e5a1cac13f808b018207d4078814924052b3e1ce9297128d2836295918492d72b344b58a0d073a0e6c28288d292d71824302871f159e4324242896a941b231489849818a5a260494549fd8bae09f20d8c527227604847ff8e97053e1fa40e987630361268600780cd23a5261630593808e7f07f49c0411f8c16047c39f82e514151cfe08f81fd0c16185417289fd08920b744df85550fd6206439f89e10d220cf42d486b3141a19649c1473f8c1621dc43c9378823f07f43058615023e2ccc1728949129643d46a4937714b216a45a19347270509764c284d6823f182c30a81fd13424f0c12e82370e7e047c51cc44908aa2c7208fc60b06921ea4062861505621cac2fd93c7023e18ec87a473f84ba07f499989a084bb48ec9e189a1018a182c30a872b25fa28e412e873f278928e616e85b68e7f07f44d087a90c161e6c87a93c325fa48ec062872504ba0bec939918303f201ec01880f4823f047c51c937f15c9047e2aa87eb10321a4493c879d1d8a1acc02d8bd70b761dfc9b2811f0e7d4f1e9af8ae506f201646a98898a78b0164572527385ba49cc9af53c38bf6117491d93c2a6671ea4062872526654d1e33884eaa477182c75e49a183fa182c392906b0aaa1fac3ae920d24760b941a99347068647f44d053c38b7a0b841508ff8a7830a2c7265079a0f243e212ec1fd01ee03cc0fc90db04ba403c939c379143d49c69399270a2773a5c0e9913a9be70bfc6f953738a724dca89dc1212275268630585a9134219cc9c153bf867a23ca8f5c5550d1e47aa91dc60b03fa2fac87a860b102d2fae17282e310a5205e17282e310a91e6e17282dd11711e5e1038205041248ea3afcbeb0f361e5c3f7875f102e15440b684a90d6544062d59100a77b11241d385550fa246fa9ddc01307691c2e05f84490e154ee60ac91b103060c2413751938886464a9dbc13b01654ed637e85f6a76704bc0c153b1840a080c13253a588a215529bdc36f23851fd609b87f48b1f0df41c4858f26f542fe302871f05fe4e926acc14d0d22356227bc3d703221b1c85f84f708e60bbc5f353558d0a4d529d7c4471851485617f9214a75b436c05a803501e50586199833102c208c29d5c5f70c694ea60cb939ea74f1f1c27253a5a73e0d948f2c19f04fd1d9e8f28766a74707b407b53a183da03d2764c53d1d914e7e302871f06ce0da410482ff04fe006c898539d846a09929cdc23504d94e66887939782b613829cac11b03614e4e2ba8616a72317342f8538f8d8a48c29c6c19727170bdc1b35389840a082419853878bae26da9c1c71f0e2e4e0a9c2c71f0e2e1c029c1c701270317342f94bbd8c222ef29bfc0591aa5131619e8555098a1faa9bec2ff06cd4dee32f86b2a6f343d49bbc72506a532f67fa8cbd1fbd4dd6006801b01654dce2428508a667087c9998330a6e3054c84d535b832e4422262c819098a1964933533d8c2a332a1a9c21f26790c8e38f8725090219d432b411f8d2205341a487eb0fce1fcc3ae879910321fdc3da816d02e2) (ReplayFast.packedGroup 6 0x1d740b8425d8b9a06c430585f30c2a184c10890ee836326bc0d8825d1452485c2754a298e3e1c5c9aa425d935e485c31686090c0e09746398b7315ba1c7c38b8725262a28a42754b73935e09742f6806f242e11142e6937501660064898924326ea17b40598019226219cc3048607242e18b45b983d320b631cc6dd505b9e7e3cb41a48a4696e73ce47ba8f7116e63c9a4e5cdbb13953d6e85d8e0a9b770f041e38f4493973d3c1dd8f5a84bb26bc90b85ed0c5a182413789d101e6080c10780b3001e2f8c12e49af8b9a26bc03993030be526be4d785cd0e3e1c5c2f990a70d0636ec38149af935e17342f990a702e646524d7c5cd135e17cc0fc89cb0e5a1c7c39587170ad2084430b868320b6031c38180a7037a071407b81f52102043c18c49af8b9a26bc85385f2935f11142f085fb222a26bc3d987ef05c21554918834924d73cb41e38f209bb30efc6ec5245a3ca490c1048bbca4870bfc8f248099012153a918c45513ed465622185e10bf644548ca89af871a0e2c1a48379135d46168ca838ca22b17ec39291152309485e38b8725240f19ec35d516d90160e2a65ad389196932ce9c48165265645b465949e186920cf44f051e5a26a47948845203830613dc9db51158f621ff488a920308ba189a901d34514c946161c69185157e291c1c5518593620de41c549af85c226ba4f0c2e113c1120e275848309d126c651d833b13612bae5758306a3071f2c3f449ed93da0cec5784487833a121a74ace9510f53a367469266a097175421683e69bdf197c918481b9bde412c40d8415082240628b3c84b088e211a506c09f141943de0c490f6a2af011410e513b897213aa868c5e30dd9205e0ac8179102d1b9e3fd86e6a19f2bac01050c984de099c035823494c31cb43958a6122ce08d2844d0890aa542fe29c84eaa12f045c2494d339a660efc7d6508582b2298282ec137221d40e609b831a945f0bdc5178366931700c403b495593160d244aa498b92b60cec4c5502d88be3f3a782c4491f9d3b261be81b69d8b0bec32b4ebd8892115448849a7867a269a4ecc33d13b13a5e19e88649d2b0cec47a4dbb8a7a13aa6a4c1171701300e296936897d7165c2f74be795d60c62576c67305f60c4a575c72d0e56043c9984ae7833e4c42572c26306691f163e283d095b70824089908093970e644e54ad9821a051a56bc5ab07712b562f18c44890f121c28649cb8736272c562c0c70875121e28584870a892ae619e89e094c3014c46a4a2d8a56144c53049f197b64a024ebc5ab0761274e0ee90848c2f158430b425d84ba13a24e8c1dd2745097639284d704ba0e7489846178ac6185a244c71f0e4a15e432b84890041205e0ab8816939715bc9c948d58e5a1c7c395871711a926262ea83ea92ff40b482e83bd207125960638466902f20f49cd44f78e5a1cac240c089010e07d2222c4f7088a1204305920c8b6f11244b844c580a20ed2240c4f71612111627b811f03fa07ec16e82e5090201b403380b5088a185430580c50f522f8c6a4879b21ea205c07a8965154e182c16e82e50c2a2a7c1d387250b6e131474a8a81050a3c1415e882e92cb07ec39687250f4a057c0449290902f07f430582e505ba01b405a80eb2702182c392907d057a05e49388335261d111627b81fd023e120403680b500ce0b3c16e81fb250a18243028be3102e491422289ca902f4a140fe806d016a205a240c11f0902182c46c4481823e07ec27b848101ee030c942860912fd120694281fb0c0a4c144c489d10c0e182439680e512ca0ec41da92330f4a00140078481223d2746079862d20f9267e04492069337175c13f498f8a562a4a4c4c1fb0c16181498281fd21b603cc316907892cb2f443168758902f181430581fb0e5a1cac31680eb01ce41f40bc827f0feb024c0fa44f783fa13dc08f87f517d6488c40b90f50e4a3bbc30a871f05c60b944cf898913360cf48e1837906da25946f9898e92ff2f8c5e847598eb20a1414e903691ab444411a47f5823e13dc4bf811f00e607ec39293b905ca0b3c27b8ae915720cf446b88d5023e01cc3fa883d04da28b411a83790186403c2219162936b05549d98020934b031486748d9818a23624bfc0c52679236675e9162907b16b413646bf827604dc05944f78c16047c0fe872d0e3e1cac39288d9134a260c27b91ab059e1afc787909689ef1814303860b0c1207f416786bf05c613dc4bf883d1b7615fa4d2c1b1023d25ae14e8ef891b31814303860b023e07f439281b1059e1afc46c8f0f271215fa46cc11f0c1606c44c1860911b211a40fe860b27520b3c3028609016217dc4c984f72625236608f81b10c1211a408f860b03fa06c44c182cf13fa181430485f7132613dc983486183ee04dc88e81cb00e201ac0c981950042080c10483108d7f0b8c41f44f785c60cf44bc41b18e4a07ec03993b900e607ec303860b036209bc136820f046a003c0ab81830902030c8da44818e5a1cac07281f5064706e405941b180e6458c061939a823f047c0d889d3023e06c44da84eb090218b40d8811f0c121afc19188610d0a4e12191c3230902066429c922b09ed218616789d7139227441bd92c086471204316871f0e2e28940d8811f158a0c8c274448189d618140fe871f0e2e120431a93550bed12060d8811f03fa182435f860711b6))))) (q (q (q (ReplayFast.packedGroup 6 0x111439287f109d24cac2d6931b13954f2e0b993cb02fe485c222811f27524f1c31685cd0be61a0c18d53cb823e05cc90b93a926ca0f4c27553c98dfa0c6a11fc23f1d554f1e9358f26a0870d141a38a029bc70bac16c8a6e93f33cbc79084131b25101e8218de3080e10341fa8dca84af095c1a389f887a71c7c38b83d293f30d144fc53c58012004403d53c3880a0fcc7a353b9927a250c23a8932a76f17541f34de39bc60fdc20490189bc7374c1f88de29473117451c40138016004c03d53b3809a2f8a9d4c03524e52b4616a8ad0a7473a146e1828f1ded4e861dd83c71fcd4e7e0258d46a6cf13244e54ddd87f23772896c37914993886710828d054a36227add0e71a8d37e624f84ab1bf135d66ba8f5b225949ce2cc80b4a4d3102c2088f48a0970a3c76c4eb59d6a38442528e069d6b12a42538f5299e30b541758ade999305cc074872d0e56047c018807b21e21c7c38b92690e052e5675c8ebb1bf63abc5ca8eb48b033dfc7ac83bd1e9905ce2c08173242e4e4c93986090c0e047c396872b088a33c465589d3199207ec0fa84c5250d332628792170e4a13ac98a84e90a6e4c6c995904b0fe23cb468a8cc920e64d9c86353938c5a03ca83dd07d1dc341ec770507f867a29fa7aec0c501e12a062d6822e94d729ac16c8a809017202c1c64e4585ee44d26a2c5ad1a89337e68a8f2d1993092c755417382e6337c83f8cc9023e16043929217088a274c89b83330fe2393a66fd2170b02337c401844502e649cc287912699bf33c40b98581088a348c7c283c51c8a3d72667ccdf0492333a53ec9bb067629f27e5cfcb272646ac2f3939795320cf453e53938bce095a683d3931abe0924683539384be091c769507f8e3e1c5c1858700a0f741ec148907e9dc3368c734828f1dc14c66405838aa61f33541e58daa9f972ab448c8349235626fa727cf2d1e420f2c68a46178c2e4e0266dccdb077a337a59cc5c10b7e2ce2722c4311f8d202e40586269c43393c1498d709c2b39e41fe8e7c9a0345645df4cf18b0203ca675c155226d095e4dd83491531094e70a8e21093e386211ec23d04a633ec675824919e1094e129825504763412129cd011a5d08f611e825f048e094c722423d847a390c1258e74847b095c11e8ec29abb22ec19e88a49a9b0ca41884d478b5a08c2680c23f1a0133a62598ad899cf339c25584a11f95339e7d684a31f4933966a38ce519ce127c6744d479a8e12ac2508d5c9a8f35342518d46a573348412a8cee9aeb44b425184ab1e952e360048b8c9a3318f43344a71859e29c2560cd2319de0a44684475995823d243ac8d1895832b043ac83bb1a352b0695c8d1c8eb30f0c1e48f448b03160408f8ac10eb235d2984c1a322111d6630581fd270e4c3c86d87589aeb1604560930f250d2b066ba8ac1023e4c22560cd75023e1cb45e885ab158207e498c53658d0a4d9298cd28524a64c626bad3691aea4a1a2c0c72d02e6181c304862d17a22b042c08be282e74e040b9939308ce4da29c9d38102e64e4c2189286a72705cc9b4537f82b244da9bcca8b06de287a9bbd37705d60b5446b537791720b6445053739dbe3cfc1468e66a6df2e042745369a6d24db668e8f7107963d229b4d369078e0f3468c53699a420f247a753658cf613aa560c9d1158203dc5e784c4a50f4a1c6908d1b077a3462943d287078a0f2c7a253638c2e17ca9b0c4eb09c2056c26b530f8c120e645f180131d971c7c38b8701172619cc8984919a61e2ab2457c45508ba246243fc8af10fe3b2c4534fa38c1a432c5624d2b9f4634ac1e58fc4a6ab17042df8b2ca68f4d1c69e8d35078e34e29a3d347079a0f2c7eb53479fba0f247fc49dd867a27729a2c2bd1335433e10490ce852f0a5c6c9533d8c7a198a84bc655212d332638f871719914c1e69f883da0060f2c7ef481781d618d208fc83d242e182c40b811ea5730efc7aa5203921a239419e90c691b33c8479183bf1a2920f6983807311b24c1c40bc073107a07ec392826d102e4ee482e9203195629826f5d2b9053a37ac14d92b8a667398c1548d9c974f18745d3528b9ea23da41fe8da2a0c7418c94553138d061672988ce671dbe0a447c25307a42e047a982c3f5080e3d1a981ced905223972512cf731db60a44731411f823e1c7c38b8a2509d5272e4e592fd9e923d541de8f70a0c7418c770828d1cd14b0676b82971e81419614990651dc14a2e76b8f410522396a939c71f0e2e1c12921c517163d48c6101820f004146569cb81829ab33ec41e383c11f3d26c61a18d58934f269c4d84a4586f20db452249a78692269a88ac00b003202ca877c4590bce1f8a74ac36d224d354e2aa85bd195d332e2de862884bb097474a4be79c72127c71641b18312145c0d9411f8362182c30a80c5199617340d8860b2176047c2f981f9018a1ea430a860b0e3e1c5c2b386830e06119c6a990e700d201bc05381c517ce008285dc2110be5278626b84e8823f06c42e6860b0be64d248538173023e17842fd911513c2099c15e8b72a0b70cf41a489da9d2f36843578da496e7364c76a828f1cb109761a48e96823f047c91d81b080bb01740b8411f8362182c2e6825d00de03a408f85f2935f1a141e9c70309720c6a08fc0590c2a182c2f085fb0422429c08f80b3269213dc0a4911513c20e3479387af07a6) (ReplayFast.packedGroup 6 0x1f7a95ec63d02064af2a13ced51e260d4478f542583f2072a505ca591415190e019864299971ebc3d888190ffa332aa11c2eb27b51da60a6876895ab116456a542183ca0d9aa0fc51307ae1f7e2a987df09e91ffe1fd87fea83b0b4405c80dca6fb1b4c9be4a0d88b628329cfc5e10e01387e4d6853513e51fd613d808f0fe932be16d85ff279e118c6574773a79e118c3b94ce79c3e12847d5425399ce094a435d097170121a6435886900410bce08282f29a331c949cf833495eb17441f64acb95ea2b2c54882d51a313f5e7ee8fd707823f4a99cd33903e9506e2bb85690bed378e38e84d695a3378c5688a9696270dec1b68b12a0c316342c3859120c150661a28a0a9677179c2f48b3a9687179c2f48b42a82f15d42b385eea82b055494981f4a6c7081c9b153318706057499894138d360cca647c2f9065d308e38f8366970b48040e3473ba26218ca2e5c73b043507660ec8c8f18460a8c14585cb17093ec640b898a9d571ecc3f7928c8f9f180c3e74e018b820d047e74d198672085c7554c9f9f6235840d68d94991729342968b2496df322c61a8c3116de0ef48578c9e98630f2c61a4b75893e30c47008d188b27164c5ba8d18a82311642a9540f905e034477e53d1a79e430c9e841a1a26218da0cec1a103394fbe01893eea81b0c2c1b3540b8e6a1ccc344458f867a163aa04c5970bed501e0d186d906cd4fd61cd859727e906760ce8020a80b079c21b850ca80710e421d8725280307b426b53ff8d9a14329fec71d0e261aea90fc43908761c7c90f51bd834646f2368c6d10daa15fa9fdc60921194fe6063843ea7ef02541f653f3a7e6305a9fac5d10afd4fce2b692d2a7e300440a353ef811a00820bac089090205d4074898aa7db021c046908ca7d709540154643821a0082179c64305e51d9e2aa9213098d03f607f80fd02021d9a5a3c03500962d1a972c9fd25ca42329f4c3830d361cba9f3c2e321c9419e305812a976b025c5da4f0188ca031484a8efd80ae4f9a745c6990d75002e0058019015d3436833823499ef3bf478083c51a1929b667b8e8b14d94f9e2d983b499ef33ec67a83bd19ed191e30590950c8e0b12326c6510c9a1cba9f2c69d0e5e194426b53e381924242323c0c90501191632386450e5d4f8686586d70bba0da29efc1330282454a9eec2e306da0e2a665cccb0e1e1ad29edc45d23094f6634b86950afd4f5e398867b1bfd4f5639a915b0d2a19b435d53d388e2475a777c69b1ddd4f46176838c8d63118c9e787eb0fda20643fe86b10e1e18a29e7c4630aa94f361a4838c9c8311943048cbb8e6618da3dbc4d500aa0eda11fc5910f6e18fc65d423b847e08ec12a82491c814f2e1d889d7278f16bc3974d339a663eda09acc0f059218544eb412d826a04b41c2915303ea06548ed53bba54a00848a9804b05914e5e11c824d1d854d8e10282caa65f01441d94d3b9fb23ff41e58d3aa6573d247b784a71c114c6e2b893baa347468c0704eb58ada1312706ceb51e9a3e0c2558e0ca627129c7a54c698ac231a211fcf2d047e3962979c04d00f1347e7a683cb1a3d4bc655185bd15414a2e6119275a5e230ca7bccf791e9e128470752719e9a3ddc2508e0ca48b17641f3523b8b9e17c290ac53d0e0d354e38f87130c651d5622e8d528ab7156c61a412b8e6a18da092c5950942040c3aa40018256000409251bf941e0b6450f5139894e12846f64fcb86e2284a7d8c1ab035e38127b3cda1051e3b7a7adc15510413b867a78da107fa3d9a1ddcfb11ab23ea41dd8fb49d9f090412d8ece94f30b6453c4e9d8a2244e26a2c5d71a890d4e34f83529be70d0c9974cc98db2485263dc603237d057e34e815e98cb1a7c7874b958da637ca5c9c6cd1d39236e352932a905f16cc93a474b8baa31ea37fc40904ad13de9cb8339068e2be2160cf2d1e460ef47904173a4e23cbc72c82a91b25047e0b986ff00da0b0408f84f7172602d227bc6ff02e605e40bf874b09ee019c03681fb242e1114160811f26263194664882f0c16236c770482f8862485c392882f262611142338f5b1f964d843428b9504773ae411d8e669f97183430a839d248a27f47704f5b888a1c947e58467272e10b49454cc981ea272c0638be298cb05cc03381fb023e16b48d4923b1eb513de0b9806700da07ec08f872d0e56038c27b81f518ca080c8a8802125262e325cac2490b822e52632c17301d6038c033806d03f6485c22289cb0732433c188474b82e61bfc0339217088a3c8479693c7077a10c479146ffa42e1114160811f0e3e1c5c392936509d613a437f8497098244ec2578cc90e961fc49958b81145316b498d474b9e5a364c7908f311e5e380c79485830052104c1d183d38c7a040c3a542c1823e4f2c90b817327521cb4395872507a6039c07782c102f205fc03381f527920c44089820908624d8c1ce86551042124c26d8c64886310c45f142c18e3e1cac38b872524aa4f143f884eb09d22afc9958165145216b498d91a90582135c23f81a487a7047c9e5921702e64ea42e68725279a05fc9e4831107a6181c30485ed18e64bcc9b1d3610d0a12fa1e9c11f02e64f2c9e6817903f6173439683d3181203d45e780c526c50f4e08f817327524f2c9e6817f0622019c036817903f6485c39280e309ee433c1ce839926c21a141e953cda42e)) (q (ReplayFast.packedGroup 6 0x25c614c829b12e13d6e171897492e34c948e1897095a308e4569874914e622dc516940f236e4a945688efd15960a6414d829d15fa15746e24cbf95fa475a61cc2391eb646fc53988b71dfa2b2c65f820b04a230e283ec1f724a138fe3a48a2d116e46dc2ed907c997f08e453988b7237e3bf45658f5b00b20e94122863522ca2d1c22194370e6a0b4c1748e3e85a732fc16951bf9eb608e45399229228e317283ec8b7236e2b4c952907ca36f42d48c7d40f212141f6a07874902ca2b44140835d06653d6e11c8a73116e42bc7ad856b0b5e16cc3238c0721512b2e9148749145a45d40688ad3254a01341cc90d300622b2a7adc23918e645d49148749145a2b4c0688a73116e4a945688e478ba62bf41404e3f99e2266263dc1f723e52ba61b88dee95a7303c9148c5695a301341cc800724aa2b2e54f92f29553137403e4a7384722aa4026807b006629cc18d8239155201f40628135009a2a743a483851dfa2bf48ba8a29215e28b492a82810bb61cbc9b286b90e6d2aa6026839904722aa4914820501a2303c3a48a2d22ea2a7c57e93d2955308e40268efd153a03149064a9f870a07ec03687a50126516c8d84a73809a00d497980c514e62a769148be3059129ce1c2804d006a01ec97980c5026a07ec3d2820307323bf43a49175145a024c94045038e5e140c5394a918df61bd43974a798b2e50e253bd337282529d62158bbe847308e45844a738c9a124a1e7ca2d066909162328634847301341e7807b006a49548698e3f105e2b5c11c863508ca0ed42b5827f20f908e602683cf00f600d492a90d31c7e491c11c8245070629ca11cc3cf24aa491c4178e3f15ae08e4026807b006a11943b2845528c129ce3f8895887431ccc8544245879e20bc71f8ad704721114026807b006642bc02c83a518ae0ed42b0856b0b5e0914221862f0e5e0e8485486f50de229ae26484be848b32ec56b4239809a0f3c03d803524aa434c4178245047128b62d786a525a1091614d82890546091472349738be6206a44fc1870a560dcc1e8c0a5231d0f3e56583cf15a238fc02c83a5116e18dc221846507a20b546788ad287a32a44537897318f50f3e1e78acb05ba0f4227ac3710dd90f4645b863708ca315c2218059074a15543f587e70f861f34a3484db153a31ec53943cf9c7e01641d2845507a22ba453c85550fd61f6c1e7838314d6136c34891b714e90f3e1d280591c7e11545748a790f8a16f42aa87e70f9a29dc63d8a9f018e1fac3e183cf0fd21d8c3ee87db00da07ec857804d07323d6c27a87a503ea29d40a4934089eb227c0c2819d2402067c5168aa909ea46fa7adc89f00da07eca0a802102aa3d6c8df81f5145a2aa40c2819b09eb2a2c8f386c707fa13d253cca7915592ba617582d515d233c62e087c4959738fc4178acb15ad0f4622a85550fd61f0c1e8946919e24bc252dc5130a56148c52d4acb83f638fc9cb8acb26365156063846501e92b2e71f93970e661c6c03681fb009a0e64a2a86350886039c2328c57076a42ac0ad87a50ad6208490083e70a86206c02683b50ada315c41783a52206136c264855511b62b2c34487e709ee1f341298c7b1599515671f93970e6607ec026862f01ea031c85483b4a72f1ccc38d806d03f642bc1cc80e3102e4e5c053941b28294e5e40b912101c61ccc38d806d03f642bc0268399272e510c98d8c57076a056c3d285610ada120401081070226136c3448316a72f01b48c44f5b80da3d6a985c7310d7619e42714e438b5e1a649684e3fa8ce4a126b3d3972616390a122d2471c7e091472a42399ace08e4a2a4d679b0209446b35467a8ce11942218c5709b201641d2946aa8db14a42918aa4a8d70b741d0d4610742148c2a787eb0f8651a61cf83cea8cf4a1439a88b70c6d519628184be916f18249d9489f916e0b6444f54638b9a173c3974ad795ae4a12a30c2cf14dd517e0a6834302e151762928a9a81a71204069545b8226008290dc52915312b5e9068445288d0ee691488db15ae0ee416485af243547fe15d91ff0ab925a61bc8968951b2a341b88ab0a87343d42bf85d321214cde1949336a04748040fc81f501ea029c84349898b9a174c8c8459d8cfa167233bd229131219da13cc2790c1e464233bc639058919b6324849287cb032c1f246238cda19dc2bf46218c42188c8114621a04218848174aa7a45218e253acaa705b229d2769d43906cd391e769824504a2391a769cea504723b4aa2cc7350341515e2438542a897174ca255455848a35e2a29cbe9015d51462c885871fa10bd631f82f49c874e5c72182451ce932ee31a8445197617da9cbc251272d3b061228ec0a89f2fa4059496d867a25b2a26c7150e4a18daa25c55d04fa023c16443e587ca4232a24c5d1217542b60a790ad2535511e06282c8a88b01dc01a8266a887031c304846521191f4605d8c1d0fa24f3aa20c5d3177141960ac92d8904f43e441390649007200c14c8c6a9007200c73482a51b4550fe18587c6a87b03bc0c08caca877166c05a54398bb213fc1f6543788563bf21f4cbb522ea0fa2a1ac005000e4b841da5433843e0b22a18c69b2355468e1bc809d2345202e19d82d9101550be0c3837703694b9613d80cb25c950b617582ed12ed47d62a491f4a8571ccc8b85429a3da0c1a2f7c5650bdd1f7e1eb86c70322) (q (ReplayFast.packedGroup 6 0x46f429c888b16ee221c95486b51be61da493b82b50b42040401f824b043604a43ab878083670e641ce88ef266a0f141e5900c823b125c1cc839d10fa253c40e94790a1e15443f5875d0f32206408e84e9170223dc1a18df328be4cd40d9926702da08fc1e2900c836720741a1945f266a499c0b680230b0a2d8a08ec39b073a04740c48187128e46f4487411d90fa253ca3c850f0aa21fac40c87990eba1bac24b8399073a06cc08e84e909822e0447b83431be6517c99a85bb24ce18fc1e283cb0cd24034355880c8367143c2a887e90ec61fac3ae881d02da06cc1a188f709720c5417b8b70a8f321f440e894f0dd60e641ce84bf0236050c44e94a10fd61d740b6834326de23da40ec399073a053c0a694788dd71964375887d129e207425b8c55128e528c2a88513123d528e3f588190692499a40ec6eb129e21f432c889d096e2072a50c5510a56247a933c399073a499a40ec399073a0d2440e92678d66499c567c69128f1207640e881f0fde1ed44398389159e2dc61b7890e8dd71bac25b8b70a7a70e641ce88bf1702233a9b5c399073a22cc5c088a496ef0e641ce868f0d224f4a5b8c65916ee0e641cd839d0a5a4bc442d889b245614140f2871d09ae2254347936b06922dc25bbc39b073a0dec2a891190fd21fcc35e86c30ff61ed42828b7710e91bae32c84b718aa52742a88c550fd21fcc3fd87b50dd62dde1bd936b16ee2512375cc5510ea1b0c1bd86eaa93f24e45c088ee8dcf1b9c3f4549d8a2a14a448b549b87320e6ca4cc46708e2525e0638440a92b0b643145481817602e4a405493911e14f448f5491a37a1502a47c13d21aa110c22d94711235437e1eb90de96ef1b0c3754b5183d61cba5a2c02f0b2a0fe45bb8b448f2b165499442f38b2218fc1798795102a2d423e4c69b06611e3e18f82f30f1e1f242d3548d867222faa45c19706c55226017849f0b25521e08f9190a90b22cc1d388aca8430bdc198832f0e3a5082a41c5ff0bfa52064638fdb122151fe2ff85fd1256455e7ed88de8b4f169c8ab547d861e073aa3dc71d0e0151de06b8fdb08d1035ea0a85550fda1d34a3b8059282a006c006839928f6035c0578dcd077e375aa3dc3990eb151dea38947712220b8c05080e0a8f323dc5c08940a8ef02ec17180dea3470b8c8d154158886114422d94711221359e287852d0a2a505211dcd67047551d613f916aa803500422053ff87360e749ff54738d0a1c1aa38c39907363aaaa37c137038d51ae140918ca8d322a48de88b4a8cf21d48de8866a8c317cc83d51679fb6459aa2dc8411702213aa0ac83918aa21429e9c887170222529cbc01b0aea1c7c367828121214d061cd839d17b94c962b385750bed4c6e2fe87e2a5e702746ca52f18a5a145444b51f3813e50ba8f3c4690c6d46fe234812aa36f050c25f51ad85ee0c4a376c3770dd93f6e30a8fdaa0034a648dd4fdb87320e6c06884409f3b07940ee81ca9f2b3e5417482d5107d3e5641d82d711413d6e1cc839b0c121102787c4eb0af2159c3448399073a2e0400f81f7026e072c0cb830706291c1639987050e3e18ca755c609087138fe38e936098ab0664915452f8a5e14644a34c4585c60b3c41f4bc987324a1a497c92f11252b4638f844095970e6c40d891294e70dc462249738ace15d41cd8973122524be27781991262065c48081e70ace006c2ba839b12260a04289836d06b22f2480088cd22ee17ca437d1090d9e0c3438144ef987221bc56884ef120233e488488eb159624bc36785670aea29cc383492f8cb219ec49a8c551c7d13be915893109de1d06289891289df48ac49886c703220d3c61c886f15a23c3c277892f0aa21f9c3ee8741235a3aac38b811f0e0a2134a2080b9017623348ba89209e1f0e641ce814d029e2a7a497c6c703220e641ce871d0e3e15443f387dd235a3aac3a08149029e135c4974eab87320e6c05b844112420f5c489470981a21c2271fc2ef05ee37cc4754ad1a45624c449b851515a130e60fb813703952b4649b85670aea244c2fb837b0bd24002565c4ef0aea0d2419d8345126a23ac458869b05ee0cc41b1821f136d13be0e781cd026e07e4437884d159624042778ad106f624da5bac2f728252b464378cf922121b3c475830d06761c0c39993d1126513be915893107360e74568893719f213bc475833b1f3a3e347ca8f911b5216445ba4ad1873614546e08fdb1fe20ff44894acb839a07e44268aa99d564f72277c39b073a19ec49a8349206a3e542778f90953f23ac5c0892e94e71c0c39985f28dff15842b6873a8773064c09981ca85a711642f18808847342bc11c838514e622dc5698ad105a61cd43978e3f228e2aa2169c04d073208e453988b7254a0b4c0628ad315a246dc8a38749153e01ec01a8f011dfa2b2c1dc86ff053e0e1c6b646ff9ade39fc73686ff1cf10b4e11c8ad100fa06041694ad18b5e28b463989718e9248a2169ca73116e08e41c290af12e248a403e8ad301a21d241d68c39236e013403c8007006a00c40ad83b9254a0e6417182d30ac60a0499b833285a72b442e985dd05a625ba568cf0f0afd25c6857823914e622dc02683b51dfa15842b5856d0c8e301c0268079006a00cc11c8ad300fa136c344831a877330e411c8a73009a01645689229153a451c05b897107720a6c7ad932512d9) (ReplayFast.packedGroup 6 0x4fc00d800d03f601cc06291c72322447c8479163013609c4221855501661fac3f48c390fb61e1425b831b04160abc2f4891511ce46ec488433f90aa252c49481fb00e6470c84793be864b11140db411d827e047215ac0150ade07ec039908f2739047608e81b7059e0b9446b41b7873243944e591930f65047626d839906f604741678c4511be07ec0398c13211e232c45f833d238504761bd8399073a439489387af0f66143c40c87ef097e155432c8443089236eca38892b2542248a06bc073250d000606b803f0146136c4a0894f027e05a424b811d129a16f400082b510b232bc3e881b6823b00fc06b889d03ee253c26d89410d1e028c09f811d03163f3c2aa82b5067a1fac3f6885911ee1f0c3a6908f00b245f484181b7925a3f6c471418b88861124a38892c823b035c44e803f09b625044a783990316196408e8d5908863a3208ec03f03ee253c051813f0aea0ad419e8859282a23dc946908f0fda01643a684b72106489c08e88e28317035c4a7803f014604fc2b3801b0aea00341cd839d097e143ca4985f70aa21fa43e5818b056a1abc42c80af195202846f283fb1ba9062e22a801b001a0e6c81a847720e61ba415080af079634c206bc03f09b625044a7839901ae06dc6ac8443267d035e4a7803f014604fc15a8859251a1fcc3da833d11ee2eec4a6818b01ae11a402c8f5b03be423a15ac94f03f601cc847833d11ed086e03991368317216494687ed0e9a5054841947711c5028e051894f031600fa100c603277906de347839907363c1481691eb125a21640c7c4431589062e45e85c109b62504347818b0d6a207c16e8bac83170d1c45e40a3807e136c09f818b0146063c45d88b50d8614540db88b30d1e07dc1cc839b043608043f3854d0886112456288ac840322cc34787d9040222940ac82b5115a11249a181d305d7507c45542b587320e6c7ed9443158a3464a4d42018fb20e641cd820084370e641cd8bd1211e110c452854d0fd61f9c3ed82018fee4dc42fd9497115906de41d81b3a51a1fcc3da93e6831f028c01f84db027e06cc49f89450a2a15443f587ed0fe61f0c3fe87b5036e252c0c7837b2069063e0fb8015001a0e6419c88f5211e016403c8c131256063c12d90e4836f16fc22e82eb28fe18a20d9c03f0b820d1c0d3813f02d2125c000c399073a0eec7e48e1d0886040c0008fcf23d61d4c34686aa831700fc0c588811136136c44a85c1068e508c8f5889908861124a38889083170dfc0c541b187323f6c6099376831f11248be418b807e04fc1ce84db031612fc8a88543073a159c00d8575073646f414085f726ea41ea0c5c52d0aa21fac40c839b073a196425b91190d7a1b0c2828939128a22d42e092a082db1abc7c7411d843e191a051c53918a9017642b892b0172455a02dc39b073a519a01fc39b073a1bac08e803f034e016c0b680a3237a150c25f811b00ba3b244a240a382da016c08e803f0a5a15443f487fb0ec61f9c3d3849706fa4d5c0db890d0d8a50bc1ab91432232429405192c282db016c08e816d007d05c617b831482db4d5c1a4891c82970e641ce88e91702248a07fc399073a516a02ec52d0aa21fa43b1837f0361016e08e803f0dd6007c00a801b001a21ec434852d0aa21fa43b181a707360e7402d883723e6027c43391bd10ea150c0c49395097d016e1cc839b00b621b47ed8c13158a218c43c84430bfe178c312405b8a5a15443f487fb0ec61f9c3ee87cd0f4e0e6c1ce844721be21d48de886706ee50bc8f086ed21a209c420188790faa4634431403f823a1bac00f8015003600341ce803f10b6050c25f850f0a7221a443a86c300b621b4223837b2349016e7ed886310f60e641cd839d09d211545c0854d10ca1f9c3f686910e9a1fdc2fd8441018e20dc050941c807f0474375839907360e7401f889b028612fc28785390aa224744a287eb0fce1b0c3ae87990f9a4c5c49f8b8111ea016c495805d1eb611044a585fb088a0b4a02ec399073a2e0447a80c710ae09748fe405b88aa0cfc0a68835071e507c61483d703aa062c0c78425084e0ea41d5870f06760c9402e85ca807f0474375839907360e7401f875b0eba1f643f585550aa2110c28784bf02862ddc97891bd2456141490f888b03ca1c7444892a909ae108c94d8894807f04743758399073a4dbc12e8497071e0e641ce805b097e143c2a887eb0fce206401f87dd28be05c444388330292074c0a7814b0a7223b447388ef09ae1b0c8cd84f30d161fdc1ec80ff0d661ad42d0847b0cba157a02dc11b028605b40a68886807f0e3c1ce8799007e03fc02d814d0d2237cc99a927702da1acc10081010b0a092c2d280410236008c84f84bf0ea6143c3bd80f90ede15445eb823f0fce1804954405b807e03fc3ed8497073a221c0a184bf0a1e14e447388ef00b6040c01181290ea61f4c23d929b078a237207fc6410cb61aca02dc5510fce1f741cc839b073a05b48ce814903a623b48cd84d707ae1c94474805f0882031c420403f8f320e641ce803f02da053444381431c560efc718403f892e0e3c1ce811b004612fc28785510fce1fcc01f80ff02521d4c07c821b036606440c7823f1066016c39c423f8d2237cc17a86b284370e3c1cd839d237a14e44458831110e063486e9276807f1f742878023092e0e6c1ce84f30366)))) (q (q (ReplayFast.packedGroup 6 0x17fc0a58fdb27a50176011800107320e74212805d1226246ca418917108e3a7428886c721c6153c48a405d80020e641cd839d00ba0e3c09e893312863a7449e8471280504f602e838f1fb604f43638fdb00460e641cd851308b215343f782db0e2217ec238843885b71a3c34893d30e8e03fa09ec00107320e6c49888d310a2148c22c854d01720b6c65785ff027a1fb4404874d0806104c06f83c5201101760008419083624c44a188510a46111c2a682ed187a1fb4404874d00b916ee1cc839d0d1e1a44a4f4425804600041cc839d084a244c48d9483122e3a7428886c7122a15442a7cb810fce1f04473442586820e3c01184190836250c3aa82e51285106e28984470fbd106638685fd1286111c0c8941e871f008c0008921125224944888e9d08b21444363814b0a9a1a443f587ef0e22206419e93510c36431a1a0c00107320e74279872526c1008e48e8023129651fc12ec2e521dd063608f84f280470e64011839d031a25141cd8ba10e3a00049b0418d923a0e640c68c131256111c00089350a460e6c1eb85510fd21f2c1cf841708320aac7ea4023831a24740008935073209742a089450682304c011892a8683226c0008935123a148c4a59411067f1fcc192c7b51775097644d891d07360e748de889f121908fe71f811c831b215c48e845b000224d4291854f0fda1d34050941d11be3f6c49582e3242104761cd839d0a1a2eac282405d88064842020d0592056127c82f4023873614641eb839f202d0006020818d0046047402e892b10ae0004221846328e2252a08ec023031a215c05d84510003008c08e887b0002108c4a28399073a403c12e8b8107b224fc87b889a831b04740c68041201e2014011823f11be0474000825d043e0b5e08f9446847f06342aa8041059e44920c6c02307320e6c2218ac51256111c48e411d80460c942aa87f30f6a1fac3ed84db127e01041c582dd059e111445d88df023a0b8c42b411d89e60314a19892b237623d2020c02300020de41ec889a8047008c26d833f0002010442783d90c4903f623483ba8083010419f802309b607ec07e8073027e423a07ec8b3031a0d1c16e918480830cfc01184db031a0004476869101fa047411f804100e63804459404180020cfc01184db11da063407e811d047e0e640208bd0847f248c0c6884f0aaa02ec3f6874d01be0bb449e8733088a479a08ec11d031b0e6c22f844908ba213c4919443127903f602c833f0046136c476839917a203f408ecfdb119e0cf48c282d7088a13cc42740fd80b211a4020c02309b60cfc491800103f6119c2118939122a144c2a687e70f9a1f746148c21119e240c06283ab26ea03c2011c33f0002108c36e849707320e6c1ce84e9170210943008443023a15543f387dd0682008ca21841b0aaa1fac40c879907320e741a18691266a37cc35985bb078a0f2c31f8669201a20343e992b68047110c2aa87eb10321e643f9873307320e745c086dd092e196c0a683430f3a42740ff8041004611a46f99335068615241c78f5b0c12190405b81f30e5e1a2c3b486b301fa18fc2c28669101a03e439c818d047d196e02f8840868300041cc839d09d22e042128601023a196c2219279068221042348f5b11ce02dc050931e8683108c221927911de0e6ca2188e911ce144c1eb8d570a7a0d0232dc4430aaa1f9c3ee8423002a00341cd805900ee49e4a21841b91de23a44738513184223941d58341a6be0de4443411d8002108c1cc839d09d22e0421287330c02106c41b811d10ca0d0432d885e868317041a0902c8cb700042118399073a13a45c084250e66180420d8015001a01dc2b784691fb64e6a20dc86510ea110c00f8015003600341cd944310da21a428983d70a9a1f9c3f487cd0f9630a44319165067a431c81a85e10835180621285670aea0e6465d89ca884b0e641ce84e9170200041cd86012806172c2aa842307320e6c1ce87eb0fce1d745e88059084a21d408e887910da16f42fe9051208213c43fb442588460e6ca2f88ef11e623a421288e68c830e641cd839d0e3a1c7ca004601800211c408f949a884b11642aa87e70f9a4a3c1eb919f096e41040eb935320890eae29e83aa867f0cfc212845f08aa211a212d317000210943009317000214f4312d28d0fe61ed4342813f15520b8c1c6833d07160de418a888b05ee221a300c33f0002108c42886010a1e14f441c855f108d18060009317084b0e74342813f097d0cfe1cc839b084a110c19f45cb889211744944425a62e109400045a18a7a12fa212c423073a1a141ec813f023e12fc2aa850f0fd61f9c3ed87cd09e616842e5855f11220f5c9a183a703ae10922e5c4f303f61a3c4928201074e4dc446988ef018a423ca19805919e222d22d0c4f303f61a3c4888201074e4dc446388e7018a423ca19805919e222aa2afc379176113ce1cc839b292d108e29b934087b314f41ce8685236d0eae399801b001a1b3c0cb87030976073ca1280ae87530e641ce868f159d0d5e4ac8b728317062c22e894c867f2b1475e432587320e6c221845f0892215c562892a823b15e42b385750ade0e641ce868f0d2221c45c0886481470314a19403f8a5a449a000c03f0146000408e8fdb06f604fc2ba8325036e0b8c172833f06ae215c42591c3067a210410f912f05ee191a1abcfdb09b6) (ReplayFast.packedGroup 6 0x4dd211fc39f05b506d64a383d71259061616d852305b60d0411f839f073a01745f893ff030a1b342a687e90f961d8c1ce839b237a222c00a800d24da4dd40528d89083a0a540da423f873a0d040008399047d0d0602083410732304c00083d10a7e159c00d8575001a0e6c2fb80af10350f460208f5b03ce3f6c00d857507a209fc87f43d180820e646098fdb00ba211420c88c2868304f416d805d004600042a687eb0fb60d0447f892507a2150429f86cf22d607dc0cb8381003615d4006827f026e4e340e388e9015e1a441c780c50f4a248a1e8c05d11fe157c1e888908683008c2a687eb103204f4020805d07ae16ec483842511de0d04256889709de1b3c39987030cb20cf435944ef804616ec16d858f128d12b602e890707a3065c61c434191de008c2dd82db00020e742a0833d026e1acc32c8252827b0004275404185b60174011800107320e6c1ce8041121646f44a18519027a4ee45c088f30d220d04221854d0fce0f4427887f70bf6526a1e8c02305b601041ce839b00ba242c8de8001027a4ee41cf8399170223cc19e8fa086830e641cd839d280624a422391c8827b01041ce839b00ba242c8de8943073204f449e8341280624a4223903c868301041ce82db0736017448591bd12861464000839f204a405429f83d712520634238413d808204f416d839d0736017448591bd1286146401183d10682110c2a687eb0fae12b21a0c02305b6010402e890b073a0e6c8de89430a3204f41e880010682409480a901d205214fc37e83f5204d0d0601182db00820174485839d073646f44a18519027a0f443478197000215e42b383410d12442467c830d11e6054c895833d1c310f46347839d073646f44a1865f129a1b3c9c688f3071e1f6489e434187360e7482483f120a504f6020839d0736017448591bd128622640c482db0a32000400d800d1ffe15043f387cd07a2235c9d78929068202b442a813d013e373c250948e87a30e741cd91bd12863f6c49484470abd052e83a8db0827b0e6c1ce9047204a0ff46f6404185b601742b3857505ca04f402083d12682241c28c814a87a304f4172850f00ba00041cc839d08b2480c5c084e0827b0b9416d802300020e6c1ce91bd027a0f4427784f50dfa14742a0935b061a0cf47908f2507f6339a27ac39d05b6008c19e8f311e52127c79044ef87a20e741cd91bd000214fa1e8c2db0ace15d4291814b8be613d209ec2e50ace15d409e814b0be60e741cd91bd05b6008c00083d109de147424d847509ea251c47785410d9e4e320a5c39d073646f416d80010af2159c344814b0d9e147423a88ef271a225c2a0853109e914761cd839d1e963d8c1fd8f7a89eb0e6c28e413d827a13d228ecf810ffe3d9227ac2e50eaa008a277c39b1ed63e241fd8f5287a3197c2f18f8886ef0e641ce890317022392190c71d0e05010616d80010af2159c1cd839d0d12505c19091bd0a5e14fc2f3839d00810c862bc856700021a2401182db00ba0e6c48785290cbe178c827903320be14d429f86bd02390b6e000805d12020ddc49b82db12660f441ce839b237a150419043d187a223347ed89210bfa09721e8c1a7125e143c22c854d0fce1f341ce839b237a24c46148773124206344264321a6ea25ca16dc001073a0e6c02e8901237a24c416d88930312147c1bc83d085b700041bb893700ba240416d8023003615d40cb916b26b613bc13f82ef0a1e182c2a887eb0f3213d416e82e311622134a238215043e23ac19e832089eb000402e8901004611dc19e8cf911d50dde000805d12021b742f4839d073646f4498851d0a7e0ddc43987e90ff60df491c4377800224ba02ec05d06ee14a42f4921909e9153e1cd9325209d14d629483f107f61b9c53d442587320e745c083a9800213821bbc0010046017448986c515d1017602e8377113a000449b83a9128e3a744a0853f1e1d0ea602e8377113a00041cc839b073a38fc5d04389867a0e221bbc3a906ee1b140c38c031302178404d84248753017400086010a6a008c1d4891f128e1b1c4398b1d0fce17ec3ee8c21125a13cc1b7854e8a6b186c29a8531126d186e48f85331225180602e800107320e7411f454f803600340d380ad084a178402e854f030e283460188588a9f008c000891f1bde244a212c00100ba069c2a2802307362b2c40d891f06ee37ba02ec05d073a2fc42a79375046e10949ff81e703b600041cc80f501e24d8427087150e4a2e04a4d857d0c664ea411d454f80ba0e745f8801b001a02cc212805d27fe079c0ed9341000215e41cc839d01ea03c4275936109c201cc0bf87150e4a2e04458949b1aba18cc9778252884b01749a0850f073a2fc42a78839084a15422a7c54f113e211c2128ffe8a9f01749ff81850002244c426836f1419106e1cd839d202e411c2508e3485b7008c0008399073a0b6a0a5c5670aea17ca02ec00100ba052c49889170a46106c428845b0aaa10963f987b527b9106e1a7801b0aea0a041cc8c13231a2494469844706da0b3c862414b8296017220cc45b0aaa02843f6874d2839052e000841b073615443f387dd083230840a58fdb2886311474a44198002106c0118399073a244c74e891517021064473441b8a221d020a5c0230002248474e814b08330cf41b69034871f11d450342db8d1e1a4454f413d8bfa)) (q (ReplayFast.packedGroup 6 0x63e5c0887081b704dc0fb8197015e071a020c041031e036c22e833b11ca0476172834081b7063c30c80db008205a40008399073a0c745c0869b09c619fc1a2811d26d622a422e80ff0d76155445e87170fce0dc436284f30f4e1f348cb910526ee466460e411d831e000408e83990d36010422e80ff26b20b6c1ac8387250d0dde5dd888485b711742aa87ed0ffa006c2ba8281243a0b948cb862906da17fc461418f87320b6c18e80db008205a400d8575068a063c45c936b18264414100946b1141063e000816907320e745c084e30cfe1a6c175837700021a6c33f82eb12160f6444c836f031d0dde485894d06e2063e1cc839d170224f400d857507360a0490e88d704020b3c494818f232d0bae39a86ba85b7036c02081690002159c2ba833b11e60b6c39a86bb0e4a2e7c95182eb0bed0d668cb82d91186238c362919705b2187c8948a731806143c4698c5511090b6e0b4800107320e7432c93650cfe138c2608b8106ee23dc4758371271d04760b480db0676010408e82da86830db48cb42db801a005403d82db05d6006c2ba828106820b9416788f3243a235a1a0c341036e2532175c00109b2006c2ba828105d64c2c3929190868315d42b385f1003615d41408399139611740758827232d0b6e1cc839d05b6138c5c088f311ee0b940db411d8082006c2ba828102d2036c19d918d023a0b6c175c00109b2108c985869b11ca22fc1ac88ee85b70004168cb9f01fd047600081690e6a036c19d85670aea0e641cd839d05a203ac2fb92a30e4a1c7c35d82db09c604745c0853f1036239a16dc67f00010b462ba85672755061674584e281ff1cc490340db808205a400a800d00ee036c07f914f22a208f400d857505060054006816900ee22a441d88a100be09cc1688d0881ff036c00a800d02d201dc7ed833b068a44149b5883b074e017c1cc82e31a35036e02080010036061419d80db05b6196a06dc0db01fe2aa41bb40db9fb60054006816900ee0e641cd82eb11d2210405d844d074e4abc6a18d4f01b60ff447342eb8002006c16dc21f004607b48e94185802a00340b480770732311494340df8e3e1c0a056c3cb1e0d010619d8041030a02b442080df117e196c169c45f2561037e0008fdb11d2037c47981898c1646fa06fc84105da114c9d287ed0e9a196c06f40ad867606141ce839b237a23bc16988e902d201040c480ad11e617f422785550fce1f3421383d711cd062616988e9073222fc16789cb0886239c0c4855485a70e6c7ed944309e622fc47985fb023e239c16c88f70a260b4a0c4c7e70f9a4eba0c2c345030a017600082f70f92087c5ba81e5003615d402e418580020bdc34d8abf073a0e6c8de88b5117a1b0c28a915106260dec32c911880bb09fc1b1404180ba0cec0b48041015a23cc7ed88e908960e741cd91bd11de061447383d71ec20e1c7f64185867605a40568fdb08cd02fe000868b0d32426c47640ad873a0e6c8de88ef0002159c2ba87350c16419c951844311ce17dc289867b0abe1aec44383ab173d01760b4833b068a01047ed81d5073a0e6c8de80010d360bdc55f87c9043e441445e88b50d86112417540418002010434d80ad157e0172056c0b70002006c2ba8399073602e405d88cb16ea0bdc05f405d8002010434d8399073a2e04056805d027b1cd4090cb650d7502fe0f284410e3e469a056c0010036238c42c80bf16ea0bdc49681e502421f2202ec0410002006c056805d11ae2dd417b80bf03ca1f24494812189e61c7c9a2836a815b000434d80b707320e6c41f80bf10962b44517405d808207541ce839b237a017446985150aa21f9c3ee919b118e14542a887ed0ffa2b541eb84590bc60e1c46586270bf613ca02ec0bf05b217fc000869b073a0e6c8de949d05a62444279871f145d01061cc839b117e02e405f884111d22b14a2184f3088623cc2fd811f11ce0b643f185e311ed008e34d83348003008c05683490242010444780410002244c02e818526b60bbc0568023027a01740c286cf00824e34473413d8d2205343af405d8082017447d41218082017447d801f000202b40b4800d034e051c011804107320e6c1ce91bd1226150409085271c7238b4272849f170226c447340ad8082008c1cc839d015a106444788730fe60ea43da8b8111ce0de41c440ad815a07e40c2804100ba000400f8015003615d400688fb10d20e048b5819704fe03143d284e0815b02b409e81f70082017400d800d11f602bc0cb946e815b0104447804100ba000400d800d07360e7447d89130832211c05691bd0a36062422f8541013a373c89c90d4830b0d0401182db030a0f4420cc04100ba0e6c1ce88fb237a245a1e8c3410a4a13b42bc856700021a241cc853f12fd0d06020800112250b6e32f8185923e01060c28041047f110ca388ebc830b0b6c291818505b6017401180010af2159c1cd839d047e1a241e8853f0a8a46f4487865f0a9e412480d8ecd0942071471b423f85b6061411f83d107360e7420c90152036128c71483411b963f541cd829f1e8d10661cd839d083241242558e330682377c7b1829f1fdd10661cd849f094238dc1a08de51ed60a7c7fb43d187360e7480b9047093e413211fc18505b60e6c11f841b061e3a6c7f882991ec908fe0c2839b0dfa08fc80c8fd507360a847a34341838a) (q (ReplayFast.packedGroup 6 0x3ea42d1839d1f4a08dc35486dd0cf63eb431e85850b8a198a02ec01b0aea09fc00f8ee91e420a1c7c6400d80ba0b7406b805d00c60054020800d0732047400a856f04660e646099147027a01d4474413d8292085c09e4149919601d62248074827b007c1cc8075071a1ebc3c18dbb04c1035e09e885507320e6c06b8074827b003400a80d500f2017400f839905be236202ec063002a01042b782331172229409e883b00ba110c22694711159017603a805d10be053400f91d480bb000426e88b320020174456413da28e228409e885f029a0e6460988ad003e11248ea413d8732304c45686030002137438588b280eb007c8c24063803e0e6403180bf1f3d018e00f83bf078a3ea202ec39b1fb6510c7ca40418082017403a88b910f2007c00a800d073201ec03180fd1a4d01d602e804100020e641ce8b81027a0524011914f1fb601d20a4c1ed1eb60e641ce8b8100eb01d400f8399031a052442f883b290a06220a4c01f07320ba442788370292212a0c6c075179105260318148827b01748a88399182601041ce8b81003e0054006807b11b20b7445694851ce20a648e1405d8082000434d8399073a2e0409e805c8313017c694405d803e0e641cd805d12523f6c46b82cf071a1ecc3f7855508862b1422f885480bb112400f900f06da01744854149874e34a207ecbff1a5102fe00f839900b70efc1e58fb4808302fc00094310292453c0ac8015003615d4006804100f2016c8c6404180820004a188149229e056489b8fdb003e0e6407e4041800250c40a4914f1fb6137c8a6815907320e745c0801f02fe06345ba830d061234cc020892111264dec48040418082007c24f849b031211da0c6c17f0317056482e4189803e0e647cf8d271cde093ca4241498002453434d82eb061a00048a6869b1dde0bac00f839906160ad406dcc45058102fe1cc839d170202fc00f800107320e7426f93b91f663e941de8fc8817f00041cd839d237a242c05f837106de25349eb8898817f007c1cc839b201e40d422185cb0a1e487a020c01f07320e747d98fa5077e34b200fc0db0082007c11f91968083052405f9151008200041bc836d03160ce442f81891101062e0a480bf22a201040c586cf031a216c9c68864831b0524367839d073646f406d80bf22a2000439a867b0e060c6c09b813f0a81062e00088671116062633d9038829302fc00f80410002052445e887d03160ce48cb88f706da05645ba890e8293007c0db40db8ace15d42f9818901b602fc8a8801f0732272c0a480eb1005062605f801f002a00341cc811d80f24a1a06dc01f07320e6c8cb80d788862b142e540bf823a02fc00f839901ad02fe08e80bf003e006c006818910b2062c5549197121e0de406d889c8313007c1bd81b31ace449a08ec0bf003e01040db887c817f062405f80410002063c43c885509ba047449e88d704020634494418f8002062400f80410732063c6098ebd250e01cc8cb837906da216c43383ab05a1063e00f80410036003441b8847015e11548cb837906da20e4422819703ee51ba0c4c0d5003e000400a801b001a0e64057818f0292016403b818102fe062426f81b1139611a47ad81e727fe31f20d8c00d003602bc2b38575073617cc2388406831f052400680d5003602bc00f839b00b230540c4c01f2902117c8e54149803e2f2205fc0bf251a1fb43a68461003e465c06a86190ace006c2ba800d073611c405785f3080e520ca4087e30556037205fc45d017d04760398fdb134902fe30c80010e62007c2b38575232e04741bc80bf029203149cb867b17e905262aa87f30f6a007c0008731003615d413f814922d61b3c1bb85ff0cf64e7c3f141498082000443388c309ba047c48184f3040223fa05fc01b0aea02fc42294751071007e00f81490082063c7ed8001070e0e6c1ce82e910be22b426e84df089a02eca4288b311624a648008555114a1f9c34d87cd08521c3c38684c70986074c23a922128d1007e000801f0292063c7ed8041106e20ec42584dd04b6096442783a722ce1f120a4c18f1fb6007c0208001031241ac05f82ed10f224a426e8eef029102fe7ed906b0082000441b884b09ba3bbc2aa884f017e21020c4c18f1fb6007c0c48000831f311400fc0410002007c0d8818f055e137416a88b3115a080445042d5803e063c8a7800100820abca1882d529190abe42f82d510c5063e00f81b1008215e42b385750ade0e641ce82af10be21b412d8259067211243e28865074e063a157c01f03f603141c28001003615d42b7879b0e6a451c8c682150afa4194140869b14ee156c35d405b96ea0a0200fc01f000201cc0fd805b04da09bc838914d0612423a02dc001003e01cc26f839d09ba006c2ba839b1fb6031477791630886016c491892111d2155434982e50fd624a43ed918d071e0a048de892480b7007c03980c522c6110c0008eef09ba016c172814991e6483c49e40bfa42646ea02dc01f00e603148da809b00023bbc1c38567003615d40068735228e46348b2826f042a09c414085e10bee02cc10580ff20ba4d6c0a482ef00b61e1c157405b8d161f6c3cc8327017d007e00083870082007c00a801b0aea00341cc839b05ca0b3c43c88630e6a304c8c6906722ca21b414084430bc20d3c434855500b61fa428983d70f96105c7f983bd1fc5) (ReplayFast.packedGroup 6 0x1c0a375c4ff28c90d4e9a4821f06a6083c10883ab091217e2374c67d0cde1092368c12b21321182363d44500f911ee08184a108f51af604e923e8d6b10547a846b3876e2f42355c45b0a524312174c209040a0ba2348c05517c107262bf81c88d1f025c2ee827e8d1b065ca12466983ee447c0e3465f819e008232ec3792189196e0548c928c87494c07842918a72066414846418c924cb48844629905e10f477e4627806e0c8a312c6cd0e01188e38c8717042a2d7c0fa906902b205545f482348647022419145ab8b564f1a000c00128b1187e00094388c3700048114603800229e2300c0010c4517ee00086fe8bf3000491645cb8002190a2e2c00127dd16ee00086d08b5b000439d419d800206722d4c0011709068600081a08b2300049dd458f800248122bfc001240115f600093d48af700049ec457980024f7a096c001025915d600091c08adf000467545678002433a2afc0011d95155e0008cb48a9f0004659454d800248c229ac00115cd14c600092088a5f00044f8451d800226d228cc00110c113d60008bbc89e7000441044f180024a42277c0012525131e00092948987000494044ad8002476a098c0010261123600090c08913000487a44858002312223ac00122b51186000913088a70004768444f800220b2226c00121c1112e00089c08893000486b42138002084a223c001210d05560008154885300042fc442780024202010c00100411096000857e8847108c1428d8c8847394c1448d7687d318e41f493b727c510761048205225d0d5e3f8835688372d7c59481f4883307a45a843e589322d121ecc5ff29290f5e305943287a316249f543ab82ba323a1d4c60d07c90e9e00082b10322454a1cdc57b09110e267d193f886ef1924246435988be473a15ac5ad14c1002e0c882070712002c1398ed7059e064200ccf3b09323cca005c0190712002c15a40198412081c1bb913500320e6c0c88209040e0ddc89a801912120b642ff88f90712179c98c40198412081c1bb913511f20e241ac8191003215dc72083eb074e2e4c16789050a2643121d3c8fd088e23e21cec0c721190e6e484845911f10e3e6c1828d1ad50e26104820706ee44d4608838906da229a1c4c203040a08ea1acc3590412081c1bb9135032209cc4448379222a0ad21acc209040e0ddc89a8191059e0d6476b43778322080c10382cf2836418a1a5c209040a1f22193c1990a724602148c1f70272072a0c8c191040a081c64c829085d3217489788a285230a440c882e9071211b2148c19105221ea41bb838f08a20e24429429183220c9c1048205040e1ea495290b5058617ec38f885303ce0dac4218203040e0b941b68edb1cc60a4498c432783220c9c1a582ed232e0644193834b05da082410383999e360d4476d434b869e0e3c1c4834b254a1c943cb88f1201e0cec19e887712921374800893a864f06441938209040a081c95290b505861c7c2428908871f0ba41028207216a249a193c2ed232e0ba419388fd0406081c1c78751052a0a9c729438f8406081c14982a51ca50e26102820721690dde0c882e908c6113c424435986da0de4444434b86da2422193c209040e0d8c1b281e70e3e4d8a177c37107150ba6068861526c50abe22c919683230abc1018207056a064483182e9050a25aa174c203040e0b7e9e08e86856b080c10382b505aa0b6e6b782891c990b56142829b1b0d0ad610182070f5906462b48577032217ca157c36d06f623040e988e08323082400c8577055e220c462941b0016479472088c111920fac2238b9311a20644363941e855f069c88a426188b208fe29590c4842f133c1db4201827e0c5a0e9c209040e44d20dbc001018e0e0c0b286a506662f3c56d808901e906d65538c98836700040398cea83631324607418f805a16441a5418d86ce0d8c2ed89b683131adc35c872e829b18b431786448293303c09eca2d2355047634b85b481b7036c9e18f6507e23d3206dcf611ede0fe47a440d7993e452205fc52b08b6027c84440758a1a141c366854480c70594352931480bb366c7a384131ed101060208d35078a3f72020c3bf077a34f2000c07505ca000200fc463188d006e1e28f9e802b07e492e400d8e6a4592000c01f07320eec2218001003e16a2000c05d0002003433d867f126e0e7c48f400d80360004020801f07320eec221800d11c6253447b873500c63a2c49687cf1281003600087311d16007c1cc800d0776110c02e80bf008200542b7801b046a01d462282cf04da22fc467807302a647544314075803e0e641604063803e0e641cd944301b5006e02e8001001a007c354839d003601d406b8fc900c651447e8811d2679018e000801f0736035c7de8fdb0cf6018a08ec2b1046e007c40688150ef61de460293291d8639d413180bf1a5d035e03a83bd00b901d602e8001001a08dc00f86a907320e747da8fb30b0e01d433d8fb70c7a198c407873d079634a42e18399003e0e747d9849f0b4a155c75f82631ce101d61cc801f07363ebc7ed8063836a247a00dc01f003615d41cc839b073a46f414080d7129a01d48c680631e45035e7ed801f07324ffc0f3917708ce0eea03ac05d003e25341de918d1e5a018e171885880bb018c02e8fdb003e01d44a6934f125101d600085670aea1cd48bd4063803e0e64000800d1f3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ac180827a85ab20c413782d50fee39341448d6f104203ac419ce7f104739e41e38e84904320c413782d50fee39341448d6f00622f1c418882304cd0b563fb828505aa20c477b826f04ce012c778882101d60f1c3b24821850a0b540188bfd104120c63fb88311c9a1fdc1448d6f16123a1473c83c707963542418c7f7050a0b545848ef71de20f1c1e58ef501d6342a416c6e9269920ae1c882349047012c410c0770302207e0bc881d890202ba3fbc3870fed206639a86cf0bda15ec0f186070af9204e6b983bd1ae1203e1c884248607002c38f81fd08c20c0c46a480d82f205ea404c48d01650c060058021046a066c180818c900f022c13d800b006201a429a818d05fa0082402c7330c651fde3fb8299050e0a8414f8e4b1cee49246b647ff8afe05ea085c10b00411fee3fb824d04b63a123fbce6d050a0a7414d8ee71f3649246d446e58dbe1b947a147f585c625e23efcdeb26663dca3eece631b3a0a9479c47d983c207cc07a47d7821e059a3eaca591572282a1cbc33b15fd0e4e1c983971ead0d561aa8a24884746bc04d84231cc60a3c76d47cf8b76142a3a9c1030356009c1ef875302511f360cf87cb833600822dbc45f0b6d1f1619d834915f1152e2a5925287ef365c7a483f71e8d1f0e4e593b326d11f0610885f68f5343349828f6907e23d423d3c45d0aa91e7622f918482a307e4062815101e11e6e0ef91c48f2f0e0c0ac817a8f1b155486193cc8f0f04bc09d83a68f0707ec062817a8ef309d40cf91e32121014e029804f02f513f627e866c8edf18f423d476986b605ea3b1c03528751d76514918f105d1c86390875d1c761294715475d8932126c717472197ce38f2360c0ef01ce05648a6817b09e61b0439084ef012606923a3c09302f51cee076847c8d231c942d7839d0769000e00186908b57000c2d5414d800605320c4c00303111ce600191fe81a7000c069472f8006518a281c0030a051cae001907c8e4f000c548472180064cda30dc0030c351c6600193388e17000c3fa46ff800650a20bac00302e91b0600193308ccf000c9f2412d800604b2240c00309011936001864c8c8b000c322466180064f2a318c0031a19169e00191788ab7000c9f4454b80062f4a2a4c003180d151e00191ec891b000c928447d80061232088c0030221113600191ee87df000c87843d1800636421cac003100d0e46001911083eb000c41541f1800611320f5c0032179041e001810683c7000c397417b800607d20b7cbd50d824ae20a8c0030152029c0aa81f7070a03140fa907d0afe08844f541278006193463640838e6619ec07f871d0d2e15f4380408180061a441da404594c61cea001c1510a9615240b78c57000607ac5b787190e4e05ec61a802d08fa0ef402280811716325c04184e3226605a435d8661193a128408181270eb5020e0018c3508fa01142a5854902de315c1de8b8b0102325c1fe858702a205ec02c81eb16de125c25b84af0e8e329c64e87b90f7a18f408187d30ff21d84390847b215a199a001c083008a2e1c0a88baf000632540f58b6f1d3212bc64481e310261d5c5f28c6683c7020c0a881eb16de011474c8497186a000c64a870b0ec231420a8cb3f02dd020e37f8c870a9628e2040c72b0e32152c62f83948007000c5c392c9190a05bc0f58b6f0e561c642a58c350eba32348578c91190601146438631174d01165cb816e800701140a8802700050116041808107dd000e0f58b6f0cc23224081816f215e320c2ad804518a230d412481ff072e1ce400187710f020f442d38bcd063e0c2c621416f82de07ac5b781f10e3215240f187270722151c25c818323f10e463b1811b072230c40a88b8682df05bc5a68b5d05322d521c8c1eb07222dba0b7c16f0e321c9c35d8769198118fe31f831f1746424c3b047698a8e07ac5b784b913c5151e0f58b6f0a92151c3b7876909c51dbe0f8854903c6060c2714769826e15020b7c16f0ec7078c0f8818316cd1d7e9be84248ebb07ac25b8b6e8eb7161c5b643df90461f4c1ef43ef990a0fbc60047518b7a16fc51047478b0e00b41d14721a14200b4093470f8f2a16548e88bb286eb0d1c97a41eb8e1e1d1c28781e303d60dd439081ca86eb143c0f181eb19720dd23a3c50f03d630e438745159536145454a473d801e01e2387c73d0e1e143c63b437586ea151c28847218a1e1c8438c81430e0619ec88b45118e8e14942888b2a8e8f2c9428a8b1e8e832c9c4fa473d86ea151c39dc51714ae145452845178a2e14b4595470f86ea151c20ac4150a4e490a20aca510a2229321edc5730aca17ca1bac41506ea152c1ed83f307f22d2a20acc5f08290f6e1ba854b190a101459a43758e561c6431b870f0a96151c1ba83e7190a1c3c2a5854706ea0f9c61a8411171e11a407583da8e1f0fe420083f30a1e1cac38c8633186a152c5c38c8708d203ac5b0873b179a05bc0f594250a92152c92983b30e1d1cee61280eb16c20a1460092491e021c3e1e28c8286eb0dd437fc72b0e3218da1bac6ff0ba215ac1ba8b4f0e1e325a388c00516911c3e37f85d106ea30d41de8c8486eb10041ba8c350ad60fe42a4854b076211a464180eb0f191c2e31e863f1912331c62146ff8e32158c2bb85730b5910562a3854b21b21bfc6488415170d1bfe207841117391bb624986490d92) (ReplayFast.packedGroup 6 0x31ac16d829d07a235c400582d5050a031442a838501de0ef46b9823915a61344191817a87bf041c22943d39c8603fa1e8c02518d60b5414280c507a6215414f83d110c90f4e39f82c887a3009414f8c6b053a39e414280ef05aa031416d838500160ef44228e7b02f608e4191c0930a6a157214ec02510aa216c0128855053e213214dc04d1dfa2a7214cc37906f6288a142c285053e00946bc885705320094142829f1af231ac16d85d305aa0e146b883bd1ae60134569843125ee133c14d9229289642ac434846a8537002c238872b06350a660128285053e216c6bc4285804a21940128e851cf20ef473d804d05aa0a1491483b30982009414c82db18d64b5473e8e851ade174c2c392f7099237d4740810309422db43dc87d307be1dbc741824f1d110a660128832850b00947428847004a3a1414280570b66303c2608865004a39e40128c6b05b6174c0058299084a18ec96a8e7d1ade4bdc9698df51d021d6c89f847a8533009416d8c6b25aa35bc2cb8e891cf2385497b92d31bea3a046fc83d321410a164268025853a0a64012829b1b8a400c1918299004a0a7480182851df20a6c6e2808b10a23fec31a906a86473f7c1e383cb1ff603ac69f416d806e1cec19180528057059c0bd4025804a0b54311802b02d9093e2cb93b482db48a48a38468829b05b47f5402b80160b541c287650ba60094311802b0e560aec14c808b194a093c0a68fdd0b123f840208fd31e0216cc91981b101620f4469d81a71c46128c953472b8b2e164c2fb414d8eca0b5415d82990056022c3118ca5049e00941c2800b0082201c78085b30e56053430148079fce0f2c69b472b808216540588cb1034e00dc40383cb200a38943958fe6900f01042ca8ce31a8234dc395c4ab173206c40818d3a8c471d9401582d5004a0a643119147107d188e01282d50c1618dc3b2802b28820a641c2800b057621749a3808b001600c40258cb1004202cc074819b0b1e186c836848d0c461f5a015c02b05aa0094914914708d2201a015c02505360a6416a8dc30056201c78088388cc7210c6e1402b85320a6c6e1825105aa009430587650ba60e14005802b0dba1ccca1585931b8e198c11184750c9a36fca448db68cc700942f6873305aa182c14d8299070a002c4208cd7078a36e460785b3179647d423a45938bda1ccc0a686f1101d00ae14c829b1b8636dc42582d505320a6c3b285d31b6e164c11082230b1209441de8db925ee4b4c6078d651b7e130401585f70ee2165c3e9876f1b8d164e14d82991082212a012c7650ba60b5439580c50dde198c3b2944105aa1cac06285d305320e1443b80eb0bea03b42f9824f0dba15842cb886d04421cec43c8fdd1a6a3f847118025078a3f4c60784c91fb2128c2c9487ba4661da243cc6dd0532093c017804110f20f2c8028fe71c4a12ac2c98c0f09923ff243cc041005e338c6a08d370956164c60784c91a7521b643681e525b20ca488448778cc61d9416a872b053221dc2fa9347011651041c2800b01d214d42138739021e442243bc2bd01160e140059347006203a402590d30b22055439c4875818a03a402590d3222616440cd87968cc70b5439580c50eca174c37782990536370c16a872b018a21d4111858905360a640058da91b6e00bc2fa86dd07b6180c6e386af25d60ef43ba8db90ff2198c335863d095636fc60b8d6490eb0a6c14c884119ae21ce1e58db690830a6414d88408ddf1bbc164486d81160b541c2848d02f602cc1ad80370631093e128824f1a791cae3b2829905aa21b4395922908d620fe41f934683e315ec0f8472b90da1d94a20808b05aa0aec14c800b241a08843958471268d1cae018898b247a0554395486d85360a646e1829b053236dc14d8299078e11c46de4765850a0a6416a91750eca42d477e8ef3181a0ef4778476585aa21b414c82851de20b548ba846b0eca0f1c6064871931217ca436c9890dde4642434c5490bed219e1728d7a90cb108473c486387de01da430c269152d217e14382a11cad21762b0856b0ada000465d485b9aee0f1c6b8485989a20eca16dc2db050e0a7c6b44857999a0f2c6b848559d0a0a7c6bc4853859e25f2428cfdf0796329469f484f877a3fa2425c3cb19ad201e14c829b1b86201c6de4843908636f241bd0a918e5201e14c829b10851fee85482348fef08c42d8854921510b5640387f71cf2201c3fb82d5084333cc1e58e8485ab0b5434787f7100e39f441b87fb10964e1c4db80eb073a15ac73f8c73084239ea425c2d5100e31ac9238093011e1fdc5e388371d0a212c133884f01de05ec73c8845877a211473d484f8fee201c426ce7f078e39e2425c8070fee08e4423ce7b077a39e2403c2d5108e1fdc14e880724924c1a423c7f70536201c6db8cd70796370a403c29d106e0b5434787f70ff6211c9249387136e03ac7fa839d0ad63fec6398fe9084310844038a70909307ec07a4847853a1fdc14d8dc50fee20dc16a9247011e370c420826701262e0c4218dbd01de05ec6db83bd1b7221162d9923290870f1c6db4841847220e66dc83bd1b6d20de584826f05aa20fc3fb8839178e0b5441b8c6a90730b5441c883f806232c241dc03100960c0241cc7f705aa0a7414d8b831b8a20de923808f012620d6656883182f206040bd48218d5e371a180c9b70116)) (q (ReplayFast.packedGroup 6 0x3c4462783c71e05204e034800b011626dc13d85db0a6a2212180c2d520160c0239fc42909150c060a89249050e0e1c1804691801614d41b4460da6763c321dfc69101fe31a49c8839d18e50c067748eed078e3baa16dc26d05ab0a840a88025041e084413182d505b6488c31a83d125ba50dc607805722021a942a783010c661c4c2ef42db85aa009413182a102a2083c00583bf042a2d7c07682db07a34c8c8088d4b077a35521dfc02504c605445e8821125ba303c77e80570f8e1a942a7860d27da0be42a642d5842a2d7c0128263050e054410782110016492416a82e7244602b496e8c0f0b663bf402b88130f8e18240ef88470c5e214a16ac1512492009413182870422002c1e882d508ca3bf4056ccf7077e02b468743bf877a0efc68846778bee1b2421242d58da221742228cbb0ba20b521e8c025042a2d7c1318151041e002c39f90bb0ad6174416a80e501da119c22082dba5ba303c02b881285ab214c5e8839d09890546012821100160b5416d81512452511c62e83d0880f20e46e143d1804a0544436800b04220b54a2382c9058a023c91482db08d60f4433b840690db002c10882d5288e083c5b585f882a30b6c0a8802504c621b4439c879107a0a8c4398dc290db009416d815105420a7c13188079be233841e58dd282a30884012826305b6002c10882d5041e2fa40a892a310da2fa4403486d80160aec43680ae9123120c4f0486d8c6a0e14076851d0166163c2744151804a002c10882d517d2083c0a88807a32202ba242c4851a7a225469c4485890a3f9c1e18ff8890b22544484151804a002c10882d517d2083ca2780af004a098c66181f902a2119a16dc2db0016009410882d505920b140f3944b041e17e417e85d310d90b6e16d8025090a098c111880722ee45d42628041050e0a7c6c54807804a0b6c111800b0422174c42d8806912b0f041e68d3690b71cd437488518af61aea403c00b004a084411182bb0c3e088442882db100e0b541c285d3197618bc87d85d3001617dc10991f5181e1104234417d82ee05f40bd48078446098c242800b04220b541c280c5131203cc4e991b50c3e3c0431785f70cce020c27442db8016009410882d5041e216c005802505b6098c449919122ea3bf48f440418082201c7e94893804a08445e24891878a3f92429d08d1dfa2f423afd30f1b651216107800b0ebe2fa44298485015d214e5f482230442214c2a6919116d5223e1458ef69117002c42f82c9212a0b6a444c72f0e4e17da443ccab192522162a6927f04f5220e77b828b2005220669f828b1a1521f6778828b1fbd21ee1b486d702d921e669f82a319ad2106420884490ef1f5c38e80fe87a30b8c1e8484d8116063413d482190420a244264109a26a04243e040ab811202aa438cea7051235fa436d1090bed216e16485f903ce0b1442d944b05fa442216dc61305b521a6685828919ad21969a692a290bf002c0f381df0af2071a42dc59923e1215e305821516be002c2f5942b0e661cac18a8547084a16c411585490dfd157e00587330abe18ca181d2470ba609f400780930bee0c0c2f5924704fa003c049854919f216c411a48518ef221442a6485585c6188a429c8530a99210e42182a1053e36d2410c8211b8520ce4198287053e3612429c55d10a3066c142484d9dee1abc77d484b8c5e08545af800b046a15ac85483910e56455418a480fa44618bc3168845042a2d7c00582350ad616c4854872b0d761c9c4c18c39101e0d244a94847842a2d7c2a3832b0e5e1092422c2e310a5210e6d482a31f35210683c868f107f32f41518cc4906736a41448ee69047150c2a285bb26b9204e35281650902130a407cf8d1f220fe47cb42e585ca1f523ebc67b0e621c023afc1fd05a910862cc887085bf066c0bd42d5888a4264244428584ee05b600582110ebd0096012828502da0b7c04582d50fae0a8473c8ca508411f5e012828502da0b7c04582d5194a33f23adc2330afe111c0bd4151870a0314110847d043e0af4045800b016605442bf858f02f6072c60787d708823b4c87d47398022164216ac16d05aa009439c82a110451ce675283c71d250b560b680251cfe0a84751416d850a0b540b69229090a4afc234875a890b451c242416d850a0b5439c816d006203ac6528cb1010e2fa48bb873e8edf079c0ef81ca82db1ce416a802502da1dbc407917508d1203e142873905aa182c00583850ba61cac5f480af0f7300dc18d476f9e0229b20b6c73908e20a1416a873f0e7200941c280c513124644076816d0be651042b0859714da21ec18c4765899e078a39cc28505aa1d6c39c860b17d2326c8c680e906451ce63ad828505aa1cfc5f48c9b17d200c42c8838501d24644a2087390336043c88485f48eb70094629875b19ea0f34748475b878e0f2467d473b838606f40bd42dd85ba0a6216fc02510be0b7a377c549217214fa31dc37b06f2297a311c37b12d1121606289890ddd05b6076816c88f703141c280a9032e4d6c246848500a610a40aa87d687a30b944cb43238c162fa40188591070a510439c819b021e49341b342db8e4a1c5c0fe84450b9a4e4430086ba853b176c0c44285804a0a7416d885505aa0a141918f0110250c8e012829d05b6215416a82851e020a7c42342db804a21541e88d7105b60f2c66642db804a) (q (ReplayFast.packedGroup 6 0x622181c6a703c50b76a2582c4859f174c21242a3a3ea13a214fc01702cd07f626984e88157024c2ae402583fa0b7401280ab054618d417182cf20f22c2414f803501ce02d42b1827f24aa024c40642cf83fa0b7401280ab04720b3c58442a383fa02ac942429f83fa0b7401280ab053e106c11c8872853f07f416e802501560a8c3688239936e158c86d41fd80160094055829f060608e416e887300160094055829f060648a411c90db0ac207f416484c500810a7e01280ab053e0e1401a8b47228a32dc05a80c5045641943c1856303fa424404982810336164214fc23905ba0094055800b0836010402b8749181e1a9443980390116130a11cc0250156002c11c829f060700d405a81fd0bf20b240089172853f08e491482a105ba009405586d107a2436c2b081fd098a0b2211cc38505ba02ac012800b0472459438a829f006a2d1c8a2804b196e463411590650f06024c261429f84720b7430580250da20c0c01c945284730a7c1508287070a0b7401280ab241a0c0c01a9145196e08e405a822b20ca1e0c6ed90370ac607f4044887517710c0e15082dd004a02ac36883d121b60b3c3a48c0f0ac62bf45dc42dd804a02ac93980072752448416e9247077e0a1c14f830285bb101c3058385004a02ac9398007000a4ea416e8041268e18bc3ae9229058a512c1da85ab0d9e42a23aec75d0e92391c60742dd880e182c1c28025015649cc01d93a92242002c14f875f0fea222c16290952896174c16e879b284220643f847f5880e00940559273007600242cc912110ae0b743fa885f0ba645da3fac0250cc716642fb440781564a1401280ab08424832167c2cf110621f420d83c701d6313a167c28705423c4478183c70796313c0758d1285470a1c15093208513077c0f6878703050916307848902a32e54140414d83c207cc07b40ab82a202ac14482cf10820a24012814d01560b3c0a8820f00d2198c31a824501de039c83c8407054631e48018fdf05aa213a203cb8305aa101a331d0790d1e20fc43342cf851202ac16743018cfe1aea16dc1e50a6a1c2a16ac3b318e61344859817a859f0e1c421428b91b613a2144c025029a098c0558151041e084400583011066207c16a887110960b3c33182db077a0a2c02692f70d8e06040bc92230b520f3c31782890106390c172c72f0bed0a26012898310420c2c17282891dca0c7c42280a1014a257a172cd871b4e0acc18f87f4859f02ac180881f05aa00940a6826310660544108800b00e601a433182db077a0a2c40983cf05ca119463990a901060b3a172c2e510bb390c429c0ff0be9212e5c1828917f9198e0558301103e198a41ec427098e0262331c2d505b6198c1e382891de9207e0558301070e20ca409c4d124660ecc2b58852860300940a68151258a1a3c92385d3001e024c047827d02da0c046568813101b50f4406481382a2488c303937d004a0534131821100160684846871510da16d2407c1f7038d0b3e167880797122aec19d89d486030534039802504c605442e9827d2842491c049816d011e005c00792c504222f143038301004a054492380930ba609f40b68211178a002c42e430181de05ec2fb81670d4215220a6c0ab100e02ac0a88301029a0efa403c8730da30a8414f8806877f21a416a83cb05b50c060558287053e0c04181ccd11b120f2c6c7430182a20536012814d11250b6e6db82891de10b566e182891ded0a2e6dc82891de50536108830304d902ae0a88025041e002c16a83bf05b60c040a681db03ca079c05580890afe1234026827b051505361df82db02a20094107830124460b8c0a683ef103e01da171c71b0e5a18ca0a6c30103020efc16d830105aa262c026814d0517220c43e82e3077a0a2c7f4414d86020b6c4c5804d02a200944a983bf24460b549c3884d25460c2c4c186d1029a3e343578fe08da30d247cc414d877a0532180c2db077e0b54012820f1962106a16dc3bf05aa054401282db01d6204c6278883078e21f216dc3bf05aa0544012820f05b6022420d830104f5106e440887d107a0f2c44742db85aa0b6c07280ed00821b44425817a877f0b5404d8151004a083c92483bf101e098c05880af108a02240438cad026e07dc28c879702f205ec20d81d900ca2ff46208c4d073e0c54159831f096e2ad2436c3b303021e92407c3bf05aa00941078041015e1b444078481109748cc2d9826c901f009410783bf05aa05449a380af001e2dac05892230c5e18b4108800b03ba06fc407808304da212c85488472825203e1df82d502a24d1c05881f7037e009410780af0112003c02082e710aa13a4a1f880f04d921560e1886c877f0b54012820f0422002c1df80eb01ca03b402086d110aa05ec24080b30afe015c136486d89d229ac2754855a46613442b5848b10a711942f946d183b22d6c1e58c74877f0b54012821100160b6c38983bf0da2217465d8c7310731744a2143bf85aa1c4c16d8069004a0844a2483bf088a1c4c1ce92ff18e51c4e7eb93a11ff20ef47f242e39dee3bc41de8ef285b74d1c16ac151004a083c108800b05aa488c16d855f10aa0b8c5ca85ad0e2632c492742db804a0b540a8820f249202c4057808905b60b8e17182cf06da25ea16dc87b22d642a216ac2d520160b6a180c19701650b6e18082a1050e054401282db1026) (ReplayFast.packedGroup 6 0xd405a85630ff61644413c0eb1047209c01292c121f11646049828104fe066c30585908ff70b8c1f7930d02f516060758802890f119478088f485470db41bd8a48823b047415182d5804a4da2151c2d50546047403480731f62009447189cb116e18dc38d80390ff50b56151811d0c6a238c2cc85f710720474079863511c623b208ec465023a03ac01288f7250d047616a82a308ca22e447c811d1dfa09b41018c73010642a208ec025250e0a8c45c82d511f216643168203004a01a40378263010604742fb85d30b9e1744243857f033a150c2c0448780de20f424381331925121e0128823090e1606022858091f31cd410188270c6617ec8b285d7133627f40cf816c91e707645a983cb186523aea2085d32492022c2fb944f08f6451a404c22711d50b5616a88f911e51cfe04592bb0e7e202247cc46511ef3bf413648f584fa09ec2b58b3291e70b5446a47ad804a2fdc14a8c3685ab0a8c23288b9004a01cc034826301d61eb445b8c732156315c2d788db05aa18bc8548549289623cc14988f51db123ce0128b7f1b2623cc3fa48f5804a0a4c76a8bf711ae22242088edc85ab0a8c23287ad04c6451c07380ef01d601bc03488b905c60b5441347ad8546098c0758073004a0b0427484eb11b61eb446b89a7014a23c66d08d97077a3662477c0251b420aac7c248b9804a23bc79f8c1f00163ccc4788f3511ea390c45c82ea91e300941de8f3e91df009447882a3004a11947998f3f11de3d04316862f077a3cd447a8efd0b32009460f807300d203ac6398c570fea3c7c2d790a911b623ce366888911ae316460a48ef9e6623cc79a88ef11eb0f2c68b48ef9dfa3ccc07580e718ae3c7c46d88ee91e70ef479948ef9b2a46d420988d685470a8c0129369054609a4012846511b1239e1e58f3291ab009494348179e72345c1e48f3287bf3cfc79a83c51a2d0a8e00582a307be205c075812b0b9a181c9a6857d28110f7e40182a300d2002c13383df0256419c56e934d11aa504c2cb864b00010f7e151826710060b6c2e988ab0e6a01bc034800b01de039c39588e727fa1aec10f869507bd20ee7338e5f077a39723fdd0a911da163e07180e91826510c968858f23111f764768634874323bc79c42a38ff60a8c31a80e301d201bc034800b004a099c10a8b5f06460e8430d91890fb90e868c6821516be18d462583a086470c8c41d48f19e723cfc477c3c71e6523860128bf7051a2f0a3fdc2a305b61fec0128267043e1a3c3eed44311c10e3e01287dc85b7009416d838f054a0a4c724438f804a0e3a476c025215231cc4e547fb8546312c3fd48e98ca60c4a3fdc2a31812002c3fd9147044623a4a2191d717220d9c17e842691d331cc46fc02513951fee151880300d2099c47187fa91574b1446f47ad81de03ac005853124b90b6e01287ac854703ac401862f0c5a039c077806f00d201cc0058267042a2d7c16d918d1312088c10f872b054617dc2b2831b06260f7c083835d0dfd22160128f1f1b260a9472c43df86360f7c18942a38c5e18b400585ed04260a8a16dc0eb1006099c10a8b5f08ca3bf4317862d00d201cc00588e9044e23ac476872f03c617dc16d84eb115613a493290ea85b7099c10a8b5f01ce03bc039800b05b62212476c07310f123ae2f585ed04262252474c21516be009411a882b0ac216c485486cf0d9a22248ef8c59182a235c5b94803804a200c72d8d9505523d02473c7351822099c45a86b70e5e1caa472c0252605238e399811f0c6d068639985ed0341238677e89ca91bf00945fb922516fd0fc61fb840907e2366a46ec203041e147214bced5052e3cba151c2a308e90e8611a83a11055236677e928691af416c97148c981d22322469c4cf0871234635191b0919f173c36d48418c8a2102466c1e103de060a465c093050123260718107084d231e0468440918b05dc45348c382761472460c72f0be5099615e8264909f1a9429741eb8702078c0f5884e85bf055416f475f81c603a401884ef014e1d7a45fc7330d3a078a2c7c0a72836163a455c38100de01cc31b80ef01ce1194274941b115614d404c817b18b207f485c48bd9c2e3f046d78fb90ea63f0a45dc3f11bc122e639a867d0cde19ec17285ac8be31cbc2f848b5a2ba1aec34d82349167044424a48b1814e163a456d2c7097d22ae29a842902f522a636c92b2914f1204059429f801e0a7a10bc2170e5d1a762d583b70d3a11d2452d2dd0f8e303a451c64d220d22860f081f301e1227600183b69137014c1164899872218c244bc0ed01ca05ea3c3c1df0f0e423a44ac6a303c50b161c282c52122013c4384893809e08ca39cc00f0e7121b64368cdb07963762447c0030765222e054875a910b42c40bd48838d3603fa440c7310ab521f61588191070a078c16486a30b6208ca43cc6a509d121d657e84e890e70cec5424871872208ca436cdc91ba20f1466c4869897e120c0104867894e1c8242bc72109562a0a427c6d308491ce60028738909747d43508424817f075405f4845830a13aa421c99d067a261a420c64d097d20fe36b8424906700e4658482189c61cc4745481f8222441a409cb9f03c52036607847117a11fd62d583b48d471a8c34f84248ebf05540bd475d8b761b460ce850a8bb30a042b98306883717640f1440780de02ca1dfc6e90b9e)))) (q (q (ReplayFast.packedGroup 6 0x113a156c0250559090e45882428da71b4c37340c981921de2329c3850f050d7e329835e925300948724161842a0582251c4a32579202e2ff880a82eb003c0ba491b81023f1a261d38909850fde25892ca87e30fc41fb8f6107fa367248ac30506cd0aa672e8f510552365a39ec0070e7922863e0826690cf0d144504417882e460c2a943f386ae40fc6f383fd203d0d5e1f98356881b12744339028881310246d191871b3910262048f4908263dca204c40d08123d42487caa3069226f2128c2511f8915d69c4857492072814476c33b160923ae83f8aa291b30fec7dd420d841a05ea45dc11302f522c65af824704822d4a121cb5f1836090c5ab4405880a26f2450c33913b521f61a2833913bd21ce00584c690af49bc66f484b9f8a3b04793482d9e4e3c842048d9286df0dbc416483990e6270a1b7c37d06de2a3a416cfcb14451b9e17f83648c0322b418c428381260a0a2fdca8310ae45043904525a4ae1492293caef0a85149664585250a4e295a23ac6e70aa50d5e1ab90f311750e562f6873308ea084c8fa42e398220f0c608873305c64a742fd8865072a1802404c0ef01ce05ea3fbc733042a2d7c10288088fbb212c0f1476980a608c239fc0a701520082259c4e909d612cc5c044fb89f614fa0b1c16311611ce692a81f50d9e15722c8c34523090c0634d83008b1f04cc0a080208afb15f469e82471d8d15f612f82491a0504ee25584a31fb104be09d812f0041124e08884928a97066c27844ff8de217da243c797012a13c2232c3811251106627f853e878715f434b80fe87231814303882c845f0854117816196be0e4208ec5ab11390206012811d02c202041019121275249cc2cc9393000a001c01d93ad1142274c232862f0b220f0c94388bf11b213249b286f5097e21121e1c025215224521abd01f21e6373a040c3c30832058404085ed0bd61ccc1ab800b023a121c31680ed01ca152c8c68bb911d61b3c002887c8a9700949249373004a152c1468ed9079634222a5ce5d079633ba243c41905a90f0e1e1841981020d5c0758733004a0e8631b83238c121f0a16fc03121a60b7c010408186ae0094191808107421cfc943408186ae0584191800b004a239c47083a108ca18bc31680ed01ca42a45889287123602041da9233099e1064929848d0e5e152c2dd86da87430b54191c323074223841ab816101d600c401290a911da272c026858e87430d5c191802526e603ac1d0432386ae03ac074816124920c8c8a34357804a0d5c943873902c20d5c079862f272622ac16d800b1e02121c92385490d9e003c34e473982c20d5c079846505b6009485492871e02243c1da43c3804a239a1abc35702c217b439982db0ba622ac08e88390c5a039c1e1804b0e721b3c43e87f68e73240c2ae43c385b6058445583570e6620e407385d3023a451c1e1435782c20b6c2e988ab001604741ab862f0c5a03bc07385f72152165c3ee8903228e1ce4140911312521da403684e927fa156a3eecbd907850d5e60482db10721cd462581611156047485487dd28aa031ca2181fb120643ec9c58356907305842e9811d22e220e4923492b877a3cd2494c07b0f9a20c23a9c00b039a073c019857e888f12743a9409983ca026422349278afe1c62492c5130a562872491c36d06f20d244d4492186da0de451f491b82c222741db83b124a6510c0cc92da921b165c344435f86be044c183454b80aa152c929848d12351bae37592da88171b6448643378706111c010817b02260cda106c19d27ed000639a944d041a0002202c33b14fd0fce20583f3080a372a48fc107028d24766e6828f1dfd246e0cc90ea80570fbc01549178f4a227248ac3b5250d105652d841492273c2c1478e9e8a47244c50a85231431244e293898e922305bc941490f801e491a350c6a10b692436285850d095e441a1abc161023a0d5c8899147248d242e0128d97209639720b0c1610c69242600586010e01241e510833d14210f266958907079a0f247d4459184061642483cd27078e34ba031c06309d124162b0856d0d110f0e481827e8783356c1e0903b079a35521e0c3c10786357a481c0931062495245cc025117124062ed827c85470de415148498bb6078a41ccbd9109249520b0c1611072080c47fc7350bf64a7431986bb0c0a1ba242cc00310b205ea330d3fd1d16198247ec02516fe30dc1548bc291c72df4a1a80b491b30ec41d9856119411da61c181650d4a05ec1b081e28eb70e0c0b287690f8d1606542833d156108e64dd878d15310586232811d0b0220e411c918d0eb603b4471929d21b6158401281610612423c46c828a91c708e408e88390eb6436c2b080ed00720b8c2c088e291f73d4447ccf8511ef0f2c69148e79e7e239c68b48e3804a238c3f892872466239682e88a691c70094461ced51e5e0a5478f475b904608e617188390406047446190db007203b4072808b047215842b18281016645948a3819720d21d6a461c8c30b024a7423289d3004a236419a48c38b02274c41c8203118646cc04780c30b21230e08e80250fe220f66c98f2f05563c7a41cc839107922e64728f50916f0094560483d804a418a41cc8030e7e160446a473f8116081c07280ed08ca3c0439f827f000a15ac1da47fb9cb23cbc1538f1e8b2307ec46191368b03047407380ef0b02) (ReplayFast.packedGroup 6 0x199a4c4d2c70db2425a3a3c6a3235503f609b8668811f023c3a3405b8d02072a00dc01b00b603f24a8c98912a127f619d8b0284a7094c67282471bf927d639a89ef810226e666e8632824300944dc873513de1a6c46d812093e3002c1e149ef937209b4727800b0106239c1bd883892e71a5c4b949e3885e05ea4f0c3ad09c5276e8468411019e0eda4eac37b22d1270657d833b13f51ee641987b91961176e1ae85da937f02b414a83d092f325e450a809d12dd1b7e7a18f410dbe3cf2474c8e9130d26ee26c8841245d26e64d4826d09d2236c3f849b59b420f2c66948c7810e231a4d8c0a111ad26be6c98ed505263c7a4d4c0251c9d21265ef88491771269604e89a680373ea400d8d26933b117c4aa4931a32e24c41a48a8c81330cc419786a303da174404c4997846e448411e498f812205ea322c5470c8a0c52139ca0f04e6284a46cd24f185a49121ffc315021e15321fcc3f907fe103c46c43f99f563f341fc8fbe8d0312e425b831a8ce319c4340842487ff3e9c1ff8fa0921f410c4874989868a0d1c4ad498786264bec18d49638c1617e2499c03b24e51136891844d21f520e649988388db71b6c05280a112c51b6e526809d1329176e2ed86da93070de4979497f838a02c24bec14306350ec677e83b0907b009441e497b810211a24b6c96d12e9122e34a91228763236c1d8848b0b5e0cd24bcc0a5014225724b5c61512d525a61db800f12d125ce34c83b692e30204058496b81a20b2a4b4c08125d20eda4a8c951069225d2125c24b199e097c1238d8092bf0dec1b689ee9293078c2d586a6928f25244fb424b9b6633541258d7c8cd7079c1654665821e0c1a0d2c35b0349156633585590cc91ec63d887fd128d253601d80b4929317944fd4947804a179431547e38bfe1f8a459c0c517b11fee01287fa8f9733b463f441189ea10e2200c36506ce09d43e543f38a8622cc25f435786ae0fcc208840092771bdc3788894882310446ee492d86822c3a0eec1e503b9004e03e801321a6013407588de9183067428648bb8706043c91a47d98042043e08788ba8e4302042fa46b5918217d22fdc081128217d2254c6850635112e9069095161110362fd87210952103220dc6f102c2112a0a5c7290e361aea011d0750296008c1fc8dac87cf106c1f345d59c0e1264705459da6aa2a5c2de8a9887f70fec6cb86b51e990fee1fd840f0822368a1fdcf810826367a02ec3fb00b9140e250870e885b1cc435d441b8baa106a014c45d1541009e013802d00523582200cdcd0802404a126c25b049a3a82201cc5725a218441ce43eb8ab621c2128c2511ce506d65e2844e80f70e0c34d872e80c7251c3474023a0ea36aa009c025004601f403d83fb00ba004c01a8cb7036a1a3c411401380f6008c1fd805d0806018c2ce80130bba41ea009d2550fb201f49e2801307d60fb42bd842d12764ab449686b90cfe42e4271850312962e04955493ba88e24ea496c04b22060c6a386c70d23b901ee9d4807a90bb1cc4428407b925a018c03d807d0806039c92a85f5023e1cc492f8af50d9a03fc4d78b9e80f7018c496885c80c7100c011892d129225341fd89f900ba00d403d804d24aa018a4a6d3a91293100c011894d07f627e402e92550fb224b4031c7f100c625243f8494d925a01f420180e724aa17d408f894d24be2bd49a587f10581253620192550046013453a807b182a00cc9e4406389d6018ca3949498706119c274934b0e6e10b4352841b07d91f6621592e118e5100e92a807d004624b420483f1177e17443ec840327f2047c5f5934c8807008c1f88409125a013403d8035080520b639887028fb3008c416807d07e21024009892d0fb216642014895870622523ecc3f10ba21f645f987f1126a1a8c22c89411b3a49a47b74933868a0ce44f244038806025c16d44038bea0fc45df8af5126625248eb82f726110fee1fd91f71b450fee1fd8402929325c49254941823e1c9a201c4031b2d1ce629d81ce831f25247a78f871c1e063c78e4023804a253439c8941006a01ec65b802292b30d6c6408306929745d487d87088e731ce44a549538d36130a4a7ca8706e22a6a4a6c0250e72095c4a5c2c1009a01ec01a8172926b252c49a89be92970d1ca0c494984923aa47578dfb031e3aea4a3d24b0c710a0e0cb8282928b38242548f749287013421849418e72200a49fc035100524f67a18e0509563cca49dc68f20f524c64dc83711385101643e840492573cfc4958f32910b2a241b88aa480470124011886790ce29f23a8c99508c62c8239cd3a9110a01f400992551262220c39880ff0e721a5c3a882da90172b345908af7101627ca39cc07d0e720b1a3a8c5d3248e1ba49a694468b831d4453285c1143d24e62b68494926f122416440279b2e009c7034885a752221249ac3491559221612b88849267491c16d48c18b2e1bdc4604931925a17d2497c16108490b1e956804b2556031416344479e52364c7928f2b088e380a2f7c5730bdd24b6040807c87fb3d4c7b583fd1b4907760ee81c688430204210461f8016187a301c00b0c0505d604381748b53002c2d4412d83ee04b2458c02526211e0e01290b68ef30094845435788860d5a1a0c0250681145e29585168c8312d4320418f8956063a2fcd2a50bf1153e352854e8dcf00948a5444f8016)) (q (ReplayFast.packedGroup 6 0x4a144e54653810246cc039806d02fe194c939831b0b2e1a148f882da8ca746cc039817902fe002c0fd8653070613cc4018763062a069441146538102137c8d9807300da002c033846502f205fc26d81fb058e2b5c4018763016a0c542b08565060e4b44945810e86070c0c18d83150b32194a181c5970d0a0c0a456c8ad06292a1e19783330b6245ba542c27d0ad648ca4ebcc0f059625ac4eb48e383f61e5e04088e301e506961c18797021e0692509c37b06f229a20d2c09303491b5694b90fb05021b54282457d8bea4c042be48e392ca03c2329c5f507b62f14509425d8bfe09722a5c17b021e238a163c0732556444c16386530ad6232a0cfc19f0a950c0e9c88c6906052a0e0f681190cbd2a0679e8f81052a3b7253fc36d06f62a3a53ec05d162529ee68482951a2d29e67b38e6694ef02c40e1881c91c3238460f4a75843e48a2539c5d11829126625284991ef9247648e8e8e8327064c25f49599c4239e2475c8eb088109464ac8746849b29cc126825094e73dc473182551e4d28363929090817f02fc5064a7182c208d2536cf991f1a0f1c7c94a6b8a5214ac5114937842a2d7c317862d126e1bfa4acc84711a10ff677086af07f924de113884691fb3ddc24f8f828a2314442898529166d0aa601282a88b2717ac2c94245840e09121cbc349072d236631c88d891c7024c4ac48ab801624da1a9c00b06a516ee30885ba8baf22ac47e42bf8bae0afa085c20902150b3e10382ce911707e444542df87020b7a34ec7150d3921560fb88548e570814395447b814e11ea360c6c12861186e1c1861a8cc3052c3304001800218d2243c1fb090d21ee21588e28b2708142c94245848a266a142c28510f5211e104884692131cc448441a1834218d2041c00b010504261c08108860717bc91d87370605100617f840094cb1fe42ac4a639de20a3c6db48a3914615948854a6186f2269a52fc0251e7236741498eda94870db45214a5b804a26ba0d7c1ab035e06b46b14a5985920b740f3910894a3269c01280d6949b31a42f7861e949315fc0e641938396064c0cc84948357384c7cb81ab1b5128fe68c8aea9477174c8f291de931f2dac058916b060d0a7e4c7829f15e928a6553868e857f0afc5ec498f8452263c57a4a25843e236a1ccc3991e7128762898a0884871c541214a13a1fe0c1a03fc72700fd284651b833d14b920ae0ac85578d46155a04fc955013e269a134c82b04d1282e846843b0c220eda116c7490e1208b24a2c9451edd27c632f84f52119146e28d8b2a914731bc0cc88a2936b002499345af8b5e482a4cbc4d109d1223e2d592d090332f3c44743b3936a365a09ad2dd01a345d440c40cd826a033406883b29053113c414899693c7347c7bf481990323bf42b0931c896b12d496549bf81ca497a4cbc3a70585249e0a0892689373d2c7a9849b1e992606914944708d525b68ba8bb50e111276938849d262507c61038223057a07c24a4c9410df6090a483cab10f1a270a18cc49106ca0c62475c0cf0469228e8858c6f0ada1f3a40cd1751dfa113c75a82c286c70d8c20647b983ce077c0e346d3874e4242116c82f045a2a0402784408cbf032c32f466b809e10fa06fc71701bd194608786fe86431c54190464d9a0231622ddc3ad0d41140628089e2837707040dd817a8afb084c381444b99960e321b2c64d2215094e38a825286c730b484b836506c61944996436f8332141a1b4c00b0da60d8c244866a85cb00149f842538e3a1c943ee42438e3a1c9439487dc845317449fb420d8ba210bc106412184520482096c2f70d5a1c741b2412182b204b488740d3842a2d7c0e181bd00a6070c0de80d2821317ac40c405b8212016c2dd89f10242090c040800b072209b416e8b0911ce0dbc82e81ed08950426090805b0b7627c41218253026e0424012857c821309ac18487c10ba60422129c5bb00b61cd4090800b223e094c35d93fd06361a5c1b485990ba6216a129c05b070216ec4f887350b2e0b92125c00b072204aa121c23d046e04842dd8997126619a402d812109ba08dc121808100160e4439a84df047a16ec93980091146265c12589330f72094c36d47b980b6090c39a823d0b7616644f882e58d6e0b922ddc9f500b51436004801722be02d20eac5bb0a19016e02d81d5024204dc88e86690f7217b447593c88f73157c02dc12103aa04dc09081d50f36443c225805b2239112e04090a9246609b4225928680b704840ea81f7232a19a40ea812103ee447c8878081096e016c3dc826d21b6158491989bf008123ae13690da86eb517454943398672241a16ac37511d50756040800b024207544b685ed0bd61d1c4b8894905aa11a413692291612393c94384f7085630524a4c081001604840ea896d0bda17ac3a3873312e21bf437a82d50c5a11a413692291612393c94388e709ee10ac77083fd0d5e291c1c0854923ca1f744a4496d8abe075235ec73313711606007855c88174a748d542178346501c17e840a83ab0b54136808103aa11a4317922916124a1c10b857d8532239a10bd0a9047a090c2cc92730bee001410b41d5824226a41368971253a46ac012857d03a90dfe22f896e86730d1c19c8a3a83ab0204483896d0b020dfc04e845f03a915f6683824b055615f20eac90712da1af40ea89809293193c4a44a0782b6) (q (ReplayFast.packedGroup 6 0xe42cc864317d217d4323c081015d190e30593908c5300e42cc948716d626143694627a15216b215bc12d284209c410a82b687af087c1eb83ab0f0e01c41d345578bd617b42ab45e5870a1ccc0f185490426088c323444b8692112a2edc01301e516ee014801301ed0f66014801285b30b648b683d88b3b2acc19d89c88b17009402e4583804a27e21cdc39b09c515de0128f26880f00a420380128ae3003c0038079802600a403c456f806645fa2b4c0cd0e11151e4bd846680ab134402a44f3a5ba19ac11a43238c6e32ec19144f18012004403c44ef982a2c4c1e844c789921a82249c2cf05b5121e384844103ce077c0f68de3113111960f38a82872b16ec1ca441581420eca1cfc0c30c850e6e0629447073622aa0e6c8f71ea106ce60a892111cd05060fc81cd026605040d9416788ba294a02ac05502cd0dde59d92b48607005c17e855c858f2d0c59885e516590876014808124b600a4040894684372484522821b08b24c6a10dc37906da29020fdc081147107ce266881e83df1b8c3728f8883773e043708f82834b151c2ed81e2833f162c2c18f8680db169410e406789d600a6014813700ce07a4014880f01362f7c0368025183e067c0758c2b03b220949d483c70229067e033802511e501b603381ef0435019e014819f00ce002c3af4067805204dc0cf806d00ce00a40fd85a8833f00a40d28137033d069601481fb034a02a405380e511aa04dc2b7911f0ae2245a0d9c87303750696014808112ca316a0cfc79b22c502ae40180ab05b5063e2d583b68307158486d414d90963b3c7b882491d6504c618f82f2822b3b7c14a8f8480e7031c277402980520534039817909ba07ec0f981e7103200940c189ca80e705340c181fb01ea00a401284dd00da2332014c14d030605e409884e1005201cc03681fb040a045406284c7281e4aac6a48a86822b01cc956820500ce13cc08a82330e9215b42d882c709ad045603992ad040a04c40fd87c702ee043c2438628805305340398183022a1d8c0988303004a1384040817f00524d9c6ba4029804a0b540148b391e590456040814d00e608ec0988303004a060c08a8c2b1836117448c4115829a00940c18115018a031c07189cb098a15ac5ec82da822b002c0a6883102f20204039823b030607ec07a848102620c0c012817f09e204540148f790dce1702014c0290365060e0a6817f00e601b4033813103f6110c073819f04061d8c05a84650ac215940c184dd02964b4440f81a5004a35d41cf818f05810696039806d016a429c2b08203228a46a43609190831f50c4332818e83070534039806d033e02d42b0820301ce05e409881fb09c20ddc95691452352060c27987c7034a45d21bbc131060604c40a684e1004a01cc036819f016a159407382030ec6110c0bf8179036635d4264928b058f04c40fd84f3092506ce01282d52309067e0a681b301d605e42eb880906ee08140cf82c70d820b6a1bbc14d01d6175c0d9808104760ddc10385770ad251821bbc1791012009426e80e7088605fc039813103f6067c279839f0a8210541bb44ef8102119a1cfc3411511060e40480e70262060a0d9c14d02f203ac2eb8809004a04c427080e703f606cc102819f09e60b1c2a084150f8e367c73281a5051e3b720d9c131029a03ac0bc85d7101200940738073010208ec18181b30a8210547bf8f4d09de0e7c2ce41b380e604c427981a310fd060e1028efd033e13cc163817790d61f1a0a6c1fb11c605dc07b814d13a225b20bbc81111c607ec0d98183040600e45b490db214e052c2b0862702ee2392313c081226e15bc919808d137d060e471881109ba07ec040802511e64a1c06688b9246622743138182917315842b589b70be622e445b83cb116106ce9d888e303f609bc1368039042a2d7c462908f0365231601c88c48367020489b81b3011602342338a8d22ea42124b6c79b006e229a408c0250262238c0fd9195006e05dc47988a686ef38341bb927087a33cec79e8f3310223cda150c041250e0a841e848dd960a0cf459e48bb95ee0cf4591486d840a015c01046318a5a28da2ecd099214e13d2277c2d508ed0d6e10a8b5f211e447c318430391b650c427042e98016084c41640ad815a010216fc093021e0d6c2ec40ad815a0a4c43641398486135a098c30301360b7c0338131027205e400584ef0ebe1cfca12806505d11436066896c86070b7c03381fb026204e403685a885d312bc08c42df8262238c05380a902722a42098c1fb02620c0c1c1815909022374033806d00e6038c07582e90406008416f810f0a1a0ccc5068a8685d304c446e80e300da019c181815903f60e0c24082e9040a2e3401042e980e60c740fd8169117608ec17484f091bb04fc9bf830382620c0c01280eb00da136c466c9cb01d64624201451d94f6348a1f9d06107e640c42c5902e87e7160c2c29032860704fc89b89d10262002c09f9253171a447c466879b09be136c0fd80810606237454f803916d202d428e83150aca022c1838c2d21fe0fca54fc6811222194ca39829891bb0204233913703f609bc46e808b011a45d4546908504d910c621892869523002c2b74a8f81d64b4420185710b892a3604089bf026a09b2329c443004a465a098c65303da002c06180c10262086c89b80c709b6315c07380c50102) (ReplayFast.packedGroup 6 0x4d48ba88ea8093262c3d5804700921cea020c0250102064c09f853d01061ccc2f585ed0646002c37a862d08d2094c198834323be010404f89ae8083225479f8041183e3ccc1de87dd111e3cd204fc00b0dea2254221853d0dfa143c2f08921148e027c80381a1041e09b4035818102f20ff41ea842b041a49d420b43438e66002c44a8083070215248f287dd0b5e0bf4943868109d2083c035818102f2197c2a585e486631bd444a86fd1b2636846cb8d9516fe3a5c1de88890fba291c6cc85af23c90ba6005839484d315ec274413f84d218b417486f10d9e04fc13387f711d104fe17486c90d9e1bc42f680810016084c38e82690c5a17ac19882630b6a01343638433027e22b2198c2e9001617b4109805b0b662352174c6850e661c0a134c5eb0bda09a4399832284d3002c2bd867905d5068610a8b5f09721bd4322892e8327064c2538081016214f40f481e10395064e04080b10a7a17b42f587330326181c19841938342020439980b10a7a0ba45ac87110bda17ac00581cb0ede065c2bf9441006200e48bb819312761bc413441938a7a072c0cb800b084a16840c984c7044e18020d0c08116b202c429e8b6b0e66068433c8dff1375068604080b103ee077c00585eb0bda1ccc29e82e916b213a43ee86f10dd62154220846903410cc60058671103d0ba65ac884083e71f1c42388da83df303c4b5932f13ad06ee57e8c0f0661014e02980b0831b1b7c0f781ba822b0d0c5044053806e02bc00f830f061207140dc81bf026e050c02983f909f212040468087031a213491182e904da44844a687070aca07cc1b7849907a2221408a851d04be215a174c053003e0c3c18481c5037206fc09b814307f213e49118481011a021c42682e90ada4c040f9870706de0e1a174c053001e13ec1878309038a06e409b814307f213e4911808d109a002c01b875d046a1f1c45184e705d217d41c344fb8ac2084411844f9801e016c275873511690fe60dc8137037e007c01b886280a7002c0df801f037215e40bd8133028604dc0e28309061e00dc314870700a611f4010948b0da60234392871f004a184c307934d0a160fe42668c6e87f3195c212821107a22c4c24c890f07f1014e02989a1184617e2247c7410a5228721c3c4990a222a02159cc0f250d0106136813500810a5601480b0803f007c0e28037016602c400b80290972051a00fc09b00ca129c247838517be0acc911871b0e461c0c1c08385187630646178bf7183e1b8c1a8829513222c6400f8ac8856713e45ef809b00ca123c5af872307021c6c1c28703070e306c6318c4d17f630fc37182b306a22b221c3cbdf16be0e041c18387187630645fb8c1f063e0d443718af2870f2f7c5af8515063e13ec159838717f91456620828717f113ee0148383070a2af4294859c89f32f7c6058c2f050e31c2253c0810e5a1c6c31b84a716be0854136871125f1129e396871b0c662d7c10a912100b605fc229448f861e2f7c01288e08917291c60f434396820d0c5834433884a0dae113874686b706b40f5c4a7005a04a487683a282af262c025845282ab221c65589d30281047606285ba801b144c28a4003826e07dc1c081970006151c0068831019632948b0400d800600a4238805b221e055c0018547005211c430481f70702065c26e84df023a1e6c220908f001605541ad8233001a45dc7848735091607aa0aac7350d2e1bbc913411d981e10cc418805a80c70334925400389be0dac0fb8829023a055429f86d90052137400191bd00c6493a0aac1970a7645ac0e393e1057d04761b584df09ba065c1c081f702aa14fc39886cf0239055641484dd032e07dc1c0889d0c2200a426f800300161b648de940503120f8c246815522c210ee01c831a86d707dc9134003832e0e04248935b0006190c24791070db222a48d0856d113a018a001c491070213ec29f84f906d610f415f889d000615ac5ec8a0a857f10e415f843a9053065c1c081f7105220c442c8bd0905307b40cb838103ee00a40e581c714ee00c43cd47d9924e247a104c20925ce025c3ec45e58f9a43fa2b4c0970739113631e8b78849f1bf425b824f162242a42e683bf25dd094e1c285eb0bda002c31685e504a603343179175245214342b4894b0446068c2264825981e492c279481f8cee1c0c2fb45b7a4820d1c2db46778b9e19da3ded0a114ca1ef240cca2d06612046019817f19d120160258787806201e23b2c69b0859100e02684d909be100c03b475f812a20d2372c4710f511b860098e4e88371cc420d885c8d834e1440246a18e2a51ea335c45f1329190e005800900222dac0e4449b8e1225ac30a8765181d126624d849911f9114e133801282c7002c0b19076889f08dc009891086d3261c18982fd06ba114a181c65f0aea1c94516844085bb00a423841b58c2a10f45da9090833716640cd898505b9066e0cd803b006a1664005805b036a0da418a91f10ce6122452c41b58336083c01a805b241a18a401d8599060606d406b81cf28420c2c17f844f23e20d7441687f10b823cb20dac64305fe06d2321c369062a1bf48f843038f36447c9be88aa8337166441485d30336182c2f9419b8b3220a42e992730bf2066c18191090f8118a62cc800b224200e432186292882174c04586cf08020b5c05744018442088c20084248c87))))) (q (q (q (ReplayFast.packedGroup 6 0xc7600f87a48223007c08842ed803e0fba14ec01f0891041e00f810683c7007c0f1417b803e05ea14ac2ed08c6465a122c1972819022e00f808b048a09b49a2829d04ff081c13f82230dd109160458207120a02145dc827f04de0844107816d06c210041364003811600a4058829500061ae435b867d048a212214ac01f0052022c05780310e22081c05884ad03ee423c482883304de08cc02d911f0f361e9423886b283171a6c8a6818b0e6a0a5418586ba852b0a5418d867d0cf6062c39a8c650016189c8a6818b28620a5418d87350016319433e8461108e16b214ac69b03161cd48a6830d0d75062e00f869b01fe50c40c5804b052a00a400587870e7a2d1c1b7867d0d7217c4401418b872e50c434d86ad0316137460780ff05460f7a14ac0290d362f6c8a6831d061609bc03881b502b20c341e0829520d611c41c743c1803e07dc2408240863b453434d8bdb046e0e5ca1884df0d5a056418e86a911061374607849107820a8c09b818b15ca0c6a1e0c02902d23c7c7a18f3f1e6a3cec1a685850e8a20541e2844d1a2e4bdc0f043978052483477792228707098c0cd43819e8236542098f3286ab12248c8415f82be28e2198c01f077e0baa15fc0810c2a351413342a78ce61a0c212425f803e07dc3ff425b803e002c1a580e301d2109c087831483d704040f54259a2460cc4347423b8476092612c9229047a00d411b8013005213c44b1824884b3007c11b823d0026060401a80b50ac605e40d49273005220744114249846e08f4009802908de41ac0a64247803e2072120c1f70b5108f611e824104b6215a120c247047a34141208856848f08f412c8856847b08f442b825f048e3ae211eccff1a42092442b41e9a4961a3c15f41e1804a38120ecc67f12f906ce005869b284246b451782270cfa19bc41f41a9803e06ca0c1c18306920cf44ef418393fa280a0a5c0e30296060c01281a88307038c06384c504da060a0d4c0e50eb1052e0a588b30ad6031434780250186038c07280c103be06a40ec8e631cd23984733861d07ea0784137811c83c3038c040886083b3052c459856b01c6031c07284c507820a9c24241a9846e2edc11e414b81c603941aa88b7079a22c2032c39713ba27fa00fcb5f070207840f4838303b213d40128c1b029601945bf8c19003e2f7c18f8ba517ee139c61d8c1f06a21eb41bc837b14662bcc37e81ca8297144404d802518362d7c1c081e103d20e0c28a814b061630640e38c1f03520c7c1b68a328297009404d8c1b09ea0e040f081e91876052c35781c7091514560128c1b09ea2d7c1c0838306120c3c60c8c3b0296307c18f86af06da2bc2288c09b0bad06a60d48ba48a1701ac038802089f3013497b44f5804a30ca273c4ab0c7d00762648ca28023007400881330391134e01c927c827704ec71341a98352307a20bc4170845131e2b68c65046511f631e876088f714f429d909688cf119c2a2854109d61cc43124467896e4b3437c86f310250d2e00f88c8823b04748b741b5869606d2210c02513a9107600585e4880f107441543ff8d3e3b120bac01f02e90e7e00f847c873732c403fc08100fd0e16498918486d30ffc18d4305840a222a15ec4f513b50a0e394869c84d3002c52442179992085a0f8c531195506d634d852e8367023c13f41af801607dc524415f8102264a03fc025005217d40af801300fe06bc10f81b300d201bc0d784c707b60da203fc07f036a06ba0d9c0290026098c16b415f835e057c210826e82bf01fc2fa815f03e206bc655828303662f1210dc4cf019906ce15e8385250e2df406687490d4a33e439381b283e306bc914891b02bf01fc2fa81af050603b4075839f2602057c0dad2290a8d057e31480eb04de510436780ed018a00a415e823311021d6c274407f850601fc045840726d101fe0d782830bc201fc13a91d703f6086c79c407f81e606bc1e88c090bea03141c284c702be15840f88615249629d49148825036a4b4c267807e83e30a6c4e5415f87a2081c07984270aba01a40378add181203141c280290ba609a4233829b112207c4273830502be0e6a233c6cf0662245430f426b9cc61c3c7a441af8bea2f142cc8561005206bc2e9827f23be003c51d82f7046a114a0d7d1df0d9e119c263882d08f6119c2e9827f001e1a3c9248029178a4c042cc823501e6110c1359285182a08f411c41ab835e06ac6d881a91c3511ee2e9827f012633e48ef4269848609a2233c28323be1a3c51d846708f61244a48447b898e12e45e285990635119e96285d317b21a3c9248bc50b3217ec08f84cf0882119c51c838e850700a42e9820703f217d4962847b24920a0c13f91df17b2324c0bd8007001e4d6c87e84b90bf60bdc26987d888f713e406285f503f2131c2e9820724b2037ca20847b059113e601485f5258a14f45cf894089cf031445544c78b2e2f12253c2571106219a234c4f50739105e20b8959078e0ff2219c45d0fa9105e20b8e21051a0a941e38d8e882f4e8c1e38a6287fb35e472a829327450fe60e7863a87ab244c6f343d18052176a1cac3951d42161c74743958b121654810438788be037695780dc86df0c6c097923686871b1c1364331a45216cc92543238856151a106c04b00f10686025826300f1064e01882e6827f0094708409fa1522c442fb82cf0ba2) (ReplayFast.packedGroup 6 0xf6c2d7852f2241042e22180290ce619ec342866d01ee24b401582b107de052c085890f2309052e2d78183284e3cac2898b148217089413640f7893a175493840c380e603040dc851103f203d407281630286030a07ac0c100e614f4054800b014e03942b18429018700a4271407383f21e5c06180730a7a03d437d86fd054103d60148877227501ce07a8c5b00e6030207ac1f90052004c0348752818707e40148797002601bc03485a88183030c6048c9303f2030c07a80c1018a0f44079806f18120bb456e838b02164d6c1f78a5e818703dc061838901020e341da85b32602052a1c6c0f701c62f4207bc1f90b7603dc03480a70152002c14e8531069600a4a12853d09c50e260fc8388871707e41c581fb0713031c2dd80f700d2031c05380a903f2002c1a58531053a5094505853b21960e242b592d0871703d406381fa86d31154335436784c6398a0b7c5f5173e05bc2754355882617da15fc24b0c5a0afc2cb81890b9e13fa19bc8c70a8d0afe040824b0e2218b419b82bf27fa1cd413783eb00b50cde39a80390102002c31491210d7602c49fe869b0e2202bc538857f010e09b427a8342803b12c400e4305811202ba17ac02926c90b0607582bf994a022604380890b550abe01b82e6854305fc422429b806a0682048c0910b4d09fe5c08486847b17b414d871d0de21b3c11e825312020bac13f429b8bda17ac304800b03c614742bd84e084ff45ac2f680810dea1bc411e827f0e222dac02983150a3224dc1a1427fa5ae073a11ec9332752436c334884482df1504216411d83f200a411b801304fe029c0b7912121b608f42b0811d01ca0c1402b82a082df08dc014801302dd09fe11b80290026055213cc3b7086e0c7213ac179072e3292134c6af0eda4baa123c031048d0996005807100d6097a064c025019103ee012865c811700948c2402b805600a4040802501162a844de80fb154a09941bc836d14322a24367916b152601fc22c87d70f1a2a8a132c081154200941c587b30fde2a4c22c855481f7020455085d7125103261bd9196811702040128029011628041a2918508aa2c82045c029011621f4821834508ba16fc0648a050f6224a2064c69b157e0d044f4408b804a4f6a015c191055e00ac01280c90116393a064c08b1e3e01a41bd836d01920b5ca43826300fe1fea064c0c50c762c5c0fc82c1091a0a6c54e8c0f075a48ca045c02901160d4c0c1837b0cf6240a045c0c9011603ec7ae408b86a600a40c1866f0cfa19ec04583548193194c07d80c50052020487382bf03060324337867d0cf6029c1aa88ab149a09e413f85dd0f5103ee01481f90fca03260c1838b0cf60992015c2af0052064401580c904ea03ec01282f504d2060c5cf912701fe112a17ac2f5245207ec79342f581e6098c79381fb22ea01fc0b940fb83220abc07d8025005609d440b42658f66112c88640fb83220abc13a80c5046e01a403780e904ca48a4a238025153a27ac85181fb0ace0d3c2138eb31eea3c6c7aa80fb05ea1df4602426581d2031401480c900de16b413a826304ca2fa430a82c3804a1f0a132c265084d0afe062821f288e428c392833684f300a44f9833b06a62bda13ac02b0ca509a60148a2509c509960878316819303240fc802b018a0d4c132822106d2029c62d875304c60c4c4c3864f0a96200a132c0c5004a268454e892a819303140cb8265044203242f24265818a0b0c13a94470c1e184c38f819703f20d9c087842702da0992015c02b288e176c309860f0c7609a40cb816d057d09a606282c300fe00944f590fb14f900ae062802901020854111821f04420e340fc85f106d2001c00b8279014e06541348c5b04c600ac4c385650bde164c40145ef8bde200a1b4c1f90b1e0da22f8c2150446087c1c68221018a03240cb85e583f2163c32d8315021e00821c6c3790c76177c3678029135a28dc012833b071a521c3d7807f04ee1e64484927714b9177e1bc8a428bb70314a2382c300fe4e1215fc0c5288e0afc161433780d201bc19b444b88960cec31888ec8897387c50242af804a112c0408adf055e2b32225c37b15c60de4515844b06da2b0c43b86cf00fe493a1f3c1e30d9a0f9a225cae101022b7c2de8029139a176c012844a8bb7020456f84571599175e3d987ef0f4d16d60b08a71084a12242ef4467934a255209fc13f0d5e383a00fc01f08cd16be00f86648b5b007c48f45ab803e20d2174c01f05d1055600f81548093007c02445a7803e1d7a047c01f011d093e00f824e877f007c1df449b803e126a0b1c01f02c5050600f8140831f007c0c74487803e121a16fc01f05bd069600f81a48b43007c53b459d803e1da214fc01f053d0d9600f83648b27007c4a44319803e0c622c4c01f0ca1140600f85008b0b007c5034563803e1cea1b4c01f06d1043e00f810e8abb007c2f8454b803e17ea2a4c01f12810f9e00f83e687d7007c1f54541803e1ad229fc01f1011147600f87dc8057007c0154515803e229a182c01f0609144600f889682fb007c0be44f5803e20c2262c01f117d12b600f87f48917007c4384485803e226a240c01f0b2511be00f872a824f007c0934449803e16aa0c4c01f0311104e00f872e8803007c39343f5803e1c621f7c01f0e150f7e00f86fe879b007c3334397803e12021b0c01f0b4d)) (q (ReplayFast.packedGroup 6 0x28d44d58a150052258405c8a53052a4f3c49087e7284204b43c4821f04e243a451340b9805225841eb8a270172009422f928d232e1f9c4908789056d042601291850f3a059c0408960802f04244d5801714a600940a38a3506764f6a0a3ca550d3604244d58025028e46148cb834512422854a108a2f16ea06cc11386d703ca05b20a3c01702cd042652a818b146a005c529802912c2118c52a84dd149e054c34984710fa21d9c52583a524961dcc51340178212005c525860925462952084c08112c24a343f987b5004a117c8cb892114aa22340848146802f005c040896108a229542aa87f30f6a0b8c0a3c92914ad005e0408961142a009403092ec801f491c0498017000e174c5ec8005001e091c0be8146848f003c2e9827d248e024c25c886e801f09242e9827d0d9e491c049800f000e01fc67c84a914e2091c9394249800a174c13e86cf248e024c00b800f000e1a3c03f9249040e33e45388247004a49cc18d93c90cf61b4406b86ed0672111a123c5d3248e024c5ec85ab04d908f603f919084630f1c1de8f3912863cd2117c735057e27ba110c6bb27fa1a6c11742138b3202043e090a90ba207cc0e5c09f037a016c1a181bf808e11020dec08103960d0a0dcd47d14a106be0408005016106460408176830b398c2818e0882ef00c418241059e563c847978f131e52380c78f840f0b1a04141ad416f9e2e3d2c757878f1e89058e24d846a8297058411841338656099a055c0b901b9022675090211f16415482883e5208101ce25d84e4809f002c23040378562064424440058266022401b86850cf619cc002807303ee04dc18880ab0296013c4c78cb1006246520a5c13703ee47ec7ce876f244e44741cb85af0062130c0258334815704dc0fb8089006e01cc37e8f9d048e4472044c005026607dc09b880f22c202aa002c089006e002c3b1830f16d250ec33d8685061619a4a3e87b9000a001c272935b049e1be437987c709161fc40128bed052d02260448133a6ca00da085c26704de012c5384089806e022437e851881bf44747ce876f04c9022601b8685006e19ec2758519026e0224060c1dd0f7209943344089811200c493d408980e625fc0fb804f006e1c4437986f9001632c4057808d0182166c33985b5011209b2060c073015e0224137403b8a9e139201bc03b0a7a00dc09b810b0df6061401d853d25ae00de06f8037063608449c1807302de037c911803b0a7a0c6c18a847b1aea00dc107850f01821cc437d813300761cc438a80370636083c29e800b17b614bc2758159078104ce09984710f520b9c20441338ea222ec86340c1826621dc03980370076037c0998315110611c40b792230a7a0c6c23d8d750422083c2f090bb178a03042e8916b0f720fc42c4875103ee202a099c133006e0c6c10880df007614f40a587010d96153c20384e482974c040f984e0826701cc0b780df244600ec29e831b062a11ec6ba8037041e04cc85d80c10ba211c483583f1117615da099c07302de037c911803b0a7a0c5423d8d7502961c041ef890106be2dac4078183052d037e01d853d0e660c6c36080df037218da06fc0370d820b8c399844502c5036e0bb84e4807700ec18d87070076036c0b7813300e6037c0e78039062a03043998b6b07bd036e01280da826745ac92481ce81b71c1c01d803700e6002c1908f9d0aae2b94238936880771c1c06f80db037a00dc03981bf026600ec003800f27da0ea40d785f3246e3c22099c43f08720abc837403b801600ec133826f00ae4bda01dc03b0266163c43681cb809a09b20dfc073037a11c206dc143037a01cc0b7922308da41ac30b8037046e002c28c8b9b06423dd47b78f49094a15f41f3859901b609aa0dec03700e61ccc06f86370c6601040cd81b9847a151a0cdc26725be09ba0b7c16f006e01cc005870701be06e41088629033641bc111909104261c0c3998bc4837300dc0b780df0a3201cc005831b0af20b24110858f195a09ba0b7c073037205bc01b41b9837210f41618073285641ac0de831b038a0e3a0dec073006e50ac83581bd042206fc42f8bc5212106fe0128f391ee60aac6ce41bd80722dac3148833074e4e1484841b98a762f048ba83e882df11c42a382530d81058e31683a082971b3c38040f5845e16c411985810589013e84781590062168201bc0370016013c09b81f7101e073c18a86690636498c0ca853d08f600d49d480210d4221dc0269360809f013c0a1882109d5013e01b800b039e077418a87390a7a425c02780f5021721dc27540f58a7a05ba027c0130e66020c360805b09ca17ac2f686f5048604e40f1860b105d00de01b804e81830e6c1ed898e809f013c03980c100a607140998143026e0c4c8aa882d09d503060278073062a0c6c8908707242a4e1441981bd0a76070c23d916b0182162484885af0e6612141668573049235d486586e51525030618d91210e0e01cc0f685a0809f01cc00580c103ce077c0f68037009e16840e5404f810e07142c78321009e15d2060c0c1006f00dc21d40c1801603042bf80c301ea059408581c50a7a0c54272832d01fd042e0b28f9d0286138a07ac56302f61c1c0df8c608187056412f40c18e2201ce04081f9018201cc07580a9014e039407a83b900161cfc061868d284a3e740cc802502161c1c18a83210636) (q (ReplayFast.packedGroup 6 0x11c42cc800500f6002c12885d30162297a09ac2b304d904b62e68406822b0564005855681eb03d437a86fb001e1bf401481150a921a2c08f84a70102001403f85e10fe23a2c34b8135044204b411d84571ca104d606281ef059607d41199253015904b601287f11d16088411d80131ca24a1c1d2813e822b1bec040800f00fe1bf408f813501ea04540a3812d0cc2057c389860d050e272a0a3c00f023e08f409a80f50802045404085f30ba2526472192dd04d904fe3d387e30fd61f6c09f87672372053c4e2413f939e0cec55b40f5823e1004014808101ea21e209ac5990df600a437e86811089045611e81098052020402888d6801f003c37d86f507760f242248c73022a003c084812d0b321a04275802920d615da096c3db2602002c9c085f30802174446982bc822b003c084800b0df61bd42f685eb19760454304851d07760f2426283af25a104560af8f26801f045431685ed00161bec2f58401048606bc2a3810909c214dc286800f14b50456238811f080211c4014810909d613a40fe8537099e006ca4c82290a7d042600586fb0dfa4d3421687651d160f0c08484df0a6e26a472183bb08e25264077829e82132e7c16e83bb1c860f2207bc40923161ea207ac5f50d3615043b240e3884e038c08740e18922236c96340dda6961fc2006c00d152a14a455540dba8da0dd2028c80704ba1f52011c02300a1019603289ec81a72b6424883148177009468a40b789be137488340ab8dee078a03dc00b0ac215ac1b540518356005a01dc8db044e07ca003c007007600947a1800700f600943578f3e800f00ec012807b000e014400280b706a602044af80bb01a602ac1498e9700a604fc0b580db0d5e05dc69040db810205dc69240d99f121abc7c240d3804a477c95d8e9711de0aac3578f8881770204046c19b063501ee05b8001000a01ec012800700a20014000803b016e0d4c040808d04ce09bc1129237131632b44da831704f60cac83d890b14f20f1c21189370c5a18bc0f190eb24c2211429c84be811b009405d80070002014400581e101a613a4108820f000a1a9446d8165109e2b941138397032a023468b81c302d61f3c2478f3c81a70784000800700a202046ca81cf03ba143c27486a515ca345c0b5895b01b2431205dc00100a2050c18493a6816f014405b8d53271902de0cb80510076001c9c69421235a173c113816c81573b7c3578ee280cb0d244ec405180a218d46258007000a019438b860b0c0a1f040854065810200044aa88d7014201446258025000e002c4ce80651b3a1c449f68b6b00421534018826e80a30004012808112aa001c028805904da09bc46b80a1250e0ecc419813480a3110c012808112aa15543f6874d1362038201dc001010202dc4aa803b0c6a354c221805100cb019405d8025000a235c05092110e9a1fb42a9850f0a2614a408a874f2342236403dc07b12bd01460008081088600944aa8007000a235c05083590aaa02ac3f487ed100e1e143a6917501c209c402c826f041609144af82ac8077000405b80250102255401d8007001600142cb90a9162217dc33b88d727ea0b3c05080d322ea2674028862f0826042c10986a680a3020400584111b3a0ea49fd84f300a22dac2a6826681a7001485480810016165c33b8b11000224340a180b712aa001c0328547004a00142288e0901a6091479c895f02d64bb2069c02504de016497640b7816e050c1868001274d02de00380b704de02040ab81cf0002309a05bc001287e13a203dc37b06da0d2458d403b807601ce00586750d0e118201dc0730c0a182c00380010e3e1c5c005800500f6034c9c6803b016e09f4230890d2342166c31a874b05b5034e039860b000e0004222871f0e2e001408581830b364b2c07b40b78016001c0008605000a00ec230890d0b3618d4137894301b501ee187807a80e7182c00380010e3e1c5c039830f097a01ee18693a7021501ce30386050c160004005800500e6109425a8675172a09f42fb871f0c6a208c3a58ba880e7020430286090c16001c38f87170b2e166c133810b271a09f483d8d4d01a500ee2b2867500750006000800b0aca15cc2b6885a800300044fa8005215100064fa80810016000431683310d6e1a6c0398007000a0c6c2cc87c10ba2072c2a340738286001400389f5057e1cd4040800b00e60bac74593fd269a1a5c34a83650336166442882cf249e17445d08ba9004a13ba039c007061e0204133856f04dd001e005800711fe001c39a800b00e60e4405b807b0826173c2e9924f01e902de003800b072201cc39a80b705d63a2c9fe885122ba1a6c2cc889325b203d4012848d0636076418c81c10932101205bc007049611bc039c01300b5001e3f8828b000e004c0408b09105e4a1a003c7f1045601cc05b80dd0ba649cc2cc800702a20b3a06ec7f100e602dc01280811aa64e3487d82571066017205bc0250c1602048489175016e0374084882281bb009404089510026448420a825680e70094305808112a201cc8489175016e095c05080dd12a101ce3f8812d0f8e0c440398312825b04b42e982bb0fe20094115832905ee0bec87d82812882180c047831b04ae070460a412d889e00143f880250c6a354c221938d070904264a8809b01bb16dc06e40b98de61be40f140178212005c19e8349068e) (ReplayFast.packedGroup 6 0x25e4091803a827f1404a2641358102064c2e8873d07da2efc03e8179030205fc09a819918f60bb413c8bef23b21404a2684d6826b0434012808112f204a674b8d92824b11541bf409180160f0c0488bbf0c120ba4514812500821382048c0810122016a092c0250102002c1e1860905d206bc002823b021a138452d89790d0a3a5a091c025085623c208dc5af062902962968016814302840528966822b1c3498c410d821a288408a852b1531045608a8aad021a288419287f30aa104560408975021a288454c845b0a5603ea086c025021a25d40028ab106f60452086c025021a0014558837b2436431208ac6ab153104360408aad08b22a6205ec017017a146c59240018002009408691968003000422e89f6821b04341bd89fa821b00044fb802508ba0014083c01702070de48cb408386f20a52000c08112ae00943ce81030102255c22f8025232e000404189fa80030df40008016820702044ab845f004a46142aa919711ae1fcc3da8875004a279c49082ef000a27ea080c0250e2a1ccc8cb894f230a13dc356823881f32a6c006852d0a12005a01bc0371a8d03de012800501ae005a078c02501ae073c00b40e39536003454a86c308e9034e85482ce817b14cc2908b1e812b11c400e406d88624da2010c65f004201b48464079a7f207ea036c09502f50156221906b1d56264a028c107073e109c0784043a7460ff414682a51b1d00ce012801c805f009479f402d809a06fa00ed3691e4e00bc7048f49003a3dc401a80331e3600b47ba84e703423aca016c02f1c1200cc7a4801d006a3dc4021801300520604016849709424cac7b684f109fa0d82016cf491ee200b40288b470299010e7a4802d046e010c0284033803a00cc1858f7480673d240178e091ee2007401a802d0956014411b820d029900be019817f002601540368f7500d2002c7a480bd0afe00bc2528f6f038a2b740a0402f80f2398c0bf80131e9200bc7b8823700a102f603c8e6302fe004c0368f751e9200bc7b8823710223db424f805080f301b47ba8f7105363acc7938f4913961abc1848f1b063e0bcc9f98f6c80db0c3c00e405582fe00cc03b804d13950076731801d26d205fc00984531822012c4e592370b6648cc02a8d9d051e3b6c03f87de80ab05d41a5401d849a007470440519e92161c02a8e0926d20f2c4e5804d01a63dd4793801d0d5e080c105803500f20d9c75980bd00da3ce4028816909463db432a811709924b1c24a802118ae0f8c10b4051809a01e436381bd01c603dc0288a1305464d349fe840305fa1a442fc868e80a3013436386dd05ae1ef41e9805081ef060c1e9863a81c715fc0fc8c93014e038a069c0551c124da44e5804d1e4e00741058035061601e41b3806d1d6501569b489cb09f205fc02a8f7509760c34187802b08a60ac445289ca80ab05fc009806900663d247938c110d5e272c0698e6306ce0c247598f1b10320c7c1798f6d021a172c674805502ea06540a040d39e4e082c3f084530eea06c43fc847d1ed902f611d8d1d003a3d241de8f55006a013446d8079079e05241a1815d151e2b7200ed369003a398c7a487950eea1fe405e8f750ee21f4c2ca811b25fa4b4c9688f6d0982040c250818508f22e6427681a70a3e2dec7b740bd9ee23c9c7a48e630b2a1abc22692fd1eda4b4c9b6401d9ee23c9c7318f490f2a1dd43fc87770f7e1654016859f003a3dd43578269214212ac2ac86190dba178c6348f72803b398c7a492fd009a16cc133845300f205a40048125003a3db2036cf711e3601b47ba84e71e9101b610a826d04ce010c79c85a51e360c7c08082371e9200b41de8f5500da086415880bd0f260bc41a7839925ca23d205ec02d0eae0de4094406d82021e043bf87570f2204a41b982f08087166c06982631d663c9c11b84971e9212847b6864900861aa425a92ef000a190407b813e80873ce47a4802d1ee2161c78d804302d24b3c4e54043863e04042d2834d0f3e1e8c3d0877b01f21d5c400806d04320bc409185c3008602f42ff818706a21dac3c582b881a7046c9958f271ee2098c7598f1b01a63dbc18f811b1e7206b408a80050d0a28dca1085de822b3ce41318eb31e4e3c6c18f8115026a50841978f9d054504d67938135161a28f428c834913c904d61bd8f38822b1f2433f837b1609034e08d8f75128a18fa055c6f10155011e26784c9097e1a142cb87370ab900ee6e68de9086a0ef47218dd6801f03d40078005016200ec06993c9041e04541c18077008e013409a8467004a23c209ad3c90b321bf407a800b0df60b8c90b8851244617442208150822b03d40078005016200ec37d86fd04da04d41718e8b1019034e07a800f000a02c401d800b0df61bd408a8f0904da034c538813505c603fc20d8bc5043617440b18bd0826b119c01283b2822b48dc069c4b905c900ee07a86fd022a00ec2cc814f1e1100ee069811501ea1bec37e81470b9a174c2e8803b243a488c2b5800b026a32b44da92d1029e083c131830302a311ac4e5414f995a002c229822506dd051e069811501ea002c0a390bb15d9051e3518bdb084a089c1a1413f804a248479c40d3822a001400586fb0dea1bf42f685eb00822254230854f15da0ffc10780d2822b03d437e811504ce09bc112812da5ee0c6a08ac599025a045407a906b0df6)))) (q (q (ReplayFast.packedGroup 6 0x56040808f29321c7c02980ab01d6149c00a8ba881931764274408f8a7e014c2a380ab00ce0f64034806f01d6039c07780292466265c26885b313c2023c25c93fd0b52149a047c4bf07ea1f24184845280a7081c03383d900d201bc07380ef0052020408884270126023c02984cd09d24d349fe94990da21edc26a8938815702ac08f800500fe03bc0148081003e14dc25c8bb5293203540648981053612a206ac07f040e0f6401485350a7e21dc4cb40c9950a0fba055c07f00ce1c1a029c4af00a5019e06a80ab0192019a055c3d900d201bc07380ef00fe1c8408f86f7083a02ac06d830b0266162206dc0ef0e4200141ec806f01ce00a434285ad00fe003c2cb80d5182203ac188829b013206e452d40d581aa19ec39040d581d6200c07780eb07b201bc034867b0cfe0094411829b061e28a42d4805d0a8a03c2069c33b1479032607584b7097603c407580c3804a0fea00ccf3d1e3e006404140c1892e038420640bf85460d8c31d409b8f76170a031c5d30351017e026818e807f04dc060402b80c62c8422e803f0002009402f809b132a00ac3f182d106ed026e0318b2108ba009406a8094807f018c590845d007d018e040802500c60da48cb80052259018e592808106d2032201fc029007d0036006906b007f11c4019400d804a018c50f800d155e0df401f400d8186018c05f8aa10052003404d9126801b4de436781d1126a2a5c00684768187018c50f850f004a0de48934063804a2a5c0068029000a018c728847680c7018c5458aaf0d8a0dc45578a97001a00943e591dc80c702fc5508063097212dc0b84063832e02fc0318aa0817f02fc3738a1e817f00142108aae8137003454b4083830600a442182d5017e0164035807108be020c8d18a11026e0902041c0831602026c02780c2817f020c5808025030600a442180bf009e03f44c18a108187060c0148843004a02fc02c845f239902fe13782d48107060c01488430106284414a837b000a2372057c2f90231022e4aa80bf134d00b6347899b0059008e0e78022810f0c8407a86a080bf00943c68b22801b017c002946d0a52021c02f800d12ee116c0578aaf0522022c4e183491072043439a8300815f02bc14889c2815f50b44bb845b02d2241c8cb93d11072050c33f817114fd021e00680db00be143c0cc806280f302043e5406383f232e202fca6b0a1e14ac492852300c651cc4d180790102257401289790162020402f807d19a501e62f086cd143e11643d381d10fda1ff450f85c1004a18aa031c5230a5600a426f810d010e178403c8a1f0f4e0b843f685fd09b61ff40318a1680f300a40438979004a143c492852b0a46257422d84df021a0e1c2aa807903ae1fac239847f0fb64a2450d408780521af42958a1f0a1e148c014895d08b6137c08685c108e21c1c82b8659081e1884358407997ba193494b9159035e00944bc86d522ea09cc6c1406392ba170450f8471253e018c507407395ca004a029c0290a7e1334271404f810202c40128039010202bc03c8081007202bc043800b0e2215fc027807303ee0c74029856d12d20cda029c0390102002c38880af010e030c0698d531962493c5b58053060e0c545b4821101a6013c319940b096e1462069c00500e608bc01c8081001618bc89090a916221f0438880af082615fc04380d303ee0c7406186a681a7020401c80af004a01e60038cad1c9d01ce31a8599009e00e431b8733010218d4173800b16d62c444f8815f0065013e3028971000a013c3318634809f0204316807312e2182c9c3802500a60c54027807921b6037c00388c280f31dbc7ce871f249e182c2b2821100f207dc51f911c80f3001c370404f8102014c03983150e3e182c9c38971249e00e42d081c30e2207b40278565042213ec2d7805b02b2004a027c081007225c40e1899f00a601cc18a860b21b6013c17d82b5058209b2039c971000a0094302871f00720204029859b16d20c2c02780730c9201e41738ba901be001c0824079800a17da01ec4eb007a21a2008c44300f1002600480108097079c02540918e3a0a0a044c2f70375015610281208097076c16f403b9eae3ac47af81311e3100de00993a9006e05fc18d4037807617d401b80f6807700dc07b80810016012c01b85970ec6093c0bb85f7215200ec11d85cf0b9a174c1df8357024a0fdc07c83d4809700dc2cb8055009618b42a3802d0122172202ac78707b2002c01b80590476012c012824f0076151c60a922912de0b4c537404b87b211c201bc013005200dc025862f08e1012e2cb8013009600a401b813f026a01542e7846f24750156102859702c2052c9fa82cf0936151a01bc0250096165c0098029100a04fc01b86b90246136c607801d13261d8c0f482da806f004c014813f100a1d8c0258597026a00dc0bf82050cb2178412790a9010a034c8d482330cee4fd40f98847092e12c40f7850506ae015404488bd01c60e5412a83d5123a39ac6fb851703d504d6102856d026a08ca09fc04b100a0a6c37886f709160584005859700fa124c09ac5730c96234207bc3d90ec6009437e859700fa05dc0bf81350122305407b4135978a0b6a091c4c70d1102160058597215217dc1df80848077020411d812500fa05e40c0817f0e7a17440488bbf07da17242b08597032604d4175813f18f6) (ReplayFast.packedGroup 6 0x12c85480090c12003c0288441019e077c0f3870901024bdc02d859d046a3c24259869b00a500660048047009618bc304800f00a2110406781ed0102002c15f898b09d2016c1e6827f0996498424181e3119e197c01c826f15fa08b2004c0470c12003c02884410196033c005812f0012137c0428315001e011c02887090c12110406580cf001604bc3cd803700e200244a990a92192166426f808527fa08d415f850b03ce045c17e81d5175200fc02280c1008500260238609001e014422080cb0016033c097879b006e142c038804b03be07b40f38709162242a4031827500aa16642dc80530cee0eac35384db09962ea4344800900310156864884f05f202bc27084b1040101462e885f70b2e020402685990119013601b80228097003c46f4047801e151c46f4023804a003c943402180f60942007c00f1dfa016c0078023106d006605f80250031003e023800f053616cc011808102ee2c440108597092500860408047001e0a6c026812c801f011c01b86090046003c31780210b9e2282007c047006e003c133402183c6133c02f400f808e003c96980232151003e0078047006a0204026800b0b324bdc01184650b924fea007c047006a00dc040804d068605e4304800b0302008409e92f70046043c21b8113022e1824095830b18960bf402781c7054629b4007808328ae12fa023c04b04da012c0288599181e133c30480230016014c2cc85f7013e0ea402340538c5e0d52028c26f0097012c417805a8097182401180810016086c06880cd2452174c26884c9075a1d241998cbf0c5e0c8c0f181f3034a0d742cc85971196212401283311222141c086812912f2015485f4047841e14ba011c00b0bda008c304804700b6015c5e584c4808f008c30485ed0016013401b8041098a0f0c5e582e909c1008e399808100163bf402d804d006e05dc1e192f7008202442568be30762315c37a86f107ce1324011840d0105010e04086db0c76370201dc9550ef2235a00fc33d147a468c4c64015800a03cc14d922903f5003e09d81e0801b18540514005801a0bd401d800d003e003c014808100a213a4275800500fe03d48908933008e02b2002c01f001a021c01d80510e0e00a427584e9002a151c002800f004a00a44e9931510f601740214005818e007c006800501da436c2699253007245d42b2841d09f6236c2d7404384ae20f201dc31b001a007c028811f000a00a4275814500a601fc2a3803b01da14540598997118d00ee040802914b624d401d8042803f01b401280050886020400f804b011d007e00f80050052012c0338353134e019444f88d680cf012c012801f000a00a422180790bfe1d54033404b801a007c03a807f023e00a404980c506a60b241118277040e0a9c275801500a6012c1424093803e00a42748afd021101d6006805100da00940068005088600a404080750faa3914047ca45232d01d6006811f232200a403a88071c8a01e603c89c706922b1a03cc443068101d6006811f23220014014844300ea3914084407580ea16f449182d880eb0094033ca47232d005638384b906290036221800d000a005429680fa802b0094221837b00ce4312006c015004a00142218029001a01d403c8591136501e6221833f0aa900360128081001a0a6451182611535005601280150886040a00ac443000a005403c808f010217d404987e31461024e01489b306a6034c797408f811e005c1bd85290229023e296837d022901e60028075888601d41bd90c50a5a019e2948016802b0014221808100ce01e45338015047e2cba03cc4430bd20dec05290c480eb00548cb40678bce00142218106800b0014390800f02aa0094014806d000a019c22180810152029c3298075004a3d4400788f880eb1f2c10e878d06760dec16381b51382179c585406d801e26a2033c025023a110c8c2401f804a019c00f81f9001e1e5c0fc820501ca02a4053806d181e015c14e406d801e4a1a00fc07900ce014403a8029001e494c943806d181e136400f852513c501d603c806700a2003c6558029250e06c48809437181e017426c8075017a007c4f1407980a21c82033c051001e020411d826d004a01e42fa88fa80a319ec02840538d0251ca028c08701fd00ee2de85bf02190056040837914cd003e012800f07b2014407f86970d2a3044441806727fa039c00a934d21221cc40858211084a03ac02980ef0b1201a445a869912e61aa411b80290102151ca4c83e1053e049c52d8783007605ba028c0eb002a02042fa882280770ef401d400f804a020400785f500a1003e00a80eb1046003c1ec806f01d6005452d8c11290e0b6c14d859906120264084400f80520f64007806701d6020418d80f114e642ea029c01507b2074c29a90fe80a30054413402b8e1e20ea00ac20700ce0f64034806f01ce03bc00a8209012e0144514829b062d0056055807f040e019c1ec806900de03ac07380ef00a600540f8819d0126150c028840d103612fc01540158a8e081c0148081011e52640648081011e526429f8547040e05942ec83d900d2151c040808f293218443848235002a081c03780530e3e230420f80ab00fe019c075802909d611141c980d5008a3d647c08eb71eca3e0c7bf8d9f1eee168c0cf81ff0b8e0f7431e874281ab081c1ec806900de03ac07781430391)) (q (ReplayFast.packedGroup 5 0x2c0bb401182b2000482e400da0d60252002c025001600149b4400b804a001400e800b001a02040fd8011115e1762005c00d000a020472188530026002c9a6801903f60e744018823002a1a3a005c013001602040068e4310a60094002801d03f619bc33e882304b211a2009c00b001a390c1ec806900de009400280e9003a07ec07f85d9073a4fb42e280b304b60ee40c484b7083100360128005003a49ac014800d004a001400e828b003d00360068025000a081414d83d900de007401181fb003e303c26781b701d2001408f852f0ad20b6a006c02900260034011c00511bd0036002806f003207ec0638c1100d2008c30d8a2d001a0094014926b09d2265c0db807301d2009c1ce871f007200bc1188f32804f1a3c20b402380320094935801f805202042194019800a00ca000c02300020024205800f0322002449f81910012200c000817f0322000400c81f7007e45843dc80b50ec6159408d40198886000400f80190076002404088650d8200ac3114019801600243b1806b1aa6157c00c82a2803f007c0128009004e4a747998f3f046212dc05c8544804f0644011803b004a002430c83f304763ccc79f8ead0702009c49e8f430b4a0e8c357809a803f110c0c8803b004a002402c8035005a00dc004808101ae0634432801f14d100de0f0830b1e663cfc79e83811e2a035c2c381ea806b0024382402d8002002c00482a3005a1d8c0358d53003100b600080810c460a8c0c8803b00120c5417e82ff005602dc26f840d07f100ae01280591426473415580d88047064414d800910050006010802b009e002401b800901024a74656802b006a0a6c2ba89b512c601dc0118001005a1f1452d402b810201f4007844300124a741338157005650dc01e802502e6001c46b80891242465a01ec009007900ae0408157001200ac01bc037018500ae2758497010201f411b81570012009401582a8807b00dc40d403b80121fec027883c80730a8c5178a60806f143c0048081253a354c02c802113721ccc01c8007006e00ec51782a28073020400480490b0500de040807d0012008494e8059000e022c5ed8077246e00d4613831a8047057c2a38032804300244fa40198f9a5032007c6350013003c00580470c12012c31780090bda17ac1e18019009a010401084e10b0a0ba40ad851d090204e4366911b13120c5200cc00900160f0c27580410026008a004c047009618bc304800f00a21c2422080cf001242a400c871d006e08d42ad8878806f0204363805a803300dc007804700a2182422081ed009642a400c8009019e032c040800b00a60cc42cc8597262a0dbc01e4037808e) (q (ReplayFast.packedGroup 3 0x3740be800d064e4e62006c019068e0032003c02525aa00040018cd31b320f146d040038016000c01885710c8d000e11780070006007488f80230022004a011c0070006136c01280cd250d001e0128e4f000e25c2001c4eb0016000c02d882f11a90046005801103ee121402d4003835e0a248bb80030046013c18d40238c162fa435f400b804e002c01140278046013c1374023804a00040078443004600241d981cd0556465a011c001001209bc02788ef005d007e003805b00221d2200bc00922c9003600f8017013a0052002c0050019007e00280a0803b00145ac4019800a25e200ac0051331004e00280b08017) (ReplayFast.packedGroup 2 0x4a001400080250016001c94380bb0006002466989f5003e0032003c001004a4a1c00580070002016c417803b001e110c004801713ea040403083470029001e00380030012162a003c00f000e00240018822800f001c00092d50035001e003863921f62ed40d1842f25aa008400580010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33833 : (runProg 6 (evenMask 217) (s33833,get4 s33833 0) p33833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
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
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h48 h86 h88 h90 h92 h94 h98 h100 h102 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33833 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R Z7728 u94 94),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5039,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1933,(R Z6312 u98 98),Z1933,Z1933⟩,⟨(R u63 Z2821 63),Z7067,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4124,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),Z5244,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2112,(R Z6534 u98 98),Z2112,Z2112⟩,⟨Z3008,(R Z7242 u94 94),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z414 1),Z4488,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1273,Z5635,Z1273,Z1273⟩,⟨Z2330,(R Z6767 u92 92),Z2330,Z2330⟩,⟨(R Z3225 u94 94),(R (R Z7450 u98 98) u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u108 Z609 108),Z4810,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6054 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,(R Z6929 u116 116),Z2541,Z2541⟩,⟨Z3505,(R Z7562 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R (R Z7751 u98 98) u116 116),(R u65 Z34 65)⟩,⟨Z949,Z5071,Z949,Z949⟩,⟨Z1978,(R (R Z6360 u88 88) u94 94),Z1978,Z1978⟩,⟨Z2875,(R Z7117 u92 92),Z2875,Z2875⟩⟩,⟨⟨(R u22 Z263 22),Z4196,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1091 22),Z5295,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2145,(R Z6590 u116 116),Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z7275 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z472,Z4624,Z472,Z472⟩,⟨(R Z1363 u31 31),(R Z5799 u102 102),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2358,(R (R Z6803 u88 88) u116 116),Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R (R (R Z7502 u88 88) u92 92) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4902,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1725 36),Z6110,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u49 Z2595 49),(R (R Z6956 u88 88) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3585,(R (R Z7644 u92 92) u98 98),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4000,(R Z7800 u116 116),(R u1 Z91 1)⟩,⟨Z975,Z5130,Z975,Z975⟩,⟨Z2029,(R Z6406 u94 94),Z2029,Z2029⟩,⟨(R u49 Z2926 49),(R Z7174 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4322,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1174,Z5446,Z1174,Z1174⟩,⟨Z2189,Z6698,Z2189,Z2189⟩,⟨(R u63 Z3126 63),(R Z7336 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4692,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1403,Z5868,Z1403,Z1403⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6838 u94 94),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3325,(R (R Z7520 u88 88) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z710,Z4935,Z710,Z710⟩,⟨(R u36 Z1824 36),Z6176,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2667 36),(R Z6988 u94 94),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3641,(R Z7667 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4062,(R Z7852 u116 116),(R u36 Z160 36)⟩,⟨Z995,Z5184,Z995,Z995⟩,⟨(R u36 Z2049 36),(R (R Z6484 u92 92) u116 116),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2986,(R Z7207 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R Z379 u16 16),Z4366,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u22 Z1195 22),Z5492,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6729,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3195,(R Z7409 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),(R Z4759 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,(R Z5992 u98 98),Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R Z6887 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3439,(R Z7539 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z745 79),Z4988,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,Z6244,Z1911,Z1911⟩,⟨Z2753,Z7012,Z2753,Z2753⟩,⟨Z3739,(R (R Z7696 u94 94) u98 98),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R Z7733 u98 98),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5050,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1937,Z6328,Z1937,Z1937⟩,⟨(R u127 Z2840 127),(R Z7088 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4142,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1079 22),Z5251,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2119,(R Z6548 u98 98),Z2119,Z2119⟩,⟨Z3012,(R Z7247 u94 94),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z437 65),Z4502,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1322 90),Z5650,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2344,(R Z6779 u88 88),Z2344,Z2344⟩,⟨(R Z3229 u94 94),Z7459,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4835,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z6066,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,⟨(R u49 Z2545 49),(R Z6936 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R Z7566 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R Z7758 u98 98),(R u1 Z42 1)⟩,⟨Z960,Z5094,Z960,Z960⟩,⟨(R Z2002 u47 47),(R Z6368 u88 88),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2884 u64 64),(R Z7129 u98 98),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z284,Z4208,Z284,Z284⟩,⟨(R u22 Z1095 22),Z5304,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2155,Z6604,Z2155,Z2155⟩,⟨Z3071,(R Z7307 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z484 u26 26),Z4640,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1381,(R Z5809 u102 102),Z1381,Z1381⟩,⟨(R u48 Z2362 48),(R Z6820 u92 92),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3259 127),(R (R Z7506 u88 88) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,Z4909,Z688,Z688⟩,⟨(R u36 Z1771 36),(R Z6122 u92 92),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2619,(R (R Z6971 u92 92) u94 94),Z2619,Z2619⟩,⟨Z3591,(R (R (R Z7649 u92 92) u98 98) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,Z7807,(R u65 Z116 65)⟩,⟨Z979,Z5137,Z979,Z979⟩,⟨(R u48 (R u36 Z2035 36) 48),Z6436,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R u113 Z2946 113),(R Z7188 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4338,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z5453,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2217 108),Z6710,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3151 127),(R Z7351 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,Z4722,Z512,Z512⟩,⟨(R u32 Z1413 32),Z5958,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6845 u98 98) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3341,(R (R Z7524 u88 88) u98 98),Z3341,Z3341⟩⟩,⟨⟨Z719,(R Z4957 u102 102),Z719,Z719⟩,⟨(R u36 Z1831 36),(R Z6192 u94 94),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2707 49),(R Z6992 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3668,(R (R Z7675 u92 92) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z173,(R Z4086 u102 102),Z173,Z173⟩,⟨(R (R Z1019 u88 88) u116 116),Z5192,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6498 u94 94),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R Z2990 u26 26),(R Z7213 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z390,Z4440,Z390,Z390⟩,⟨(R u32 Z1199 32),Z5506,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6747,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R Z3199 u64 64),(R (R Z7424 u92 92) u98 98),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨Z565,Z4767,Z565,Z565⟩,⟨(R Z1497 u94 94),Z6004,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2529 113),Z6902,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,(R Z7544 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z749 79),Z4995,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1919 u102 102),Z6260,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u22 Z2773 22),(R Z7019 u116 116),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3759,(R Z7703 u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R Z7739 u98 98),(R u65 Z25 65)⟩,⟨(R u90 Z905 90),Z5060,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1942,Z6342,Z1942,Z1942⟩,⟨(R u127 Z2849 127),(R Z7094 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4160,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1083 22),(R Z5277 u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2133,(R Z6564 u98 98),Z2133,Z2133⟩,⟨(R u63 Z3025 63),(R (R Z7254 u98 98) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4592 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),(R Z5678 u102 102),(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨(R u48 Z2349 48),(R Z6790 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u64 64),(R Z7486 u116 116),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨(R u15 Z634 15),Z4848,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6074,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6944,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3559,(R (R Z7635 u92 92) u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3902,(R (R Z7767 u98 98) u116 116),(R u65 Z62 65)⟩,⟨Z966,Z5101,Z966,Z966⟩,⟨Z2009,(R Z6388 u88 88),Z2009,Z2009⟩,⟨(R Z2906 u116 116),Z7139,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4228,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1129,Z5312,Z1129,Z1129⟩,⟨(R u108 Z2165 108),Z6628,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7311 u88 88),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z489,Z4656,Z489,Z489⟩,⟨(R Z1389 u92 92),(R Z5816 u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2366,(R Z6827 u92 92),Z2366,Z2366⟩,⟨(R u127 Z3291 127),(R (R Z7511 u88 88) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z693 u16 16),Z4919,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1812 u100 100),Z6136,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2635 113),(R Z6978 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3617,(R Z7653 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R Z7820 u116 116),(R u65 Z127 65)⟩,⟨Z983,(R Z5160 u102 102),Z983,Z983⟩,⟨(R u48 Z2039 48),(R (R Z6456 u92 92) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2955 113),Z7193,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4350,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u22 Z1185 22),(R Z5478 u102 102),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u108 Z2224 108),Z6716,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3162 127),Z7387,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4734,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1452,Z5970,Z1452,Z1452⟩,⟨(R (R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48) u64 64),Z6849,(R (R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48) u64 64)⟩,⟨Z3399,(R (R Z7529 u88 88) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R Z723 u94 94),Z4961,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6200,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2732 113),(R (R Z6998 u98 98) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3684,(R (R Z7686 u92 92) u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z181,Z4098,Z181,Z181⟩,⟨Z1023,Z5214,Z1023,Z1023⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6518 u94 94),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2997,(R Z7229 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R Z400 u88 88),Z4458,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1256 u26 26),Z5596,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2312,(R Z6752 u92 92),Z2312,Z2312⟩,⟨Z3208,(R (R Z7434 u94 94) u98 98),Z3208,Z3208⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4776,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u32 Z1504 32),(R Z6018 u116 116),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2533 113),(R Z6907 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,(R (R Z7549 u88 88) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z753 79),(R Z5021 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1925,(R Z6284 u116 116),Z1925,Z1925⟩,⟨(R Z2801 u86 86),(R Z7034 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3763,(R Z7708 u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R Z7746 u98 98),(R u65 Z29 65)⟩,⟨Z939,Z5066,Z939,Z939⟩,⟨Z1946,(R Z6350 u88 88),Z1946,Z1946⟩,⟨Z2859,(R Z7112 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z244,Z4180,Z244,Z244⟩,⟨(R u22 Z1087 22),(R Z5283 u102 102),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2141,Z6576,Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z7263,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,(R Z4610 u102 102),Z455,Z455⟩,⟨(R (R u90 Z1339 90) u94 94),Z5706,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2353,(R (R Z6796 u88 88) u98 98),Z2353,Z2353⟩,⟨(R u127 Z3251 127),(R Z7492 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4874 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6092 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2574 113),(R Z6950 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3575,(R (R (R Z7640 u92 92) u94 94) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3980,Z7793,(R u65 Z67 65)⟩,⟨Z971,Z5124,Z971,Z971⟩,⟨Z2024,(R Z6396 u88 88),Z2024,Z2024⟩,⟨(R (R Z2911 u88 88) u116 116),Z7159,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z4244,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1153 u31 31),Z5440,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2175 108),(R Z6662 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3109 108),(R (R Z7317 u88 88) u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z498,Z4676,Z498,Z498⟩,⟨(R u32 Z1399 32),Z5850,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2381,(R Z6832 u94 94),Z2381,Z2381⟩,⟨Z3317,(R (R Z7515 u88 88) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z702,Z4925,Z702,Z702⟩,⟨Z1817,Z6148,Z1817,Z1817⟩,⟨(R u36 Z2657 36),(R Z6983 u94 94),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3632,(R Z7660 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z4048,Z7838,Z141⟩,⟨Z987,Z5169,Z987,Z987⟩,⟨(R u48 Z2044 48),(R Z6470 u92 92),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,(R (R Z7203 u88 88) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z366,Z4361,Z366,Z366⟩,⟨(R u32 Z1191 32),Z5483,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2271 108),(R Z6721 u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3166 127),(R (R Z7401 u88 88) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4748,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1471 u31 31),(R Z5984 u92 92),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2511 49),(R Z6866 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,(R Z7535 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R (R (R (R u15 Z741 15) u16 16) u31 31) u47 47),Z4979,(R (R (R (R u15 Z741 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z741 15) u16 16) u31 31) u47 47)⟩,⟨Z1879,Z6228,Z1879,Z1879⟩,⟨(R u113 Z2743 113),(R Z7006 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3716,(R (R Z7691 u94 94) u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4112,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1065,Z5220,Z1065,Z1065⟩,⟨Z2105,(R Z6526 u94 94),Z2105,Z2105⟩,⟨Z3003,(R (R Z7238 u94 94) u98 98),Z3003,Z3003⟩⟩,⟨⟨(R Z405 u88 88),(R Z4478 u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1264 90),(R Z5623 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2326,Z6757,Z2326,Z2326⟩,⟨Z3215,(R Z7442 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u108 Z600 108),Z4800,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u32 (R u22 Z1514 22) 32),Z6032,(R u32 (R u22 Z1514 22) 32),(R u32 (R u22 Z1514 22) 32)⟩,⟨(R u113 Z2537 113),(R Z6914 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,(R (R Z7554 u88 88) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z786 79),(R Z5027 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1929,Z6298,Z1929,Z1929⟩,⟨(R (R Z2805 u86 86) u102 102),Z7047,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3771,(R (R Z7715 u94 94) u116 116),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R (R Z7730 u94 94) u116 116),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5040,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1934,Z6316,Z1934,Z1934⟩,⟨(R u63 Z2826 63),(R (R Z7083 u88 88) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4130,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1075,Z5245,Z1075,Z1075⟩,⟨Z2113,(R Z6536 u98 98),Z2113,Z2113⟩,⟨(R u90 Z3009 90),(R Z7244 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4492,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1274,Z5636,Z1274,Z1274⟩,⟨Z2338,(R Z6768 u94 94),Z2338,Z2338⟩,⟨(R Z3226 u94 94),(R Z7451 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z612 u92 92),Z4811,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6058 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6932 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3510,(R Z7563 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R Z7752 u98 98),(R u1 Z37 1)⟩,⟨Z950,Z5072,Z950,Z950⟩,⟨Z1983,(R (R Z6362 u88 88) u98 98),Z1983,Z1983⟩,⟨Z2878,(R (R Z7118 u94 94) u98 98),Z2878,Z2878⟩⟩,⟨⟨Z265,Z4202,Z265,Z265⟩,⟨(R u22 Z1092 22),Z5296,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2146,Z6594,Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z7276,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4628,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1364 u31 31),(R Z5800 u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u48 Z2359 48),(R Z6804 u88 88),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3256 127),(R (R Z7503 u88 88) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4904,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1737,Z6112,Z1737,Z1737⟩,⟨(R u49 Z2597 49),(R Z6957 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3586,(R (R Z7645 u92 92) u98 98),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4002,Z7801,(R u1 Z102 1)⟩,⟨Z976,Z5131,Z976,Z976⟩,⟨Z2030,(R Z6412 u98 98),Z2030,Z2030⟩,⟨(R u49 Z2932 49),(R Z7176 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4324,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),Z5447,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6700,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u63 Z3127 63),(R (R Z7340 u92 92) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4700,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1404,Z5872,Z1404,Z1404⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6839 u98 98),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3326,(R (R Z7521 u88 88) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z712,Z4936,Z712,Z712⟩,⟨(R u36 Z1825 36),(R Z6178 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2669,(R (R Z6989 u94 94) u116 116),Z2669,Z2669⟩,⟨Z3654,(R Z7669 u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4064,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z999,Z5186,Z999,Z999⟩,⟨(R u48 Z2050 48),(R Z6490 u92 92),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2987 u26 26),(R Z7208 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z380,Z4368,Z380,Z380⟩,⟨(R u32 (R u22 Z1196 22) 32),Z5493,(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z6737 u94 94),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3196,(R Z7410 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),Z4761,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),Z5994,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),(R Z6889 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R Z7540 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z746 79),Z4989,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1912,(R Z6248 u92 92),Z1912,Z1912⟩,⟨Z2767,Z7014,Z2767,Z2767⟩,⟨Z3741,(R Z7697 u94 94),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R Z7734 u98 98),(R u65 Z22 65)⟩,⟨Z864,Z5054,Z864,Z864⟩,⟨Z1939,Z6334,Z1939,Z1939⟩,⟨(R u127 Z2841 127),(R Z7089 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4144,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1080 22),Z5255,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2125,(R Z6556 u98 98),Z2125,Z2125⟩,⟨Z3018,(R Z7248 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4504,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1323 90),Z5651,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2345,(R Z6782 u94 94),Z2345,Z2345⟩,⟨(R u63 Z3237 63),Z7470,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4836,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z6068,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩,⟨(R u49 Z2546 49),Z6937,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3540,(R Z7615 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R Z7764 u98 98),(R u1 Z43 1)⟩,⟨Z961,Z5095,Z961,Z961⟩,⟨Z2004,(R Z6374 u88 88),Z2004,Z2004⟩,⟨(R Z2885 u64 64),(R Z7131 u98 98),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4220 u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1096 22),Z5306,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2156,Z6608,Z2156,Z2156⟩,⟨Z3073,(R (R Z7308 u88 88) u92 92),Z3073,Z3073⟩⟩,⟨⟨(R Z485 u26 26),Z4644,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1382,(R Z5810 u102 102),Z1382,Z1382⟩,⟨(R u48 Z2363 48),(R Z6822 u92 92),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3260 127),(R (R Z7508 u88 88) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,(R Z4912 u102 102),Z689,Z689⟩,⟨(R u36 Z1772 36),(R Z6126 u94 94),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2632 113),(R (R Z6972 u92 92) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R (R Z7650 u92 92) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,Z7813,(R u65 Z117 65)⟩,⟨Z980,(R Z5157 u102 102),Z980,Z980⟩,⟨(R u36 Z2036 36),Z6448,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2947 113),(R Z7190 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4340,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1181,(R Z5473 u102 102),Z1181,Z1181⟩,⟨(R u108 Z2218 108),Z6712,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3152 127),(R Z7356 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4724,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1414,Z5960,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6846 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,(R (R Z7525 u88 88) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R Z720 u94 94),Z4958,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u36 Z1834 36),(R Z6194 u98 98),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2719 49),(R Z6993 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3672,(R Z7677 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z175,(R Z4088 u102 102),Z175,Z175⟩,⟨(R (R Z1020 u92 92) u116 116),Z5209,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6500 u94 94),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2991 u26 26),Z7220,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z392,Z4444,Z392,Z392⟩,⟨(R u32 Z1200 32),Z5507,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6748,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R Z3200 u64 64),(R Z7427 u92 92),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z579,Z4769,Z579,Z579⟩,⟨Z1499,Z6006,Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R Z6903 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3464,(R Z7545 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z750 79),Z4999,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1920 u102 102),Z6264,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2781,Z7020,Z2781,Z2781⟩,⟨Z3760,(R Z7704 u94 94),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R Z7741 u98 98),(R u65 Z26 65)⟩,⟨(R Z913 u86 86),Z5061,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1943,Z6344,Z1943,Z1943⟩,⟨(R u127 Z2850 127),(R (R Z7107 u92 92) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1084 22),(R Z5278 u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2134,(R Z6566 u98 98),Z2134,Z2134⟩,⟨(R u63 Z3037 63),(R Z7255 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4596 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),(R Z5679 u102 102),(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨(R u48 Z2350 48),Z6791,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3248 127),(R (R Z7489 u88 88) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4868 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6078,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),(R (R Z6947 u88 88) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3560,(R (R Z7636 u92 92) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R Z7768 u98 98),(R u65 Z63 65)⟩,⟨Z967,Z5115,Z967,Z967⟩,⟨Z2010,(R (R Z6390 u88 88) u116 116),Z2010,Z2010⟩,⟨(R (R Z2907 u88 88) u116 116),Z7146,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4232,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1130,(R Z5434 u102 102),Z1130,Z1130⟩,⟨(R u108 Z2166 108),Z6630,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3094 u44 44) u64 64),(R Z7313 u88 88),(R (R Z3094 u44 44) u64 64),(R (R Z3094 u44 44) u64 64)⟩⟩,⟨⟨(R u90 Z491 90),Z4664,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1390 u92 92),Z5835,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2367,(R Z6828 u92 92),Z2367,Z2367⟩,⟨(R u127 Z3292 127),(R (R (R Z7512 u88 88) u94 94) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z694 u16 16),Z4920,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1813 u100 100),Z6140,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2636 113),(R (R Z6979 u92 92) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,(R Z7654 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,Z7822,(R u65 Z128 65)⟩,⟨Z984,(R Z5162 u102 102),Z984,Z984⟩,⟨Z2040,(R Z6460 u92 92),Z2040,Z2040⟩,⟨(R u113 Z2956 113),Z7195,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4352,Z349,Z349⟩,⟨(R u22 Z1186 22),(R Z5479 u102 102),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u108 Z2225 108),(R Z6717 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3163 127),(R Z7395 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4736,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1454,(R Z5974 u88 88),Z1454,Z1454⟩,⟨(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),(R Z6853 u116 116),(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64)⟩,⟨Z3412,(R (R Z7530 u88 88) u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),Z4963,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u36 Z1844 36) u44 44),Z6204,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u113 Z2733 113),(R Z6999 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3697,(R (R Z7688 u94 94) u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z184,Z4100,Z184,Z184⟩,⟨(R u22 Z1025 22),Z5215,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2083,(R Z6520 u94 94),Z2083,Z2083⟩,⟨(R u90 Z2998 90),(R Z7231 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z402 u88 88),Z4460,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1259 u26 26),Z5597,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2318 u47 47),(R Z6753 u94 94),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3209,(R Z7435 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4781,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u22 Z1508 22),Z6026,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2534 113),Z6908,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,(R Z7550 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z754 79),(R Z5022 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1926,Z6286,Z1926,Z1926⟩,⟨(R (R Z2802 u86 86) u102 102),Z7036,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3764,(R (R Z7709 u94 94) u116 116),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7747 u98 98),(R u65 Z30 65)⟩,⟨Z940,Z5067,Z940,Z940⟩,⟨Z1948,(R (R Z6354 u88 88) u92 92),Z1948,Z1948⟩,⟨Z2866,(R Z7114 u92 92),Z2866,Z2866⟩⟩,⟨⟨Z247,Z4184,Z247,Z247⟩,⟨(R u22 Z1088 22),(R Z5284 u102 102),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2142,Z6578,Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z7268,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,(R Z4612 u102 102),Z459,Z459⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),Z5707,(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨Z2355,(R Z6797 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3252 127),(R Z7494 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4880,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6094,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),(R Z6951 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3578,(R (R Z7641 u92 92) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,(R Z7794 u116 116),(R u65 Z69 65)⟩,⟨Z972,Z5125,Z972,Z972⟩,⟨Z2025,(R Z6398 u88 88),Z2025,Z2025⟩,⟨Z2912,Z7162,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z4248,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,Z5441,Z1167,Z1167⟩,⟨(R u108 Z2178 108),Z6670,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7319 u88 88),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u90 Z499 90),Z4682,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u32 Z1400 32),Z5851,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2384,(R Z6833 u94 94),Z2384,Z2384⟩,⟨Z3319,(R (R Z7516 u88 88) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z704,(R Z4928 u102 102),Z704,Z704⟩,⟨(R u36 Z1819 36),Z6156,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2661 36),(R Z6984 u94 94),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3633,(R Z7663 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4052,Z7839,(R u36 Z150 36)⟩,⟨Z988,Z5173,Z988,Z988⟩,⟨(R u48 Z2045 48),(R Z6472 u92 92),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2966,(R (R Z7204 u88 88) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R Z375 u16 16),Z4362,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1192,Z5486,Z1192,Z1192⟩,⟨(R u108 Z2272 108),Z6722,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3175,(R Z7404 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z545 79),Z4749,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1490,(R Z5986 u94 94),Z1490,Z1490⟩,⟨(R u49 Z2515 49),Z6867,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3432,(R (R Z7536 u88 88) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),(R Z4982 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1893,Z6232,Z1893,Z1893⟩,⟨(R u113 Z2744 113),Z7007,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,(R (R Z7693 u94 94) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4116,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1070 u86 86),Z5221,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2107,(R Z6528 u94 94),Z2107,Z2107⟩,⟨(R u90 Z3004 90),(R Z7239 u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z406,(R Z4480 u102 102),Z406,Z406⟩,⟨(R u90 Z1265 90),(R Z5624 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2327,(R Z6761 u116 116),Z2327,Z2327⟩,⟨Z3217,(R Z7443 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z602,Z4801,Z602,Z602⟩,⟨(R u32 (R u22 Z1515 22) 32),Z6040,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u113 Z2538 113),Z6915,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,(R Z7555 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z789 79),(R Z5028 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1930,(R Z6302 u92 92),Z1930,Z1930⟩,⟨Z2806,(R Z7054 u88 88),Z2806,Z2806⟩,⟨Z3773,(R Z7716 u94 94),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R (R Z7731 u94 94) u116 116),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5041,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1935,Z6322,Z1935,Z1935⟩,⟨(R u127 Z2834 127),(R (R Z7084 u88 88) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4132,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u22 Z1077 22),Z5246,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2115,(R Z6540 u98 98),Z2115,Z2115⟩,⟨(R u90 Z3010 90),(R (R Z7245 u94 94) u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4494,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1280,Z5637,Z1280,Z1280⟩,⟨Z2342,(R Z6776 u116 116),Z2342,Z2342⟩,⟨(R Z3227 u94 94),Z7454,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z618,Z4812,Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6062 u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6934 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3528,(R (R Z7564 u88 88) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R Z7755 u98 98),(R u1 Z38 1)⟩,⟨Z951,Z5090,Z951,Z951⟩,⟨(R Z1999 u47 47),(R (R Z6364 u88 88) u98 98),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R Z2880 u64 64),(R (R Z7125 u94 94) u116 116),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u22 Z267 22),Z4204,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1093 22),Z5297,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2153,Z6596,Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R Z7290 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4632,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1366 u31 31),(R Z5801 u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u48 Z2360 48),(R Z6805 u88 88),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3257 127),(R (R Z7504 u88 88) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z669,Z4906,Z669,Z669⟩,⟨Z1765,(R Z6114 u88 88),Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R Z6958 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3587,(R (R Z7646 u92 92) u98 98),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,Z7802,(R u1 Z104 1)⟩,⟨Z977,Z5135,Z977,Z977⟩,⟨(R u36 Z2031 36),Z6416,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2940 113),(R Z7185 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4334 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),Z5451,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6702 u116 116),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3128 63),(R Z7341 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4704,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u32 Z1411 32),Z5954,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6841 u98 98),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3328,(R (R Z7522 u88 88) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z715,Z4953,Z715,Z715⟩,⟨(R u36 Z1828 36),(R Z6186 u92 92),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2700,(R Z6990 u94 94),Z2700,Z2700⟩,⟨Z3656,(R (R Z7670 u92 92) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z162,Z4072,Z162,Z162⟩,⟨(R (R Z1017 u88 88) u92 92),Z5190,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2066,(R (R Z6494 u94 94) u98 98),Z2066,Z2066⟩,⟨(R Z2988 u26 26),(R Z7211 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z383,Z4424,Z383,Z383⟩,⟨(R u32 (R u22 Z1197 22) 32),Z5500,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z6738 u98 98),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3197,(R Z7412 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z4765,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),Z5996,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),(R Z6890 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,(R Z7542 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),Z4990,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1913,(R Z6250 u94 94),Z1913,Z1913⟩,⟨(R u22 Z2768 22),Z7015,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3756,(R Z7698 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R Z7735 u98 98),(R u65 Z23 65)⟩,⟨(R Z888 u26 26),Z5055,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1940,Z6336,Z1940,Z1940⟩,⟨(R u127 Z2846 127),(R Z7091 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4154 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1081 22),Z5256,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2130,(R (R Z6558 u98 98) u116 116),Z2130,Z2130⟩,⟨(R u63 Z3019 63),(R Z7249 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4508,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1324 90),Z5652,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2347,(R Z6783 u98 98),Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R Z7471 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4837,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z6070,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩,⟨(R u49 Z2547 49),Z6939,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,(R (R (R Z7633 u92 92) u94 94) u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R Z7765 u98 98),(R u1 Z44 1)⟩,⟨Z964,Z5099,Z964,Z964⟩,⟨Z2006,(R Z6378 u88 88),Z2006,Z2006⟩,⟨Z2888,(R Z7133 u98 98),Z2888,Z2888⟩⟩,⟨⟨(R Z295 u102 102),Z4224,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1097 22),Z5310,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z2157 u44 44),Z6616,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3075,(R (R Z7309 u88 88) u94 94),Z3075,Z3075⟩⟩,⟨⟨Z486,Z4648,Z486,Z486⟩,⟨Z1383,(R Z5814 u102 102),Z1383,Z1383⟩,⟨(R u48 Z2364 48),(R Z6823 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3261 127),(R (R (R Z7509 u88 88) u92 92) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z690,Z4914,Z690,Z690⟩,⟨Z1808,(R Z6128 u94 94),Z1808,Z1808⟩,⟨(R u113 Z2633 113),(R Z6974 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,(R (R Z7651 u92 92) u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4024,Z7814,(R u65 Z118 65)⟩,⟨Z981,(R Z5158 u102 102),Z981,Z981⟩,⟨(R u36 Z2037 36),(R (R Z6450 u92 92) u94 94),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2952 113),(R Z7191 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4344,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u22 Z1183 22),(R Z5474 u102 102),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u108 Z2219 108),Z6714,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3153 127),(R Z7361 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4728,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1418 u26 26),Z5964,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),(R Z6847 u98 98),(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64)⟩,⟨Z3395,(R (R Z7527 u88 88) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R Z721 u94 94),Z4959,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u36 Z1837 36),(R Z6196 u98 98),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2727 113),(R Z6994 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3680,(R Z7683 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z178,Z4092,Z178,Z178⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z5210,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6504 u94 94),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2992,(R (R Z7227 u92 92) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z394,Z4448,Z394,Z394⟩,⟨(R u32 Z1202 32),Z5508,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2295,Z6749,Z2295,Z2295⟩,⟨(R Z3201 u64 64),(R (R Z7431 u92 92) u116 116),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4771,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u32 (R u22 Z1502 22) 32),Z6008,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u113 Z2531 113),(R Z6905 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R Z7546 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z751 79),Z5000,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1922 u102 102),Z6272,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2790,Z7023,Z2790,Z2790⟩,⟨Z3761,(R Z7705 u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3849,(R Z7742 u98 98),(R u65 Z27 65)⟩,⟨Z917,(R Z5064 u102 102),Z917,Z917⟩,⟨Z1944,Z6346,Z1944,Z1944⟩,⟨(R u127 Z2852 127),(R (R Z7108 u92 92) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4168,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1085 22),(R Z5280 u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2135,(R Z6568 u98 98),Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z7258,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4600 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),Z5688,(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R u48 Z2351 48),(R (R Z6794 u88 88) u92 92),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3249 127),(R (R Z7490 u88 88) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4869 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6086,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z6948 u88 88) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3561,(R (R Z7637 u92 92) u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3966,(R Z7779 u116 116),(R u65 Z64 65)⟩,⟨Z969,(R Z5118 u102 102),Z969,Z969⟩,⟨Z2015,(R (R Z6392 u88 88) u116 116),Z2015,Z2015⟩,⟨(R (R Z2908 u88 88) u116 116),Z7148,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4236,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1148,Z5436,Z1148,Z1148⟩,⟨Z2168,Z6658,Z2168,Z2168⟩,⟨(R (R Z3096 u44 44) u64 64),(R Z7314 u88 88),(R (R Z3096 u44 44) u64 64),(R (R Z3096 u44 44) u64 64)⟩⟩,⟨⟨Z496,Z4668,Z496,Z496⟩,⟨(R Z1392 u92 92),Z5845,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2368,(R (R Z6829 u94 94) u98 98),Z2368,Z2368⟩,⟨(R u127 Z3295 127),(R (R Z7513 u88 88) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z695 u16 16),Z4922,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1814 u100 100),Z6142,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2645 u116 116),(R Z6980 u92 92),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3619,(R (R Z7657 u92 92) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R Z7827 u116 116),(R u65 Z129 65)⟩,⟨Z985,(R Z5163 u102 102),Z985,Z985⟩,⟨(R u48 (R u36 Z2041 36) 48),(R Z6464 u92 92),(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,⟨(R u113 Z2958 113),(R Z7199 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4358,Z353,Z353⟩,⟨(R u32 Z1187 32),(R Z5480 u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2230,(R Z6719 u92 92),Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R (R Z7399 u88 88) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4738,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1469 u31 31),(R Z5976 u88 88),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R u48 (R (R (R Z2479 u16 16) u44 44) u47 47) 48) u64 64),Z6854,(R (R u48 (R (R (R Z2479 u16 16) u44 44) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2479 u16 16) u44 44) u47 47) 48) u64 64)⟩,⟨Z3417,(R Z7532 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z732 15),Z4964,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z6220,Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R Z7000 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,(R (R Z7689 u94 94) u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z188,Z4104,Z188,Z188⟩,⟨Z1063,Z5216,Z1063,Z1063⟩,⟨Z2084,(R (R Z6522 u94 94) u116 116),Z2084,Z2084⟩,⟨(R u90 Z3001 90),(R (R Z7235 u92 92) u116 116),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z403 u88 88),Z4464,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1260 u26 26),(R Z5617 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2319 u47 47),(R Z6754 u98 98),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3211,(R Z7437 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z593,Z4782,Z593,Z593⟩,⟨(R u22 Z1509 22),Z6028,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2535 113),Z6909,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,(R Z7551 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z757 79),(R Z5024 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1927,Z6292,Z1927,Z1927⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7042 u94 94),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3765,(R Z7710 u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R Z7748 u98 98),(R u65 Z31 65)⟩,⟨Z941,Z5068,Z941,Z941⟩,⟨Z1950,(R (R Z6356 u88 88) u92 92),Z1950,Z1950⟩,⟨Z2871,(R (R Z7115 u92 92) u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u22 Z261 22),Z4188,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1089 22),Z5285,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2143,Z6580,Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z7270,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z460,(R Z4616 u102 102),Z460,Z460⟩,⟨Z1341,(R Z5793 u102 102),Z1341,Z1341⟩,⟨Z2356,(R Z6799 u88 88),Z2356,Z2356⟩,⟨(R u127 Z3253 127),(R (R Z7498 u88 88) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4887,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6096,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6952 u88 88),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3579,(R (R Z7642 u92 92) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3990,Z7797,(R Z87 u98 98)⟩,⟨Z973,Z5126,Z973,Z973⟩,⟨Z2027,(R Z6400 u88 88),Z2027,Z2027⟩,⟨(R u49 Z2920 49),Z7169,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z317 15),Z4252,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1168,Z5442,Z1168,Z1168⟩,⟨Z2181,Z6672,Z2181,Z2181⟩,⟨Z3124,(R (R Z7332 u92 92) u94 94),Z3124,Z3124⟩⟩,⟨⟨Z500,Z4684,Z500,Z500⟩,⟨(R u32 Z1401 32),Z5852,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2393,(R (R Z6836 u94 94) u116 116),Z2393,Z2393⟩,⟨Z3320,(R (R Z7518 u88 88) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z706,Z4930,Z706,Z706⟩,⟨(R u36 Z1821 36),Z6164,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2664 36),(R Z6985 u94 94),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3637,(R (R Z7664 u92 92) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4054,(R Z7850 u116 116),(R u36 Z156 36)⟩,⟨Z989,Z5176,Z989,Z989⟩,⟨(R u48 (R u36 Z2047 36) 48),(R Z6480 u92 92),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨Z2976,(R (R Z7205 u88 88) u98 98),Z2976,Z2976⟩⟩,⟨⟨(R Z377 u16 16),Z4363,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z5487,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨(R u108 Z2278 108),Z6724,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3177,(R Z7407 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),Z4751,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R Z5988 u94 94),Z1491,Z1491⟩,⟨(R u49 Z2518 49),Z6873,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,(R Z7537 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z743 79),Z4983,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1894,Z6234,Z1894,Z1894⟩,⟨(R u113 Z2745 113),Z7009,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3733,(R (R (R Z7694 u94 94) u98 98) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4120,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1071 u86 86),(R Z5238 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2108,(R Z6530 u94 94),Z2108,Z2108⟩,⟨(R u90 Z3006 90),(R Z7240 u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4482,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1267 90),Z5629,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2328,Z6762,Z2328,Z2328⟩,⟨Z3220,(R Z7444 u98 98),Z3220,Z3220⟩⟩,⟨⟨(R u108 Z604 108),(R Z4804 u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u32 Z1516 32),Z6042,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2539 113),(R Z6920 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3500,(R Z7556 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5033,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1931,(R Z6306 u94 94),Z1931,Z1931⟩,⟨(R u63 Z2814 63),(R Z7058 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3787,(R (R Z7720 u94 94) u116 116),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7732 u94 94),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5044,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1936,Z6326,Z1936,Z1936⟩,⟨(R u127 Z2837 127),(R (R Z7085 u88 88) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4140,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1078 22),(R Z5249 u102 102),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2116,(R Z6544 u98 98),Z2116,Z2116⟩,⟨(R u90 Z3011 90),(R Z7246 u94 94),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4496,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,Z5646,Z1287,Z1287⟩,⟨Z2343,Z6777,Z2343,Z2343⟩,⟨(R Z3228 u94 94),(R Z7458 u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4831,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1617 32),(R Z6064 u98 98),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2544 49),(R Z6935 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3530,(R (R Z7565 u88 88) u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R Z7757 u98 98),(R u1 Z40 1)⟩,⟨Z952,(R Z5093 u102 102),Z952,Z952⟩,⟨(R Z2001 u47 47),(R Z6366 u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2883 u64 64),(R Z7127 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z275,Z4206,Z275,Z275⟩,⟨(R u22 Z1094 22),Z5300,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2154,Z6600,Z2154,Z2154⟩,⟨Z3068,(R Z7296 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R Z483 u26 26),Z4638,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1367 u31 31),(R Z5808 u102 102),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u48 Z2361 48),(R (R Z6819 u92 92) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3258 127),(R (R Z7505 u88 88) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z671,Z4908,Z671,Z671⟩,⟨(R u36 Z1770 36),(R Z6116 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2610 49),(R Z6960 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R (R Z7648 u92 92) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4016 u102 102),Z7804,(R u65 Z115 65)⟩,⟨Z978,Z5136,Z978,Z978⟩,⟨(R u48 Z2032 48),Z6420,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2943 113),Z7186,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4336 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),Z5452,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6706 u116 116),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3140 63),(R (R Z7350 u94 94) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z507,Z4708,Z507,Z507⟩,⟨(R u32 Z1412 32),Z5956,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6842 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3335,(R (R Z7523 u88 88) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R Z718 u94 94),Z4954,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u36 Z1830 36),(R Z6190 u94 94),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2706 49),(R Z6991 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3661,(R Z7671 u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z172,Z4076,Z172,Z172⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z5191,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z6496 u94 94) u98 98),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R Z2989 u26 26),(R (R Z7212 u88 88) u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z386,(R Z4436 u102 102),Z386,Z386⟩,⟨(R u22 Z1198 22),Z5501,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6742,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R Z3198 u64 64),(R (R Z7423 u92 92) u94 94),(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨Z562,Z4766,Z562,Z562⟩,⟨(R Z1496 u94 94),Z6000,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2528 113),Z6901,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R (R Z7543 u88 88) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),(R Z4993 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1918 u102 102),(R Z6256 u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u22 Z2769 22),Z7018,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3758,(R (R Z7702 u94 94) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R (R Z7738 u98 98) u116 116),(R u65 Z24 65)⟩,⟨(R u90 Z904 90),Z5058,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1941,(R Z6338 u116 116),Z1941,Z1941⟩,⟨(R u127 Z2847 127),(R (R Z7092 u88 88) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4156 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1082 22),Z5257,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2131,(R Z6562 u98 98),Z2131,Z2131⟩,⟨(R u63 Z3024 63),(R Z7250 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4512,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1334 90),(R Z5673 u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2348,Z6784,Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z7472,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4846,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1659,Z6072,Z1659,Z1659⟩,⟨(R u49 Z2548 49),(R Z6943 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3555,(R (R Z7634 u92 92) u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R (R Z7766 u98 98) u116 116),(R u1 Z45 1)⟩,⟨Z965,Z5100,Z965,Z965⟩,⟨Z2007,(R Z6386 u88 88),Z2007,Z2007⟩,⟨Z2899,(R Z7136 u98 98),Z2899,Z2899⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4226,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1101 22),Z5311,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u108 Z2163 108),Z6626,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3086,(R (R Z7310 u88 88) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u90 Z488 90),Z4652,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1388 u92 92),(R Z5815 u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2365,(R (R Z6826 u92 92) u116 116),Z2365,Z2365⟩,⟨(R u127 Z3263 127),(R (R Z7510 u88 88) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,Z4918,Z691,Z691⟩,⟨Z1810,(R Z6132 u98 98),Z1810,Z1810⟩,⟨(R u113 Z2634 113),(R Z6975 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,(R Z7652 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,Z7817,(R u65 Z126 65)⟩,⟨Z982,(R Z5159 u102 102),Z982,Z982⟩,⟨(R u48 Z2038 48),(R (R Z6452 u92 92) u94 94),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2953 113),(R Z7192 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4348,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z5476 u102 102),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R u108 Z2223 108),Z6715,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3154 127),(R Z7380 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4732,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,Z5968,Z1447,Z1447⟩,⟨(R u48 (R (R (R Z2476 u16 16) u44 44) u47 47) 48),Z6848,(R u48 (R (R (R Z2476 u16 16) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u16 16) u44 44) u47 47) 48)⟩,⟨Z3397,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R Z722 u94 94),Z4960,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R u36 Z1840 36) u44 44),Z6198,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2731 113),(R Z6997 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3683,(R (R Z7685 u92 92) u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z179,Z4096,Z179,Z179⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),(R Z5213 u102 102),(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6510 u94 94),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u90 Z2995 90),(R (R Z7228 u92 92) u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z397,Z4452,Z397,Z397⟩,⟨Z1235,Z5595,Z1235,Z1235⟩,⟨Z2300,(R Z6750 u88 88),Z2300,Z2300⟩,⟨(R Z3203 u64 64),(R Z7432 u92 92),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4775 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 Z1503 32),Z6016,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2532 113),(R Z6906 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,(R Z7548 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z752 79),Z5001,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,Z6280,Z1923,Z1923⟩,⟨(R Z2800 u102 102),Z7032,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3762,(R Z7706 u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R Z7744 u98 98),(R u65 Z28 65)⟩,⟨Z922,Z5065,Z922,Z922⟩,⟨Z1945,Z6348,Z1945,Z1945⟩,⟨Z2855,(R Z7111 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z4172,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1086 22),(R Z5282 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2136,Z6572,Z2136,Z2136⟩,⟨(R u127 Z3049 127),(R Z7262 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4604 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5692,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u48 Z2352 48),(R (R Z6795 u88 88) u94 94),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3250 127),(R (R Z7491 u88 88) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4873 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6088,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z6949 u88 88) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3572,(R (R Z7639 u92 92) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,Z7780,(R u65 Z66 65)⟩,⟨Z970,Z5120,Z970,Z970⟩,⟨Z2016,(R Z6394 u88 88),Z2016,Z2016⟩,⟨(R (R Z2910 u88 88) u116 116),Z7151,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z300,Z4242,Z300,Z300⟩,⟨(R Z1150 u31 31),Z5437,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u108 Z2174 108),Z6660,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3100 108),(R Z7316 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u90 Z497 90),Z4672,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1393,Z5846,Z1393,Z1393⟩,⟨Z2380,(R Z6830 u94 94),Z2380,Z2380⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7514 u88 88) u94 94),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R Z697 u16 16),Z4924,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1815 u100 100),Z6146,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2655 36),(R (R Z6982 u94 94) u98 98),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3620,(R Z7659 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R Z7830 u116 116),(R u65 Z130 65)⟩,⟨Z986,(R Z5164 u102 102),Z986,Z986⟩,⟨(R u36 Z2042 36),(R Z6466 u92 92),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2961,Z7200,Z2961,Z2961⟩⟩,⟨⟨Z365,Z4360,Z365,Z365⟩,⟨(R u32 Z1190 32),Z5481,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2241,(R Z6720 u94 94),Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R (R Z7400 u88 88) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4742 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1470 u31 31),(R Z5982 u92 92),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2509 49),Z6859,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R Z7533 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),Z4965,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1873,(R Z6222 u116 116),Z1873,Z1873⟩,⟨(R u113 Z2739 113),Z7002,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3710,(R (R Z7690 u94 94) u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4110,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1064,Z5219,Z1064,Z1064⟩,⟨Z2104,(R (R Z6524 u94 94) u116 116),Z2104,Z2104⟩,⟨Z3002,(R Z7236 u92 92),Z3002,Z3002⟩⟩,⟨⟨(R Z404 u88 88),Z4468,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1262 90),(R Z5618 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2321 u47 47),Z6755,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3214,(R (R Z7441 u94 94) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u108 Z595 108),Z4783,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1510,Z6030,Z1510,Z1510⟩,⟨(R u113 Z2536 113),Z6910,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,(R Z7553 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z785 79),(R Z5026 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1928,(R Z6294 u88 88),Z1928,Z1928⟩,⟨(R (R Z2804 u86 86) u102 102),Z7046,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3767,(R Z7711 u94 94),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R Z7750 u98 98),(R u65 Z32 65)⟩,⟨Z948,Z5070,Z948,Z948⟩,⟨Z1977,(R (R Z6358 u88 88) u94 94),Z1977,Z1977⟩,⟨Z2872,(R Z7116 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z262,Z4194,Z262,Z262⟩,⟨(R u22 Z1090 22),Z5289,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2144,Z6588,Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z7274,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z463,(R Z4620 u102 102),Z463,Z463⟩,⟨Z1343,(R Z5797 u102 102),Z1343,Z1343⟩,⟨Z2357,(R Z6802 u88 88),Z2357,Z2357⟩,⟨(R u127 Z3254 127),(R (R (R Z7501 u88 88) u92 92) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4901,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1723 36),Z6098,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2594,(R Z6955 u88 88),Z2594,Z2594⟩,⟨Z3581,(R (R Z7643 u92 92) u98 98),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3992,Z7799,(R u1 Z89 1)⟩,⟨Z974,(R Z5129 u102 102),Z974,Z974⟩,⟨Z2028,(R Z6402 u92 92),Z2028,Z2028⟩,⟨(R u49 Z2921 49),Z7173,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4320,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1171,(R Z5445 u102 102),Z1171,Z1171⟩,⟨(R Z2187 u98 98),Z6696,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3125 63),(R Z7334 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4688,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1402,Z5867,Z1402,Z1402⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6837 u94 94),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3324,(R (R (R Z7519 u88 88) u94 94) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z708,Z4934,Z708,Z708⟩,⟨(R u36 Z1822 36),Z6166,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2666 36),(R Z6986 u94 94),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3639,(R Z7665 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4056,Z7851,(R u36 Z159 36)⟩,⟨Z990,Z5177,Z990,Z990⟩,⟨(R u48 (R u36 Z2048 36) 48),(R (R Z6482 u92 92) u116 116),(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨Z2977,(R Z7206 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z378 u16 16),Z4364,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u22 Z1194 22),Z5491,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u108 Z2284 108),(R Z6728 u116 116),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3194,(R (R Z7408 u88 88) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),Z4755,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R Z5990 u98 98),Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z6881 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,(R Z7538 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z744 79),Z4984,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1896,(R Z6238 u88 88),Z1896,Z1896⟩,⟨Z2750,Z7010,Z2750,Z2750⟩,⟨Z3735,(R (R Z7695 u94 94) u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4122,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1072 u86 86),Z5240,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2110,(R Z6532 u94 94),Z2110,Z2110⟩,⟨(R u90 Z3007 90),(R Z7241 u94 94),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z411 1),Z4484,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1268 90),Z5630,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2329,(R Z6765 u88 88),Z2329,Z2329⟩,⟨Z3224,(R Z7446 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u108 Z606 108),Z4805,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u22 Z1520 22),(R Z6046 u88 88),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2540 113),(R Z6921 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3503,(R (R Z7561 u88 88) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5034,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1932,(R Z6310 u98 98),Z1932,Z1932⟩,⟨(R u63 Z2815 63),Z7062,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3794,(R Z7722 u94 94),Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33833 ok33833)
