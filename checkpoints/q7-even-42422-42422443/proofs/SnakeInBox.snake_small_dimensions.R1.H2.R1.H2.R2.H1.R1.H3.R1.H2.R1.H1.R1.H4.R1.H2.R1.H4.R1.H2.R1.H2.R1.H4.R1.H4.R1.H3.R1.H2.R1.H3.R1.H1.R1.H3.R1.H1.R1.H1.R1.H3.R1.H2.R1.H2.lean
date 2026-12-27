import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s29164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (node (lf 4362346525) (lf 109961632350236) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 1004411578487455764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 801722101559345172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 110510650499207) (lf 1135006070465912884) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142112669538808283150) (lf 8855401024664405458996) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970954113218) (lf 882810542271004722) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846119099) (lf 990899676335603748) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731940489) (lf 702640712344371216) (lf 9731940489) (lf 9731940489)) (node (lf 12349513876) (lf 117661166649416) (lf 12349513876) (lf 12349513876)) (node (lf 12839492374438441861204) (lf 1062964968028889170) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3285391) (lf 8707746009480191049784) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 98964099989528) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 9298239996915272777818) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 945830694041911304) (lf 6912794663) (lf 6912794663)) (lf 3408193))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 98967723868206) (lf 303139) (lf 303139)) (node (lf 972888033719779464) (lf 107764957872164) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007731) (lf 7748515297854340235284) (lf 1007731) (lf 1007731))) (node (node (lf 9597722763) (lf 13423370312) (lf 9597722763) (lf 9597722763)) (node (lf 1581201) (lf 131953610063926) (lf 1581201) (lf 1581201)) (node (lf 47834326425623) (lf 107764957872188) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105000063196) (lf 801731997163995174) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12013723795) (lf 864770298930003984) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 119860592590926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 6567707497755597504520) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 945863679390810172) (lf 3178773) (lf 3178773))) (node (node (lf 51131384569869) (lf 105561169854488) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 74771019038728) (lf 516143) (lf 516143)) (node (lf 16108011720) (lf 1062924286098538504) (lf 16108011720) (lf 16108011720)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 13087408144) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 6863008549512073887796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523139655) (lf 860280998456541222) (lf 44535523139655) (lf 44535523139655)) (node (lf 8120868917) (lf 882796790993436708) (lf 8120868917) (lf 8120868917))) (node (node (lf 86321394720907) (lf 1597560) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816485367955) (lf 12482936890) (lf 102816485367955) (lf 102816485367955)) (node (lf 123159866687688) (lf 122610043617348) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056439) (lf 8707745999584586399782) (lf 2056439) (lf 2056439))) (node (node (lf 99516339626131) (lf 927820693713305616) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023605) (lf 123159932829786) (lf 66524816023605) (lf 66524816023605)) (node (lf 1153045214564941984) (lf 891787497707962376) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490079) (lf 990899676335702084) (lf 3490079) (lf 3490079))) (node (node (lf 990879889489084556) (lf 119852807913496) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 680003) (lf 76972189581324) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 6789149493632830849036) (lf 15772246187) (lf 15772246187)) (lf 3293523))) (node (node (node (lf 13355786375) (lf 10939727896) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380318601250) (lf 864790092555223092) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62128917192777) (lf 122610043371558) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781943) (lf 909828284765110308) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 123158389522528) (lf 13892722831) (lf 13892722831)) (node (lf 3557187621) (lf 119859653066816) (lf 3557187621) (lf 3557187621)) (node (lf 9224371956933029675210) (lf 118760813355082) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034753) (lf 972878686527619122) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 9298239956233342550032) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 9298140911126400680014) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 7231925392399170682888) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 1062970465587003472) (lf 3162419) (lf 3162419))) (node (node (lf 1319055) (lf 8855247889082935050268) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768226848834) (lf 1004423672578670604) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584211051) (lf 882786895388770324) (lf 7584211051) (lf 7584211051)) (lf 3375457)))) (node (node (node (node (lf 90119) (lf 3441009) (lf 90119) (lf 90119)) (node (lf 6509830169) (lf 117658213859356) (lf 6509830169) (lf 6509830169)) (node (lf 44535120453641) (lf 118760074805268) (lf 44535120453641) (lf 44535120453641)) (node (lf 13577380161132323242064) (lf 7231952420594004721684) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 900799099506311300) (lf 1008906383028650038) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452175) (lf 8855446060660679245876) (lf 11745452175) (lf 11745452175)) (node (lf 8929206034056095482002) (lf 97862910869554) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8658067517) (lf 111056043720740) (lf 8658067517) (lf 8658067517))) (node (node (lf 1204243) (lf 98965710602256) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 13422755912) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766813) (lf 122610312216668) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326217) (lf 972888582535069752) (lf 3326217) (lf 3326217))) (node (node (lf 12550627467) (lf 1008906378532012056) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 105012756471820) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892551) (lf 7305793433487435923464) (lf 1892551) (lf 1892551)) (lf 3522881))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 102266258800686) (lf 1368227) (lf 1368227)) (node (lf 12175328513094792527882) (lf 111057050353700) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7718199347) (lf 7748524305053594992660) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 1335380) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1008906380142968886) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 14497079356) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007735) (lf 7748461264554416341030) (lf 1007735) (lf 1007735))) (node (node (lf 14161436819) (lf 7600959357463881646096) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 138552290541646) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 7305577260705321746440) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 111056043720764) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663780156267462668) (lf 13825064984) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 891787499385962504) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 8707854069482969071624) (lf 7315742763) (lf 7315742763)) (lf 3195211))) (node (node (node (lf 10000375941) (lf 1080953530431176720) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 819754096281436212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 860288695038050342) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936103172049109044) (lf 828755793682972708) (lf 13724936103172049109044) (lf 13724936103172049109044))) (node (node (lf 9731940485) (lf 981897981551394894) (lf 9731940485) (lf 9731940485)) (node (lf 6863008549520194945170) (lf 12483231802) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 1062957271447494724) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 801734197529428010) (lf 2023663) (lf 2023663))) (node (node (lf 98966516703378) (lf 9298086833846011674640) (lf 98966516703378) (lf 98966516703378)) (node (lf 4362543129) (lf 131956428636256) (lf 4362543129) (lf 4362543129)) (node (lf 876647) (lf 1062924286098178056) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 990910678431400004) (lf 3260709) (lf 3260709))) (node (node (lf 270359) (lf 1080987063388209176) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 860288693293219852) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 76971183144972) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424599))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 12080283700) (lf 11745452171) (lf 11745452171)) (node (lf 12396716473473078771784) (lf 860288695306485802) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056315) (lf 990893079265738788) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 810727101253746704) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 138551351017536) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 1062960569982378058) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050865) (lf 882803388868755506) (lf 17249050865) (lf 17249050865))) (node (node (lf 84626873552489231146975240) (lf 10469212184) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124557991190806554) (lf 1080977168320561230) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990819) (lf 7231952413996934955016) (lf 1990819) (lf 1990819)) (lf 3359031)) (node (node (lf 1269903) (lf 7379535384781250838556) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 122605478903828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960495) (lf 945837291111481364) (lf 7449960495) (lf 7449960495)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 10469965852) (lf 10805813393) (lf 10805813393)) (node (lf 13490512069) (lf 1062930883168428052) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200723024) (lf 8117396136133673811988) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 1138699) (lf 1008908582051905594) (lf 1138699) (lf 1138699)) (node (lf 16040452239) (lf 864791189650931766) (lf 16040452239) (lf 16040452239)) (node (lf 5704933445) (lf 105015708975160) (lf 5704933445) (lf 5704933445)) (node (lf 68726792364093) (lf 120952453726244) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422740499) (lf 9297969740255699828752) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 963880277192114248) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 1062970465587028060) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3244301) (lf 1062950674377605176) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 864793387331960856) (lf 1286173) (lf 1286173)) (node (lf 11658630518499585720348) (lf 14497079391) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16577781927) (lf 972885280778911752) (lf 16577781927) (lf 16577781927)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 113261375242286) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 14497079332) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315699) (lf 990873288056635412) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 14362894422) (lf 13624500363) (lf 13624500363)) (node (lf 92484965266054652776169490) (lf 105565599039546) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116164807) (lf 129755190755388) (lf 135804116164807) (lf 135804116164807)) (node (lf 974943) (lf 882796790993616934) (lf 974943) (lf 974943))) (node (node (lf 29139004497941) (lf 113259361976336) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543159) (lf 16107044948) (lf 4362543159) (lf 4362543159)) (node (lf 12987084341976450695200) (lf 972858892499451912) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490073) (lf 129749620490300) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230797) (lf 15033171992) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601568) (lf 945830694914506760) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040960235) (lf 801717702841630732) (lf 16040960235) (lf 16040960235)) (lf 3490127))) (node (node (node (lf 1105927) (lf 105564055535640) (lf 1105927) (lf 1105927)) (node (lf 3825508361) (lf 837768492375031860) (lf 3825508361) (lf 3825508361)) (node (lf 1071978770998018190) (lf 882796792805621798) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023543) (lf 828760191729549348) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 123156241842260) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 9298167921729048674362) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 1004418178912763974) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445859000902036996286) (lf 882798990822244394) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237015) (lf 1134986279256752144) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 138554572243056) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892581) (lf 972868788104249352) (lf 1892581) (lf 1892581)) (node (lf 3424553) (lf 1062968272603676742) (lf 3424553) (lf 3424553))) (node (node (lf 221199) (lf 95667980976156) (lf 221199) (lf 221199)) (node (lf 97926681115941660810297348) (lf 891789698409218060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1639378441399517284) (lf 118756651696140) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3391835))) (node (node (node (lf 1140924423) (lf 963877533110681628) (lf 1140924423) (lf 1140924423)) (node (lf 1400973) (lf 131953475846196) (lf 1400973) (lf 1400973)) (node (lf 50033618231379) (lf 93464864358442) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599027) (lf 14496006180) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361882121) (lf 79170474541072) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094074917) (lf 8043744292016778559552) (lf 4094074917) (lf 4094074917)) (node (lf 53332555816989) (lf 120952655151184) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248952513) (lf 101160438956088) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330428900450345598984) (lf 11677319192) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260044443) (lf 1008926169741606996) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 7748461248061741924360) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 1564823) (lf 8855274910680699322396) (lf 1564823) (lf 1564823)) (node (lf 127008023060679) (lf 860285395295158292) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194343) (lf 747678906030800916) (lf 16175194343) (lf 16175194343)) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 15100813457) (lf 8855446047466539712540) (lf 15100813457) (lf 15100813457)) (node (lf 13490512009) (lf 105015708942372) (lf 13490512009) (lf 13490512009)) (node (lf 1974509) (lf 81369229656084) (lf 1974509) (lf 1974509))) (node (node (lf 2885804043) (lf 13087801408) (lf 2885804043) (lf 2885804043)) (node (lf 1433745) (lf 113261912113206) (lf 1433745) (lf 1433745)) (node (lf 51132995510293) (lf 945860937456959544) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153060609606910172) (lf 120960775323684) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10134659219) (lf 7084387473004291375120) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 9298140907827865796680) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 6789032397843495747592) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 1062968271664152632) (lf 3457297) (lf 3457297))) (node (node (lf 33537319477261) (lf 927847081589604376) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564735) (lf 105012487553032) (lf 1564735) (lf 1564735)) (node (lf 131956832239816) (lf 909801896888844296) (lf 131956832239816) (lf 131956832239816)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 1335363) (lf 2483134469) (lf 2483134469)) (node (lf 30239724199943) (lf 131953073193006) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053955576127045770) (lf 120952655151140) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389550133) (lf 990910675210174484) (lf 8389550133) (lf 8389550133))) (node (node (lf 1206973497100812292) (lf 15033983072) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 92487031319406406267060242) (lf 9298023806540972556346) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798002144061571222) (lf 107758515519556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105591) (lf 1062940778772791334) (lf 2105591) (lf 2105591))) (node (node (lf 83418980840616371656237074) (lf 123154966773776) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8120639543) (lf 123159664394326) (lf 8120639543) (lf 8120639543)) (node (lf 123709890961569) (lf 801715503818375176) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490077) (lf 909834882237677636) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 981897974504865816) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231119008) (lf 1004423672310235144) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 76971182948364) (lf 16040943819) (lf 16040943819)) (lf 3342673))) (node (node (node (lf 4765048839) (lf 1597464) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 105565196386356) (lf 1400875) (lf 1400875)) (node (lf 44535523123217) (lf 105014501179430) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986667575) (lf 118759201587236) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 1008926176385433690) (lf 5301739535) (lf 5301739535)) (node (lf 3825639475) (lf 9298059838636526469184) (lf 3825639475) (lf 3825639475)) (node (lf 121510733373595) (lf 1004423676470984774) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067553) (lf 1062942977796210730) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838675991) (lf 8855446040869469945872) (lf 5838675991) (lf 5838675991)) (node (lf 12416630964) (lf 1008919572671791182) (lf 12416630964) (lf 12416630964)) (node (lf 1876131) (lf 7231889363602151653384) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 118761349333072) (lf 3244331) (lf 3244331))) (node (node (lf 778255) (lf 7084360458003596869660) (lf 778255) (lf 778255)) (node (lf 1026930679425286276) (lf 1004418175020449804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980517101) (lf 747678904554389524) (lf 16980517101) (lf 16980517101)) (lf 3244381))) (node (node (node (lf 40133852274697) (lf 13087653934) (lf 40133852274697) (lf 40133852274697)) (node (lf 15839084684) (lf 981883680853753908) (lf 15839084684) (lf 15839084684)) (node (lf 102158438020455122562727954) (lf 1062942977796333610) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315739) (lf 909834881834975268) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035389081661512712200) (lf 6641530507245635469328) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101167217918100) (lf 9298167925027583557696) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725987057749) (lf 118761349439570) (lf 68725987057749) (lf 68725987057749)) (node (lf 3187075) (lf 882806687403638840) (lf 3187075) (lf 3187075))) (node (node (lf 6107144219) (lf 12080021528) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998013082) (lf 981902374564741206) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6778560549) (lf 882780298319200264) (lf 6778560549) (lf 6778560549)) (lf 3244349)) (node (node (lf 8191210140627507527822) (lf 105563585773596) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 122605479100436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943791) (lf 972868788909555732) (lf 16040943791) (lf 16040943791)) (lf 3178861))))) (node (node (node (node (node (lf 90117) (lf 3342701) (lf 90117) (lf 90117)) (node (lf 6509830173) (lf 9298059818845317169180) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 1004413777510744084) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 7231925398996240449556) (lf 1974385) (lf 1974385))) (node (node (lf 110510650499205) (lf 12215148598) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567594852366) (lf 9298122882434240004148) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 882803389875388466) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298289549712696230074) (lf 1062957271447273508) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805715085) (lf 9297861653864642740240) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 119860189937736) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861148) (lf 1062972121699680338) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3293443) (lf 891813886658396216) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 1135006070465789976) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 1080987063925211232) (lf 33539064504349) (lf 33539064504349)) (node (lf 13208400242012120989734) (lf 118756383096840) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3440961))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 810743596075876398) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 107758515421220) (lf 1663051) (lf 1663051)) (node (lf 942163) (lf 972885281584218132) (lf 942163) (lf 942163))) (node (node (lf 10403029131) (lf 1008916278633300040) (lf 10403029131) (lf 10403029131)) (node (lf 1974465) (lf 12214796342) (lf 1974465) (lf 1974465)) (node (lf 12618104422856248672278) (lf 107758515421244) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140754468831452) (lf 828753594928267302) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 14161207443) (lf 864770301345923088) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 123159127523406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 6789068426640514777096) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 118760409694268) (lf 3277077) (lf 3277077))) (node (node (lf 85837127537679366701088780) (lf 1135012667535654936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 105012487749640) (lf 1581247) (lf 1581247)) (node (lf 16107995336) (lf 8117513223126915891208) (lf 16107995336) (lf 16107995336)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 107212048072720) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652258) (lf 7084369478396991160372) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100949364644900102929465358) (lf 1004396186532397094) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389304373) (lf 91264834125860) (lf 8389304373) (lf 8389304373))) (node (node (lf 9731940491) (lf 16912769148) (lf 9731940491) (lf 9731940491)) (node (lf 133603213615283) (lf 117660227125306) (lf 133603213615283) (lf 133603213615283)) (node (lf 15034163414) (lf 990899676537126980) (lf 15034163414) (lf 15034163414)) (node (lf 2056431) (lf 118758396526630) (lf 2056431) (lf 2056431))) (node (node (lf 99516339626117) (lf 8265069165716397735952) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639449) (lf 131956025983066) (lf 3825639449) (lf 3825639449)) (node (lf 1153045214564909216) (lf 74772159692808) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522847) (lf 1062957271447371844) (lf 3522847) (lf 3522847))) (node (node (lf 990878240020267148) (lf 8053751832) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 860278797688422412) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 7231925394598193938444) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342675))) (node (node (node (lf 11208351879) (lf 878301993364799516) (lf 11208351879) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 9298023803242437673012) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750363153) (lf 1004423674323501094) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577650871) (lf 101160438923300) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 1135030262339436640) (lf 11745222795) (lf 11745222795)) (node (lf 3557187605) (lf 123158187999296) (lf 3557187605) (lf 3557187605)) (node (lf 8191345281055680184474) (lf 118760812568650) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969249) (lf 882803388063383602) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429905047) (lf 810733698323546136) (lf 14429905047) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 8855446074954330406990) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990891) (lf 801715505831755784) (lf 1990891) (lf 1990891)) (node (lf 3227955) (lf 990910679370924114) (lf 3227955) (lf 3227955))) (node (node (lf 1564833) (lf 9297969746852769595420) (lf 1564833) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 1062926485121916940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 891794094777729044) (lf 7584211047) (lf 7584211047)) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 4362346513) (lf 119857237147676) (lf 4362346513) (lf 4362346513)) (node (lf 44535120437257) (lf 118757188689940) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657395039200723052) (lf 828743700665794580) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 109960357789828) (lf 1008913531129298998) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452267) (lf 9298167918430513791028) (lf 16040452267) (lf 16040452267)) (node (lf 51132995625029) (lf 122607492530226) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389501021) (lf 118760812396580) (lf 8389501021) (lf 8389501021))) (node (node (lf 1543675923) (lf 810727103401459728) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 138551887888456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218653) (lf 129756869156972) (lf 139103322218653) (lf 139103322218653)) (node (lf 3440907) (lf 945857082321141816) (lf 3440907) (lf 3440907))) (node (node (lf 14698111115) (lf 1080963973643681816) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311925) (lf 105013293342740) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892519) (lf 7453367386077380771848) (lf 1892519) (lf 1892519)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 9297996778346138517550) (lf 1400995) (lf 1400995)) (node (lf 12175328519691862294538) (lf 6375997476) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 7748542319452104507412) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 688195) (lf 13624270987) (lf 13624270987)) (node (lf 32439150206995) (lf 1080963974181027894) (lf 32439150206995) (lf 32439150206995)) (node (lf 119311441748119) (lf 14967046204) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007727) (lf 972878685722312742) (lf 1007727) (lf 1007727))) (node (node (lf 7748434236364146507923) (lf 900799095949033488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 14362001492) (lf 3825655861) (lf 3825655861)) (node (lf 1843297) (lf 7453151213295266594824) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 115454224498748) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736230924) (lf 688152) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 909801897895477256) (lf 1581121) (lf 1581121)) (node (lf 7449960491) (lf 666609713080860684) (lf 7449960491) (lf 7449960491)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 107212852920344) (lf 13221601413) (lf 13221601413)) (node (lf 3825524773) (lf 9297978767246163886132) (lf 3825524773) (lf 3825524773)) (node (lf 1071978770998051014) (lf 105014501015590) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724918085474065219636) (lf 882798990016725028) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 10537279629) (lf 1080977171206242382) (lf 10537279629) (lf 10537279629)) (node (lf 8929061901273753084066) (lf 138550948364346) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398278219) (lf 909835982755938374) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 7231952432688632627242) (lf 2023615) (lf 2023615))) (node (node (lf 98966046916740) (lf 981863889644453904) (lf 98966046916740) (lf 98966046916740)) (node (lf 8120705081) (lf 15033368672) (lf 8120705081) (lf 8120705081)) (node (lf 942183) (lf 747672308961034248) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 1062968272469459012) (lf 3309861) (lf 3309861))) (node (node (lf 270351) (lf 123153356161048) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 105012756185100) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408036) (lf 882782498147827724) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (node (lf 12550758539) (lf 117659824472116) (lf 12550758539) (lf 12550758539)) (node (lf 12396644407632502259728) (lf 105014769451050) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389615707) (lf 1062950674377408548) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892968591) (lf 864770297587499024) (lf 13892968591) (lf 13892968591)) (node (lf 3825639461) (lf 8043708263219759530048) (lf 3825639461) (lf 3825639461)) (node (lf 1810525) (lf 115455096930384) (lf 1810525) (lf 1810525)) (node (lf 17249050849) (lf 972885283597484082) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330320810210796666888) (lf 1008892084880637976) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 102816351084699) (lf 9298239990318203011150) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 7305739390291907379208) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567)) (node (node (lf 1564827) (lf 102265050841116) (lf 1564827) (lf 1564827)) (node (lf 118211393167559) (lf 860278798225293332) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927727) (lf 118757188206612) (lf 7449927727) (lf 7449927727)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 138548935098396) (lf 12953329821) (lf 12953329821)) (node (lf 110514274869385) (lf 105014500835364) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657395039200706640) (lf 882786895388966932) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 1006739467) (lf 12885426211) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 864791192066850870) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 882810542673657912) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672121417788) (lf 129749620490276) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3422773267) (lf 100065222246416) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957911) (lf 981894675970031688) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232520860) (lf 1062972122370768988) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293453) (lf 972892980581646392) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 12482723864) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658900736126696767540) (lf 120959097626716) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15503777959) (lf 8117450172732132589576) (lf 15503777959) (lf 15503777959)) (lf 3260741))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 3691372583) (lf 11677630510) (lf 3691372583) (lf 3691372583)) (node (lf 129206509461643) (lf 14496292900) (lf 129206509461643) (lf 129206509461643)) (node (lf 16309182643) (lf 1062930883168305172) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 14631067738) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319406406334308386) (lf 864793388674187322) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 118211661586583) (lf 129749620613180) (lf 118211661586583) (lf 118211661586583)) (node (lf 909407) (lf 91264834306086) (lf 909407) (lf 909407))) (node (node (lf 46731190542357) (lf 9664364560) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558553) (lf 983124) (lf 35737953558553) (lf 35737953558553)) (node (lf 106390194929471084095471648) (lf 8117233999950018412552) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522841) (lf 118761349333052) (lf 3522841) (lf 3522841))) (node (node (lf 88521223348365) (lf 16107044888) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705568800) (lf 118756383383560) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846266603) (lf 828739301008506892) (lf 16846266603) (lf 16846266603)) (lf 3178833))) (node (node (node (lf 2617319431) (lf 286744) (lf 2617319431) (lf 2617319431)) (node (lf 162731479318564) (lf 8264979113515059462196) (lf 162731479318564) (lf 162731479318564)) (node (lf 8781650092016033906830) (lf 891817740720455718) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147495) (lf 97860561813540) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973579) (lf 123158389325908) (lf 1140973579) (lf 1140973579)) (node (lf 1482805) (lf 1135009369001230394) (lf 1482805) (lf 1482805)) (node (lf 138003542139091) (lf 118760544133190) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 972885283060613162) (lf 2105473) (lf 2105473))) (node (node (lf 1677910035) (lf 8265105194513416765456) (lf 1677910035) (lf 1677910035)) (node (lf 105565532897460) (lf 16912449656) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925349) (lf 8707610875103090622472) (lf 1925349) (lf 1925349)) (node (lf 3457321) (lf 118760812445770) (lf 3457321) (lf 3457321))) (node (node (lf 778267) (lf 7600842270470639566876) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 76972189941772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441600868452) (lf 1062926485121794060) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3440987))) (node (node (node (lf 1140924421) (lf 981891931620196380) (lf 1140924421) (lf 1140924421)) (node (lf 1941675) (lf 12080578612) (lf 1941675) (lf 1941675)) (node (lf 102158438020456222141603906) (lf 1004418177033715754) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599019) (lf 120952453562404) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035172900632860393480) (lf 1008885487810838544) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4094074901) (lf 8265105220901695832128) (lf 4094074901) (lf 4094074901)) (node (lf 68725718605909) (lf 122610311200848) (lf 68725718605909) (lf 68725718605909)) (node (lf 17248821441) (lf 118759604322360) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330428900450345582600) (lf 1008901980485435416) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 855786745484361882) (lf 1080983764853276756) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693605) (lf 972878683709046792) (lf 7315693605) (lf 7315693605)) (lf 3440955)) (node (node (lf 1826967) (lf 837755300651417628) (lf 1826967) (lf 1826967)) (node (lf 118210990497927) (lf 860288693830090772) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194319) (lf 7231871355800711905300) (lf 16175194319) (lf 16175194319)) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 15101075617) (lf 9298167905236374257692) (lf 15101075617) (lf 15101075617)) (node (lf 14564270277) (lf 12818284580) (lf 14564270277) (lf 14564270277)) (node (lf 2105585) (lf 118757188403220) (lf 2105585) (lf 2105585))) (node (node (lf 5033287691) (lf 1008911880586788928) (lf 5033287691) (lf 5033287691)) (node (lf 1974447) (lf 12214501430) (lf 1974447) (lf 1974447)) (node (lf 6241820693) (lf 118760075100216) (lf 6241820693) (lf 6241820693)) (node (lf 140754468946156) (lf 129756868476964) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10403094675) (lf 102264245534736) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 8855446071655795523656) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 630578718649188360) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 8707854095871248138296) (lf 3490065) (lf 3490065))) (node (node (lf 33537050976269) (lf 105558753935384) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 74773166325768) (lf 532543) (lf 532543)) (node (lf 16108011748) (lf 945830694042075144) (lf 16108011748) (lf 16108011748)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 123156241842243) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 11677925422) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173196812426) (lf 122610311200804) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389599317) (lf 1062968269248233492) (lf 8389599317) (lf 8389599317))) (node (node (lf 1206980094371930122) (lf 16107462768) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102816619602099) (lf 109963645616186) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061472918) (lf 945863686705791044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105583) (lf 882796791798988838) (lf 2105583) (lf 2105583))) (node (node (lf 83418980840614172431630340) (lf 131951059927056) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 131955757547606) (lf 66524279136281) (lf 66524279136281)) (node (lf 1153045214564942040) (lf 828737101985251336) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359007) (lf 972888583340376132) (lf 3359007) (lf 3359007))) (node (node (lf 720662262378037388) (lf 1008919572671741976) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 565315) (lf 1062924286098661384) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 945832893064970252) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 9597689991) (lf 13086916632) (lf 9597689991) (lf 9597689991)) (node (lf 32438747488267) (lf 864790090139303988) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192783) (lf 945860936248999974) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880279) (lf 101159096746020) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 1080987066810892384) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834789) (lf 113262583201856) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407855819) (lf 1062958370959122502) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 1062968270724628522) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159251) (lf 1008885489422041104) (lf 12282159251) (lf 12282159251)) (node (lf 12886417590) (lf 1080977167783460942) (lf 12886417590) (lf 12886417590)) (node (lf 1925351) (lf 765686708812726280) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 1062964968028782672) (lf 3359023) (lf 3359023))) (node (node (lf 86441664369572614215221262) (lf 98966515908636) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 118760074739724) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980484325) (lf 801722100888141844) (lf 16980484325) (lf 16980484325)) (lf 3277149))) (node (node (node (lf 4899086345) (lf 107214061338670) (lf 4899086345) (lf 4899086345)) (node (lf 1433647) (lf 1008905279020630068) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 860288695843356722) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315707) (lf 107757508788260) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956877) (lf 6862891436130552741904) (lf 9731956877) (lf 9731956877)) (node (lf 12349513906) (lf 1080969471739166784) (lf 12349513906) (lf 12349513906)) (node (lf 53332555767837) (lf 122610043732050) (lf 53332555767837) (lf 53332555767837)) (node (lf 3219847) (lf 7748515317645549535288) (lf 3219847) (lf 3219847))) (node (node (lf 6107389979) (lf 98961684070424) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 9298140915524447191126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941733) (lf 891787497708158984) (lf 1941733) (lf 1941733)) (lf 3277117)) (node (node (lf 1318945) (lf 8265006121918684200988) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 882810540257738772) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911055) (lf 8117315071340380995604) (lf 16040911055) (lf 16040911055)) (lf 3195245))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 113260167282716) (lf 2214797329) (lf 2214797329)) (node (lf 44535120453701) (lf 81370236452884) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856946257) (lf 801722102901522452) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79174032212100) (lf 13087719478) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142328850567594819598) (lf 8265123228703135580212) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 1004411580500721714) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2072701) (lf 108857020432420) (lf 2072701) (lf 2072701))) (node (node (lf 10805715081) (lf 6641611572038928285712) (lf 10805715081) (lf 10805715081)) (node (lf 31339772796967) (lf 123158724870216) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 120960776134748) (lf 139103322218715) (lf 139103322218715)) (node (lf 3318163) (lf 972886383511781432) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 864791188308672536) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 9298240000213807661152) (lf 68723570860085) (lf 68723570860085)) (node (lf 1958119) (lf 990866690986704904) (lf 1958119) (lf 1958119)) (lf 3473729))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 8264952088618760306734) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 108858027065380) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 942131) (lf 8117450179329202356244) (lf 942131) (lf 942131))) (node (node (lf 11476770955) (lf 13825761358) (lf 11476770955) (lf 11476770955)) (node (lf 1974417) (lf 138550679928886) (lf 1974417) (lf 1974417)) (node (lf 12618104422856248573974) (lf 6375997500) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056879) (lf 7231952430489609371686) (lf 1056879) (lf 1056879))) (node (node (lf 12013756563) (lf 9298023783451228373008) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 131955220676686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 666607515668217864) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 990899676335603772) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280084) (lf 13422362648) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 122604673794056) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 990910674404868104) (lf 1925227) (lf 1925227)) (lf 3424585))) (node (node (node (lf 10000343173) (lf 981891930814890000) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 100067638165556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 860285396503117862) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172049240148) (lf 118758396182564) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 10537246859) (lf 16913031292) (lf 10537246859) (lf 10537246859)) (node (lf 133603213631667) (lf 123157785346106) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564376776) (lf 1004423676336767044) (lf 14564376776) (lf 14564376776)) (node (lf 2056415) (lf 1062940778772955174) (lf 2056415) (lf 2056415))) (node (node (lf 810733704834072708) (lf 8855364976076177129488) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639541) (lf 14630715482) (lf 8120639541) (lf 8120639541)) (node (lf 876645) (lf 945830694041714696) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 972892981386952772) (lf 3178789) (lf 3178789))) (node (node (lf 990879889489035404) (lf 981902372551442456) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630403) (lf 860285394758287372) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 828739302619283468) (lf 1941613) (lf 1941613)) (lf 3359063))) (node (node (node (lf 13355835527) (lf 900827138327379996) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 109963242962996) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843385361) (lf 1062954526560845862) (lf 62127843385361) (lf 62127843385361)) (node (lf 1112522164304265398) (lf 945857082320945188) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13892706443) (lf 131954482544752) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286629) (lf 131954281152576) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675162) (lf 122610043666506) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969217) (lf 97861904072754) (lf 8657969217) (lf 8657969217))) (node (node (lf 963870385950048390) (lf 837755296490422296) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 1008919574282502222) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 7748434226463977652232) (lf 1925283) (lf 1925283)) (node (lf 3309875) (lf 1062970472834891868) (lf 3309875) (lf 3309875))) (node (node (lf 1826977) (lf 100066027552796) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 105013292859412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 909808493555646484) (lf 7584211023) (lf 7584211023)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 123155772080156) (lf 6509830161) (lf 6509830161)) (node (lf 1477224663142154248) (lf 990873288258060308) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1657386792662171728) (lf 7748461254658811691028) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 109960827576454) (lf 12483584058) (lf 109960827576454) (lf 109960827576454)) (node (lf 11745419407) (lf 102266795671606) (lf 11745419407) (lf 11745419407)) (node (lf 6241820755) (lf 118760075051058) (lf 6241820755) (lf 6241820755)) (node (lf 8389500989) (lf 115454224498724) (lf 8389500989) (lf 8389500989))) (node (node (lf 3422724115) (lf 8264952072126085890064) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 8265069196502723313736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553499295962) (lf 129756868477023) (lf 138553499295962) (lf 138553499295962)) (node (lf 3178765) (lf 118759604486200) (lf 3178765) (lf 3178765))) (node (node (lf 14698373275) (lf 100063611633688) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 107764958093380) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 882780299124572168) (lf 16040911047) (lf 16040911047)) (lf 3178821))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 105564793733166) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 115461539381284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 945837291111841812) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 1597524) (lf 11476885643) (lf 11476885643)) (node (lf 32439284424723) (lf 1135007169977974838) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804250415303) (lf 120952655151164) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007711) (lf 8117396146029278461990) (lf 1007711) (lf 1007711))) (node (node (lf 1220629) (lf 8265042144118633463824) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 14630469716) (lf 31339772813337) (lf 31339772813337)) (node (lf 12987084341976450695248) (lf 666607517010395144) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3424537) (lf 14496170044) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 14362001432) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806208975238779568160) (lf 74773166686216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255266859) (lf 666609714691473420) (lf 8255266859) (lf 8255266859)) (lf 3293515))) (node (node (node (lf 13221666949) (lf 98959536447512) (lf 13221666949) (lf 13221666949)) (node (lf 2617548809) (lf 7084387492795500675124) (lf 2617548809) (lf 2617548809)) (node (lf 999912930287337614) (lf 122606687060006) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936099872574701620) (lf 909820588183601188) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 10537246853) (lf 117660831105108) (lf 10537246853) (lf 10537246853)) (node (lf 8929043885775664726162) (lf 1135009369000935482) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357961242) (lf 108858027147334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 828755795293700138) (lf 1958111) (lf 1958111))) (node (node (lf 810733704834072708) (lf 1008885487811330064) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023577) (lf 138553498501216) (lf 66524816023577) (lf 66524816023577)) (node (lf 942187) (lf 7231871349203642138632) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 118760544010310) (lf 3326245) (lf 3326245))) (node (node (lf 778273) (lf 131949449314328) (lf 778273) (lf 778273)) (node (lf 11953940565910847266882) (lf 882810539720867852) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1639371844329750628) (lf 7748515293456293724172) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3539287))) (node (node (node (lf 7305658333200028598407) (lf 13087506460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 119858847760436) (lf 15772115115) (lf 15772115115)) (node (lf 12396716473473078722576) (lf 882810541734133802) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389615675) (lf 107756703416356) (lf 8389615675) (lf 8389615675))) (node (node (lf 7600842263877932630150) (lf 9663873040) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825639445) (lf 927847084408291392) (lf 3825639445) (lf 3825639445)) (node (lf 53332555817045) (lf 14496292944) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050817) (lf 1062947375842721842) (lf 17249050817) (lf 17249050817))) (node (node (lf 10330428900450345598996) (lf 1134992876326060056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 981902372551442516) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 7453313342881852227592) (lf 1876069) (lf 1876069)) (lf 3506487)) (node (node (lf 1826971) (lf 837755298235498524) (lf 1826971) (lf 1826971)) (node (lf 127007486189767) (lf 860280997248581652) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449731119) (lf 990873288056274964) (lf 7449731119) (lf 7449731119)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3228021) (lf 1335429) (lf 1335429)) (node (lf 15100813469) (lf 8043708243428550230044) (lf 15100813469) (lf 15100813469)) (node (lf 14564270279) (lf 105014769303588) (lf 14564270279) (lf 14564270279)) (node (lf 16175194349) (lf 891794094777925652) (lf 16175194349) (lf 16175194349))) (node (node (lf 2885787659) (lf 12886237248) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 9298023804341949300790) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933397) (lf 882806688410271800) (lf 5704933397) (lf 5704933397)) (node (lf 139105067180253) (lf 118761349333028) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5570453523) (lf 8264961079325340647440) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 1008916274136907848) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553297944732) (lf 5460866824533992112136) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326221) (lf 8117513249515194957880) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 1135009369000722456) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658900734477227950108) (lf 860268901815189512) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16175128777) (lf 8707745983091911983112) (lf 16175128777) (lf 16175128777)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 3691307015) (lf 117659421818926) (lf 3691307015) (lf 3691307015)) (node (lf 1053962173398212802) (lf 14967046180) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1126035163082014898) (lf 972892978165727252) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1155085) (lf 14631329882) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 8265006138411358617658) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 891820484734795844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138689183988937637950) (lf 118758396362790) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 46732801155093) (lf 117657408552976) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023607) (lf 16912449620) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450596896) (lf 8707529810309797806088) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3391773) (lf 972886384317087812) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682645) (lf 983064) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526433) (lf 122610043125768) (lf 12953526433) (lf 12953526433)) (node (lf 15906726091) (lf 76969840771084) (lf 15906726091) (lf 15906726091)) (lf 3211601))) (node (node (node (lf 4764803079) (lf 1335320) (lf 4764803079) (lf 4764803079)) (node (lf 162731479318536) (lf 8855274923874838855732) (lf 162731479318536) (lf 162731479318536)) (node (lf 53331750412361) (lf 909832139229970470) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147479) (lf 882803388063301668) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973575) (lf 981902379597906006) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286643) (lf 109964048269376) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439131) (lf 122610043633734) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067577) (lf 972888581595545642) (lf 8658067577) (lf 8658067577))) (node (node (lf 1677910023) (lf 981863891657768976) (lf 1677910023) (lf 1677910023)) (node (lf 105565532897460) (lf 963883575726997582) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990885) (lf 6789167505832317108232) (lf 1990885) (lf 1990885)) (node (lf 3506473) (lf 1062960569982255178) (lf 3506473) (lf 3506473))) (node (node (lf 188431) (lf 6715425576528734748700) (lf 188431) (lf 188431)) (node (lf 125357748953282) (lf 945860934504169484) (lf 125357748953282) (lf 125357748953282)) (node (lf 16980484331) (lf 972892977628856332) (lf 16980484331) (lf 16980484331)) (lf 3490139))) (node (node (node (lf 1677795333) (lf 1008913529384468508) (lf 1677795333) (lf 1677795333)) (node (lf 15906201741) (lf 138550545711156) (lf 15906201741) (lf 15906201741)) (node (lf 102157552558725185994768402) (lf 118760074985514) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599003) (lf 129749620326436) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035389073414974177288) (lf 1080943082922508304) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3557072917) (lf 8855446067257749012544) (lf 3557072917) (lf 3557072917)) (node (lf 51133398294557) (lf 129749620613200) (lf 51133398294557) (lf 51133398294557)) (node (lf 1157563658807279808) (lf 990893079265771576) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1269787) (lf 819754091852234776) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 1080987063388209236) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 827461) (lf 8117396129536604045320) (lf 827461) (lf 827461)) (lf 3506491)) (node (node (lf 1564815) (lf 9297996768450533867548) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 105013293056020) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194287) (lf 747678907372978196) (lf 16175194287) (lf 16175194287)) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 1008911880453062800) (lf 1134992876326813724) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490495625) (lf 6375833636) (lf 13490495625) (lf 13490495625)) (node (lf 1990771) (lf 1062930883168141332) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 1080969474624847936) (lf 5033517067) (lf 5033517067)) (node (lf 12953444497) (lf 117659958689846) (lf 12953444497) (lf 12953444497)) (node (lf 5704818709) (lf 122610043519032) (lf 5704818709) (lf 5704818709)) (node (lf 140754468946140) (lf 7231889380094826070054) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12013707411) (lf 9297996761853464100880) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 13825114190) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 7231754255613330292744) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 891820483057057852) (lf 3522833) (lf 3522833))) (node (node (lf 51129237020685) (lf 1008911876090232856) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 860278797419986952) (lf 516155) (lf 516155)) (node (lf 131956832239816) (lf 118756383260680) (lf 131956832239816) (lf 131956832239816)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 878287698908119056) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 138550143057966) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 129755190755364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389599285) (lf 828753594659684388) (lf 8389599285) (lf 8389599285))) (node (node (lf 1206980094170578948) (lf 16107724912) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 100617462112403) (lf 9298059835337991585850) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 945863680263340100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 7748515307749944885286) (lf 2105567) (lf 2105567))) (node (node (lf 83418980840616371454885892) (lf 9664659472) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 14362280022) (lf 4362543157) (lf 4362543157)) (node (lf 1013431976714764448) (lf 74770817515528) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408159) (lf 945863679390908484) (lf 3408159) (lf 3408159))) (node (node (lf 8117288054694580748428) (lf 1080977167783411736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 860268902083624972) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 118756651335692) (lf 16846250187) (lf 16846250187)) (lf 3227987))) (node (node (node (lf 10134560903) (lf 123156241842200) (lf 10134560903) (lf 10134560903)) (node (lf 58827831894059) (lf 8265006135112823734324) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412305) (lf 1004418176765280294) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880247) (lf 882806686598234148) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956875) (lf 1080987068958376032) (lf 9731956875) (lf 9731956875)) (node (lf 4094074931) (lf 12885590080) (lf 4094074931) (lf 4094074931)) (node (lf 120410684874907) (lf 111057050402890) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034801) (lf 828760191998033970) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642899) (lf 9298167898639304491024) (lf 14429642899) (lf 14429642899)) (node (lf 12886417588) (lf 9298122896727891165262) (lf 12886417588) (lf 12886417588)) (node (lf 1990887) (lf 6789203534629336137736) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 120960775323728) (lf 3440943) (lf 3440943))) (node (node (lf 1319067) (lf 7896017197248293535772) (lf 1319067) (lf 1319067)) (node (lf 125357547602052) (lf 122610043158540) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135039063399416036) (lf 828743699055018004) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293533))) (node (node (node (lf 4899151881) (lf 1008901984982138926) (lf 4899151881) (lf 4899151881)) (node (lf 25841409253391) (lf 1080962874132299828) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 105015306321970) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250203) (lf 945863679390810148) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956873) (lf 7084252365015470014480) (lf 9731956873) (lf 9731956873)) (node (lf 101167217918100) (lf 113263120072776) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725987057693) (lf 990907379560972370) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227907) (lf 972885284000137272) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 1008905279020367896) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 1008923972329013334) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876165) (lf 909801896486076424) (lf 1876165) (lf 1876165)) (lf 3350935)) (node (node (lf 2214830105) (lf 8855301932278463594524) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 882786897200971796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 765693304540315668) (lf 16040911023) (lf 16040911023)) (lf 3244397))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (node (lf 4362346521) (lf 10469670940) (lf 4362346521) (lf 4362346521)) (node (lf 40136939708425) (lf 945837291984273428) (lf 40136939708425) (lf 40136939708425)) (node (lf 70926084186193) (lf 828743699323617300) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 900799099506311300) (lf 107214598209590) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 9298140896832749518900) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970752647314) (lf 1004413779524010034) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8658067565) (lf 118760543928356) (lf 8658067565) (lf 8658067565))) (node (node (lf 720655664502898824) (lf 95667175669776) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 30239992635415) (lf 131954818023496) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890977949) (lf 120960775348316) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326211) (lf 8707755016679445807160) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 12214255640) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 105012488036360) (lf 68723570860061) (lf 68723570860061)) (node (lf 2023655) (lf 1062924286098374664) (lf 2023655) (lf 2023655)) (lf 3506497))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 9297969756748374245422) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 111063492804644) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255332403) (lf 891794095449096212) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 13826023502) (lf 13624254603) (lf 13624254603)) (node (lf 131954281660560) (lf 8043708257722201391158) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748167) (lf 122609640030268) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056863) (lf 828753596270444582) (lf 1056863) (lf 1056863))) (node (node (lf 14161240211) (lf 109960827043856) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 13825409102) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 7231790284410349322248) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 108857020432444) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736280076) (lf 109956800512024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 882780300131205128) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 1062968268442927112) (lf 7315742795) (lf 7315742795)) (lf 3162443))) (node (node (node (lf 13221568645) (lf 1008895936393117712) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 819754093865517108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813078204559) (lf 1004400584578973734) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172049240116) (lf 1062940778772611108) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 86321394720901) (lf 113262784577614) (lf 86321394720901) (lf 86321394720901)) (node (lf 133603213598867) (lf 131953878499386) (lf 133603213598867) (lf 133603213598867)) (node (lf 15034163400) (lf 1062957277017636932) (lf 15034163400) (lf 15034163400)) (node (lf 2056383) (lf 1062968270456193062) (lf 2056383) (lf 2056383))) (node (node (lf 85771907383428) (lf 927820696129224720) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279119897) (lf 138553095848026) (lf 66524279119897) (lf 66524279119897)) (node (lf 942181) (lf 118756382900232) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 8117513256112264724548) (lf 3227941) (lf 3227941))) (node (node (lf 270363) (lf 1008923970718318616) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 1004400582834143244) (lf 1663171) (lf 1663171)) (node (lf 68727060930667) (lf 972878683977482252) (lf 68727060930667) (lf 68727060930667)) (lf 3408215))) (node (node (node (lf 11208417415) (lf 10469269532) (lf 11208417415) (lf 11208417415)) (node (lf 12550791339) (lf 113261777895476) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192721) (lf 1004400584847409194) (lf 62128917192721) (lf 62128917192721)) (node (lf 1693423836756623416) (lf 118759604289572) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 11745222791) (lf 702640708586242064) (lf 11745222791) (lf 11745222791)) (node (lf 4094107701) (lf 12885884992) (lf 4094107701) (lf 4094107701)) (node (lf 9224371956933029609626) (lf 1004423676739420234) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657838145) (lf 118759201669170) (lf 8657838145) (lf 8657838145))) (node (node (lf 31337759285257) (lf 864776894657298456) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 9298167932724164952142) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 828737102253850632) (lf 1990851) (lf 1990851)) (lf 3326259)) (node (node (lf 1269911) (lf 7084387479601361141788) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 81370236092436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 81369229459476) (lf 7584210991) (lf 7584210991)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 6510092321) (lf 131951865233436) (lf 6510092321) (lf 6510092321)) (node (lf 119310502125765) (lf 1062954525352886292) (lf 119310502125765) (lf 119310502125765)) (node (lf 13577380161132323242064) (lf 972878684514353172) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 109960827576452) (lf 13087752250) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 105565330604086) (lf 16040452263) (lf 16040452263)) (node (lf 51132995624981) (lf 1062972119552196658) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389369917) (lf 14496170020) (lf 8389369917) (lf 8389369917))) (node (node (lf 5570207763) (lf 8855247882485865283600) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 8855365006862502707272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123160135155868) (lf 129757339123820) (lf 123160135155868) (lf 123160135155868)) (node (lf 3195149) (lf 990893079265935416) (lf 3195149) (lf 3195149))) (node (node (lf 8043618171440365453450) (lf 1135007169977434136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 115461539487826) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 7748515291257270468616) (lf 16040911015) (lf 16040911015)) (lf 3195205))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 109962840309806) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314800843) (lf 115455096930340) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 118757188567060) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 14362632278) (lf 13624369291) (lf 13624369291)) (node (lf 63225878470707) (lf 7379562422871689527354) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441649815) (lf 122610311200828) (lf 119311441649815) (lf 119311441649815)) (node (lf 974959) (lf 8707691956389057855526) (lf 974959) (lf 974959))) (node (node (lf 46730922074131) (lf 8855337954478412857360) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279136309) (lf 15033172052) (lf 66524279136309) (lf 66524279136309)) (node (lf 12986944728738600452128) (lf 7748299118475156291592) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473689) (lf 120952453726268) (lf 3473689) (lf 3473689))) (node (node (lf 121506572230805) (lf 14630469656) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 945860934235734024) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 7231790286609372577804) (lf 7181262891) (lf 7181262891)) (lf 3342667))) (node (node (node (lf 882786900221427845) (lf 98960543219736) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 3825524745) (lf 102266661453876) (lf 3825524745) (lf 3825524745)) (node (lf 1071978770998050958) (lf 882810541465698342) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103171109584948) (lf 93463857414180) (lf 13724936103171109584948) (lf 13724936103171109584948))) (node (node (lf 702640716170477700) (lf 119859854393428) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061900174174208146) (lf 981886981401952314) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357895706) (lf 945864779774967878) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 972878685990748202) (lf 1958079) (lf 1958079))) (node (node (lf 98966516703364) (lf 1080943082922999824) (lf 98966516703364) (lf 98966516703364)) (node (lf 8120639513) (lf 16107110512) (lf 8120639513) (lf 8120639513)) (node (lf 106994141370981130044981282) (lf 747672310303211528) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375401) (lf 1062958370958999622) (lf 3375401) (lf 3375401))) (node (node (lf 221207) (lf 138546787581976) (lf 221207) (lf 221207)) (node (lf 11953940559313576148996) (lf 882782499154460684) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639378441600868458) (lf 972885281047347212) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3359067))) (node (node (node (lf 1122313) (lf 107212853379100) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 123157382692916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 882798991828877354) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 5369200676) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187857) (lf 927820693310210064) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 105561170018368) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057755) (lf 14967046224) (lf 68725987057755) (lf 68725987057755)) (node (lf 17248952545) (lf 882806686598266936) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330428896601853558792) (lf 810743593928343576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109979) (lf 1008923970718318676) (lf 138001260109979) (lf 138001260109979)) (node (lf 893029) (lf 828737103596027912) (lf 893029) (lf 893029)) (lf 3359035)) (node (node (lf 1237135) (lf 8264979100320919928860) (lf 1237135) (lf 1237135)) (node (lf 113812943986823) (lf 1004396185324437524) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194347) (lf 1062930883167944724) (lf 16175194347) (lf 16175194347)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 12953329809) (lf 8043744272225569259548) (lf 12953329809) (lf 12953329809)) (node (lf 119310502125705) (lf 105015306240036) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974511) (lf 909808493555843092) (lf 1974511) (lf 1974511))) (node (node (lf 5033271307) (lf 12885450816) (lf 5033271307) (lf 5033271307)) (node (lf 1581231) (lf 109963377180726) (lf 1581231) (lf 1581231)) (node (lf 6241820741) (lf 101161445752888) (lf 6241820741) (lf 6241820741)) (node (lf 141304224653533) (lf 990907372917112868) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 82814444134824463330082835) (lf 819734305072136208) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 981894677983346760) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295900) (lf 630578717038575624) (lf 138553499295900) (lf 138553499295900)) (node (lf 3375377) (lf 990910677626093624) (lf 3375377) (lf 3375377))) (node (node (lf 33537319477269) (lf 12885426200) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658900736126696718364) (lf 666607518017028104) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16175112393) (lf 972886380290555912) (lf 16175112393) (lf 16175112393)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 6912663591) (lf 123156980039726) (lf 6912663591) (lf 6912663591)) (node (lf 981897982089117834) (lf 120959097602084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121114709) (lf 8117513229723985657876) (lf 8121114709) (lf 8121114709))) (node (node (lf 9887580933094851559428) (lf 15033720928) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 8855301948771138011194) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191327264458147414166) (lf 909834883244310596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105595) (lf 990883183661121574) (lf 2105595) (lf 2105595))) (node (node (lf 46732801187861) (lf 119856431841296) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655833) (lf 119861129461846) (lf 3825655833) (lf 3825655833)) (node (lf 141302345474265) (lf 765686706262540296) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440925) (lf 8707755023276515573828) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682637) (lf 16912449560) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559289) (lf 990866691188293640) (lf 17248559289) (lf 17248559289)) (node (lf 15906726059) (lf 882782497342259212) (lf 15906726059) (lf 15906726059)) (lf 3244369))) (node (node (node (lf 2617368583) (lf 548888) (lf 2617368583) (lf 2617368583)) (node (lf 162731479302152) (lf 9297996781644673400884) (lf 162731479302152) (lf 162731479302152)) (node (lf 62127843434569) (lf 1004413778718703654) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 97861903990820) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 1008923977362178134) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579237) (lf 900825484228100160) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139083) (lf 990900776048754758) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067569) (lf 118758664962090) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691192343) (lf 9298140877041540218896) (lf 3691192343) (lf 3691192343)) (node (lf 105565532897460) (lf 981897974504915022) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876163) (lf 765686707470549000) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 1062968272872112202) (lf 3162411) (lf 3162411))) (node (node (lf 778263) (lf 6862999529118679597084) (lf 778263) (lf 778263)) (node (lf 109964384813188) (lf 945832893937762316) (lf 109964384813188) (lf 109964384813188)) (node (lf 16175177957) (lf 1062968268711362572) (lf 16175177957) (lf 16175177957)) (lf 3539291))) (node (node (node (lf 1677860873) (lf 11678277678) (lf 1677860873) (lf 1677860873)) (node (lf 1941645) (lf 963869282075836468) (lf 1941645) (lf 1941645)) (node (lf 102158438002440724053245970) (lf 1004423674591936554) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980598971) (lf 891820483057057828) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035389081661512728584) (lf 79172890460176) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101716973740181) (lf 1008911877701107776) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718605853) (lf 118761350226002) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 1062950674377441336) (lf 3162371) (lf 3162371))) (node (node (lf 3959660571) (lf 864790088797028376) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078618) (lf 8265123247394833252438) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 827429) (lf 8707691939896383438856) (lf 827429) (lf 827429)) (lf 3522875)) (node (node (lf 1826959) (lf 7379562406379015110684) (lf 1826959) (lf 1826959)) (node (lf 118211393151111) (lf 81370236289044) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 7748380189865518874644) (lf 16040943823) (lf 16040943823)) (lf 3506535)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 6862999539014284247086) (lf 1335331) (lf 1335331)) (node (lf 14564270217) (lf 14965768228) (lf 14564270217) (lf 14564270217)) (node (lf 974963) (lf 882786896194338836) (lf 974963) (lf 974963))) (node (node (lf 80396297311661228071944203) (lf 13423108168) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16174817455) (lf 123157516910646) (lf 16174817455) (lf 16174817455)) (node (lf 1761367) (lf 1062954527768805432) (lf 1761367) (lf 1761367)) (node (lf 1153060609606910172) (lf 765703201487142950) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14161191059) (lf 105562780467216) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 117661569302606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 666607514057605128) (lf 778327) (lf 778327)) (node (lf 3490067) (lf 107757508788284) (lf 3490067) (lf 3490067))) (node (node (lf 51131384569877) (lf 1080969471201902616) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 860288693024784392) (lf 516151) (lf 516151)) (node (lf 15436906696) (lf 990866690986868744) (lf 15436906696) (lf 15436906696)) (lf 3260743))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 1008901982096457774) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 129749620613156) (lf 1695823) (lf 1695823)) (node (lf 8121000021) (lf 91263491948580) (lf 8121000021) (lf 8121000021))) (node (node (lf 1206980094371930116) (lf 1335416) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133602945179827) (lf 113262180548666) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709622509769) (lf 118760409915460) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105535) (lf 972885282792177702) (lf 2105535) (lf 2105535))) (node (node (lf 83418980840616371656237060) (lf 138548129792016) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737953542169) (lf 138552827412566) (lf 35737953542169) (lf 35737953542169)) (node (lf 9445746397716005191840) (lf 882780298319003656) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3440927) (lf 118760409792580) (lf 3440927) (lf 3440927))) (node (node (lf 990879889489084564) (lf 113257751363608) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 614467) (lf 105012755988492) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 1062926485121433612) (lf 16846250155) (lf 16846250155)) (lf 3277139))) (node (node (node (lf 11208302727) (lf 131952334995480) (lf 11208302727) (lf 11208302727)) (node (lf 10994520702000933650442) (lf 8855301945472603127860) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62127843434513) (lf 118760074952742) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781975) (lf 891813885987192868) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956871) (lf 123156242038880) (lf 9731956871) (lf 9731956871)) (node (lf 29140480991253) (lf 117660629778496) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407855771) (lf 1004418179181199434) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034785) (lf 828760193340211250) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159239) (lf 1080943083460100112) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 981897976518230094) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 801715504489578504) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 129756868477008) (lf 3506479) (lf 3506479))) (node (node (lf 1319063) (lf 8264952078723155656732) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 990868890211549196) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 81367887282196) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 12080930868) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 61026049810471) (lf 1135006070466052148) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953375891) (lf 122607492366386) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250171) (lf 118760409694244) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520417976457) (lf 85771570872336) (lf 88520417976457) (lf 88520417976457)) (node (lf 12148162708) (lf 13422461000) (lf 12148162708) (lf 12148162708)) (node (lf 68725718556701) (lf 990907373118521426) (lf 68725718556701) (lf 68725718556701)) (node (lf 3252619) (lf 8117450199120411656248) (lf 3252619) (lf 3252619))) (node (node (lf 10537361547) (lf 1080962874132037656) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 1080983765390327898) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676933) (lf 74772159889416) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 2214830097) (lf 9298023790048298139676) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 891794096455729172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040714415) (lf 765693305882492948) (lf 16040714415) (lf 16040714415)) (lf 3260781))))))
set_option maxRecDepth 524288 in
private def p29164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38e07380e300550f461dd83d0a117146c37385309ef306247bc5089a11212542488e22a11338d424e8f44890b0f242424df99d7e12746fc4df7a11237dc24e8ebca11312542488df2a10f13ec835508584020dfc841c17703493d1e24a8f46a103062c06e81f8a0ff1b7c28f907b08e21f3c3e88833105e1f843e385310392128a83ec57b0b3d41ae107906aa0f705ec3378471099941e633b83748a6b146c29a45f18b16167a2f7c5f10bde15aa83bc7e51043208c41050758a36080c27d8530930b0d3c19c834b130941ce2c5859aa0e3017c81fc04501092a4e1dd803f027640fc1e844858c6612124d0ca93134141be0bf80c5037541b637485d90d3512160948484a0d7146c37385311fd60ec2834c3c70b8215aa833c9cb00ee256a1bbc3a506ed2a4e1a48337152526864c683311341419608f8486a0c701140a390618036021282fc5270a46130a82ec05f048d416e2c8858f0da10ad611382b4a0b30f2408f8484a0af19dc1bb505595ce28441bf8ac887731bb41dc505387921212828c04501153e46114858b04851d6e7c8875aa09f035c1424379874a0de2826c3a50cee0de2825c181038117f64c08a6084bf089404a825e8bf317f42fc856a94c3089404a82648a871bbc2a14a498b52089404a902504ca26063ab870c86530ca44c08a6114860d345244a6186660cec5304981865226044ba833512ed412601d9044a08f089404e8264a08b15c41e947958fbe1e527d4c10f007a0bd424a8faf1f5204ea392c7df0e49410e30d86170da141061a7864aa07f1e5c393c77d0e4d40f62ad855d0d0540ee2a985550d053df62c98f7ca0731b0c36283eb089540de09b81a4889f148c070844ea06b0e8c379821b077140ce3798540a0631bb434f502f8db60eba816c51b0dc6119c29946a3819603143518063005540ae1dd8571079d40a60788938a04f15bc0198fd2a04b02547ef50238ade1a342e850218eae1d1280dc6f32035407e14a80ab01d610e280ec09d04c51d864148760a037148c10d8542a03303840834ea59d4a09441278e409d4b3a941268e5ca02f15dc2b78e82a02b15bc2ba8f42a02704a4244430d873e0c327f4c39b1fd1404601a83cea01f0f1403280eb08010916114806b051e0912806c3111ef9402e0538436a013060c0bf8436a00f149c7c1802b02fa07e2802c46708b624c2801c8330eb540060f181f5020d1cd641787349fcf195c7f34fff8ce619c42b54ffd845209127bec2291ef93fee1268e929ff30e8c1dc4ff78cea142434f4ff58bce18427f9c5e704660a127ccc52901d63e627f8c0a708753fbe28486a09fdb146c1078fe90a663fae3c387e98fd61fa27f4c20f07653f9e1cf82330bce0a140ea830e9fcb19bc0bd83649fb70e9433f85ef0da13c4e29283a50d021b420e2c63302520b320e1c1c303ba07123fec54f1fb61742382c2e3093a043409e46ff8b0201641f3422f8ada15f47338efd0442010437f8fc1045d1bfe779874b0e0a1e543a386ff0ffa15f477e83bb1cce01042bd8f190ada1a341e985d11e26169c7844fc19f82399a7f1c5451fc33f1c3a34fbb8f8a20cc3944f13893a125c2488e0f1e2e3c4c08f8fba9fbf00bc07880b89fbb1be43c64fbb8aae15542488fba9fb71fe441487ee9fb31a2c24d864c9faf088401c822e9fab169c2e64fd384423f46178822e9f9f16a42e64fcd8d1a15127e5c3cf0ba23f263c88fc7903a1ff27e2c2f11f871a3432647018e02205c3264fc185e23bca7dfc66302c60c827dec221045d3eee78984d1090d1e9e3d388290f193ee600c801101113ede0dc81469f6b15d401f849d07a53ece2b3855507b93ec624a810f02793ebe2bb82f5045d3eb6331816309713eae10181db0a621cec41987e09f531d24391c8050e450f6602583d89f4f056432a8fa582e23e8e3338fa18e621fac4124f9f883e02320a7c39f02ae195c187866702931da4419881e811f053c0098148811b023c007808c9f37148c2a145d3878e3e6a2e7c58b062e019c12345458ba615142e74145823605127cec5a70ba13e6e2e080b108710f6e1e1841b07b53e5633f8374800f001c0028f948237046c08c81f89f3317fc2274f6f8a5217fc22943d787860f5a351c1ad036603140fc81191edd1a8635086b70d453dbe11480cf005606b40d98f6e9f2f01a40154f958c4a0ad27c9c529089d1e863ef87a09f2320cc4034e4d90521e9a3ccc3c307b91be637c87988f7f04740a547a98b52169c726475790521d5a37dc6fb0f511e6e38087be8df71bec3cd4f8f87860f6a7c6c5d10f4e20a43fc4f8b823a05323d6c7050f593e263b18759903a1d627c3c11f0299191633386449f0b1f9c38cc80d0e313e0e0ae816100553e060af815b00553dfe33a818309c93df6035824687630e6c1d8432f81520a24137432d85ee0474166432986520cb41a3832f13090cb61948a93065a2682194c34106520cfc4c64f7b83be079c0e04f7582fe060c21d4edd83c207a40e04e519ca23dd476e4f798d7e1adc13583789ca30b9c7284f77916a11c44584f7585b20bac7294edd9dba394616e82f11ca13b7672d82e11db93dce5828467124d3dc6230845716453dbe03381f89edb012c1ee4f6b809205327b4cf691ed600bc0198daa9ed73da468f80391a293da60188037007a345a7b3c20f075d) (ReplayFast.packedGroup 6 0x18b4368511f8bda0a0a88ec7870fd214d288dc4290f5b1eb439d511980c2021a88bc5bf04dd445633f8378a22719d4282869ea2231bdc887c7451f7944360bb837f034d437e1c690dea21708f419191098d920a52883c7e70fea3fd2882c177220719b41b351018dde150287fd0b50c1d43f629a90a702e143ee3a687969f0b3e1429a50f9a0061c5a87bcf81064543d634084e8a1e704cc0b650f18192030c01550ef8a2e139a876c049019d43ae0bd84cea1d3162c873c05f1ff943962c58ffca1c715fc1ea50e182b205c286fc6db076143760c184e6a1b701ec07b50d983d2041a86bc57321ab3f5c869cfe10ba143468018282a19f063434084e6a19b0fac226461387d6114436484ba8c1b184c352860ca1970804864c6e50761431e2838540a18b1c6c3c350b38a1642ca861c6e70761430638c80f6a17f1fd430850bd8cea139a85dc789102142e637b878ca16f08642a0472b8e6a1caa85ad09f0a6942ce10a8540a1631cc43c350afa03a0222851c5e50c21427e3f4880ea1273f9c07b50818542023283fc5ed050941762c5905ca0f716242cf504f81ee3f9c30850458f361e4a3f9c7f30fc540ce7c280f6a05f08547cd501f8e0e1f8280ec05b00ba07e2381c7030e7540462bd859a9fdb076c35a4fe78e3a20427ecc5f308a13f4e2ba909e9f9715ec8394fc587d612ea7d7c0d901ed3eae0948633059d0536007801b02991a8e02486a29f53146c7d54f6787763f2a4d0c2292145261632a907e906f0f1c80f483586723f9a419c229212514c636f8530906315bc7ec482f8aee3f12416c39b1fd9053e19d814e9057149484048298a3a41ea1eec3c707b9208e1d0904e903b26144d048178a4640ca406c39b205d202e1108fa8900b0eec82247f7877640423f5c5af20391f7e01e8fae8fab15dc7e94705807e1c12158c22705610ece1cd83b285070e841414261844a0982132c22504c9098e1128262885b0efc21645338a3614ca1f0c3bd07c10f9e1de83e6861f0e7c187428587420a12140c3a1050110a61df842886170e7c18542b9844e0ae215bc227056d0ace11382b28f170e6c7b343af87360eba1d6c39b07590f3e1dd83ce879b0eec1e643d387760f4a23bc3c108ed0f8e1de83e287cb0ef41f243e9877a0fa2239c3c108e511ee1e0847a88eb0f0423a44cf8a3a133a221c52108851c7e3c5871e8f131e2c3c447778f161dda399c78b0e651c763c5871c83b71fac0ed41178fd6045a39cc7eb0e711ec63f587b08efb1fac3ea471b8fd61c6a398c7eb0e6100363be800c8e9b1df43a647158efa1c52384c77d0e111d9e3be87668e071f7c38147dd8fbe1f72389c7df0e251f063ef87c08feb20344054753901a1d4a2c1c8230b051f2641187c88f4b208c3d247f3905e20b23e8c82f0fa11dc641787708e8720cc3a1470790661c1a3e7c8330f9d1f1641987c48edf20cc3b7476990661da23f8c805102d1f6e40287da8ef720143bd47d9903a1f623dbc81d0f6d1eae40e87aa8ef320743bc4711903a1c423dac82b0f69153e414854e8def20a437b47bb90521eea35ac8370d691fbe41a86b48e8720c435a45838fea160a3a0c7f70b05153e3f7854e8e7f1fcc2a7473b8fe2153a0edc74103b51c7e3a181da8e171cfc0ed47078e76076a08bc71f022d027e385809e801b1c1c00647038e06003237ec6fd00191bde37b800c9fa308842b78fd0a15b01343cc4369873a0da21b1c39d06c50d961ce836486cf0e741b344cd8a3a1332251c51f0945129628f84a4884f0efc213442b877e10aa212c3bf084911e61e08478a157146c298452d8a3614b2297c51b0a5d42461e19090a117083c8455079874a41e22a1c5230a850ee61d183b8a0bb08a482e4f6d87863db2834c22b20d1415e1d29056a0cb0f24832500d8b264032816c20d20593fa63738fe8a08f16bc8235009878e4022805c3c72015404e31990129fe30f1c7f84fb587763ed27ebc5731fad3f961ce8fe48dff0ef437f4fb380963eca1ecc3c307b10f6e2be83da9f2b0e947ca4f7f8a123dfa14ac3a90529114e294845289c3149427043d587860f5221ec3c7087910de1e38436886b0f1c21a432d845a0cb2226c5290899112e294844a88a314a4228431f874e0c7a191c3a706450c961d3832489030f24240437b874a0dea1bac3a506e90dce1d28372848f08a412342438452090a124c22904910cbe115832e859308b416442cd845a0b32244c3c90911120e1e48482848308a412043ff878a0ffa25ec527097912ee29384ba8973149c25c431d874e0c72190c3a706410b4611682d0859708b416542cf845a0b3a137c22b04dd10061e2840087fb0f141fe43f9878a0fe21fdc3c507f510e61e3843888770f1c21d44878792121a25ac527096912de29384b68a7f148c29f44e98a4a13a2272c52509c9138e29284e289cf14942734f75878e3dd229ec5230a7914ee291853a8a83148c2a0508f878a423a7d6c5271f59071611681c49f7f0e9c7df45cf8452173a854c16d214f1f94396c8230e59429624e8e5ca147162c12342458b26091239ec73d03b51d4641187508f971fac3e5476b90461daa850c1810375427e325909d87a2426e3ca8818a13304345495097a0061d3a84ac7251031424e03180e31ff942462bf83dca11f01ac2c98400a11b08b433b867105a1)) (q (ReplayFast.packedGroup 6 0x470e1b091c2a40f44ac7ce46fb8df610a2800c3a9074640041535205821e04ea16bcc5905ad480e2b1826ea4031e8439d51ff8ab617728fec30123f20bea8fdc35b05f147e61d283a723ef047416851f59f4205b28f9c68f0c9947c61d383a3103a0d6c60c51ef89a2120284cc49d213147b68d18c18a3d7003c00d814aa3cf0e941d383a923ce09028f4c74b0f2a0f3a8f3c01b05a21574121424985960b242ae801b04910296052826ea3cb025405c51e3874a0ea48f0c5c1016209ba8efc725027947761d383a31039476e2d78428a3b3004c3cc51d78a42036c0ed51d58f821d2a8e9c59300d6092262cc3a707523e42627c5b51fe1304e2b98fbd1fc23e725f5c087173b0064067499b87a62c6c3cb42d793362fac60982d705a631648e98b9d189d474e4cd91cd17d5314e3a2874b0e8e39343898fc7085202e422f85cc973b15e40208fbd0e961e541e78403080a102c629915d173947468a181a4a39b15f48564c5ba2823ef2625c4d11fe1266e8e6899a988b01841ff4a95812e02f24cdcc5b23a21d243f882d705a6304c01e874b0e4a04f4622899b05ae0b4c54a864d071a312a622cc4518254746609803d05ae0b4c6228fbca39f106c2d04c5f85a63ef2624c3a5075216dc848801104dd266e609899b188b15e4627856d18be2a4620d83d493372a5460982d705a6266c01e8fbd0e921fc43a58725239a2a4254ac625152a3112548c99b18b60e9c1d18c491521316e087810d18b647046224c4985ae0b4c3258c13007a04ec8e2833b1891473624e8c5f189e472e20d91c98afa0f528e2c3a707460d6a8e0c3a5074e3196094863305a131562da85dc988315f420d83d8978715f47b64a95874a0e9c30e862305a204a462d499b97d6304c16b82d3074a0e9c5e18c4505ee047462482d10aee187454a8c4118ca3ef43a487f118aa266c3254c65982600b40198041173a47146274c41874a0e9c08e82d10c66310462d499b874e0e8c31d8a910676266a62ac3a5074e0474168863318b6187460982d70aee0b4c3268c418922317c62783db809a0f6a54acbc3188a0b5c17b8a949787312c60982d705a6470463291c917863f5c3a38fc7204616a462a8c40a393312c8e0827118820d846328c4b0d8e0e9435f83a30d361a3455c51c79f8e172a8e0c2731896470462051c58af610747c751c3800600141328f89056d47061b083a507462ac28dfc74b0e2602e28dec625021a46f415a87650ec21c944099041a08204ea8dec337067204ec84a864a952b312c62486c70d7e0e9c1d18c650d361a3454a8337134546ee1bf8a5698ab0e941d485a50b4e09bc0588c54a3730d848dbc5a914c146d63888746a36706e47b551b18376066c8d7c9d913ae0e044f151ad80aa0f9a8d5c4a720b146a62538415161f16241ff4977808a24be08f814a85af0e941d383a312ee304c16b8c45038a45c44978c5b17d6290c4058349161d0b5e60983a707460b5c4bb83a71489469e20e804692ef0e9c1d1835312ed4696312864a9037206c58dc74d1f7925de58d83a318920cc419b8976a3470e9c1d18352963724bc62283a70746304c16bc2d7161f0d4c624492f874a0e9c8b88beb05ea304a496c39d0cda1d0a494c92f12522c3422f892c9253119c22d8928925f24bc587845d163518b6318862c8d2719b434951a19c160bd4731519f8dde42da8cec2190a85466e8bf843c8887036c2214f9783f2460c7cb40dd81ba037c01550c5a18a0eca8ccc1770cda0d9240bc21b102d465e3308324a32b085429f519384323e6a8c8c1590caa128a8c7c2a905fd168e0bb83870b464412304c7e50fce20843fa86670d5e18228c6c2c106ed0da61548368a3170cec0ab91898cae0c3a8c3c163097946161048170a307049c09181f8a30326dc27e8968a2731b7c87ec20921f92da61d2818103f12d960c0837892bf01e489c4947928e2e0c4af845d16d1251e4a3846708be2d924a3c95b08b6251a8bfc5ff01d611423c0c2d322e239423b8c7710f01430e10790c2a1d719bc875517ba2f624f28bec18120ad45ee5a58467169d45a6801877f0765168e8b481a68b4316842a885a2a24b119c37184fb224944f60c0913c9f0b08347c280f6a03f146c0ac901f0a6945e603c8170a2ef45a40d251758d821974331905909c945ce0ad831ca2e30474164516f82c612ea8b6c2cf064145ae0f48f92a2d31ce43ba470b8e5a1c2a8b3c1e909cd459601d83cf22c702e48b0c7150f2d456e0e18edd0382456c083515f842a44028aec06120a1456e022808122754566022814aa2af012c848467f8cfe09b41bc5121874a448280ec045203a00aa8aace1b093a3c8a8a9c0451d73407404247f38fe642aa75bcd851d6e09347394047808e0f5a73ac72d0f060eca395ceb9049a39d20d1c1fd026605cc39581a2a25f080c099912f20e9454639a81a6a29f01148a6c11b0295452e0c185070381452609981a2a28f081403b80f6a28b0ec40d391438e721e1a8a0d0fb07a142ce37590b2a27f1f143f08534a27b099c826510382ee440a89dc17d02fe00aa881c387220544e60ab8170a26f060c0e0513583f20c6c14a513380f6413a898c181209944be8538172a25b1ae4360869ea2571c5440151298ce6449e1378278a24b441c81651238cb61b42221c5ed0885448633d83770c5b) (ReplayFast.packedGroup 6 0x40404244cb8916132a914d05f1981489e2928529201548960b690b1075d488e3cb871523c9488605a8278a43f1104882466b870619aa90ec3d322c3458405e521b808a41840a550bf832242fa90cc6570e85485e10786e707663fac8455215942213c45a54c618a4e14a4630908f19a947ee08e82cea3d3148c29284f509f62d028ebc8210fdd462e8f48fbca20b01642c083e4a027188c8098fb0a0ef012c84891d68eef082436f864ba156189e83b866680af1894393857507760b8c382810d0c9a192c0fe81790c4e0adc15a84f7099a0e1c0ab87d30fae1dac3bb871f2316015c88251ed869e3e9a8efc5a70f7a1e6c3d587930856000c40251d78d8a1af429185250d3614321fdc5270a520fea380c7010f250fee030841307f547562bf90aca3471a1428881910179461e2b18488a28b149429490d98162170421e50bf8d0a144284fc45b1365425629385251975404e84a864c9f6f036c88f4f8d8dca1794105845f1a3b34741d94e058dc6119c8168d21a13e1842388c7110df9347685f878499fb417c5ee4cc78a4e14945ecc11f09052f1e5ec8bc719770f248094cb18a4a14a4650c5b50869320603083fa98fb1bac285919498f719543708c6d869a31ae1d989918f06208433348198d0206341bc466d871a0e1c4c840078aea204c40c87610f2a001c1e846278c4e19b415b4c6983ba4362629cc5305c20b8c68f4c539a420bd469c4c3d812e169c6294c378b120ff2616c2f303363ec2613c67509c1132e2658b2c982f16d421c4c1584421f7a607c5c108752fee04981da97eb0a1c7fe4bf181e202fa5f6c09701712f96286851717ab060c2744bcb8dc23fb25e4c2e11c092efe04b8bbe978b064428a4bbf8b4e10a25dec2f31f86066c40c87251f612ebe1888246971319dc34d4ab386220b32546c22123aa1f7a528c6c10d721a6a523c663230d290e04b85a71f1a10a23bccfbd072a1de43a34a41807200cc68e4a1f84d606241b949ed822a0b6c15b83051f79205626890648e7f01042bc83d28cd70e1c32645b78af201047de43058ec21d1216fc4a708a10abe1009144814b0b5404d80a518fa32845fa8bcb008215e416f8fbd0e961e541578cb1100a12745fa42b1a3ae1ad2157c0410af231f45fa82df1f7a1d141dd85b718d60ac424e82d704460e941d383a9148e294451182af24290ac61d383a323f5029616a809b03c607ac0528bc503760b6c17f82b084730b5c11183a5075208e2158c2d70cd60c148d18bc8847308ec11c873f0dee1694048826e814b0b5404d80a517f600f464082db04ee331c2b98fbd0e8a1d5c3b08c6d021a0b5c1b085a9102a0ac2052c2ff0149266e00582b6902b08cc13044798af20d5e020899a814b0e941ab847917e20b6c5288361014911e61778a6886af0e9c1d18479242e0d5c63d47c18b52174223cc2db08f21274052c57900822fb42db80a5181e16943b1cfbd177a1d1a23cc2db05ae0e941d383a908f11d663c4882688f30d8450f823314810b5604d8c21177e0b548f68c1b182e0b4c5218be50aea18945468479182a16dc0528c3d0b4a205223cca8d0aea01241698c1b0d8e0e9435f836108f204243ac814703721a745664759874a0e8c3478c37037227b41c68ab288f30d8431282b70eca1d8c3b087c10eb2204c23c4a8d8092124424b8c2d186e047c7db44798c9a1a343478c3d186e411c6138c4f0992134423c8c2c948704b417f49d5856e1d9c39f40998dc20eca02bc2230132015c00642d5977e305c1938c1b05f60b5416b8305074a0e9c520836104e23052335c3a5074e0e8c5208a4306fe27521e0c9e5151e0dfc546409b81362efc5d7809b238230b41e08bbf17120b4c6108bd523f22f943358fc318352f565d78563014a30542d491c1185a124431182d318362056346864d102a2ef67e39022971347041d283a7059245c40848b88972b31a440085d0971330b46108be518362e545c48baf84ee30f25cac6c70d7e09dc34d4b89893a00fc1d283a305e61a347e18a5714c620641bf91de8cd731a440c43c1813615d4610409b8aee0f0467e866b172a2ef402082f523822f545c482d70446026a5cacbaf1729026e125809a975f12748e28bae98d31e547da4beb80862faa5f9c0130042033a5e6c40301192ebe02082d707520e8c1258277054e327c138860318d216a41e98fc90b992e5690b91c517e519ae8ee83c119fa0b5c126866b177a04045ca466b85ae01048e082230cd62e245ea82f50137026c3ef466b85ea0b5c126804123823ef40808b8701362eba1e0ccfd179a2fec17a8cba8137188c24a810f07820b5c11183990e8a1d2c3a487bb0e4a1fc423b84791f6204ec325864d0caa056433584f702f207f436a86671f4e2094029877d03b61bdc04d84cea42f092c16b4cbb84ee331c650803d238232ec7de87490fe23f0a636c27118d93f0e24a86231f8533f616b83a5074e45c417b8cfd1927092c6495215847609742a74cfd874e0e948b882f705ae33f41258bc899fb0e9c1d2917105ee47e408e91c119fa0e9c1d19215103a324290ac0410faa1d2c3ca83d10806484e2aa855d0b3d02961d283a9014948460248fb699fb012424884971f6e33f264cc4911931483e0218101010d16de1d283a90b6e0292906c3a907460a9a905cfe10b99482638f87cd2321))) (q (q (ReplayFast.packedGroup 6 0x23ea99dc50721b92be63708af8a6730e041c688faa66f081c0fe88fca66b16c42ee5333841e14d2998c5db0ad54cbe2ec81728c4f1b7c32a8626a65b04a4243532b85d63a12994d25b124d4bf615d92fd06ed4a7e94f8f9aa64f119c57252a780b24a9a992c043010d4c8e0ee854087ef0fdc03653218b4e1ff298fc0150046033a98ec3ef00d92e760078b9ca63716a47b3530b9b3a4c2c7865319828206ea967c6c30d924b3a57cc6d515f11a4e27e8692943f0aec50f5317857e0bea98ac6e5075d3d360568f4ca62727ec55a838715f14c461c089ea956f39bc1708ee494bf047c0a349e9870227a24fec0e1089927864f08a5f156e0e0c4fe4af58dbe1b8457a530f88b62c9a4c8c6e11321037e06f806ca61b083c101820912cd3d362dd826e928b25146ce8f3f080e3d32985c1671c5d4c2606f815f00d94b5696d92d493eb0df41c4838b13e94c1e4ce81fd13f54c1600c826e959f2b94571845b15b529562bd92e293e305e40bb8ace93c327c44f0837f14a927c61c4837d13e1028e05180a103f14c0e2b48486a6030aa47f252ff8576415c97ec1e706414b660b192d906494bee010814685871b0c364847d05854be61a6880ca5e34bc4394526189e205e47d447cb8f961e1a8fad1f50ccd43ce0fe90f285870b0c31a476da4c21db43f487310a62126c0b652f7823a46ca97ac47d0c694bce106845d0a694bc60bc8706834b07f40d283ae901b04cc103838d09fe20340d2c7830f0e1cb439c81a4867f0cfc53952ef88fa3dfa496c92d0efd0c7e190831f02be3ff2158c1570cae0ac281bc177070640da976d0a721554bae0c092e985760dda973c229045a0c7a0d2c1a502d94b962c2859aa2ef46641c3817722ed4b8e2c28598a49317ec92452e185860dda297c4fb026614bc853816aa44b0cfc9124fa19f424942912c20702620e2491252df8092051a96ec4b9096a05841fe52db87920f1425a52d9845a0f24319856aa5af0afc19040bf866a02fa854c209026642a483a52d59f0612ea969c0ed03f14ae625d92b909694b465a9864114e94b3e27481e709791fce3218a728d271fcc34941a9826606a2388c71101794b3636f8534a59712fc2a152c985763efa963c16306492f265e48de705c6395a962c06108994b0e23884a2a583084492952bf89fa0e343c552bd88b6082487f52ab82ae0cec95580bea57712fc8b752b982ba121a95bc2bb20ad4ad60ab9260894b195425252b38dc614d2296c6e30a59071e0e38728a56314142734f4f9e9e3682957c6570676199a87fc6e321fd1c2e385816ca553038495452ad8cae055c7d252ab9f4205c2954c0a3014e494c947844ca54f16041f452a5831a061424352a382c60c8a950c01b010d471e8e387469e9f3d0c2038f4ea53f077c25d4f0383be3e6a0e4cef91ade101c78141c78ed20c3a0d5c201071a20320d4c1a9038e06aa0b9c6c30d761a6a0b7c173039205ba0d2c1cf03494a7617a849d08f14a6e4d28ad5069a2c224cfc34f133d4a660338246a52f397469d840b1cc54a567d58324a5271b7c31352919a8e3a3c2058e7e9f4701ac7fe495f8cae3e8c4af499193220eba742cd431d0a39ea947c069095e0ffa946c0110032022a945c65702ae3fb2944c05f00ba0c92943c6df041214d2941ce5d250634ea942cfc910093a162038e84a507101c72f5281806234fa845c11d05991e2e8458feb0f15189e3138534817f195c33340bb817e000c05d527f8832018461b51d7a3ae199a93ec211037549ee03083fca4f3189408682b6a4ef04f400580bca4eb043491b52738aaa15441888baf00360b42351c2290d45404e24a901293db18a44f651bd85da46f280fc209203d3d9e2b88f669f870bcc7e14bbd8ade2ef25f8c02f17e1257e102895e906f0ea441b524f8406493a616c037185949c601d83d29f3b15c47ce45318a3614c27f9c3a11fe549be36f814ea4d715e49354a41808229028ccc3872331431e10a90c6a1bf080486f514b842a452a824c3bb20911e2e373878aa4db03847ec4f7f8a4a3dfa935c041079d37666ec849d1c810d5e2bc849906ad48ee24a923a84c702542d48262a4d3134421d515b8422456a933c061082e41428b7c66322dd49962c285870da12fd62c58bf4a4c715f41ec52618cae0c324a1c50722bd24a64a18928a4bf060c2724d97842a14f25b1c6c90d8618d42f74945928a102c2048f34928b365c2028d90928725144a1845908ca2d8a4a1c9451286115c4ac494588c6118422a8944a4bb01940fc525ba4b624e422c8b22a4b7118c22a8930a4b3496423184611275496649c84651691495e10880df03f12f2617a8bc8a4ab18b416752538a5203840fc5251840e05b2927c4f121554936100820b040e239a3dec7d90f792df628d851f16f9256e51f80d712b5277e1be837f13bd492e2e080b10a1210ea924c5f70ad520b6373882ca48f086c379853ea48b02bc26c843aa4871aec3618698a483084c7fc523f8bca3812886c201221948f6241855523b148ee01e82f5202548de31282b4a27f1b7c104913f2321408627789b696b71f1440f494f808648da3f5cb5b16ea11744a747df84421f7c81087eaa473100c7c7523780be48aa91ac311059a006c5d7413b807a04ea919d1c70f2148c60dc808ea45f0bdc3df522d85ee0474024814aa457) (ReplayFast.packedGroup 6 0x20545ff497785a60bd44bb8bfea0a3147428d9051100a1e343c98e4d0fb6504c6658c4b19ae477e3458500a0a3125c24e8cd7269a2ffa07fc55124fe311425380ff185e414424e9267180d41460208551188a129c03088050f2e1d3460a9051180d03fe03085590aae15b428e85190a3e124431184730f36477c3c983d31f6a4124016804117ce2f0416a8c29014e111c043802b01fe046a686c57b0ada154428e851f19b630fc5dd8d0d188a01042538d010922188c1e99415a08a11ca050c0a1014e3e4aa09c5210a3a169c2125411812e109a23ac51d0a3e043c23a540f8afa1e62a06c6ef0a75502e02a83e2a80f148428d9406a813180c2d05407a4d650163db846a856b18a415a45338dc614caa01c68d0ade172aa00d329160a117457e53ff8a0a205a8f6c20500ee47b2607c0b1181d4fe603593f8a7fb4ff4597846308c224cc9368b30a7fb4fd45988465126642dc07093fb8d7611429fac6ef0be615040f084509c074fd417a82e11c054fe62c983fca7ef197c25d53f59bc20b8c72a53f38ab6154c2cf47f38c761fca9f8c62f0c561b429f7c65b0da218bc25e4e7d891a39f274bc4911d2d4fb624b849d1bd94fae59a8a690c7a2cca9f4c1fd03fe23b29f3c9a500ee249a3dbc7b70f21436e105845921b541fe0a0814301c5327606d907e9937327464d81f8a7cb1b9c10783b30f0620849ef4fbb826605b47dd84a2a23b1b94107846122394f8e1d981d50f061cb48bc53e18dce083473a816ca1630d2485853318baa4cc29ebc20b27ad4f7e32a8666a7bb0fac7e293db83de11429ecc20b00ee4f5e86280f6a16301dc8c290b11fd14f560ac86e107661e0c39687c924a212548c844a582b212928bcc20522f14f4e8589340a7971b8c9e553d187d645fa9e7c6dd01ae3fd43ad8ff2a79b1abc30853cb841a119c29a53c9869a3fa29e3c02308754f16259806907fd4f0e20193c1a4c625129dfd2650b314ef61148294a213442419253bb84160ec29dcc6dd0c214ede2c48598922301ec48853b587f20ffc0328f92a76707840f480cb24fa4c640a180dca76301341eb53af8b2a165c7ff53438dba11849a153ad82c645bc7d68f9725294eae37093a9841e447209fc019087504e609f800502714e9e2c484190b394c4e2bd855b0b3516361e2858ca31b02c48f0918d0055286e50d9312a6bf12748a0523b8aee48ea7e1c56f1f852ef601b8bbc930b13b44c2418984d606229a6c1b926bd4d2e2e2934c95f31b7c57c5337840a4cda57ac6dd15e94ac633a92b0a5af19c483652b58cba4b5a951c33b25693e8e33192a29f2f164c7d149d5878a3e5a113c22713a944ce2329132a26b0ea489a4a55a6964aca30ac61514a9270e1a4834b138516362c6856aa7434e9c9d08ae6a74f0d2c1a78996a74b17249d1cfc90799316e2488c5aa447488c1e75215a42a2d129d0c34913694e7e009801b01154e7612a93958ea21e0a96ccae5158e0dfc5074f71a5b23eb222ad3951ee21154592436b815a0dac092818e800f15d400346018b0a18029cdc7530e5d4e661f5916ea72f081c4d853959ee22d229c9c05f26dd1f6628087d90f214e4605784dd031d4d269a48a0098b7010462d418983120de26f4c491093a37a29c7c03f0082379a003c0070c994e361a589caa717086480c538986fe2b129c3c58f048542ee85d93409d6b3ad46c1824d1ce14e167518d67049a396a9c1d34107662bd45a7460f8c1e4d029c0c2bb20f14dfe52384c29ff704cc0d24e479ff639ac7238d489ff73fec723824b1aa53fee6bb824d1d5d391e128824f1c8d3b167628ffb1b4126066d38ec7049a3a6a131d0251302098a85dd0bb261d432630790c8a6fb01f40b8537b892e0f4a63dc20718f54cfe99f8b068c1f42ec30751db813a476a9bcc21707714dde5988b2f08b62c728a0c5b70af201048a05371a6e20d6a9b5c2a526d5383670484911c194dae9b592e49527043c2498a92a1f716dc87d926aa6eb0c0499e82faa6e70c049b8c31105fd4dbe2c78ffca6db163c1478ffca6d7176c0b95369893a125477d4d658c4618946b25367a6ce349c2488d2ea6cf127424a8d8ea6cb487c6f253638c4a19329b0c4bd09854d7e0248a5ea6bb188c326535b8f4e10a29acce7d092a37829abc18d20ad4d562bd859ca6a7051c17f4eab9ae6399c1268eaa855f0dfc1574ec3913e3a9e45b84611175390e6ce8e8f049a3b0a6a7cea71c86353c6a14e43849e09447214ea79d4e398c1268d6ea6a317dc7f889fc9a9f092c6a750d58b4e43527e9c03f093a3f4a996c63326594d3e01e8d269e6f3cdc8828ec0982700f4609534d8ae2405a983c49108f125ae4b59306a6971b8c6905349941e115c502534789e22cb2157c177055d4d1659884fb141d4c36103834d26814c1e9869306a68734849594e37841e081c42e4e259c6e124471253418dca0eca99fc45b15f9183e372860ea23b44747f4533d823a051a8a4c1fd22914c3e372860a9e9b077c0f7810695a30f141e1842092d74c34103820112d5286e50d8381071a27ba50dcad106fe286a569c2d105fd28769878b4e93e728741c0838d13e5287650e837f15a5249647e89248d9b1b3c36685bb04de3d3405481f8a67319547f64919825a05b247ed33911fa0e1c48c49ff87d612f21c2c383070a27fa47dc38906fa)) (q (ReplayFast.packedGroup 6 0x15aa3c7c5f30a32146c93286d10cb612b42b5926d108d1dce28d8b2e8ebb135c0008519097e14dc1ea8b8d24ca167a322c645085e1d06290851b164614142818b1c8e4312fc5a046b396be18ec5b046ad8a3a146c5a046458a3a146c5a084bf27e5190e25384d124d2158c2404639850e3e5a2e8c2991f2d171e34585448b07147428f8b6c8a9349242258451014e03a40154503965218ec59345018936302a23ac7b7079d11a601c87d4885b148428e809d0b5e10b2213c6eb23250a16375853a83a70fe493d8bb3094e2ec207fc01b028d00062be857b03a6000407f85210a36332414284270f6611ac611842710261fe43908469196e169c8118ca288d303bc2a980a7189632f462880cf00862a3403b8ba6884f154c72687bb282632dc625847519790a160008bcf0002332407f85210a360a1423587b90e9a3254611428580020a121f0c0110109076652186431fad074e000851d0a36330c2bd8cc918461a2c0ec8bcf03a6200440187dd0e9a140c7eb8c1503220b4c0478bfc83a715ec66480ff0d161ef465e856d0a42147c28d85d10a920a1423587b30df20f8465a81d3197d0a1607780f1174e023420f8cbe83b30004661857b19921ef465e868b184615b428e851b03b22e9c021827118de16a42e8880110061f743a68503182a064452f8bfc83b300042bd8cc9184615b40198cc30d1609c46518c6f1fa216a486941d3882a2ea208bc51f1655027e0248bf3028d014625f901a801b148428e9410800303fc2aa80010af614043c6879700a239343a6800d17762e6ca09804117fe2eac5d884d120ca30545cb400d89d61e3c3da878d1c9a154c2b685210a3600d46198427282611ac23480f1001a2f046178c4b1851003603887970e9a30543c680350f261fc43cb858304a209343a6800d05c216da006c75d03b21acc14287730a3e1be429083e30e9a3f441108e4d282615b4619875707761ab40e981d706ca171c08b800d013e16a413045c78d661ac441287410b8d160e410851f0df214841f180350e9a1acc3588251049a160c2e3cfd104423934a09856d18660eec2aa85b717ee0b4c31c854f0b8e191466d923117ae46ac5e846458d621a9c32246398a9a18e47b34be3893a0bd409c49778c4a0b8415944278aa6148428e8c3f280e03c45f18ce9084e02741388c788a0315b43fb8bbb1736010481540518f261f6c0288bbb176e125c68040518f1a1be42aa856d0a42147c01a8c3300a2125c24e8d0719fe30348d5940b19ad014601a87930fb61e5c3a680511a0230e47e88cac80a3147428d8d110a021a3c659400181fe30442aa856d0a42147c000805100c225dc1e6878d0f261be472687bb0fb60f8ca0984731a02333c6658cd7102a30724bbc00100c2014460885210a3e125c24e849117ce1e3437c83e3184a25dc6674be7a4d640ac61c8be7185e00ec9a68bc0800330440008ce30f1a40ac016808499c71eec671849108e5338e000903f1839336e24b8d0719f220546714c1d98223934a09855319b630a46178be7093a3ed401f87970f261c9c38a87db1a0230e46258bc1183a066c17992769a03147428d91de99b73044020926b0f2e1d347e88bf7a4d61e5c3a68c1517ed30460008c3f24d61e343cb874d0df215ec66d903f182a304266dc5210a3e014403083e319b530ce2488d00800303bc2aa85210a3e146c686849d09224114a03846b0f661ed437c878f205600041f18c2517ce30bc8d58c32a08b03bc2b685210a364814a0283ce9a1b03bc2b68d0c9a030f44822847299d334445f18ce918963402239c51d0a3e188c2395205808230fe2bd8c3e9a1b148428d846b0f6e0f32628c1b917fa3f0c6514a8d805a01245fe849505ea481223ac6230a3a147c23d8109021e48445fe40ff8af603fc6648c23080615b423a8cb5081232fc5d38a8d0e8a1d2c3a386f90e263f1c6288bcf02023e7a628c409174e148428f80391a1a479405c8c6f00120fa42c08c5122bb017c5fa4d0d8a42147c23285cd1f9e152463783e900a201645fa8c50951b15ec6648c23151a2f3c64ac0391fa2328a546c57b1992308c5c685590aae155428c8043182a2ff464a8cc30f7a32f408f8a5f20a606cc0d684ab014640723dec51d0a3e188c2468a8d0f7a11ca64ac04303724e7c0a34a8d8a3a146c345848d0a0111d607f8c231a1a32f464a8bfd092a2a3423a4c9581fe343465e857b1992308c201915d174e32545e7926700d609346284c958066188c28e851f01e232543a2874b0f761c4c23d800b017132567eb82eb05c2093464a8c83201a3142933c6230092499c3a2902719454f16030920ea4cf15642ab851d0a3e39343dd941308f632dc08480a70055343607f8403197e2ea62aa855124cd03fe20185590aae15542b685510a32102c2028d0d01fe2ecc6698b91186649fc030804117fe33e49e28ba907a63ed424b8c0b20ca341c022811f09aa00ac07281f9036a297a5d4c551278a01845c885590aae147428c851b0f1a1e5c726874d2826338c2238c151816011408f802b015e10c40fc8b410432021a07fc5550aa203fc5cd8ba900822ffc5d89267894e0ffc828c01b20a52ffe28e851f17fd03fe28e851f01fe30940208977199e2ffe2488623282a20124bbc0410aaa154c2b6905117a225dc2db8479187a125c24e8ccb19ae) (ReplayFast.packedGroup 6 0x3e6c35c86bb0dd612ec9ed82c2839b1ab43cf80ab0a3a1acc0e6902f0c2a145429d46158a3a02ac356879f0d661dcc0e68f9b03c6000430a85210a3a2c8230ac3c90a3a14642f993f108a2120425883f5116618523b9cb03126e11945a146b38a32464c10c86bb0d7e1bac29e9183058614542418487089e11442b184b31eea07e20e6c6ef0dd61dcc0e6879b08ca1aca3dbc04514bd1e6e3cd8b128f3f02ac28e81e11f361bbc3758773058603840e6846516e61ace5bf863b17010b0e290851d05862d5a0e6c94b12aa18ec4ab40ab8a3602ac0e685838a3a2d02270c44b089a1b24260c1ef097902ae05586b30982138420a844b089a1b0c0f484e889c31acc05584e108961acc1e481cd0002146c322847d116e4922270c41509831acc05581cd098213842f983c90002146c322879f0b05138628f851b0896129c59c44c189821acc0e680ab0002146c32287b7078a13847c9887d03d2238c3c7c67509d113860e6851b160a02ac3618bd50d6613842f981cd0a2e4dac92c44c1839a1304055883b00020734359851b0f6e0f143c788b710f91e3e0e686b301561e3c41d86c317aa1a1428b483b800202ac0e686b30a360f2426084a708fa112c4fe85f32492228c423846511b51e3e270878f094e13023c7c44b089a1b0c8b344e189c2138c361916a8e8330f47eb4721831a43d2359c5210a3607345914149a55e0524951458388fa49220e6c1cd0a3a147c3598b790b06271431d8b7b21661bac50b813303ae0c9c1a68af104363fe2359c1cd0156147c12e86eb0e810b0e290851d0d65073625f80ab0002073437582c30e421d06282932325611c86290851d0a3222d459088b308963e4c25683f503ea18567ff86d08587148428e92e30c2a17cc92187411641073600084bf0f1e02ac29081cd0d761bbc2cc85890896140a0e6c83b0f1e02ac00085210a3a073442e90c70e422c9c4da88bf118228445a981330fe613fc43e86c90d864924161847d0c6a2b24154917690fb112c7c984a707ea07a42a484e88e4318ec39089b690bb2d1431d8b46907712fc3c78b090c762c2a3dbd2cf08951e3e25f878f15fd1e6e4a5846516e51e3e5998721135519e649984651661152633c867d0ad50b7e2f98f92815702ac41d82df097e00041ea85490f361e3c28e89af136a18ec4db86eb10b91e3e40b80010a421edc3c78b268f6f4e840eb4549902e00042908b1d15fe2ccc4d58add27fa0d341fa87b70b3201e48cf893285bf00045488001078e20ec28d80ab05be152443e85210a362c8c28e8b41086222dc41d80ab078e000428c84a708fe137423e8b2f24921e6c24b8451181a2e4c5ef81e101c240a480e8bb68a93148428d8b230a3a2d0445b8889094e11fc23e8b2f0a921e6c24b80491819222628d887d965e124424b8cfe85bf02ac41d8cc30a361484591851d1682328c3478b4d0cea1a8434e86bb04ee2f3c0d08a0d24be3b7416f483b8a3e146c41d8b388d630d3c28f851b0d622bcc3db82a100ee254a358c6b1039a1a9c636483b898a02ac40b851f15be045c59e89ad069a20ec0eb485d8cea1a7241dc41b0f351f761a681d68f37127424d8cc28f1f16842cf858927e9075e35881cd03ae1a9c8fa472180fa1c823aec0e108a11c861a787b6888f147428f8b36815702ac28e851f0c8a111c59b46458a3e146c59c44478156141428f825d96562cfc31d8b3c8157000428e85190a36191412e875d0f3610d421d801101561c847c78b8d0fba11443c784468fbb146435d86c30be64efa390c51d0a361c823cdc25d0c8a1ef23aec25d0c8a1e6c3ae87bd815e10ea3dbc6b1039a075c3538fa4888b1b2422284bc8f37097428e851b0f1f14e45a0475d84ba191421a875d094e1e3c0fa86cf08a11e3e3ae84ab0c8a14640fc80ab24d11dce5898b190c762c5a3aec25d0c8a147421a875d09222cb23aec51d0a32146c5c78447199e2d0420284bf160512be2f992e2888f12bc22381f884bb191426884d704ba1d042188773097e14dc28383c7000214643c787bd0f6e1d7401680450f364efc2f986d08f3715d45c78b87081630ca3aec7bd0f6e3e0c0a384bd023a16243ae478f878e000428c878f093a3ed457f88a90f1a10143db87bb08e62e3c66784450da11e3e28c8c07171612449df88a90be61edc36847738e8210c4000864504ba135c26883c70a361dcc24e8491180e2e3c45b883b0372012428b80cf0fba03bc3cd86e90f1d20ee1e3851b116e1edc5c7851920862f5c1e3851b116e1edc41d885d07d6107c26c485d8a3622dc3cd8b05008a102c5d8483b8a3649648148b05083e2ec23eec0e107d64dac228475d8c6a15aa12ec4d709a219141e380010a321d745488b8d197a12545fe825d097e14dc28393bf08f610e42f986d10f6e1ef600a8027028d11ee00892fa84bb1d0412e800109a22a4432283c708f6131a3cfcea711451e6e1e387b71f064edc25e447b87d6100c00085210a3a147c65e8cb5083e188c5d3805507c61e7c3cd847b022a320c11687b7097a07bc972845089b33d3425e425d8eba191400084c70e82100c26c84d709a20f1c353851f0a360fac523917f1fb207bc25e865b0cbe41a42b58015043e08b446f883b10ba21f444483dd06f618fc31b814f18de32d4448823b0dfe0974900475d8eba1dca3dbc5870cb6)))) (q (q (q (ReplayFast.packedGroup 6 0x49fc95c40b7842a3e6c35c825d25b6254c35f919d2166148c05b8091151a257c2594a8d8322285a259cf8325aa12e407e8412816f064405b8a168827018489d84b303f1011e02387990826155495c4a1781de3a6c05d87150f2e285c8d38e7f148700ec8154a17a33a267e20185a0816f254c8ce80ef0322424473f8e8f007602dc38a8797079e100c2028e870b124d5212ed19d21661dcc12e485d80723ef48da80b68ee715ec4e385dc84bb217420c825c88eb00ec23a846c8e1f0d2c4cf446b939a0d2457d425d842a3e6c257919d10ba42cc80d89530196100c07781910a564e84235870f0ada1554117848106ba0b4c20e825c8e1f4e8435d875d138e10d4065840301de06443cc859b0aba12049a5877306ba0b4c12ec25d1b7a373c62d8dd484bb4d2c05d87150e261e5c3a58fd71cfe09741e6446b83223d7c6eb8f5101761c3c3da846b08823d5c50acc0f04f11d0601c874084bb097474a49c78ab6154c2cd47739b8e399c78c8f0d1dfa3c1478480970b4e11043b949c58ac215642cd49b981fa07e24afc5650ab2177242ed19d0b41097612e847110b9255e11593bc92ab3eb47be4953a33a020c2d0494b83ce06ea494d16f1f2e3e8a471c3a90dde17d436848df857a0c72468c57d0b1210442cf48a38dc205647d093de8d1344ec0dd4391872a02dc1c8868904163fb2448cc2105ae47146494889806e066c05e487d8e2a200c8114847870e2ac241dc3a5074e0bdc16447d1840e082c47947c782b242c23cfd3310d351e6e5038b3509fa2cba044c08918750fee11280950ded022604487d10f363314291852919e60fec5dc841d020224a21fdc79b198a15f4044824d18c6162c423859c811302242b9887c81131f443cd8cc5009615f491c86190f3633143e88cf30c06489c673804b1a26169c2e687f90df239343cf8bb907f610740808cd90112110402f910518c51e7e3e88cf3244e339c2938529049a318c8478cd90882476c1388c768f371e6c5dc879f0af21fdc3cb874d0b6e0bc4657479b8fa204043cd8cf30a5215e402087d10a4614943e38ce7228a313c63b8d13079e1e447e38fcf0c0620ec49447c78f3633cc294927f0f8e336241dc41f1a110f8600c83e08fa31f4441d8bb890fb1864689483b8a46342420f84c68fa32f843e88ce7049a318c2c5914518ee14942948cb1086e344c00c8ffd04f6098c67947dda2c61fda3e8c57717c200e404b87d10fba33123e8c06f17c21f4441d88478836342241dc1f70a4607942948cf3020e4ca23eec79f0fee1e5c38a80b90fa303c467947c7888249ac3c686f91c9a4414631858b00be3ff48ed828718ed1e7e20185270a52101c1fc8cd88f3714a467984050816336493f8bb88ee74d6c93546b3883617c2358c49124e2426c9ae46ad8afe3152322c2150a8518567cb80eb27f116669e58feb2681140e3e887c68a034bc40b644c18422032c0e043f98b120fe2257c5071b2d062e37585050a75061e0c58186888f086429e43f5898211421d8c5490ad610bc27341d386a240d20e6c18d0d020dda08bc789076102ae2c48c448003000405581cd03a6045c2238f9b03c2140c1fa85011f2611341f584ae87eb140c0e980ab088e3e6c0f181e103be073408b80010a3222b445483f50b321b24924847d097116662a486d11f26196c217856a8a07148458e81d30156111c0e6853b0a0a140a223c4470a422c740e984470dd6140e2908502888f02ac08b84470b071aec35c93dc888f000405581cd022e1ae496d83f503a61bbc2cc43f58aba15841fa86ac822f147c59e81d3039a02ac00085210a3e111c08b863b0b0614ec7cd850503c22d742808f928b07045c31d81d30a3e1bac59f45018a021852223c1d3039a02ac28f86bb0a76141412e41d38b06147c28d81d3088e0fac4e38b7d0b06074c22383eb0d61111e2c180ab039a1acc22386150c8a074a223c58303a6147c28d87730f36160c055851f0a36111a3cdc583039a02ac000851f0a360f243cf858303a6147c28d87728d67160c0e981cd0156000428f851b0d661e6c3b983c30a3e146c3cfcb6f08fa2344356479b8a3e146c055858303a61acc2088447888e2dba3b9c3eb16dd1ace00080ab039a160c28081d308221916225844d0d9207bc7e286448a031e6402685011a0e1344605849519f1061e0c3802a8c2b32fc248849719f2134468345838a42146c59141d381560004290851b0b062c3430a85890a3614842c18b0d015600041fe800f03a6146c2908b591f1e33e42488cbe83a70ff400780ab000211bc7c781d3081632fa2c1c51b0b062c12356d2490896114421781ef27ee15aa2c1c0ab0002160c30ac3d5197e101466945838c8a0fd4000859e839b146c0e68582888f12dc25a81ef0d921142161c2112031075e19d895e839b147428f81d7039a1ab45bd41cd888e02ac0e684b903be3e6c37784b503ae000416183eb07ea1662223c0ab0d7214ec81781d70a290ebe8a183ae86674f1c2b541d78156406c0e6800121661bac7cd81df088e3eb430a84b90cbe075c1f5859e83af148428e8aeb16ae28544dc8aa716be04cc19981d6839b147428f81cd166d1ab65bc863b16d9073628e8521039a02ac356861507d62c8230ad01b0a42147430a81df03c2085425d86c908a22d5c5758b5f1372285409987dc8c2b) (ReplayFast.packedGroup 6 0x2d842458d93092634ca245c48f0916349a5b0c3c3079234bc6d184991b1d2d7e2f9844a96bb0f141e380d701b22d72443c3c50792055c0ac8886919b03ac7b746b18aea1ac2443c887148e23325aec8c71ede21ea5abc2f11cb12d160be8141037d2ae6317848095070e340cc49f5833227d48dd44ff89fe2832530c2f105e60b746ed4a578da2136c11d4a4b8d2e1a543684a2b85760d72513cf3f093a38ba2d8c5b10b661b424f3c157067646124ebc0a325a526f61f886631ee11f7e7178f531d1e1f7c76b427d9f3209f24cdc1b91b2d25560a082fe91030c240948fac88670394219438f871e2ae240dc6ed17111e9624e8e3a8d9700ec1e74647a13a19322d6c4d10a2516ae31282b689af031423d446f86c2266c132443388663e4a227c45d13791036346931a87bb39bc1288d7e8733118495987e50f4a11842064391841a4b32184c663258d0ace268932c855b0fac3ae427d92aa423a13ac063089d097e2de84d7087508ee9f884868473134424341f185c20bc417a8e0082d3036429087830f0e1cb438d81db02d2064c0794113822632a20ccd1af13ea0e144f3411383e230240cc83a5074e0ea41798c31007a15dc0898fbd0e8a1d243a687f10476342c3468fc314ae22045258a2719ee4704646810d0c4a0d8411c423b83e23024179811304fa08ea089c11311221b1c35f869b0afe3db436386bf0d361a1461881f118120bcc0cc811311220e940f181eb17b606ec0cd89d7247633dc8e08c8d18920d8463a423b83e230240cc83a503c607ac1d191b117b507c661883a503320e9c8b88c8d05b61b1c35f81f11a0a1a743478a7483e3044c44881f119ee047c2bb83a503320e9c8b88c8d0c4a0b6c36386bf075247548d98d0b0d362f6c3468a5700721f5451588811496289c15687450e9a08e611c8c7483e30e940cc83a722e2323416d8113112207c436386bf0d960ea41d1846f09724754685869b0d1a295c5318a7f15060dfc238823b13c62a1c8f08bd4833332a40cc8c8d238233dc1698113112209d4685868d0566302412f8c30856747e42aa90ac84bf188c24a825e84eb09d413ec11322ae224213ac199191a470467b811311222f6c13a8d0b23aa302401b8c2d0e461d243ea8c3084eb066464691c119ee0b4c08988910d1a15bc5de8c09009a47e4618855507ba4354670425f8aee00f440d864c833330c4154819905fe08ee089889123aa2f0c13c4199833200e41388bda83330ea41d291e119c209cc68585a719520b4c2b98762822730c45ab8c8d008215e411d8d0b17220b5c1cc82e10c4a09d465487d50e8a1d243ab87610fe21dec1c886850c8e2d1431283610566298412f82b7072a0e4c18383090b5616b413e811303322f2a1c8cb57191a0b8423c823b1a160e445a2c27318e90e462bc80410faa1d2c3ca89ed1a0a1d243bd87130e8a1d843ab8b57191a18941708b9105ae0e6404a83610566298412f9047056e0c1c18485ab0b5a09f4670811307222d145e249ed892e49c213acc3117b632a411d8d0b04ea31d45ab8c8d0c4a0b8402085790faa0d843a2874913da1d5c3f88cf7208e33842da8c4f18962d148f98d0496af0e941d38b5705a60bd48b88c0896af47049838cf6945746e416d87570e8a3f5a11dcca9186201045ab849119ee47046468b5d0c4a15c42e283bb05ae088c36383a50d7e0ea43468fd10d361d143a387611f8e3e7467091e318ea16a41b082b30a9e08ec5154b5d85ba32a25abcc31074a0e9c23c82d305ea0b84604917119192d16248849719ee13446824b218a4e448a58cc62d05a117ee2aa85dc86c705dc1b1444f8b16072e1468ffc81f30864053844f0d761b3c2fd92a9232503d607a81cb01f12c5e36e87830f0a20843fa8b13a79a199a38fc39f02ae1c7a586c9b1213e26a257dc1e706ed2bce32e8323064a0afc1ae4af18cf64b82575c3eb13f92a9e0e590d1100d2a461a58fe8951b08cc06b85e7104643e407b4a1786a23e8a159c62506c20aca4dcc5e70dc64f2c2338d2092bf134c24047418ae61d024a9d3691c19252e1a1834f14e522669f587f325a121669968a4689670bdc1ae44af91322254015434190b22154015433f86820cfc4da434186820d344bc441382de081c73a42b58db61b845a9425d822a0ad205bc115060a0ad2045c5b50875011e25782151f361ae44a9825d0d7e148c023808b0196252a045d2db097212ec03089b9024e4c0c89d4047808e032c2578d97042a3e6c35c895304ba1afc80d8523035e02dc25c808b0ad2419205bc16306b620746e3408ba5b612e40fc811f01b9011e10a8f9b0d7e148c02382d3016e022c10a8f9b0d7209744a986bf0a46032c96d827924fa41bc11580fd03ce4b5420984b8816f03f48a7408ba166085406584af1f361ae44a9825d25b61afc35d919d12be02dc030808b194244ec06580fd04e602cc80340b789761d7496a81e703de328413980b2811709744a982151f36160c0454047895e08547cd86b904ba1aec8ce90b3008e02dc2b68a8c816f42cc8ce804712be02dc10a8f9b0d72254c12e92db0d7e03bc0c8852310ba02442594047816e00e425782151f361ae44a9825d008e03bc0c88a171f7a1d2c38980ba942f15e480b40b7816e064450b856d095e08547cd86b904ba1aec8ce90b3151b31542ee844f0ac6)) (q (ReplayFast.packedGroup 6 0x7a40f783250ca21b0499d837b117e0d04459888d0dba0564102839d0cde05ec7f64291914a17942908215107e08b4114822b11060a4414a81e9094614fc63e92470da61adc46188bf112a0dec32b820b066a0ecc496888c894720fc013801d0046005425f88a9115e22fc1a0833b040a4f5414b88948523220c45280d90a4215940118439042a148c1d48027003a005435d86c30522465499d88a9097e0d0445988af02ca0564102865908e207e425181750e3e1f323d6c46327551e3e03b816e8edb15642b082a30b351c86116822b20f11c2e1a892408c971b0435c88e106ed18a650e8b4a8acf00fc2ba91bc8aaf083c22d85e5078d14069ef8b5b094913860dc80a721d912be53d84671215123e2d4848b806a3d9a1e4c38714c50f1e3728d1c878b15ec2ee43c398d206ea186c20727a6494208bc57507a1034637393a880531eb4212402583be3fe200fc6c30d39005e18683c9078e045c39083c31756034410488c10dbe007c00b886f0c5200943254017915a045c257917d05522eac06888c10916123c00f85670052005c1e283c902960b349bf8b8a891f045c257867725d62212245c20902ae1db208bc117111d0f0e08b888f07920f1c39088c11756122c1a683c311822eac1a680d1119e13c490b448b87920f1c39088c101a21b7c5d58871061a0f0c44588cf110e21ec93080d701b61e3a1e1c8c101a21b7c5d5801f078a0f2483a87e5104242a4897815100de155c26184bd0ca2199a186cbab069e2302068c01f1171021e28e83c2804b009427684fb10e5009643a84f511b1007e014801f004a005c1a083c50792034425786eb061a021c25f8ba8861b0f141e480d1148e12bc08b88c1111e22b445a88850cee218c28e839f0cae055c19d886d03fa04cc0bc816d0e161ca43b4830d055241e41bb81e7097a1b245db88a701b6099c43c4087878a0f240688a47095e2304043850b115a22d44428841107a21b428e839f02ae0cec5c883c382661402043c8a1003e005c04384e1095e045c01483c3111e22b4420886300f2051c247848b026634ca247c029002e051c24748638cee1bac285869c89c3034425783c5078e0f2485984e110c5034625790b310ca0344431c8a710da22b4014801f004a005c1a0814702662eea068c4af116a42cc436817910ca22c45c08863118200a400f8025002e0f141e38b6113fa113443c884101a20e840ff834102b24822432c865115922d608b83c70792223c39088b490cb21947bb488b87360e845cd4865822e0f1c1e48721111d216e33b906c908b1bac2a048438d821a723ebc68d1e511e3e4638b891085045e08b84af9182231431d88ac822f230408b8b8110ca13ac3c787d7054212bc100837f069641ac44589908faf045c1e48f7f10d91e3e08b83c91efe21b40128117002e1e3c0f4817517020e744608029003e1f5c45c88410dbe080c83a8b910fda21141a0851b078a0f2480f8b7c908b0f141e3845d089a229a3ebc11710ca13ac3c781e902ea2e041ce88c111a6210c5ae86df1f52221c42d46b58dba075a2f6c2072681045e45a88452166045c40b85ed095d0ac637082b08bdb23043708029003e009400b88ad10da0d0427a837f05630d347fd4117908a42cc45a88c109d60ac445688bd10da2e1c453829b10f217b406d8a8302f619bc28e839d0052007c0128017078a0f24370820106fe045c4588a47110a4a2c1a041178dc220a408b87d6856322b442290b310da22d446088c910e21b74275817b0cde14741ce8029003e009400b83c5078e0f245c988790d6a1df441488b1148e13841a08885114e07f415846b58dba0f141e48b930d6a195432b88e5116123261bf84eb0052007c012801721961e1c39c908502660d02422c8dd130a0a9446c88c115061b7c4228b8711924bcc3f687891521261645c88dd15062f1446083c5079222b44c288b1148e2f044424bc589da22b25e0c335242d237646e839d11820f141e48bc5115a22e445e8b93116a21044c2851b09da19bc8168bc111612f165c488a70a4223741ce88c1078a0f2445688b9117a2e4c45a898509da116c33788b10a5a2f0652387e1243222125ddc3c5078e0f247158e2d088238a25dbc3c5078e2eda5dcd0a70a6120f60fe820510792356106903285f30aec17c488b878a0f2432a86571115218e28f851d11a918a61e283c90caa195c43141158c5204525dbc0e108a52ece12c82789723036406b8b90951b01dc5464bb1a3a24eea5d5c029003e009400b834097533c0c25b47718ee246625d3c1ed0da12e6e438887a822b04545cbc361056e3e248234ad1880a110436587a7177d08861108039012e4442541c2a3095d27d654189f48abf406c288455795a2155c2af859e9727179c2f28b9190f22d844534b8f9fba0f425c6c20706924d025c5c3c3079242225c4c3c5078e27f23c7c3c707921e3a5c3c3c5078e2d7a5c0c50510c92dfe36e80d908be179482748d78632091a445c88b148e235a5bec8b10e3e2396523888491c307747fc48dd91ba238437188e491bb1b7436f88dc96f7084c1dc4871852e12ba431c863148e21c25bcc6dd23d921961e383c9184d123e437848f10c92dce15d82fa895f00a400f8025002e12ba5b0c5ff078a0f1c075845290973d8c2488f48891f212c201801f0786005c41e808700f2) (ReplayFast.packedGroup 6 0x7b416982cd06a6157414b824316c12e2e17885230a4e130c61a41f38d1a3d9a0f6cb8b03ee07cc0f281ed20be326a5c8c2dd20be32aa5c5c2eb05ce307a5c4c2e321312e1e2c4840097032ed42048cee96fb32ec668459d8b1616725bad18708792d8e30c901087f3149c29483f896c331341268ba496bb03c43ee4b5b8aee0b849b14b478a4e14946438cbb19bd298e2938525191e32ec6814a038c9a1534811464b8c96280a4fec4c3084127a614d82428d8b27f45ac46bd8882339234fcc871916110464244cb8d3e132c4f44347867e2b9c4cb834714b1132e27581e503da132c0df469f8a4614945318b471681132e27586c50d7a1494294869f198e32848ea905f198233ec2658ce4968f2d342798b2e95a32d0c2768b3094c7298c27c84ed168d2a0e81089ae89ef28745a68b4109ee283250eca1d142613bc5054a63966a13bc5964a1d89e213f45a349e98a4a27a44fbc9f709f64d1a4fbca0b09da281a4f4c523141a148c8f48b2e92cb036488f466d8a0a42da325c9e913ed0e0633689650702259a012c3510c964bf419086b7004927f622e845f16e927d60218eb893db081c37092ac93233e5c8b74477821e124c23b46478af2010424886468cb715d424b868b0e0220120aec65b02ba12da4c2c6e30c2101a6034925c92bf063434092e892af22cc0de492d918606f2472c7ed0f124f22471c2e31ca52386074802a91bf07540b848dd918a294246dc0cd018a229246ccf971f324fe232dc4b522de196c16648d385364782467d20107c9232e6d38f4b08163d7a2b0c5610b161624036802a919319d434d48c7840a01e484993b8802f005c8c648c5802e4cc23cfc0170f3d0ec600b83b08a93005c2a44187802e061a344c0170d11230e00b913a9183005c9d948bf802e41fa45ec01721ed22ee00b93ae9173005c92448b7802e2d8a45ac01722b5037600b80dc8bf3005c2fc48b3802e4072458c01721e120ce00b88328bdf005c2f746a3802e1a8a457c017200d22b600b8ffe914f005c7c048a5802e3e0a015c017005515ae00b856a9143056437390fc891318bc26984888e470bb43f887232081227e1dd86cb007642e2113c10d0c4a089a44ec30906b5226e0f58ba68d27080c34945578696155a44ac57115a1223e1d589f48b33083c2cc488da4b65002442c0d921b5220e373933290ff18bc4af48758aea27b23e8c20f0fa121ce29188e290df056c46f44338bee10ca41dc11d107500060008c0490d3000465c486580022eb2430c00119e121460008c96907f0004615483980022f4a3b6c00119e91cae0008cdc8e2f000467546fd80023332071c00119d9005600b827b002a038a02bc51d00ad1a4e36c86928a5f07f4297460fa6a21d722b4c5e525790e161be838486cf05f498c433381d24c7205fc6e1017d087e74f824d1ab5076e2b885c8804f2214437802710d2271437488650bb23fdc15282a3045609e405a88b30cde05ec28d86030d0a00541d0821f107e225441c80d7041a430c3c3877f0e36076c3b780f31fca0d9c03980710e56044412d86fd0a89009e013885110ca1c5c0658869045609e42e282a501de08b483c8015111a21d445d837d0bce183c3b6887e804f1c5c199886910ca0a94859936b004e15960708f928667005c43488650ad215642b285611eea0ccc260c50909812146432871710d20a8485988508edb08b419382fa8e2f1db444a871706920d2c430471790de20fc00a88851fd21e0c3bf876b1042400c38b86e7045a08a44418309115e21cc33388be8e2f035c119828110460d84357830a8d4b082c38b871920061e1441186a50765221644288b6911701dc079488785460d6a442c865216621a2432c865138921ee375911290f30004638487780023222432c2a510c921d644a82a1107d21ce32a88be8dfb3f1c37e48718cea40c2437c22d045621a483c888c90db000465248519c6e226c104885090d3230c454863b117d1cae114872a90cb08ac98f885f8c3209e2424d10727952106119926e907b084c89b47cd8b8a488232cc2331fe6425c12a4335849e3912011c3090985005643b829b002a008c43b8335004f22dc452845b1175005643b8299003a08a400a8027010a353a29fc0d927ad009e193887700460cd414b853f1092232c46d889d10be036437380268a7f008c43b8335116e22942ab88948947082c9a0437b861213121a0cdc11b66093468c429183de0a52011c877053221dc011829b052220fc19a88a5113e036445d85e52166230c14b86d7112a082c8994291907e0cd4452889f01b221a40ff829b1176179414b88950dca44ca011c83f10ee08a41158291263e0d0445d85f5052a0784011434190d20d044618877066a229422f85e503fe08ac14b8721112a22341bf90c90b8a09e21a0c877066a229422f80d9052e225486f87870e36451c42a4291907e0cd445282150522142c46180231176117c36b8855066a229406c8297112a009e1a493d8804722a4013801d0046005414f92cb112a4e841a088bf115e082c9ea42918522457c45d433581d617fc4ab4291907e08b4013801d00461594114822b002a10e445285210bca03641488309115e0cd44ab91090d8605440f3933b06f60d04459888d040a22fc1ce866f02f61b7499c4335845a08a418488af004e0074011822b002a))) (q (q (ReplayFast.packedGroup 6 0x3b2a46bc0270dd222ec34d45918b22235a5eec1671c352f6e12388c3114e07925ebc1b7036207925e9c43f0ba512be2578a7c97a30bb46f34bcfa6e20d725e5c93d126618ec49f4bc785ea381a163c2c70ad52f167938d7f080e3c7a5ddcaf306b52ede18891d2976b04740154bad820603ec0f24bab80b64b12474cbab175a23a409b88e6975b04cc09a88f8975723c44858131120117f62fe91e4973722b434c4b198a922c625c4cb770e952df60c384e493c7067c34889e296ef00dc392871324ed2da62b79012896f229425b470da3ca0fec3864b5d85ea38625a3c3fd05992c662de843c89bf137c44d4a939d263a443488e6e86630cc44424a638a92139a1b8c37104dd295e30c85a08d4b15ec62a412b82b604aa198c33104661a92525c46301a1287606e810691cb239494349f590324cb21ccc20900fa0e62471c1f111c6377a012c2bb0049275e00a829493ab019c03181e492af07a48048f750bee1142498cbf504f123ce22d88f2916700d45ae489f9f4612123bac2e324e91c9e010814a8e4706b40f247059c4a123424b8e208dab19dc34e46d1943a485a351c0ad03c91a7e10990a08d270bd49af4069887210dc2de84e480af015c034466b80ae3ae2316c05713e9172602b89568b63015c4eb45a380ae16c22b3c05714ad08ee02b823a8a9f015c525454b80ae4532294c0571631149e02b93ee8a4b015c92a40a380ae028a291c05727e1146602b90ae8997015c92b447780ae4992214c05720850ff602b862c87cb015c4ea43af80ae2da21cfc05723050d4e02b88b2860f015c8a942b780ae44d211bc057224108d602b905a844b015c35141f980ae3f6a08dc057023507b602b86d083cb015c0fc419584020dfc1d7908483270d2c90b414580ae06b40a2410f80ae01a41fe40058016001405c40898aba18ac873832480af417c61a89310af2015c01d81ed20be462c29481e524fe2ed4498840519a9015e67e8057176a24c40f28529244e49fc0448c0318021014220810f24d61e3472691db04e22fba087c05717d1022626580890372079402192df003648aa02bc057126215d45db803f093a2eb41e84057821e24c42ba8bb7007e12741e8878d1c9a1be429481e524fe2ed4292819300ae298c6428ca1168e08dc90f835322ba311a02bc9310aea2edc01f849d07a21e4c3f887970e4e1e343b081e500de07b429185270a4a18945c4810d0ace48dc38282b71fa619341cf866b03fa1b5402b8fa70d262dda0c9ce4d0df214a40f2927f176e2ed42938525055232ec5318cd119422d1c11b921f06a6457462e410f926215d45db803f093a0f443c68e4d0a52079493f85270a4a064c0878195044a16a411a8237244e2f1a11bcbb50a4e14945a391db0d3e11045be4235926215d45db803f093a0f443c987f10f1a1d841dd81ed0c4a2e2408692371fa619342a786d5046e053a0cac193126215d45db803f093a0f443c987f10f2e1c9c3c6876103da132c0ca86251712043438282b70c9a07f42d14195821e24c42ba8bb7007e12741e887911f8e1e4c3f8878d1c9a1be429481e524fe2ed40f68353228a2d1c2d381950b921934301854b0b42107c66a8441085200241f241959736043e4988575176e00fc24e83d10f261fc43cb87270f1a1eec0f2806f03da043c3118fb126ba2a4c39184771fa607f43438fa683272f145d58193046a1a1c0ca8b9a846b24c42ba8bb7007e12741e887930fe207b4326854d1ecd064e11189310aea2edc01f849d07a21e4c3f887970e4e1e343b081ed0a3218945c4810d246e1c1418382b70c9a07f41cf82350326440c44f8bfb0ee92eae5e289310aea2edc01f849d07a21e447e387930fe21e343b081e503da2eac20f940917761a1c0ca8bcb0c4a2e240869237029e3f4a0cac9310aea2edc01f849d07a21e5c393878d0f761e4c0f2806f03da043c3118fb1152611dc7e98723032a3e9a5e5c1ed126215d424e8bb7007e0f443c987f10f223f1c0f28bc51756107ca048b9b177717242a6864c97371a345cd4bab926215d45db803f093a0f443c987f10f2e1c9c3c687610a52079493f8bb503da2eac66a8895177641741819275168e45141a9c35318e52f164988575176e00fc24e83d10f2e1c5426580890a4614942d4809523463d9a5e0c34d27c92eee62b914518852ede4988bb503ca149c2948403080a320482f8cd4976b417c6774bad8f2e1e4c39387f1175724c424e803f03da132c04485230a4a3ec485f935c97032c9c49e845d169524c691491a703c921760cd885c8d7b0a9444646479fae00e48df43f98b02153a0fbc6230c8d079682f84cb011207dc0f283f91702330435e9077020d1af66778bb5186a00cc0f685250a522eac5ee80f10d7a339465884371a1e024405c91b51fad1af607885291262110435e4bab87f22e0466084cb20ee02225c0cbb5186a0f2c21083df0d7b093463043f98a4614a4677888d19de2e041fc8cd503ee079408385250a52402c35e8afc9703100c1fc8b8119a92ea621085890b352e9e1438278974b15542cd4b9b994e425463f4b898aea2e224f9c34b13e52e4e5b185a1172316242104b8ba1ca2d8614d907286a7425463341ed97162e4463f8c1f05ea2fe408e82d322b22e2c60f8b9118fe07b41a9831116c10d4e5c58c1f05ea2fe45c88c7f023a) (ReplayFast.packedGroup 6 0x117c5984187830e1452689c2bf05fd32f66078f9898870c4c0908c4303c92bee15d8afb145532e60f38cbc970b0ecc90b877f200624e451b8965164517de226875d0bee4912227c8ef08ce113a13ec27d1f2d2dae2388cb892eb25d45394a5390b2130a4b0c961170a11745b541218242294a20bcfad082e291a556c3371559302e02181ad036619aa382cc0b09361c124bac34f12e9344693485630471343e26f8ca29a1b153c67c4c51824a048462882ca9a1316e421d432b8656263229fc93316622b7458e86e50a7d144633b851099bb33749354c8b8746017c2c890e7272633e45fbc6ed191516e62dc8bf699cf34246734d0b88c22bfa241c4d109053426802893b08ba2c9266dc45519b5341e5338a7108b629ba681c211214123d616e82f11cad05be0b7820925d923ce2f390ba91df23d447988ee8d9b1134225917f03c207bc3664cff868626aa4bac33912e933f647689b308ce26c267dca711212119c5374cf98aa247fa674c04119d130761d38c1c99ef0aec9ab4cf5a6d64cd2679ca5f148d33c69b5854e99df14240e14ceda4060b42387cfbf0566291a235c70f08d533ae4e583371551315601d8c5499d300e401e8dae99cf24e4591845f169133960c08ca499c7303c0e691e099c338bc6e8819b1e59337e3468fe299bb3f748824cdba67e2c125d2c55d17492abe1c68aae99b32cbc4998467166122869bb88a099af3c8c87d8e7099ab08ac0948c6504d600aa669c1e3037533467a490fb1d31333e79f90fb1d1d22e645c8450999b00ec9114ccb941e281422d8a0c99930aec1bb8cc78d8228aa662c629159e2c3457a8412998707fc5bf45fb8ac617ea660c01320c1228656e8b2f165622844d54cbf85e243ea259c3e1008a021445e84b3251132f60ef81ba9167102c459485d85de21724f6c34d13d91a2601386889977081c9ea4cb983fa32e2630c5730f81228e1a688a28dab1bb436a466d8dd619b2318c63118c102ae20c80aa976313442a9843b004215542434235846208d20b4c20502d11f760ff8bb0810f07f404343bf806a1f72110c3bf0441182636e8608997305647dd4cb78dba428a4dec9bd22dd32d633193ac916b009c45a4cb3923e25345714cb1945a08cc5474caf95ce248e574863b15b91b6657c8b530db22d2a163c34f124506160c282c6995b2cbc58e845d12652f467a4849b1c450f365e88cad0ae20f343c88fc71f9e3f5476a4cad9d8e3d5c7a88f5f013a3b6a5e8ced31e763afc79a809d1e7d2bde73c8e411cee39ec04e8e4a8b87009c2e149fba74227ea55acbd12341297677c849d1c1526fe1a58349137d26764ce8349069e2bda45ed2e711790b1e01382c706f1294e09281e493f73bf47828dc71e323c3444a8f0893df009c06e49df93de277c52e83831569277e4ef838914a527be4fd89df13dd32ae4d88ae3169a28344068b2e949b20345a6450f8d42232428743c9814a30c2163c26d058e0dda1c7c3c914990e161c2838e995347845789068957b0dfc55e45c38bde170a653c209132d3296056826e9817302c7a38704993714ac64d4ca3873e08ea64dc79b09f213ec509465f8cbe07b264bceb31cde09346bf4c958bea4e1a649c9d51ff9031e2cb856a81830304063802a991f08041d94c8d8cee30ca645c67503d902269968089090d32260a081430055320669e90fb1af1093e6408251049e38fa640cd3d0496352a60dcd251be209346ef4ba385ae2e8c1268c1a97330b5c640824f04962e62643c4091ced32166c7825d1ac117362b893a30b99320e40087950fee49ac69d4c8185ae2e7e5cf824d183131fe7528d6898fb471c7de4c7984a2092c6a84c778462090c11ac2d70469304e7178e8f1ebe304c7a94c7586123e5c5234c73803608ea4c8c99106112c667fe8019163131c610c810698df2fe45154c6d83ce02cc4534c6785fe318e242908898c30dbc09282d098bb0de40c28b4706e905960b281e498b70bfc85082d098af046c0a34b4193ee2d0459784f51419315601f8daa98a30e940f24a2b864628ac1924c4f82364b7a2d7c8a706b502762d7809c8df715c424b868b2749027604e84410df6487a626c027005531261d3856b17f20ff418f4c4794de485c52c499da71a2672622cda104a23a4a621c0ad005530fe28788c90a2d30ee18493f922dd30e61b682fa986b058c33182bb064919962c3866492db0e044b64c338dd21a6a618c3fd05fd30be31882fa985b2cbc4168adc97a30bac5e84c2b97f20c92614c4b103d9170e2e1856a97b7162c4ea8bda92e71b74333444392e6110c4dd4be797ce35da590c58927ed07e61d281ed03f22c82613cf011aee101c7834c259cfe1014743416580320592611c52320a522be07688ae87ff015c1ff4bef97de29ca610c9d50481307e10881bc983b2fe40f64c11863207b20aec1c502b9303624e849b1d01302e24e8704981316cc590c67b0ad5197e590865f0ad5253622e8ada9283250422d894c980f152497a4c058a46300e1cf90529803126c24e8efe97fb125c7084bfb893a126c7a44bf98cc219742b54bf78b7a07b23d2c7a51e950596010816497df25fc540913f15110cb61fe832c97d318c43414bc5978a2fa46bd84051af12fa6204840b1e392f9e780840b1e212f765ee8d8297c33bc46b3840b1ddd2f7e6aa8ecd0816)) (q (ReplayFast.packedGroup 6 0x100c04e852b0c060b4c6a8409d85464e841388e2505460a94301809d098a3e8c4f68be7252e2f7c5f085731f9e200c3a682f10b6e31fa04ec29b0c2e389415182c10dde0a9401384030b2a165c20a84bf079231242b18a61013a38844a98c6d090a45ca04ec271054a0b4c04e80a70cca0c021e4c2c11c4a12fc20a85970b2a100c1388617016a0a8c37782a514c20f2471080a512a6394c61190c717e5388626b88e7011e06cc2a043c9816a1bbc152802705a6027405383c90ccb43b4270915e879302941e48664813b02746f4d0fb18fd27b64d293e715aa2c244f68a968acf12a42b34d31880a34a2636d05312a530be346868f1e3530061b68de887ef0734286416182c20fda5fecc2f1c75268e2d48e5892eb127469841db83b62012473c1b921d90fde07483f68fa330045fe8e0885830b042638e248d0f07bc63645279f46130a160c61908060a8c71284c31f46207416086170c3616542cb841504f20a6c15182a50c060964710844b1c8e353c4d18cb30d161a1c3e842c192ea0a8c30c8e2509863e8c40e84150b2e165430d86170806009c13888db11ce2e64293856b0b4a3e8c30182c10a4e38ea4bac975080618641518e2509863e8c40e8603171f268c342889892eb18641518e2509863e8c40e897505a6127c20a85970b2a186c30b8403054a180c13c8e210896353c4d18b8f0c762e024bac2a517e64b7c18048e7804e07e43608b648fe7083410188e686570cac4ba41db9f92076a2e6c035008234ea04ece5f1c92398c71e809d1cc10b062e687f3134506260c4837505820de401581e703d201b274dc01904bd3a2e14d8f96917b033406288bc9d0f009c456906c9ceb0a6c7fe4ac1940e2b741bf8ac09aa331fc7238d4f068215c487d8d5108e939662b9920b1f792bbe17a8d229387270c4d5834f15dd394e2918480858f394c1a482c69ca723ac1a588f6933326fc4cc42d985d60b6469c4e419e461244799426d84da15aa71dc2fb23ee0c0271bc14104490f462b8923307a112ee8b784ba9c4b389415182a51c6e15f42f893a11d5538de9d08efd1ae63c3420593e69c5717c419a4e2984a23a3a712c96d0b2e0a6c3cc800f21ca0cd2710d06911a6303c8f183fd0399320e2b98fce9347391c63f85450ae2320a4b6c29b08423e5c19a4381870225b44d1837f1329331600d8cc49c2326cc476845f1351383619c89869bd316fc3414b85970a3b7a58fcb1f1f8119962b586650b710ffe2c483fe9baf3aa41268e6487f70fec3a24dd59cce43ec77e4d0f9a1e07926e8c45101d243925c7ce4718fe45042b88d3b1c7a397c01a8b8f0dfd173672385cd18fd0cd619a8eaa9b8315f48394dbd97f20c8a6d7c5ff1b5703ac14a4da3a22a15aa6cbc337154535ee03b89389aa303c469d4d4b877207748264cc58032063c4ea40ff801e03fa63cc31f1f212e465c890109887227c6324c0b82420b425bfcf970841262603b820516fd193e19c898889774a6425d4649849a3a8a2a3c64f0a8e19225e3c2f11de12e161708e62866b31e419a4b6793aa43925aec5e721fd0cd619a8d46963f0bac1738e7095eb2f1c72d434582420b3a195c94b068a0caa565d34107662bd45c1408982c6022420b4443961a110a530cb3315ba24cc4d58b2b0dc247b2023c047074e0d6a023c047105525765658ae906fe284a4a7cb05242e2b52415c08d09670a942d0441d96c641cc9728291232d011e023835c879b2d747374047808e10641e6835b1f3e45ba1e6c04707c2009c20c835b1056107420f85950b2e12cc021894f114e2bcc2b583cd1816418a1e6c61b0c32180c201827105fe0c5463185b9079919ae37091691f6d12ce023882b0c3225748748597083e10741ad841908062984201835b05a6009c259827917f217043354a618c320b4c335827905fe0aec46947d18fa22e124aec29b105525266f4935890570d6c169804719820f84013841908060c9c03782a722fe107420f89c712ba2984021894f04e2229c00a882b12924422530c2a722fe0f8421c866b8cd6333a4b0cce7199d257620f841d0832011c153917f06b60c9c037827310560bfc4a4cc630a7d228624282fe905733041f08027008a41c417b88a7002a4422335c66b21f63a2c74d8e87112a36f2335ce7f1e76373c3a08f4a878b168c1e246479e8243ec748410592c204144ae845f16cd041622d84671291020e02281b5035e19aa040c45b163d011e1ae8c43004e20ac0418081020a03f420c832714c200ac05681e511420d6c0b181010162024416980ef198a011c2618646998b04040418081020a1a2409680fd089a0a940378cc5008f107c0234d2f8c4a395a450c10501fa310c04180811141191e7af8e8f0c8e3742621c10104f220ae13980830102009c08280fd020220ac344811b0056230c20c8c43016533d687d8cf389223a32621c5b5054a15ec1e284c1194233d43ae48a1804e0d6c1ae8c4314c24d4a415c0270106020408280fd08320d6c1ae8a61005622840b1841719e620ac690d32d05fd22860418081004e03f4082835d14c200ac1ad82a508320c9c037814705fe0c4c18a848503ca02bc2268d1d19e2176c3cc8705083e111c4504d1d854a1dca4e9c5e70bca274a09bc137026a25a2530c11b02420bfa471ca6111c50976771825d1e4114fe29f8b1d1266) (q (ReplayFast.packedGroup 6 0x40449728bf91a1924066fb9367049a2522460c4c30612312452348339942305c8a5847a8d4b41942698c2913ed018603083a3029615ec80892e50b0e343231accf50b1f39ec75d824d1b1916364908951071a24022b0c027042223040834509849a3562030c0610b4103761bd835a80c303740308b9081bb03743b9441d918222fc15340dd81ba052c28486970d2a142c2ea85db0986107417f835b004e30745298d130b19107601385db0baa1a5c34a82f7036a06bc0a0814306b60e9c60e8163061207942c7883281bb18d4030802704e609dc1ad841d009e0bfc9b982bd062615ec352901125ca275c1538c6901ba02cc2b0441d86b609cc17b8a1d054e15ec20e4a1d80c209dc2bd901120e63d348cb46358296176c2ea86950d2e287431a82a6944711dc8084635804e0d6c60e8bf9051e17e415f8d1315e618d4184847b03ce130c5ec926925612876013936b183a0d6a456c97b14b6239453d436f804e176c456869c868b07941b783449433229c19247b1962e17b229fc7b1092e39f2211c53f126601dc4d5414b82960184013827304ee108c2bd907325ca205c1ae835b05ee0af402789d7054e086450e44238296205c030802704e609dc2bd835b20e64b944e3842293ef148c82c47cb8f961292211cbf9064a07bc7a6842293a72af456c47b19d2e3a02382ce7321f63c92323cb8f054d13be53f84ef14f1139e27684f9150d108e14a82a68297052c2114443934e01dc495442380c22e4a11ec2bb06b5052e2118773029609dc76e8f7b038617542ed802704e60d741ad84c3098e05040a182f717f20c9445a82a7047a08fc01588c3118a02cc6038ab888471dcc511814b064e108c22184fb13ee4d144fc8675223a1664068869d140223fc22d84c30d760ab4502444382960d6c2118327242e1dcc2ed814b00c209cc13b835d0986131c16984030886013c17f9373057a4b944eb82a7055a2b3c32344438986052c628835c8847052c4b587730bb6288c030827304ee17141938aa918a6319c1ae84c315961e1c3c287b10fea314426384c3009e1c1417f9373094e0af4529867525ca275c15382ad18d2139c2118c8713a604cc22149d39432274c9874c879bda37ec1268d3298cf052c5714c539552052c511806106ba130c6298c5185ee3142629d3730936125c6938df3049a3782271c18309c5008e011835a9553052c1ad465f8cbe2cba511c4c70986052c1ad8773144609dc55481c30282050c17b8309116a09dc76e85d5004e09cc153823d047e230c01588c501664bbc55cd3d108692aa60a5835b0986058c01387730bb617545fc8a2304e6131c03082770b8a0c9c4b5907325ca0c9417b82bd009e275c15382ad165e2cc451985e721fe42ec5674631a3ce18c2511c14b06b9197e5988add0b3224ca1f8c0770825052e13983b702960d441f8865f18a60bfc3b9869d0ce219d4832884b9552212a32fc29714450fd66c88ebf049a39fa1f8c14b06a20b4c1db82a10746009c13982770986131c2018ab918a60bfc3b985db0baa1a7432f86c30ce222b433a83f120ca0fd425e8f7b1682339c323465f8d821b2432f4c5385ee27d43824ab9852e052c1a88a23854212d666c84b482970a8414b814b14e60edc013827706b2314c51187730bb6175434e86d517f219c433a8cb51572422404791fb1ef63f2c1924a2394f629f43718a2298a70d641db80270986131c3b985db0d3a22b433a83f114a631467e5830898933144996414b80c22e4c14b8359076e0ed41d1802704ee130c26381630cc6052c19287730bb61a74456867507e2294a511c9ab14f6288c2578c4914f9314640c8faa9893441c943414b9f2e0c4452388e3023e023c0a581c103063b74007936f194518c61218c210c6208d25f3c12727212f8616e8d3896c724245388a671986276a030c04700c2406c20f8b6297bf206428a41159e3e3b447748f39022a3cf20e2c1c511c52d5e01d8db8947f28fc16e8b56947f3b9c1708e7080c3018402347bd8b6a1ef2166cc51059902268bf8f7d1b5d01860308403210101865b180610112105e1a880468113011c1398061052e0a846608089082e33ec667441784e60a5c1508cc10112486c1e68cd919ce4e6451f40898986022420b81630cc6322c40c9294971f36bc7be88cc96c742040234061808e01848404aa9892e12347a249f593ea319251fcc6311c512d6519893315362ccc9e78b3080c3011c030841f06b20f161698cce80c30a841da83a3004e0f14183903f03d201842bd8ba51172339a1e2c41f076e0d6420c857b16c64b942c383c5054212d21e2c3a3078a348225ac4b5147d0f165fb83c4947f319c66c495b955228fc4ad8ff2879b0f3417882f31bcd2bb65719389141926fe11882d7036e06c44ea8664933326fc576834f133119960db81b10b6113a62a484e889ff326c27f8b4c846f08dc13686648d033194340932c821f015c0f2810f01ca00aa5c2d2850a89298627d921693db33d477c46a381521a8a332c2371b450f261e48c871a7d0f26202840b1a810b0608e852483b7004c61140a7892e1a2c0ed409d8c320a8c9d08e25013a0a8c16082a50c06029c90984c51f4627b494b8be714820f24169889910b642cc165808f170a380c2058c52879315cc7de87471f8e15143468be0814f180c2018b8f0582) (ReplayFast.packedGroup 6 0xe3c2aa9058875f0b9c8458e5087230fbc614436f869e1e3a18fc4670d890afe73190fb1df10ade7df84c283c732f46d740b39e163be43588dc481174cb4240848706120a341cf408984121fca00fc277003e321c04482bf03c6084c1a88ba51519007e13b808b0166022415f82fb060208541b39035004e09cc20e82a707520adc43186eb0a16007c29442b78602050c67c85fb1c762d941d786c32532275a059c2770112022c15f830105f6050c10a8367206a009c139841d054e02cc41985b51eea17fc15b40b38d0e02cc885802a847f157432e831e838b12449ae408b81121dcc5bd8391057e47540a182d30806009c139913105f6071411f881d1c7631942ae8f7f0116191c67389ed0cbd022e650808b0bfe0dba0e2c1c50ee50dbe1b78daa87230c0415f422584620b5c112436f8032091a15fc2bf0ee50b9e1b782eb05ce0bb46ef436f95ea0bc41798ddc857f022415f8c8703c61bb41d1827713ba070a15fc089216602245bd8347057e2dec44742bf838a0afc044913d1ca22e948fd42bf811207141d4827703861a5c4ee4291807645820fdc5f905ce0bac73741c581122dec15340898ee602240e2829107461bb41f641c58ee607142bf82bf04e60a4404485c506de0ee40ee81df209a42b420d8390838b1dcc03082bf05220a5c04485c5077207ec2d183cd080629bc304894b038918264bf8b5d12dd0e462cd9073174a161c590832306560b2c47183908b47023c15fc089057e0dbc3b942bf857e1dca250c0ff1ff90fb64ee83ec857f0a441dc81df04e6352c2ed82bf0d822ff48398322857f0a4437683a3144508fe15e82bf047d0a463b980890b460a44180834704e60a9c44784a115ea36bc55a88fb01d220643de904c8bf32f1c73142918522023a29ac26723f5129672d91411ddd0a4614884a4847f176c46285f9047e09cc4eb429185221dca252c2a70112168c83180ff134209cc6d78ce71a9d0de660483788943339c55a44239ad2103e2488d7081131dcc044901b081e1bac15383a903c60bec180811d05221b52207c1e3011209dc1a382a71f8229cc20793d1011e108c56c8978881f023c2078a68884723a4707440f92c6371c779819b1c1d022604486f520690226044840f0523078c2ed85d5004e2fe41399317118a0a9c2fc823f05220c8a207c08f03c612fc139841b068e103c4718c4912a62cc459989ab15ba281c59586dd02b24892207c347097e2cea044c089081e078c180937505f60474022908d04ee1bac8008a228113106c207808f097e02220e2ce0b1cc61a4c77c40898652078c13982a70112108c25081c512a512863ef8422881f210c81a436f86de321c030857f094233ec47184a5081e1e640078013156609cc46044a5990e0dbc250883719f51286030841b10860dbc2ea8c8700c215fc2e283271206247441b839194e629bc36f853507221f9430487c917de2a044bf84a5094201dc87e491d937a45bc5db8990906f20dc17882f31bd5240e14b81e290870dbc1ac46d5a11a288a1b7cc871206078c376836f0aba1b541a880610afe322c17f43ed90861bb41d183ed19cd240e0f183a30dda277247ec92511fa24741bf890298bb438c0304b3b94d21f7e53987df14d5078e0f1835c8fbf25e465d8a588deb106c03041e383c61dca34ecb5108be2ca20f1c5a30dd609cc030857f215a1e6417f801303c6007c34e908d26e60a9c59d829483c701848e585a30dd63e6c0f189dc816705fc05945a38fbe1bd413980610afe0c9c99a85dd0bf6321c65a8c5d0b46238c44745a38b460b2a65ac7df0dea01842bf85dd190e0bfc2d1835a991747641684c5d8b660e947ca8c5d0b470e9c18a85a28fbf1f7c1534c67a64e247a41bce1b05ea39c23efc35d18ce09cc64385d500c2473c00f827b06b64dcc6d7883719ce1f7a643d1d500c1319e34b83a913bb1a5451140e99f323e5c07449d99bce1254746496393ba258c65d89d898b738e424a8f62871f2f640c1838e85270a4c1204baf9eba12347ac4ab3956615745d74c5380264a82628c4ab0952343a614c8e108a1305e17a8e1285930e941644c079cde06846dc4b9383c23e6a5c8c6eb216d0dd615d8cc706e92e3e6628ffc96c70db41604b3b83c21502451c91f127a228c49a48c191820d62583d1e10d9922fe45f838695b301dc5b14535921e182447c853512191a2610986888a6b080c29a4acb8902422255eca0115fe13d458146a58a461a9255cc2f703992ade1ad85af06492abe0e0904b19492aa601a803f1a3d274e49080fe911f29c44848a590b3229ba325c0c5019a00aa226c23105ae38da124c311049103a6226844b01d24dba1c7d05917b21574531438783d207840dd434586260c541a2889b03c90e1632589d3070a2aba0ccc3a3074a06621c2c35f070e192a0ccc38f0332223c1c249bb84824e1c0318452871f223c1c7819891df23bc4dd845f13912a361b38c5a91c303944704a8794b227e41c18ab093c33ac41268d7893bf49647b98b0691f733ec4ef89e108ce23ec48f43ed803e0dbc5fb83ed08961144072808a81032cec0408b38803f1aec00f48438d72210a53cc2a106b90dee1bd8358943b081454648f589223a520a5c8f5156d01860a5806106b1254614b835c924306d40d781e48e4f0044393414b874e052c013857b2626)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e460781730aaa0f0c859804f1ed206ec0c0817c8377013c65c83870b42100c13c80270376084c153828704d2130403684530056339c1e693a1188e0afc17f82bd06b513062d084151f26339c721417d804e42cc342819102fa230c6528487050e0ccc0368ce7082a16c21b8d27d0bf60dc20f5c0eb03d61464260920d0f7a020c35047bd81d61464260859b0b124b945d2907303d60f0c059c6351fde09e48328c0f16f60a9c46690b30d0a339c0fd93a1016518d60758279174a16844e383c321663fbc60790650f7a108467384030986291c1ac82d30c6a2dfa3dec453119a1366197881b054d1306075859b0b12161c2d08ba503d60f0c85984c101fa41945d480fd09b2130a344c3a705ae47741ad8b9e8a3303ac2cd85870b42100c9728ba5138e07ac1e1802713de007c5bd84c120ca146434a854f0d2e29d460e91fd075e224460c8c992281146645a85a083d722e40e184eb03d632e41c38cef078603ac01390b30b3641cc97285870b12153c13c8519181e013c03684530d12230c93e8ce706ba0d1c0fd8a5d0f7922e60e184eb19720e1c67783c301d6009c85982ff265a16842cd85190b0e162425e89fc8a334e9c07e85a10b362e9420f85870a3222e44998b1d166248fc59741eb83d6334a1e1c0eb0b42469c2be89fb137e007c8ea83c2937f15f44fd89bf04f127ee0668798937f15f4075859b0b0e4b948e788d1234e2e948598685032209cc13886a11fde473492592b907860e1c7b48f930902339c2d8c3cd1eb238bc5b48f5e81d7009c5ca80ea87ff0a6c87243e1841603ca075d1c901d60a9404683e081d70a94075829b0bb23e44872815f00321a846468c33137e44a21f0c0eb0bb21ba47fb809d27e6484c19382a521660a6c44683e10546009c3508c8d186613ac3638c2d07fe16c461b8019224d16c636084c70a334ae456543ff819a03140d881b70b5e16c400d8487098e42221f4c3e900aa01646a640eb8be60f842ec86e91fee03ac1c38279181e3e4a075d06d07c2170c8e480b5014a06dc0d880c5019a17cc15180272166097c07581e508a6236c1ff40eb854a14648e485f3004e03ac4708b67013a112c4fd83fe976f24cc2318b2e92c70bc44b149fb898e22041ad45c38bb21a821f0c5d90dd23fdc15290b30d4232346198173037206d40d786c70ce610dc14d888d07c22d9c2638e42886f09e4607832f1f250f8615286e90bb20a8c7fb8027008e4b5c8d3927f011a3e7c1f088bb0b2a165c21b85c304e227ea5dac2a306b92e5645d906c9727023404e4b87868e130c1174b7f93562cc458e8b33131224ca5bac4ab03c92d7671f82e11d412d1e829884a868b050c02742cd868a0b324e2c5550aa248d22c1c9c50b052cee2698ca296471f9c0ea90c0964307547c24b1986920eca285c0d70bce142a587c15926f9196619b86588b0712fc1f585831726114257ac49d1a591ec61a687b095b3081403c86e1069a4f8c9eb4a858dc6116c85a8cb6938b0fac35d86c9097e4a7a0b6c209177205b2259c92f1f5a0d6207ec0fd083212ca07ec2a50b42100c4e28ba515b22acc54291a701fa040407782a1008e2bd445c8f191e1a371c77e8f050ae2225401d86cb1e121e5c2e9871523ca3b3a57ac2a1008e2acc542822e95b32acc54291a7020209cc15280ef00c23c346e38efd1e0a3b3c733803b0af210149114ab385424e82546c2a5161a0d245674a8b9dfe43ec7344a85854a107c2d04a81880a43ea53dcce918a91dc63b890de90fb21f49cb8ae290fb083c65340b99cd636cc72e8e611cb600ec2d3887d017129d62a783a723fa0ca252dc54f1721227e44f89f494470b8c93c49ef8bb201824f6c3190485240e10881c10282050c48149dd87e622044584513a0ae073428949bd8d5e4a4a4c8cbc11411259e50784611419258e60b8e6c9283278473648a587e622921e1c211078524965918fb7146d229645280de895712ac601491d87fa30040f643f7a2fa0fda481c9ef12410dc614c837091eb23d473f48fb8cee1bac34d489b8612465c2004371994a09e2056c0ad113616fc1b848e982c222c2473c5a9111d23764a98df704962522249ce0b1df2124c785485990b23efa467cfc70f81231e2ba9016918b08a4035802a86f3009c1bc48c1851e304245fc4071c4d223e2b78b9490c73f0c6cd484385e22f82380cb0f128913766a182e11ac5049e2ba8700815f049c05784dd16e920ce5a58cb716451fce0fc82c08fd743a45bf45b98c3616e23efc91f242e24e23e4d39b02e102269f48089141905768b7815c8f7b296c4168a7a8f3f30346f042c985922d1a3c7c81706b91e069268966863f041431d831e830b00840c2826e8e43082c86280f282cb0d6c04e40a984de329405481648deb326c6554199874e06641948c908dab29bc53484f914e91b1626b88e68d632e1c21046879e66125470d429185221b2a00fc619003d13ce128936689cf42f45a043b98772139c54584f3150905160f5814487930f24742465f8f020b9a323c027117d13060c184c08c130d3465d429380c60a4a2ffc3a317ed17ee0658d028bf308b45da45a384522f6a115c3bd119d005e11580168a5308a458c414583ba0512285c465118d13be39088dc844f0b8c113441d804e1e7a1f6cc251d1d0ee62778a7a863f1fac18f8940871f) (ReplayFast.packedGroup 6 0x2e40a98aed0dd605ec1bf816d064e464c25f93df1585054e0bd837f02da01d4193840112ba054c48d82a526d64b642ab8bc1157e0ab4561415380ee104c0cf9216817305ec043837f00ea41541938abb02da01f4209809382662b02043c0870b4210044ae80b926d601d404392d920aa05b4193817b03fa024c576837d02a62b7a1bec5010c4e0f7c3ae8ace812701d40438093064e05ec200895d0dd621ec8c98ac115c212fc56f865516d502e604392d900ea41540b6832702f6247c03b8b7913122b7c56d80b90b062bb48978ac08173021c2d0409380c20e6400f90e280eb10044ae80b90bb201d41cc801f0b4101d682a834d0802257405c85d925b201d4049416d8dba1b8404392d8817305b415280b903470a944cf4075a0aa05ec1bf807508a631ec1188fa31585024e82a86dd02f607f41e0809316321e0c41092ae82db41540bd816d2742068c1bf86e100ea01f4209812d0601068e9d0840112ba1a842759055010e247c96c807716f2024c56f8fa3046209543aa87e9205a068c57140b982da271c9d080fd01de0b4c18082fb239a047496f8279053209bc8f08091003202e48728de880eb415455d837d086e246c200895d11ae01d221bc40112ba235c96c86a109d62ac41a684a30f0e1fa45bc8989205a2b0c55f8583158901d614c92d920aa2ac41a686e102f607f451483b30f061dfc3b58821200620d49ef83c1158624a425f807486fb4154558834d157605ec0fe840112ba17142ec92d906d223cc51443698532007a0bdca1106d223fc4b489f9069a081c15292d90dca0ecc3c1882102f60886357897282f727e41b488ff054a4b644b48221141a27ac200895d06fa1414505866f02f62b021bec36911fe27e415292d912d208845068219080221144ae417b89d627ac0bd851d06d223fc4b489f9069a081c15292d90dca0e6c433886b08022c6485d87870efe15bc31b877d0e86133c329932086d327e4105840112ba009c1b485d9265e0a6c4e880d720aa1b841a583b30f0e1c6c83686730cea22ec500888500f6281407980b5086d0da64fc8369069225a21b4c9f925b21b9425187830f0a20843fa905506d228347c6837d140a18442328a010b064f7c504445380fa081c372939d16310df635786e50696199c3ac84a286d341544b48221880225741a6859911fe4dac472834d0b3223fc230845b14022814156899082db2a1c0b689eb06fa276a0b6c37f0712293a03ac87d15da10044ae850f0d4213ac82a85310fca208437492d90da605cc5608075064e485c4b993df13f2265c3578adf225e381403e891f15aa054e1568a8515b501d6200895d0d4213ac82a85310fda1e243f187350fc21dbc3f288210e5a01d49e4896906fe264a03ad0550802257435084eb1582225c55889f9132e05dc099914906de4e843bb93df02da44bc3548adf02aa054c03a8fbf0e1a0da20d1c08725b241544c48adb0b061682043d05513f22ac41c18177073a10044ae82a50bb2247c560813308a621ec57084f505364e84516863f00ee0dbc0d180d70e521cbc04387cf0ea605540a990eb0442095a229c40112ba1ba42ec850e81270f040ab90550cae20744fc8ab1073a224c44b840112ba1b7422984c110f62b84560863f0c6e43cc043872d09ea19bc28e8177073a1cdc3e987ef229243ac2f285e10bc6024c88d44c18782415436e8157103a27e457690a91581114e82a8399123e007c35a8ad4873310044ae8453064e4dac2ea85db004e0d6c1cc83a717f2296a229c0fd27420e64200895d0bb227e44cb81fd20aa4b6436e85c5156205dc14c8277145a4e2c2f38adb0c16148406d8809100e204441090030e3e4f7c64e83c115be08c47d14399880225742ec899726d6415496c86dd0b8a2bb42b48adb0eba0f7c1cc850115aa0ab456f442b816a2eca200c401262227e2200c38d108d0f0e7eb874b0e261d1472680390b4e025c21590d7017a132485f41db83b61e621d7c5a10be202721cac0fd083244621b8c0fd08320232191c01f26a90a5630b8c28852303f47cf41eb93aa26820ddc77b072906de45e8f7b064506c65bd93a083034054148417d91c24332095c2e7188d03ae1ae8b868117339c1f586cc8107020c13b8fef010603ac4e38ff101d606ec5d280830d4206c40db80cb241a18b40be81b91fde05cc06280cd0786009c859808b0dda0a5c34d8b670d8204ac2259039082a12048448cd91c8504ae0db81b1018a0334065812b0842162402b88af080104ae06584150986236c25e8c730cc9022e5d2920d054e3e64673818113ae0a540f58371011604ac529842086e310542c48881201d07ae1ad8d4e837703ac2d04181851a168a0bec271010502ce1ae92b706b5020e85981eb0aa215542bd86a109d605f40da81af01060a8407e82990d12324c7a689032742311c1ae83af1f462e1a041c1eb0af609e40dd828701d6154c0c081730d423fbc607817d010615541e190b3098202ca0ddc17d03d615ec35080eb241a154c13c818102e63fbc60785a1010606bc0da84030aa20f0c85982a719262dec40d826f0e4e18d416984151f2625820c0c28909b1020e906808282fb03ac2d0840303d615ec7f78279181e05cc2a983c321660e1c1b8817d083e3e4c67383cd199d05f60f585530af60dc465c838701d6168435084eb1fde)) (q (ReplayFast.packedGroup 6 0xdf604d837c83b7026c0ed47d381362cea0f5c09b03d51f3e04d890282a7026c0a947c38136313a255c09b09551f0604d891c8f7b026c460479b8136324a3c2c09b0fe502a604d80a88f03026c628477981362e3a3bbc09b13ed1d6604d89d28d4b026c3524755813624822abc09b0aad0b0604d82c08e87026c5eb410f8136043a39ac09b18451c8e04d8d088243026c090471f813630c2389c09b13a91c3604d8bac80af026c02b45c98136172211dc09b0475153e04d854e8a97026c2a5452581361492051c09b0145148e04d85228d9f026c92944cb8136132a23bc09b08ed10a604d842887cb026c1f2439f81360e7a1a9c09b06a50c1e04d83068237026c08d41ed813607b20f2c09b03c91af600f82788d4724ac58a8ad7134e1f1c588467b8136301232fc09b16e9187604d81ad191206cc02b45fd81361a8c13745d7854a007c2eb83d48a6b01dc4cb43d98d7a336a1d4c01f18b90e9e3468982874b0bdc08e809304e60e941d38ba523f60db434d82f711310e9e04d861716c610a21d2c2f714f2186c1db8ba50a6a0a9a1d1c3b506b90cc610481fd14190b5e9a1846113790ae68c792a2855704dc04782d684c708044cb41378322098c4d5813712f1098e098813314d1049e179868d024d0926177803d0ef107fe30d86170c32009c14a8b5f08a2010c0f48279046e234a052c5f322fe3742002c2ab1c2615f400283d90556384c20d8e1a800b0aac7098dad000a469c69240059c320aac709800511a23852002cddf03fe387400282511c0e01bc60d8fd7014a0ae46fe40a580aa0ef407881ff1c3a377c00282511c0e3f5c169806f183600e42d48a4904c602941af827b0492380215cc28706623e42002c06f03fe38746ef80390556384c2be85730e8a1d2c3b087131c3203c461e9025000a385c6fe8c1b0746162c14390691f22478430e830306220d7c15c8e008557386c15582911a490616013856b04de19ec0c242ab9bbe0aac70d43a384a2381a155c3a30556105474585a0874701bc70a840704a2306c70390fb05a60d64198c31111c50b5e6ef82a101fa34941288c1b179e381a155c24d1be107fe70c81ff04ee36b20ffc1ff1c2618642bd806104e6381c6fe8ddf012a15e44598d2501fa007c2ce824b1be107fe30c91a71f96306a0fac5f30a322d7a0ccd16f1f2e30d204dc199013505960ff93370f0102962fe82ab0e19026e8f8809b11220b5c1d286cf03ea0e9c1d483a3238a197c0b280fd014a186413c91e11f2643ec65884031f72314c67682fb14ce24245228331144102961d483a301fa0a9a04dc0b501360292384cc5916cd1b6e2c58c78847f08a42f785f5047e3252366c6e5191d1b1e07e903e8d8337846f98291049a349a35fd3e700f601f44764643894e190a344c2a115a9190e24180210c8519be2d38097204644ac444466585460372329c87f2111193652a86af0eed18d624d8c5a8c5b080404c46278d1a15bc501412780fe1534447408581fa021208bc127022d182e305840b117d182e6988d2c8c030f9c2fdc49f23dd01fe2b7864d21364122004c0f1005e1c2438a807f00123f7a2fbc68d0ade16a43e087f908df1d5c3b0846e8bab102c3fb446f8c4a11ba1fcc3bd07f108ae22085a70455128e66d90b326910c5e18b8c208063128c6f380311a85171e12c88188b77400c3b488348b730cdc11982548b631fc441745a397621e6400880131a2115c62b98b1b0f850e46179810d0c4a2e5a196c83b065908d62dd8234839715c47ea401d803a0e420a2c1e90289024e364809280c7018c0e541b1864e06c22b4c3cb14f5159e0d9809b0e45062601381888aaf159c6114237804e08da1c8c00f072114662c493b48a0707a42fb44cd899a140c8c84509964644e227fc04d1f0d07fe0fe81ff040223aa267c24f270913062ed85d90982007c07e82a10106133c030841b0f32455c007829918d24394139904d09b301d475a44cf804e130400f829904e609dc04182a101fa176c2ea84cf08363d34634904d00ea1e6400790e51b7a207477944cf8982007c14c8083054217642e284cf068e023c17389db14e22964510820111e5133e2ed84c1003e0a842ec859b174a4e8483985870982007c07e827706820b4c139808323fa0bec678889f15160ca450381a1094913062ec85a081ef03dc7f38984894700cc01e8d2c886f23f450d84630709100627f879a87fb0ff437286db16a10ff657286d715d10f061518046873316e44e3437f85a60d721bed32517d6016c02e8bd6869708c416b8b9d00c6019c5eb432986523c542488efe8653125c2468efa85ab06e435042cd859a2ab44e742cd869e0ce44c7409b874a0e8c04d80cb020201d45d1409ba41a026c0ccd1a702cb47145cc409b8d7e1b1c13b869b02ca180c1d283a7074602d4448809b05aa471432f82fb0b6e0ca40cc8747193e06e46828fc70b8d059616b8231074e0e8c14883db02c9044e316829102250b266178ef50d163bda145c03b243908d61458600833f0b846ae416d8a123a720a9c3fd059902e636086b9046a27b2049c6b9062a0b2203ac17b01260dfc03a8996812701d44c940878dc20d2c6354075a0aa05b4043807501261e0a03ac075064e05ec0fe83b281274154043817b06fe1cb441080b91236024c1b740b98802257403a9055010e) (ReplayFast.packedGroup 6 0x35c12a825310460a0403980710d5617a42f5825b0c6a15dc31281110e05075e4b882311f2e029464e89a8839f0a9447680d72742007c30181cf130e0d6c32b82331d5e0c2c12a825305020b8403989a2839f4e840e78a2b0ca206320e7c16327be26b20c6d3a10ccd05ee8a882e280f3284403c8a0902f6063415288ff12d201dc10290e10e5a1e0c04c8216831b284450780791412063447f8b7912d10636507817b142201e4504865512e6209c3c4818d054227e20c6c17b0bda25a20bdc51b142101e6508833113f201e41a6896880f328440c68a0100f2283419889f92756292c4b382a511fd01e6508833113f21b840eb89e50cc6058c0c68a0112d2081c1a683b30f061dfc39687510ede0cec15286ef11fe01e456c917908b2073c50285f303da19a412a8231061228ac15489eb02f60d9219dc18d0b410cc628f8a110a3606345008a1112d20a8c50784650a3a2094398871b053b45e40ea914683af06344b48a110cae280419d81d7141e1ad44b988ff104e1e242f689f9053a2804508833b03ae283c32b89730b76207a0ebca1103ae1b8410bc2a313f1075e50882a503ae23fa0c6ca11031a23fc10b8a0d066227e44b4834d11ca166490b845d141e28141f58b5f09b6155c4f244db87d617cc3318a4716821bd426d86e903d9155e0c688ff042e283419889f9142225a41a6921702ae4f8424d8a06838f0d3c32b89e702ae08cc0e34331854625a45078217141a063447f83e31421085e028818d11fe160c50280d913f228444b4834d0dc20cc439080b5042e49341d9877f20060a6c4e889650a43096435e4331831a25a403b88fe842f27e40c68a1112d20d3447f8583140a3e34507418d854a14840c686bb055a155c665418d8a420a944048ccb27a2274415686c30bbe038486683eb142225a45068331141e1b7407e834f031a14c427582a113f2156485d85c50d3106360708969054a283c50887e10fda16ec3c489e52792058c52389f9042e40640f2860f031a2f9a290ca11054a283c4b485710aae283494387e5104214849dc4557897e109c2ab8a128ae325a41528a0f1422203c40887e90f124a1c50688090de64c344fc429d853a27422acc207069a4d043c387e9141a326c8554557942218ec50345218d5e28441a789728a3f0a8447f451d8a3a1b7495789e5140e19040e989da8a3b283419882d68a370d3c4b443d5803e0f5202ec0ef003e502202dc05b00ba1d6227fce8b0139139624e8dea89734b7425c81ef05bd063e0c781e489bf07b42a4872289ab2be433343bb87760ef479a449580664d3a241c0cd009d0f0e7988e6f1b920f0c794447d8aae1cd411d8a630952137a1d8c54909ca11f41d8447f80920474112933c88e715d49bd43e388ce1b7c03b834f164244e21e9cfc918c10efe01385ee800300048eb42e380021cf2145c0010e0d06f6233860c82fb42cc263414f97a22fec24b8e3882472edc57f40e382a6238a02ac11f044a43b2025c4770b3d00362838183042a06f2000c00d10720a2c02580550e2e1f64434849d269a000202ac491092a053a025c0550eda012c38b84730f76204c311883f105e21b2025c28b001a20e417188690096148428e851f0a36168c3cc83d70ab2038c5ac8b7116de11fc0be40e385c621a4145800d1072012c1eb85210a3e048c5aa84bf01c5048e7d9804b07ae160c4359053111e135409182190d9d0b8e14580550eda15bc28e883f00820b8c38b83d30f1a3934a0986430e550b8e02084730ae20bc4436428b80aa1db4430828b0fb221a468087db0f261cfc41f428b892e126c0a7c86901c60f6c000400d80aa1db40068861107e053c000849b033a305417a8b88829f1a2c145886907b6038a006c0550eda1a9c38b80e3107e0b8c434814f0002047c006872b0566120c43b84a705c21bf487d840307c500362b7852103b20032171c6a70e2e168c27f872a829f1a9c38b80e30ade02d428e851f07963ed424e83bf0f1a1e4c26882b30df21d843f88b6d10ee129c1718775234a1bf40a789c089ff14845df87af0e9a1c543538717007230547eb8a9509fe0002353c6a710d21f668e580e28f4f160c59546a780762ffa321c4d11659053e3538643029d13fe169819109fd07665df87af0e9a15bc0ec46438a42147c95345b589aa197a216c5230eee419425484d303d90f8e203882b10c90efe41c872b10d215d424e800c8517147428d8875092e1f62006c00d0f4e49c202ac277107221b41df828b003e438c41f84690e961e543a2857704e621a49388e4d0df2124443c80e30e2e10b439585b524d2190c7dc86fd00aa2192145c273003e09dc871883910f220fc436886110d202542bb828a877f09dc1f182a500c209dc1df882b107e21941288850877f09cc077840301fa20e443c883f10ca02542bb83bf10d20f8e13980ef107221e441f886d012a15dc42e91d500010a2e24b81a105150156290851f00aa101c1f1488f8902414c2838bf2911322241a78e0c9113365c4da488185420d1c065856090d748f4240425f8d86097c7c94867a06a0a9a423c5ff10b1211620a841b014a107c04e422184424ee241dc20b010d20d614c8a32901312fc8c9463582ee0d92246c63518b6123471a431797a6441204dc09b062d1fce04d8c0a8fdf026c96047e38136315a1ccc09b0731))) (q (q (ReplayFast.packedGroup 6 0x12c10593a1132e1a84275805d242e26c202ec05d00961a84275820b274201c44d989970dca42cc43d88fb00f226bc4c980750d9a06543bf812d0ede4c0417f405d84164e841ae82208097082c03889b32742020c03c8263136a0174260804b11da0b5c5c889b08443020c09bc079011e04da105c2a100e2088410585a0844340d44d88b7b00f201c44d989ab26f223b4892829712e1082e1938071136626d4476805d0d4213ac376869b0cd223244d7881b1326082c03c89ab0a1e0aac9f480710caa08844d685831c210aae1ce807113661b7400089730bca20944d4877d0b0620a44d6422180e226cc35786572772261c40781d30e7240dc4bc420b91da26d403889b3216606c44d88cfd2796078e3f287e710421fd411040bf855601e2043c08f09b501c61518071132e26c437382a511da26d49d08a910f0e1fa43d689a5010e4bcc4d44087932e26c44da8a910f0620849d088550b2a165c30c80bf242e021c2758b9a817f26d437480879362265c42a84d5242e19542759181150626b40c183b080e3265c0388997274202fc15288ed041626d404c87870e361e0c3a886ef134a023435f93f32426078c442825512e226a411880d704660f844c380b5010e18647cd81e1142a0b7a043c0b5054a23b44cb820b136a4e8404c87870e3622144d485f301ae1dfc80191cb010e027432886af0caa0d740f68283135a30d412c86830bb209e205fc2a511da082c4da80990f0e1c6c3c188210ea21bbc03889a50d7e221412a89a9046217cc4a18079010e02fc3288655130e07b478989ad061219d44c982a90ee226da0f1c7870e361e0c3a882a511da269435f888504aa26a411881e28baf085403c45c58646353a2d9d1cb0aed15fe80d85748aef0a8c2bad3a1001115c64898a9f08ce2a8209bc13703fd15661ec875d13bd0de62eb837887ab12fc14543798afe0f5413b827305420a64871857f080603f42608c6919f2177435683790b6647543cc927d001e01d47fe841b0516145c87784f71d6d155e13c86bd20f9147e5728465123d147603a8cd6818f1654063436b86d609e228dc51b008200e46e5451b96ae39ea01dc03b148234fc0178db689ff33a46db80371bc1136e09b800489430564186445d93be2d7c446445985fe0d72227c1e127f5102602f8084880f406c023405b80b60212198c041100901968d5855d066246a40328758880b129c20a91a90036484c8294369938a41ca1b2c5890661093e128824f080a162c175840706ca18649aa801f06d2220425043659b0e0d943018d79008232044d18bc50c72355a1b2c3650b41101e6bc8005093a11e46bc4405a396360a1b2c40319010d3612786491acd0cee14b826f0d790b6e42c88d91f4508be20184c08097012c2604131898e002204ac491022d012e34b8695080615ec0254009801235cc04a91a71df902567868ef31cce32fc1178403080a41ec7824009801201bc1178e2a8013002420180951e3209c476785a902623bf47798e67006600246ea8f6705a60b6c17786911dc207fc97b8f16826301bc1c8409584ee002600480950676007a04ac0090c3201bc117834c801301bc1c88f191cce371c017806f1dfa0cd41b2902b1baa1e5c16987151e1a02540048bf11d9e06440988bf5029a07fa1c8c22f066a2e2c007940e86cb35cc1b28f0d081223447824365880635cc77e840706ca13fc7824365845e101c9db8f04869b167419a433b81fa08bc152907306690c962e28bb285fb113c477422980ce268418d815b02c60cec114832500ce173c8728dc1174a09ec636883505fa29f44bd890b14ee2de4539433b80ce0ffa191c57d0d6508a62c5806721ca2fd408c81ef03be08a414c829b064609e432587c286631054947419f833e34ea192c0670b16091c18d85cf1ca10c4e0208aa8807f00fc01e9280822740f423b41018202044a187c465169d038e16980e305cd0c2e5a8846716990bb618082ff02420c4c16842e39e623bb476c8e3307223d52163c21112590a2e1459193003d0a2e30c86eb0ee50a067568e69049a35d2038c0711369096e8bf8b06842f3cc43458f2e81ef083407b41ff9c1607fc70491cb1c1d025604a8579116507fe0ff8d230816377465f8e0683ff20ac20f8e0e83af10a45d241cf8466208c357830e807700ec01a80411a2d06360c682eb15dd063669d82ed1a3d05de3468f6082230c9c30d9241103a05dc7d181110522027420d84c48223186c1938111248240bc4ce8177031a207443782a5058e0b4c0e7882b0832469c201859503fe266422e8cce839f0c9c0bb8334831b0a942cb857d172505de30d8327022249040bb902f133a0a6c40e89290b163ff40af8e8b014a018c15282c70c2e073c3aa877713862ebc22e899882ef186c1938111248220742c5829b1ffa057c00d8e8b00c6185c30c81770b2e06340e7c32706010636013875508fa457c9bf41778b163ff400c93f316e60c04137844d04f10446151834680e70564961407180e201e485989b70c7626aa038c2a5053625c4476820b07564e8404c877f20061e0c410876b0ea21b840eb81cf132605dc0c883ab00ea0a94476820b274202643bf876f20061e0c3a8839b10ae214c06b828b02a201c4119898700e619443548325055218d2039c2a511da082c04c878310421b841d5818c80e3) (ReplayFast.packedGroup 6 0xe2405f4417965e4ddc0684199833205260a480f319fe0b4c599835d026e42cc31e8b3482930524150893282930a8c2b240f3809603cc15082a312662cc42b28569165d03ce0798149033324cc0cc84eb082e1004025807715ba2cbc37383490a9e28cc06b83f10e4204b405a81c2882f007c350419980962b741a49217165d052607982a5166220d42f38add165e1b9c0258349040e2ccc0a49217082e42ec345844281e7012c56e8349003e29a445480f312660a9414c883501fa2cc459986e5171a1e0c3bf88210b764f7c54d8b2b257612fc7cb89dd033231c413c89c7065d03ce0258add0692081c59980f30f0e0262079cadd009601dc07785710e6215fc58e8a3301ae081c38d80f3016a0d2459980990efe400c2908fb68aff012c1a482070b0643845954571809601dc1a4820705362cc45c687870e3615c458e858322fe2cac1ef84f9166515c622f8fae8a9f012c13d8835126601dc56e8349040e2cbc7f487870e36153c9e887c7165515a61f18b328acb03bc598804b16662dfc5bc87a68a9f24cc58e8cad1f5d110e9b58b34882f2cc45978cd926ee11843ae8aff00960f7c1f5834f0a022caa1e2c44300fa01ec4784343804e031a183d2910fed0366269842880df0364415841f0afe01ba0aec347026d0366415841f080e01be02580fd01b2339c4ef841922fe01bc0ae857102ae0cdc1a18307147216e43a790030ed2073a1a1c04b066e055c49c890704121f242dc430788ce28dc06b865882bb03f406c89df19ce10648bf82a70096107c8bd834f0012105c1da8cfb060e20da0a9c3b502a5036606c8291234e20ac20183c481b30d0c1ca80fd00de153c06c815d22fe0a9c1da8307079a29bc53889091442179c2b24307a07e053418389571755057607e921b14ce0a441ca91a7179205746318b1c81b30d0c1488395234e03f4037921b0ad22f240ae8c63165e2cc406c89328ad329bc53880d91211159606b80f681b303642f280f68a9f0a448d380fd24362ad45138a688687153c148800901fa023414883428a9f010c0228011052220ac2a78ce100f1153e023869f01fa271c19d43438806469c0258343199d152e1ae800889f3081c3e58098885710ac14144e3894e41448d444b39f2e0292162c563058a09ba00fc22f003d112e24e8d1e878708bc87143b997ba3bca1bdc59d1a9d0b2e71d82ca845f08bc68e414995ba2ccc4728b2e82571bb41ae83470011041e30d86ed034a1684375858b00c613ac20f8107029208441ae8347011e04aa0a4c61b0b42107c37681a51e9a105437586b902924d820d2c58b054e0a1c2ab414985a6162c031861b0b4210542288ba50dda1bac35c854f09d61b4c0a4835326e604b440a90650eaa33dc03c804b274201d41e181a5159d0526376861b174a14dc2d08415239e1b4c1ad84eb08060b4c18082fb102a0aa4225881d00960afc56786290326052454f43598b520f4216ace9321f63d0a13bc641161108b61098183107a01540df4115903a0d6c004409385ee0474049822c80ab04542d08277036606b40808055004e0dec0344277836601242a582d501f601544cd8049022a48bc0dc808304ed0b561ac81b3035a01242a58727245e009c0dc917514320a343844277947e0ee467d8f5c822b015402481150966015408a8887004e06cc8b781630146187208acbb5054a06b40d9830700aa09dc16a899b004e06e4024811506f7135c30e411585a60a949e1806907ae0a8c66886a3160a13e458540699786108202ac0550372130c3c784d7009248bc0d981b900aa130c2a086b9102e009c0d68c890e262ada02ac027037206b40d980c511b60794034922d00aa04541bd861d097a1ae42a0437b86b20dec30a8a46822b01a4263405580d2131c062922d0196015403481b9102e0372034c049097e31040658403036606b401388db03ca03140dc8115054601a4183811f125e015447082d319ce2dfc2c790fb092e3a4208ac049245e0d740a08225113901a61388049245e12fc20180cb036606b401388db03ca310406281b905460a5c63a8359096a0b4c0a0853f11c243ec673806902290cb6188832c80c309e430c8060872f1a341cb438f871e138a16ec2dd0bed13fe36e8ff48137079c04d43f984460fe2218c6b70861114e1a4845289df15a427f449580821252131c1fd04c508d630b823486a707bc1a9401d803600720a2c0490289136e52881730d4210b42618415097912be25788ac8117022c4ef422d845a1e121bac02506e913560128cc88983003c45244ab87564e0a218c6c30fa50f863e7927c8763100c380439d8f0219ea1a9c1df09550b5e1a3881d05760c72163d29d03fd0aae3f982fe818313f403c405d85ae0a94155852b07b20d4c0c1805d0eba15942188ec30422015c27587ef0182004c08c80cb058d0306060839c80bb14ac27582ab05ae0d4c0c186c300ba497a1cec2110b920b0a02ec21107b203841cf84eb01960b0c60f802700b90d4e16b82a500f24d1427d8d0a85af0aac29584eb13be0b5c33a86e90bb21a6216bc2d708c62c2c27c8afe85af24fc27c893285570b5c15282ab08c22b4216bc2ab08c624dc276893285572c0c2768afe84434bfc105c6610cba13ba043c21101c2032c07e810680e3021c03c404b9356012c4db863b1369017694683528097)) (q (ReplayFast.packedGroup 6 0x18641d4402b86020f34018856f027634b46ad8d430b521f5401587491ac61fc4624886282770f34018813b0b8a3a3a09dc68d0ade3ef41288747119e3b32042c00b004e000c0428e43024a106c9318278810b000c1e6857d024a162c8728f911f2e02e4007801b06220c8c8398429052a14a41718f2d0d1a304a019c311076a0edc318400ba34e000e0058f431cf6000c76882711e3e372c23487471f8e00cc021c6031f9900ce01985a1083e3cfa019cd8d00163d0c0018ed11cf63c7c81387450ec209442c78ef9050e2fd47c880b900320c0c1888ee912ee0d7c13791170852271a005c00304e63b42001c0031e86007c2d080030c323d0a001ce7b06c23c7c0058ef905ca16a42b9841d0eae09940018762805718948e1846f221d002e0158d8d064a002c02a8084805739ec0218e7b0066002c2d485731e3e00ac16982f71f7a3ba423787448057002c0158dcb1e3e01540248e7b006616a43ea82f10e8a11bc7c58ee8805739ec0198361236e1d5c3a287d51e3d002e73d800b1b1a00ac021c2511df100ae70f832706c216a473d857305ea30543a287490e8e1d5c3bd8fc704c23c7c346940304920e4c2f38197078d002e73d8e1f007a0d842d4857300560c9c78f82ef1f7a1d143a587490e8e1d5c392877b1f8e0994130800b04f643a41488a271d761a34a01813b027a09fc1c981fd078d00ae73d8e1f007a0d842d485731df20ba47de87450eae46dc1328dcb0122009c0218e7b1c3e00f477c82e91f7a1d143b0816714463cf477481290056017c1258eba86c30d7c1b083fb0812059c79e83011f55059e73d8e1f02ce3be2204c4431b9601241fd8ef91cf609441258d8d08123aea1fdc3610886372c916836106be39ec70f8c15089e1d143b083fb0b1e0a4479f444f9cf630543a487f118ca3cf47e18f1e86c33ba41b08f1e888709643e6416790163cfc1488166883b1fe481143fb86060c443ba8ee8824f127409342b9840e055c48c82b8876311ac4ce846125350dae29d844f0a79021602280ff01090d9624a8fbc869701547b54321874a09e217ec4210b410bb637185e70c222a9c52a40f78bce035c23380f68583347c68a8d2b0e8234d2155c61725c908a614d87ea83cf15cc63e41a586a20a7c7c8403f807e37820c7c2fd069e251a0bec4710999059e6c681671c3d04ae5a78b3d09422b9a083c20507f5033e0328d6a813f2d1c425811f029d019e04f817d0aaa041c0418067019e0b3a033c1070aaa15ec0b98a5100ce020c36d8299050e09e40958b9d134105f62bd8555020e05cc528835d00cf162c04182970bfe43947c887790036019c1da916c821f0d447c8409f813e0bec17f8083019e15ec35081070aa6043c0be828725be09e20bed0e500320d2c893410f8b9e043a095c321068e08a204fc555020e49cc1658083019e0b3c9b9831b0afa15ec04f82a3052e1bb481a85a109b61faa04fc10724e6155404180cf05960b3c9b9831b0af61a8404f810f8b16018c14c875921c9027e083857b0aa6027c0d2827905364c145fa409f8106027a067c57b0026008400d90e517ea0a640678278820f15ec2aa858b10b6206c08781730d42168408382710256105482681e714a223ec95293608257216c2bd881b0b16155408781730d42041c2d08f790afa020c3f58299173a43b44d093730255041e2d0857d034a041c14c87ea821f19dc20e408d88060a94046861901060a6c42d90e51f2200649f9826f021e4dcc04f8278821f023430c861705461ba414d8f9121ca057c00d885b0a4a0d745288320811b043c15284030c32020c90986e91192498c5f9809f08060a94046848701e61afc9b3415585fe0bb415e80a3031d04fe1a882aa821f100c08782a523922e4a087c40323920a94201808d0c32100c0139213021e1ba44648a51027e4fcc3018685128a232c2c4856b0ada13bc948854510060a8c3a68c5f06b904fe201861727e6484c4159065128a16240aa93b5027e0ec20aac9450b12100c22184b8821f472c20182a5011a043c5e28619191a05f40aa410f8b860a94201817d021e066629c8198821f100c30c8617054a1ba44648c8d02fa0d942c4808d021e0b04332410f8806013c151802706ba0d6c17f82bd06d6043a229cfe11f79110e152885b11a6155a20bc49d0c15082e10581ec882712b426243fb81ae222a1d4c125003e0dea160c2f70581049630c812507510e26637835a83330ed410e4155854601d20a8c055011d049611782a518b9048627989d8823707a40ee811b024a0bfa085c42f0a2903ce08580f315ba012c09082a516621ec45994121821602fc0798add00962bfc4998ad91665042e05f8aff01e62b74025838914660484499834901ae081c03e88ab02a20ecc20987210f061dfc01b872d0ea2400c8bc810b02aa2ccc41d82570d5e30541fd828282a31b845994121871228cc05f80f315ba012c1a48199040e2bfc03e88a9054a08645988b8d08a6115c3c1823104662c743968a9b01c22c3c0b88b2b02a23e8c18486cf008e04844748c68871302fc57f829b053219e20cccb2f01a2017490b40f380960a844998297146602fc57f82a31662142c59940bf8096052459780bf01e624cc1518569166103ce15080bf829203cc67f82d315ba066415280fd082e02fc161835d026d02fe16980cb00f2) (q (ReplayFast.packedGroup 6 0x43a425d86530c361ef2014c053018e040c12680291b22049446380591c4502ae34681e680b304943d29089029e088c01e8113090a02ac77583bb1e6a0434312805902121d143b086f707f2288c04885a50b52169c1af8ed31e764784268919a822703f409287a52112053c0898f3508324f1493f8c531b9e10fc0ec81451e75044e2c08059093e03f408487450df22f341f34109824a1e947e8915480530494463824d044608c414886c1120212546ca8405093636246c980030b02016401485a1174a100c084849f0241042624291ef1ac20b546c54029849a10146c48581077a000c6ca82230c2e186c2918109090a12048f78d610992362c31285a7088200a2084c24d0c2e186c29184051b1201642c082230462127c254842909a64cb46b0862502120d7c0eb903b02261a0c2cf85bd080608ac6c541d7811a048637f8d790f461d347e84109877a089c51185a90b4e1d940b68d8b0f42436421f83e88207031c118895300121f440908103042231fc30b861b18a60362063c053049a08c40638403021220ac4ba4145a42608e2084c2911202101420b40c7818e014c0f981250082125c1268231028a075c14885a112022e9420a8108828b185c30d814503af20dc87d4145824a010424b824d04620a444808523080a042624e8d351a6634a4815858100b233743c684410df2180469540c780a60934513829115e9014e118894903ee0b14148814504fe100c02980c7093a0212063c29106260494084902b0f1a1be420280c6821312746f740c7818e12749b28de2818f12749f68de309a216048d6849f090221fc31581d680a709fc20181f7052205140298125118e2524111879f1d0610140138e770006160406389c7174a0b8c24f91ad0f461e743b387150f560b3c625823909a20acc6db81090042380c72a9025087a16ac725835f04b50b3e73c85a7088208ac212862509924cb472a40c79cee160400181251d06100c11182310c2e186c29180c7059e12a4171c48523de395473c82d58c4a08aa167c429073216fc57b427f83ee0a440a28053024a231c4a4822304fe1e7c74184050b4239dc909800307920ef42c084c5093e12a48d684290f461e842698767265a121c7018e55021216ac312835f0e7608ac2d48e7911a6392a13fc1f705220c4c0a28053024a231c4a48223093a4fb46f784050b42378c13f92130792379c2c081292056376c3c686250df208ac8d685fb1bc90b1685281fe84ff4fb430b861b01b31cd411d84a901b107de2728e7e828b112c69f412191ba16845d2814503ee0484108c009083e31fa0fbc8dd028a04840f9c49d03fd05167d1848522e6414a090c3010655040e0ff80fd093a31fa018c2a500621682057c0411fa21d2c3ca833080630b1407e80311afe350c178822f032e100c001869303ee34b413f8d9a806300c406580c9045e0b1400182710242297c0578e931cde393c6f3868d11cd02be01880c90242032c06182c5053203ec0818271004e0e7c45880af14be0a84128800301fa10540a28a5d06b62f3c98440af804e08bc001803501fa100c21087eb07ca0fbc1f980af03e6093465f8eb283e7000c7498e6f0f5207ca090c03104e20b140018035045e100c0908e931cde10347274121806203f41628003020603ec15082990196032412681450fc637dc0908f9109264dcc53c41458806450416983cd028a084213fc0310196032452f413d9cde379c7498e4f0d1a16a424e83d080630b1407e827f006208bc20180ef0006231c1e787970e2a0b3c6dc8de7027a02ea167c00304fe100c1e690fa84ff09fc169822f01fa0b14463851b00060a64634840301de0f3c16a90fb0f2e1e4c3c88db90e2a1fc47e38ccd17da02ec7278e8923c239bc6038af10c4e3a4440a8cf284ff03f414c82a11e9a31a416790e504fd0b3e265814c858b0f2c005421181fa0b4c13f870921ca0f34108814c84ff0d746a7412b809606441d5812b097e03cc843899d169620341588b4d09d6139a095c04b054a0eac9d0827f01e604cc406812b0c120ac459f84eb172109fe1d58263075a1e1c3f487831042064413f86e70f164afc92784eb058a4f7c59f90bd166d0b162758b53217a485213fcb4916722d2c37293de84e7011c9c5426d89f603ca132c0f3009604cc03c424b924a1d6c41942498f820bfa0fec5b5090d07e65728a39164a2d3c103866a834b42cc850868283374dd40474147828e297c08c936082ef1a3c0bb400b8016000c0fe858b004e0f6c0cd857d024a092417b8bc3276210446e081a506b60c648b7824b116e186c21481f917160a6c13c8019222d092e08f90530c5e10a2124c19b024a47ac0478055126107f6005800307b6469c721419ba34e0f6c6ce83db1c52469c1c841979b421a346bf400b8006469c005413d833639ba005c00b000604f414d91cf1c8504f62be8b6082773bb46418ec8810b34b4015cde7049a37d2005c003001600ac09d80850836390a042c085027a0edc1da80b90afa1c248398617015904f65e78084827704ec00883d6827702142be859f27e6168413782a308b2161c1b68428810b009c6a78bf50afa04ec00c801b079a0c0409e85f11f2215f42c5841b2616021436d8f2d14a20e9a042c2c504da0b3a015c00b0006021409d813d0056059e1ee8ef0827b3114788413b8afa) (ReplayFast.packedGroup 6 0x3f414c827905420a94077859b0b42271c2b6857d080609bc0488075128243ec8b28db480fb156c016812504f203f414c82a11e9a31a41f08031054a16242c2875d00fa47842fe82190ab2332c56784d900ea04aa03ec0fd1e9a156c2a882a1004e0e22016c0fd010a1544016822f07860eba016c07f010a15442ad802701fa3d342c58dbd1c7616142c4875d01be0bec18082a118d20f841698279187209ac23b85f9005a013446380ab006203f415280ef1996174c22a8a8d159e391c1a0938518fe0e3403e90fb1cc102ae07e82a5103a16845d480f3097e14dc04bc48506510216042822f20f9021603f80fd05323d3463483e1004e021433f856b012e090c7fe80ff05f1025e2b6807f054203f47a682a501de0b4c16b8e4706824e142be85a118fe0c0420190fb0d9645943cb8793012e1a3438a87f11cc202ec0e281a11cca20541404085810a03f414c82790aa609bc0088f4d18d20f849ba4085854a166a03fc0fd18d22bc42b1855d05320a847a6807f024a09e413780191ffa2eea03fc55d054a01fc13c822f26a901fe07e829918d22bc42b18f4d07c209bc008937480fb481c5f6407b80620a941d8404587a62012021c3d9005500e615193a1005f0a44004402b805e00e4015800b07960f3423c8291144d00e601580450c32002c14883c103f600bc2db87471f8e04347af402f80560a44747402b80160f2c30c9015005e180c30b861b0056146c04280bd1d223a4c7378fcd0d1a20045c2879519e610b401c402b808601ec015808e808709c414d800b0796186403e80431c66044c349404380160f34138807d0796010c0028c970d263a2c5e240438086002a03ec3cd00164e3c03d8619054a180c7498e6f1a8604f4346808d122101ee151800b0796186480a802b054a180c169807d1d8a353c64b807f04e202ac6a18e4f0d1a00d42d485cb0ff211bc72b82f7027a0514046807b0b1902ae03f827100fa325c30c8ec505a6002c3018041043e16a4055407f80fa325c6a786191d8a0b4c30d8617001600bc0568279010a02f41d28e911a5e1a3409d807e80fb0a6c872802b0b16090c07f93728057002c05780bd079a00ac2db874b0e4a064401782a50272049c0028f2f17c61a4c201807d06fa35fa09cc00b0c3202bc05e83cd005616dc3a58725032200bc1528f611c662f8c349840300fa0df46d04127801602bc1e6802b008716dc3a38fc7008500ae30c80af00560f3400580831d2639bc0a2868d14fd02f60058619015a02147498e6f024e379a057c19100160f2c30c8603015e146c0428e931cde1a347e6912b017902be088802f03720154787402b85a60c04005814b052200ac6a18d2d093a02ba015c00b07960a4424182a30322009c09c8145010a03142d7849d005e38c401582750e8504e614d800b271e186430181391d2639bc3468b848273002c9c783cb0c32180c2db91410e9601f4089872502720424002414b80164e3c1e586190c06289c7968e8f02123d7a057c2a3001618640238da1015e35fa0a2c49d1bcd04ee679842d1d1d043630c82a50c06072c2a2812109c21f5a01cc003060e350a017c00b021a18642758039024200bc24b861b0c2e18641e080410c0611e45c2814b065a3b12086c02f03f6125c23c4039807200bc02086190c0600147198691092e2e1201cc02f025a0f341ab402f89d618643018e93152600bc9c780391bcd00be0178271005e012430186191d260f2c72785a902761bec1ca829107d900e624c8b84805f02b4022810d007200bc6a1410d8c3213ac090810d017a1c543cb8473001504360868c06817b051430c8279053602b454a80bd012205dc1af810d1cde06ec0b341778c32180c469826f1d123d542d281e682cf02b430c86030e921ffc2348fcd1d25051630c8279028a07ea09dc6191d26180c6a18035014d04860bb8216820306cc0d68100821b002c042c121021a011414d929d0c163e5c04241139e9e3e5c762410d8242100c9098579079602b401c80450c32180c08684791f7a12443a38fc702263f347a788cb09c63d6a089cf2d178a46ac795410d8796044c090810d05e2011464b410d8806484c022829b054a3e4418886bf09ba0432090c1130af202b401c80450536186430183cf21f632fc3c882e11f8e04847c883111dc904867628fcf028a087a089c045022632fc0b3411385360f2c022809d1f2e100c0e49213265609440864045854a2f340228113234e43ec0014045a34e000c30c90150a360f3c3c88fc70242044c30182f505c2051409d81d7008a48ba0ebc6190c0638cc7e78dfe828b0f341d2814a8243044c8d38003024232fc77841218226469c00182eb21f5044e8d380030c32180c0568e9314861e447e38fcd1cdd043628d80030c32180c6d08d431cb211e494e85a70922125c6968d991b3620546cf40ad815a18646e9860300160f2c28d8db91b92337c7e841099fa202ac3a4854d0b6102b62d084030159016e022805a815b36e40058cbf1b91026e04d80ad03c9040e2618008818f12742488e2c80d71ae4254873480bf014c0148df900be01ac7c8829b05f901ae0a7831922de194c21482fc80bf3df402f9373076e0d7202fc59300c6091403585911efa42240a781ed08624dcc1d1405992ea3642029c02905220dc46fc806f029e017c2c5859120ba))))) (q (q (q (ReplayFast.packedGroup 6 0x219a10fc02708f908760168d7a8433009c26f4217804e192a108c02d0d79082e01683c482cb00b40b24201804e32220fdc0270c3907e60138c2a83ef00b421b41f3805a1b120f6c02d0fbd022e016808a83cf009c14a41d9805a12ba091c02d0245075e016831e83a300b46564089805a02220e6c02716f9072e0168c66839300b445141c5805a277a0dfc027185106ee0168cfa836f00b44ad41ab805a2f2a0d4c02709d1069e0168b80834700b435f41a1805a23f2082c02d020906760168ce6832b009c25b4187805a32ca0bdc0270b5d05de0138bf882eb00b42704173805a43b20b3c0270a91057601388c282ab00b45ce414b804e4b520a3c02d17e505160169066827b009c45340ed805a03b209dc02d054d04c6016821c825700b44854127805a243208dc02d1209044e0168906821b00b449340fd805a256207dc02d12250386016893881b700b449e40cb805a243a064c02d1229030e0168934816b00b44844087805a23e2040c02d11ed01fe016891680d300b449d4041805a247a018c93f005b020402082a101c22f0c15285a106b600b4064829900620c647cb8bcf028e1faa018c0e1004e0104150835d0192030c2d7870d023622c415285a106b600b4193803101fa4c2419984c107be2b3c586862909f201a202ec45318c100b6070802d0cda086402080fb0f8609c4150835d06b6344c9c08154805b0a8402080cb005a42dc35b86b90432111c07d805d0f86310403f80fd000a250475b849901e501fe020835d06b62bec03a405d81f6086402087c3179d00b602e82a5021a01fc01680b509d632bc1fe8079055e2b1a03fc041021a0d6c15d81cd0a29017603f81a300b901fe2758041064e01fc03c810d03560e343c38739005a02d4043804a80bb017403c8041021a00b401384eb0192030c0898adb053228b41d080db04e216bc3868175024e2f7c03a41278096098c01680b505a605ec5e1815915be12fc66b41138186032402085af0e1a140c1f7818680ff01e4574810d00fe1b94020802d016a13ac28a82af01f22652086c35d008101fe020807f0a2a01d407cc23d039901fe020802d016a08042758327262a1e1c3bf8739200644340d481a703a2145441a8acd0bce01fa070c0410542032e016835c80bb1a2402e8081009601e458492f901e5017602e8b0a810f06a407940818082032c0958a7880bb020402e866d00820a84139860f084e1bac0708b9101f2097c209936b03d9020602e866d21662af4375804105420c9c01882a50946012c56a80f30dca04cc186819502ae2aec9b58a970cee082a02ecb0500820a84193805d006101ee024819a80d300c41528080808301041508069080604c415080690806010403d4069810e032c034815c810f044c043810c822703f403481130082057416182a507fa012c43e834704b20a640188d07159e18a40fc83b30efe400c492845b0c7a2ca2034c069008204ec06593a10226049a09dc0692742044c0958041024f00c41528ccb159e2c3409380f2825703f42b0412794c22932043c22f04f101a69d08009021a044c16993a1010e01a409380410985049e07e8f4d01c201041568aeb0c2611142d6840108362a2a034c10d02264e8404380410192049c1f582ad0d9201a420d8517028e1f44079406987d603f40344127a74201040814113a742020c09b802d008204340898ae3010601e41178b4b0c5a1dfc3b787830ed61cb4025868501fa002415c8c41153e0adc11082a900ea2b140008ef71dde123c1b14113a6d6020c03c804b008200c41528113159e2b9457382ad0eba1b8c56f83df0a01044e53080f280bb01744a7410da536010409840a79f2e2162020c2a100820324065937502b9010614c8041043203f46348708808b31fc2488dd70845010655980fd099e0a942d0822f1c8e01048e788c7082a100c63f80310d1a03f465f8d3b1c7a397c2ea848b0f1a16a42d386f91c920c5c730404181fa0cd2000cd3d1afe2e840898d79008204ac6c3824f1ace04346c2849708e61a2c3c980450fe2355c5ad8d5f074a001417a88310a8e153430f8621014e181c3028000821b044c6bc810d253a001409d8d5f05c211e487d8491178a049c6c1413b822635e4095824f1ace4a741908004827318cc40a410d822635e494e8005009206e409c847905a60b8408641398922297c6c0412b824a093c6b3412780ca3602089c11306f2361a089cd7f178615f48568005182a0bd4089874a81370a1c05c82a706a20ed41db8293270e026a089c0051a361d046be81131b0a168c07991cb0d0d044e68d819d09362dda086cf8b1abd03be331884681bf01dc05540bb8c32235c2e180bb1786020c1528b9d241e0a6c374861921ca2fcc282817304761b1405ec90101e502ee30c86e9010630fc2e140af838206fc5a28225036d02ae284928680ff171c141407d9a7643ec8e68d68805b03f47a68c6907c200c415282d305420a640168327024a09e403e85d100fe02ac2a8855300c6090c7fe8c710622006413780b312be0ddc361845109ee01e422a8acf0a261c141c686d1169902ae152907280ff0a6403e807f0f3242b40079373048101fe03e802d01fa0a641508f4d18d20f842a88ffd01fe2f3a03ec02d00fa01fa042c26f004211ec569407f824a03f41508f4d18d20f84169835b09aa) (ReplayFast.packedGroup 6 0x198c109814300c607940bf8183118a294c0a54089942e03849b980b101fe43949e88089033a0482070ca170b420a7c259804281130d4408c806901c200c45bd804b00f2022413680db069e03a4326411982322d345a88b5307c6012a08cc6ed06a22dec08c40e9833a071407993d1016218ec018813b01d219040dd40e987d6285c1a880e910b21c3c43840f58dba0d3c301807707c62624072836f0c8200dc39787310ea61fd441282550cce08c435793b908ca03d40978b39142e29ba097c12f03a629aa097ca1700a202d207aca9d153e2a642c18a9681e311940f340d5852e28ea069c6dd255502de37287dc816b01cc05a8641061e036a05ac0b508ca29c2039c27714c901060258037806e32bc9d0804100ee081405b8adf15ce19545bc90e115ca1ca430c87c501e601cc07a40b7816e2b5402580d515ca08e457393a101a5035605b8ad515ce023449140b7809603cc57380d500f2010409980b70e6e1cb41b740b7825e32bc06a807901e604cc57380370b062b6c05b92bb02c6198c02080f1145619dc7cb898910e62b92097c037195e03cc0a080d500f213d407ac87b15c103c603c8263156201d484140d5806e2b9c07990b30c762ba2069c037008226240f38ad50b062b6a05bca8f103a0d6c02581570082081407881710e521da401b8009097e2b544158ae70d6a46245728231015716cc04e403780960104571820d01e200dc56a846315ce4e84055403781e2012c0208ae3041a072c01b8adb1f5e1c643f3928715cd00de57180410096007457281cb01e2083495980b70fca1f9c0ea80d501a61cb438c816b01ea00dc0208ae30396224c44b80f3025e14bc38841cb929a00740e541e9864e017a0f3c6dd03ce20444138b1283cf1c74399829c80b30164079409f813e03ca0e4ce41041600020e0c1a30001067e0d1936701e50616066834482ef00740fa40078c32001a035c6c900d5057681880dd81ba02c20a0c3d501610466058850e822b02c461f410b861600c2080c2d9033d03c629a804081cb0d241f84053864e014c0e840a1851602c202ed065094e017405040dd824a40d2063c519128902fe00f8a56816f119c46a93ca816318643b98619003e07142ed8619024a20ac1bd40a1882e000a04ac0c7000501761e691a700060a4451384791d1d013e20a85970b2a21643318094803b02c42f9801d01ba0a8c1ae835b009e017417f82bd042d017606e80e5016e0a8c075804f00ba02c428b80be80bb17cc05085970b2a02c4a0686450dde150c0f082df04321454217805c809f037415180eb0b2e02dc2f9801d009e5034322854303be078416f80f117162eea078c10b0685013e06e82a306ba0d6c058804f1a260d0a027c0e5016e0374151835b0162011c027835d01d617cc00e8433189a02fc15e89550a2d03ae2cb85951d0d039605b861901ba0a8c1ad804706ba02c430188d117863f640528b5f1ed207a40f081ef15e6150c1a185a5085e039446b850c81cb0b4c0e08b411d3239647b240bf829e02fa06ec577016f186401d88448163186400380b1016e1ba4377851708021bc42f9801d00961b1c9d08da500ee07b2058c0dd01d6039416f80b1042103ae05b86f10c3217cc00e8201068e001c2f9801d040202dc378854a81bb02dc37886ef0d7217cc00e80a1009231340b98119023e040402a814113fe037407590ac81bb17cc00e83ff013902de06e86190be600742cb8b8b0546001c363896d11a2013405b40dd8536165c2ca80f101ba23445e18fd916be079c10880e50b82061206ec0f10c320a8c1ae82d30be6165c2ca80930536001c00e8b8b11ae0454072820101b904561ae8619000e0b7c08a805502ba32a413c411585be0d6c23d87e302f604c40fc810b281903c630c82a306ba0b4c2f985970b2a024c14d8007009201340a1821101ba338c16f40dd854617cc2cb8595080607a411b851c816f3f640f381ef023a0c7408a405d8b2e0d0c0bb871f06a900ee2cb8595000e00ec5da805d098612a417f809ba65a02560b3842880bb2ed401d8007097e228201dcbb5110e001c20d841505224dfc9b989010291001e015860307b60a4402e84030b2a165c20a82a301360d741ad82d305ee0c0c0cd861b0c2e087c9bf852b0076231c04a800701e211d423687b30f721ed43b0874d0ff609747de8fcd1d05001e463800721f63ef46e180b71b99001e6db8db51b7e36c46dd868d0c4a124400340958076231c0008d6501ba072469f80951a89072687d8fbd060a32120cdc0550223051c96f409b8c3601742ca859705220f6c04e809b0546066c0888415043e072204dc09b077d087e08f842d043d072652389e88223044414883db025a130c37790c7009605245ec81c900ee108a0cdc05d05220f6c04e859501fe39d206ec68d1a9232fc6ca405d854601741ae82f706b6131426380dd02c6162c031819b0eaa457a0cdc05d06ba0bdc06e80ff07fd026e64a85f5047e0c6c95a91eb1ff9017614883db013a162c9f984c5098e026c02e8049033606e48af409b8dde1c9c04791eb218e091c21d82da80bb162c9f9829b044e090c7fe92c9260900fe1898495007d00f601e805c805b00b404d418f805a063a11cc02d0a3d06660168198845f00b425a4027804e0e3a115c02d08b9089e0168556844700b419d4221805a)) (q (ReplayFast.packedGroup 6 0x3cc0258079026602da06dc6a101e642cc03c84eb02321bac47d869b0ce619c40258133024207cc09180b7808201d4158803901b627c405b412383a640d40428278824342cc03c80f3009604cc375869b0ce219cc47d82ff000a01d40e99035010a42340a38278810b021414b835a823302fc43d40a5869e193a01ec03d066e0292040c081066e01fa049c077012503ae07581a6821b09ec009410b840e0ecc3c1872d11be4f5a084c13501e502d68bf8012800f001c05a402d800e00b2082c007031d01be003806e8203001c11740fd800e0882045c007011503e600381d881d7001c0eb40e9800e1a72070c0070375036600384aa819f001c08240cb800e0672063c0071749030e00389c68177001c83940b9800e166a055c0070b41029600389cc813b001c4e44093800e03f2046c007019501a6003897e80bf001c5444059800e262a029c00700d1010e0038aa0807f001c5c1403d800e2aaa01dc007147100e60038b4e8057001c5a8401d800e2d0a009c0070275003e1b48007800e165c0098039007a150c0ee809d0b2a003ca0686170c36406c1ad88d122de076c0d4864501d61452007c00f0072001c009803d064e017c0a4400f802600e4003803d0a8607840ef901b06b6503430d803f0b2a165c00e8617013a473404984210eb21a9413e889a800f004c30d861700720c9c04e882b001e001c9d8902f20363e6c0b2807906ba0d6c02081e10096068c17b82df187600ea007d1c90546027400781a30096010c90993f31056004c01580390c320d741ad82d30582014c0f09101098a198c079819f085204cc26981a500f1014e04e882b0072003c0d1861900560d7416982c10086004c30d8617009603cc0cf81330bae0e72021c82b2392068c02c403b8736031c0868b0915fa2c0404c815902d1004e01c8bb5054600e401d84eb064e004c04680eb129d004e0098039008e0bdc0158617013a0d6c021822b11b20c2428c4043802600ec8e680070c36185c04e85970b2a108408a850d0d4a059c5ea403b8026473404e805300860b7c015822b0076004c003861b0c2e003c30c81231096148c25890650852433c33e832f04f1014e01d8013000e00ac30d8617013a00740e8884b0a460d0c832867d0852437425887b7084100ee00980070056186c30b809d02ee07443bb884a8027004c05280aa802700eca07801300a6007401581d10836186c30b848d014a1cd2055c4eb00a6007401581a700720c9c02582a3030e07b4370921723da2ce2052c03900a600ec20d841122de221a029d1c90077014c01586170072027401d822b11b21464079832700be129c480403b805600e41938619003a074401d805e80a700ac01c882b234e0074029403d8c3200ea01cc2a3007200f2027c41f001100f62d9803d015608a49d08595000e013c37780f312a61f4430b80630a720e72027c03d0b6602ac9d0822900ca012c1188041003a00ac10e81a700ee3fa4373926f0f0603ec410804f27be030a01ec02b105600f204ec0b9003a20ac05d809d1d16029405c40bb85460d74007861904f2234c07c8c0e813b472404e403d8546068c020804b069200f205cc00f0ba6217a04dc843000101f663b8e9b0481003e00780390782003a026c71f027d00fe20f8406801f0a8c026800f1786007401583270c3200fc02a803b0c8a017c0e8403f807e01340078bc30b2a165c00e8619028e055401d835b25be1ac417f8fad0cc6026a01fc35d0099003e026800f000e02ec01f82a327e6484c1ae835b05fe0aec18a84290d0607044a18074807f131c007c03f001e0a6c7cb93c0801f0a6c151803f0966010c01f804d017210a4138861b0b163e5c25d8f910622439400d800f017650347cd902f07ae12240ee8373019d00fe151804d06ba0d6c01f8a1f05760bfc024827102f60dd201fc04d06ba2f0c1ad807d005602ec06c82d327e600ac18a82f708522fa401f8fad09a6053c091403f807e18643018c63090a082c0e48da70212351a06cc35d05fe01540fb8eb480fb013405d86ef281a3e6c817926303ba077c9f9835b06ba135430b807d06120bfc9a68175018e033e1c281c880fb0c542148be909a601d40e4404d85464e84026829b04e2027474580e10c2e186c87280cf00fa006c4a980d9001103860038008819f1f4403ec03f00ca186430182e700fa033c9418e5d1c92396c3468358819f180c06781091ddd033e8a0840b005501f67808e6b184e4502032cd6f007b01f40ff803d1aea01946b483791aee000434885b30d4200c4085869d07b623441b5407d80ca35a45e1800105e601946b483791aee00f43508d75025a070c18089e2809b3104004403d807a01946b4804d019e01f420193b0819f0b4c3df810080fb01f401ec1ff00ca35a41bc8d77007a34640678d6d0b4635c45de8000819f34640328d6906f235dc3378000807b07fc0328d6906f235dc2b78c41009609c41dc8d551a760634346803c80cb019405f8d7680cb01946ba8d3b092e0382032c0651a76173439f87970e9a3f440004065881e03cc07481f31ade00240748d1900ca35b444a80ce80cb35bc1e580e91a76108c0048065027235ac0808a8081d30f2c07440e181c211e2074cd3b058e35a2070c2f1000102261518a170b164dcc07080890a2e1bb408a40e186a23efc15e8a1702c6) (ReplayFast.packedGroup 6 0xe492086bb00de40d40418185098e10547c88d4f037e03aa01dc02500fa00dc01cc017015500de00992410d72084c81a8019098602bc0c18090804b016c03e807b004a004c06e88c705a60eac0378a411f7a1d243bd8f91018e38ec1af806f1c8e023c1a64025802601f4012803700924cf201bc0130156030c23d8222805f01ec108401d80fe0074064402b80720076025803700a6001c01b8077069e00bc009804301ae14ac058803b011214ac05884eb003a490c04a80c10055010e2ef834f00ee00bc0e386df003a05bc02183510212017a00ec52b016213ac04a807909fa13c4015801d225a17fa04ac4eb045a007427680f2811314c43f087e720061c642158106806f004c04a803700960d3c295809706a202240814097800e210423380fa806f00dc02f40958076001c2f38a5481230d440538a1681170a5c003405d86a2017a01fc03f069e027201ec03d08ce025202dc01500f900ee104804a800f001c51b803b0226012c1f18a3a800f28ec025803b000e28f436b811323da26241a78a351462160c0788a2e80b3035c7f9898d036e01dc07b405781ae179c3af90030e36201c8a384ff130a272a00bc05b04e2028402d80c3002e0a1c5fa80b719ca084c389401780b2016c04180c3011a017400b82970ae9005e0a1801319ca40d492082130d6e2abc02b8201002e09ac6218be480bb0114037842080b701640a180a1018e023413c81b909ae07ec23f81ad0366227c0ca805b248246549d0810280b7023435c86b7015e2d941654059963e017a026c225174d01162be90ad00fa0f2c00580ab083602842be8bc3239a01141da83b704f20aac05c80c30b0e0134197881b1e2620dc02c404d809a038c40d8f1300b3092402f40458156104420d801322fe02842be91a70176032c0038eb513021a34018c0e9006100f601e834f0672016200cc05b037206d40c880190186005417b80ab003e0f6c02e80a90986025c0118297080609e411191e10116024402240a9801a12fc009827903a602a202ec05b0032005417b80ab07ee0034009805d0095016e00c80c3018e02ac00f801500b6001c006801303e6145455c8122811f1a341c9405b8032005417b80ab082a130c02d8023076e045202dc0ff0332031c2e785910b1612f4031811f03f90066055801900b6023c04b8415098603fc4d0936d01de145a04bc58b00c606d40d787550986058c0f5408f8156006402d8013003e023423f8ba680b7016c04680c70a4e0b2a02dc0ab003e005402d8049028609e413380131036145a02dc015011a04740558415003e016c047826b04ce3134009881b012e0584261409780b603ac6a7408f842220640c481b90a2101160018181015900de32080f2802b005444c4019801a03f200ac083011d004620180aa801b03cc14b841522fe030c063841b003e005425f841f000e00449d08037042a00342408019030a226200cc297174e01141ae80610c8e0d9c134817b00da3132008c007086a10e400880190042414c04b81cd006e1adc8634097800e141c01bd3a101e6012c02082b504ca0fc401b401581e602f414b84bf1882031406693a1002a01540dc8097011902f614b8c41097e107c0a392df00fa2f3c1ae82ff090a02f206fc041034203941c04015883e01f45e7835d06b605ec17f82bd002a313420a806c81b70d7405b844d179d02d620a80b481ab056c0af82171971019e03380ba81a707a403e40b7974e004a04cc3b702a502560528cea806f00dc03c880d0061023617d8e5100bd0206040834f0095013603e83b7076a038c026805e810f0bfc02f407d85ce01ce180805e80d3009402f402781ce085c323400d801a141c013405f80e6021c095808d010e28cc02f80690dc601f4424408d852e29cc07c808780be023452c808700fa0d1c416408d852e025408d896f00be01a41f18a72810f017c27584ed010e034c36a408780be02340348a590132021c19f85988133017c03e8a5911061fb43c4820f0daa296453981b10131025602f809509d613b408680b701a7057433a8a6c816f1b5404ac06900fa29cc02f852d0fce1fd427f408d94e6017c101806900fa13ec29987e70fea02340c984ff012a2962046c05f040601a403e84fb0a66023402f87e70fea01a403e894b037a4ee42f185e10c7618dc31f884f109a1ff2046c05f040601a403e84fb03c614ca034c0e100be29cc0468069041a252c06f405f92fa252c093805f00fa02dc52c897d0dca01dc08540b780be049c03e897d052e289406b91470e36203c27f8a728167013c032402f805e019204ac297023501f60708073800e226202ec6f301e6001c0d5820500ee01cc31d802b00ba2de4181870b04ca03d2039c0070356074c4448aa302ae081403b81710e52400c3b481cf01a901c607981ab040a01dc000805d0c761a343478aa3007228ec6d48233143a117c6a98b271efa01f44dd405d96a600ac0698aa4800f1bac0038f9b03ba036c859828509d6062c80d8347016e02cc09b400781b602fc02e821b102e4ffc275800680bb036c05f90b300e223ec03a4007800e12fc859804b01e601e4375805d10361a6c038866900e619045368a6b02f205f2039ca7307062b2202ed0b311f602da003c0db2166023c37585410a0a13148e480f300e6484c003805d0129036e05f80da816f))) (q (q (ReplayFast.packedGroup 5 0xa46ec4009806a196c345854d0915000e05f800900060232004c0130012017c00180250036004402f800300de09e402280ab14820bfc4638fbd00321d24350877b21f600ec010800b001e1a3405a8030804b004c004805f000600b413c80ab0b16173c00b800d05fe018c2b382970262028c0b9401b83360bfa009c0090026006c02a805f00060bfa00dc0130012017c001811105fd004e022800900be09e40378a410006004417f88c71f7a1d243bd801b004a050c063802d0006004c1ad826905120c2409e8755013d006e02f8279002201bc52088c71f7a1d243bd801b004b43ec007401b80be09e4016801b0026099c03a401b80de3ad2004c00300de0b4c00d815104f2030c17880090135006e00181f0802f043c009400f805a008401d868d018e030c16983ab06a201441c9819106be0212004c24d07462d742c58ba717ea1e6c672814c800701140014005856a0eca001c003000a003c02d40058006001402f895100de0bc41a640038012000c03780ab002e4034210401785a6002417b800301a600448a0801700de049446383650e921fc43a28757000a09ec01d8021105e1534311801b18ca0d7c133826102d9006e0378d8f049a3af200bc06f0012049446382d305ee0d943a38fc70e921fc400180d3062200448a0803b0c4e0082001c2d30156001420a917f001a004487d80cb000500260028025060200240558017018e0b2c133802e801300140378025052e0c0415d80ab002e0024033833480130104037801b04a20022012c30100320b4c002806f004a02ac201801f001a1054350917f007209441668105032d00e635082c9019e0afa012c301023a001415d80ab0806007c006829706020064350812d05a61b64012804d0a4d0096020806f0036037c12884a51dde125c77a401b800227cc0324005803600940928005023a0e941a58278800b006c02f82f112c6004434980048037009409288c705ee0b4c037801300220eac1a8803306ca1d243bd8043003606440c28051228200e4480405180760e5c0104043804a0b4c17b8011002600cc03780d322820fd2010c06f0041006e012812505ee004c1a88033018e02ac1db83b500de006c48081291a4227d42428c650d024a94035865f11923c4c0288235089243ba00dc025024a0b4c17b801100260eac01980ab082a031c03788c706ca1d1c7e387490ef61fc43a286f9228200ec00d835f07261a34010401b802600cc1a883b500220b4c092801a804336541268ec080370b443f98021003603b421f86271e6d00ee03789e0807327d4319848506a6129c1388cd5070e01b2012c05b004a004c01d8301023a) (ReplayFast.packedGroup 4 0x4194923807f0125001e005800511c6003c022800680170014022808b002e001e193800b01e50016023810d000a0114009805500c2014402783a5003e02dc063837f06b601340488309027a1d6482c807f01e500161bf80c7021a004c022806b000a0d6c1848027000e008a013d059000603ca002c041064e08c40338165000a4e540184013808a004c241801f021a00fc20a80db06fe0d6c043807501aa009c0368217189a014413c401380820c9c022810d007e001c20a807912d603643c18751006200ec01481d1002500fe02280d301e500ae015803e801f0b4c007401784f6005c02f403780be09ec01b402b84f600aa00ec27b00b1003613d801c800f0034003401585a60052038c27b00e10216042805e804f017c0138006812b09ec125409384f60402048c20100bd023e55c805e8007000c47a408984f61faa03fc0030a7d01ee16991fa80f345fc0034075857a017a035c2f700bd01960018e4480c7000c72e405b800639a2029c0031a6d01461348006809f0a24003404d8286017a021c0031cb500ee00182568073000c7324035800639aa019c0031c9100c60018252805f000c69c402d80063522012c267000d00860018e6080374e84027401381a2051458b80930139004619e80408017000c005400f80660a3414780988017)) (q (ReplayFast.packedGroup 3 0x72002c00100360024002800680130004022801f2742000e20180b300c617340014007800201f2002c001011a011400f840300820044063810d006a010c031807b071617340128f670b5200ca001c043006a0234039868d00123d9c02d854d0b4e045c0108491027200e2000c06f000200540034001803e0014045805d00020edc00380190d42003a000c0050116005c003806b00ba011400f800b04e2012402a901b0002297c00189ab00ee0032000c02d0002014c16e802e801b003411980648017001402e83b70116007c0058083001f01c4025400b803e001413c805d000e031c061808b008a021440d808f0abe) (q (ReplayFast.packedGroup 1 0x1a401b92df0002001481a801f04f2096412d80cb05da0252005c0050116000402280890669000e000801f008a000a004c02b010200f402b89b9014a) (ReplayFast.packedGroup 0 0x2ac0378007002a000400290350116000c0158007011a047400584150012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29164 : (runProg 6 (evenMask 217) (s29164,get4 s29164 0) p29164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h20 h38 h44 h58 h76 h82 h84 h86 h88 h94 h102 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R (R Z5148 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,Z6136,Z1817,Z1817⟩,⟨Z2855,(R Z7096 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z174,Z4419,Z174,Z174⟩,⟨(R Z1150 u24 24),Z5574,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2130 u106 106),Z6410,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3166 127),(R Z7253 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4761 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R Z5755 u38 38) u102 102),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R Z2369 u38 38),Z6667,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3324,Z7650,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4977 u76 76) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,Z5867,Z1504,Z1504⟩,⟨(R u49 Z2610 49),(R Z6833 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5422 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1866 u104 104),(R Z6194 u82 82),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u58 (R u49 Z2917 49) 58),Z7131,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4556 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5622 u38 38) u102 102),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2204,(R Z6494 u94 94),Z2204,Z2204⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z7321 u94 94),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4852 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R Z5791 u38 38) u102 102),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6735,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R Z7691 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z691,(R (R Z5010 u76 76) u124 124),Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5985 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),(R Z6867 u104 104),(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4016 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z964 u84 84),Z5509,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1978,Z6234,Z1978,Z1978⟩,⟨(R u58 Z2981 58),(R Z7178 u82 82),(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨Z275,(R (R (R Z4616 u38 38) u102 102) u124 124),Z275,Z275⟩,⟨Z1267,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1267,Z1267⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6552 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3253 127),Z7360,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z491,(R Z4876 u106 106),Z491,Z491⟩,⟨Z1407,(R (R Z5807 u38 38) u102 102),Z1407,Z1407⟩,⟨(R Z2504 u104 104),(R Z6755 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3465,(R Z7750 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5037 u76 76) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6035 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z6920,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4114 u76 76) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1045 u22 22),(R Z5540 u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2047,(R Z6276 u44 44),Z2047,Z2047⟩,⟨(R u127 Z3062 127),(R Z7230 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4716 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u58 Z1297 58),(R (R Z5720 u38 38) u102 102),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨Z2342,(R Z6610 u44 44),Z2342,Z2342⟩,⟨(R u63 Z3271 63),(R Z7573 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4902,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,Z5831,Z1452,Z1452⟩,⟨(R u113 Z2533 113),Z6808,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3553,(R Z7828 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z744 79),Z5112,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1786,Z6088,Z1786,Z1786⟩,⟨(R u63 Z2808 63),(R Z7043 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3828,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R (R Z5159 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1825,(R Z6150 u44 44),Z1825,Z1825⟩,⟨(R Z2880 u52 52),Z7108,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R Z190 u84 84),Z4454,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1158 88),Z5581,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2135,(R Z6423 u104 104),Z2135,Z2135⟩,⟨(R u58 Z3190 58),(R (R Z7265 u82 82) u104 104),(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨Z406,(R (R Z4817 u38 38) u102 102),Z406,Z406⟩,⟨Z1356,(R (R (R Z5759 u38 38) u102 102) u124 124),Z1356,Z1356⟩,⟨Z2384,(R Z6676 u44 44),Z2384,Z2384⟩,⟨Z3359,(R Z7662 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z658 79),(R Z4987 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1512,Z5879,Z1512,Z1512⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6839,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5445 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),(R Z6203 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2932 49),Z7139,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R Z5648 u124 124),Z1235,Z1235⟩,⟨Z2218,(R (R Z6514 u44 44) u94 94),Z2218,Z2218⟩,⟨(R u63 Z3237 63),Z7337,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4860,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,(R (R Z5795 u38 38) u102 102),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6739,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,(R (R Z7705 u94 94) u104 104),Z3432,Z3432⟩⟩,⟨⟨Z696,(R (R (R Z5021 u38 38) u76 76) u102 102),Z696,Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5995,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6879,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4038,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z5519 u124 124),Z969,Z969⟩,⟨Z2019,Z6246,Z2019,Z2019⟩,⟨(R u58 Z2988 58),(R Z7190 u82 82),(R u58 Z2988 58),(R u58 Z2988 58)⟩⟩,⟨⟨(R u86 Z285 86),Z4632,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1282,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1282,Z1282⟩,⟨Z2295,Z6563,Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R Z7416 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4882,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1411 20),(R (R Z5811 u38 38) u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2514 49),(R Z6762 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3493,(R Z7759 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z727 15),(R Z5051 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6054,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2774 u38 38),(R (R Z6985 u94 94) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4154 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1052 86),(R (R (R Z5552 u38 38) u102 102) u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2051 u38 38),Z6302,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z3124,(R Z7234 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),(R Z4737 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,(R (R Z5724 u38 38) u102 102),Z1302,Z1302⟩,⟨Z2347,Z6623,Z2347,Z2347⟩,⟨(R u127 Z3292 127),(R Z7590 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z586,(R (R (R Z4912 u38 38) u76 76) u102 102),Z586,Z586⟩,⟨Z1473,(R Z5835 u124 124),Z1473,Z1473⟩,⟨(R u113 Z2538 113),Z6819,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3572⟩,⟨⟨(R u79 Z748 79),Z5128,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,(R Z6104 u82 82),Z1791,Z1791⟩,⟨(R u63 Z2821 63),(R Z7047 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u116 Z1847 116),Z6163,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2884 u24 24) u52 52),Z7114,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z194,Z4498,Z194,Z194⟩,⟨(R u88 Z1165 88),(R Z5601 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u58 Z2144 58),(R Z6450 u94 94),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z3197,(R (R Z7274 u82 82) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z420 1),Z4825,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1369,(R Z5768 u106 106),Z1369,Z1369⟩,⟨(R Z2397 u106 106),Z6695,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3375,(R Z7671 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z671,(R Z4991 u76 76),Z671,Z671⟩,⟨(R Z1521 u22 22),(R Z5935 u44 44),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2635 113),(R Z6843 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5473 u38 38) u102 102),Z917,Z917⟩,⟨Z1912,(R (R Z6214 u44 44) u82 82),Z1912,Z1912⟩,⟨(R u113 Z2956 113),(R Z7154 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4600 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1256,(R (R Z5654 u38 38) u102 102),Z1256,Z1256⟩,⟨Z2229,(R Z6526 u94 94),Z2229,Z2229⟩,⟨(R u63 Z3242 63),(R Z7343 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z471,(R (R Z4868 u38 38) u102 102),Z471,Z471⟩,⟨(R u20 Z1399 20),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2477 u44 44),(R Z6743 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3437,(R (R Z7716 u94 94) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z706,(R (R (R Z5025 u38 38) u76 76) u102 102),Z706,Z706⟩,⟨(R Z1630 u24 24),Z6007,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6904 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3686⟩⟩,⟨⟨⟨Z88,(R Z4078 u76 76),Z88,Z88⟩,⟨(R u20 Z984 20),(R Z5525 u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2028 u104 104),Z6255,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3018,(R Z7215 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z300,(R Z4658 u106 106),Z300,Z300⟩,⟨Z1287,Z5704,Z1287,Z1287⟩,⟨Z2326,Z6580,Z2326,Z2326⟩,⟨(R u127 Z3263 127),(R Z7446 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z512,(R Z4888 u106 106),Z512,Z512⟩,⟨Z1421,(R (R Z5815 u38 38) u102 102),Z1421,Z1421⟩,⟨(R u113 Z2525 113),(R Z6774 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3510,(R Z7789 u44 44),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5093 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1736,Z6067,Z1736,Z1736⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7017 u44 44) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3735⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4168,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5556 u38 38) u102 102),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2084,(R Z6323 u104 104),Z2084,Z2084⟩,⟨(R u127 Z3151 127),(R (R (R Z7243 u44 44) u82 82) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z366,(R (R Z4744 u76 76) u106 106),Z366,Z366⟩,⟨(R u58 Z1306 58),Z5738,(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨Z2352,(R Z6639 u104 104),Z2352,Z2352⟩,⟨(R u127 Z3299 127),(R (R Z7636 u94 94) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4957 u38 38) u76 76) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1493,(R Z5843 u106 106),Z1493,Z1493⟩,⟨(R u49 Z2547 49),Z6823,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3591⟩,⟨⟨(R u79 Z752 79),Z5135,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1799,Z6118,Z1799,Z1799⟩,⟨(R u127 Z2837 127),(R Z7057 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),Z5187,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u116 Z1854 116),(R Z6186 u82 82),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R (R Z7121 u94 94) u104 104),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4520 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5617 u38 38) u102 102),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2154,Z6470,Z2154,Z2154⟩,⟨(R Z3224 u122 122),(R (R Z7283 u44 44) u82 82),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4838,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,Z5782,Z1376,Z1376⟩,⟨Z2401,Z6719,Z2401,Z2401⟩,⟨Z3395,(R Z7680 u44 44),Z3395,Z3395⟩⟩,⟨⟨Z685,(R Z5004 u76 76),Z685,Z685⟩,⟨Z1553,(R Z5962 u82 82),Z1553,Z1553⟩,⟨(R (R u116 Z2694 116) u124 124),(R Z6856 u104 104),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3939 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,(R (R Z5478 u38 38) u102 102),Z934,Z934⟩,⟨(R Z1920 u102 102),(R Z6219 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u58 Z2972 58),(R Z7163 u44 44),(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4608 u38 38) u102 102),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1261,Z5662,Z1261,Z1261⟩,⟨Z2238,(R Z6543 u104 104),Z2238,Z2238⟩,⟨(R u127 Z3249 127),(R Z7351 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z482,(R (R Z4872 u38 38) u102 102),Z482,Z482⟩,⟨(R u20 Z1403 20),(R (R Z5803 u38 38) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2493,(R Z6751 u82 82),Z2493,Z2493⟩,⟨Z3456,(R Z7741 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z715,(R Z5031 u76 76),Z715,Z715⟩,⟨(R Z1655 u94 94),Z6016,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2738 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R (R Z5533 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2037,(R Z6266 u104 104),Z2037,Z2037⟩,⟨(R u63 Z3037 63),(R (R Z7222 u44 44) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4696,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u58 Z1292 58),Z5716,(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2330,Z6588,Z2330,Z2330⟩,⟨(R u63 Z3267 63),(R Z7472 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4898,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5819 u106 106),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2529 113),Z6783,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3521,(R (R Z7818 u44 44) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z739 15),Z5104,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1761 u102 102),Z6080,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u86 Z2794 86),(R Z7037 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3745⟩⟩,⟨⟨⟨Z159,(R (R Z4336 u38 38) u102 102),Z159,Z159⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5567 u106 106),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2108,Z6343,Z2108,Z2108⟩,⟨(R u127 Z3162 127),(R Z7249 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4754,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5749,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2360,(R Z6655 u44 44),Z2360,Z2360⟩,⟨Z3318,(R Z7645 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R Z5855 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2551 49),(R Z6829 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3601⟩,⟨⟨(R u79 Z757 79),(R (R Z5139 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,(R Z6128 u94 94),Z1812,Z1812⟩,⟨(R u127 Z2847 127),(R Z7063 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3817,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z5156,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1818,Z6140,Z1818,Z1818⟩,⟨Z2859,Z7097,Z2859,Z2859⟩⟩,⟨⟨Z180,(R (R Z4434 u38 38) u102 102),Z180,Z180⟩,⟨(R Z1153 u24 24),Z5576,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),Z6411,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3175,(R Z7255 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u88 Z393 88),Z4767,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1341,(R (R Z5756 u38 38) u102 102),Z1341,Z1341⟩,⟨(R Z2372 u38 38),Z6668,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3325,(R Z7653 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),(R Z4978 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,(R Z5869 u124 124),Z1506,Z1506⟩,⟨(R Z2619 u52 52),(R (R Z6834 u44 44) u94 94),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5424 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z6195 u82 82),Z1871,Z1871⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z7132 u44 44),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u65 Z225 65),Z4574,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2212 u44 44),(R Z6495 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z7332 u94 94),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4857 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z5792 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6736,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,(R (R Z7692 u44 44) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z693,(R Z5011 u76 76),Z693,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5986 u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),Z6870,(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4024 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z965 u84 84),Z5510,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2001,Z6236,Z2001,Z2001⟩,⟨(R u58 Z2984 58),(R (R Z7181 u82 82) u104 104),(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4618 u38 38) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1268,(R (R Z5674 u38 38) u102 102),Z1268,Z1268⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6555,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3254 127),(R (R Z7378 u44 44) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z502,Z4879,Z502,Z502⟩,⟨(R u20 Z1408 20),(R (R Z5808 u38 38) u102 102),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2505 u104 104),(R (R Z6757 u82 82) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3467,(R Z7752 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z5040 u76 76) u106 106) u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6038,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,Z6961,Z2750,Z2750⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),Z5541,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2048,Z6280,Z2048,Z2048⟩,⟨(R u127 Z3063 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4718,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u58 Z1298 58),(R (R Z5721 u38 38) u102 102),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2343,(R Z6611 u44 44),Z2343,Z2343⟩,⟨(R u63 Z3272 63),(R Z7578 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4907 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1468,Z5832,Z1468,Z1468⟩,⟨(R u113 Z2534 113),(R Z6811 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3557,(R Z7833 u44 44),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z745 79),Z5114,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1787,Z6095,Z1787,Z1787⟩,⟨(R u63 Z2811 63),(R Z7044 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R (R Z5160 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1831,(R Z6151 u44 44),Z1831,Z1831⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7111 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4456,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),Z5583,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2141,(R Z6424 u104 104),Z2141,Z2141⟩,⟨(R u58 Z3194 58),(R (R Z7267 u44 44) u82 82),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4819 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1363,(R (R Z5760 u38 38) u102 102),Z1363,Z1363⟩,⟨Z2390,(R Z6682 u44 44),Z2390,Z2390⟩,⟨Z3365,(R Z7667 u104 104),Z3365,Z3365⟩⟩,⟨⟨(R u79 Z659 79),(R Z4988 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1513,Z5883,Z1513,Z1513⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6840,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5453,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1896 u38 38),(R (R Z6207 u82 82) u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),Z7146,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4595 u38 38) u102 102) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1241,(R Z5650 u124 124),Z1241,Z1241⟩,⟨Z2219,(R (R Z6516 u44 44) u94 94),Z2219,Z2219⟩,⟨(R u63 Z3238 63),(R Z7338 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z455,(R Z4861 u106 106),Z455,Z455⟩,⟨(R u20 Z1396 20),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2454,Z6740,Z2454,Z2454⟩,⟨Z3433,(R (R Z7712 u94 94) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z697,(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),Z697,Z697⟩,⟨Z1606,Z5999,Z1606,Z1606⟩,⟨(R u49 Z2713 49),(R Z6884 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4052 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z972 20),Z5520,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2024 u104 104),(R Z6250 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u58 Z2989 58),(R Z7192 u82 82),(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨(R u86 Z287 86),Z4638,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1283,(R (R Z5679 u38 38) u102 102),Z1283,Z1283⟩,⟨Z2300,Z6571,Z2300,Z2300⟩,⟨(R u127 Z3259 127),Z7424,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4884 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1412 20),(R (R (R Z5812 u38 38) u102 102) u124 124),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2515 49),(R Z6768 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R Z7761 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5052 u76 76) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R Z6058 u94 94),Z1712,Z1712⟩,⟨(R Z2775 u22 22),(R Z6994 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4155 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),(R (R Z5553 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2052 u38 38),(R Z6306 u94 94),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z3127 63),(R Z7236 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4740 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u58 Z1303 58),Z5727,(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨Z2348,(R Z6631 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3293 127),(R Z7592 u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4917 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1490,Z5836,Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z6820,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3575⟩,⟨⟨(R u79 Z749 79),(R (R Z5129 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1796,Z6106,Z1796,Z1796⟩,⟨(R u63 Z2824 63),(R (R Z7048 u44 44) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R (R Z5164 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1848,(R Z6170 u82 82),Z1848,Z1848⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z7118 u94 94),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4517 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R Z5606 u124 124),Z1167,Z1167⟩,⟨Z2145,Z6454,Z2145,Z2145⟩,⟨Z3201,(R (R Z7276 u82 82) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4829 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1370,(R Z5769 u106 106),Z1370,Z1370⟩,⟨(R Z2398 u102 102),Z6696,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3378,(R Z7673 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z676,(R (R (R Z4993 u38 38) u76 76) u102 102),Z676,Z676⟩,⟨(R Z1522 u22 22),Z5939,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2636 113),Z6844,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z922 20),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1913,(R (R Z6215 u44 44) u82 82),Z1913,Z1913⟩,⟨(R u113 Z2958 113),(R Z7156 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R (R Z4602 u38 38) u102 102),Z244,Z244⟩,⟨Z1257,(R Z5656 u106 106),Z1257,Z1257⟩,⟨Z2230,(R Z6527 u94 94),Z2230,Z2230⟩,⟨(R u63 Z3244 63),(R (R Z7346 u94 94) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z472,(R (R (R Z4869 u38 38) u102 102) u106 106),Z472,Z472⟩,⟨Z1400,(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),Z1400,Z1400⟩,⟨Z2478,Z6744,Z2478,Z2478⟩,⟨Z3439,(R (R Z7718 u44 44) u94 94),Z3439,Z3439⟩⟩,⟨⟨Z708,(R (R (R Z5026 u38 38) u76 76) u102 102),Z708,Z708⟩,⟨(R Z1631 u24 24),(R Z6011 u44 44),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2731 113),(R Z6905 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),Z5528,(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨Z2029,Z6258,Z2029,Z2029⟩,⟨(R u63 Z3023 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4660 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1288,(R Z5707 u124 124),Z1288,Z1288⟩,⟨Z2327,(R Z6583 u44 44),Z2327,Z2327⟩,⟨Z3264,(R Z7448 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z513 15),Z4890,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5816 u38 38) u102 102) u124 124),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2526 113),Z6777,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3512,(R (R Z7798 u44 44) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z734 15),Z5094,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1737 u38 38),(R Z6075 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7020 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3737⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4172,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z5557 u38 38) u102 102) u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2104,Z6328,Z2104,Z2104⟩,⟨(R u127 Z3152 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4747 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u58 Z1307 58),Z5739,(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2354,(R Z6640 u104 104),Z2354,Z2354⟩,⟨(R u127 Z3300 127),(R (R Z7638 u44 44) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4962 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1494 u94 94),(R Z5844 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2548 49),(R Z6824 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3593⟩,⟨⟨(R u79 Z753 79),(R Z5136 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1800,Z6122,Z1800,Z1800⟩,⟨(R u127 Z2840 127),Z7058,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z794 79),Z5189,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u116 Z1858 116),(R (R Z6190 u82 82) u94 94),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R Z7123 u44 44) u94 94),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u1 Z207 1),Z4538,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u58 Z2155 58),(R Z6474 u44 44),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z7285 u44 44) u82 82),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4840 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,Z5783,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6720 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3397,Z7683,Z3397,Z3397⟩⟩,⟨⟨Z688,(R (R Z5005 u76 76) u106 106),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),(R Z6863 u104 104),(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3959,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R (R (R Z5479 u38 38) u102 102) u124 124),Z935,Z935⟩,⟨(R Z1922 u102 102),(R Z6220 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u58 Z2977 58),(R Z7165 u44 44),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4610 u38 38) u102 102),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1262,(R (R Z5663 u38 38) u102 102),Z1262,Z1262⟩,⟨Z2240,Z6546,Z2240,Z2240⟩,⟨(R u127 Z3250 127),(R Z7355 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z483,(R (R Z4873 u38 38) u102 102),Z483,Z483⟩,⟨Z1404,(R (R Z5804 u38 38) u102 102),Z1404,Z1404⟩,⟨(R Z2501 u104 104),(R Z6752 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3460,(R Z7743 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R Z718 u94 94),(R Z5032 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6023,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6911 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4096 u76 76) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1037,(R Z5535 u106 106),Z1037,Z1037⟩,⟨Z2038,Z6270,Z2038,Z2038⟩,⟨(R u127 Z3056 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4710,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1293,(R (R Z5717 u38 38) u102 102),Z1293,Z1293⟩,⟨Z2338,Z6595,Z2338,Z2338⟩,⟨(R u63 Z3268 63),(R Z7481 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4899 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5820 u106 106),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2530 113),(R Z6786 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3536,(R Z7821 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5106 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1762 u106 106),(R Z6082 u44 44),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u86 Z2797 86),(R Z7040 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3746⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4344 u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1129,(R Z5568 u106 106),Z1129,Z1129⟩,⟨Z2109,Z6402,Z2109,Z2109⟩,⟨(R u127 Z3163 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4756,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z5750 u124 124),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2361,(R Z6656 u44 44),Z2361,Z2361⟩,⟨Z3320,Z7646,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4972 u76 76) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,Z5856,Z1499,Z1499⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6830 u94 94),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3602⟩,⟨⟨Z758,Z5144,Z758,Z758⟩,⟨Z1813,Z6130,Z1813,Z1813⟩,⟨(R u127 Z2849 127),Z7064,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R (R Z5157 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1819,(R Z6143 u104 104),Z1819,Z1819⟩,⟨Z2862,(R Z7100 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4436 u38 38) u102 102),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),Z5577,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),Z6416,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3177,(R (R Z7258 u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u88 Z396 88),Z4799,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1343,(R (R Z5757 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2377,(R Z6674 u44 44),Z2377,Z2377⟩,⟨Z3326,(R Z7655 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R Z4980 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,Z5870,Z1507,Z1507⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6835 u94 94),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5427,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),(R Z6199 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z7133,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4590 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5624 u38 38) u102 102),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2214 u44 44),(R (R Z6507 u94 94) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3234 63),Z7333,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4858,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z5793 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6737 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,(R Z7693 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z694,(R (R (R Z5012 u38 38) u76 76) u102 102),Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5988 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,(R Z6874 u44 44),Z2700,Z2700⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R (R Z5512 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2015,Z6242,Z2015,Z2015⟩,⟨(R u58 Z2986 58),(R (R Z7183 u44 44) u82 82),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4620 u38 38) u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1274,(R (R Z5676 u38 38) u102 102),Z1274,Z1274⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6556,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3255 127),(R Z7381 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4880,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1409 20),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2510 49),(R Z6758 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3488,(R Z7754 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R Z723 u94 94),(R Z5042 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6050,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,(R Z6975 u104 104),Z2753,Z2753⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),(R (R Z5542 u38 38) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2049,Z6286,Z2049,Z2049⟩,⟨(R Z3068 u124 124),(R Z7232 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4724 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1299,(R (R Z5722 u38 38) u102 102),Z1299,Z1299⟩,⟨Z2344,(R Z6612 u44 44),Z2344,Z2344⟩,⟨(R u63 Z3273 63),(R (R Z7581 u94 94) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4909 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1470,(R Z5833 u124 124),Z1470,Z1470⟩,⟨(R u113 Z2536 113),Z6812,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3560,(R Z7844 u44 44),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5118 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,(R Z6102 u82 82),Z1788,Z1788⟩,⟨(R u63 Z2814 63),(R Z7045 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R (R Z5161 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6155,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R Z2882 u24 24) u52 52),Z7112,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4478 u38 38) u102 102),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R (R Z5589 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u58 Z2142 58),(R Z6430 u44 44),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u58 Z3195 58),(R (R Z7272 u82 82) u104 104),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u1 Z414 1),Z4822,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,Z5764,Z1364,Z1364⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6683 u44 44),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3372,(R (R Z7668 u44 44) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4989 u76 76) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,Z5915,Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R Z6841 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3632⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5455 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,(R Z6210 u82 82),Z1897,Z1897⟩,⟨(R u113 Z2953 113),(R Z7152 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1247,(R Z5652 u124 124),Z1247,Z1247⟩,⟨Z2223,(R Z6519 u94 94),Z2223,Z2223⟩,⟨(R u63 Z3239 63),Z7339,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z459,Z4864,Z459,Z459⟩,⟨Z1397,(R (R (R Z5797 u38 38) u102 102) u106 106),Z1397,Z1397⟩,⟨(R Z2475 u44 44),(R Z6741 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3434,(R (R (R Z7713 u44 44) u94 94) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z702,(R (R (R Z5023 u38 38) u76 76) u102 102),Z702,Z702⟩,⟨(R Z1627 u24 24),(R Z6003 u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2718 49),(R Z6890 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4065 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z973 20),Z5521,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2025 u104 104),(R Z6252 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u58 Z2990 58),(R Z7194 u82 82),(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4652 u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1285,(R Z5692 u106 106),Z1285,Z1285⟩,⟨Z2318,(R Z6575 u104 104),Z2318,Z2318⟩,⟨(R u127 Z3260 127),(R Z7427 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4885 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1413,(R (R Z5813 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u49 Z2518 49),Z6769,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3496,(R (R Z7777 u44 44) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5054 u76 76) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1733 u38 38),Z6062,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6995,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3724⟩⟩,⟨⟨⟨Z139,(R (R Z4156 u38 38) u102 102),Z139,Z139⟩,⟨(R u86 Z1058 86),(R (R Z5554 u38 38) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2056 u38 38),Z6310,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u63 Z3128 63),(R (R Z7238 u82 82) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z349,(R (R (R Z4742 u38 38) u76 76) u102 102),Z349,Z349⟩,⟨(R u58 Z1304 58),(R Z5730 u124 124),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2349,(R (R Z6635 u44 44) u104 104),Z2349,Z2349⟩,⟨(R u127 Z3294 127),(R Z7616 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4920 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1491,(R Z5838 u106 106),Z1491,Z1491⟩,⟨Z2541,Z6821,Z2541,Z2541⟩,Z3578⟩,⟨⟨(R u79 Z750 79),(R Z5131 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1797,Z6110,Z1797,Z1797⟩,⟨(R u63 Z2826 63),(R Z7049 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3845,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z788 79),Z5167,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u116 Z1852 116),(R Z6174 u82 82),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2886 116),(R Z7119 u94 94),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4518 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,Z5607,Z1181,Z1181⟩,⟨(R u58 Z2146 58),Z6455,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3211,(R (R Z7278 u44 44) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z426 1),Z4834,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R Z5770 u106 106),Z1371,Z1371⟩,⟨(R (R Z2399 u102 102) u106 106),Z6713,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3380,Z7674,Z3380,Z3380⟩⟩,⟨⟨Z682,(R Z5001 u76 76),Z682,Z682⟩,⟨(R Z1525 u22 22),Z5958,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u116 Z2679 116),Z6846,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z925 20),(R (R Z5475 u38 38) u102 102),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z1918 u102 102),(R (R Z6216 u44 44) u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2961 u122 122),(R Z7158 u44 44),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z247,(R (R Z4604 u38 38) u102 102),Z247,Z247⟩,⟨Z1259,Z5659,Z1259,Z1259⟩,⟨Z2236,Z6535,Z2236,Z2236⟩,⟨(R u63 Z3247 63),(R (R Z7348 u44 44) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z475,(R (R Z4870 u38 38) u102 102),Z475,Z475⟩,⟨Z1401,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1401,Z1401⟩,⟨(R Z2479 u44 44),Z6746,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3452,(R Z7736 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z710,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z710,Z710⟩,⟨(R u88 Z1649 88),(R Z6012 u44 44),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2732 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),Z5529,(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨Z2035,Z6262,Z2035,Z2035⟩,⟨(R u63 Z3024 63),(R Z7217 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4676,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1289,(R (R Z5708 u38 38) u102 102),Z1289,Z1289⟩,⟨Z2328,(R Z6584 u44 44),Z2328,Z2328⟩,⟨(R u63 Z3265 63),(R Z7463 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4896 u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5817 u106 106),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2527 113),Z6781,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3514,(R Z7801 u104 104),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z735 15),Z5102,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6078,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u86 Z2788 86),(R Z7022 u44 44),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3739⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4176,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u86 Z1112 86),(R (R Z5558 u38 38) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2105,(R Z6330 u44 44),Z2105,Z2105⟩,⟨(R u127 Z3153 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4748 u76 76),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u58 Z1308 58),Z5747,(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2355,(R Z6647 u104 104),Z2355,Z2355⟩,⟨(R Z3316 u124 124),(R Z7639 u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z618,(R Z4966 u76 76),Z618,Z618⟩,⟨(R Z1495 u94 94),(R Z5847 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6825,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,Z3595⟩,⟨⟨(R u79 Z754 79),Z5137,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,(R Z6126 u94 94),Z1808,Z1808⟩,⟨(R u127 Z2841 127),(R Z7061 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z810 u76 76),(R Z5192 u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u116 Z1860 116),(R (R Z6191 u82 82) u94 94),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2912,(R Z7126 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),Z4542,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1216 88),(R (R Z5619 u38 38) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u58 Z2156 58),(R Z6476 u44 44),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R (R Z3226 u94 94) u122 122),Z7297,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4848,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6721,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,(R Z7688 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z689,(R Z5008 u76 76),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5966,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R Z2696 u84 84) 116),(R (R Z6864 u44 44) u104 104),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3980,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,(R (R Z5480 u38 38) u102 102),Z960,Z960⟩,⟨Z1923,(R Z6226 u82 82),Z1923,Z1923⟩,⟨(R u58 Z2978 58),(R Z7176 u82 82),(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4612 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1264,Z5671,Z1264,Z1264⟩,⟨Z2241,Z6547,Z2241,Z2241⟩,⟨(R u127 Z3251 127),Z7356,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z484,(R (R (R Z4874 u38 38) u102 102) u124 124),Z484,Z484⟩,⟨(R u20 Z1405 20),(R (R (R Z5805 u38 38) u102 102) u124 124),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2502 u104 104),(R (R Z6753 u82 82) u94 94),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3462,(R Z7748 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z719,(R Z5033 u76 76),Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6030,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z6912 u44 44) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4106 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z5538,Z1038,Z1038⟩,⟨Z2039,Z6272,Z2039,Z2039⟩,⟨(R u127 Z3057 127),(R Z7228 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4712,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u58 Z1295 58),(R (R (R Z5718 u38 38) u102 102) u106 106),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2339,(R Z6603 u104 104),Z2339,Z2339⟩,⟨(R u63 Z3269 63),(R Z7567 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4900,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5827,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2531 113),Z6806,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3539,(R (R Z7823 u44 44) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z742 79),Z5109,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6084 u44 44),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2800 u102 102),(R Z7041 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3747⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4354,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1141,(R Z5569 u106 106),Z1141,Z1141⟩,⟨Z2121,(R Z6406 u94 94),Z2121,Z2121⟩,⟨(R u127 Z3164 127),(R Z7251 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4757,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1338 u82 82) u122 122),(R (R Z5753 u38 38) u102 102),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨Z2364,Z6658,Z2364,Z2364⟩,⟨Z3321,(R Z7647 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z645 79),(R Z4975 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,(R Z5858 u124 124),Z1501,Z1501⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6831 u94 94),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3613⟩,⟨⟨(R u15 Z759 15),Z5145,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,Z6131,Z1814,Z1814⟩,⟨(R u127 Z2850 127),(R Z7071 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1822,Z6147,Z1822,Z1822⟩,⟨Z2873,(R Z7107 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R Z189 u76 76),(R Z4444 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1156 88),Z5580,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2134 u106 106),Z6420,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u58 Z3188 58),(R (R Z7260 u44 44) u82 82),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4804 u38 38) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1355,(R (R Z5758 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2378,(R Z6675 u44 44),Z2378,Z2378⟩,⟨Z3327,Z7658,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z5875,Z1510,Z1510⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6837 u94 94),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5430,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),(R Z6202 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2930 49),(R Z7138 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4592 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5627,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2217,(R Z6512 u94 94),Z2217,Z2217⟩,⟨(R u63 Z3235 63),(R Z7336 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4859 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R (R (R Z5794 u38 38) u102 102) u124 124),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6738,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R (R Z7698 u94 94) u104 104),Z3420,Z3420⟩⟩,⟨⟨Z695,(R (R Z5014 u76 76) u106 106),Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5991,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6876 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R Z5514 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2016,Z6244,Z2016,Z2016⟩,⟨(R u58 Z2987 58),(R Z7186 u82 82),(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨Z284,(R Z4624 u106 106),Z284,Z284⟩,⟨Z1280,(R (R Z5677 u38 38) u102 102),Z1280,Z1280⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6562,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3256 127),(R Z7390 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4881 u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1410,(R (R Z5810 u38 38) u102 102),Z1410,Z1410⟩,⟨(R u49 Z2511 49),(R (R Z6759 u44 44) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3491,Z7755,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z726 15),(R Z5043 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6052,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2755,(R Z6977 u44 44),Z2755,Z2755⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4153 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1051 86),(R (R Z5551 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2050,Z6300,Z2050,Z2050⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R Z7233 u44 44) u82 82),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4733 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u58 Z1301 58),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2345,Z6616,Z2345,Z2345⟩,⟨(R u63 Z3274 63),(R (R Z7583 u44 44) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z579,(R Z4910 u76 76),Z579,Z579⟩,⟨Z1471,Z5834,Z1471,Z1471⟩,⟨(R u113 Z2537 113),(R Z6818 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3561⟩,⟨⟨(R u79 Z747 79),Z5127,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,(R Z6103 u82 82),Z1789,Z1789⟩,⟨(R u63 Z2815 63),(R (R Z7046 u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R (R Z5162 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1846,Z6162,Z1846,Z1846⟩,⟨(R Z2883 u24 24),(R Z7113 u44 44),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4480 u38 38) u102 102),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z5599 u38 38) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2143,Z6444,Z2143,Z2143⟩,⟨(R u58 Z3196 58),(R (R (R Z7273 u44 44) u82 82) u104 104),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u1 Z415 1),Z4823,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,Z5765,Z1366,Z1366⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6684 u44 44),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3373,(R Z7669 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z669,(R Z4990 u76 76),Z669,Z669⟩,⟨Z1519,Z5931,Z1519,Z1519⟩,⟨(R u113 Z2633 113),Z6842,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z889 u22 22),(R (R Z5464 u38 38) u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1911,(R Z6211 u82 82),Z1911,Z1911⟩,⟨(R u113 Z2955 113),(R (R Z7153 u44 44) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4598 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1248,Z5653,Z1248,Z1248⟩,⟨Z2224,(R Z6520 u94 94),Z2224,Z2224⟩,⟨(R u63 Z3241 63),Z7341,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z463,Z4865,Z463,Z463⟩,⟨Z1398,(R (R (R Z5798 u38 38) u102 102) u106 106),Z1398,Z1398⟩,⟨(R Z2476 u44 44),Z6742,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3436,(R (R Z7714 u94 94) u104 104),Z3436,Z3436⟩⟩,⟨⟨Z704,(R (R (R Z5024 u38 38) u76 76) u102 102),Z704,Z704⟩,⟨Z1629,Z6006,Z1629,Z1629⟩,⟨(R u49 Z2719 49),Z6891,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3670⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4067 u76 76),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u20 Z978 20),(R (R Z5523 u38 38) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2027 u104 104),Z6254,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u58 Z2991 58),(R (R Z7195 u82 82) u104 104),(R u58 Z2991 58),(R u58 Z2991 58)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4656 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1286,(R Z5700 u124 124),Z1286,Z1286⟩,⟨Z2319,Z6579,Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R Z7429 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4886 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1414 20),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2524 49),(R Z6772 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3508,(R Z7780 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5056 u76 76) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1735 u38 38),Z6063,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6996 u44 44),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3733⟩⟩,⟨⟨⟨Z141,(R Z4164 u106 106),Z141,Z141⟩,⟨Z1075,(R (R Z5555 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2083,Z6311,Z2083,Z2083⟩,⟨(R u63 Z3140 63),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z353,(R Z4743 u76 76),Z353,Z353⟩,⟨Z1305,(R (R Z5736 u106 106) u124 124),Z1305,Z1305⟩,⟨Z2351,(R (R Z6636 u44 44) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3298 127),(R Z7633 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4952 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1492,(R Z5839 u106 106),Z1492,Z1492⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z6822 u104 104),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,Z3589⟩,⟨⟨(R u79 Z751 79),Z5134,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1798,Z6112,Z1798,Z1798⟩,⟨(R u127 Z2834 127),(R Z7051 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z792 79),Z5178,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1853,(R Z6182 u82 82),Z1853,Z1853⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7120 u94 94),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4519 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5608 u38 38) u102 102),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u58 Z2153 58),(R Z6467 u104 104),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨Z3217,(R Z7279 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z429,(R Z4836 u124 124),Z429,Z429⟩,⟨Z1375,(R Z5781 u124 124),Z1375,Z1375⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6714 u82 82),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3392,(R Z7678 u44 44),Z3392,Z3392⟩⟩,⟨⟨Z683,(R (R (R Z5003 u38 38) u76 76) u102 102),Z683,Z683⟩,⟨(R Z1526 u22 22),Z5959,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u116 Z2685 116),(R Z6851 u44 44),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z926 20),(R (R Z5477 u38 38) u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1919 u102 102),(R Z6218 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u58 Z2968 58),Z7159,(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4606 u38 38) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1260,Z5660,Z1260,Z1260⟩,⟨Z2237,Z6539,Z2237,Z2237⟩,⟨(R u127 Z3248 127),(R Z7349 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z478,(R (R Z4871 u38 38) u102 102),Z478,Z478⟩,⟨(R u20 Z1402 20),(R (R Z5802 u38 38) u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2492,(R Z6749 u82 82),Z2492,Z2492⟩,⟨Z3454,Z7739,Z3454,Z3454⟩⟩,⟨⟨Z712,(R (R (R Z5028 u38 38) u76 76) u102 102),Z712,Z712⟩,⟨(R u88 Z1650 88),Z6015,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2733 113),(R Z6907 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),Z5531,(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨Z2036,Z6264,Z2036,Z2036⟩,⟨(R u63 Z3025 63),(R (R Z7220 u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4680,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1290,(R Z5710 u106 106),Z1290,Z1290⟩,⟨Z2329,Z6587,Z2329,Z2329⟩,⟨(R u63 Z3266 63),(R (R Z7469 u44 44) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4897,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5818 u106 106),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2528 113),(R Z6782 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,(R Z7810 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z737 15),Z5103,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6079,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u86 Z2792 86),(R Z7029 u44 44),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3741⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4334 u38 38) u102 102),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5566 u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2107,Z6336,Z2107,Z2107⟩,⟨(R u127 Z3154 127),(R Z7248 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4749 u76 76) u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1317,(R Z5748 u124 124),Z1317,Z1317⟩,⟨Z2358,(R Z6654 u44 44),Z2358,Z2358⟩,⟨Z3317,(R Z7641 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z621 15),(R Z4968 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),Z5853,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6827,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,Z3596⟩,⟨⟨(R u79 Z755 79),Z5138,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1809,(R Z6127 u94 94),Z1809,Z1809⟩,⟨(R u127 Z2846 127),Z7062,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,Z5419,Z811,Z811⟩,⟨(R u116 Z1864 116),(R (R Z6192 u82 82) u94 94),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u58 (R u49 Z2914 49) 58),(R Z7130 u104 104),(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨Z218,(R (R Z4554 u38 38) u102 102),Z218,Z218⟩,⟨(R u88 Z1217 88),(R (R Z5621 u38 38) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2189,Z6486,Z2189,Z2189⟩,⟨(R Z3227 u94 94),(R Z7300 u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4850 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z5790 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6731 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3408,(R (R Z7690 u94 94) u104 104),Z3408,Z3408⟩⟩,⟨⟨Z690,(R Z5009 u76 76),Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5982,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),(R Z6865 u104 104),(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4014 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,(R Z5504 u124 124),Z961,Z961⟩,⟨Z1977,(R Z6227 u82 82),Z1977,Z1977⟩,⟨(R u58 Z2979 58),(R (R Z7177 u82 82) u94 94),(R u58 Z2979 58),(R u58 Z2979 58)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4614 u38 38) u102 102) u124 124),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1265,(R (R Z5672 u38 38) u102 102),Z1265,Z1265⟩,⟨Z2273,(R Z6551 u44 44),Z2273,Z2273⟩,⟨(R u127 Z3252 127),(R Z7357 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z485,(R (R Z4875 u38 38) u102 102),Z485,Z485⟩,⟨Z1406,(R (R Z5806 u38 38) u102 102),Z1406,Z1406⟩,⟨Z2503,(R Z6754 u82 82),Z2503,Z2503⟩,⟨Z3463,(R (R Z7749 u44 44) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5034 u76 76) u124 124),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6034 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6915 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4110 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1044 u22 22),Z5539,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2040,(R Z6274 u44 44),Z2040,Z2040⟩,⟨(R u127 Z3061 127),(R Z7229 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4714 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1296,(R (R Z5719 u38 38) u102 102),Z1296,Z1296⟩,⟨Z2340,Z6608,Z2340,Z2340⟩,⟨(R u63 Z3270 63),(R Z7571 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4901 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R Z5830 u124 124),Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R Z6807 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3542,(R (R Z7825 u44 44) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z743 79),Z5111,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z6087,Z1765,Z1765⟩,⟨Z2806,(R (R Z7042 u82 82) u94 94),Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨Z163,(R (R Z4386 u38 38) u102 102),Z163,Z163⟩,⟨Z1142,(R Z5571 u106 106),Z1142,Z1142⟩,⟨Z2122,(R Z6408 u94 94),Z2122,Z2122⟩,⟨(R u127 Z3165 127),(R (R Z7252 u44 44) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z390,(R (R Z4759 u38 38) u102 102),Z390,Z390⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z5754 u38 38) u102 102) u106 106),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2367,Z6659,Z2367,Z2367⟩,⟨Z3322,Z7648,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z646 79),(R Z4976 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,(R Z5866 u124 124),Z1503,Z1503⟩,⟨(R u113 Z2573 113),(R (R Z6832 u94 94) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3614⟩,⟨⟨(R u15 Z760 15),Z5147,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,Z6135,Z1815,Z1815⟩,⟨(R u127 Z2852 127),(R Z7075 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29164 ok29164)
