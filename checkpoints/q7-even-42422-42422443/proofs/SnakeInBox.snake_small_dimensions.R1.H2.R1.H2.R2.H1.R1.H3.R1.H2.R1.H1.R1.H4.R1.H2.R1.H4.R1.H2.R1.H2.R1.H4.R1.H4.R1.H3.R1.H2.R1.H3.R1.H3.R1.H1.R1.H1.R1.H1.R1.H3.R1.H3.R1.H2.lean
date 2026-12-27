import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s38877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 8707836057283482812428) (lf 57349)) (node (lf 30239724199943) (lf 981884785264377910) (lf 30239724199943) (lf 30239724199943)) (node (lf 119310502125765) (lf 864790088797028380) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925351) (lf 8265123241897275113548) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143287027277828) (lf 3506491) (lf 8707709970787567370278) (lf 9740205143287027277828)) (node (lf 1466419) (lf 131954482577520) (lf 1466419) (lf 1466419)) (node (lf 1062970472097415308) (lf 8322482204) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449960523) (lf 860290892853379092) (lf 7449960523) (lf 7449960523))) (node (node (lf 88520417976457) (lf 3514795) (lf 108863597101106) (lf 88520417976457)) (node (lf 8120623129) (lf 7527172381168909221904) (lf 8120623129) (lf 8120623129)) (node (lf 119311441748119) (lf 8265060178308352278580) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419347177) (lf 15838576703) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3959660571) (lf 107212048400400) (lf 115462009143366) (lf 3959660571)) (node (lf 1581121) (lf 1080963973643681816) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 900825484228100160) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8117540244724680163336) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1204363) (lf 3424531) (lf 8117333085738890510356) (lf 1204363)) (node (lf 15570616456) (lf 918841539252813888) (lf 15570616456) (lf 15570616456)) (node (lf 1663051) (lf 900822184887795740) (lf 1663051) (lf 1663051)) (node (lf 7315693637) (lf 119854821228628) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3227975) (lf 134151559610406) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 79173158895632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 47834460741651) (lf 7600923345159537033262) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584194667) (lf 891817740988891178) (lf 7584194667) (lf 7584194667))) (node (node (lf 12013723795) (lf 3408241) (lf 9002893916859104002108) (lf 12013723795)) (node (lf 103916399648923) (lf 8265123208911926280208) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287348809) (lf 1008905280631341108) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662515) (lf 8559919828922833928200) (lf 16443662515) (lf 16443662515))) (node (node (lf 85835946946058649289785356) (lf 13087244312) (lf 8707908148962381332554) (lf 85835946946058649289785356)) (node (lf 46734412161093) (lf 105561169854488) (lf 46734412161093) (lf 46734412161093)) (node (lf 68725718556749) (lf 927847084408291392) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672658419804) (lf 6936723446222775697420) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 565253) (lf 3522847) (lf 8707745989688981749780) (lf 565253)) (node (lf 4093992973) (lf 107215269625920) (lf 4093992973) (lf 4093992973)) (node (lf 8634058124478226456770) (lf 1008916274136809500) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7047274535) (lf 123153624793184) (lf 7047274535) (lf 7047274535))) (node (node (lf 79174300680324) (lf 3490127) (lf 7305793452179133595690) (lf 79174300680324)) (node (lf 7852236853) (lf 7379481334988652527632) (lf 7852236853) (lf 7852236853)) (node (lf 1089990970752647314) (lf 95665565368366) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 130307833233612) (lf 1044940129527726140) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 83418980840614172431630340) (lf 3187075) (lf 8560280145480326545468) (lf 83418980840614172431630340)) (node (lf 35738222026781) (lf 131948911755288) (lf 35738222026781) (lf 35738222026781)) (node (lf 103972048137830297584173128) (lf 900819989354315830) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 112434676557187077582258228) (lf 8560054936911655288840) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1319067) (lf 123156241842204) (lf 8117540285406610391122) (lf 1319067)) (node (lf 47834058006599) (lf 113255335444504) (lf 47834058006599) (lf 47834058006599)) (node (lf 778331) (lf 8855355999663247949896) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 8707664920497642422284) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208302727) (lf 3408175) (lf 8560262109091584475156) (lf 11208302727)) (node (lf 16040452239) (lf 8053751875) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939107644646129676) (lf 117653516222492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642313) (lf 1044940126038065160) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13892722831) (lf 3211609) (lf 134151828045866) (lf 13892722831)) (node (lf 65424633258023) (lf 819734302656217104) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972254741) (lf 7379562419573154644020) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911055) (lf 1098987173548294214) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642887) (lf 10939293724) (lf 8117513256112264724548) (lf 14429642887)) (node (lf 8389107741) (lf 900818886352863256) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357961242) (lf 864793391358541882) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 108860778528776) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509830173) (lf 963865988708352046) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 123153356161048) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153045214564942040) (lf 8855446071655795523656) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658034801) (lf 9002893890470824935436) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 155655) (lf 3211529) (lf 8707908114877520871436) (lf 155655)) (node (lf 1324114369164140550) (lf 100066497888310) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 119310502125705) (lf 98961684070428) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990891) (lf 112158508515404) (lf 1990891) (lf 1990891))) (node (node (lf 13490004101) (lf 3440961) (lf 8707745999584586399782) (lf 13490004101)) (node (lf 11289920813158069854226) (lf 810727101253746704) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12322920488879339945998) (lf 810743596075876398) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846266603) (lf 12819005460) (lf 16846266603) (lf 16846266603))) (node (node (lf 720655664502898824) (lf 3228003) (lf 118759201898546) (lf 720655664502898824)) (node (lf 8120705049) (lf 900799098364952592) (lf 8120705049) (lf 8120705049)) (node (lf 118211661586583) (lf 927840487338524724) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153054011731837160) (lf 16376127604) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 6107389979) (lf 95662008287256) (lf 129755660517446) (lf 6107389979)) (node (lf 17248559265) (lf 900822184887795736) (lf 17248559265) (lf 17248559265)) (node (lf 53332555816989) (lf 8855337980866691924032) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 8707908112678497615880) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597587) (lf 3326229) (lf 97866467393556) (lf 1597587)) (node (lf 32438747488267) (lf 105558753960000) (lf 32438747488267) (lf 32438747488267)) (node (lf 99739700883462732043010058) (lf 102262634922012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 827461) (lf 123153624596564) (lf 827461) (lf 827461))) (node (node (lf 13624500363) (lf 3375433) (lf 9003074048749571244070) (lf 13624500363)) (node (lf 434227) (lf 837748699420655632) (lf 434227) (lf 434227)) (node (lf 63228026183699) (lf 864786794020339758) (lf 63228026183699) (lf 63228026183699)) (node (lf 7584194661) (lf 1044940128319766570) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161436819) (lf 3506545) (lf 118759872987196) (lf 14161436819)) (node (lf 138001394393243) (lf 1080943083460100112) (lf 138001394393243) (lf 138001394393243)) (node (lf 48934106505241) (lf 98964368982068) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846315699) (lf 7453151213295266594824) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663780156267462668) (lf 100066497314844) (lf 129756465823826) (lf 85837127663780156267462668)) (node (lf 97926681115941660810297348) (lf 109956800512024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 105181121531399715726983244) (lf 1080969471202066496) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852565098911132447113276) (lf 8560036924712169029644) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 115458653700116) (lf 10000375941)) (node (lf 892941) (lf 112163273277516) (lf 892941) (lf 892941)) (node (lf 1679437) (lf 112155823800348) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 860280996443275272) (lf 16577798375) (lf 16577798375))) (node (node (lf 112159649513604) (lf 3227987) (lf 8560172049193664806954) (lf 112159649513604)) (node (lf 134702322573461) (lf 7084360451406527102992) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610195) (lf 1008901982364893230) (lf 64327403610195) (lf 64327403610195)) (node (lf 7584211047) (lf 13154902084) (lf 7584211047) (lf 7584211047))) (node (node (lf 10000416900) (lf 3416479) (lf 9003056046445689634876) (lf 10000416900)) (node (lf 4094124061) (lf 819750793317302296) (lf 4094124061) (lf 4094124061)) (node (lf 123709622509769) (lf 1008906378532257846) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443654372) (lf 8707664918298619166728) (lf 16443654372) (lf 16443654372))) (node (node (lf 1269911) (lf 13087211548) (lf 9003002015344788996178) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 119852807913496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1827035) (lf 927851482723237960) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 7969840193544191967244) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 9003001981259928535060) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 981902379597906006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 8053751836) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196226605860044872) (lf 860268902083624972) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13892706439) (lf 3391835) (lf 8707854088174666743850) (lf 13892706439)) (node (lf 135801968418967) (lf 819734305072136208) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327672045589) (lf 7896071253637961613364) (lf 64327672045589) (lf 64327672045589)) (node (lf 1974385) (lf 1098989372571549770) (lf 1974385) (lf 1974385))) (node (node (lf 1677910037) (lf 837759150552727568) (lf 8117540277710028996676) (lf 1677910037)) (node (lf 105565801365684) (lf 981883680853491736) (lf 105565801365684) (lf 105565801365684)) (node (lf 121510733439131) (lf 918836584202731578) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440393833) (lf 111059801817096) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 4362346513) (lf 95668451344430) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 8322482200) (lf 1646665) (lf 1646665)) (node (lf 1153045214564909216) (lf 1080973870054113352) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657969217) (lf 9002902897670079692812) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 91269397528596) (lf 1138821)) (node (lf 12282290311) (lf 927843788759089210) (lf 12282290311) (lf 12282290311)) (node (lf 128106595131529) (lf 1080962874132037660) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990819) (lf 113257751412814) (lf 1990819) (lf 1990819))) (node (node (lf 1812045835) (lf 3547567) (lf 8707755006783841157158) (lf 1812045835)) (node (lf 133602945179827) (lf 900799095143333904) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532684431) (lf 810743598760230958) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943787) (lf 1062954525352886292) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422773267) (lf 3178857) (lf 134152364916786) (lf 3422773267)) (node (lf 1405189058732654616) (lf 927820693713305616) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 9076798002144061571222) (lf 1080962874132299828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852679251) (lf 1099008064269221996) (lf 7852679251) (lf 7852679251))) (node (node (lf 14698111115) (lf 107215269134360) (lf 8707908146763358076998) (lf 14698111115)) (node (lf 581699) (lf 900825483422728216) (lf 581699) (lf 581699)) (node (lf 51133398229021) (lf 918839882737614912) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727732084845) (lf 7231790286609372577804) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 7969840197942238478356) (lf 1409359877)) (node (lf 837765199679471754) (lf 981891934036115520) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410416455883) (lf 105558753935388) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443613413) (lf 1008923972329013334) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559941) (lf 3260747) (lf 7231970447087142141994) (lf 15944059559941)) (node (lf 3557187605) (lf 79170474573840) (lf 3557187605) (lf 3557187605)) (node (lf 102158438020455122562727954) (lf 918829987132964910) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389501005) (lf 882810542271004722) (lf 8389501005) (lf 8389501005))) (node (node (lf 46731190509587) (lf 3277173) (lf 134153036005436) (lf 46731190509587)) (node (lf 7010609527555859234970) (lf 100059182235672) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332287332377) (lf 864791189650931766) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528306159701) (lf 8707529810309797806088) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 778273) (lf 107215269134364) (lf 129756868477016) (lf 778273)) (node (lf 125907571875973) (lf 109959216431128) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709890977997) (lf 8855446067257749012544) (lf 123709890977997) (lf 123709890977997)) (node (lf 1056879) (lf 7305676342096147333132) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1105927) (lf 3211559) (lf 129752305074196) (lf 1105927)) (node (lf 11142328850567594852390) (lf 113260637421646) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59929625469003) (lf 1080976068271767580) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911015) (lf 882810539452432392) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973575) (lf 3375445) (lf 8560181056392919564330) (lf 1140973575)) (node (lf 1098981675319574676) (lf 8264952072126085890064) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51132995624981) (lf 7084369478396991160372) (lf 51132995624981) (lf 51132995624981)) (node (lf 7449960495) (lf 1062957271447273535) (lf 7449960495) (lf 7449960495))) (node (node (lf 12080816260) (lf 3539325) (lf 111063828348996) (lf 12080816260)) (node (lf 35738221977629) (lf 95663149137944) (lf 35738221977629) (lf 35738221977629)) (node (lf 14564376776) (lf 1008906380142968886) (lf 14564376776) (lf 14564376776)) (node (lf 134706416615604) (lf 8707709954294892953608) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1237135) (lf 819750800632234030) (lf 8707908156658962727000) (lf 1237135)) (node (lf 127007486189767) (lf 8322187288) (lf 127007486189767) (lf 127007486189767)) (node (lf 12987084341976450695256) (lf 109959216529480) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958111) (lf 9002857861673805905932) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1122313) (lf 3326259) (lf 8707628905994274553894) (lf 1122313)) (node (lf 12953444497) (lf 1080983768276009050) (lf 12953444497) (lf 12953444497)) (node (lf 130306960629957) (lf 1008926169741606940) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257865) (lf 9395757068) (lf 15638257865) (lf 15638257865))) (node (node (lf 9346855575561) (lf 3277149) (lf 7231970451485188653106) (lf 9346855575561)) (node (lf 1107989974220161174) (lf 8264979093723850162192) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48934106587207) (lf 864790092823658548) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577380161132323242088) (lf 14496235583) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 48929945329673) (lf 927831143100301328) (lf 8560280149878373056580) (lf 48929945329673)) (node (lf 532543) (lf 98964368424984) (lf 532543) (lf 532543)) (node (lf 138003407855819) (lf 1080966172667183162) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528306077785) (lf 118756383326216) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15100813457) (lf 981883685752750132) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745223) (lf 918829986595848220) (lf 57730333745223) (lf 57730333745223)) (node (lf 942183) (lf 963882476215369804) (lf 942183) (lf 942183)) (node (lf 141303352131776) (lf 120955675049996) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 6567806583544469602324) (lf 1138823)) (node (lf 1368201) (lf 1008908582051905594) (lf 1368201) (lf 1368201)) (node (lf 1044945627757707400) (lf 100061195714588) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852597349) (lf 113258020143182) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3293509) (lf 118758396592166) (lf 9597722763)) (node (lf 133603213631667) (lf 981863889643962384) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071978770998018190) (lf 837765193840148526) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224444023324234301610) (lf 12819152934) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3342697) (lf 7969876248729490063420) (lf 10134659219)) (node (lf 67624059232283) (lf 1008885487811330064) (lf 67624059232283) (lf 67624059232283)) (node (lf 53332287348821) (lf 8265123228703135580212) (lf 53332287348821) (lf 53332287348821)) (node (lf 7718199347) (lf 7231754255613330292744) (lf 7718199347) (lf 7718199347))) (node (node (lf 33537050976269) (lf 123158389325848) (lf 120959835799626) (lf 33537050976269)) (node (lf 1630403) (lf 963875879145439256) (lf 1630403) (lf 1630403)) (node (lf 53332555767837) (lf 8855355995265201438784) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 7969660049559096819724) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 106501) (lf 3359007) (lf 7748515297854340235284) (lf 106501)) (node (lf 8633913991695749628042) (lf 1080971125838446656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410282221707) (lf 918844280247222300) (lf 120410282221707) (lf 120410282221707)) (node (lf 1892455) (lf 1080983765658763354) (lf 1892455) (lf 1892455))) (node (node (lf 5167620109) (lf 3490125) (lf 8117414162626811232298) (lf 5167620109)) (node (lf 434197) (lf 79172890492944) (lf 434197) (lf 434197)) (node (lf 133605092909203) (lf 927837188803641390) (lf 133605092909203) (lf 133605092909203)) (node (lf 1080994218402152652) (lf 1062954527366152242) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 29139004465157) (lf 3375481) (lf 8117540273311982485564) (lf 29139004465157)) (node (lf 9224227823600260169882) (lf 113254932381720) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769417) (lf 864791192066850870) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528305913909) (lf 7231889363602151653384) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 188431) (lf 13086916636) (lf 134155183489116) (lf 188431)) (node (lf 8412634141899923931268) (lf 1008918473160097816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123160135155916) (lf 1080969472007602240) (lf 123160135155916) (lf 123160135155916)) (node (lf 909407) (lf 9002776796880513089548) (lf 909407) (lf 909407)))) (node (node (node (lf 2617434119) (lf 3375405) (lf 8560235087493820203028) (lf 2617434119)) (node (lf 11745452175) (lf 119859854393428) (lf 11745452175) (lf 11745452175)) (node (lf 51132458639373) (lf 963883575726948380) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266164902) (lf 9127321608) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301985295) (lf 3473751) (lf 118758665027626) (lf 5301985295)) (node (lf 1499191) (lf 6863008529720864587792) (lf 1499191) (lf 1499191)) (node (lf 51133264076869) (lf 8855256909476329340980) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194319) (lf 13288333382) (lf 16175194319) (lf 16175194319))) (node (node (lf 3691175955) (lf 3441023) (lf 127556503011396) (lf 3691175955)) (node (lf 68723839311901) (lf 95665833492504) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398278219) (lf 7379562422871689527354) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147447) (lf 7969876220142187741192) (lf 8121147447) (lf 8121147447))) (node (node (lf 1318945) (lf 918841538044854318) (lf 9003074085033454960744) (lf 1318945)) (node (lf 127008023109831) (lf 1008926169741606936) (lf 127008023109831) (lf 127008023109831)) (node (lf 12987084341976450662432) (lf 963880279742267464) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067577) (lf 7969876222341210996748) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9739988966106397196292) (lf 3326265) (lf 103365233573926) (lf 9739988966106397196292)) (node (lf 1974465) (lf 123158389522528) (lf 1974465) (lf 1974465)) (node (lf 1062970472097464516) (lf 123153356161052) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080992019110461640) (lf 1044940126306500620) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1224996691971784712) (lf 3408225) (lf 9002857882564526833714) (lf 1224996691971784712)) (node (lf 3691421721) (lf 7527136352371890192400) (lf 3691421721) (lf 3691421721)) (node (lf 103367511432038939215151126) (lf 8265042163909842763828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657395039200706664) (lf 14764728412) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 84628054144109948558278664) (lf 1008895936393117712) (lf 9003056050843736145988) (lf 84628054144109948558278664)) (node (lf 1581247) (lf 927841584031383576) (lf 1581247) (lf 1581247)) (node (lf 8191345281055680184474) (lf 1080966173204283450) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8121032793) (lf 134149546344456) (lf 8121032793) (lf 8121032793))) (node (node (lf 1400995) (lf 837769597188259894) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 1080959575597105180) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925349) (lf 112158239785036) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 7969939272735994298380) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 9002983962463372509196) (lf 155653)) (node (lf 1324087980348203014) (lf 1080963977066709046) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 128106595147973) (lf 900818886352863260) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990887) (lf 1008918474770874444) (lf 1990887) (lf 1990887))) (node (node (lf 9731907719) (lf 3350935) (lf 107763280150566) (lf 9731907719)) (node (lf 32439150206995) (lf 10939760760) (lf 32439150206995) (lf 32439150206995)) (node (lf 1695823) (lf 6715425586424339398702) (lf 1695823) (lf 1695823)) (node (lf 8255266891) (lf 882810540257738772) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731940489) (lf 3539297) (lf 8707755013380910923826) (lf 9731940489)) (node (lf 4362510361) (lf 7600959357463881646096) (lf 4362510361) (lf 4362510361)) (node (lf 135804250415303) (lf 8855355988668131672116) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175177961) (lf 15839256684) (lf 16175177961) (lf 16175177961))) (node (node (lf 6107144219) (lf 10938974232) (lf 118760544075846) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 100063611633688) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 53332555817045) (lf 7896107289032050409536) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 8707836055084459556872) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1335435) (lf 3178773) (lf 8707628896098669903892) (lf 1335435)) (node (lf 1400875) (lf 927847087293972544) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 918836583665713180) (lf 50033081294923) (lf 50033081294923)) (node (lf 893029) (lf 119855089664084) (lf 893029) (lf 893029))) (node (node (lf 13624270987) (lf 3260743) (lf 9002956955159259398182) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 783705503086903312) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 63228026200147) (lf 864786791604420654) (lf 63228026200147) (lf 63228026200147)) (node (lf 68726792478797) (lf 909832139498405930) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161207443) (lf 3441009) (lf 108864268189756) (lf 14161207443)) (node (lf 138001394393267) (lf 981863891926204432) (lf 138001394393267) (lf 138001394393267)) (node (lf 66526963769431) (lf 1008905280899776564) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880275) (lf 8707493781512778776584) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127537679366701088780) (lf 95668450738204) (lf 118761349382226) (lf 85837127537679366701088780)) (node (lf 55531042086981) (lf 105561438289944) (lf 55531042086981) (lf 55531042086981)) (node (lf 51132995575837) (lf 927847084676726848) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672658419772) (lf 7231871351402665394188) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 9002893894868871446548) (lf 9463472261)) (node (lf 7315218445) (lf 109959216431171) (lf 7315218445) (lf 7315218445)) (node (lf 8634004080183119200394) (lf 1080973869248479260) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986798631) (lf 131949717815408) (lf 7986798631) (lf 7986798631))) (node (node (lf 918813498284261508) (lf 3539279) (lf 107763548586026) (lf 918813498284261508)) (node (lf 7852171285) (lf 783705505637187600) (lf 7852171285) (lf 7852171285)) (node (lf 8929206034056095482002) (lf 95665833803822) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 131957302001868) (lf 1062954528037240892) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 83418980840616371454885892) (lf 3219847) (lf 8707854098070271393852) (lf 83418980840616371454885892)) (node (lf 68723839311931) (lf 8053293080) (lf 68723839311931) (lf 68723839311931)) (node (lf 103971162662587912732344344) (lf 918834385179476022) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 112434528969722038816768052) (lf 8707628889501600137224) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1319063) (lf 123158389325852) (lf 8707836095766389784658) (lf 1319063)) (node (lf 56630687948871) (lf 1008919572671741976) (lf 56630687948871) (lf 56630687948871)) (node (lf 778327) (lf 918844283200045128) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 9002812825677532119052) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 8707836061681529323540) (lf 13355786375)) (node (lf 96218744414351) (lf 13087211604) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285601103884) (lf 119852807913500) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13282196226605860044900) (lf 1044909887320743944) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11745222795) (lf 3277145) (lf 8707809052178392956970) (lf 11745222795)) (node (lf 65424633159703) (lf 7896026197850478526480) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 7527136372163099492404) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040911023) (lf 13556768842) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429905047) (lf 131952334995523) (lf 8560235113882099269700) (lf 14429905047)) (node (lf 106115557187765) (lf 918833285130780696) (lf 106115557187765) (lf 106115557187765)) (node (lf 104576584825608357357895706) (lf 8855337977568157040698) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 8117459179931387346952) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214797329) (lf 981880387217866798) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 123153624596504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976714764448) (lf 1008916275747618888) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034785) (lf 108861046964236) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 9003056020057410568204) (lf 155659)) (node (lf 12282355879) (lf 107214598537270) (lf 12282355879) (lf 12282355879)) (node (lf 128106595147913) (lf 963869282075574300) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 963883575726997582) (lf 1925315) (lf 1925315))) (node (node (lf 13490069641) (lf 3473729) (lf 9002893904764476096550) (lf 13490069641)) (node (lf 11289920815357093109778) (lf 819734300642705424) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12322920488879339913230) (lf 8264952088618760306734) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15906726091) (lf 9932890132) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 3260771) (lf 120958225186866) (lf 1204243)) (node (lf 1405158271735988248) (lf 900799098633388048) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 135804116066455) (lf 927840487606960180) (lf 135804116066455) (lf 135804116066455)) (node (lf 1990771) (lf 16375513183) (lf 1990771) (lf 1990771))) (node (node (lf 12550627475) (lf 100066497314840) (lf 134153707094086) (lf 12550627475)) (node (lf 1153027620231151776) (lf 918836583665713176) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 51133398294605) (lf 900825486644019264) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846250171) (lf 6272559594774731063308) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 9002812830075578630164) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 107215269298240) (lf 102816082649227) (lf 102816082649227)) (node (lf 99740291179273090748661770) (lf 102262903357468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906709733) (lf 131949449314388) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 6936777505910978658346) (lf 7453250302387237781643)) (node (lf 3557187605) (lf 864770297587531792) (lf 3557187605) (lf 3557187605)) (node (lf 102158438020456222141603906) (lf 8265042160611307880494) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727060930637) (lf 1062954526829281322) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7748434236364146507923) (lf 3539313) (lf 120958896275516) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 79173159682064) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882073) (lf 7379562420672666271798) (lf 66526426882073) (lf 66526426882073)) (node (lf 16309182643) (lf 81372987424776) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736230924) (lf 107214597963804) (lf 134154512400466) (lf 85837127663781805736230924)) (node (lf 97926681115943859833552900) (lf 963880277192015896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 105180088500219139439820828) (lf 105561170018368) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 114852675792886373586534460) (lf 8707610877302113878028) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 118757188632596) (lf 13221601413)) (node (lf 1351139265865924620) (lf 113262784577614) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 51132458688581) (lf 963882476215304220) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638257863) (lf 860285394489851912) (lf 15638257863) (lf 15638257863))) (node (node (lf 112159850864772) (lf 3277139) (lf 8707746001783609655338) (lf 112159850864772)) (node (lf 134702859460757) (lf 7379508356586416799760) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972369429) (lf 1080959576134516782) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584211023) (lf 13154115652) (lf 7584211023) (lf 7584211023))) (node (node (lf 12080816274) (lf 3441021) (lf 9003074060844199149628) (lf 12080816274)) (node (lf 8389107771) (lf 864786790262095896) (lf 8389107771) (lf 8389107771)) (node (lf 123159866687688) (lf 100063611879478) (lf 123159866687688) (lf 123159866687688)) (node (lf 134706416615604) (lf 9002812823478508863496) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1269903) (lf 10939760668) (lf 9003056058540317540434) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 123151745450008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1827031) (lf 963880277192114248) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 8117414146134136815628) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355901063) (lf 3195187) (lf 9003056024455457079316) (lf 13355901063)) (node (lf 1581231) (lf 117660831383638) (lf 1581231) (lf 1581231)) (node (lf 130306960629963) (lf 8322187292) (lf 130306960629963) (lf 130306960629963)) (node (lf 13282196226605860028488) (lf 860290892316508172) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13892968591) (lf 3490139) (lf 9003001993354556440618) (lf 13892968591)) (node (lf 135801968320663) (lf 819734305340571664) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135043605) (lf 8265006135112823734324) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 14093533247) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910025) (lf 864780748316999696) (lf 8560262135479863541828) (lf 1677910025)) (node (lf 12886450362) (lf 1008905279020367896) (lf 12886450362) (lf 12886450362)) (node (lf 138003542139083) (lf 918836586618650682) (lf 138003542139083) (lf 138003542139083)) (node (lf 8121147509) (lf 7748542312855034740744) (lf 8121147509) (lf 8121147509))) (node (node (lf 6509830161) (lf 95668451377198) (lf 6509830161) (lf 6509830161)) (node (lf 48933166964805) (lf 810743593928343580) (lf 48933166964805) (lf 48933166964805)) (node (lf 843877) (lf 109959485259848) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 111060070252556) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 7748380189865518874644) (lf 1204357)) (node (lf 15503646887) (lf 102265520816186) (lf 15503646887) (lf 15503646887)) (node (lf 128107668906121) (lf 98964099989532) (lf 128107668906121) (lf 128107668906121)) (node (lf 8929278100447367282850) (lf 113258019848270) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033271307) (lf 3178821) (lf 9002902911963730853926) (lf 5033271307)) (node (lf 102816485367955) (lf 918813493921251344) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071978770998051014) (lf 7084369475098456277038) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846250187) (lf 1098983322371915796) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570256915) (lf 3211625) (lf 8707836078174203740210) (lf 5570256915)) (node (lf 1531963) (lf 8043708236831480463376) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 98964100251700) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852679219) (lf 5460866824533992112136) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698373275) (lf 13086916632) (lf 9003074066341757288518) (lf 14698373275)) (node (lf 614467) (lf 918839882200645656) (lf 614467) (lf 614467)) (node (lf 68725718605853) (lf 7896125303430559924288) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084829) (lf 7305577262904345001996) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 73733) (lf 3473693) (lf 8117414150532183326740) (lf 73733)) (node (lf 1053944579064422562) (lf 1008911880586788928) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129206509478091) (lf 1008911876090232860) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676933) (lf 8855446081551400173658) (lf 15906676933) (lf 15906676933))) (node (node (lf 1946296333) (lf 3293515) (lf 7453331375972059414570) (lf 1946296333)) (node (lf 7852171315) (lf 981863889643995152) (lf 7852171315) (lf 7852171315)) (node (lf 102158438020456222074355730) (lf 918829989548884014) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 110016824881924623630630988) (lf 891817741525762098) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 29139004497941) (lf 3309941) (lf 8117513251714218213436) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 105557411463192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426865737) (lf 8043645207327418089526) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727329415253) (lf 9002677715489687502856) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 221207) (lf 112163272884252) (lf 134154915053656) (lf 221207)) (node (lf 125907840311429) (lf 109959484866584) (lf 125907840311429) (lf 125907840311429)) (node (lf 123160135155916) (lf 1008911877701107776) (lf 123160135155916) (lf 123160135155916)) (node (lf 1056863) (lf 93467883945996) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 134150351650836) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 113262784905294) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132458688525) (lf 112158239719452) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577781959) (lf 882780300131205128) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154255887) (lf 3359063) (lf 8707755008982864412714) (lf 3154255887)) (node (lf 134152566751380) (lf 8855247882485865283600) (lf 134152566751380) (lf 134152566751380)) (node (lf 64327135158341) (lf 7379517383576880857140) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449731119) (lf 1062957277017636932) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 3359103) (lf 115461874925636) (lf 1237015)) (node (lf 68723839311925) (lf 1008901980485435416) (lf 68723839311925) (lf 68723839311925)) (node (lf 123159866687688) (lf 1008906380411404342) (lf 123159866687688) (lf 123159866687688)) (node (lf 16443539636) (lf 7305793433487435923464) (lf 16443539636) (lf 16443539636))) (node (node (lf 1564823) (lf 837765199141748782) (lf 9003056061838852423768) (lf 1564823)) (node (lf 113812943986823) (lf 1008923970718318616) (lf 113812943986823) (lf 113812943986823)) (node (lf 12986944728738600517664) (lf 109959484964936) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1958079) (lf 7305793435686459179020) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13745036271623) (lf 3178809) (lf 97867675353126) (lf 13745036271623)) (node (lf 16174817455) (lf 119857707188314) (lf 16174817455) (lf 16174817455)) (node (lf 121509793800333) (lf 1080983764853276700) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145189) (lf 12818939916) (lf 16175145189) (lf 16175145189))) (node (node (lf 18143082815497) (lf 3293533) (lf 103366038880306) (lf 18143082815497)) (node (lf 1107989974220062870) (lf 837748703581650960) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426781003847) (lf 7600959377255090946100) (lf 65426781003847) (lf 65426781003847)) (node (lf 1657386792662171752) (lf 14497079384) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5972893717) (lf 89619862028304) (lf 8707854102468317904964) (lf 5972893717)) (node (lf 516155) (lf 864791188308672536) (lf 516155) (lf 516155)) (node (lf 138003407855771) (lf 102262635135034) (lf 138003407855771) (lf 138003407855771)) (node (lf 8121131113) (lf 120955406614536) (lf 8121131113) (lf 8121131113))) (node (node (lf 15101075617) (lf 1008905283517022260) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964745) (lf 927837185984806940) (lf 48933166964745) (lf 48933166964745)) (node (lf 942187) (lf 981896874993287244) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 127552744914956) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 7231889370199221420052) (lf 1204359)) (node (lf 1908903) (lf 1080966176089964602) (lf 1908903) (lf 1908903)) (node (lf 8560262138234951729288) (lf 1008906378532012060) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258181) (lf 1008923970718318676) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 3342661) (lf 120957419880486) (lf 10403029131)) (node (lf 133603213598867) (lf 1008885487810838544) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092016033906830) (lf 837765196256067630) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 860285396771553322) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3244397) (lf 8117450201319434911804) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 1080943082922999824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603593) (lf 981883682867068980) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896691) (lf 7453115184498247565320) (lf 16577896691) (lf 16577896691))) (node (node (lf 51129237020685) (lf 10939727896) (lf 127556905664586) (lf 51129237020685)) (node (lf 1663171) (lf 981890277923356696) (lf 1663171) (lf 1663171)) (node (lf 68725987057741) (lf 918839885153534016) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366077) (lf 8117234002149041668108) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 7969876226739257507860) (lf 4630618117)) (node (lf 499755) (lf 105564055994432) (lf 499755) (lf 499755)) (node (lf 129207314800843) (lf 927851479636181020) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449944167) (lf 119855089909850) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000833945388945089052676) (lf 3359055) (lf 8560136020396645777450) (lf 81000833945388945089052676)) (node (lf 958517) (lf 79173158928400) (lf 958517) (lf 958517)) (node (lf 1089990970954113218) (lf 981880382318870574) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 131957302051044) (lf 882810542942093372) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 46732801187861) (lf 3424633) (lf 8560262131081817030716) (lf 46732801187861)) (node (lf 1548349) (lf 5637373976) (lf 1548349) (lf 1548349)) (node (lf 53332287234073) (lf 864791192335286326) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727329169461) (lf 7305676339897124077576) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 516111) (lf 117660831105052) (lf 129757942218856) (lf 516111)) (node (lf 1026930679425286276) (lf 1080976068271767576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 14832845004) (lf 105561438748736) (lf 14832845004) (lf 14832845004)) (node (lf 115457138689183988937637950) (lf 6936777489418304241676) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 8707809040083765051412) (lf 4765048839)) (node (lf 16040452267) (lf 123156241842260) (lf 16040452267) (lf 16040452267)) (node (lf 59928551661581) (lf 981897974504865820) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 12818907144) (lf 1908841) (lf 1908841))) (node (node (lf 9731956875) (lf 3490135) (lf 120957688315946) (lf 9731956875)) (node (lf 3691405351) (lf 7084369458605781860368) (lf 3691405351) (lf 3691405351)) (node (lf 64327672078421) (lf 819754096281436212) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175194287) (lf 945864786217418822) (lf 16175194287) (lf 16175194287))) (node (node (lf 12282159251) (lf 3473791) (lf 129755526299716) (lf 12282159251)) (node (lf 4094074909) (lf 819754091852234776) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978123) (lf 864793388674187322) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986896983) (lf 8707745983091911983112) (lf 7986896983) (lf 7986896983))) (node (node (lf 2214830105) (lf 927837191689322542) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 1080983764853276696) (lf 118211393151111) (lf 118211393151111)) (node (lf 141302345474265) (lf 8265123239698251857992) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067569) (lf 8117450174931155845132) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9740205138888510980100) (lf 3359035) (lf 7748479278952925855782) (lf 9740205138888510980100)) (node (lf 1974417) (lf 123158389555296) (lf 1974417) (lf 1974417)) (node (lf 990904631520952460) (lf 123153624596508) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1925227) (lf 1062926485121654796) (lf 1925227) (lf 1925227))) (node (node (lf 1224996691971768328) (lf 3440993) (lf 107764085456946) (lf 1224996691971768328)) (node (lf 8120623157) (lf 864770298930003984) (lf 8120623157) (lf 8120623157)) (node (lf 103367511432038939215052822) (lf 8855337974269622157364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192107241) (lf 15570108479) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269787) (lf 1080953530431176720) (lf 9003074065242245660740) (lf 1269787)) (node (lf 1564859) (lf 100061195714584) (lf 1564859) (lf 1564859)) (node (lf 9224371956933029675162) (lf 102262903865402) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943320) (lf 7969939270536971042824) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 95665565057052) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 112158508220492) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 8117513225325939146764) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 8560280119092047478796) (lf 548869)) (node (lf 1324114369164197927) (lf 100066497855542) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 110514274869385) (lf 918833285130780700) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892547) (lf 1008918475039309900) (lf 1892547) (lf 1892547))) (node (node (lf 13490004103) (lf 3375425) (lf 7748515307749944885286) (lf 13490004103)) (node (lf 11289668611578937106450) (lf 79166716444688) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 61028197556295) (lf 7084360467899201519662) (lf 61028197556295) (lf 61028197556295)) (node (lf 7181262891) (lf 891817739512496148) (lf 7181262891) (lf 7181262891))) (node (node (lf 10805715085) (lf 3162467) (lf 111062620389426) (lf 10805715085)) (node (lf 8120705077) (lf 8043681215233716191248) (lf 8120705077) (lf 8120705077)) (node (lf 119311441649815) (lf 918833288083767348) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248952557) (lf 15838576735) (lf 17248952557) (lf 17248952557))) (node (node (lf 3959644179) (lf 13086457880) (lf 120959567364166) (lf 3959644179)) (node (lf 12953559201) (lf 100063880069144) (lf 12953559201) (lf 12953559201)) (node (lf 53332555817037) (lf 8043681241621995257920) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315739) (lf 9002983960264349253640) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1597579) (lf 3277077) (lf 9002776801278559600660) (lf 1597579)) (node (lf 3959808043) (lf 927848738507571264) (lf 3959808043) (lf 3959808043)) (node (lf 58829174317131) (lf 102260219002908) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852564549) (lf 1080987063388209236) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3293511) (lf 8707836071577133973542) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 810727101253779472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033483997203) (lf 8265006131814288850990) (lf 50033483997203) (lf 50033483997203)) (node (lf 8389501035) (lf 12819185706) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013756563) (lf 3457393) (lf 9002920938456868274236) (lf 12013756563)) (node (lf 103916399583387) (lf 1008885489422041104) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287348761) (lf 1080962874669400116) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880243) (lf 9002641686692668473352) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663781805736280084) (lf 107214061027356) (lf 120960372670546) (lf 85837127663781805736280084)) (node (lf 97926090784102505085681668) (lf 918844280247222296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68725718556701) (lf 963875879145603136) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 91268860657676) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 108861583835156) (lf 10000343173)) (node (lf 499725) (lf 112163272949836) (lf 499725) (lf 499725)) (node (lf 8634058123378647646346) (lf 109959216431132) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 6912794663) (lf 860264503768612872) (lf 6912794663) (lf 6912794663))) (node (node (lf 918813498284261508) (lf 3162451) (lf 7748515309948968140842) (lf 918813498284261508)) (node (lf 103915996995733) (lf 783705508053106704) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133264076883) (lf 981880384332185646) (lf 51133264076883) (lf 51133264076883)) (node (lf 1957999) (lf 891820491177246788) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237060) (lf 3375485) (lf 9003002003250161090620) (lf 83418980840616371656237060)) (node (lf 33539064504349) (lf 8321728536) (lf 33539064504349) (lf 33539064504349)) (node (lf 103972048137830297584173080) (lf 918834387595395126) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 112434676543674628493180980) (lf 7453286321284087955464) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1319055) (lf 131952334995484) (lf 9002984000946279481426) (lf 1319055)) (node (lf 98531217821735768226848834) (lf 113257751363608) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 778319) (lf 8043708267617806041160) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 7231970430594467725324) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 9002983966861419020308) (lf 11208351879)) (node (lf 131403384971431) (lf 10939760724) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793849541) (lf 123151745450012) (lf 121509793849541) (lf 121509793849541)) (node (lf 13282160193960349040712) (lf 1062954524547579912) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13892706443) (lf 3293529) (lf 8707836073776157229098) (lf 13892706443)) (node (lf 100617327796375) (lf 8043600150440423374864) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045637) (lf 7600923348458071916596) (lf 64327672045637) (lf 64327672045637)) (node (lf 16040714415) (lf 1044946177043005514) (lf 16040714415) (lf 16040714415))) (node (node (lf 963870385950048390) (lf 89619861569552) (lf 8707809066472044118084) (lf 963870385950048390)) (node (lf 105565801365684) (lf 927840484519739416) (lf 105565801365684) (lf 105565801365684)) (node (lf 121510733439179) (lf 900822188109135930) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577650871) (lf 8560181037701221892104) (lf 16577650871) (lf 16577650871))) (node (node (lf 4362346521) (lf 1008901984982138926) (lf 4362346521) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 131949449314328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445746397716005191840) (lf 1008916276016054344) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034753) (lf 8560181039900245147660) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 9518817189505810874372) (lf 3293449) (lf 9003074034455920082956) (lf 9518817189505810874372)) (node (lf 11745419399) (lf 864793393975787578) (lf 11745419399) (lf 11745419399)) (node (lf 128107668906181) (lf 981883680853491740) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925283) (lf 981897974504915022) (lf 1925283) (lf 1925283))) (node (node (lf 900799099506311300) (lf 3506497) (lf 108862791794726) (lf 900799099506311300)) (node (lf 102816619602099) (lf 837748699420622864) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717255) (lf 8855247898978539700270) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726059) (lf 945860935041040404) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3309923) (lf 127555295051826) (lf 3422724115)) (node (lf 1405189058732671028) (lf 918813494458548240) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 9076798002144061571270) (lf 981883680853753908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913395) (lf 1062964973599031378) (lf 7986913395) (lf 7986913395))) (node (node (lf 14698111123) (lf 107214597963800) (lf 8707809067571555745862) (lf 14698111123)) (node (lf 1597507) (lf 1008908577555300376) (lf 1597507) (lf 1597507)) (node (lf 68725718605909) (lf 900825486912454720) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 6567707499954620760076) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1089541) (lf 3473689) (lf 7231970434992514236436) (lf 1089541)) (node (lf 129205167055019) (lf 963877535526600768) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233316286277107722) (lf 900825483422728220) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443580645) (lf 131949717749844) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3195211) (lf 97867943788586) (lf 1155085)) (node (lf 7852171315) (lf 900799095143366672) (lf 7852171315) (lf 7852171315)) (node (lf 102157552558725185994768402) (lf 900815591039369262) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389533805) (lf 1098983323848310826) (lf 8389533805) (lf 8389533805))) (node (node (lf 1220629) (lf 3178869) (lf 127555966140476) (lf 1220629)) (node (lf 138001260109995) (lf 95660598853656) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332287332425) (lf 7527136373262611120182) (lf 53332287332425) (lf 53332287332425)) (node (lf 9224480056519836713138) (lf 7748299118475156291592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 270363) (lf 102265520603164) (lf 120960775323736) (lf 270363)) (node (lf 125907840344261) (lf 1008916274136809496) (lf 125907840344261) (lf 125907840344261)) (node (lf 105181121531399715726917660) (lf 105561438453824) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1056891) (lf 6936741460621285212172) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 120956211920916) (lf 13221666949)) (node (lf 1433647) (lf 1008919577168183374) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 981896874993221660) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 801715506838388744) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3293523) (lf 9002893906963499352106) (lf 1171471)) (node (lf 103366241173652) (lf 7527082309176361648144) (lf 103366241173652) (lf 103366241173652)) (node (lf 51132995625029) (lf 95665834098734) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584210991) (lf 1044942878508122180) (lf 7584210991) (lf 7584210991))) (node (node (lf 98966046916740) (lf 3473789) (lf 108864805060676) (lf 98966046916740)) (node (lf 68723570860061) (lf 900815587817930776) (lf 68723570860061) (lf 68723570860061)) (node (lf 123159866687688) (lf 981884782647132214) (lf 123159866687688) (lf 123159866687688)) (node (lf 16443654324) (lf 7231970428395444469768) (lf 16443654324) (lf 16443654324))) (node (node (lf 1564827) (lf 13087244316) (lf 9003074072938827055186) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 131948912214040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1827023) (lf 981894675970031688) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 8560136003903971360780) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 9003074038853966594068) (lf 13356032135)) (node (lf 1433745) (lf 117660831416406) (lf 1433745) (lf 1433745)) (node (lf 121509793849485) (lf 981902372551442460) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404873) (lf 882810539720867852) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600842263877932630150) (lf 3178845) (lf 8707908131370195288106) (lf 7600842263877932630150)) (node (lf 855784546461073558) (lf 7379535378184181071888) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762089264516544363790356) (lf 8855301945472603127860) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084186217) (lf 14094426194) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2214797333) (lf 878307490117713936) (lf 8707836088069808390212) (lf 2214797333)) (node (lf 12685099188) (lf 1080962874132037656) (lf 12685099188) (lf 12685099188)) (node (lf 121510733373595) (lf 981886979388637242) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121147497) (lf 8117477194329896861704) (lf 8121147497) (lf 8121147497))) (node (node (lf 6510092321) (lf 107214061666350) (lf 6510092321) (lf 6510092321)) (node (lf 57729259987013) (lf 819750793317302300) (lf 57729259987013) (lf 57729259987013)) (node (lf 942181) (lf 927853679062138956) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 115458116829196) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 7969741118750436147220) (lf 1335429)) (node (lf 127005875364007) (lf 107214866645050) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874296258756) (lf 98964368424988) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1876069) (lf 8855419053356566134862) (lf 1876069) (lf 1876069))) (node (node (lf 5033287691) (lf 3195205) (lf 111061815083046) (lf 5033287691)) (node (lf 133603213615283) (lf 927820693310210064) (lf 133603213615283) (lf 133603213615283)) (node (lf 999912930287337614) (lf 819750795330633774) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846250155) (lf 882796792805621798) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570453523) (lf 3260777) (lf 107764756545596) (lf 5570453523)) (node (lf 33539064487979) (lf 927820696129224720) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798001593970114710) (lf 98964368687156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332435) (lf 6272523563778688778248) (lf 8255332435) (lf 8255332435))) (node (node (lf 981886983751221386) (lf 117658683621400) (lf 115462277578826) (lf 981886983751221386)) (node (lf 680003) (lf 927847081589604376) (lf 680003) (lf 680003)) (node (lf 53332555767885) (lf 8043699256020504772672) (lf 53332555767885) (lf 53332555767885)) (node (lf 68727732019261) (lf 81373255860236) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 9002857866071852417044) (lf 4630585349)) (node (lf 1053937981793255562) (lf 1008913531800387648) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 113813212455051) (lf 105561169854492) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443547845) (lf 1008926171352268890) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 3342667) (lf 103365502009386) (lf 42333143965709)) (node (lf 64324987412501) (lf 1008885487810871312) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605361377491) (lf 927837186387722286) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507057873101) (lf 12819251250) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46731190542357) (lf 3342709) (lf 8707809062073997606972) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 109955994845208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 48933972287513) (lf 8265006136212335362102) (lf 48933972287513) (lf 48933972287513)) (node (lf 68727597867093) (lf 91268592222216) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 221199) (lf 113260637044764) (lf 127558113624156) (lf 221199)) (node (lf 1026932878649893058) (lf 112155823800344) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123160135155916) (lf 1008911877969543232) (lf 123160135155916) (lf 123160135155916)) (node (lf 1007727) (lf 7969759128750899150860) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 7969939277134040809492) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 117660831105108) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551710733) (lf 112158508154908) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 891817738707189768) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301739535) (lf 3408215) (lf 111062083518506) (lf 5301739535)) (node (lf 1098981675319574676) (lf 810727105817378832) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 46734814781461) (lf 819754093865517108) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194347) (lf 1098986074036666436) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691192343) (lf 3383707) (lf 118760409858116) (lf 3691192343)) (node (lf 4362575901) (lf 1080959575597105176) (lf 4362575901) (lf 4362575901)) (node (lf 15034163400) (lf 1080963974181027894) (lf 15034163400) (lf 15034163400)) (node (lf 2023543) (lf 107761266884616) (lf 2023543) (lf 2023543))) (node (node (lf 1564815) (lf 864786796906020910) (lf 9003074076237361938520) (lf 1564815)) (node (lf 127008023060679) (lf 117655797940248) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194929471084095537184) (lf 8265105225299742343240) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445859000902036996286) (lf 107761535320076) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13745036271621) (lf 3211577) (lf 7231970444888118886438) (lf 13745036271621)) (node (lf 16174669969) (lf 119859854671962) (lf 16174669969) (lf 16174669969)) (node (lf 130305886822541) (lf 119855089664028) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241481) (lf 9396019212) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035172900632860393480) (lf 3318163) (lf 8117414167024857743410) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 837748703850086416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 900818887158333492) (lf 47834326425623) (lf 47834326425623)) (node (lf 1657395039200723052) (lf 14496292952) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2214797321) (lf 107212048072720) (lf 9003002007648207601732) (lf 2214797321)) (node (lf 516151) (lf 900819985864507416) (lf 516151) (lf 516151)) (node (lf 138003407790235) (lf 102262903570490) (lf 138003407790235) (lf 138003407790235)) (node (lf 8121131097) (lf 127552476479496) (lf 8121131097) (lf 8121131097))) (node (node (lf 123158188531856) (lf 1080962877555081268) (lf 123158188531856) (lf 123158188531856)) (node (lf 57729259986953) (lf 95663149137948) (lf 57729259986953) (lf 57729259986953)) (node (lf 13060808272824844976194) (lf 1008918473160163404) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3187075) (lf 129751768203276) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3490065) (lf 93468420816916) (lf 1335431)) (node (lf 15637733513) (lf 102265521143866) (lf 15637733513) (lf 15637733513)) (node (lf 1044953874296258696) (lf 100063611633692) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 860261) (lf 117655797940308) (lf 860261) (lf 860261))) (node (node (lf 11476770955) (lf 3162439) (lf 127554489745446) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 1080943082922508304) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 7379562416274619760686) (lf 1728595) (lf 1728595)) (node (lf 68727060930667) (lf 860290894329774122) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013707411) (lf 3285391) (lf 8560172059089269456956) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 79172890951696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 981883683135504436) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846332147) (lf 76974940848136) (lf 16846332147) (lf 16846332147))) (node (node (lf 51131384569877) (lf 13087211544) (lf 129755928952906) (lf 51131384569877)) (node (lf 1728707) (lf 1008911876090232856) (lf 1728707) (lf 1728707)) (node (lf 53332555702301) (lf 918839885421969472) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329235005) (lf 8707529812508821061644) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 172037) (lf 3473695) (lf 8117450179329202356244) (lf 172037)) (node (lf 352269) (lf 107215269593152) (lf 352269) (lf 352269)) (node (lf 120410416439435) (lf 109956800512028) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986815079) (lf 1080987063925211232) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787531) (lf 3408207) (lf 8707709972986590625834) (lf 112709673787531)) (node (lf 7852171285) (lf 6641611572038928285712) (lf 7852171285) (lf 7852171285)) (node (lf 981902380672499858) (lf 1008901980485746734) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1080994218402152652) (lf 12819333180) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 8707836083671761879100) (lf 83417800140907063963435012)) (node (lf 35738222026805) (lf 117653515763736) (lf 35738222026805) (lf 35738222026805)) (node (lf 66526963769369) (lf 8855337975369133785142) (lf 66526963769369) (lf 66526963769369)) (node (lf 112434676557187077582389332) (lf 7453250292487068925960) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 778255) (lf 119857706909724) (lf 134155988795496) (lf 778255)) (node (lf 1026932878448541828) (lf 112158239719448) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15034196172) (lf 918844280784126024) (lf 15034196172) (lf 15034196172)) (node (lf 2105595) (lf 97865930522636) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 9002956945263654748180) (lf 9597689991)) (node (lf 11745419407) (lf 123158389325908) (lf 11745419407) (lf 11745419407)) (node (lf 59929625468941) (lf 1008919572671741980) (lf 59929625468941) (lf 59929625468941)) (node (lf 66527500755017) (lf 9127583752) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731956871) (lf 3539287) (lf 127554758180906) (lf 9731956871)) (node (lf 7986405415) (lf 7527091316375616405520) (lf 7986405415) (lf 7986405415)) (node (lf 51133264076821) (lf 7084387492795500675124) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040943823) (lf 1044943978019749958) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429642899) (lf 3506559) (lf 134153572876356) (lf 14429642899)) (node (lf 8389107765) (lf 837768490630152216) (lf 8389107765) (lf 8389107765)) (node (lf 51133398212635) (lf 8265006138411358617658) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577880279) (lf 9002893888271801679880) (lf 16577880279) (lf 16577880279))) (node (node (lf 2214830097) (lf 95668451049518) (lf 2214830097) (lf 2214830097)) (node (lf 127007486173319) (lf 119855089664024) (lf 127007486173319) (lf 127007486173319)) (node (lf 123709890961569) (lf 8855419050058031251528) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067553) (lf 8560172032700990390284) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740205143286557491204) (lf 3391803) (lf 7969840207837843128358) (lf 9740205143286557491204)) (node (lf 16174817425) (lf 131952335061104) (lf 16174817425) (lf 16174817425)) (node (lf 1062962225558880396) (lf 131949449314332) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315742795) (lf 1062954524816015372) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956877) (lf 3473761) (lf 7969876243231931924530) (lf 9731956877)) (node (lf 4362526745) (lf 8265006115321614434320) (lf 4362526745) (lf 4362526745)) (node (lf 119311441748167) (lf 900818889842688052) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175194349) (lf 15570821224) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946378259) (lf 89619862323216) (lf 111063962566726) (lf 1946378259)) (node (lf 1564855) (lf 981884780365135896) (lf 1564855) (lf 1564855)) (node (lf 9224371956933029609626) (lf 7527172407557188288576) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 8117513223126915891208) (lf 2056315) (lf 2056315))) (node (node (lf 160535408967684) (lf 878307492667850806) (lf 160535408967684) (lf 160535408967684)) (node (lf 57730333745161) (lf 95665833492508) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876163) (lf 8265105227498765598796) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 9002956940865608237068) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90119) (lf 3178761) (lf 9003001976861882023948) (lf 90119)) (node (lf 1324114368627269638) (lf 107214598504502) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 128107668906183) (lf 927840484519739420) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892515) (lf 1080976068808933452) (lf 1892515) (lf 1892515))) (node (node (lf 9731907717) (lf 3408193) (lf 7969876236634862157862) (lf 9731907717)) (node (lf 11289920815357227335731) (lf 783705503086870544) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 43435743043599) (lf 7379508373079091216430) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 9932627988) (lf 16040960235) (lf 16040960235))) (node (node (lf 10805715081) (lf 3195235) (lf 115460666966066) (lf 10805715081)) (node (lf 8120606745) (lf 8265042144118633463824) (lf 8120606745) (lf 8120606745)) (node (lf 135804116164807) (lf 918833288352202804) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248952553) (lf 16375513151) (lf 17248952553) (lf 17248952553))) (node (node (lf 3959644171) (lf 95668450738200) (lf 127556637229126) (lf 3959644171)) (node (lf 17248559293) (lf 864793387331960856) (lf 17248559293) (lf 17248559293)) (node (lf 68725987057755) (lf 8265042170506912530496) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 8707854069482969071624) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335443) (lf 3293461) (lf 6936777493816350752788) (lf 1335443)) (node (lf 7181033515) (lf 105564055699520) (lf 7181033515) (lf 7181033515)) (node (lf 99740291233317385855918146) (lf 1008908577555300380) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 958565) (lf 123153356161108) (lf 958565) (lf 958565))) (node (node (lf 13624369291) (lf 3342663) (lf 9002983976757023670310) (lf 13624369291)) (node (lf 1482805) (lf 819734300642738192) (lf 1482805) (lf 1482805)) (node (lf 63227623530515) (lf 8855301942174068244526) (lf 63227623530515) (lf 63227623530515)) (node (lf 7315742797) (lf 11409285162) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161240211) (lf 3482023) (lf 115461338054716) (lf 14161240211)) (node (lf 138001394393259) (lf 1008885489690476560) (lf 138001394393259) (lf 138001394393259)) (node (lf 66526426882121) (lf 1080962874937835572) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315731) (lf 7231790284410349322248) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736280076) (lf 98966985670684) (lf 127557442535506) (lf 85837127663781805736280076)) (node (lf 97926681079912863791333380) (lf 927851479636181016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68725718491165) (lf 1008911876090396736) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672121417788) (lf 7969741114352389636108) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 111060607123476) (lf 13221568645)) (node (lf 892989) (lf 1080976071694614604) (lf 892989) (lf 892989)) (node (lf 8634058124478159274122) (lf 109959484866588) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040927463) (lf 666607518017028104) (lf 16040927463) (lf 16040927463))) (node (node (lf 112159850864778) (lf 3195219) (lf 7969876238833885413418) (lf 112159850864778)) (node (lf 134702859460787) (lf 6715425569931664982032) (lf 134702859460787) (lf 134702859460787)) (node (lf 48933972369477) (lf 1008901982096457774) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211051) (lf 13153894463) (lf 7584211051) (lf 7584211051))) (node (node (lf 98966046916740) (lf 3391869) (lf 8707908141265799938108) (lf 98966046916740)) (node (lf 68723570860085) (lf 810743593928343576) (lf 68723570860085) (lf 68723570860085)) (node (lf 103972048137830297584074776) (lf 927841586850152502) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 112434676557187076642734132) (lf 97865662087176) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1564833) (lf 131954482479132) (lf 8560280157574954451026) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 117653516222488) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843423) (lf 927851482454802504) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 103363488743436) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355835527) (lf 3522863) (lf 8707854076080038838292) (lf 13355835527)) (node (lf 131403384971407) (lf 13087244372) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 131948912214044) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282196222757368004680) (lf 1098983321566609416) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11745222791) (lf 3359067) (lf 8560280135584721895466) (lf 11745222791)) (node (lf 135801968418983) (lf 8855256889685120040976) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995510293) (lf 864790090139303988) (lf 51132995510293) (lf 51132995510293)) (node (lf 8855513644349823500462) (lf 1062960575552520266) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13745439023113) (lf 810737552788455440) (lf 9002956971651933814852) (lf 13745439023113)) (node (lf 105565801365684) (lf 98961684070424) (lf 105565801365684) (lf 105565801365684)) (node (lf 138003542139091) (lf 900822188377571386) (lf 138003542139091) (lf 138003542139091)) (node (lf 1112522164304265398) (lf 8707754990291166740488) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6509830169) (lf 1080959579020197934) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 131949717749784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153045214564941984) (lf 1080973869785677896) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 8707754992490189996044) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 7231871355800711905300) (lf 1106053)) (node (lf 15503581351) (lf 878307492936286266) (lf 15503581351) (lf 15503581351)) (node (lf 119310502109321) (lf 1008905279020367900) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990851) (lf 1008919572671791182) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3522881) (lf 8117459196424061763622) (lf 1138699)) (node (lf 100617462112403) (lf 864770297587499024) (lf 100617462112403) (lf 100617462112403)) (node (lf 113813078204559) (lf 810743598491795502) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943819) (lf 1044940126843371540) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570207763) (lf 3342691) (lf 129754318340146) (lf 5570207763)) (node (lf 1405189058061565976) (lf 918813496874467344) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 8191327264458147414166) (lf 1008905279020630068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255348851) (lf 1062977068226936936) (lf 8255348851) (lf 8255348851))) (node (node (lf 12550627467) (lf 105564055535640) (lf 8707854103567829532742) (lf 12550627467)) (node (lf 565315) (lf 102262903357464) (lf 565315) (lf 565315)) (node (lf 51133398294557) (lf 7600977398250670227520) (lf 51133398294557) (lf 51133398294557)) (node (lf 1130536563082215610) (lf 6936642381429482881036) (lf 1130536563082215610) (lf 1130536563082215610)))) (node (node (node (lf 872488965) (lf 3375389) (lf 103364025614356) (lf 872488965)) (node (lf 129204361715851) (lf 981890282822516800) (lf 129204361715851) (lf 129204361715851)) (node (lf 99740291233317385788735498) (lf 918839882200645660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638241477) (lf 8322482260) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944059559947) (lf 3244363) (lf 9002812842170206535722) (lf 15944059559947)) (node (lf 4094074931) (lf 918813493921284112) (lf 4094074931) (lf 4094074931)) (node (lf 102158438002440724053245970) (lf 900815591307804718) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584194637) (lf 860290894866645042) (lf 7584194637) (lf 7584194637))) (node (node (lf 29139004465171) (lf 3195253) (lf 129754989428796) (lf 29139004465171)) (node (lf 138001260109979) (lf 98959536390168) (lf 138001260109979) (lf 138001260109979)) (node (lf 66526963769429) (lf 7600923349557583544374) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007157) (lf 7969660047360073564168) (lf 2007157) (lf 2007157))) (node (node (lf 270351) (lf 105564055535644) (lf 127557845188696) (lf 270351)) (node (lf 112713432342661) (lf 1080973869248479256) (lf 112713432342661) (lf 112713432342661)) (node (lf 105181121517887267174711324) (lf 963875881427320896) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1056887) (lf 7231889365801174908940) (lf 1056887) (lf 1056887)))) (node (node (node (lf 882786900221427845) (lf 3162407) (lf 127553281785876) (lf 882786900221427845)) (node (lf 61026049810471) (lf 1080977171206242382) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 1008918473160097820) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 860290892048072712) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973579) (lf 3342675) (lf 108863060230186) (lf 1140973579)) (node (lf 134153036538034) (lf 810727103401459728) (lf 134153036538034) (lf 134153036538034)) (node (lf 64327672045651) (lf 6863008549512073887796) (lf 64327672045651) (lf 64327672045651)) (node (lf 7449960527) (lf 1044942872669577284) (lf 7449960527) (lf 7449960527))) (node (node (lf 98966046916740) (lf 3506557) (lf 8707755023276515573828) (lf 98966046916740)) (node (lf 4362575925) (lf 918829986595848216) (lf 4362575925) (lf 4362575925)) (node (lf 15034163414) (lf 8855446061760190873654) (lf 15034163414) (lf 15034163414)) (node (lf 134706416615604) (lf 103363220307976) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1826971) (lf 810743601377476654) (lf 9003002018643323879512) (lf 1826971)) (node (lf 118211393167559) (lf 8053751832) (lf 118211393167559) (lf 118211393167559)) (node (lf 1843297) (lf 1008916274136907848) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 8707709956493916209164) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7305658333200028598407) (lf 3309875) (lf 6936741474914936373286) (lf 7305658333200028598407)) (node (lf 1974447) (lf 1008926174237950042) (lf 1974447) (lf 1974447)) (node (lf 130305886871693) (lf 1008923970718318620) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145191) (lf 909832137485139980) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187857) (lf 3244381) (lf 9003056036550084984874) (lf 1187857)) (node (lf 1107989974220161190) (lf 837748701165731856) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1761367) (lf 864790092555223092) (lf 1761367) (lf 1761367)) (node (lf 13577380161132323242088) (lf 14093639762) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1677893641) (lf 918823943845543952) (lf 9002983993249698086980) (lf 1677893641)) (node (lf 12886450356) (lf 98964099989528) (lf 12886450356) (lf 12886450356)) (node (lf 138003542139035) (lf 1008908577555513402) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658034805) (lf 115457848393736) (lf 8658034805) (lf 8658034805))) (node (node (lf 12953329809) (lf 837768497676632116) (lf 12953329809) (lf 12953329809)) (node (lf 40136939708425) (lf 900815587817930780) (lf 40136939708425) (lf 40136939708425)) (node (lf 876647) (lf 927853681478058060) (lf 876647) (lf 876647)) (node (lf 17248821441) (lf 118756651761676) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597573) (lf 3408145) (lf 9002758786880050085908) (lf 1597573)) (node (lf 8486322024707295297670) (lf 981886984287633466) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972888033719779464) (lf 864791188308672540) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315726437) (lf 1080977168320561230) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033517067) (lf 3260741) (lf 115459861659686) (lf 5033517067)) (node (lf 102816619585683) (lf 79170474541072) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071978770998050958) (lf 819750797746552878) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 15772246187) (lf 11140587558) (lf 15772246187) (lf 15772246187))) (node (node (lf 82814444134824463330082835) (lf 3309929) (lf 7748515319844572790844) (lf 82814444134824463330082835)) (node (lf 67624059232299) (lf 981863889644453904) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777753) (lf 963869284625989684) (lf 1777753) (lf 1777753)) (node (lf 8255332403) (lf 6936606350433440595976) (lf 8255332403) (lf 8255332403))) (node (node (lf 51129505521677) (lf 117660831105048) (lf 118760812511306) (lf 51129505521677)) (node (lf 1614019) (lf 105558753935384) (lf 1614019) (lf 1614019)) (node (lf 68725987057749) (lf 8265060184905422045248) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889558109) (lf 7748299120674179547148) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 107762072190996) (lf 1409392645)) (node (lf 1053944578863022218) (lf 1080969474624847936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129207314784459) (lf 105561438289948) (lf 129207314784459) (lf 129207314784459)) (node (lf 1099008067021611204) (lf 1008926171620704346) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 5167521805) (lf 3391821) (lf 7969840210036866383914) (lf 5167521805)) (node (lf 499765) (lf 1080943082922541072) (lf 499765) (lf 499765)) (node (lf 120410953375891) (lf 8265069182209072152622) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507057823949) (lf 11946156082) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46732801155093) (lf 3252619) (lf 9002956967253887303740) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 112155286536216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426865689) (lf 8855301946572114755638) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727597867061) (lf 6936741458422261956616) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 516123) (lf 10939432988) (lf 129757136912476) (lf 516123)) (node (lf 918844288368394372) (lf 963882476215304216) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15034196186) (lf 1080969471739166784) (lf 15034196186) (lf 15034196186)) (node (lf 974959) (lf 8560054939110678544396) (lf 974959) (lf 974959)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 8117513229723985657876) (lf 4764852231)) (node (lf 11745452199) (lf 119857706909780) (lf 11745452199) (lf 11745452199)) (node (lf 59929625468997) (lf 113255335444508) (lf 59929625468997) (lf 59929625468997)) (node (lf 15503777959) (lf 909832137216704520) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154239495) (lf 3424599) (lf 115460130095146) (lf 3154239495)) (node (lf 134153036538004) (lf 810727106085814288) (lf 134153036538004) (lf 134153036538004)) (node (lf 64327135158293) (lf 8264961099116549947444) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194343) (lf 13289119814) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838675991) (lf 3408255) (lf 120959433146436) (lf 5838675991)) (node (lf 8389140541) (lf 95665565057048) (lf 8389140541) (lf 8389140541)) (node (lf 1794139) (lf 100063880609846) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 7748515291257270468616) (lf 8121147479) (lf 8121147479))) (node (node (lf 8191210140627507527822) (lf 878307492130979886) (lf 9003056064037875679324) (lf 8191210140627507527822)) (node (lf 118210990497927) (lf 117656066375704) (lf 118210990497927) (lf 118210990497927)) (node (lf 12987084341976450695200) (lf 963880279473832008) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 7748515293456293724172) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133852274697) (lf 3277113) (lf 7305757421183091310630) (lf 40133852274697)) (node (lf 1581201) (lf 1080987066810892384) (lf 1581201) (lf 1581201)) (node (lf 130306960629901) (lf 1080987063388209180) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145161) (lf 945860934504169484) (lf 16175145161) (lf 16175145161))) (node (node (lf 1224996691971784716) (lf 3375457) (lf 8707709977384637136946) (lf 1224996691971784716)) (node (lf 4362526773) (lf 7379562399781945344016) (lf 4362526773) (lf 4362526773)) (node (lf 65426780905495) (lf 8043681235024925491252) (lf 65426780905495) (lf 65426780905495)) (node (lf 1657395039200723048) (lf 14967046232) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5972893705) (lf 981874338628845584) (lf 8707908145663846449220) (lf 5972893705)) (node (lf 516143) (lf 918834384642424856) (lf 516143) (lf 516143)) (node (lf 9224371956933029675210) (lf 1008908579434659898) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034793) (lf 129751499767816) (lf 8658034793) (lf 8658034793))) (node (node (lf 1368227) (lf 98966986260532) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 1008901980485435420) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892581) (lf 1080976068271833164) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 134149814779916) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3522833) (lf 7969759133148945661972) (lf 1597575)) (node (lf 1908873) (lf 900827140743299136) (lf 1908873) (lf 1908873)) (node (lf 1044953874296242312) (lf 864793387331960860) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7852630117) (lf 1008926169741606996) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3211591) (lf 129753513033766) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 79172890460176) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033618231379) (lf 7527136368864564609070) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722712141) (lf 882810541734133802) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161191059) (lf 3375473) (lf 8707746011679214305340) (lf 14161191059)) (node (lf 103916399648939) (lf 79173159387152) (lf 103916399648939) (lf 103916399648939)) (node (lf 48934106603545) (lf 8855446060660679245876) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443662547) (lf 8117197971152999383048) (lf 16443662547) (lf 16443662547))) (node (node (lf 51131384569869) (lf 10939760664) (lf 134153975529546) (lf 51131384569869)) (node (lf 1613893) (lf 1080969471201902616) (lf 1613893) (lf 1613893)) (node (lf 68725987057693) (lf 927847081992372288) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 9002677717688710758412) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 8560172037099036901396) (lf 4630683653)) (node (lf 892971) (lf 105564056027200) (lf 892971) (lf 892971)) (node (lf 129206509461643) (lf 981894675969933340) (lf 129206509461643) (lf 129206509461643)) (node (lf 7047274567) (lf 1080987064193646688) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787525) (lf 3457359) (lf 9002857878166480322602) (lf 112709673787525)) (node (lf 4094074901) (lf 6715398548333900709904) (lf 4094074901) (lf 4094074901)) (node (lf 1089988771729391762) (lf 1080959575597416494) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 131957302051020) (lf 12617244732) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 83418980840616371656237074) (lf 3473785) (lf 9002983988851651575868) (lf 83418980840616371656237074)) (node (lf 4362575931) (lf 123151744991256) (lf 4362575931) (lf 4362575931)) (node (lf 66526426767385) (lf 900819989085880374) (lf 66526426767385) (lf 66526426767385)) (node (lf 112434676557187077582389300) (lf 93467615510536) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 86441664369572614215221262) (lf 119859854393372) (lf 134156257230956) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 112158508154904) (lf 1630279) (lf 1630279)) (node (lf 794719) (lf 8265060189303468556360) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 7969795157547918180364) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 8117540251321749930004) (lf 10134560903)) (node (lf 16040452263) (lf 131952334995540) (lf 16040452263) (lf 16040452263)) (node (lf 12249124504285601153036) (lf 1080977167783411740) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 66528037642341) (lf 945860934235734024) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11745239183) (lf 3178841) (lf 129753781469226) (lf 11745239183)) (node (lf 30239992635415) (lf 7600878292670588829712) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610181) (lf 837768495059386420) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040943791) (lf 1062958376529264710) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159239) (lf 3539327) (lf 7969939303522319876164) (lf 12282159239)) (node (lf 68723570810909) (lf 864790088797028376) (lf 68723570810909) (lf 68723570810909)) (node (lf 67626072694859) (lf 864793391090106426) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880247) (lf 7453376393276635529224) (lf 16577880247) (lf 16577880247))) (node (node (lf 4362346525) (lf 107214061338670) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 1080987063388209176) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 141302345441441) (lf 981894677983346760) (lf 141302345441441) (lf 141302345441441)) (node (lf 8658067521) (lf 8707745985290935238668) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740205143287027277830) (lf 3473723) (lf 8117414160427787976742) (lf 9740205143287027277830)) (node (lf 131954281660560) (lf 131952335093872) (lf 131954281660560) (lf 131954281660560)) (node (lf 1062970472097464460) (lf 131949717749788) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315742763) (lf 1098983321835044876) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956873) (lf 3490145) (lf 8707746006181656166450) (lf 9731956873)) (node (lf 8120705079) (lf 864770301345923088) (lf 8120705079) (lf 8120705079)) (node (lf 135804250415315) (lf 918833285667848244) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175194345) (lf 15570108511) (lf 16175194345) (lf 16175194345))) (node (node (lf 1946378251) (lf 89619862355984) (lf 8707773038774536716358) (lf 1946378251)) (node (lf 1564847) (lf 1008906378532012056) (lf 1564847) (lf 1564847)) (node (lf 9224371956382669815962) (lf 7600959383852160712768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 9002956938666584981512) (lf 8389615707) (lf 8389615707))) (node (node (lf 1368103) (lf 107214598209590) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123534344) (lf 837768490630152220) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1876131) (lf 963882478497087564) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 8560262104693537964044) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p38877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe74260450d8b961432287c5cb0a1d0e2e1bc838a8bcb171c2f253018db247d22bfc5c90afd15ee2e4857a8af317242bc457d8b9215f22f1c5c70bc517862e385e08bcf171c2f352f787324bda963c39d258d4aee0fc92baa477172c91d525d83f64972921c37d24854bfe0269204a11718b43a5501791f620ae49e882a907720ec0df5015a02a405c85384e121154bf601f83a891b7240446d50a380ca075a809d01321454bee12c80a104694be64138932a41b18cc90652f780da195c1f352f581ce038c01543a9871e0ea2978c7eb0a62166409a92df250a4bc2842d0850992138c26f9038a10b421426b84d32075421682a84eb22bd12fe1ce84bea02b421484384eb2029421627184df201d404e97a901309d6421297ac4d709a6403a979c3550b324b4a978c1df068206040d252ef89ae4582976c4eb09ae458a975c19101b6075a974c7e30a5e166496f92e783c2240c0d28837912220da969c1ed25a54b960c48783093e15822ecc5bf0bb10eee02383baa5c714dc297851d17a54b8636b86d50c2524ee49e893aa5bf16fc0f085990ba94b7612b8232a5b721a444952d9a08645bc2659166a5af41a48ba84d5239112fe39584be9abf357c61a833f18514b562e5876107aa144a851d017214613548455137a06a44dc26a9120897f04a425f52d38b7e1fac2ea926723e14b461cd86970c254b3e0249236877b012c1de433586f60cd2966c11f09814b2e2e585c70a9d4b26152802b0456063c19b52c78b92172c25d52c58caa19443ea52c3899613547ac4d5f86920d546af4f81873a047c25f4f7da5863df42658f80a58713742688f7aa5830e7425f52bf8c7e0154333921b80fa245e48b880d91ea203242fd21b10bd4af60698254866f0dec19b52bb8d2e02a411b52b98c36199a95bc6e30dbe184a2f4c7ed0bd12c0658080b31871375629f8dd4a56b14ac29285291bc54ace5a180b3153d336e1fd861b07512d6e69c8b5b256633441848cdaa5670bf41808cee96b734e45b78b5b05fe2d7a958c7db0f494abe01d92ad8c420eaa44cc8f51131209e47a8826a5571c1c37f87d4a55318c43a54829910620a2953c6010c061e3a952c13b03494a8e29785d4892f171c0708496a5430de43f781f307154a7e3f785e6a53b1b341bb80d304a54a6e4a3894912410e0e3ee837103da0d5c1c152998d9a1ab437a52978b7e1f9c2eb52958fde4a52434c94110d14a562e381f30bd14a4e0708108a5234a448ad8625237d4a4630f862122b9130e09484c2a51f202444a528d806a0e9a945c39900ce03ac1f35289a2aa116c7f74e0d896e3832943c95510bd07560e381d50211068e2df85d703464a1647c8831929220c2941c7e70b7e1b2c24592818dee49fe90d88ba81971a3c37340c7818e0044065527d813e110a939d27b22b649cc8a8527ba4f6113c2268ff4a4f7467422d8feaa4f33d547bb844d1ed149de0da80f6a4eb060c2b1527388aa11347ea52238b9a03ac9115271813e1112937cf551eee116c78e526da4da456c22c8ff4a4db115c22e8fd4a4d73fc48db845b22ad49a634586bca4cf223447fc90111fd499602492110055498e3c18189063549861bd878b0daa1f5292fc5c906f61e343ea525d8e5604a4150525b8c3a07f292cc64500b60f2a92bc07b24ab2114404c9431011494e08e91dea4a3210c449891103fa0ea439c8666a49f1fd4449524d8f3213a43a2524b8086040c0625249864a075a48dc9371235491e08080c0a48b0b043cd8744a4871d940b182f0915722ac4a08892a483189401f84eb075548fe30785fb077b11cc1de523d89ae043c0a1523b8eca058c288523983c206fc2ea883912aa23da412c849123a20920a8c04b0771052e0a88013029548de04e80c0a46b171c2f4522f873648ba919d211028d48c68ce8487231148be34b80a9088548b61cb840d077548ae30986e70e3a1f52914c003243d489e04e8257046948960a38021242204140605211823604640eb484f8c82485c3339211109d488e3728496a4431734372849a876f0e5c1db51ed83f60b248f6521f8e260a2242bc5cd092d20164028856914b23d4452521d8f761bdc4a9921b92aa247a90cc941115522761cb83bc8feb1fd444e5217800248563208206a4272274908c941122148161cb9204919700840a74879900a21e23fec7fd1195483e31f83c8a41b11c41de49138cce1fe63fc89128e7b199c2f8873c90db1ff4436489f8ff2227a905c39707752146428894310d548263ed86f6a40f250c42852058c6a0ef2459c11d029d200640088b2a407250442752018c82199a8ffc11f029d47f607d91fb91fa206e493881a8d8705740b0802a8d7f1b0c2fc86bea3f3057c0ad802aa3ef034c07c51f58b9210c424b41bb837606d43c0831d0f4e47ce43d8955128947c61b883828ea7020c043802a81eb02cc07a474d8ea617ec3a64d39a3e234e418382fb16e534e68f88d3905f22e828f8c30505ee0c0c5c151ef83ee098c11845198a6214bc28c8bd4a3db047439082a0a3d72ef470185251bfd1f0e3e187c107320e6c24d51e983ee180c14c8216a3c70adc8f151e7856e0aa487951e59f760acc7e851e385760aa487c51e180ca01a40eb51db8096476a8efc049029d477626384d920ad0e961c784e107493c4e019803d00723c4a8edc4690779) (ReplayFast.packedGroup 6 0x4ebe2cf87dd0bad4eb60c093ab8f020c729d4c7ed0bcd4e9e3468232a74b18d490553a38fbe4e868f887a71262221a9cfc22506394e7603b80f8a66f07b499b5325a64a1bd29cdc6cd26e54e66059938ca72f012c1db53738fd24dca9cac1fd2727213444d539180ee14ec07d938fa3f617629c6c0d3044a03dc94e938ba50e20529c4d1f905e54e1e06c848aa70b304c694836f04ee09ac13c8ad5191e34940ee80b301a61b343ed93838d5a4ab29c0c59f26794dfe3c6857e82fb05f40d2533d83c202cc94b933d11fa06d440d80f6a6fb16f42be53358d964cd29bdc0d509160fd437b537981a64dd29bbc04901854dd68f8934101ed0a6e3c3818b05360ce29b9d349264e1bd29b8c83110754dbe3d3936d906e25429b5c2491f654da60c4878306394d9e7da824921c94d960d3883301ed4d8e14b82eca60f4c1c2eb5277a4ee069a9b0c63307694d7e9a091f0a6bb1f7c8f84d138b0216c468d8d1303061dfc2b081a509ae1e925b7c1db16dd4d6e3658488a6b3195c1f25357839604229aac1830b261dfc2b1535383e2179a99ec1e126794d462189222a68f1f6c9a39296a69f1e044af86cd044a4c8e48f928710f64c8c12941bb8f021e9c0dd8945250e094a9a6c4312697064c3c6857c8df30f3c24a46f38df21ec4379534983be4d129a3c8f911fa24c44929342a68b1fa48f853438f4e1ed437a5341903a223299fc7eb23e14cf694b933ba50a069a99cc8ff10c94cde3f591f124ce175a99ac0d509114cce0709300a663249437b532f8302069a996c09f01914cae13e8d24a6531b2c1e0848aa64f223c4955325a63a17621ffc3c107fd4c8e0da831ca643060c3bf849f0ac14c7e2eb931d91fe24a298dc81f01f14c6645d8814a62f169468953158da60952989c0f9103e1bda988c0fb1067206c419530f8ffa225a986c77f0ac14c2e94d87a6a6131754983c7a7260b24c447c52eba52e4b968fd80f8a5bb24c43d352d987ce1062964c0a10152215a8fec1eb016e47f42eb52bf80ba017c0eb47ff8ffe20f295ed1fd252d4abe0df890ca55b03dc37a881f903e24aa951c4030a254a7e36c8708a5330f3c28949278efe249a946c0d501f149d63ee926d8b3e1752935c1290e560a8a928c00f0036053a926c7a50c3e1e9a923c1fb259149163129250a44b0124912523980920302913c5bf24711cf630c873ca41f0fd495f41a383c2068a8fbd08525b1336e3f192a292bf1f6c94c495d8c3e49324adc62724892566936926a81eb077407a45c98b924baa4abc5c125c9255622d92ae929300d466d494783ee4b724a1c377257925062e3929e927b0e3c9564937871e4a32493c5c124e924061c8920e91eb010c92348eb83f2489a129c37704a510be1c9842e912307a48fb45d78b7e175a1e2c39107890f2e1c883ca84ab0ddc12a442b872610aa128c37704a10e9e1c783a6874b00fc1d243ab871e0eaa257c395095d0f1e1c883c687930e441e443cd87220f32255c395095512ce1ca84b2895b0e5425645638b82158a244c5c5091120864488820911f224444748679122219a40fc891103d06fe48081be906b240441a48b9920222e2460c9011181220e48088ea903b240440e400d91060032426c8831099203e441880e90e3220c43847ff91ea1ffa479c8f511e5239647a88e4902723d440948cd91ea2332492c927124922fe49388be90c7249c431485d924e217208bc93d022d235e49e88d6926325244a348e9929223a245bc949116d21f64a4887c90b7252442d490992aa2422401c9551005239e4aa88e691a7255446948bb92aa22ea43dc95510f5247648e893091e3247447848e3923a238a43bc91d10ed23be49b88ee915f24dc4574811926e2042470c94311c121d64a188749083250442047f392821fca462c94111891eee4ad87ba92a7257c3dd490f92ae1eea486c95d0f75242e4ac87ba9213254c3dd45f5921617d2483c9090be9241648385f4908324142fa483f921e17d241ec90d0be906fe41f81be907320f40df4821908206fa401c839037d045e4108116801b200c00647ff8ffe00323fdc7fb00191fde3fb800c8fe71fcc0065303809a227218dc37306350c761b9831c8ac317042b044f98b8613e227dc5c309f5122e2e2848a88530e4c214442d872610b2213c393084d12c61ca84b08bab16fc2ea45d18b7e17422e9c5bf0ba5477627091dca5f707e497d520d872e48321ddc397077517a62e385e8877b0e5c1de52d183f24b42966c39d25994a5e0f5929689871cac2615271873649c2920c38f2481498e1b99262a4fb0e6c93e52598722496291fc04b247d05461cb8150a45b18bc916426986fe09a224dc5cd093508c60fc8230846b07e411a423383f208ca8edc39b23b50ee61cb83b88aef17242bb43b5872e0ed2223c39b088d11061cd8440892b173424a44938b9a124a24cc5cd09310bbe1be82ee85e70df417942f586fa0bd225dc39d09750ce61bd833886670dec199433186f60cc210bc1f7042d08de0fc8236a3df02848f7429d83f60a72150c1fb054112f61ce84bc87cb0e641f245158b961452289c5cb0a2514462e5851085db0df417642f186fa0bc2152c1fb05490a7e0fd829e854707ec151423983f208e21f3c39907cd0f8e1cc83e287bf0e641ef43e187320f82221c39b088511161cd84448983)) (q (ReplayFast.packedGroup 6 0x2ee2a85ce9906f60df41bf8379113a003c009804d042e180c1528b5b0e920b4aa84c2fd0602366aa83c61d27834f0492d55058c4e0acc0fe550384361072a80d25500f953fe2e280d9037d53f654582ff151d53ee1188e9aa9f308cc74d54f7919a212aa7ac37d06fe53ce32b806d042d52be01e82b902de52baa78c6010032085a938c68b24e153be20283baa9db0234a75c019018553a642681fca9cf05dc03e43c58c7e0f12a72c56524e1538e27e94e180c60f92a6fc0970d0a10b2a6ec37b06f20daaa6dc77109c61d0aa6cc6350779535e424891d0e7d53561be837f06f2324e64983011695534e23a889ca9a31c7c3a454cf881a533631783b4a9970dec1be94c982521cac15254c7808e0ee2a62c62f081a0542a61c62f2983012c44e522d809a48b2a5fc301174552f623a83b89a6f36dc1808d36a977219c4a954b986f60dfca5854b786f60dfc9d352f982824be43a154b58e420a7aa59c34119bd2ffe6008bff06863052a58c09d046152be0a0882524b552b63198471076952ae1fa863f079701541e554a98c6a0eeaa53c03d0282529641281fca9470fb431f92b8a9431c24a4fc37f06f209faa4ec4fd1f01526e27e84072933192c1f254978eea2b52a4ac719022a12baa49c04523fd524631a948f881e0eeaa46c7432917247442454878822521aa44c7130e85521e31783baa90b1c7c96654838d9a1bd2a2ec52b28b952061b98781121151fe3f4937583d24dd2a3ec041007a406aa3dc4b90a291c963948724a8f31e043d354778fda4d4aa3ac7bf0a2551ce3ab85270ef551c63e09234a7fb071442b441b8cb64ff420d53c981b24f22982c5870efe1f740f093af06be4c12a07c1eb01aa503c2ec546f8066189c15d946d80fa51ae92a81fca8d3064c3c6857aa80b1f74a02546781b60374015546583021e0418d494183e62502a31c1f124694f760f593dca8c307ac2ec53ad86c208949d6545f8b3e069aa2ec1570eae13e2a2dc72f05a9516631483a8a6df0d349b75457a3f200ac14782f0a8ab1b2c37a5265813a07e4932544d8b26163c714533ba6761752a21c7790eea476295ac52b0a6e386a6eacdd517c22eb42938bd29bab4ad46ea8e308a5b510c5e7852d17611486a26853b0a41514e35687aaa8a3058c28a544f8efe4c1aa26d44d1bae14f45d5544d8a4614945d845218a7214845ea544b8a7a47aaa24c1270246075a59ec523167916162cd859d0b0a31d2a23c6af17cd511629d85311ba1510e29c852f175151060228148a87f166c2ce859518d54ac63bf858d25614fa607486d927d150f62cb853125a550ee1058268a8730bf45f04d29846a1b74694533f83da221499f54378dca03ac24c5369867e08949b454358cf20882a19c04d029950c618e91f1285f21f4443542d813a50ae346823490bb07b499f4859844a0cfc125885910ba4a1c44582530f6247c2a14c7210e9d4a960c1858f25494a763c1929ca7af07743ed80b527ad4f4648493d0a4ef077440e883524ed509e06a81dd284b4ebca11d1fb01ed4f663f381eb27b14f4e9e980f6a843010c0605311a6220682a0fc0530411507634a8236a83704cc0ed81a4a8331dfc3d35417a7e60692a0ad41518f2169c70154158b3e166c6295413808a0232a08c15b05d9503e24488bf11f950360da831aa817047414e540982c6144aa03c597268d50162ea9305a60a1e920ddc22503754c1e3ee9306a7e30e741cd8578a53b089494e93f10639500e112929c887310e40c8857ca7f310c49fc54018e7604ec83453ff8fb6077435680b32559230e41088c2a7fb01c407c53fba63203e29fcc7bd0f824fde2be81cb10ad4fd69b681a6a7e720d444053f190fa21829b7c1810f024dbc0d353478d5a4d1a9f7c1cb0af94eee3fc890482fb122c244863f277610b2097c12f02f94fb63fc8894a7d7012c90653c786f64f1a818d13f206213ac88c5385a60a1752995c047076d4c5e1aa93e09a531a5c42b4d258ca60f92690c3d30929346e41881a69a270474682c045029933be9438250982717e45b7c6090e9d2b566098d2916de34146948ad5270a0d84358912f191f09ec35f4b6f96de304c9c28361262d2dbe6098b6f0b02304c56a932b275e34842d88d1b0efe0d846898cef04e209f464793eb1a49344e9ae87df111a221c44188351262344a9f5c6ad0fb64c2e985895ea6572b5447e8903124a223c9ae8cef04e2323c4af932a91f7235c47d53b3a76612229f4c3d309312b5656a8d289a1307041c54ad595aa304c05993851a120d846778fc7018e4fa413c8d24a7d34e1456a80b306c23f1c6848cef27021ab4690912f0fde07cc9f3c4770bcd4f968fd93b0a7c723a447c53e1a3e2069c9efc83511194f7606a80f69a132b540ee935d111a20d440e8359276203dc93b8c8f01aa169c2c98d091a0a4d4468d5317a62e44aa9edd39307514f6636580d525594f5e35593b4a75706041a693aaa7ab1c7c7c053d3903620e245ec8e911794f4648f86f4a7871b3406988f711fa4a1c40d8925253a4f0c07b53cf8fbe0d0c9ba53cd8eba1f529e5c42327931b4c24453c78f0e0cd4392c7250fa94f163698252a787090c37a53c18cce4efe3fc8844a77b1c4c42053bb900220f29dcc78b066d4ede3e38510a76b034c36692aca6bb0d649ae53b3a63203da9d8c0d301ed) (q (ReplayFast.packedGroup 6 0x13ac7768ea58e223a663b987428cff39cc33f94b91d4919fe020925b29963bb44258899071e1a7c320837b06fa043c26a83ab1292112433f82a50026008406181031cb519fe38587210cfd3a0e1bd837d054e0b0c14f87211e1119fe1c78843109623144208899096219fc34283ab0aae3c44774844924e139961bd837f0d1a08e2480c84d24b51f2e2ac842c8d3f3a6434f804100661f2ca8a469f9d323a0c73289011dfa187434f84491e063ad47528ee5047a0a9c739925b08ea08644258ec91cb622641fd83a69ccb3a6411f8e831d49240674c8e83120239cc11e8ea49203240474c8e830d3e11d4781823f1d491f2e34f8e991dce544c23a84690f963992773ce991d0608f4a854ea18ef2199a480ce990432240272ad39324b52406a7d8ec91d323bf430e869f089253d472a83a71cb6226c4268e991d0653ec77e861d29ea4ecc92d8ea1120208fc77355139d32086472254fb9d3208640198e5a9dfb544c77e54a18fa61f14a5054f98c7e1992a78c71f25813c3e0bb946e9d9b07f49c983a68d3f3a6410d869e9d4734ac1808d8a9d370aec0fe4e5587da0fec72a4e858c021b02741c37b06fa0dfc737c23329e208c2728c80d1d591a7e751869f0c3a18a4766469f9dfa3a64751869f120239bc728838f008207f4425884511321fe4741894909d63a1245fc8bf11b13a16a7a837d06fe3a6c31c863f042e3a14770c00f1d8b006c0a44e9b87f61dcc95c4e838d3e240402081fd108a1fe41be837f2a363a6c03082170bee180474186e90d793a6e39794f51caa3a6c3514e519d323a8c7288f0f03f9394674c94f51d463b1431f88450ff23944741c7730cc5394642287f91d3253d47518ec50c7e0df41bf86e90ee6199c1fa8e5100c23b7c10b4e6f9d323a8ca7a8e6f1d323a8c754869f12023b8448c884d03fa010401e8ed51d0652dc16594d59d3e08ec75d4ee19d323a8ca7a8ee11d8a18fc3328e991d461a7c76a86e9290552d608a87f2a90718c43a486090d713c3e01995149dc33a64751869f29ea3c3c76d8ee09e1f18fc78786649dbf17dc76f4f0f9d323a8c34f89010d4618fc02081fd1096203442187f50d363c3c10c8e5aa7b70dec1be9245823a0a92787c7e100aa3ab403d83c90d963c3418494d49e1b520c42f89429dbf180435c4edb8c621d2476bc6090d813ae638f8eb38c621d22758c91d0e853abe2b284ba8d47010435181fc9d5b015403e4ea986fa0de45ad4e9b8ee6399a730c77315a9395e01e816f28d92dbe5b786b892030a9c1548ee506f60de4a5b8e9b04760d9c757469f92020aec48094f50d3e3b14766863f043239441fa803303fa21143fc87730ccd392e9df86628d3f240434f8ed71cc201040fe87730d4721143fc94a28d3f240477e838f29ea1a7c7598edf0082532c76d871109a607f4421884b1092226448e8949127a1d14a8d86a310811a7e1f68e4b29961a7c786804109a61cc69ed81fc8d3f01041f6863f071e07f4922884b108a22643fc83a9074e528c33287310d3e2102480d4f506f60df472b8efd1d523c3c1538e4b1d5a006c03082a50e423b547708e671e2200d448081fc9d5b3c3c1538e4b1d5a0dec1be837f042e180c152811d29960a9ca7a94b51d623b6c75c8e84a96b3c347488eb98082496c26a93da9d630df41bf82170c020a9c020925b1202545a725d4f51d623acc75c80411c96496a787c37b06fe3b9475c8f0f0c0208fca7c4e4b920208647254f0f86f60df41bf8217003208fca7d4ee586f60df41bf829f053a180c00d82169dbb0dec1be8ed5296a3ac2756c37b06fa3b547698eb1048e1c8414f82c71d753aa6a7a8e6f9cde3b141fa95149cdf53d41f683fb2a31395e72b8ecd1cc33c3c10c8e6129ea3b741f780411cde3b9422689371136213415481fc8473027411c4e6f9d5a08fc7544e579cde395aa8ac2191ca1395e72b8e658432399272bd51f2a2a086472b55159d5a0864a8a551f88421f2aa8dd4f506fa0dfc31c863f042e018472a47cb8f960dec3e9837d06fe545c3008699042e0064118551984323952a8bc37b06fe08fc119950b84323922737ce6f1daf53d476b4901806a0fd44258899126e116c22689009cdf3b249d983f51cde24da9d9c0330c7e0fd402a837f06f2226c44a880f0ff201ec33280ef0dd209fa737c03306f60de47378f0308b61134480925b054e0abc11f83651d39240631f83f500aa210c42588450fea20343fc890100fa01ec33281e301aa1bac9d94ee786f60de492d82a7055e0d947614e6f9cde3ab4773844f297239f2756c37b06fe3aae34b80a9047139be22d844d1d5602740548e6e9d570dec1bf82309d473a64a7a837b06fa0dfca8585f70c2a17e42fd862f0c6a18cc10b80510032006c03082392a2e546c7518f11047e3ab2751c37b06fa0a941bf82391d463a6c11f8eb89d473b5c77e83910e260fa41bd837f047218fca8f87f5108254644808eab090619f42218ea2aa3f210ca8ec0330566496aa8cc63f07225462a8dce992a160dfc1be85f7042e003c1db548ba9162572a8cc7f510822404342867f0906110c77355179cca545611f8e48a7774eec333544ba77e19928f5c67f10812ede8f58dfd28962edaa89c21b1d314f0630e82b927815446342842aaa1f2ef4a84d5091a895436009889ca3d713bc8f585230a56) (ReplayFast.packedGroup 6 0x54c62ac95310f955686009920aab3f546c452884aab3b187415c94af0012395aacdd44b03f9551e01e9546ab330fa4905559789ae1d0aacad3bf03f9246e00d82a0828300f40a046b392361aca398c04107ee1cc2403d203100d564e0208730ab23027411a558f8d1a23aaa92c4cd08965492a36c03300a651b2a5ec633009652f2ac6c04b24154af60f592bca3d7185c8f54e399c7231faac5c27b0d75562601080110291561e26d8e2eab0b167c70f4837906e254aac1c7391c59560638887429c7338e42c48e3eaaff18c4a14557d822a0a2aabdc3fb126d55e615d8ad4aaef31a40598b1caaeb190433255738d1a08da254c7f309522102ab8ce211c4e162463448c391861222405c0d503d64e3c07c4197832e03cc40580ba9227244c497556f8aba156c957556d8ab23882ab5c11d054555a634686baaacf4c7437a55658ab23ad2405c80b00f50f2602d86450791534e025863329a54ad629e92b480af015c3f955638cfa11442ac84269d0b17dc742556188ea4bfaaafc4712abb18cc981555b889e0eaaaacc603054120a6414889aaaaf02a434b844689eb1c8415144f389ea13cc2438485255d555600c80c086cb0c7c1b2555388b20eaaaa8c2f105e60a44aa7c2130c254f1606c93c4aa9b114c0cd8c4a9023150c470889490172044405554b8fce4a5caa4d31d0ded4cc6998888aa58f1c7c96344c3873a130aaa3c2c303f955163458440aa87018c1f055418fba1eaaa9fcc6b0b0e318aa9ec78d03260cda9d0c7df0efe4e829acc06d26b154ee9f68664aa735124960535783824d5aa6dc61929b554de41388cd028214ac257553580b6081a3e5c09308a61f2aa99c23d1e8554c62f984b0aa5f1a34a93552d8c960f8aa95c31f257521be466886e88ab11541f155298f9a1c22a93c31f046d54962ac8df2aa471a343604f1b84ae50aa1d9c68b08850ec634b8444805b012c023804d0c6a18cc1d983b10c5e00b478d952309ae3fdaa91cf1b09ae544aa90c5dd0b79115624184549e434764124900a81230e5408980910fe53c7e12b8234805b3c840168f1b9f2a3a96124905092030acc8144455812619f422a402d8bf200b400895171d4a1c44087951f120212c42ab84451e3615642dd8f1e92030b0c48088ceaa3f09247bb551b8c7e0fd402a83c89d4b0af40878ea51266209ca8d4ea58c2a3a92a8dc16f02815466320941eaa2f544c7fb55158c7e0fd43335513849246fa8d0d2070fed115622a842a9e4317dc016800f209e3c848de91a129d347441248ffea34317e430a85f7005a54547c49009058653a4388810f005a004400784af096213bc2ab83e5088a46448d080550126544aa8ac2491fe553a6a7488ceaa271c440878395001a233ca85482990520502a85c4af09de1542790d50b07ca13bc79082491f12544c8ec4f21a0163c84a89c171021e1c4425788cf10520b0c0a0550baa163f941249190aa17544c1f9950aaa272ea40b8950b9f12092479054fb88b60e9aa28c76528a153b61ef83e700c6107aa72c03900663c62a6ac2c92851532e9038844a94b1c7ca05c56525994f8631493db808207f29e7c6270e2607f4144939590d2210a722ce45108607f42f685eb051221441024e45a40621a47224239a9ba08e2776d35d1006221276ec62d29a13b560ef93e09da718a402093949d7b52940a14eb5822a1c64258423984723af2667d4ff121908e611c8cce9d270b6c1874e9182e201f2667c2cd199d3a3e318846f1d031a2c3604ccf9d6a1a7c1bd837d06f20abc16d8cce9cff11b4a724e7990e220fa668c4571279333e667833f19a139de0248e6d823e0522734c5f91ccb18243a44e5f83d24f3a402c8051135391610285f1051119fe496873e84730a0411c86290c4e188c7368edd1daa3b4c1638e6529a908e6a65837b06fa19fc11c8ec90082397c73c8e771cd2043c26a8e811cfe1c8415282b90026006c0fe884b104e22640a083a902de0fa40468e449d033b2411c867f1cbe39e473494cb1cee1354087804105861c440fe884b1092209c48e93da9cf33a04a658e7909aa3bb273cc041057239e2746c04329d93a26009802101853a067478e891d023a7c1238e909d13532c1bd837d1d121c84163829e9d133a340208e930576134c73cc1fd109622641d58e678892031a72fc2391d121a7c0778ec9008219fca6582b903fa212c4248827101a247475d8e792816399c26a81031cbd399e34f804101de0ae40fe884b101a3aec44c83ab0892040c1bd837d1cce1c8415294f580260084064540ba99613ac0818e5f021e1c449edc1410e860df41bc8ee986020c246984e798d3e010407782b903fa212c4068ebb1cf2087c7224ebb80a605bc03c4e9f86fe0de4381827e84730dec1be93db281618241628ee91cda3aec11c823b1d3d3ba61be837b28160a9c0208ee9276753a449a4ee980820df41bd940b058a0a9c9ed85fb0c121c2c8f694cb1dd239dc73f8e6b09a6256c0fe8e7d109622641d584490d8149c617f830916913b5e2fd8ed684730dec1bf82389e231a7c784c1ff04413bf677684d31e113ba608e8ee49dcf014c03e4ee58092052233fd4cb06f60df476480410cfe47b49ed940b0e160a9c92d8849123a3bb478484d31d3119fe33f8e889d0707fc03882208cff3b2402094cb1d06496c424891d0cfe)))) (q (q (ReplayFast.packedGroup 6 0x517ab6dc69104655a4605c9690adb31ab43578d06adaf103c23c56d5826a4ba2b69c9912da30c044fe569da9da105280bc8c11119174e2cc81350a62078c03b85d3202e23e40d9969cad9f1f6439a96c4ad9b180c30486e6ad970c0c56a5539866654e419a56c985ea072419c566b879e1432994c6870d7522fe06c966b117e4ca2b63c1f703f60bbab62d4810f020d34b61c9450f495b062e193210efe5afe474890ea82f51941a68181282d5af63238678ab7b1b84ade56bb852a0cd280bc599026a174c80b8178a0b7416c2639040ad73005c01280c8ad6f064c1b556b584160a4417756b38a2214340b083e2ad630e741cc850cad5f07ec1ce872b0c255ab614882f0ad571cd43d256a981da075ab38c5132ce21432b53c0a104695a966f58dd30e7233f2b51ce090e72341ab50d1af22aa0fb48c153cb9b7e14fc70148bd917a4f2ab4fc137026a2faab4ec8312a195a6e3bf81830f4a4db69b681a4ad2f5a5c66096998e762b52b4bc7370e6a322241dc87d10755a5643d93acad270c7c119569186b61f6439b968f8d62169c0d4936d0f555a3640e8880ad171f8c2ec56898042006c0765687851a490ab42d0dd07f6430ab41c16305e955060ed87d90b3e14f49c2d3852a815a06b41968118215a0e09981351a215a0609b8c66a5cf4b9c2eb567fa50a1752b3ec363054a0b4ab3dcff30ee63fdab3ccf1d1fe60fec7ea5677ac3654d2b3ac7dd0b2e1752b39c49f09f1355618482fd1aa959c60ae84c0a19f433c1f690c2ab9f573c8ae566b8a7e055cb35566f83920bd23fbc8090fed4cbe0f08349265d59b62be8577031a4b02b35c3c12cd31d5c27d56678fce17622e8c7e70ba1599697b8418837306e4245546ba8d601e2b31c63f2a0d598602083aaac9359247bb565f85a60a4c1b5565da4220592b2dc32b03ad596609281d6acaf038404d809f0b9a588424a47918f222422b2ac6450799594e0c9818b0981594648892032a69593e0b182f2ac9b006c046564b9eee46ec1fa9188a323027479f4f899f1245dc1f79190ac93456c1f79188aa6b1914a9a56478386144ab22c1c32469590e86190cf07de3cfab20c3f3230d587e092961eac7f23a4443563d83064fd4a0c5091a1120fbc848563bac4615f2b1cc31f05a506ae09d81a9835206b40d548378b7e20dca2f56378afe16dab1acba51afa0c246e14ac7863e0daa545d635158e2a2417d8a8a958f0c041838ac6ac6b2ba456a82f9153d3366b198ad519b20c045b65633ac660c1c17d8b80ac67355417c8be4ac632e7c1838db6ac5f149c2998bc6ac5b11cc1db562b81360302b14c0470119589e0c98338ac4b4a3c04055e7abce085aac1c7372b05588e0c9836cac4301ac28283e4ac3f0c84151452da88a14b2b0ec7e303ce14f42ec5555801e5552b07c0492c1d586e42a88a524b1580e04d80c891530044b0143ff87820ffc27d88d3115158661928236ac2f0f0427d5615823a0a82b09c3f507f6453ab08c77323a9583e0a3960d80420302b05c20b05e5102e20580632a5958269478936ac0f11b493e46ef924a1bba132c2650dcd581604e80c4ac0700640465601866e063c06455ff80860312afec06307c554eea9d83a6abf7043490f55e7803208d2a9cc0a504694b1e9639538a723078c9c855e38eba578a74cc6191d311cc630d8730a79f0acc9e7544f8b0e513a786c6cd1e191a8e30d86a29caf0ae472b54538fb6514aa2fc1e128bd4d3e1a5934ea6f307a49bc54018b4a5002aebc4df2bcd572632395d6ab8f5724ae34e31a5c638c2adcc1eb2b7157e60819420ab4f00f4ad355f78c621aeaaadc03b2ab5554e01d9552a9ff0ddca7f544d8b125132a22c53d28894f2e06c93caabeb07a49d8538186c24e02990c58f2641336e2df8cdaabe318a4af855d182be5742af9c3552691539602094e4a8f71d74a3d5465869a51929aec1df26b94ebe0f093ae92ab0e3c4aa4949871e2522af8c041074d57be31f8641211957b6af695ef143a0d044e555ef86860d644d655ed941a28fc1a689aeaaf7186cabd55eb809611a499655e987f213841d455e78c4a0fe41d455e58aca1112af1c6110c1e1b0c01583d70a25578621a80e50929577e0228635080a482a9edc61b27b550263b29408abbb191c32487d49d270aa474955db8c5e0542aecc06b07c1575e343862b0c25575632783e2aba7019c0eb55d184220bca7a9cf532ba257241fa9158aba3571c7aa4f53aba2571c7a955d1ab924532ae7d18b07da46f2ae6d51f1e39572e0868ebc9203240415882c3222124064809052ab930fec1f79186ab8f3dd41f68f60932f1c9415145cd8b9a03840eb4995932a265c30955c583be07a40f28a84ab8707b40f28be0ab835704ae18ce702662e5aae1c13b026a2d7aae0cb33180204dc6184e318a322f8428c851f1c614dee36580d5111a222c40e88c1124a4dec07c55bfa09a0b0c8dc55bd8dba184aaddc5b108624fe42f381c1038a15f43e48856ab73034ca119296a62f07843f59316ab6f1ab43ed86f4ab6b0354365848aab671c843a4456d814e15b422255b1813a08daad7c6cb2a9554360f081a4a8730bfca1c52cb897a17eca864ef7a5963bdaad6c10f294d3af601e8ebcab570b2c0a5553faa7e3192ad4c6312ad1569e15c81fcab4b18c495486090d75568e04e82570461) (q (ReplayFast.packedGroup 6 0x230443241458c521354ad6413f828a000c09f575da06e0fb48224e339c6638fc2c98c76abd300c4af44ebb80623aea132c69104c95c9e3f197269557078c55556ad8ebe5ab2b5ac75f2d694e1e3699386abaf00d4aeb56eb8066496ab27c7652c9d51ee0ae947aaadf1704ab744a9872a12a2279c5c509e5230e2e288c2832f00bc0cb5537821e54da95ac7e30ba938c671892b52eba389a95ad2b52dd55e7e9b5979f047a3fd2996c46d26593ebe124823f1f5d5ef612397bcaf0b5e1480457bd849208fc7d657bbaf7645341f89158af770fdc1f59186af73455422c8feeabab018caea57b79fde08f486c57b58c8e1b9abd9c3cf28115ec68fb908509c2131c82e57af9f9a08f485d57ada57611ea906c04724195eae31983baaf53193c24695fcaf4f112c7f557a58b22167470f57a3847a42d2766c62900823b32bd0c4d71fad41ae8e584d520d502ee0cd8143001602eabcdc09f08de03229b3d3672f355e7e9b590deaacf07c494945d18fce559c2e8531f8fce4c7c37a42658ca209929b5c23f26d55e7630e83f500aa495a78ac2491e295e6e872823d20015e660a482d2af2f037c0845795a68a4c9cba65511812e5442bc9c4cb09ba472282bc4e309b6132482b57919f9208f485b578f80b61ffabb3c2d72ece0b3abc6c61d23b13dfe30e86230c5245da799cf7f1e4e3cb42698f329eff5e3427584d51efd5e367ae84d71ead5e2e3898744af131c443a24d2f868234baba7d74f1b855a16b428f3eaf0f3d3c89683fb22293c5611f8f1496f30bfc5bc5785847a43b2a99d5331e455e0e0299256a6cf08fc9b3578180a65dfe31192578066495c0fe40cb891a032abbed0cb0476447ab12c937006a5892bbdc23b227947368e6916d22f613248b251cdaef6131c26f91ccaef7475426991c2aee71c4439f57378e565cdaba4c62303f955ee30e8e569cab3d448a3911f006a3954abd4dbd80aa014c8464ba59b7a2e9429b8dc296ff5dcc61683491ab1146e28d8b7eac5f5d24b17577986122ee2998c7e926624d22bbbd643047e5922bbac5891be55dce1aa833f184134be0c08ed4983b0c046974b3196623072992c7e726495c0e0c096d4ac5f58bcb81577184923f32bb7d6d304923f1ab69cff5225e090486f5445a89212f2598c309166150e600a802301914c9635793249baf08949e24d51acce1984aa44bd58cc21bda5d5c1f102112dfe5d58bd51ba2147c6eb4a07a87235441848b7e931b26345034be1a0ae134c81e4bad83061624a86452d8a5a51145d68bcb0a662f825bbc2ff06122dda4c6c98d06125b4abb6c5d12ed74c74379576983ca05e26a7cd4f05fa2f7abb3c11d02915d961128250aec751142968b9caec31f9c992498b86120bfc4c5526783da1fac2ec926710b95d7e23b8108aebb38742928bceaeb71904a8357598fd21bc4babd32726894b8e95a92e32dd75bac5e55755817a02fc8fc5551ad8e5542aa7d6c702c6593cb56954eaea7070c0e88108aea3137c398574f8a7a2e92ba6c7e90de95d2e1cc8397082d5d26b1781e503be2cfa9b6c78103024db2ba3c77f0306164c2b056598f92062cb2c8338a6db4db43d34c1d983a0bf45a14d51a8723542ba2c18d26f9281e503899c9aaf2fa417e8d56a80b1cd4297859728095d0e02d8208a4db1f6429e926c87ff01dc330875702ae0ffab6fd6df27555d0696a8612ae7f0f3c28a4345868a0d1c61b57278fca5c9ab9ec2bf20a52aae0f281db15555cee8d98773235d5ce60a482ccaddb07b42ec50a392621e823e8c7d30fa25bb48518216ae635cc45c8573782521302b9ad7352e6e2bfc1838a8eae6f0c0c1828a9eae6b2b54564830915115ba68ae918b07de3de2b2ac28d2dd20cd2b23d647246953f602d965495d3010c0464adb95d253f4184830115b52ba657f8a9f05fa2ba2b99c3db00dd511629694450a7e14dc6e754eb801e53aab98c30719c15cbe0e182f2ae1f5c3c7b8557d8e2655f2b96c3592c795cae1f694f896632ccc17f8b30931b5b4c17f898cae5300e47cc57278fb236d2503ca3d05fa281ab2cc7d30fa20484b2c5725808200f481d57238c0e1834373572189fa1062b8fc64f07cd5c761e7854e9aab038424a40dd81ba01ba5c0cb8105fe2e7a69bcd551a6d5c6e3118e56addb01a4b7657199ee2460c1fa91aeae2f36246f38309175d58be0f681e103ce2cca6e5d5d128ad2f5629b852b1b952eae5d48bab0a3a2ec228dc51b0a5214fc29a8e1c8a3758bc5e7851b17a95c567b8915507de460ab89c5890b323732b88cf7122aa0fec8d7570f82de412ab86d4090a415af631796bcac6358c4676570b8c9e0f7ab84c01d0032003c10891f900dd5c1e8239051089a40dab82cbad0612378a9e5c3091b8d37569e58bb88a4314846ea433d867a0d441a98c2aae072e740ed8c32ae030c241828b60adff0c1469f56ed8fa61f243e887c12dd95bf63478442adf7026c04c81d6adf3012c06052498fa61f44b6d96a724915bde007801101d95bd6092832105395bce03383e283731d5c1e081b909f55bc63488234addf02940eb56eda58a085ab75c523178d5ba60e482f0adcf003c00c80c8a88b511471385351bc55b9602496e3819200840a456e183f207ec517962714195b7e8f99478adbb00641f1567f8b12060c9134c838602320aa2fc59f2cfe) (ReplayFast.packedGroup 6 0x5a0ac68c5652e6d633e3c58338b19b190475058cb82ee3ab2a73c05329cd632632b9243042d631e349856b0889631605486970469630e39184c0b183180c2fd8678af8315acbe058bf8c6a1d42728ce51109562f638f90f98aca1302813c2b305820b0c813502ba0560ac415f90f8a05740d4157902ab1774514275911a81f707a41aa80b301f54d261a09348b17306041a681a6ac7b164cb1e4eab846203947554bff87d20ed21a2cbff067a0d1460f58b788e64c0ac5ac4e52aa54f362e593ccb1671c9415252f98e22043c97c58b186420a92b2bc1f1013e125c3e087d30dc2595ca3158af9a6e2f92c0bc045302d62b620294a886eb0dd40aa8820b157072419a58a98fbe060c2c98ed4a7f707a406a93fb2b694f8e2eb93e30ac52ceec54826b16a209dc54b8b3b016607749d8881d1252257c5e856bb8f0e5aeabb5d76b252d62a613c8bccaddf08c405096eeb14f14ec2ec55498d9a1f9caa497eeb14b1f9c9e197eea73307749cc58a38ace12eac4ac6e129c1600ec4a8ff6ad47600cb4c96a2b1435cdca28589f881e4caac4ec2192c9d626e16292430aa16266c4c96cb17796266182830916c5625e3b28550b01b0454c065395822a4e54c065895a2ba116c8df5893a2b2116c8dd58918d161112b2ed65d03ad623e30685ff0d81623623d97e909015216b9b9485059d5f9626384df1ff9470e30585fd0d71468630085f90cf1432e0fc97e4851f0a3c1764faf9f5e432c11e8fde840f4684103505ba0b6418c8b684d52385416e82d84e109964592c45c1e503d22a6ac44cc491bf6167c6fa58878c820b6c3338911240621a4104800905114ece31393b32f11621631587030d754e163ee9384b107043c26b84b18e2212c2c40c63324d11ebe3d787ad093e13e42b088e911a91b8e1bf86e30fa94cee0f0933ab0ff0b1c921587d8c960f7ac3dc6350bc60704a68857b0f7a17820c6c191031960c60219830b0f3086420c5873b0e61e8a9fad3f50f4934ce0f885e296fb34cc18482ff16f934ce5cd83011a6561de200986ab0cb0f3cc32587583261e3419a587392a2223c8f858718c6218b43844d4f9a9e36c2c37c5ff0c221d22c36c277155d61ae31a83b4b0d318b43a45849873618c4c245867affe1c7c38d81d30a214a663e087bf253106360c6802ab0cb143c28681d130c71f3424c586187a21b8424c585f81165d4ac2ec493092a1f340e88514a7df124c24a87c927dd4dfe0c9937e8f0b1e143c48612b0b71b6442b585981c21262c2bc04d24154c3e312930eb0ab00540138148b0a719243ae8612b0a313f42b295e50c1212eac27c8f10b556136344868b0aed612e3b88e10b0931a2c30954e38076608c45583a692671bf43ea48cd919a24ca342c40929c5025e2e285c1012e1a14217584782063a32476d82511da60d2c22c09f24953b160818ec515d1610e2049412b0830b140a5583f88de60f604f80c4b0770b0cb7558398a924a52c1bc0451cd9608e2e285c1304560d62e085bf0b514c3e26983a9261e60ce2e085c30e2212aa080c1010b9960c604f802ab05f0274015582d80364b0249ec5c10b86134c388982d127916a63cc85a8b05b4c3c255582b8b8616fc0b884cb0a86607446288deb053238c45158278132027c42b58258b8a170433e8426878b17142e183c4b047024c2145821a61e6072c0fc19b0b5560762e085c3021e12b2c0dc42911db4864476581988ea031aaccc04d2b31605e08f802aae830e5c1d69740b02b1fb42f058138fda4a7ac08c055078d603e026863308ce2272c06c7190511602e3bc83fd0cd5599e33e842c91f7599c47d84faa5931b64964942aab5b0364ad64eabadb63aac42b43b181520ec2c03c06d300d60263e08498a3c31fb436c85e7038a1262864c01500460312860d1e1042d3ce686090c907ea3ce2c03c65707c560163b08512a83b0c9ca0e56a5ad4a5a6467a87371ba15a6639a96988e471c9c39187d4b00737ec67f87371bf160060ed81dd152547ce8f9831cafff1c7438d87d4affb07741b080b3034d1e863bf858d0f415fee0f497f986ae47c2bfbc1e9067e47c298ac0d926295fd63158678afe71b344a157f18d1a56c2989c1e901aa1fa43659312a5330f3c94c81d1093159a60ab852b2cd15f8e13f80eb0dca5f8abf7c7e728c15fb61e794368103142403583e480ff0204000807eafd7012cb59c62f241559c62fb85fb2d6659c4260801b07c55fa63458446afcf194c3ea45278c66482a0dcc5270371472e26684e523955f960fb8268afc7488cbf0d2bb04d15f7e0f49794afbb019c1f0443988724b32bedc6cd17a95f660f491f0a6f707a43f4937b23e1217e36686f510be09525eac7e117a956b636993c92b5a0952a5dc5c506ee1b4ca5d825483731b2c3f086610dee248c49488d703715d76bae904eafaf00f40fe8825027950d60fb86070bfe50d20dcc8c1037139963188e650d755f561cd83970c1617f435d8478afa7180c33c57d18d9a2422835d06b22f15f3ebe78ce106ae33f2be7c34f06ba36329afc6cb2f2903ee9af80faaf9b0354a3f57cb8bee180435d57c987be5f1e1f2806710ad5f160ee8361016658f2be1c04d076d5f063498440af7f1a2435d4d518fc23542a18c33f044a1fa436697bf04a606bc0da9430af7f2184943887d110a0c740d69344ab5b))) (q (ReplayFast.packedGroup 6 0x275e2e2899d0c1626fc1b986cb0302077406a92af13ae26824bac39b073a16042c7859914ea25d453d460b87360e7430585810942164c2d28a5912eb4fc42bb81c10f7a179a305c60b12ea264a524c60507320e6c1ce922714ba56ecc2e849314d21b1495749d98b8a333a4bac60b133a25d44c8c9df061201ca4bad91703b606049d68881106a53fcbfe8a4b132225d2305c34d133a254430785fd0e920c4c0148397002e0e7439a8149226e0dac2fe80250c160e5c00b839b04f21aec13b80c108f925464a8878128be29224a8c95113b2169c2d18a6693b329242d28a4492a32674a2f8a49148a1f641a687350f4a25144a8887b111e4d7403993ad13b11fde3fb807ca04b5afc4ab4759933a0e641ce875894c73f548128fec93ff07acb4580b727c91d663ab875913fd27269099514933b183c2fe87491339081ea3b8206933b27245318029072e005c4ce96b9829204d4b5c903709a6414ab5cc39d20915ac60a49052a04b134c7fb49bf87320e743ab89bea03340641599024ad5307acc52560983d64b92534c5c30b8229a2a59d4772fa9517e22485fd0c160e5c1cd86c12d71275e1cc839d02ae05544eb49c784f21aea4dfc75913ad26364e489a5137e271c4c683770efe5f424c6c399073a1d5c3ac898ca8470cc419981c10f7a0e2a667c6d3199d428e85188f894f3132c8b04a6b898a40e24ccc1df0fd25cb2302c99914f2181252ac3593151265620a821f082d181630586050bfa183c4ca8a6b0a6e2952992c3c1270d470e3f486f694f329e428e852b13254496227912494f3267428f8a629333266428b8399073a143cb58899d03861efc8e1923514f1470e29899189333266429e852f132526668e189990a6e29728e1c5172d621efc1cc839d2c8a143a13ec27d2d5141960598ed49483073c3ea4a3db1da3f6251ac2cb06dd28c616d980d10d6481c50743c387865fba04ac10f2fad015e04a80568967170c2e084b2801b003445a842e867b52cc19e4a2da34613548254a2b8fba517a512c28d05de0bb43e398aa9443582403e4a0f8c8a5d0a4fed06509aa47124ebca0b28a229b24d8c6cd264926461cc839b1aa9106e20d8a4092db145cbd8492783d603da45ec1eb2846175a211c34b0375106e4d88a2100e6275c1bb8423147a106c3ec896d124e28d445e8991121e21f49d649918b82171451895bb144922f645e81db132122f6510839d0736283c9bf8a31030628f43ec841b00e6275c1bb896d0b82254c45e882113fa28b4b608a2a93fb0e641ce945113fa05544c84a2187360e743c09922924f25b451e87d9083601cc4eb837707360e742df81e10b3e249c2ea88f711fe2434a40992292db01cc4eb839907361b1436984931449249e29e8990917b01cc4eb83990736034c06c974b12d9108e51e992723865e3c512842314560e741cd937f141e01cc4eb86d30b8a28842d3841b2d9d108e5188a210b4e01cc4eb8423117a249ac93ca21072e0e6cb5cd6b924e55e3e1cc839b32395d2e6aa8a2480e709b403956d1a04e40aa6a8c67d2f1d28e60f5931e943f1ab4a3c407384d601ca4c6c9ab28a226ea49dc6cb2ec1128625085a50b3e2972250c9b90b2e270a20dc399073a1d643ab89fd28a228b21e1c8fd10364f721c6c28d059d01ce1378072840f00941cb80170736030423d40758a723542039ca39324228944b6992900e6287c51e8a350fce07ac36580d5072e0e641ce89912c3a23f440d89250dee106c2a794512da101ce0389921144a28e436580d5049a0e341cb8399324e287cba584190a2e152432d8991147a28ac516807300ea1f840ab87570dee248c49488d71276207446084fb28ba1dec07b935b078612844c684d30126081c1059082943f287c03b8990b25364845128a390d9625b406a8a41324e03e440e89292b6d649e0f18990b24b0d34a3c59218dca6482c91ca0f0efe4dfc518592187320e6c075849ab23f47048b484d3239d450ec8f9143047e42e2c8fc23b048e43a2c8ec6d90925646e9ee938b2789646629e8a62b22f0e641ce815502ae27fa910c0eb244127fe4ff945114a95b0e1378234a6431dfc99087d90e6a239cb615639ac720b5aa59c35906890cf61a2833d296564562d28c4e86870d0ca025913856e44c2c88c01300220652c87c7d50ae2630ac86d90d0a7e14e45b5590d99f214f45b0590b88d6215ac84c6530eca538299dc1810b3a0d2405c933ab20f45548d984eb20954b9e0f0858925cd641682984d52355640e1a19478b203167c0f09306b1ff120c21558fd8db25752c7dc6870d121f52c7cc2bb056e44fab2dc2e52cb563deb408b4102762db2c7ad12b222a11647e358f3825248eac78c2b909c2564ab08c71f098110fe072843ea3a358448e858ef85f2325a818d03131de40b426f9034b1df13842719120a3ab410c26d903ca0db475483184df20d9475627084eb23a963b6bf28ff909a6400ac75c23504621a5419a582f83f2018c1cc8043305d624ec498ff2b1d340fc2719178b1cf5d142dc58e5ab660b32c71c03f074d63861cc83d502ba144425c8612b1bf186c320953ab1bb11348d84b9796762e5aa9bc4cb2a6d10fe21f8856ab2718a4ac958dba4d6490ac6cc6d92e3d00b61db802d0769635e070985ab1ab1abc2ce931ead1707acb4558d38e260ab4c4356838eca) (q (ReplayFast.packedGroup 6 0x21b413c89d30e96276c4fa474b8c2207ec2ff874b23c5276e4b392a113e64e044d349d393b6274c50449db83f607dc17782ed13af1efc4eac1c30715274e4cf8301150527464d680b312d1273e2d88940939b623cbb749c3847e42d24dfd1b7047e436a378d90327421bc24b9c9730a5e59d24ddc7df2ff526e60569374936716644b948c3946e1fac53f8a1b0bfe183435d81f906d62714bb7859f118526764d98a6f133a27024d9c9b3137a160c4db49b38b12166452b499d8b1e296a0e7c1cf04da26724d5c9ab138a29fcc548a7093571fa435689cb14e6268e0c18ed487ff14fc1ff499d839e09bc135899d13460dbcc2a81fb30de0b4a4d2ca57136e289c53280b33151268e0fd81f906620ccc0e587c9219526762ff860d0d76005401180c1133926862078220933b57b40fc836b2edd264e2d88446930f035472f498183a209a2429c1e926bd1bc64bb85fd12d113de0c0837303ba17143c087db324a253c4a288c1037e242427b95b48683623cbcf41cf93d60d040e789a306d617f40e789d51302278c2c986f110a6261612493a08de3073c4ea81e5130d0d06011801513260304a1c86f113ca0d044f546f1839e27544d181df130a1a6c4c085ff0c1a1bc44f586bb274251dc2d889e2868326040e789d510ba221c49887eb1346261434d81fb03f2214c2cf841b06821df419946bd84f61af24c9c98103f25e8c4c08fc693235e8c7e3498d84f60302429c981039e27543ef98a913c617f442989d2930b26044c2823f225d26160fc90b51303073c4ea835713d5230e0568d2e8f5707ec8a282b321e90d1e30885ff0ea1073e4f481cf13a20c044c341cf83f607dcb4189e105de0bb43aa87cd03a227ac4f483470f56073c4e987810fb209e44f388a5130e170c0e789d306e6252c4a288d7121259a436583bf0932276a452c7db0d5a1e8a1a3c33b03f60d1c4e7886db0de0b3a1a3c1cf13a60d1c4f547ab93d6277439781fb0e76615416989ce8f531f6c50f41cf83f607e40e783632845073e0fd81f90c2217fc4e787a9066207040e581cf0f5621b43a881fb205521b61bc801524651eae4e781fb004e00540a390268f53273c4d185fd13c6060c0138015067627ac2c9877f130e051ca0d8133106a253c4f589cf0c2207ec2ff81f913ba1d4439d9019047e1ea22fec1930bf90d064e989a313d64d74442887b03be0d043c087ab2755214e0ef834123e2221443d818113d61e049d586f11daa1eae12193a28de327ac2d289dc8d9f1b7c134448b8f561eb43d44425844a1b3499186f087831f1c3df83631a120cd2143c3c11176234c24587b72c2d061637296fc82eb1c4c1f786450c4a00d41c78053055a0b6c507885510a6481c452880d113221b448283c91d5a01ec1d3921f050e1b3c21280d502ea05ac0c288c292eb13f49ac496d8d2a56424abcde51882164c6ed49518c8218743334875a10a47dc4b689fc8f875c5443a87c307d63d82481d1ab0e32444243acf550f870fcc1fc914c8f5f137c26491608eb3136c26c84c522cd183e2c785a50b3238da305cfc72256066c817460583c2077c0ee8afc8bfb07ec0fc878d067112860ef81dd12d5106e2cf87a686a716f42bc435188360d4c1a88c6a883734541ac8c08873b1554a04439b8c4a0ea21ccc23526cd0e5e78a953286eb22449c58942868721d4422431787f6434213ec37103063bb2103c0d326e25ff2014c1ef0715007e01a8a20802f081c4e6801f0c1e17f43a48029072e005cb5c89a0840f183c2fe8749003e267439a820684eb127c27c81b32619081e0148397002e0e74103401f94ce0e741cd801f142a4dfc52c85c113720e741cd801f142a4dfc52c81830b261dfc4ce87d90eb2517c5228993322e076c13a8a4b13220ddc667427583b6645c1cc839b324212544ef80cd06ee2922103d15d23561354b584073a236134c899401fa8be007a012c4490b79007e103899d003e26cc012841b06122612012c01f133a261401283011355009600f89b9070201cc012899d0e6a1f643c08399073a51444dd92a10b860cec4a085810b6209e43d2898d1289081e00f899d004a270c4dc873509421f643c08207069650143d281ad835a47ca103c01f133a00944e189b9040e01cc11289a4840f1e040f68342804b273400fc60b040e01cc4f6841b133a007c53d81e10c0a1f8c53389750baa23dc481888f004a1df41cd839d0f0629d42bf81cb03824a1c13a833b062e0e2c3e193c514a509d6305899d14ce007c53d81812daa2682103c60b003e29ec53392f1134100960f087e30b7e26fc1b98909004a27b4039834123e1009636986cd14a65e3c540401f933a25443058a6712ea06041898029004a0e641ce85c706ea09d43f087e5150201cc20d978f040e07cc2d8819514ea29741bc8605003e00943d7815304f90dd61cd839d0efa1e0c53a85b10aed09d64ce837312a2182c5338975137e0e641cd839d04ea294cc90978f2b7627b4540985d14d229d4366902514d909d64ce89510c16299c4ba89bf0302275c54082070b6229d41ba89ed00e609d41a0906513010dd62e2818106e60e641ce86d301b2254c486888312ae29b4a288a0b1342076c1ba49d78b8a26741b989510c16299c4ba89bf07320e74365890d1106275c4c094b30b6229d44ab8a5d94da514450583011341) (ReplayFast.packedGroup 6 0x54c9e2875505c629044d44ed5839e034c088833b0166342452a8a838fca2a0a748c27906de04421a0d0c90681397e0e793b1271a207450e892912bd395631586ba9c6f01acae94ddb8b265f1224bd567092e376c6aa87c10812518a6edc0e12ace125cc4a84949b9702d493b4d2f83261e34a3484bf066934260599374999f1b2c357979497ab03a40154b3186aa4cda540c1eb280929ee0f592ea8d7b027c0258469018a18cc34586bc94eb0104a8093e094db51a4b03937e94d30784c6a4a67817a042252ec1e300ee4c6c5ea466b809a47fa334d61b141d17ae33585eb0cd1296e0188e9094b3193cbf34a57843609a200bc017302d294e00b98308f0b005c3c24a4b802e614a0c6c0170319292600b9388948b005cbaa4a41802e5542519c0172a9d28ae00b97089443005c6e54a1f802e56f250ac0172b91284e00b94669423005ca2b4a0d802e4992505c017256d281600b92e09403005c92349fd802e48aa4fcc01723f11b0e00b86c28ea7005c3a9402b802e00aa309c0170c2527be33094729353044419d81cf044a27e450485fd06c626a450089ef13f527ce2c4931693df077c2c98a5504864e824f6c1c90f8e0ce24f5c57b3119278e0e68a4093c3078451547ab86c21eaa3d7c4db0f5d277e36691c2867b0e0419e49db81c2642a4e9c1e7314d274603698c8939b113ca7149ab8b96619a4cdc61d1d351e8e12d87a2931b1facb76498b8e4e628a4c2c1253161260e31298b492c31874ad348c383da622a147c15b051d21fe233988090db11dc063443f8dba10fa41bc017049a073c97a40bb806e02ea1a6c34d26d91f462c9969a8f5702e4b4747a987022cc23d1c69124911d2e38f92c68da3168cbd2456389c65e4a18ec1db24d90b8632887d085bf18340fc98852f3d06260c4929c840f038442b4201816e1abc95641ad9316266c5024111839e07ec01181f9002a1d2c4f589ed040e06b417082df01825ef43d4824f0836158c2ab87df13ca08944368781110a221c8558fad250e21ec4988039278a4eb418e87a312c226d40da8111030e4f3c2188253040242cc368800c8f531d2c16f80150046030417089ed13d6073c0fc87a9044a3eb43d589af016625aa3d5c1cf044a2794442928710f64f149b493ad137a56ec4da47a9835a081c3d589ea85bf06b42c0820713d6073c16f94770f5208943d5c9df13591ea62ff860d0d76081c4f689eb0e9607e485e86ad1436271451b93ab285e4d7216fc1ad040e27ac0e78563044a09ec16f4563935a167c50c441b935e167c51942e193da07e4a1c89cc85bf081c4f689eb0e9617fc30681f90d7642f435688c314ed06b610389ed13d61d2c0e7802303f2005416f89af135a08943c09431138a06b44c697bc835b1e043ef9903035a4e8a16fc2df040e27b44f5874b039e07e420d8a0d044a06049d690b9110221fc43d883510c62514bfe87a912d628dc2b182e0883727ac0e7935d110a221c943887b10b64eb420d823f039e27ac9ae8885250e221c42d887b275a106c498888d106a077c10389ed03f6008c00a848b0e5e1eac41b80c113a227848f289ee8f5727b44f5848b0e5e081c3d5823d13c227ba41bc9eb13da4e8c3da820703f617fc30681f904f61aec50d976f21ee5d64a1c81030566196c22484731ca9158e4f681f9002a0384c6b9301265a273220dc2df040e27b40e785ff0c1a07e485c93c51422106c85e824b0d76623c99989d08837081c4f5802303f2005435697bd1436030499698d685bf1d2c4f589ed040e0b7c0e789af137a26b43bf822526d20624a18888110fe21ec4e2888310c622142b193c513ca1084c6b89b485bf081c4f689eb0e96073c16f8a2f142e1f7c11296df049234ba16fc20713da27ac3a581cf0efe060c16f8a0d044a4eb4440887f10f620d44418863128a5ff42b187a912d6108451b98d705c34f1451142df830627b44f587df03be261476a420785be07ec0fc83330f7a17f44f582070b024d4c127c2e10b3e093a103c1fb03f20cc420d80ad05be081c4f587df02f60ccc3be85fd13da3b5441b827b135520de9d181e51305106e4f982df840e27ac3ef81fb03f20cc40e083330f7a1df42fe89ed0046005406089e52f7a221c49887a70b02179c16f82e1937a161c4e042df8f4e106c127c59314dd081e0fd81f9066205ec4ed85fd13da27ac3a581cf06ee008c0fb8015145e27ec4d785c10b26093c4b580c1094202cc1038fa105be3eea127c74b03f607e44d789eb0bfa28bc2c985c113b627ec199877d13da07dc4f982e113a627b44f5874b03f2093c85e86ad04f628da127c74b039e27b44f5837703f6093c13d8a370fb61ab43d390f713c62512170c1fb03f20cc4a1c80ad0e9626bc4f585fd145e164c4ed89fb038205ec19987bd0efa27b40e7837703ee11dc2f390f5217241fc51982e1049e1f7441b49f393da17fc30681f92b165dba4f6c9eb0e960d5c1b089ae93d71d2c51f8a830612267a4f4c77d0efe1e04b7049e790ba5f644bc42e3910a4a1c446837701a607a44a182e3037d27963ef97d926ba25924cdc2fd05fe266a4f1c2e1121127860fd81a9091604b4a2d49df8b4a284a4eec8c12791264e4c98442936f16344db49db83f607dc0fc833306621f1cb3749d3a0de08fc840486d839e07dc0fc8225069641ba3a5c27703f6))))) (q (q (q (ReplayFast.packedGroup 6 0x348a13ac94f1106252c46b827485c70f04b2a82f10f7a275216fc70512650af635a86b70c25093e1278b510a7a3302127c52f0a622d5a0ddc11d059205320d3c9c92955062615e816f25f1009e60785931a31005600a802712fd01664219748804f005402c802713ed054e11280d310ca22340a94027802a009c0ee89ca804f00540888027143a17f41b18a731396060c0598a3f02220cec0d3888d106a06220d3c11106762a0cbec4189834e163c4d24027802a009c0c089ca82a7094c3d897f6804f073c11280d303f2062475381cf06ee07ec0fb81bf02a6009c1768a088313073c11281110676219444080f984a61ed49cf402782aa267a00ac0f9004e073c126827f004e06244b7897b0d5a1f6c0e786cd00b2259c088833b06c625a400a81ba831325ec35687db039e1b3402c896702220cec126827f06c625a44b285a70375009e0138279031225bc12790c9068d093e0c4896f04f225ac3ef8111067625e44f3859b03da221c49886b10de1062613c896b0222062412782df068225da16fc11106761f7c4f38887126225e40f6858704921bc2127c05912ce09e44b587df004e044419d81fb2b7625944f2897703be2234443877f0b26060c41a8931034a04b4321418984f225ac013818912f256ec4b28a5512ed062613c896b0706223447f897d03da25ca07cc0f904f20b8c02c80270222073c00a824f06c606243ed89c51436077405993ad27e662e20c4c1cf03120b7cadd83b9138a286c53b80b3275a4fcc99743b982220cec0e786cd0d5a4d1c0dd8a188313073c0c48ddb03061ab4bfe8a1b2d2a20ba0c4c1110676073c4e2818913590b7e088833b039e29c450b86cd0d5a06ea127c11113ea0db44d387db0d5a17f46ed89f0802b008c00a80c1004e17fc30685811282093c21889c708fd03e61dc84a108361f7c0f48111067647c4446881d039e034c0fb937901f202b403882df044112861dc8111067612844d7933713811286088836b0bfa27740e780d302220cec76a43b985c6009c0118015018256ec088833b077227a44d78a2f03ba02cc0c1859314761f649fa8735144d0ee6088836b06de0cec0fd81f903d21f7c8f8888d110e20d449883b9137a02cc2509065035204b4321817b0efa0ce2321c7a50e5e0b4a250c111067616944d243b983d21f7c088833b07724e846ed89b6877307e49b54347b11e04442ff80230c1a00543f6929f0cee0ee49398445068317f41b542e383f20d02141c0b3284908a61f28f528273207407b40598046005406082bb00b204e411e805903f60aa47e1413983f607e415490ae816b417c8ee903c8163034c53d4059854e0d1a013c02700b2272c3ed81110676073c9a786ad12be26b449085fd126226f44db941880b3009c02c80b112d2073c9a7897e8163016401381dd0166397a02cc02700b225fc0ee81cf01a617f4088833b01664ec4a3f8817106228fc539836313ee4a945324059804e17f40e786cd00b2034c9ff40598fb6044419d81cf12ee1dfc2c986ad2615009e05a8059004e044419d80b1027208a44d789ad266e17f412789ca845307ac088833b039e02cc9d8881b11fa222c9d7885d147d04e60e78111067628644e080b30bfa07749d88a6f102e060c418899d034d04be41897fc816b01640138111067625944bc89690bfa25dc0c18589016a0d8c4bf89670fba4c1416192e6816b044419d933712d5016602c802702220cec0e7896512e225e40f08181044a4f14432886111fe21f49cf87ad1366175a02cc027039e016452689c1044a077405993c527164ec202cc1cf01a60164088833b04f202d44da8a230fd6342205ac1110676073c112991b278a02cc943933f135d02c613c8058815f19dc1104059938a25ec0138a77149e29fc0599426804f008c0e7824d003a03b42509723149e29fc4bd89c503ba073c36985c502220cec013805914e217f450d8781030202cc9cf968d276101664bd89c503ba073c069811106760ddc2ff860d03061dfc2c98059146e1f7c4f2827d110a054c484875505c62904501405982220cec0e78363143602cc9cf92771101009e53f897b138a07740e789630b8e0ddc3088027004618344fa80af06f207cc3f780b114361e040c08059016a291c09781950f1e075c3ea81530eaa27643ec8a7c825f07cc1bc89f514fe171c30885ff002a16c43a88a5f2466500202cc18103ba17140e780d302220cec1bb80f727a6205440b928710f622ec41893c5262a51949e498b9034208a402c82830b26169c09c87fb115e537a058c1dd039e17f453881830b2602ccbfe8833276102be4fa8a7f12f627140ee81cf0da617144b1811106760ddc1b48a370bfa1f7c4f28a7126f2223444288870efe164c05780b1106a220c4609287126224243d287a7025e49349aa9387262a190c3868d50894309e44d48965094225ac4bf81110676008c0fc801501820dac2fe89770efe164c9b593a293533a440888023002a09e4060836b0bfa277477681f926d626a452889b50fbe376a4eec1cf01a626bc51f8a2f03ba02cc0c1859301ee20ccbfe49a983f24dac088833b039e07a477689a90306272c4f293a1111a15744ee4eed839e034c088833b14e626f476ac7df1a1126a60f481cf0da61714088833b06ee17fc3068ed513961f7c4f2877f111a2214a7f92871212) (q (ReplayFast.packedGroup 6 0x4cfe4e380c8a6672714954460d8c1a17fc35d51f7803247da997c5c707cd4cb61938232a6471c8c960531b86720daa98bc43510ad4c2eb4098f717994c1ec6d923a9fff3ffc3b99002a60b02cc60853018b8e0f9297ec02101d94be6aac83e29237246c1f152f5934a26f2978d66d09754bae30e97d6a5cf1f1c19182f0a5c3171c1f052db863e490a963c60325814b1628b970ca57f4dfc2dc52b789ce282295aca0909d64b5a955c689254b1e1c309529fa79a1d843094cd796d60c0466b529d8fb2376a87ed16f21fa45ac8659086a38713ac8014d3b9a7636ea6d9c3d50cb134d669a91c31b6517f62fe85830b0e2c7a947c1e7151d43062cb9306834f18643b981a68f171e2c3094f83a37e1dcc8dd4f31a1823cc40b98f82a3a3510c8e84fdd9fc21dcc7ee528389aa13ac7fe4f9f935a4b02696cf911f3e134c7cb4a7194e20c04696526d8bba07d2932c6b1288d4986a1b9556a49b389c717859f18d14926640859718f1491e27084e309ba45d2919c7630ebe184a915c785244f06342be52258a064bda909c60905491a4e34987d4a423247474c5201a0da45b28fccfe31faa0fb47f951f7804205928f9c7d506721c943b351e5864a075a695cd2b05f6362a8e1c301173945861b08ba294f701ac53d514993d21aea89dc0a101d944ce3a98a130155433e86791490eea44ea867c7730ef244fa64bcc9705fa2d5a7c4c03b204d3d9e3b991209e83445489683ed22453cee86790dc9e733e24b098f5b07da3d9a18bcf391e820c5c79d4f4187da0fbc7a050d39e9e434c89650f7817202dc55650f5816630b2869c3f52245434642b98071ea5432e3b9861931a543264f486c09f9b48bc9394f8f9f1e3f147e88fbb2bf613ac96d839a9a7752fc69d4c9d993a3f32860c17702de418a85ec1ff0d3e1c9417389e90c2516d628083530b6942e60ff869f03ae27e44de502ba17240ac61650b986ae0d546234c6b896e16da2d9d25f0b6529b6536835706aa31aa536cdad06c230c2223c09d0d2e4aec5368446a1670ae4a5350af82ca075a855c6310d81417627582c32b25410e3b9903d93364efc2f550398c7e409a700ce01226140ae1b08d8ca04f186ca9d4c9d8ee63f425a6cc9d169a0c246565025938e031280cca2516fd400608e802a9f87041407e81d69f633ec47e18a8902762a127e1c135026e2a927d8ca97159e04cc5584fad8c3a188c80449078f0a241a641cad519062d1a51dc36f158e0b4a4fdd90d15a9263e0c6857a835b06b451d898f060227ea7d0c10d1c8b0b6c7224d3780a202325c0cd37170262ba6a3cda105fa351a78ac2f30c9219e23cec79f0f3a46fa77bc7ed0aa53bb631395469dcf48644629667001612b276ac6c30a1d3ac634696929d2360a42a04e5f86122e9a71bd1b305664422700c2c3205d35467f78d45849246c2692c7250541338e6718fe7047a434a671c23f04923ec2483c693088d15ce2b989e29197091c8d84823a13e41e43cf909a82871e142be4037821e066c01b89651046050a261d26b2696130a2fac61f0cfa0e4c2ac8711120e17d445787fd119531361238be1848a4002541c2b9055240a253fc59f0b0e30fa53ec18f0317062c0154a7b8a16349253bc0a7088929ce2f185e1038651d2538c2fd06123512537d7bb2d412996509810894bf1b34bb24a5981b24a0a438d53d2e6d0b8e146836305c51e0e3c181e10a7a4ad447b88e70306158447c883110f60c6ca0d9495119e21c4180980c94a34b44346847c949f10044ba497b8b4a25ea245c7350b4a122a526c6292cc1291e5058a3f906e09a251bc257318928be156882880d301a403281d6944f0fecac94a1d80aa0fd450e4a238c32480250ec16f006201f250dc10703ad2866b2784be942f189497e4a0d856a57ea504ca09141a41742729038941b1334267904294132f848344a038db2215c91196a693fb02940eb49f78c624aa4609871b0e3a0b7c35d49f5afa61d222e3c5c71c6d27c62e38a5885bf171c16f49e98b8e63ea4f3c5c7321d27962e398c293bb171cb2d49d98b8e59724eac5c72ddd272e2e398b28dc7171c37149c98b8e51124cbc5c7132d271e2e396fa8e47171c39149c58b8e5ffa4dec5c7218126de2e39232936b171caee49b38b8e4aaa392c5c70e4926be2e38a0c935b171ca2449a98b8e4f1a4d3c5c7257d26962e392c4933f171c930499d8b8e27f24bfc5c7242125f62e392248fab171c3ea41d78b8e075a4bdc7d92d55244e2e38e3707c5161630c89130e850e0e2c283828b97191442045c79dee171c2e58e3092f31c6414549778066541a4b9c4732bb525c6338861292df00cca2c928f00663b9a4b5c26b046125a6162925292cf0b6c5074965a4322314a98496380664eca013c0270b3e161c60647fba482224c434810d0e2657ec31292410ff6225c1808eb090530b6cc0643a582e600fc41483a492970aa476649338c960f9a41dc629057220ea465d667001612c2460c62705665e2a41dced32cc120ce30d803f07551fee920803f10511ec69f08629272659823d2c6cb0fce4cd493f86f48eab035436593828ea300f4a8346f18d1a6212321c011119517f658b85971645128641d939e883762646cd8b93060e338a1dcc3831c0a38042c98c4e87070e0c2cc9774870731342c18c48868f203452d4341804e) (ReplayFast.packedGroup 6 0x110287cd5e50c1243e2c47c68f08895f9ebf395f08d275b344e2468f8d1e1a4a25ec5650979622e8cf844f1fed62067ea845322a1619e7f1844f22f9614eaa194e10dc2081ab65c3092d9560c61b0835519e14eae9d598c4aff70104bfd58298f6a4e8a0ccd12b1fe206648265817a86e3f32c02d2c110e90ad627582b494a318042fc860914a14eaea1b922ea3a70b5c9d582d2a0c345ac83084eb23a55ffe2cc8597188d5fee01c803d1f215fde9a5836a8e5b1f343e4872d143d5f9e92783c8afab631423e57d3899a4712be8c5fb0d755f16c24847a9a6b1d24a688d34af77287c24c57b98c66119ca63434d83b604d42d2834caf6316c42ed92a713495e9625b854eaf473644bc9cdf906122ed2bc8d23314911d7e177875f0e9131ceac4957292c7173c63947fb8576258a15ac2b50ff55e3e1f998ca9a130d54684418989ae062213ac58d04e9015e1c8805684fb077c13e53df8b3a4f7ab70c27b2651295e3728a5694cf036c53349ef8fc227ba519c7651465264e34b89928e531ca4b70562d809658b2881c7e1220549d60f09274a6c7056c9b154598082516215ec2bd2f1709ec00a577b8aca11942fc844500425dd62fd84c0aedf0224042808b002a00aa4d2c1ff134913de06a84f6801b0e4c006427d8b8209f24ccc593133141961aa9064a643163c99049dd86fa2772508d6c714215adeb5b95fa93d711ac48389ea8ea319043a857658b4231ea944d43f27be31927e6c4491f99491e94491b0a0d3136483451d5aeca491c8ea5765a2d245bc274903aa0d3137c83449938152264abaad131222a13ac817574b8f624552ba1c2d3130a0b5a437ceb510de60326d3cdb51b2e16846d35457ae4e1f746dd52b7a8ae07dc1765167a3323fc422791569b5b134495b916686bf36b41af8c30ae5b3e042bf4a49ad8e2922b91c3071b555c561828303179d5c4e1818bb0adff37ac5d983091b1934aeb7f8d2aae1b1c8c2884d358eba14325c2c30905fe2e12503ca071a695bfe17b96fe9aa72f8c17e8d52ae1304940eb53df8b46169c71441a9a7be06a2b7ed7b923590b5611c82d4a5df1b0c2884d9d8b2e367296bc1e717254ad696b92b525de2822a1fc5cf287e62242cb859918a9428e3ee90a30bad5bee2cd85951b595bbe7b9915707f646d2b76cf7302de41323c1c5890f054a7e94f87d4adc30c8c14f56df8c561b0288bc4eb09ae445a9c1c7c727055b761d68418ad9f0b1417656c1ae6e0ce2b5fd469097e4d7a4d2c69f13494c064f89300ad73119c74056b18f7a1f2438456ab87aa0f5c91556a1831a15e201bc4d1006d5a7e19693a6ad37072405589f8ad2b0d3c600835718293a76a5b8e9cad1f008405390aead1b0d246005683851a0cc2b40d78704765a12b3ac4bf10e93ed6bc8824504763ed2a20c97f288159be31896169d3b39ac11e8e9cacd3063453b54bb81b252ea61ec59f18794c263ee930897932f245e5858717a14cbe9ab81d525264cbab30c97f029159767ea823d218542be4d390aeacb708f486d5627948a5d4ab0dd2c92856586600c83e6ac2f27143a447618ec21962b09c6131b671d846d956078156063c1b555c98c66531aa99cff7047a438285dc247047e42eaa35c03328d529feae4836e92af255c53f9713188d31d62c18c74a0df08fc123906e9e8754cc7a150b5847e091c85a55298f7e54a2afdc36b06de0a3419c527d88d249f2af6c04131bd578e11f82491f6d57767189366873b0e742a94f37847e091c79b55db92fe3b92ae9c32106d55726162931aab7b3fd4122912eab1731347e4555994fa0daaaa8c2471f8d553e2fb86030e91551e8c4915b07da46eaa9dc5f9241506260188188aa6708ec7a855318576564a872d77b21c9543e86f823b225d542636189f928f541c6838823b2101540615d977ea9c701bc0c654bfa18608fc8ad4d61ac9e154261bc23f1e7d307e1248fe2867f358419f8c1f069630da83bc05500a641da5f0cbe1227952ce67c92d319c1525611891f713a951d6996947506f627c4a3a832512250d166b0834485eb058c3b2828d05e951ee3248766a8ef490c5ad433f867e0d5c6154d6186aa0d841a48d60a8eb08cc11886012db92dd67518bb116ea0bfc5c842d5938a1c9416a434f869e0d6c1ae8c36a8e71a2436053cb852e0d9a751cea305fa0c2469f4b77a7962e9a538d50f14e22ddc5c94a7194e25422a33c2b90576414a55ac1e3156951964e39238a8bf562491c545b8d16215aa2bd23305e151260268526a88f1a243c75445814a5862a21c16f1f2950be24085b12aad509e18f829f0c1256c2641c53d1a1d0bee64182fb060e63ba17dc2fb16ad50960108230a847141c3ea541babc66384a3d54058c564522223c44708f1440e3f187d91c7d3d267a4910307de43faa00d69f165a04ec5a3478b86721e1c3c553f590ea2cea834d24720d14fce0c590b8a7e34a140d453cdaf965fd29e4c0492c054f1e0b78144a77f05bc82853ab851a0daa71cc6ad289d31ce71c859f0b0e31ca9c9c2bb1d994e2e3b28a20a71363cc92152a58c9660124cfc37b0faa267c95253838d32292a9bcd1b11eee0fe48ad53718f0e0ce29b4c7c726d147968f289d4a6db1dcc8ae456f865215bcc88536b8d1602aa5a4c63122910bee17d8b48a65b1a5499653698d3248ca9afc78d2c4d))) (q (ReplayFast.packedGroup 6 0x63be13a87a0ab17562c00c801b31dd64562db8a08ae9f1dd43bc900a850707ac1415337a1ea4cdcba74e05a87e645470259598b2e160c71d5957a9921e34b9b59558d621d12ca9c5c703ae244c072802ab2a30154b8d594f86d60b149af594d86f64c8c9bf49fd814227f29dccecd1d9126a611f901c908f26a49dc46b38d66211ab06c0132c19652eb5391e4b29304744cb5731a6be63149bf50f79f8e2c0687b8b00a2c34584b988b32a2c30d548b041898ee618640c4592b979e2e5c1828b6686430c84176589586f651a4c4a5619887e5862c8bcab1162e164c58f406784421c0c033587da352135482845339fda13547ca42d58a6a14cc5de406785aa019c1378343322d2956224827b018d019e13c80670cee0b5452a841b14e258d4b2785512c9e19bc33986770fda1bfc91a87c303860714c3e96ad10ae4b44bcf4a5585aa11f41378342920f11f41a1d8c52f3d0b5613d80c704f6019c056867704f264ac2a8964f05aa517c11c42d584f6305c5ad82d50cee64ac2a886ff015a19bc33987ed002a63dc1a18479013e241c4d9929f09fe10dc52a59479a960bf46d54a55b26a2824ca38ee91c4236ac52a8e2eb28f2f3cc97cb9705fe2deac95c6ff04f6555433786730cee1fb491a85e1038a071c236885731ee54b41a187c32bb10b5633786730cee02b43f6992b0db209ec00a834308f217848f084330aa2140c309899f06d60b521a1c0ad04721fb42368343326a0b5a1a1c0ad04f60054a2f836b0472267cc9a834293cf13fc4f35873977a2d3c5c98b370fca034c68457d5803603b409043179e7208fc18b543d85b63ef287ad0f515ed4b961ab943c93a701dc0f592e513a55e466c68bb305fa3502b99c7df30e5354e6a98db4ae630d5c5a24f43865a64ba79bcf371e855c4e0b09730abb35764b80d7012e262b527c2cf2f09d63e128e1d1c31f315cc60749732a9c707240e594e2ae0b5c146c3570d96120c245484c358166305e3d48c1716660c0461a55d9ae62362a5b9c7c1304d02be6e88ba906123602033c221015e5c34381806704de09e43378b732c9e154cbc887c32bb20f9400c80e91a524d9abc8d2472c6a5f549b34b738e065e7cc62991708fa29c2033c7030dfe02bcb86827b0ce619bc5b9964f00ce154c8c191551ee246c43e180550c42395c825823f009248dc86c4b7384f65c34057870304de09e456d8a0716ea15547b89099236201dc123823f2252499c86c8b7329620b6c18f910880cf593c00a95d907ca609c00780c500ce5e42b4dc1d12d3565161b083551a75650e05181d6b2830f54955929eaef34f1499c961c9c07365cbbc8e02b27f57ec0b2593d95aa33ac1848b6ab277077454d493983d60784542477b92721deac9cc3491af530a61b0834b18515c3611086770a59486e90d866494974a943098a4b2e1964de39184bab26b2714c344f4b85760aa47a55245859e491416b593380da2922c98c00f07c9019e1f2987d00ce10cc42b57c7af8e61f2a3dcad50a5e14dc5b54c4981da25fa1a1d1d305a658e414a938328f50c46188834303f92c3658680b9016e2ac2586cc4901662c32c97c6950f1d5e5e0f89796b25b601caec592b8db209ecc139238b2530e1c99687d4845f08bc13457e18dca488407597e0b24f48cc17955d9ac9e0f7caec865305e56496a158fb4b2371b94c8d50c7847e3b34863592385de29ec17650e5a36208fc86c50b7a1ca091c11f90b6b24308fc863591b81d609a2c8ccf8105a54ee69dc8612ae9f2c1c0598c409b7f5d3c6df59178e0649ca4ebc50d13ae143ac87c7d513e21d9ac86d23305dd640e5dd86ad177d63ee3568be894332864a6458f79dca562408d81191f8648e28f7cbaf0d5a2eca737c387070a4cb473796db23de1f5417591e4b1e7048415258ef832a171ac70c09d0191636e02696b2b1b30ebc05f804e884b1e042124747ac7256c23a0c7470bda1d0293fd45524fe56d26edc6ad0fb6376aaa0c88b124a63525b7c14d023a44224bec0fd12f91bbe3188b6e863b1ab40f387e30b3e0c741b09541261223f43b987b50ddd635e04e96f184b65bc298ed31d31a9634e50f820686bb0d74c6995b6b1ab1ab4379501f9e620ae411f901eb1a71ed445258cb81be5a9ac55c125066d47767f78245225131d650f849283170ccc19a822b031529e67f983ed1fc529ae307859718e90d7e1a8835f19cd02d68ee80b509ba29aa05ad1dd14f202d281dd03b20aa133482f5069a0d24752bb8c2452011451ebb89146afa31824be8558bb1560f925f0cbe10492562aa17d42f08f9620687982b1205d5cf6160973cab371904acd5167a2ce5e9ebd39880b193153c20a57bd848a3fc2368c6d118c936be26e84db20a52e667f98249237514765cc8daf0a3a14ac5cb4daf9742147c6d54b999b5e2e6429b8da4ab7b1d448285551ab7a0924aa851d98c4e4762b69d7bd2da5630e8ae82b321f52fce36686cb17e562d609d8137166d62cec6c8708b16313247eb58af8fce1f6c71453cf822a00e49e758aba54e27c2b8fc6e52e3d5e9e22c97a6849702e412558a987a210cc30958a7a4464bdac52d62d0bcd628e0c6857eb13315f426053698f9a4da2b66c2a32d9a265ab84c6c30a22102428a412182425c2295ac5090a0210526d6c2bd0dae1962504d2b5141213a46d658958d1e) (q (ReplayFast.packedGroup 6 0x45ba0c5c27f033a327435f801508f61a2cb4d85e10bc60d7c3df87bd029662140e18a7328f61444700841f18020f5c92e808903160cf2b4dc4492d36320ccb1c14b1c015a6e81998f92e95475676691d4a17f08f485f4ffb9a5e320a64ed69b1ff63272b4dcc9d0112087c0ce99851a5f380445991e2993b1afc238819d083e18ac64e4ca99c0258548f14c9d88ee668a639d69b324d2606ca28c1686ab0a4491982f3141626020cec19d06aa4a842a486bf04fe658c346956904ae62141d68c9d18e632a423d80a9257634bcc46943708120882654c54908d632a2639d1d3144a31cacb1c19d06aa4a8413f837f19ba63dc16b4ca985ae5d9c022999a983b0c2460e4c97992e32a21e9c3d332c54ff63e093fcb3130ebcbb34355833a0d5416b837931ee6622ccfcecd22ad66261aa826b033a0b5cac4942b19b93fee04497669dcb48ccccf435586aa0674b068ee505ad3e6e7cd900709ae3fea523c295148d0d5635f8355033a5d9c1d7847b0d1639540ce976705ae0114ac482211e3633726d0c8710d1a5aba1aac54f04fe5fb42c085170d3651ecb178c1715b6281c5c0998901664cf41aa893b0cb659ec6d05995998235cc717934f1c555cd61228fd4a5b33b3488a419d833a4a8496c840f332a2d6a96cc19d0a920d7a64ed55508de5f2c346809d285a3954a10922325b10d7e0a597d10d7e0d7c23b960d1c024b0456a8a0922dd0d7e35f97d10d363804cd4847b0d163954600835f067a282469784ba98032b54600973501663272cd4cad50b0216c4b9e84bb1a5a30040599734b34f02cc60759a5ac160744a1d5997ade21f520cec14b033962ae3458e54833b1afc0ce975588ea18cccd1429f854262ac14f419db34a66a428b869b04d63804ccb99a706c244acbaa859f1a1d06660ce8198b3533804cd286bf08ee145c34d826b332e66a41b099a6b3535d547e380b3159d669e6488d2715ae5aa46915997981e3044ccb8beab34b153c13f947b16b5668eab48cdcb343046428a599fad360bc2ccecbd510ad666ecb898a704414476ab98cdc9ecf3d9c88e450b8a16075acccc17302ee3caaccbc6cd2ec224e60f38938b32b1034110968d841609fa66ed98f13210cf619e968d19b9664e05b8aa484cf099cb53426184c209faca1ca7732866242cc8c0491d120532a3dc20b2c9d320ea3d8c8316cd663e122823b1f656636507914caccb086410d9664b3171dcc5115989940e5db45c05987821e043488352ed8f7e4bb2c89c2bb3225661656a973bae761dd43bc91bcb30719d4cc0c633083d65fe9558336a6db4db48ac597d842e0882520d233148165ee3e68a3eb2f3086cb275977a19e2b52cbac67104260882600cc0106122cbacb9cced06122db2cb8c41932df53cc11052a5892612543e092a4a5174a2c97b8268b2db0fd48c256f587a21b8424952bf90ae125437083e4a383470427484cf20910da695f8368a5eb46e43b891b48e531ca4b7a92f4b2d7287c42b460b807a00e47ca419d833a182a8e7d1c1234a135c82651c1a0a646ac26891b8a0bf417c8e784d723812c86c039223077117f62fe8b209dab047c76a5969a35a46cc26791a2a05b13a4816564d80265932cb3c5db0fe165963d8911ab2c72f5424c5121a24244542699126acb7596c7f8429d86f60a726eacdd50a7214ec5de5959ab1239b4977531780562f5498b588185265dbabfac1c52469294e00a8e8914a54b862e692e0a9c740dc82783fb1e554bf62d894e30af54a960e285e6a0534a94bfa419d833a067c7ca42afb1020afc1579028a49b1ed498f4b2196422c6271ad9591c82163471a45878b0e3882924c1e10bb12c86593858d1641471e92692490b3216947204c8399062b524dbc7e10de9053e92889b725fa053a892c723238d44868929120ada340c4b688cf4b14f629c20c458b8ee21cfa1dcd359247653ca1c1c3830b160ee2cb0c4fd097d657e27e92f6a05b13948165035a06a139c8905711ae22657c1fb83fd1ea9657e8ac83f91ee9656e366890cb23f2fccbb058bba9be094a3eed1030fba1f9c7214bd581ca2f52be9c0650931594e8de915d07f63de2a11c1eb1275475e700956b23c5472e24c80e53121472609089ca8ec30f643b05125a24a3f428e3d2cd0ace508c8af5179a2b2469c26991bca2e30e3c1ca9152a2df2d9c88cc30919cd40ce8d691b309ca4552686d119206530c66338c311562214c62b4591981233fc2c88d0ca2c718a4313861d22f1457e3918f808f5f472c8af46d18da21eba8afd163099e45e28a2d1d722e2134c8e3407380e6451289fd58908891d6668a85871a191b463ac86d109ca457a368c7592fa645ba2c1c5830b2e34721dcc3830da20ee288cd11909b2136c8905119a27e139488c51758f7e656a89cd23b1c610ccea9e973706651ebec8f87af22ea131c8e45033a272451426f911a86670ccc19887272ca5168ec5d90328b170ee42c585a318e165768d291b909a6455a6cec5951b39622663d858d18e1291e1498a46a5134a24c44595b8f8e1f3494f526bae6e54f4935573d99ce302468a8d0d03be0d449d052ed8f8e1f343e7929e94ef1a2c53b515f899e457a438c87129913806b9e8e00a0d70ecc8b35059a0d64bb482c84d3207d5e8663280b316314a0e3c2857e9a5b34b494197a11fc1486e02986412435) (ReplayFast.packedGroup 6 0xc416193b2b437011c031840501196866319948eb21364241775a178c5e685620198568123236c0df809109f1684e1fa94f8ac1f25f4b075a1190da683e23b8c8eb41b11c435f592b922e3ab2ae4c4712b912096412813e943703fc50d588f88d20542b91c8a924714a7e94f99b8ae2b623c01089e4a23364ac88c97152e45446688c8ad48df32f5437c5a0b81ee249c57e5a09805608441525931876a0edc2fb9930841b083413f5a0784fe681612e8220b40767040eb57e5ac9a3412a28d92d28a1535e31382bb29ae07f251ed7e5147945a63d89168b403144c28787bf0f8e15f44f259ff8432646a988c1dd01664c42cfec363032967ee72093ff18f167e696086d0b0e358e4ab95647869e433a474d64711d15fd60f187548db71b6c994530d8436019a94cc7ef06f261c4b0b490b81a61b3452e48e98a920f3c94c97f50931127e0ff964e850f03549468287102906de3ab877f093e517446a88d711d2242c0db930cac8f0f3c3e087cd0a92591acfbc43108f64fdcb7a83ad0f0945168a2841eb3b7676c3ea5997846a5b4ac92d92517c117d632085f4a64f5074ccb52d7851a08da7ced5a90d9e57da7c5cf8b047e3e726cbd75713bd21764ef932710b907b60f68d9703ca2ee20f6c1ed25ad353e13d8d4eb3eb0a9c69759f3909224743a194890e22441a02cd20300b167c6b278a708f4f1f7c3d349f58c5a27d2b4ad4992d2912861b980d3094167be4d698bcb3db124c24c81d1328567ae16288b2b3d32c240598c44b3cf5a9c42b57d3a9e65f4c10b59e5b20e5d2acf1c4df2b2503b602e80ecb3c307042be412b839604aac58cc43155a30ec4298c2cafcb5f94c588fe0b3bf06bc42f59dd8a0a154a0f3c1e716d6079467559db8d2a08d2cecc79b2765675e7a3910d07f643eaceacdf90a7e2ed2ce9c6cd2f293d368b18f4cb3a3427cbc18f769e9b5e1c7668f4cb39f027469445b98b720e0c89552f5a5ea46b2ce6d7cb2ad265face1c3d733853d3683a97831e99672e1f1854907cd67261a1847e8f475f2c319860d2ad21e2a327d32d0f461f52065c64f0195473e7bc91bd07ea462a8e0d1c1239d01ae0358164b38f46dc1248ff0b2070fd47f141e783ce07b45af526584f6499413d9902b38b5f2c0a159c38d860372b90c54f2e421552ce0c5011f3d3d0e3928f430fa966fe90199bd8c820822cddc249213d63b626284db235559d6b3a82d2b16363b4c5859b993e20f924f1c383336d15d6053857513c56286c509242b36f46d47b9979d230966d603684070441468613d91a104da5642cd9c4cf234d66c611f90d6acfb59f416b59af881a5faacd6c1f700da00aacd5d1891eee5e748dd59a9847e4382cd0c63530ad65fe088997eb33736249338de0b27737949338d8c8aeb15d42225939872e3ebc1fd95e2b1f30b1c3c558ef9882499c61658e599da4b4c68f5899a5da14526d3c3ef20890d3e1a78da6b1135c44a4c87c2b063474c1b757f984ee0dbabc2c2330c025882b85d35904d2646cb85575584da6312037c06f2ab15cb63e387bd16915a569ac8220a4270c7c909969284fb036413e4789a8d24aec11b87890aed578eaf1978494d31b3453451d983fa5d248ec528fa37608fc86e47918dd61e42461c8c3251d2bf6461969503c62bf2095c1d102562f52b7dc1db32755a6ec6296d29f7308fc7dc4c29985264e46404bb788fa49cc5db569591864a3c5ce55c59f9a5e7a858c23f2161566e94a836eaa7f4d2c9665087a8da421a6d3d8312d2936766d396fb1b3a3642a75cff705863e526cecd9d1b4d506e0f281e9152d4a0e8b19282a51f07ac9474d25ab263b2214ec29d1a494e0e56a8c15181630349c18c08a82b026407653838fb25a643ab98eea6cb02cc6405283a0b2566c80946e38ec61b8a292cd170a4a348a8f9d5c516652de65bc8b948b3b50542ce8e08934b269410b4ab38b1a2aca89dd54f29a24a0a680d4c904265aba59ecb3f167a2d0a2ced4151902167472046598faa19643c245a1ae76644c56a459b829a47fccd045958b2a343c69185a11a0116562ca8cff0b2e341a2cac5950b363452131c2632275451649984168f5f1ebc8a251d5b1ca0b5a75ec10f09a23af28b7c80d001201f268cc21b1893086420f4583ab1231240a4435f86be160c691858d1a31351e02697668beb11442fa4c1d983a351a3aac7db0ea9294ea758a52816b145c05a4d2181d234823b0c6e10ec11f762e787dca2671f7cbfc422f81c608ba52bc0eb14ad099e3488266a00307ec80050d186f647ca834d069320d42fe3c2972ca17b17eca0d50b987d243422dac1c90b6940ce04391329ff707749b244f78d9613da64ec7cd270530060fb90b88beb133c2fa4a7383f642f21d2c4e1074929aea9f8a6b311127ae85f8fd08eb3644c96c435f8eb2343a0ced0332e95062e35f9755193a067435f818b05ae0d7c1bc98f708f61a2cbb398850112107a1afc18b05ae09fc1bf98f70d7e067464e818b08f61a2c13f82d7059e0054bb395890112107c315867104360d7c99496af052a55ccbf18269039627aa1afc62b12e10cf61e993168317067464e86bf08920fa40c592950296380464191d52e95062e0ce8c9d0d7e062c237833d0bc2178c1af87bf0f7a5834be881c103866264288433d867a320c7fd80491c010cf6c7c8ad52066)))) (q (q (ReplayFast.packedGroup 6 0x110ab7dc84310921fd448e83cd0be2257227ac2c709e945be01e8eed294e45bc42556d18d625e22b53d4a7001251aab38c2c30c3e1c4426b9883118a24b4caa553790922474425803d05861c44a9b9596a4cb11249324ffd8c123ff2225c4e70895583e0119a2ea96b0e54a5a41cd83960732348c6912f6952de30d972a87a700741e9530d8116614a4d7c37d135d2bf610f930c91872bf42e788c2a9670784b7d426380ca098a533c08b14cd519634692fa845f1b7c117410984f60422a20c37d2c1d4ce61bd994086ab07ec1aa4a4783f6291a94ed85532b1279e4f39322a1fb0a9c8eb50bdb29e0dba81dc45b30f914ce22d8532908f0444423502986f264a218ec53d06393ff630890bc8b6b15242da43d3801e0f4a7cdc7032051162e30c858a9e9b0df4a324f418c965f1a78dc37d31ed38de05a903a99ef64b4a044cef99fa2b2c601929d19ed25c633a897099d71f843ed8dea93f7076c0ee81df151d276e7cd89db20a613447fe49db899e13a47cb41098d1a33ac08481f113b6632c35f975f1a65276e045821f021233ac35f929513f655a4be594631a6648343df87c10b62276cb389a290a3640ac89449fb8d1a632ca5b810903e233acad49295288228ea084d56919d656a4084821f0d7e18cc34689fb04ee632ca5b8449010e041c10c826d274e5a4c677973b1a722b54b30963899df087c045964f3212148453790fd1c6e3b324fdcceb021256a44fd821f0b4127ee08495a9010e5d9a084c68d31961afc2248ceb2b5203bc4fd82a719de55a42fb86330c56107cb88810920563d3478d8257128e00641c6821699df1a3413b95a904da08d40088021029228ea4fdd7f904da1a344fd823500323954be5997c93f71afc67595a90d1a3954ab499810c665c4497d8109205633bc2c0826d046a190c70089fb2965042613881ef285a0422677ccef03f2589cb888f412eaa11ea7a0d4b71f8625f419596d099d709b46754cefafe25eb2675c6bf318a50b4ab4863308f61a3411a80112ad218ccb5393a72f961afc72a942d0a2e56a411185812b123d045d598a503b207bc1109639147607fc1a799f531ca33bc6428cf119d61b3412887db26721752677d2d3268a322c44286cd19dd3d0634682352b12029422493a7296e022c13b8a1b2c4258e40a5836f069e38047a092d8b14b1a3497d975eb07f1a34a5b994a8dcf0adc76644238fb6108a343c6870dcd5a6eb4d847cafbb1444287865307c55bd6023840f01195ae631996b8a80b3c7411e8f3e906766a48df444b889620ca9c7c033007a3caa951c20704fd00c626b8030a31f463c3f187e51b0d463e6f187eb1b1538160f5938f341537ee30e862922b135a670292888dc332c46fb8dfb269e35a21eec42317150f66911918f0dc2215c072849307ba081cb7a86010bee5f741ec8ae90bee0eec23e43d98c0217dc35d85f72dea0eec37084932dea081c1ee870515d21b8424992232dea0f6442b80e5280a463c13c85f70c02194cbee847b2546146c2db925f06d66492beed24b0d825e7ab85cacb0166300ab72d41305ad52e63f698b2a80b1b8410388572446071495185e927734a5413f52a38dc2124c1ec96f50aa1463e3708601318a679a8b9c56320bd43be0218103307d402e1699639299120161f79535100a24da7c3c5572ccd245e1fe98cd122e539a77ec06304f62ba2764c2a922213b1678e99031fe53b063158edf0cf13aa6877823d2015393e9218a732c9d39269ac991b2fba5c2a719c6c33131258e4b18e329a9b5a1c9ac82ee9a4b45cc7c383ef231d2f761fd8f6e946b4bdc17749ab9a9a2f720afc15f05d914661fc8621003d0df628c8ec906fa012473696e5029611241538efd0f611f4e23996e48a331f140e385190fa648d43e281c7081e62923e9c5190bca103c2aa45e583a61f3c7798e310a5a101428945198d3e07fc11081d30f8a071c3e7922d1de648d4c6d92a31c610df634f94b906fa18b428c922d1d9218a475482a705961f4c077827b043e26ac1f497830bc926ae0e987cf0cf215443258e770a291f4e1be8519245a087c986949e8bcb392411d8e4e8a330df43e987c50a3226acc3445199de61f140e392351c610df676283e906fa1a7c0ff81c706f20884045949f146a3bcc2f48ea9054e281c76085e50a323492760c1d30f9e39dc2884a358d3e07fc76282210116527c37483e906f252447648041146a4ee415382b733223b0422498dea773399c9dc4ec58d3e07fc1108e3b80923b122f2c7c5038e5244a6c8ef30bca38c26a6ce3b06023532750c3fd0be217b475046fb8fa61f043e686fb280968f62498267092968ee12b8220b47345948bd84d720815ed612d97b4839b07240e691e48a17142c3ea4b7d940e305c2c48b7ca2af46d47b98a2722ad21be2ac886eb46f022c20f5a09a25a1dcc89858f3824263ccd0482e5138d68d60c684c0b467380456a5a31aece0d3a211c6cd0d5a108ab64c2c505dd08aed12822b051a1f343e496c8b45f184c505822eb45b21d46e85a2ba3ee27f2acbc7112b2d68a653795fd2e21472e8e59544b44f119c9b05175a2ea1432d12c021002208ac51f5a238c6a563250bc4eb142d68864e89358a78f0ae49e35a1d92c205bcd0e43a58c5a19e2155c2ab021a0e92d0fc3f92b253a6e31380331d35687692a807e8063) (q (ReplayFast.packedGroup 6 0x93e12782fd04fd093e65f8b5116f632f417e8ac3049e5fbc47e892511f224c4660835d060232541718c99198663541a587810ee622921aeccbf16a22dec65e82fd1586093cbf788fd124a23e44988c8906ba330a5bdccc10fc22fd465a8b7b060e32225fac2fd158603543658bf486bb5a5c1ae4bf599864ffc5fa4ca384f2328a5bdc2fd15864a845fa836303ba330c64c80b31bb61ab465d936f2b76169c6584b678116636217ec26d21d10bde17e8b7b05ee2d9a17ec30305fa3352874d0e916a20c2466052638d5a0d5cbca4d119a22560c71551d98d5a4c7a874c27704da328a82bd47b06f141569b482f084bf097c13f4563a0aa158c82b9052986b30d456d50e384923e2a831d25b23b13e6683182491f31318e20788a88637498c18d818118c5417ecd2827e93b7276c11e824921c541562b1905f20a6133c82a4e51add600cc72850e3a04643a426890e2aa5f59ecb6687732a2e08f4a9790e0ad9b2e6411e952f21b95aee1ec94e13239142e7d2845b213d071e0e3850aacc3071cb3056a3838e68aab47c1c72d1d59be0e398f293fb071c4fe529f838e4a7a50dc1c7143559460e39a00a2eb071c8ba4e6f838e39bab20c1c72e294c9e0e3932692fb071c4be464f838e193ab0bc1c733d91ca60e38728abb7071ccdc558b838e67baac2c1c72bb5542e0e399c09e87071c7a154dd838e59baa4ac1c72929160e0e385828cb3071c32c54a1838e650a970c1c725c1457e0e3915ea24b071c892414f838e053a8e4c1c72391279e0e389e6a93f071cca44a4b838e292aa26c1c7326d4e760e3958aa67f071cc9a5025838e4092999c1c732a54c8e0e3990ea603071c9914121838e04828a4c1c7229147960e3972c9f3f071c7cf468f838e1a3a349c1c70d252d260e38b48a193071c8f250af838e585a843c1c7215d3f0e0e393009efb071c9994e37838e4cfa034c1c700d1388e0e390c894d7071c7e149f7838e27da489c1c71225171e0e385c693e3071c4f842df838e0b7a4f4c1c713d127960e389e493b3071c4ec49d5838e27524e5c1c7139504060e381009393071c4e44997838e265a4e3c1c7138d1c8e0e38722938b071c4e249bd838e26f22e6c1c70b9926d60e389b48e4b071c39249ad838e26b22e4c1c70b91269e0e389a6933b071c4ce497f838e25fa3eac1c70fa9075e0e381d693e7060c4f949b387fa59024d5c1c73405268e20e958c8d53035470240b5816a02747349a3b046902d605a8e69013a08d413696f8816b071cc34871d0e3602d44d989f4816b61a43a6862d1cd202d435441ef83e207bc3f846a9838e56c4b5d81c10396576c8ea40b5838e18b433b956930d21c6c38e874d29a239a404e80ad06760b2cad8823504b60d8cb5a87d50fae1fc413680c714d602d42c085b1182e2e041bc905b0d5a26ac4d18d3a816b071c3a698691cd256c404e823506c619dc38e871b04b61f543f8826d018e18b4a68956914d61124b5a82cb07d20a9c4758c1717020de471b905b026a3df405a86a91d9a421a535c4070bb6111e77984468c1f29aca26860f2b0a388a8f9cc451aca379c584939919593b0e2738ec2a2df071cb6680212fa930860598c20a297078c9ce513d87ee63c289bd9992e1d37560ef8b9296c7052c5b196a30e9a414a5b1cdd5176a62d45b14dd5826604d467f4dbf9baa36fa3a5c1c709fa1d2a87cd8a932d53d0626f84e120a53c46a79923b25ed3c0ec7c836a84530fa41144ef3a86e6314d1e4ee988d260f2761c4e520a53a7e317889c9d3b5944a5b4e739ce60914124914a9ce740341238fd095571b647a0991c8f4f164c3bf888712621ab43d34807a26e10b234fc71109ae043ca85432183920c821bfc24922790dee1bb995a86f30de4774992e86f3651c5e74267900e283a11cc1c704ce676a0eac9611092247415c877309d21e643a041c795560dfc1bd81c70472075434f81ff04420eec2fc8233008e149c1bc8e5b86d65b4a555c239038e075434f81ff0442011c293810329411f3e424891d2b2d1796c2b85fb293907562f287cf03aa2aaa60ec62716f30b0c8b74aab8bca39cc1248e9f1e051f3ea4382388bcb08e431781c72b19074e60e8b791789071e11c85e503a6103477987cf0806144c0e345e59556179434f81ff2942040c1104aab8bca534c11c47c58c4651b22f2c5e500e20754a4f85e500e219dc78845e58bca396a0e3c1c71c61179611c840f0bca071e3e28239038e48d4206840f1e2127ee4fd8aab23e539f623290f89cd7018ca094239a9ba08e434d8ec3015a3a721bec4490d7d08e611c80ad04923a7211cc23906fa39ac1238e7cb0a759340a44ec3b0a639ca09ec10d02793a761228e9d1d85615638f949cb0a70df411c55d584d2646caea585189fa53c2be3c2ad29115ed63b99514aefb091c11d9022a16342c4bbe57ad87fa296a8e2c4fd23890ec62b283b0a5730ea444a87f9112e24743a185f12571471625e802130a144de2ab84c0a22f445c89b5173aa922cb22b1d1730ac613a426891c49b4f369c7955261a5766314c3a92608b970e442e54b23b22e2aec2c78b22a163091c85849a993524142bc4d6db20512d765ae8225168d5dee3668254aeab18fc1f88666ae57523c2fb8684ada311cc06350f9aef62274008801321f1110e31188c5125a5b42051c0a317aa) (ReplayFast.packedGroup 6 0x16fc22498231dc611acc0f8ef8833f39d404b819f07d23b2ccd086350b5a1ecc7458eff2952482c72e879f00260fd477a8ed930a23bbc2298ef9295a2c4a229c4d108a63b8c2338b128f67025c765863517fe067a3cfce5d07fa3bfa2d6c19f07d216b404b8f050e0627d22d6c2491ce911767349174833f067c73a80971d963a2c2d68ef903361e7cc358e751df2066c3cf80970b8a17042e187b308ba316c62c854930f5117673a8ef90336025c2e085c311d255346258c6d1dc61174c3d8f0530ee478443f47b38336025c31a85c50b8616fc62e8c6f079e3b6459f889d008e397463282b302e204dc4538ef5109a1034b758efe8f3f025c31a85c50b82170c2df879f075e1ecc62e89c118e231bc21896ab27dd1ece77c80970c6a17142e194d11dde134462b88e918c11e7e2e285c10b7e30ec62095bb187d16b62d68471162516b604b86351d1648142d680471dea3974c1586f9a9a23bba2d6c0972922397474594cf30ee3bfc76c861d0967015472b419f9cea025c0cf8ecb3342577c20184011cba3bfc77a802f0296170c2df82a724b6212c3bc817711ca151a0cfced9012e3b2c97f844909663bfc1e288a3114223c445788b130463c1477184651df2067cad58ebe8967025c97f8449009a170491694871dea397415988a311421ff447888af1162608c7828ee308ca3be40cf8ebf059619ac0dd8eef1d6e131475a419f8b8216fc0cf879f0b59110e38082b31c290eae38c811509650e6e1fb861b07510b064579824856717142e19810812f32fc7858e750736025c1598eef05823b2c2758cc085833c2c65f8e750736025c0258473077a0edc3178eff058237c474542c18b8a138c77a989f0802397476c959f30750ace26984d71d961f4c7454097873632fc73a80971e0a3c2c1598ecb05823bbcc1988c5125a231c44f88cf109a1c44239804b0b820ef41db89830c5e0fa4b388eff078a256c7458ed91d7e1014cf58e5d2a3a3ada160c39b197e39d41598ecb08e6012c2e285c10b8616fc73e889d076e17fc1608e0f1c3e386c25b86f885830acc765839b197e39d4239804b113a18bc77f83b71e1617142e182c11c161524c258ef4858348fc239804b076e23a464492c1196a15a409181f10b990ace1cd8f0b012e3c1430f8cbf1cea170402082b31dde0b041d58893243232f4771846d0f650b061598eef0892113477183b1047e3a9a159c0410b8260cc49e967108863a2c15982c11d6e25a475f439b9e16025c7828ef91bda0e6c7658457306a23c444b8a4c87373be46f680971e0a3c2c3cc8cbf1cea17142e1804b1be23a2c476889d076e18bc1618eff07363bd4c4f84011cba3b64c1d80552df50e6e1cd88e11db2101472e48ed889211a44768ee291c31dc42e185bf07fa150447188e1122a24bc39e4df1997e3c6c73a4ded9e1632fc73a84e91e363a2a2f2c4010bc932fe04b8b1384923c124c1c5c50b8616fc0168ded1bea23a46f847b38aca37ca380c5c50b8653f2229c0930b8a1704229981b21d10e6e2e185bf07e21dc474883c483632c4c65f40979e1606c44c180971d9618941f48e75007627349878ee31dde1a2c1cd846b1df21ecc77f862b1caa1becbc5866d0e021c8c309439b87d218944e68ee30d165b7c1cd409793060fa40d88f0b012e103420784011cea3bfc72e8ed9078a229c450884d115e22c4aae983b1d1522c6224846730463b8a04bc98303623c2c73a8ef5012e11242338471075e3b8c77c982309b622c43fe88f1306643a47778e6d1d15025e77a863313063c2cb5c8ee3223a1dd41f485c30b7e150446f9219012e548c753511d89c655747454d038e46457c96684ff0ace1f524c1cd0313063b2a70ace95043a394a4c1c9831e16189492788ab09ca3be470a8e8b1306493c78586251156134c4e6911d1dde44949b492cb1db14da6be8949ca5970fb41f792b99dfe087c72e51258e0a1bf438191251dfe0fb476c524f836239d288ec9831a0606c47858e751d963bd431284df1155260e4c18ee29c2b340c4c181b11c2a3c2a874c5c10b7e114cc0f4e4b912e066cc274e159cea3b8c765862509d622aa681c98303623c2c3198e751dc6340ca568ef89a0717042df8453304622c447898571d1613a4c0f498383623c2c73a8983344e3b2a4c1ccd507373bfc3d98ef908d63b5c1cd84eb09a63a2ca058eee873700ec1cd8ed9130621244cd49838b8616fc3fe88e330663bbc8e28ef50ee20fdc2a047b38076260c3d9889a99ab1a2cc4248ab889e608c455955a9987189495c439b87da0e6c589d24f07890f1e1e38e5c837b189ca9b41b19e1606c40de8b12998339dc7454b138d7e1124237847708ea3a9c7718ecb1df2025c2729219112629323dcc3ed078906f6a698ecb0e063bfc0d88ea71e1601040de8ee3012e22d43d9c84d133506f613d846f018d06c6a168109015a1a6c3dc85c50b8206c40de87b319861afc237922319822c4c9568e14998709bca164cc1afe20424436934a997f1884a7d43c78b8a170c02a83ef078d32f6226982499770bac0334cb59d124b02658c50b2105328eb6c8d030d62349a64cd2450689325688e955099134b2c25d4bf5a99e2bf25bdc7731c96266a5a8c7c9318e215a561c9592942459a1a8c35119cd2296aa089ba86bb10c4c8e424f849e33045a883091945))) (q (ReplayFast.packedGroup 6 0xbac0eb48c78f0a1f52458c0490422058c92189c720012286cf885528fa71f4c4cb802111420482457c09d284122b6943887b281a5dea455d06f20e1229e50d82208e9f1c84163874e8dc71b8cb0748a3a35241448ad93c71eed228612c8230913f145c89c48978a2e5ecc29648398aca2bf2410d1fb2fdd20460698e04900709ec00a8a048ffb09340e78a0a8fa7096cb6d437baefa40ba04bc09706f506de04b81b68123025c04844a1812e12823c8c0970f211eee04b92ae8f73025c9e847b3812e48723cfc0972d891c0604b94808df3025c9e94605812e20e20dfc097037d17b604b88028b8b025c41045c3812e1eea2e0c09712a516fe04b890e8b5b025c48645a3812e24222b6c0472409159633b94cc8a87103cbe144538e063b0202fc05f282511064669564879b0dbc1a783cd205a40d21e6c36f069e168a160d65f06dd028e1e6827b2d721a2cb6f80a3082a018c229981521563a1400a827901120b0422083e70a8615942b8850705bd15969db898e8a87058c95a83c78da20de2160d6b90d165b7c20a90ab14a63b5c24783cf058262441b581f51f3e51a2160c02133f20b021e2d5931fb9028e13d83cd08124eac229868b0dfa005413c80a3038a07d424c87ed078e1102051c0850d160224b34836b08124eac76b83c526be51a409480a31355114e1e6868b04f600542b6854308a610249d5827901120dbc1b595fb24da0ce4149976f01465a3c2a485bc88a71a2c85596b90a8616ec2de8565252a09bcc6290bd2d6e21d41bc43cdad721a2cb6f8e851dae106420f83cd0ada114c16f85438ad616ea229c0670a0648943b3848f197654840eb43cdad721a2cb6f84190dfa3b5c13c8705083e42ac1e684530a920dbc1b582d323a60c8c99144538d165ae4b6f841f2e4209ecb5c868b2dbe10641e6870504f2107c28b90ab067628242a783cf0a0662541b382a722ae36749338e291bea383c58c8d6f016e261a1e6d6b90d165b7c20c8ed704f2107ca4e868b06d651a489f43c7928217842a496bf06d50f16b0b954487575dbca7042c19c625bf4bd1421d8c0a4cdc5988d8d15ee4ebc14188f9036a346a0d8cde5160e31046c387df1a1206d4832419f833e379462085a51b9d067ebff8c3d1ba5040631689c50c25025e0cf8101012e0b04cd78eca812f06c477a839f02020f1420380970c5a192c57e86788203087476c8eff020206c477a84531d960fec0cf809707563bbc27e985530a212fc7458a83343a3b3407784491d110eae1e38e8b079a0aa49f094f70755150615c816f021e1344a534453833e025c025844388024e92080ce5d03623bd40cf80431dfe110c10e80971db2102403185411d16258442188c508a63bbc27e98512a86048c09381010119150671d819e895b042c8594443812e0b0472e94911d950f1e26a982112910b0677a81b1878e39740d882c109c20fe40b88442878f06c410f8eff02e606c416084e1007e170c2df83f710220e6a160c21d1db23b2c0d8819f012e170c2df94d90c6a012c77c84dd05820fa42028e5d02e2150c46f889d29a6476c90c84491e0a609477141b19d1606c40cf83c50092025c2e085c31cda3b2ca6c95df2ac2668497f84691cba3be47718f051dde100c0a58449098a3b9c77f82a710865baa1e2c21d1db106c60d88e8b1cee067a0d8c3c502ee06c21e2c3c5257106c61e281b100820f1c77744438b8616fc4089458878f170c2df84c70a8617042e188df11c6231444b84ab0bda0ea21e2c3f70b8616fc77784c728b2225c47187790a810ace38186be843b0acc10e819f012e3b2c77783c50bf218c43168f051dfe0fb43dc88a10fea22bc4498cbd2be23b8c22b8e7f1df10f1604b821d0df10ace15982c1812e18d4ac6819e8567067c02580970c6a0fa415984111dfe0b041e242b3833e012c04b86351cba0acc160d4d3240a476c4508f0508920b04771421d843a3bd40cf83c70096025ca4893a5088639741f488ad113e0aca1e3c3c71d95087625684cb1d1608741d583cc895b0f1c76584ad119222bc221c097033e536477c86350b8a534c8ed84431e09087646488af118e227c1e3819f012e171410e956129b218d47828ef923b6110eab18ee2843b1c0474a821d078a110c767421d87e60fc4729821d1d9d12b62e085c3303a0eac256810b033e025c7458049029a0b2475b43c7878e13543cf85ad07551e7e74583cd833e025c75b82c924a50f1e1e688930fea0f1a1e6c0970b8a17042e185ad303a0eac25684ab0006002408585ed0be21c2c1d483cd07da0fbc453884d0f3e391c7268e630592422a3cfce8b1a0a0a9c9f045ad918e227c1e3c7b9078e087c77f445389aa60720d8c3f92571067e0cf81b1012e56ac74541b19d7e091473a419f9cea067c01d85c10b7e16b4782845b03623be42738e4b19a106c60cf85ad1e0a188404b84531dde1c7c73a85c50b821e7c77f81b11db21ecc77a84e107ee22ac77198bd1d5e159470683cf1b991ece2d68f050f3e3bfc0d88ed9012e114c7778e75033e116c310871f073e170c2df985109fa049c757898b1dc611f44e68dfd07d2176c2ee8fc2836339d40cf803b07da06c23cfc09708a63b7477745ad88a63bbc75c809688a739d40cf809709aa607446487fd115e23bc44b89551e0a114c526844f1dc61a2c85544538b82) (q (ReplayFast.packedGroup 6 0x57ac07e81050136489cb508727135517661fa904e805b10049b085e90bb246a4200802c8bd3100427e99308bb310049cb802d076a17dc1db800f07ca13f41248fec8b5b236c2d642f5a98e17dca7042d18fba1762159c2c52c29039e4868c17170229a450340ab85763b2200bc2d105ea17a40f980890dfa1fb400b80e701561adc8578a5281570b4417a85e903e60acc04480e7038a0704c0a80170156294ebb38a5281573b5c742886d002a18c4c24952332fe02ac64a4a53869e34bccbb46db9c020b5cb238ad4878f1afcbe597d12f890bd615980171cca062a00bc01705a248340738017252a0bd435f85e906d6028c0e2985b0dfa1fb474284152d3a16ec9bf850724bd0bd600b9a1105664a5400a80e708e211ac2d8836b082a0bd435b85e90fda1bf435a81c3038a4ce4c2d94dd25ee5134c938c35147a0de217ac01705664a541b5836f01ce11c420a85b108d66844168827f2f965f449118089043253b417a8eb3078e48d40e186db0a0e415c61a8a3c8db74a7428882c109810f1e044836b0f7e1f0494e9a2505825dba00bc2b3252a0b4400a981504fe021410c85e10bc61efc3e081c3038a582c1b582691f3a6894ab48a3b0c66005c1e342d181ce1074cc1841f05a2605423885e9038a1fb4711826f2d72616c515886685a34a54159827f0db60acc43f929504fe488c00a8e6505a268342f085e329a61efc3de81c1038a1afcab497cb06d6050c05583af25160ce4b9b92ee85a3062c159c0e70116107c6998471191d039e34d870305664a54073808b28c634cc0f887bf0b0211c423b85b1082e5d4c338932f2fa2399428892cd09825cdc16082d123c60d3c818973c81cf0acc94a87030c5655a435d97bf0d16294c23885b104fe292c91180e7043e072c0e281d1228a399491a818b0f7e0dacb60851094a71c0c31586bb2ad24a542f181c5149709fc10d86ce94574bdc2838f108cf3513439196128a1b645c59185a51565104611c867881bb1434bf5840d0c5e0ef4a6080bd23b61044201804b1e36041407e8d3304ee086c16981fb024200acce18a2b01ba38c425f81c9235a15e42b18b7d2ae128d6810823f20cd1436286804b2ecd282ec7691a5099246e2286c0152fd61034025862f2da258ac4f2960d246e606450592950ce2050c30791ad2f321034201862f2e6e38c464e850c941748dcb158a05043628fc3e48a7f06d6291c1694a05847209fa4f2c04b1dd11e2e3c5836a8c3f187c3a087430f321c448d249db8f3244aa4b9d60d246e28fa1a3d4a7109600241a349558c661a2c4aa8973246653ca1d2c2390749273673289c98dfa1c14a6e415b863e56c4a1386090546587c009815b14d648da39dc73b20a506a62d381a926b923b62b489c8827723b409d8b34938333740849550933b28ecafd498b880e0e924c3c04912fe66b24c1c2bd014525ce233863310fe256ea3982de92ab09bc43f4953ac9e084c7274949a4860f9c3298a348f3746dc3cd91b8927b468c8d984d72095243e0ab967282bf08440af490d992e49c464942258b2e2ed207cc181044a03e247ac6ad0b8237545c9836111e24e8c3da937291e316945da486784720882143c15703c601dc14345c1927a314c59b85c1060e30122e0d86d121a314c4788c4b0eae1f8447a92a104d60d8c5f88c230d9a034c112825310ce0ddc2e0878118a923d64788c4b18a62cdc29588f5189d23c649e88f130d9243613c8c5091e3243461c8c53166e09e4628890b11e12436629890f04f224322b8c5712c81243659b8c5118a62524627890d155e14f447a4949b07224f6629890f985e0c2459b490d966e314c1848277185d24263208b7a91eb5aa4478c26b17e123be25f964f24b904ee09a813b16c123a647492c31eae13847bd48ed826a04dc60148e99e4e3cbc2638f2c91c318645bc48df8ee200f41618eed2a0e21242f8891d29b5231e267958090730e1ca6e467781662ce2339c721059262fa06fc27b01c2037c4ce4565803264ca032c06528290fce78e83f31fc5126e79182471e2d0b5602e849a847315943398677047209ec00a88390a5a146c16a87ed246a17840e181c50b622bf437f920b08ca292c007801310ae182426097dc85ab2e9416a99d4907320e457e867712e608e43818d5090732bf413786730cee08e438183b52b1a11fcc6293668d67189ca35466f8c463bb43cc86b28acb112441c423995fa19cc33b866f04f6005437f87072416004c2b2933f047115964f2930109fe231a11cc677047223b447486730cee1594905801300222fd4232962d04de1c1c37f8279245a1c0c337827b002a237c4cf8c9d2c722d6a46fc9cb046223822b2c2390e0e1bfc33986770cde09ec00a88df0aca23b6a28855091d319dc2a848e3af3e28ecaa845658aca09ec00a866f0cee19cc37f870711be09bc13c922d0e064cfcbf5847f318a276c1bc42398ce619dcac68239245a09e437f870704de159433987030cde09ec00a847f0866631430981010e4a2386169836f2da508e613787070dfe09e433986770e0619bc13d80152c5a2fd4905846500222aacc2d991d0a06267c11c8e5a91bf56842b948cf807a233a2b9c9e7260227940a184ff0ae5233e776884b104e210c46282c32766620c2c9923c919b22a40218ae92c5623d44d348c9a19a431426b901a85d7) (ReplayFast.packedGroup 6 0x6592611d5d114211fae3f59456977b1b44a2485629777022c1f48219043e011478d8bbd02920a3c61186bf014609e4c8e826f0b0617745dd4c2385960a9c2248c931d9a45648ae8bf12299243e1568c2286a711cc1a948cf899e233a294c51f121d0a1e29482868ebb1864bda468f84ae39ba2bac68f0ae914263ae8ffc8247048c28442158c0e085246dc7e911b528ae9128a2a85eb101417a498b8c96262a2b2c00f0ac907be13d81ee839b07040e646918dfe1a425dfc1d1177d0f4e00d83d29c471a4c30941fb83f659ba2c1cee10b0506de2c681b69c3f003cce14579ac4615e23c8c6ed0f21386ec37913a9a9b0a346a64e1587d268a2707c063336932a61538ca897933d048e14bbf8386542a5dec0453432087c10c8f1b306e614c20482c50292046cac480150a9e5c243e387cd177a0fa4ac48ee105960a9c13c826b070a50ac2c186bf092610c4235860f18e22f245df90e7047a40125e4d007047a43aa5dfc7732eb62fc48474bbd83ea5984a32931a9777459c5384bb9851a0bb25dac36f176a0daa2b3c7050dfa1c8c260856726012ed619182d2853b0a741738126972722641d3915c971718741884b6397922c225a7ce651d661fb437e89c4959b512c4b045678ace13fc16f45098a124b1c0404aa9938a6122355d4e126b2019a212c0b701722a8c55b8aa915761aac3ed8424952702cc56648f581722aba478c0b701722ae21eec36325410a0ec149794825f0a0c9d781b5025e23e2138c0b3266a4c649ee422584e22ee45df822511e223d413883dd03da2ee47078bbb263e1b341368b4e91eb2efc70786ad177523c670783dd172609c45dc8bbf17762a4c1ab940717690f761388bb9177e08941388bb9177e383c5dd8277152607ac356976b23b21ed48518773177907861b081e10b3e1ab48ec87b5320109c61ee92a10b8209c4c008e0f152623c45dd8bbf0fb61ab4059936f17160d8c5b143dd9c1e38545df4271977e383c5dd88f50b822d8c4788e0f17762efc3ed92a104e20d8c1ee8b4e91e32efc47885c09c2b23d45dd4e0f84f209ec549826f30e5383611e96849c17380c9338d9b1726363cbbc8c9e9c0b0154a374d5fae76357a6fec04d2cc137d61cb816f0e4d37ce1358216913b152400b46558c6651cc16f87050dfa09e413786550c66557444e800f042e0b9ca6e82d306dd37c635f87050dfa18cc13c826f2aba2274a60800f0022011ca1588671dae3a1410b8a730e920b4c6f6c36f19b917662ec90449bab0274b7c449b893609241228f509b9f42d4a874dcd8c4e188c8df4d9d85720adc8174d2f8eea42da1cdc61b0735346ecc69082860b58c4b658b6d060a2f92668c3e931113306cae9156997f47c49a288da997b31f41848b4099774f7cbb29288996f25649349166996b07d40eb42158bee180410a990c9943180c1f24c9d8f8e4b9c17882c5293d053eb7b814e992f4804836904109c645ea64ac6ff0201324e02080391fa9263e770898e991300e478e4c71808200e47ed4c6d8b6e11ea630c03d2e5131761a7836f0ce5200e31a8721100503e6943887b01f1316e80f90c71e6131662378c8f018d312e0cc85c098735ebc11d82451f6d270e0e298088ce7312c4e18c39080a103ca4391290432534c7e383e9225a448c3c9907900722fc4bad91310ce6479a4e1cc531f8e312c61c912f01164b3c4e14c5584324202629c0ad2aa1312e8178c39080a103c1f494871895314663a84950e3e1c840954c4ba2521e4c6254c3f85ae30fa627d1d50e99312e8969123057200f4b314c3fa19e68ca219c43318e930e661c94a905ae3804a438c3db4122b5261cc047295230bebb3814a8f9f1f3c7764c2390d2480c16d921f001266f2602d147048e5dc216ac06305a92ffe35f9550979337ac6f18c452702379a3c9c77922591cf64248845123a1fe439e85eb0cce1e5c3c98bc897eb189c15d8775291a3a6a5f9cee129352fc615d87732cc52f2631d863d0f712e9634187b896fb496cb318e5116f30c049ca4b61881a0e96aa783a494d3192c5344b5d8ee6330a59cc64b08210076007801d00365b9c53246518ca21a1a1cdc3f7319a4fb41cd4b378e5a6672598cbc917b216345f145878b0e389a591c021344a0a8a589c62b08212bf617389a4956705bc5ae42fd8d961b3417e8bf319424bcc65b4aafb3261702555c74d2d32414a53fc90105a62b524aac1f712a929a6203962094a718042fc841093c709accb98ad4936b207c8a54997a54e26d246dc7e50fbe390a393d0e31f1608f481145e997ca379c03b8b288b6b522c7764591b0261552280d9e1275106267b9996d2369032682691a51ee646d40c491b88187012c28080c318c60322280c1030191049e3ea8323132d0326064804b240a049a064c04b31c2031c081810501924e5c1a985491282179c3de92052ece580cb7394f5327e38da064c2a706a60324a62802d01de278a093c3530192531401681270296031c07791c128ce1644cdb43bd826a2dc2093d4c10bf6322426085011d12049c5354353819216ea0b2d0511c02414c81799d920910326063804b2c0603240259205077a5b8ca7a810501fa09ec2ff923f27d64e5c53589ab0bd201a4015809f06a64dfc2da816505ca0b4c1b68d2f25420d3c651912e8bd3531411040c9809650e406380c92dce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58e232ec24d1bf61bec7a983e914562994ad382b910862b549018bbb230e4234330865d19da0bfc1024bbbaa6a42741f6908296cf284c8fc49bd942626f25aec6cb0fce503a53cc2a70df63d4c1f482b91455299637d8f5307d22994533cee1282529961358f53043209e41f486fb1ea65934bae8a1314ce573c53295cf1bf65d74ad3884910ee247442182b907022b541868a7f2b2e0b5c16c921306c659f479d94c90e165f448b891a72a8e57bc8f54a678df60fa47a988a9142629bc2aa8b4f1cd208d4bcf4a65a6da13ac3b991591076112435f989294575f94bae4a1387d21bec4668f5293d757bc5bd48ad94760b5a37dc6fb04ee22b237dd8591aaa1f0450989eb26a61bea509cf5302063bccbcf49eb88d6323a456cf53020622b408489bd9e76597411e8a78915b3d4c08186fb14de0fa42a888ad132226b6a17979e9323627453848ad9ea6040cae246fb87d21554537468797c256c485b460da37e09247dc442384624b6ca7943e18cb65cecc4390a0879b190431f90928527075c4d69a3483df188cbc641e78c66053601483ba80e70cfcb41834e805309dc014808b191e09ec03994d3083268dc05e80bf0c1a5f2c0a682211c1e09b407e810527e50536647827b1cca01cca69842306d602fcbb38f1b03cd01ce211827b1cca5f44be58c8f089200a404583e9021209dc0a681ef346e10641f0972106d60cfc87e94e500e6471c7b38c3913d613945ae41ef829a323c13d8e6502120ebc13b81ef06de0d144c841ef84ee0dacbb3414d8116323c136827726ae108c13d860d2f9604240a6863308ce07bc3d197bf0d764ca4ce6836f05260a344de81f1079905360458c8f04da09dcc2f842304f63994be580290d3668dc20c847b07c2032c2a797210fe20f3c28194690faa6234cb8801100425a1c97399f5029a0d7c504973c884709ecbe58c8f0052022c34d858108d611c423b9a3708320f8413b851704da153c3f883cf0a061a1c11087d503fe2744140877d04f631b4b17878d067e1bec2118cbf2746221471f8cc9115a35da211cdb5194a36c42118d5c8df74b4c9848da3127636e21f0c08b113a07c499743cd8c1e596a17ec3af0a125d020f7c27b0c66534c43f847126ae6712014c02907c25fe2014c27b011618ac1f08e5514261afc01499cd0382072c9ab975f04ee25f4a6981e7879a4462014c27b0c565efc1f08e55142662acbe886bf005245240f78a67043609dc3f88017113a1034cb3847b25e202fc5248a2a80531efc01483e1068a299437d827b04da395450998ab040e5f4432d869b23ae2d9c81781e704f6320c98595c105fa5d625b3c3e10295299613d83e11caa284c35f801726a611dc5dd4a138c124aa23acca0b06f10f8613d8e6504f61afc3ac847507c26844509827706d629943df93530a9e5a1c27f8a2a94cb09ecc55875934221afc3158475017e02f4bdf8a1304ee5f44306914914421fc42a492f114570de478d8a08942709dc04587591cb6005c37d827b0c5609b435f80bd017e0f84c5582072fa218341b587f1229228aca848a6b0382072c19095852e851d661f086fb04f662ac35f862b2f7e183472a97cb021209dc10d829381164d5c1b595fb319e0b141498b6714262994b0381ef0056387c86843e184f63994315810904f65f2c04583e126ae65fc35f844907d22eec13b833f1832100c3ac4c198116662420b4bbb8c56042413d97cb01164d5ccbf86bf08920fa42068277067e1d621f0c27b0d7e02fcbb3827b1cc90f7e1ef83e10c0660b25c9c64b162519263248b1296ab379c1848d88966309ec5aa8ca70612332a571c225193e0c2465940e784f6039c5384aaf823a50ca549c5a71b9523d687c97ba8a2b2abc47a8a92825704ac34594371ad2395435f84192bc210c4235808501125dbc28a90010832105413f89410432504428b86bf08920fa40c58bbb15c60d7c2fe8b31172658ca598cb31060e38d47134b93ad520bea571c0ab333d009e1a0802715c514566b4812b0d7e11ac2188449286e145413f4ae3ad52324228ac94107d2183ca33999e878b0e1413f412b9ad21a6c24a849301ca1b740c58e552fa21afc20a841901125dbc28a847715c6124c20a85150f92348400a83c502552b8e5dd814a878b16c4bd298a28257519cbfd8493082a14542c085170892106419d87cd092a0744a1b83e902565cdcb9f82c104320bcc66b836317260f14546830115ca2b8c5708aeb26422a9a5c9cb93049e38ac71784231ae52e4e82c975b20250f16bfd9163078a41643b981fd1726212a1e2cb3b078a0c040598c1899af4e0c56a8a8b19ae02cc1e24cd7816634b2095c4930d8a1f3424a81d1002a04ac17882d306de12ec56a983919ad145624986c50f9a12540e881c527de4a9423d8f4d0a9e1454c50973705a6240456a835f19af335c5458a3919b13abe22480c722cd3a9e66b8ad49ad318cc43f9329092532eea1f8cbb1ad13a56c7d8be49d2309ac12747018e02247a745c76722912a3654e8aa1151a108c5434e89a802093a73fd35d2c7e4d5273ac59f016662e2737c6012c31398e5b58b2f0b3e2dc272ed64b048e434a505ca0b32d1396e20b80dd0839394e0108ed49c9f09ec00a8a411466070c9d4854e9c9b4864725c4512ccd391e26d84c9234938de21a847c86ff0dfc7e4407380e6) (q (ReplayFast.packedGroup 6 0xe6694a826b1c620e62062ca5d067a086c06f862d2a9e184c390990d14ea4a5413582352bba012c0624a75867a08e45388adb170202dc35794c31fe9297610f823901be105c4fa4a298bc2178c3df972e90bb173cb17916114ea217452e8a2894eb2e8c0f08b32937326e4bcf4a5d83c22cb2514cbe71b2e2d62508cb9f17462e5c5cd920925364ac228cca8522e62d02226d07321f644148878053089a14624c5d07d20ea131c83d494ba16e56445f04447a16e52c45f04287a9a2117206fc4470472262c1d282870c5a037c00a894b0e42104c1f48b61067a112452e494b886625c2223c74d088e18b4ad983a508260fa476e8b610472262c19e828708922844165894a94230cf46e7494b9146086c5148058888f0cf414383a516c2111c23e84130169111e22383a50ce208e44c5862d25a2264c390871b0e9a02a493092bb06c61fc499344479dba2d8411c898b067a0a1c22384808dff51fc3aa8d3a8cdb64345ad46118d9628422e1c0d50d964a049ad40df8e9a0a1c19e83a5081a19c42e1985f090209ec4c5821f0c5a53443a48e6930de1c6cc4c854f1756176c06f45c3874a19c413d898b043e0a1c31680bf01fa09b413b821b0e9201be30486112b223c6c6278f03039201ba1d1d4d10a9e39a47194287874a0a1c2de840d129618b41d186ff196d0e8e33683a3002a170a143c33d081a252c14389590dff0e8c06344259e36313a143c5db067a0e8c99f828704b6031cbcf4287850e0e8c50242878746252c2098407081a0fa4316865b1db61bfc13592a129a21d34ad9833b05960d8c063821b054e1094658926f00a62bec0b78a75050d2bee7cb8f8d14623e4a37fc6ff25310e8e13b894b08261034316821b07461d7ead9875e874700a407783e91a722ad41bc8f7722b6427c1d19782956b09ec3578b8094fb4efc7bb4a779eaa05bc81b4a61b2f2153a2e1ce690b852976241821b14ba29848c497e7213d298676682a9047e3bcc8564a5d80b2456a514cecd15061d3c6ce4a118fc21bda4a5c3e9129628445148d9d1d9928a64a5833d0c5a53546e795512792027402498eb04da5812508ca110826101c20683e90c5a45347aa80550c46395c81b94d504360162508c94b067a10341f4915b0dce44ba4a5c33d081a0fa4316874f1422456c4a5910e942318b43a78413080e103410d8a1100b33d5484190fb00660b6c15480591a3528461f4874d136b0a9c76648d7b3f21b4408f9068917f13ac6d3488b81e206823d2c4210f49220605986ad276a3a423d1c9b512bd128663387a3163638b4250812f1c4912865e68e2b09420c246d444a19c5a222c5e68c6706c21e8c58d80b303ba4a841b1826b1ae2093c0c08781275a034c2508881106a20740d0816701e9222e688874d02964c2c829481981c207c4ac29661008a559a3d1cbcd04ee36a41848e2a8f2b5624a15475b9cfe5d1c2ac93a08e2b46f48d388cf236904ee09d96a520a50f7e27e83de8e0f3d04c8346e194fa0cda31ecf95047a40722f6c0632bb50cc6a9e8a77066117263d1836a8b871c1c64a459fa96624e455a455f8c5e100c59c449faf26364424f82791bed127e6fc97931b2208943748301060e350c67f826b05c61b82244cf4f225a0ff4894432386460d9a1ffcd0114310dc6163874c868f040c457433d8472399218cc76d0c7a541a143c16f07d208e42038fd300aa395ca378623063109f678c816f057253941f48fd9083e08e41438fd70996307413e83199fc239947ef42879fb23c640b782b907d219d414384e31fc21c7c7598fdf0f8a086c7d1428782de0fa460e94d11fc109f63118171068e5d220bec1dd24ea4a1473a412f8b3e04ba04bc27d01160fa4038844906f2446457d82870432593c147976f063236ac5cb8d9f1b4a1d5c36580d503c61f84514808f251a206440a881d11ae22ec494945d0912515437b867d0c2e05f404b85a3049e0dcc1158d5a82fb122438a855f02f90c66b2783710fd2506c19e8a61179e3874708815701aa1b2c98993fb251a18fc40a881b103a22ec2f6888b125212249a294550cfa0cec30b93bb144a1d6c6b983190b850cf63f4837106122f045e386cb251a1d5c40d881d0b86222c494934528aa1e545e84287843202240458015051e5dbc19e95e10f9a1f04204964505e509f6224837922320a9c13e828706ea011cc4e85510a365d2a143d89d0aa20a1a1bad64d115200540468a2117aa018cc314287a8c6021c04180e10f7e4afc21a8a1084fb44640388379325a0ffc127828715f6021c0f8808306ea154469985b104fa36946d58d81172e22fc6cf427d97522f3c70e8e111c5e31a40ab827d1c410dd63b2816331421724508428787fe093c366837901a62974143849f06e929766d58d8114ba2e5a1ffc26d20ae2bec1438dab1b022e5c6cf83ff1b490a1e5d48bcf1c3a38441438dd097530c245d48bc703722f0257dcb1d152e0c2457d452f8a5e374a63ac2191ea530e62fc86090d1631d24decbbb1de626f260cd53d00e632625ddc65d04de19745328a130df629bc7a983e9137a6314454942b2de23f3423e870913223bda53cc44920d5197632e8a2b94ca1bec13f465d9ea608644de824d14261bec7a983e914f219746fd8c9316ce07f442192031776461c846921500a2504c4548a2b0492551a515d5731cca) (ReplayFast.packedGroup 6 0x178a279cc63284112ae4b5836a889b1de4602443d824240ca214d78513a9109ebba920a82b3044c01780930c4e07f442287f90eba37c423884490c660564c2b852723824114007801309fa328496041598ee6189c0fe88450ff21d74421921907d210044bb91850bde17c4216858d29ad045e0488928822737c42248093074a00bc31381fd108a1fe4424891d10864864319869b02263a643b985f30be21c34387829b0cc61d0421583e90fb61b2cc2b8e870f71044e6f8844901260e94017862703fa210c90c9203072611c434d8113093a065c826904f081a5acc381800f04361284a4d8dbd20221bcc82287f32a6a283c491891f02b21b3416d8117250e06d42ae98ba832f01347364113874a00bc31381fd1092247442188c52432024c6f88471089218cc213922d30ae0fa42008efb236a469c8c3855912ca1f2c463871100aa10a425581130d061dbc0cb84f2884f413c20683df94a662121d2c633291e00da05dc40107bd00de7bc8df107ea11c401b8f2b09d23dca01bcdf107ea519c1d2847108ce02ec2138f2b1ee600dc7b744279eda3ca44678f6a817737c423a83f528ce189c1d2847108ce112428b80bb1eda3ca40cd95cb1e8a08f4b9b8f3d26961a344a38a1881773dcc79580931e26519c31381fd109623cc4098827108648640cd80bb2b963d1cb9b8557085216bc2d5879710151096527822087eb0e94319985708020fa49168df108e2119c2248f790072189c15d81fd1086212490c891d07ea3d947b18f5f0ee6024ca8385ef0be210b474c858d0e7d0fd601c8bf11ee90e966f884751e390e662ab8426853718744bb85f10e850a1e1fa8e5084fb0b5c169836329910616110826d29e504de09b873a8203460c88491a3236642641568a3081b75cec0558ad481974f5425f82ce818b641c383915d09c640da052d4cf246902862038ef280df1a5c367406b830a032a011c21f0c5a086c050874f00d60a1c3af83791cd21d24a6880db05960e94338833d07d2008c06f836b014a03bc136823526e20a6c0e5935700de012c05f905b156a29c2037c2a70c5a086c06f802b00de01442af905b2efe23a2052c3a5067a0284080806b047218b410d874f050e1d7c5c083791cd2534406d82cb054e0fa401180df0cb6281461a80c5077e157c052905b14ae1abc76680b504fa3e42143c1f9035a5b1c17689ed06d50406050806b074a008c10d964f035a18b406f874d05961d2414383350a12157c0e4804f016a040219ad4d10e921c6c28841018c5a19c4781406b887a09ac1d2867104ee005419e862d04720cd421e855f014209ac1d2867101be09dc00a8387252a0cf41f4862d0e9e008c11c821b0cb639a4c868971020208d471180cb092201ac5db936680d71c7c1c28277252a0cec05680c72c1a48e4224806b03ae05ec7188c5b16760e64212905b13c21ab45ef443d81be09dc00a83a5067a008c316841729a21174b7c80c501be4a540508023182609ac1b182312bb90e661cc8be6884b2cf421e439996b22f8c5508be917ae148cb5440dba852304c33640a1814218b421240a184722ffc06f80a1252a0cf413580db2d350cd620883cf1cd2284206dc33d01be18b42af94d113ae1132050c62d2b66044411c80df0c5a196c4fa94d10e9239a410f821b0e3664340508417077e036cb3585112ea6029206dc239067a028424085810c5a044410d8e69321a1d2438e802301be2f84b4d96d30a3a09b411b88db0f522b6c19a817b20c9028631680df0222157c143833d1cd2008c3eb826d332d008e3168011004256cc3a69739073208e431680232b6639a40508011043e037c1d284171d3e578414387492a9e14643eb826d01b62eac3f886928a33008c04e809b0f1511367188be0887b146459f439981be09dc05080230c5a0a1c73487d68557373c073d5912aa10286316864b0556008c21f821b0c261c84c8680a1067a157c10f80df01ce0e642268e3714e249cc4ac843d0b75113604e8a5714090e66072946316e62eaa073c0230c9618b4309823904361c84c868b8108220f3c8fb871b0e3a0cf42af80190022037c32d8a070fe238c43ea971f121a552456d894b2ab229ac71b80e68557028411c862d043e0efc00c80df0cb624cccbc82ab04da0e640e98b81121a2964503439981b62eac699809b013e02f470d85ba855708e400c893332f202841df865b014b074c56d8b810d9656d445d891f24121bdc3f48d3a814318b406f82390046192c10f855f08220fa419e826b04ee0e6400c89331422086c15590e50d22027405280a10d2a2f841e28387038d0aae52e817714a2373ca5f979f0e9e027c22680c708920aacad589a894a302747e68a51044929767bb8249047e464478e4a118c26388c38e8721070e54e41198dce8733192c135843f0c5a10441e7827701be4a5410d833d004608e406f862d07311f5e10d862d0ebe03143eb823904fe50dc10f8adb1702074c36580d504722e0406f865b2b12305c89b994527fe4cc45d147d7867a086c11c80df0c5a4a5413583999c62252c3a783c5321a5a8c8fb89c726cd031652e96f9018a297419e80df0732553c11c827f286e18b4a68821b043e0cf406f872f0cb6104430983af0e3a1c6c3af874d15b62e040e986cb01aa5544bcf833b05964c9c89b87d70fe24bf460b8d091421))) (q (ReplayFast.packedGroup 6 0x1154901944907d2541ca69826688ab2444acc998a88830a9c31984410c3a0b6c22a884303fa00e4a698ff688ab480c50794ef2315110632084db0e2656642c242adab56145c0ad91bd0c4e1104aaf973b055a46d415d82c509b64434a4482db125a24d4434884d24525412220c15b251e2e641e5c09d2bf20882156d1bd2e7655e2133c001007250f4cde4101810204041338f1b33425124a8b426784ce056c4d0426782b601348d7909923666684165866b0376468c88482a905b628c4c06918310d6101490395191ee104060408101058a2aba080c081009a099c736872f02960a9c0ad82ad02020884193c4051c750ab606194d308e611a41568327213a44348d3919b05b6133c4374327864e41cc883910f0bea4412193c6190ee60c9c84b9095099e110446343278ee61864487858d125a1e6446391a8855b426c8da910b0c4e46948db91990c821c4c1ca8a2f0cfa39e2133c72f0102056c133866b01560ab488690731f7a441c30c87730c8200e41ca87112eb6535c5bd81fd07d2210ca2488410d3a443a156c15b0cd60ab484e8ff3234e0b6c9e742ad855a3982133c081054e056c133800100723e947de8ff305b648a442899bc84cf189c153815b03fa21143fc8267221a41cc7de998b07d25124124910e84cf0a9c31381fd1086056c13389a1054e056ca24862703fa210c4349203064e427416d8a2f141e469c2f29186864f189c0fe8843121e66ec7d24267a35e243c84c415b8c5e48b40ad82a705960b1406e948704ce42647b891b322123a6c16d88432406283cd0a918284cf521c1339a17064d0f2631399f303f90c9e1938f351e8e3d8478e82db0072283ca659504864f1dd4019862703fa212c40683272f1e4232193c62703fa212443b884b101a05dcbc78e932201099ea438f792142444401982db0abe462c133978e861b0acc055415b861a056a189c7752a2d0c36011922d2b362abc0558c8282b719ac916804d2132468c011948723663dc474d884310d228bc5b740e78a4a2dc205ac6350e9d020609c915b01ce020486180b5054e0adc88a815b055243ea05ac08121860c4c05a8313061a0c9c78d9036864f04b47aa803300b237ec04090c326da28ec53b838106210c4e040834721850c3609c915b048e445216ece692b2104e602c813926da0204861828b8d1a2724afb413982724454b9a828b05ba0c4c421920300b24564186808121860424a16958f049a68ec84180432eb648541f48d36861b0204861810900660c32189c05922b2020486181091bf607f4b75830d992622bc7aa413985160b7402c8081218604246fd81392b4e07f481b92cf192504e604090c305160c7c87d82dd15aa0d8c02c91591bf6210c42287f9061a1ba409c86390cc50c3604090c3021201648ac95a904fe457412b890f21050b7604090c3056e0aa488a831f21f50a2e02c91590102430c34681092fe24e9cab98947192609bcd1d908305160aecad4915c85175d6c1f488a885130cb419382ce82731a3437496c304de17ac00c92c907d20f8c4de4091abfa26f202cc21f0512008c8ae80910c02192c32680588123086c04840e784923f52048cf550046457474d88432432480c04090c3012217e42fd828922b6420c029867500b2039c126826d04060b6416d90fb04923f54b0695b1259e58e415040e78102430cc6282352b22454400c84551fa901668418f551d36210c901915b0102430c8a680592a6a0934b4980e681233d54019828922b6008c8ae80811d8e104410d83e92106014ca808f0f28de3a6c0f1915502d6210c20387f52406453468d864507960f24a9a82dd278a0364432809102710a2604086f12185020611f915b0476445404080230e06457431382bb2f962c4c10d821f07d2420c7aa946d1d3629dc0bb884322aa480c2038d1b06020b6c56a82c521f509ce16589f6810308fc8ad823b222a0204318874f21f60aa48ac94d122a61c6408a95ab206e2584421884b10d22034c06828b06260dac73282730b5d02068ac8dfb047644548ae936d05762b541449083044202044888919121e213487d95a70a4502068ac908322ba08fc8ad998b137a018c9b68dfb0c82198c37483e9061a454c15d823b222a088cbe897cb0d0a53841f1808122aa593cc8d868321f6243c348c92d0a8d1a0e162898504fa229c13f4547921e0b6ca4488730a6a0c3a186d1590c8208fc15d8dfb047644543e79037058a43ec487858d05b621cc488892d061a0c3c33188c703ca0a0a144d15926da457415d8ad51bf608ec88a82191eaa5bac4218849108a21a448e87f90eba453403686570a8e454cacb9037058a43ec144957d05b20c4c10b867f84d60daa2a3c23f22b645749b6915904323d5434182bb2dd621143fc875d229a212448e884b11ca203456a867f1d32151c1f4841f0bd613f437484bf2fa264622a3d15904323d546fd823b26b225d427791552e22602c0bb807f280e151a33fd1591bf617c4750867e8d07456415d96eb108a1fe43ae914d109224740198dfb29ae5dcc2f88ea122a619fe333915507d225d2338c029031518b63ba8177061d17beaa782168b5f0b6416d908329e608648a68a1d1ea916ae3b5876f0ee61eca2c6c713121e19fa144d15d0e2243ecc6181150511157616c830a8a470b1481b451d815a5e7a284c5e11386) (q (ReplayFast.packedGroup 6 0x449c15380332e9225dc5bc828687c3103c7a794d31f8e00bc2009123081a44b41f48bf1076e44c20c2c15905fa032c00280810802103c20683e9009a061401483b703165d9c13c834e876f18cc1f08748830b061431a95b329a20adc12391bb1eee462488791a900662df20acc2fd010200140658159076e091c89591290ce63d3c0ac83b707ea18d41f495b329a2553c3a690f3224e0a9c26281770c4600cc3e281fd1046210c4258869101a603403e82d900a2085c135837887eb06144ed913082b32734b5c8029002e18cc02694d307ea109c0ac84398e06062a0acc1112e76088420e80610cae48acb9b8a0b02b2161cbde4427939a0134a4397670b410fd64e694d30c660b3c2d0870333450f8638e871b05be5f421e4c4050442018432b92f72446085a1dbc111225e061431a8749030a46dc8d8804d0e3e1c748d484c5076e4a5453643b7931e183a17ec081000a0bf41db4115822a25e21dbd55f022255440268473316e17e42de85bb018e518c40c8e771dc21ef493e98a2864f1c2c3a442fd81020014065840f2abe0d4caa840cb81020014026852701965542156c2191431032e065804d0a4e615c2fc922d1b9e0d1c475822081970c9c15680cb33420bf48958799289244ba193c2ad0196668489882fda8920612065c0cb055b557c15697c281975124cd0804d019619cc89491310eea5acc2448dea819766840658247237d032e465804d01965acccd0973b2b0e46d2065c0cb0cb60a6e1108dcf068e5542133cdcf2c0a55420c2c79d0f35032e10c99a1030a636c2d082cf023a013490585f90bee099c06599a1059e047402695893359032e2d082cf0196502443882572bcd099e1db920b0bee149c133829b14160ab62399550853739746e8426780da2c841f18435335905667a791292262449c3888bf4800b020400281131e3605620cbc7731ee90566c2b85f9009a149cac48f1f2f3d044e04080050202099c0a5980f29a6086cad5840f07ea100402682a7058a0a6cc0794d32abe04b40ac8ff3236a466c089819733650566313803303fa21143fc82ad02b21d748be42adacf654547f1429ba31646f48888ff7233e015401996eb0126210ca5a8e6d2355099e04080050202086cad5814b1e360a9c200840f07d201341138b992f3e095c0e68ef3318a4cb413385f9260611fc736857f0b6e17742c180ef33565734124967b12ed099eac48f1e844f2e6431f8c1f231106361af965a8203001410c80050102086c03081011de246bc1f481f7009a3dc420e8657031a1a6c319955f002e46b44aa861d245656ac8d9973b1d3638d439e418dab5602040028101043646bc8d886171ee23bc41f4812d23665cec01982bb1d36541c18c8849108a24743fc85eb031a17c414d873f0f221e6446884ec831b1c4435694d680c30184036841c830b048cb9d4101ab56040428b821b2e75040608083e90a2e07dc02683b70a5a146c0a4811f1ca64a7459087bf08ca1782091c62f0c9a104208dc62f0821040608082190a2e56ac091851b2a06013428b8e310292046cac48e6d1dc24a5428d840325ee52e40c285f9075a3c7c0c69223217a11120c6d2f70a2e38c440c93b8830b0134cf581f70e5a061412b98c52545061632b81f70f15048e0fb8517009a048cc2b93032a06100c1e799eb029239b4ac4811902363c4417e9a3b319e19fa091c1f70a2e01340918e530291048e3178517009a048c94a99eb2b12490c4e8818534762dd41d693772f3d048ecf581492486274408c811b030a68141358cb48203145c026810104361d3445980da8203086c16282cb054e557c34d82190676048c080910d236a3dd438984db17e9040630c82c5054e557c10c81010cce25dc48a8f471ee6247438984db1d310406153821902021ba42f594d3031a2462080c2a729a6040449a818d909a5bac644899a820318fc2f8955f0c661a6c0fb804d1d32136c080955d230a047cbe897bf00da10e401541239ef246f4019817712ee5bac30e83110c76212c422880d0ff201fcbef85ea82031324723955f23510016040815b020256ac002909d1d2e428430c877102460aec56a8221058a41cc389818d213e557c84d84db0e7a16140fe95ef00721014a5e8fa4831b56ac00290a102b642743b882bb15aa0b1483987130442048c026818d099239b484b418d8576056c84e8585049257bc1938fa4824700140ad909d07fa3cd41f8908d00c60fa4ad590a10ee2013415d8ad5058a089c08f9857084e048c2ff818d1436686a113c2bb07fa3cd41f48771212e13241e480391c763e92002d5ab0a2e056c15682670c3a052c15382c52e760884002911105b611041f083e907e2462cc8482268883444416d870b1206047c96084ef2c9e089c69f8669080a462a113cd4b0a6a2e0a002c2c5054e187402680050e26443c11f8249215a3ef40819236800b145cb9d8641099e162c2208a232eb61fe40028039109e241412682270cf61a9422a44cf8c8224b449a892f240621343fc90630cc6001401c921710820934113867b0d42115686f95911fe911061f4874309b64cac2a3910f221611cc1248fbc84cf0ab4ad5851702b6557cb9d82212d72099c3358ad5141615e415d91b9233e55b48d54267aabe0a9c16282672372442c30c890f0d22432a133c2c5054e18cc32084412222) (ReplayFast.packedGroup 6 0x9ca1dbc705064663f413c806304f6005435b86b5253e42bc088433d8e0a0c8c03195db2a86538434496bb1d0a43bc23585e10b050c8e137833d0e0608849ac832307710cf6381841f10ce018432a42bd8e06088415e85f70776141c15e82791d0a17dc16f94d102210af6283870304f6088403198fd0e0a09e416f872313d20af4855941317690c8e283833d0e0a601c36c827904de1f541919a20867b0cf4162924304de53ca19ec2790a0e166c16f8631176909ce9b0827300ce09bc1dc4273a6c209e4c4e83791dae3acc062419d949a57c41fb8fef1f2a154426a84fd1fd904463e487bd0f8e018435b827b002a0dac5da899f0f0e08e4088806104f6019c7358dac8223086432b82131ea62dd2030c27b0d36018438186fd0e0a09e4139833d076e195c4f883d500ce1df40448409002e230c0ce833b29ba38c41ff828f06f2281c93390c102210ffe0a48bb4833b0edc030833d0cae019c20480170e0a27c41ea827304de1bf40ce847729ba38c4167969f1f6906761db8061067a195c0338409002e1c141ea8273054e1bf435b8449215e38c40ce43b780c209cc19e86030e06106410c83b707c21adc35a827b002a36b4919808923aa47b461743e19d660b3a1dbc27906d601843818419010a022413d80152ab21ad419e8603043236b43e38273076e0b14ac496c306710ede030870304f61adc35a827904e60cf4301841904321bf46d98dad002a48ccc648b4f05a612fc1bc8c35141211dc696433d84e6018413c826f0e0a1bf435a86b704f600543098725138a0b4c167833d00ce0214044955906d64aac3ca8338867b018413987050dfa1ad435b827b002a184c4e28725059e1c0c13c826f043265c4919899f06d509ce35a86b704f6005438187050dfa3df4030827904e6019c044833d0e4a0dbc1db9233149236b420486430db50ede13c8b5a867b09cc35a86b704f6005413c866c84e71ad435b827b002a1c0c38286fd1efa018413c826f07d2112410c841932e2195c9198a73133e0dbc1a291e325b101861db806104e6103c2d683af08e20cf41f0427380c211c4b5c80170b5e16b49a5867304f20cfa030c27300c2103c2d6827908e20dbcb5c836b269622743f6839f000a1ad435b8e4f0dfa51348e0837880c30ebc23896b9073e1ad435b827b002a005c2d7934b00c20014013808507fe5a822d7c703075e11d423896b90d6a1adc13d86fd0e0a0edc13c85ad081e005410c86790eb248cc6398f43321916b603082790b59018623896b92696018413c836b067e0f822d6c4710c1e16b42d7834f225516be2d683b7331116b6307806108ea11c435a86b704f60dbc7278c351fe1018611c96b9075e1adc13d801508ea1ad403082208b3709bca7986fd0e0a254a2c6d9cb27520714c2d42738c661d3c139802680c31c1437e8061083a195c1378613042e1c94921961b1dc90f2620083c88b17601c5c9822089f7274497b4341a892009a0c6d30515a5009e01389cd05a613ec13c8703069e062e1b78c3c804f273416986330d7e55a423a80272ff23372013c6bf08e221fc31997bf139a0b4c23a9569031613ec6f68cdd2c762504b2d826b12ae0d0473189630bfa14ec013418b8d7e11d423886332ad25efc43f89cd05a613ec0c58cdd2c7606320c5c02912820dbc0c54587abde541a2c2c7030441160e13d88a90a425b0cbdb44fb8b06240415384fb2b49160e27d82a72b4a478c1cf8113289113ee15386fd0e0a3df405544afa8ce41348dc91a503df189c3e741bf8c4e07ba0b3c181037d00c630c84d7021e1c44161983b006223843e78843108a1f640b38769118a1fe425884af0cca1dfc27d863b0b59132626584c920a515e688b902e8a8f13fc98045258a4a3d7479384e31eb114ce8308f4131d114c645f96e88a4b3d047c24523a302134c8c5449780a636f42039098807f3fd41cf926f24e62564224803f025a07b41f483a9142e57a429998031fde4714011841883db0e7c94886210c36008c8dd41b9a4e658d403ad27300ea06e410f8225043657340bb88a11aa106e610f97972ace086c538964f037101d6939849703da26f413d8a711c0636fcc96926701c2215c6cc8d9b0d8a01d2276d5cd07f62e6224bd27309da559c4c8849689db26f4c968a7089b7493485144cf844a04d42e044c5aeae1bca244c2d32c72509490944559a9e1ab46a944459b8e397c6bf4441a522008c7bf4439884e0914124905b2b562f8488f84c72269109e8e68249147906e6112827b03722b8c6ff8d9b1c0e37bc0f287e923e2405c99241b9861236646c981b91b1d0fd6164874c85fb101c2a494b882235cec6dd404d939a00a421c94d3030a2734aaf804d067a0444207973b1c5e39048ee853117d1044602681852abe2734319833d2d72044417e841d2e7608842d080610cae38bc915948514150cf64a09a3085fb10043199303139a00a4088804d03161ad42a792ed2ece166a0c2c185139a061417e9a092262557c89583e11c5e136c89442fd80521c0c19e818a830b19cc7a783e9030a44a40bb82fd0806008c10d913120ee51ba17ec6731e9e05dc3c98be8830b44bc3398f4f07d21034200912d224600cc5f884272261056606583e9000a020417e8159081a103c20081851e9e44b489183e1225e0fd4213c6350c7e56cca68874d21e6)))) (q (q (ReplayFast.packedGroup 6 0x17041128383011202149138ecd02660c0c57c8d9506b6060c9884383960235f47f983030612161a1a8c0fb343208e40c4807304f6005435b86b500c222a438286fd043209e4c46865924662dd20c4c0fb00e6062411c9a1913790626381807314de18cc1f483bb01f703ec11c83e900e63d4ca56807304720cf4b8c832307d23d4ca5e8ec5031227348e7834502de0e921a2c11106450cf64d98f6107e23dd2191c3e92b8e032c2ec8f2a82230ae40cd84e9104a3bb207dc32300c209e481583450a2e0444191806104f209bc1cf80cb08ea11c423386b50c6609ec34d833d06a203ec5818af71582079406c9133111a2214556888301f21d6c576934b16090d4613d801532764ea462381c303325e44520836e81f709ec1918061022209e419e839f019611d407d90f528863c7207dc27b064601840888279067a078c1cf80cb08ea44cc3ef8885250e03ec191806104de0d4207dc0b3288603ea1a8c23917de30ec7849314867b2ecc5488ba717221f7c19e434582220c8c03082790e0a0e7c065847104f644dc2f08a91174e2e448c7833d81aa342459a43239be20446381808100ce1c1437e811108923b3415389f705bf0a9ca3380ab3226047414e411184f6031c03984191bf6044404042739fc63c747f9992b296d044613c8111054e5762088c0730222461c7f98f7500aa3b3405b925682231bf4382807304f600543748ecd27c221143fc85eb0cca53e431c986715521dcc9d5953280e709cc19182a702220fa420080811d9a01cc08883e904e61004204806732be0184742806d33963b5c759833d0646489437e870513d216cc4a382df25ee1414153827b04de5f0404094f3018e622c66e959309d6134c64e9048867b04440308ed704e601cc2038e8508121004033806d1d66672ccaf8323054e32ec660433381463372088c073300e161403995fd0bee09cca478e850ca6018c13d9843064609e416f833302220b5a199c0732a9e57f2191c273064618cc200948f06650c8e03982730646019c2048279325a2d6a191c23913ee01cc139865700da4894c0392f732be672c03085051dae09bc37e870504f20b7ca7989d106460cf47008ad534120d141a885b314110cf613d80c72ad6190c2d98a7908350cce0399807325a019c2939449001e004c97c802680e701cc10c827300e610242a8964f0e0a09cc36c8073031609e413d806330861024a6e8b5b176a5b920c5c4090faa140c2f6407384720884139807326b2140c11c826f0e0a09e42cd82df259253cc35b86330c62062c5da818b05ae380456a9a092d025f3a0c5c6572c421b6413d8c9d018e3372039c70504e61004033827900c209ec13794f30316031ca72806128e618c40398331854e0dbccb1407384f60184a3986310c2a1b6413984070f8e1a249648ed708020fa43748331014615d40399a0915aa0b3c14691d30f1e04b4cb0856b066636ac7178df9161a06a463443338f5e56542f5433184f627ec03080c70db209cc20383cf0802616c06681c503a20bc41408331097e153c9d485810b76497c1b5833f0af24484d04812d0b823824a0b8d6a866309ec4fd8273080e018434d9119051a0dac19f9a09161a093c6d588591ae50c8e9738366831709cc200806704de53cc20386d9259209e40308ed70faa0b9c19186310316028c19883e123c60cca0c5d85b03960ce419e836f23ae0d140c5433d86d60b3a191c2730802019c13794f30db21f5417392c900c21b04345985b03960ce41e782d904f23b5c1e883e904f600548578323018e57ec19f85bb29ca0f848f190bf0a2a3e3a199c34518790c8e13980610d821a2c1e783d127d216342a742f585ae168215ed8272bfd09ce19182bd00c23a1413992f707ce018c4334273857a018474286fd002e09cc381870505ea660c20f82792a4651ccb5c985b0396211c9be833f0b710bd615e80611dae09ec0638323002e09cc38182f5066651cc31883b706790cce15e806106460bd476b801704e60ccc3188383076f16f446b827914d90e0e030827b018e005c381833da19e16742de833c86670af4030832305ea1c14742827b018e1bf400b83e904e61c0c37495230d821a2c737985b039607140e88219108e0e2c19f976f2e8a639c1c18ac320fe31c488d98df22810c8e15e83cf0e06005c030827304f63b5c75980c70b7a32ec19182790db50c8e76b827b2aba09e419e8a6d067e0c8c368922f06650cf66868b0d1f950c8e536833f2a7e1b4215ec2730e0609ec37e8705057a4d64191833d00ce018c85796e50b410cf615e86fd2d725f2419e83d92a850cf615e93590b090c8e2fb86330d550af6139827904f60af4b27858500c60c8c31896e516b50c8e15e858500c609eca0986fd0e0a09cc38190af23aa168215ec70304de1c1437e827304f208642cd980729e60ee4d1086b70c6618c4964876505be0af4072857130b50af6b8882bd04f64ddc93596871abe43da15ec2d72f9e30fa139c27300c209ec063827300c20cf413c83b72c9e028c1918405002e01c413d82bc876f0cf413980611d0a028c1918089080a005c031807104f600541f3985b04f207140e88bd5204a0edc15eca712f4e0af21dbc28f2796504219ec219064509ce191821906465eac13942bd95b629c450387eb23f909ce1db833d057a0c8c031827b2826) (q (ReplayFast.packedGroup 6 0x2e446ac9687051a360c616902b0eae14ac0ab831d1b0e054c6c2877f0b264b742df415381d21d5cb98819326be127411198c509f215f446a85b110b6092cb1a40fb81ea1ab405380e9169a0c241ab939b166903a65a680f50d9a362c5d881e524c65bfa057c0a716ea1f1c3be87c9169a02bcb43828d1a9a0bc417796ff03a207fc07a86ad01d2362c5d881e506ae674a07ac05b2e2d03a63ec86ad01d20d5c42f81af33a503a66c18757297612646bf40af969a1df402d80af01d22d541848d59269e5bfa074cd8b1bce32b4a188d64815f2e445d794311711029e0538b75041602bc07a815301f61f34b6440af96ea082c05380e9051e5ad4136947b00b60a34512821501f648e416593cd023602bc2a892c1084d054e5ba80a714a603a4105823701ea50ec07d81d12d9d029e5ba820b04422dd4053817b041605f407d8a25046e054a0bec26d115105ee105828f04da088402f80452c162ee441b87cd287622a411b40a796ea082c147826d28f6180436f822f014e0884038805f008a5384b9182ed177228fc16282c92fc255cc7398445180a5bfc3b98d8b06b62c220a9cb75014e082c147826d0442504c022997b2ba103d65ba824d01d251ec1058a53043e008c11b82cf1c920d54315862f01e9029e5ba820b01f62894074826d28f6016cb7f8153014e2ec45c88a91175e2e248f781e9114a1e043b9973282a7016c5aa8ceb2dfe2dd451280a70d5a40bc0b78153088a1b94c8d97e1046e55cc95d86011ea20b541f2415382a6214cb8641538d96362c6c18d59136e1d5c38040fb96ea082c074826d01f6054c1109629008e57440af805d0f9a0a34a1d953b046d054e105824d039e294c317990d25ae0d5207dc0fb16ea082cb5a826d28f62dd414780af0aa2146c9608875058e0bbc11087bf0f9a537446684391fb23e6426a8ff881f72dd4105828f2d6a51ec01180af0aa26012074c0e92bb103d65ba82d9115642c479b8035014e41dc1018855101a539c2a8868681d32dd4105826d11520884ac4802323a5028e5a695d916ea082c05180a786764062051c5cf16ea51ec290805b327663bc0f0999a80b708e4030827b16ea0b641378b4d014e58d40748af71722078c051981300b635fa051c0a301d2360c6c58b910a5609ec57b80a72c6a09bc5a689ff2e0903a6053963504de2d34051827b2e1a03a48c797050a4202dc40840e984f65c340f480a72c6a2dd41378b4d0472018416c981316ee016e36980d30472018413d86e9016e4ec440a92871176250c129938703fe016c32282090446480c48882211d1a3eb4a7c95e2814f09ec05380e92e1a02cccf48309166903a6053827b21e9029eaec80a30472018413d8b75014e362c57b8b911b0614ac0ab80e9231e5c143548d7f04de2d34a94837701a63634616827b15ee05f4b3f8d591b0a35341ae40e98146360c5c8815704f62bdc0f195d9047201845ba826f30265ac45a68d7f185a0ddc06986d301d253fc30288651036250c74180f481d330b40bd8183030236146ac85b1051a0ce4c628500814f576411c806104f62dd4b8680a704de1fb4c098b4d16ee54a438495f501a61b4c36a8815103a0aac94381530676250c9ba81ff0fca0bbc1468d64814f09ecb8680a3231e5c14290881104de2d32051c23900c209ec5ba947b2bb22d34b4380a32e1a034c0539813231e3aac5bf89b8814f09ec051970d16ea51ec5a6964f03fe490c0308cf728a2145c5bb93152b5a219421088ff103a2634afa9705015a5cdc05380b72c69029e2d8847e81472dd4aec968728f62d34b2781ff04f62bdc5c88d5903c6028c6bf931510ca20d40578c2d16fe02cc0c081350341028e030823930265c145ba95d92d0e356413d8af71b1636343c0834b150202ba039c63100c256a4be58f0280c31c0c03080a700e6647405196b930f1028e3828061014e01cc36c849903a250dc13d80151872647405184490d6e119c4de808101d25f4c3018ecd054e4aa416f40e9a56e084c53940a381f6029c039991d04f6005461c86c12d7218c462c8c9316020c0a030c0a700e650dc9648073014e1b6424c81d104f6005461c991d0146112435b8467324e26f40408ecd04f2018469540a3814e062403986d9093203a413d991d01f6028cb5c80670666504a0c4c0730db2647413d86bd057a019a07dc07307d24d844de40a38c16029c039991d01f618c4181946704f62c0428a80a305ad03ee03980a704f6005461c86c0814f272405387032e7606240398351082a37ac13d80a70e060624b9d8b091b8e03ec038835b04f2362a1adc1e913764d049464351814e1c0cb9d818901f601c413d827904de37c40308d8b1bd62c24656813391224d044dd40a781f668640408239031201cc13d86e91bf6029c0998c9306a2299c37e87050432018476d8d0306062c348bc852313d640e4c45958907650d4607d9a190266324c053808104720624039827b0dd21c1437e827904325374a338ecd08920c0c28a8b0d05ae4a0c160856686073f8c7f98bf11fed04ce053827b10d9029e07d827b014e031c02180c100c222a2053c35101f66864040818900e609ec37e8279026617dc2fd863106623b3453c8eaf0152029c8e588a913063064c7a413381f609e410c83513432324c11c8081031201c4039827b002a3a044ad91670f8e) (ReplayFast.packedGroup 6 0x1abca418ff482e31544b27837882a7003c06f8ff3108a1fe4a518fe310962264421886904323e944a883a102a60114c2a8fed0376052c7de82a71051054e20480df1fe606740074141805a087c7f9802d004a3fbc09fc00f1fee189402082bb13361a8c42188491fc62474204810f12ea13f47d2890f01f712fc7de402d804a3fbc007839f1e3a00d40b78f95005a3fccb3c80fb027e56acc208ff7060602ac6618ecd14c611248e2949d1dae49ea09fc00f006a3fc409195ab1fed048e15d84e5198503ee7f98f1d001e3f1c15b8a270d463f8c0918ff109ca133407d8ff682473fcc007839f2cf23c747e382b727b621143fc85eb0dd21a8c7f18a270dce11240918a6329065542091c449293a471430485fb0d7249ea016c02d1fdd043e7fb800f073e3fb45319580805b037c7fb8e9b109224740078629073e39c40168fbd2f8e298c5f98fe302ea013610d8fa4805b037c7fb82bb15aa0b14aa8862b1f8e08e4ab4998e804b05dc78e81731f2a00947fb800f073e324c022802304323fcc7d283f707365d6c26382a723fe3fb2012c00f073e137c0bb8f1d192608647d2839b043e3fca007c00f1fde00b47ca8173001e3fbc0168f95009a3fdc2718fd5004a1dc47f994870abe3c741f98c1c804b043c7fa802d1f2a01347fb8eed1096209ca75800f1fde138c0a0810d1f7a002c424891d11ca210c90c81bd1fda3f543a087991fe239f47f584bf2e6e13bc2ab85452cce173c012410f805a3e540078fef009a3fdc776884b104e53ac2718141001604fc424891d108648643138fd5007a1a6c030877506221d043a181df0fbe0d642f9887f2c7a3fac1be842c809b008c0168f951fe60134087817b0245043e0168f9505620afc7de810f1f8d048e0918ff51faa00b47ca803d001e3fbc92d81711086212c26584dd24322034a5493a530d63fb47f88f1d0026112423283fd14b658447f580071f0d048e0168f95001e3fbc7ea94ad1fe20ae426e817b02e101367f9861d1faa18d40168f95007a003c7f783e9009a018401380290ef205cc15c83112a0e1d440bd83810c723e940b884cb2d1a1d3c6d08fec821f02d47ea404daaa23f5431a802d1f2a003c7f7874f1f7a04341588171099653447f6402d800a05647ea804d0195003e7ea81231faa3e5400780df29223fcc78e861d005a3f8c76284b2805b3e540078fd50886004cc288fed021e00b4224840102fe3fd406f8ff30c3a524478e803d057225840b78541295e05f4421884b1fe2001c0299219101a054c7d28feb300e19f4c7f417f9f2a003c06f8ff30c3a3f54a488f1d0c6a009c3a782b902de05ec14397d71fc6066420094ac801f3fdc7ea800f1fda05fc916840d1f2a3bb442188c50d3d05fe7ea8ff302fe06841538aaf29d505fe7fb81891faa02ac0bf400f9faa003c0d082a70cd653aa0d0cff71fe606247ea817f82fe3e54091c00501960564026c04d2aa1003e7ea8ff7245a1034a4396b31f2a53ac78e800f00263bb4a4d884310923f8c3fa9203123a073c25f97370e5613bc27f812302363e9431c8647283e496416c81a1054a13a492f8ff10bb615520e7c40d2d66003ca4d8fe3245a3e543138fbd004e1c4c7fa895d1fe239f47f5867d0b96048c7d241a187d2032c7ca8ff71faa06247f996b300263bb442188c50d3e3fb40d092c10c06046a0d0c3e901963e547fb8fd503123fcc7768843118a0b0c3138849123a1a7c7f6921910d213bc0d081cf1f7a043450694890602529a0e7c3e901963e547768843118a3f5442582c30d3e3fb40c48ff3299e11247fa82471f8e521c78e96b3001e526c7f18055002618bc479880d2432145cb9b8557039e3fac23284371fe25abc2da96fb0b5219342f98fa50cde2d7475d41cf8aae1cac224842129be11fc7d985b1063e0e7415241a1a99e11243178061004e119cb9b8feb0aae537cab48fb283130fa40658f951dda210c4628fd50d3e3fb432d855109fa3b140c49a191fe906260d0865b07d2032c7ca8eed108623147ea82c31092247434f8fed1fc63b141c8863f313e11241238fc703123fac2328ff10f3216d43a085f30cc219ba0c4d89f08924864313867d10821c4c7de97370aae537c0c48fb283430fa40658f951dda210c4628fd50c4e1a7c7f684e91fe239f4a568feb1fea0e4c33e81a1149e13f47d284bf0c824ef47de41a187d2032c7ca8fd509d23fc4a568ff51dda210c46286270d3e3fb473e8feb0cfa091c7e383930cb63f8c762863f10821c4cbcf8fbd03130c7c156417f807a196c1818ff711be3fbc7ea8401007a496c42188c50cb61a7c7f6972b084905f67ea81710c6a00f492d88430c3a196c038816f1cae4baca3583e91d8a4e941da801330a23fb41ca84d10fe63fc4067817f08e23fd41238ffa82f700f4004810f02f63fb40be8f1d03123fbc06f84fd1fe63b14abd41899e3a062492d92552f5905f67ea9491315a52a4a438fef1fc60fa47f987792cc505c67ea81a102e23c74a4881731fdd05c60d0817d02e23fba0d0d4a70c3a06260118ff282fb037ca578ff282f7042c08794f11fd9054e73e84651fda61ac2b684cb07d23c747f78ead005a3f8a09dc0610d7d03eec2a8fec81d31d3409d40af815e5bfa06cc37701b2375c4318604815f03d405380e90fc22d343668377015e2dd49a786ad01f6))) (q (ReplayFast.packedGroup 6 0x601a08ac03900c21ba412490432375043e11c806101f6043c1f481150102032c0238219337601845cc861d023e190403086e90cc624644268123027f569c8284123849203ea08fc06117320fa43b993a52a2d0456087839f137a01841f498fd0e121fb45cc83f7073e0184137979f318a49cc031827b01f609248d8984320a220ec030827b2362299c2a5905109fa13548d4410f822a09bc03080fb2f3e55445cc98c5043249eccdd80050c82043a08ac0610dd203ecaa88b99043266ec3208f89000a043e03086e90c3a0924566905081f7007c0309551005b013478e802d1fee007c13d8025001e0e7c0118ff301f626f41fb80631fde610c7ca82b9028a3fb4aa7868481f700b47fb801f00c2008c7f9804d1e3a5e7c10c8fa50c823fd4374800f0c520e7c1c795ed2aea112493d89590d4e244495d83b110820c7c7f687191f7901360168ff700e2007c03086e9001e18a41cf8c93004a5e7c0118ff32cf2486c7d28a3701f500b615d802d1e3a007c007804d144e043a026c02d1e3a1cbc00f86e9004a003c1cf84df09d6298c7f78f9500ce013474d8fe3108a25d45f987f907d23fccb3d85ea805b00b47f7800f05760454ba88ff2822b08e400f410f84723fca016c72f003e08e4091401f822a3fdc0078629004a0aec00f802d01de087c78e821b28d6014c7d2401f801e18a41cf8c93022a3fdc15d81fd108a1fe44248877003e00947f9967b2ea2528c1878fef1fc60b64091996e805b00b410f8f1c805b003c314839f192604547fb82bb03fa212443b891d10962264012804d2bae3f8c7f78407005a0c3c08789751f4a0b6ccb08fbc805b003c314839f192604547fb82bb03fa212c44c95d71fde00940268fe3080e047c421920305fe2e4c016800f2bae3fbc012804d1fc60e7c9e392411fda112493d91c512b1047e09f800f0c520e7c64981151fee0aec01283110eea59ec7f7821f1e3a01347f18407022a3fdc15d800f0c520e7c64981fd109221dc012830b05b2007c0268fe329e63e9416d8fbd062259ecc608b931fea091c7e382b3023d04fe0078629073e324c08a8ff7057600941c083112cf6087c08a8ff7004a003c314839f19260aec1c083110eea3fbc0fe884910ee0c2c16c967b002a007c78e804d1fc653cc2038a691726192c7d298c11fea0b6c7de82471f8e0f1415989851f2a013c99984eb0959048e7f9967b027d0456732801f001e0e7c012979f318a03ee939847d044900fec62927a803f003c1cf8c93004a00fc7f781151fc60fac00f8f9509c2516444d880f01f63ab478e401f807e3fbc00781151fc60fac00f8ff709be54c200fc1150246008c00f4123849a00fc08a8fe304323fbc7d2800f07d654d4b3b885509de13c444c8fed28b24f5426f8ff6822b00fc7f7800f0c520e7c64980fb1e3a0fe4c788f95022a137c26c84c71fee3fc47f694a52446008c7f9841f122e601c7d24115801e3fbc78e83f931e23e540129a1f12de54c41548fa51fee3ef410591ec81f700fc7f7800f043e3fcc89e8f95008a03ec10c8fa481f7003c89e8f950ef20fdc1cf8c932eb60adc1548fc733d63ef2026c3ef1c0900fe126804d04da03ec78e826b001e00fc06f840704363fdcc608fa51d36014c421920304060b6408a811f9f2a13ac1bc4115801e0e7ca4e8a6306f100fe126826d01f609ac007839f1fe659e41109a3b04163ecc5ba803f1f2a34e4007839f2cf23fcc78e8629192607f4513884310d204547fb967b14c6048c08f84fd1fe212f4c534115b0aa47b47f68fbd022a0c54ad58fc6807f3c7400786290572569cace8ecd109613ac22488991fee3b6c01f40fb801e18a4012821f0432018cc218ff31f4a3e5415c95a70c8205144218fed240613f410282db01f501367f1824d001e0e7c135804d02a626f40b8c0a72bb1007e007839f137a3fcc7f186291926009478e8273241e3ab402a8287101e007c153889b08921abca2c8ff50e721bbc7fb4153801e18a401280df043e086c7fb8f1d1f4a0aec1f7946c809b145c01283e9009a037c209821b1fee3c7424b946e809b0fa47f1800f073e324c7f9841904320c0c7d28e9d2a6a21549018899108657c49ed86af054e27dc7fa4025804a003c1cf8c930c520c1c0fe884b113205040268fee828314fc29b9458809b050402680df001e18a41cf8c93004a0c1c0fe884310d20c0410c8f1d02de3e540b8841930aa054a0b8c0df1fe60094183800f1e3a05bc7ca8629073e324c0fe884310d21fd4180855109de52ac7f1897502a73fb4c0683f51f79050602680df1fe6003c314839f1926009418381fd10962264421920306023e9411099bd141e01447f184090282054ca2c866102e209e42504153801e18a41cf8c93004a0c1c0fe884324060c047d28a0f1fc621a41d085550aa213f4b278fed1d46334cc0692a1058e3ef20a0c4092be2067433098430aa209ec13b964f17010136012967b043e00947fb87751fde59ec0078629073e324c18381fd1086480c1808f1d02de00b67ca804d04723fdc007839f283e283c31c8fe3080e2c4cc608ff5293a3fb453187fb0d621ec2012c0251fde050406f8ff3005a003c0bb815312c205f49ed4177801e05dc3d8883b02fb0a9c1548f950c863ef40229251200105de007839f02ee0184137817b868649ca0bbc4490942) (q (ReplayFast.packedGroup 6 0x67420c2c08b07d2020413d8305054e2e040a6826d01de086c1088189030a46ec7bb9a1d27b6414442282cb0ff23e0c2f5418584f609b40a68305170208440c4808b043610640c295cd047e03f40bf8f3e831327046e7810501fa52c44ee89af0599061613d8d190a2e022c10d8419170208440fb9975010209b4182814d02fa0cec0c2801f2f3e5d4c22d8243318a5ab4c69847d3396382a0c2c08b0436106410881f707d202040f6826d020a03f40bf818513520b2c024898712d225fc736809f166e25220c2c0ef02de4994b12417f813a108cce79664829b0424014817d04f60c145c080f52dc205fc00f89c1279a06141cf887f341a032c103965b004e64b41639533029a50141a2816f0645061613d802902fa2e0407a83052dc205fc9e6801f021238340c286fb0432021c04186071dbe64b4147931682ff00a413d8159020603f4a1a817f0436114cb138f1482ff088462c90b882fb17dc0be817f005204243198185020608843198109005217dc13d8305170203d4108968114260f94b43836a830b09ec00f8b8101ea1bec706989d29c105fe2fc827b04da05fc11a80210032004415581cd2b22632c119932d02fa17dc1828b812d0e061407a83e5137a0e7c31a8005306106160458bab0292153c4ce8635346d05fe2fc827b04da0aac0be85fb2f3e041408180fd04420c145c084a12b0a26a40c2817f29ea18d4c3f92c10102228c26a99b0830b08442ff85f7017a02fcaac8c0082ff09ec94781030c6e20cc1cf80c30ee6001489b8be482fb09ec13685ff0bee18bc10f862b0cea086c0be80f5170205fcb27979f020a03f40c296e707ca5dda0c2d62703ae574c176417f867663148d0847d00e905f652982aa82ef02bcaec4165820623320acc0292979030604780c082a7005402192370dc103b64fe80ed2191051618f87d2827b41a41bc412d86760cfc1a796551301016e19589d4807f122416b4039b20a134c2759048805f00bc030803f047200e40178061251e088413d88ae8073016c01c802f00c2086c8dd82472259016e017806104362e6201cc02f00c209ec11c826f04f24a3cac892cf1cd228ea017c26f00c200e4bcf812d00b602b401c806104f6373c063960d089200bc4d482cb23bd00be32d802f047e020441d84e109aa436486b985116ce0ae4766412d80b600e432d80611b9e04b4a6c827b13ca5ac4025809500c2536430789be825b18d4a6c806104f61fb44a087092df21b5c4018518812b0054aaa922680b700e4017827b00b6279411f8094823f0a9c05dc14b28cd02560308dcf073e00bc13d86e9000a5b4404a405b80b600e4030827b010220cc06384492725025680e90e121b6435433e84510cdd016e1f4803900b60e7c065827b005e0184b6889a9106607544df405b8cb6284c1f48efd005e196c11f96848073196c030827b00720274ac898d7318a180402d83e9012a086405d8dd50102284cb8886ab2ca642e402083fb29e625d42118197057607144588f331ede07bc0b240bb85ba00e204ac65b079600e202dc039013a56442fc827b00b6375413d80811d9a48e4153946728522a0a02dca550073048c0174031867a5c62017c06104f600e40179051000a55449678dce805f018405d8f77005e016c01c80810c3a00c404a909e817700bc030805b0072020432d840f292208640658f8328ce56f484f402f80c2016c01c80810c3a1ba41f480cb20a200f40178f77292208648df8909213d00be01c8081005e018401c83e90196414402d861d021e02ec84f405b80c246c401c80810c3a1ba408f8f7707fa09e4c05805b12322134b75813f056e00140ac8184823f01848d880390c3a196c3748219213e1de432086631232213409f8005053500e603086e9007246c41fb98f10ef241442f58919109a04569f08067854e052a01cc11f00720e7c13d811500ce018c2048ae8822b018408a83fb04323dda08ac11f0082196c03086e9022a46fc7c1903c823f01848c4839f007202b432d8b67008209ec3748e6720710456030803904f60514204811528be414208ac06100720e7c13d812d11465834c28403180c2187401891bf022a12cc8c441158802688c017403180c23c0428b86e91dda417442280810ff253e48c48031149e46a2087c0710cb60fa4b2583fb12ea02048d48353344646dc46791be81770184038865b012a0fa4b2583fb01020d4cd1191b7237e233c8d480bb09fa604c2a540958c821ba4566402f80c200bc01fc239173100be030810f2b9a0e7caa8800501f60924828816f057200bc374861d12c20a1c42588452312209c3fc980b236200fc0598095027a46a4cb0910e807f03ec1248061073e554400290510572043cae6816f050e4624374861d12c221143fc980b23621004425880d04de5e7cc62946b1d760144cdd9695300e108c21f8a02807303ec1248239007e043c03091bb20a23ddc1fd8039057241441cf80fb2b263b3481d84e1089249ec4ac91c5236100fe11c8115073e043c137806101f65ac4033811f049246fc01c806d04f2051420f985505fa01848d4839f04de5e7caa898c5039a0b2c23e919d0afe54941b499c68073018407d8249237600e413786e9044e5e7c01f9026828b09e402d411f87d2594c4de83f5344104561cf80610472043c07d8067022a0fa4b8889bd0b22) (ReplayFast.packedGroup 6 0xcec03c861d268a20245ca8b87108a081c6aa9659027e66b435780bd044903fe08995b7168a09dc083811280b701d411081ff04ee09b404b81130446042407f86cd04a24a1c442891f02a2012c07e8105013a5644a5886011802072402d832515060b3459795f316bd054603a938f04f6007c75281130d9a04b48dd89b72e9a0ae45c5412d84f60612083d5f3174503fe03a810904da025c13d80ff003e2e64ae681090226041c3308b56820f1874077807f10122114124813e82071ab45ac40ff80ea08841368097009603f4082809d2b2252c43008c010392016c1928a83059a2d1a070c07514f9025e04b8f1b01f5025e056839f000a2702045c023017501ae0779a1d00ad00761f4806b011607c4cbc809700ea0074a4c409780d60fa4cbc80750341022e1f4806b08a6294c03a826d32f2154c2908cd1003208d4872406b80d60fa437d992d01c201d4b8885550aa207c45d5965724861d9404b85db16a20dc41c5808a812f01d41f497110aa21d942aa81f10e9a179c13b987f0f7a022e096978680d70fa403a97110aaa0fa403a9711312e022c03a83e90df664b40708bab2cae09b46949685191e09dc2b296c703e2594cb88827b04425a5431b82bb12ea68844c394e3012e176c5a887d500d61b7450f9279146647a455940979412474c88c408b87d21becc9680e100ea2eacb2b82772d8e106c510804923a5021e2da85f30cdd020e1fb808080eb01c40418c8f00ae022c081826d04ee05f404189c12f3e0cecc628074810701c402b808b01fe020c0f8817d043e1bec0318087020e0f9404b80452cc1025e04195bb043e05f437d827b0116040c00f80ff022607c40a88e651cd21d34240847d2b165ea40c392950872025a0c3c1f10a0a176c2e6818b138a1e3c197832905990546041821f02fa1bec040811302a213f401c8277012d054694a80c5012d041e0418087043e05f437d84490116195c3b085511032146caa7946733c9021e10f817d0df6020c045810304f657f4be589ac8107022c07f8103020e021c041826d313a14842a992bf318a5eda043c27b0116040c00f817d0102044c10f8071010e020c13b826d02a21fc437d81ad140e34e448689c10d9a556450d99dd14f606745a4823d021254cc86c975121b9041e0458103020e05f410f807104f609dc13681510fe21becafe97cb138251d4bcf417d81fe0624045855503ce05f40c48103011609ec00f82192c9e14846a2417d831209dc0be8103008e0e7c045827b16b606b45c08a070106032c4e0810704da556448686cd030e067408497b9087a009a0cec9c1067609ec00f808b043e2e646a286610a765d8c74a95c32f29062613b8103008e022c0f8826d033a5244d0c80ff043206f4b278b5b035a4cacce4846503125984bb3960705821d4a0dec19d011615420cec1f1020609dc023808b1a66518cae487bf0f7a3174096867306d652a40ce80ff2cc10676b1c979e8313011ca4896611159061ea489a19007e5e7a02bc05702fb022c0b6c27702ed015e0a88277073e044c13d80570d3600a4084815901963cfc00f8f2b04da52b47b9819b166a2fbc616824102da674a02bc1511eee05f47ba818900ae3de40c38f2b03aa237c7b983531ee1061e1cf800502d3091c7a7405782a209b40be818900963dd47bb94d91ee60884af58f691e3619f408986ed0dd6185c0a88f2b271e0ae4ad388431092211443b87f900ae05a47b887792eaa0c3c7b082d929e505a61c981510c6a110c7b0863f064e210202bc6171e56569c421921910d2091c7a782b9063219f41c986351cb244dc0b4816d08861d3c7b08f470c7e598c08688410602015c38b82852ade1eec0c38e4a831309eca8f801e82fb05447bb827b02fa0616124801e82fb008c7bc82bb0c5e012c06e920b081a525c7b8415182a205f40458277015d05f60a88081022609ec4da84490d5e1afc7bb41518102044c0a88185005205f20c2c2772bb105f67bb86af1d9a052c15c8f2a82a309dc04595d8829b30dc7bb411384ee05340be827b060a2e040c2811301ea05441dd826d2f3e63140fc827b003e0a9c077975314825ab452998d3325a073a0a8c27b02060544025988f286a02f45228c23271629043e6876314a61544be48030822706141cf827b17020c140a6826d02fa022c0ce82130422062408981bd020a03f402595eb03be0b4c146829103f5077e0fb80fd020a0b1c0ef81c92c4e638478141dfa19241520dec08b04f60674136814d060a2e041088189043607dc153817d01de007cbcf9753318a5ab4c6981bd058e25240e7c249335506f60be819d03ee09ec1368185029a5e7cc628b81060a022cba996ad31a6086c5cc95cd073e08440c481131662545cb1c877313aa2f946db8e171af207640b58cbd030203620cec08b07d206141cf827b060a053411080230806103406e95cd2aa2545c6de8113226e51ba0c2c08104f62e04182814d04da05f40c280f5033a07dc10d82190426084463a971109da588411498073442041407e8a6b138e2904b56968731a6048421d8194833b09b4b27819d0442104432581a18aa21f0a0cec21f02061becbcf98c52619061613d814d010207b418282a704da0fa404581850442008c0cb819d047e3b3479f98c524f1067604083e901de564c92b9781092e137c850419781de))))) (q (q (q (ReplayFast.packedGroup 6 0x88e00e8af2842b00745784211803a2bd2104c01d15d9081e00a8612840b00745514203803a2afa0fdc01d157907e600e8ade83ef007458a41f1803a2a520f3c01d1541077e00e8b2483b3007457b41d5803a2c2a0e7c01d160906f600e8b028377007456041b9803a2c1a0d6c01d1621068600e8ab0833b007458f4197803a2b820c4c01d1639061e00e8b16830b0074577417f803a2b720bec01d161d05ee00e8ad282db00745724167803a2c220acc01d1631054600e8a86827f0074562412d803a2a92092c01d1535047e00e8a9e822b00745754113803a2caa087c01d156d042600e8a84820f00745534105803a2ae2081c01d155903fe00e8b2881fb007457340f5803a2a3a077c01d15fd038600e8aba81af007459340bf803a2a6200ac01d002902f697b980707aa672a05dc4cf093d01fe1b981668003145c000807f225a0a9c4fb8673223e44d48408041098e0e6a000c07f043244b433980830c3a1de405d9075319a5d6c4888001240666f416c82db23da43c205dc0410e625d6c4c5407fa25a19cca4982a700fe447c02083f70ef25d6c62a407fa9260a9c022912d0ce608640dd80830c3a19cc03d907521e21de4c6682db2eb6244400099be80f701841be8ecc80f31ab4033407583c62e42033c02f00a703d45d7806700a637a2033cc431bce12846f08baf026a0c1c1808cfb1a7a0b8c6b1818106924ba2029cde70942310c1b081db0fb21cd409a87d10f5637744e78dc080a3008c11040379a8e0b5a014c7f12645007e17b8b971a620be4673401d80ea09ec01b8081003a007c028805300ce00a4084823d1d9a590c5c9968480cf00741368037120e00dc00e805300a209b413b808113825e7c19d98c50372015e1f48ecc80a70074136803702f609ec1be4051854e00d6033874d28cd007603a8035003a0a9c15c897d1e55007600e803500ae0fa403a810501fa014401b808127c21ec44258535113256147b88f2b00fe49044de80231ef1007603a8035003a683c7bb86af022500d600e9a0f04da01440b78f1b006a63144d4403580a205bc00e8f1b341e09dc01b9707006a0a9c1b78d9c806b01440b7801d006a3c6c08280fd006e020403a87b11d9a538c6d3802314d200e453584fd11d900d602880751e3644da00ec051006e020403a827b003a0884011811f006a0fa402996ed1d861ec422484571d820382029c0fd020a561201ac037010203bc02b803500f2014c03d8809108a4f8203cd09b21421394ac9401d84da09dc01b80750436007403c841902ed01e608280fd2b0a01e40148051006e09b410d801d00ae05bc07e808100ea5bb407084571d9a36740bf89a880f309b401b821b02da007608280fd07d21bec00e9a21017a02fc03c407f80a200dc040807502de20ec27584d51ef23dbc38f874b177e13f40e592e080b7675ca7182b52ca5014601b808104f603bc0288dfb0176015c03f805b1012112493288450d7e045409f40bb80ea0144110827704da00dc6fd827b07d21bec00e9a210176007c8b0823d2f0e2b1cb42401d8df60074a7940bb820a03f40408449017a02fc02d83e90df6195cd1099ad024a300202dc0ef2c4a015a028c0230cb600dc040811300ea09ec10d826d04ee0144ba980bb054e458442e80d706d62ee4081805b020e559c07f4107822611542628b9c80b709ec02d410380ea09ec0ec962f2526016c07fd79f2b8a50bc11240bb84ee09b4011865b022602ec07f40518046047c028827704da196c089809701fd035e03a80ef20f23d3c89880530c4a51aa04bc02300d73c6c16b40519e360cec13d805100b700a49e6405180d6008c08f821b006e020408980750882016c0288f791eee13ac357883a80a3008c08f821b0cb600dc04b807526f201448df409784da044c356809716b2044c36693311689025e13b8ba280b7044c03a80ef00ae065c3579624806f00dc02d809701ae01ae011821b28ce01aa06bc27b00b600dc06b826d04ee040c00f865b0226092411e82450de624ac4478107169657cc596410782261bcc48f928704f6007c03a86cd04a603340d78bab098a2e74599819b263d040e15c865b0226037407fcb5f168e277c495888f2be62cba06bc02300b50146077862728d65a9c02880531b7a135ca4d909680d701d40778f2b2022414c02986b2806f09ec04b805b0c5e01d489b840d006e563400f823d203a0424752403781be1034317807502de00dcac680752b99016e04b807504da088402d806b226d01e609099ac80d701ac070807500f2012c07e810501860d4c05e96ed01ae05bc7ba805707d20754d118f7881af26a41239591296240bc3008325180101e609680e080d701d408481590c7a05bca02405b84da025c13d805b00d6007c03c979f341a596c06b8b2c80f309ec035801f00b601d411081ff04ee025c089979f0d36337419d9a0d2cb601e459980d7833618f203cc6cd0fd2677cbca406b80b601d4110826d012e01acaf5807880d7056403a89a9029a4a3c06b806b07fa043c87240d78206044a03cc15900b601d411081ff012e044c36680ff110a4a1c12a80d700ea4e3c07789a9029a4a3c03c8809108a258207fc1130d9a0564025805b04ee01d41108097020e4a1c48f80fe820f044c366810501fa07fc03a938f01de4c5412a81af01ae373c0a6928f14be) (q (ReplayFast.packedGroup 6 0xd041ba81470bee18ac0168341010227dc17d9a11027603ec22483450122016a0a3c147003e00b41a083750bb60bec0309a11279a452407d8551068a140c4de4375828e25040168b5b2bb264b44de8b130c92193417742d5937a087c16a42fb8e9a02aa0a3c9f7005a051c001858a828f01840168341015604e49e689bc8273007c28b80610d36014c11a8cf9284633ca016c13b089227dc1f480610ce202ac7668139000a009a00fc01f13ee00b409d8449028e0fa410d82fb0536056c01342fb80c2051c4fb867085eb27dc00f80aa828f00b45c9801f028e04ec1a08003089227dc3e1829b81560a5e7668080828f00b406dc01707bd00b64fb80db003f0184016801f2fa20a8202fc0031626088200fc02d003e006c030805f2f96085a02fc26b16b5007e02f80130a4e00b492e811d00be0c2c110802310ea0dd400f405faafe00b45ad802d00c219c408e925d070a048424b8061002e196c13583e130ca336471882fb05365524a338ea6805b0184016805f04d60bd40a3801300420a5c094811d14921d343df8671070a0e6c0958497043e0e762018375a26e4fd217ac06105ce0864cc1957f22920a8e1c38670828f00b415186310c56660c0448147092d0a8e0a580b1005a005c02f8061054607bcabf86712c3e0bcc3df86bb0d164ca4bdf964f11de653422b85630c1e56fc22941ef80c255a4be581c905d265fc1c3914881630184be8405f805a27dc030836f0ce100b609d802d2afe4a5402f80b1252a07bc67b9389260e48ec9fc8299098107be25f8bbd223102c694a85e100bf16c4238814b2e6e21d488c402daafe0184be8802d00c25f2c58985a0805b000c03093cd04420dbc0ff8061279a587c001869b070a0e1c135872904260b9417381d713d2033410386332e22014c675885f0375000e00180612fa24aa417a816504320c2c2aa800300c25f44016843d0542593c02ec5212f6d00b610f855501b6000e030821f0aaa000c732973a8007273403097cb043e0bd42aa800300be0b14065839f04320bb402e826b005a38545ba402d805a50da02ec0cb073e01841368363073a28ac016c06306a1000e030821f0aaa0bd4038813b00ba00b40f780030b0211c423580c52446128471381890162093a0f7c06104fa402ccff826c805b0184be5821f14fe0a3410c816506ea593c159802d008e5384532832480bb0184be5821f0aaa29fc09d95fd0932017467b828d0a420a440b295732f6d0176030821f08ce09f402e826d086e07ba24cc00308e226f4d16446780c2087c13e900b04da119c35d863303dd125ea339984891307d4843446784da086436742f5939a114410f855505e90d2e2d080fb2e760d2c192806313791176330976c83df04ec22481ef0272116ea338ecc837732bc65581bb27022fba22bc13b08d658da22ad6092fdd114e68a84a11812343c9c0825088a33b841a8444b80c20da21f9d74f1ffd05f61f985c1016605f2222d22304d910f6758826b06c904ae095843d2bed068e0d181b511790dde03086bb2652516a16ac53100b107bea1b8bba83370f5c16a8c6b005504de08f82a702961d3409b8188822300e4040400380061c5430e80032382519c257819b007a496c424891d1096226430e81ef0c3e46a41bb80fb2aa6044404081733432468a1bbc043297a5e6c040844b2329000e8e0946720a6413482790490c32231c4968935118a213492d93db0006182c04084b12bd61564823419ba35646e475e819b02ca03ea0c6c37701a61712060d40b0c125624af2401d803a03020a9c01d02a503b600e80ec812b00740c64073803a025200ac01500e5110600e84f284cf0074133443f803a2d8a1bac01d06e910f600a8c3888770074c214439803a167a21bc01d2c510e8e00a83a2878f00541e34433802a394a149c0150525109e00e8a8c88470054711441b803a3aba1fac01d2fc90f1600e83c482570074095414f803a053a1f9c01d11e10fc600a8c5087d7005421943e5803a37521f0c01d2d110f6600e957687ab00744b943d1803a292a1e5c01d14090ee600e85e8876f00542b94065803a019210ec01d0439017e00e805e876b007461a41b1803a06c212fc01d04bd0ece00e97a08763005422e43a5803a417a1d0c0151e050e7600e91f2873700748b74395802a23d21c8c01d13f50e3e00a897087070074b68437d803a33ba1b4c01d2d190d7600e98b086ab0074b7a4351803a504a1a5c01d2dc90d1600e970a86870074b7c433d802a38ca19cc01d340d0cce00e9a1a841b0074106432f802a67da192c01d33d10c8e00e9990863b0074a594261803a098218ac015244d0c4600a990c861f00545204263803a098a185c01d2c990c0e00e8c3085ff005498b42fd803a2c0217cc01d2c190bde00e8f4c85e3007449c42dd803a143216cc01d2aa90b5600a92ee828700540a142c9803a3ec215ec0150f090ad600a984885670074bf142b1803a2b6a156c015143d0aae00e962a853700745454291803a22a2142c015142909fe00e923884f700749674279803a4aca13bc01d246d09ce00a89f884df005436140c7803a031a136c01d04fd07d600e81f484ab007454b4253803a2a72128c01d159d092e00e8ad6848300745644235803a2b2a119c01d15a108be00e8a88811b0074046402b802a00aa113c01d15b1) (ReplayFast.packedGroup 6 0x5f442a7800f00c218acab4813b004a11d406b4025804a12ec75982a7004a04ec2248e3100bd003e7598085004a12ec09d8029082a10741cf8475241a003cb9d8a0b07b100a67598085004a12ec014813b00c2064c202887f08e20f24110973b14160b8c10599948327009403085b70da2063e25080918c1e4bd46348e2f03124e047134085804a12ec759854d000600a409d8085289211c48e091371675021629082a7004a04ec224805f8b6e183c02f402980c200a4136405f8da245a2014c0610fe2017c01497d12f96008c31891e50ffa55a48a4876704160a3ca1d86e32ede681202fc0610fe2017c9ac97d12f960da45898767229218cc32e8b7480bf0184be5805e805300a403097cb2fa21fc4042966506d218cc745408580520184be597d10fe200940489447010a55cc0c7828f0325063e03097cb2fa25dbc110862b310a45241e88767039657ec338408580520184be597d1010a583a048c02900c25f440488021031e6894071822b050a12241104091804a5fa403097cb2fa21fc404881938ece4524042c6330a9e0212048c025027601845128321051a474c2e4827f18d900a603097cb2fa21fc409d80eb0dca50dc1ca88570c5610d401482b33236088414483ab051e4c8a014c13b01d61b9403097d1072a17e41e99437004a0da401486710f1e0ca45da809113b1053e03084011ad1039634d82b1140e0ed49ec81d2810b18acb4e405d80c25f44bdf814f0d75009609d802500ba153c0c9899503260184be580850f925efc315998329da47d419780e52bf102160c980612f960694315998329da022404284310629069603097cb26521aec345847b27ee0b641f3419380c25f4443f86332f7e59b20c8d73b226e09e202ec02500ba18ac03097cb057a5f44c55966c80bb009403097d100ba1a240a7c68b2cd9017602d806100ba000c35d863304424d6409d8449010229944da405d80060094030826d00ba016c110935902721aec31989bd014d04e634597f680bb000c01280612fa25f2c02d806104da0884d1d83692a7a49148f282b50aee53249ea82cc804b0184be8802502723e0425f89cd05a60252012c02503220174bb78002804b153c00f819302760184be892c108d615fc8f2802480bb153c00f819302760184be8814f258211dc23881912ae60094011841f00b9064e2a7813b00c25f440a795892ae611dc06bce312f6d009609d846b26fe11dc23882d706760dac06b854f2cea4fd41ec8024827304ec235937f004255cc23b8e310a9e5eda06bc13b08e2160422480610d36440c97180d70272153c1788193034a07bc71681af033907be03081ef035e0384b8181e6835f1a6cbb58773035d07be63f970317cd06be34d8a39225246cc362883906d506966158211171e35d42e982968327175447c893126124e14a3c87b50e6a1dcc250954b0309035e0309103027611dc2c0869b01ae064c5ef8bcb024a2f4c5c68b3f0e6a1d5c27b879f17861b349a88b528327035c971854f00c2440c21c83090326309c10a8d6f0e6a399405990028327018434d837328f21e044a2819318de30cc63b875704d6168c3668bf683271a6c9b7834d0765035e0308c7b1c7e035c5f18d771c520c741848181026a36d40d2826b105e33249439402829f1e340c992c108ae15ea0a3c1e1022504e61538094805309ac1058028812b007c02d8061005a5c74095405b8e9a016a049c06100a633acbe5869b0376017c36681ff0dea217c7868929035e06e447f82d080b7024c03093cd00b60aeca3380ab155e0fd4b29405b812604ec030801f279a5f2c0168ad500b604e4950894103e611c423b846b137a03ec9119621012a60fc330823d21b904e603093cd0006018409c8d1f02f6349c0978c1082730184881801f0a2e1a6c33086f3125223fc09c9461249204b209ccf75046601dc5b54093827600b4030869b00a6024c67e8c0302720784add8cf88127024c13583308127024c030805319d6007c28b869b04da25040dd86cd0dea24a447f8147029e067c8dc414f8e6e10fa0a3cde52492311a049c06100a633ac09d8449279a00b4241847108ee11ac04080fb064a5a9401d869b1e0e46f48cf865f0eda024c1d38893243210ac3408ba482730df456a41298b8e672a048c38503e900b6094863301020244016807a824f020401c9592805b18cc31585fb0bee00b41f489bd325a246a048c129005a55fca3385fb2c2a04743158d05005a0244abf9467023a0184110836905ce082c1c38651024d04a601680912afe018499497d12c3e04e41c383850252051ca33412980c2024401697d102720e1c1c2961f265204a40a3d49f2c2a07bc0eb826b029d04a60308091005a55fc09c8387229204ec994801f028e11c40408129007211243d841298252151a0a3c061012200b409c838722921aec345801f028e13fc2614147805a0184abf813912824704229413986de024604880610ce2051c31980810c560184be897cb0122644c016813924ba5854150803900360f8c4de8cf48273051c319862b0122644cc9689bd02724a84be78c3c828f01840489569046a051ca5e8cdc846b0184338414780c25f4401697bf2ad20a7c0489913325a4f344de823519e604e40298cdd01aa4a8467580ad069e4dd46704091aafe00b202dc34f06de6822016c14b005a))) (q (ReplayFast.packedGroup 6 0xbc5ef417b805e05ea087c02f021d0b160178b6c856700bc6db42a3805e347a150c02f16810a7e0178cca81ff00bc07f40fd805e03f214dc02f1a4d0a660178bf8852700bc62f428d805e2f6a144c02f1c790a160178b9e84eb00bc63f4273805e31f2137c02f17cd09b60178e4284d3178c9fe85e084c74d94089426184e60bb2120c03d0ef24f0211ec49b07fa2f82034c26300d20bac4d24239863e0b141b3422ba16e05cc1bd421d813a6204a5842159bb63712105c1e3188e359c0598373271a060465786f902ae05546ec947b1a810826057805a83230e441da82b117021bfc0e940db827611c4319985703de000c4a0805b23a60ed2030c00300c20e7c00b81ef0196036c0c840618006036c0b0805b0276000c030820b08d6178c0e282090a1202bcb88826d043257540318351115908260b0805b031e0822108d8072de609a2105c16100b6063c03080af088a3852104ce15015d07bea6980fa838f008c11a83de83770184001816104da036cd1d40938fb21d5c294809304ea1e8446986eb0ef505e606987a28153339c0548483005a00bc6768cf10d5a1d34b4c91be815300bc676824115aa02a4670866103762d7c5ad81e300ee14fca3d8ce902ae07bca2e81c7105a24fc0bc89ef09ae339a0e3c02f038e33b20f7c02f19da23640e3c92531aa33c20ddcad5005e33b41208c8512162d7a054c02f19ca2d6c136806f8dca03ac105943b24466184159806f01524d8cbb781bb0cea68ea0ddc20705320c420dcc02f04d906c605b8449036106de1fc92468363031c07d41af80b23eba0d4d7370221069ed1d826c834b2564625414fb1c25802095c061025502f60a7800e80eb07a403a406d80da02f2009c013086502462fc809083430184d06419f80c255a20cdc0612651064e031843a831f0184be54163854e0bd20b0d2950005005e31980033432005c1dd415d913a000a0acc3590f4d050e1d0836e827b01841e3413984720f4207cc34901f1049e16185b481cb0d640d440e38cee07c204acc210411024e3ec81b6812318241f540598e4e13ac3064029b12602041fd926e801f005c001c06100064f340018029012a04ec22483e9081a26d402c4003801e020400183e9012a014e153807a801f000c014800f139a018433884ef027611c4200840f00a6183c8da8f73012246e2029c0610c661aecbdf932908e221fcbe58577027212dc1c383b68007025409d8061139a000c23a863308e2615c905956906820b5c008965b2a5e471a001c029139a000c28b800f0276018434d80531ea60efc27e80d7094262bc0498c6503425aa493f824f18ae4d442db860f2ddd024e030800300522734029800f1ea613f406b84a1012606740f0815881af0204b29917909a62f72049c0810052003c00180531ea613f44e680612f961a6c05981dd01f6316416c8f1b07c600e491184a1315e4ed41274053833e018402980290a2e04ec34d809308d611dc07d80d70ba21b3436581bb244637240de812f1875035e62080b30371024e0cf8095054e04ec224999e8123069c8c2402980c2003c01481d101265f2c06b86bb08221a2c0e181c90276038c23883412892050c1bb973712260ec48e0809081c70184049800f00525f2c001816302c2088410b826b01ae024c001802903a2018434d971106ee067c815835d043a06c206bc093001e00a403097cb0006058c0b086330c560884b888df316e9024e0078029012a0a9c09d83e9012611d478d80d70c6218ac95a812681af04ec0498475001e00a468c8f1b00c25f440b1815d03a20254ab4932904d209b4732967c81270184be5800f0052058c0b0815d03a2070c0e4813b012609bc1d780d726525efcbb780e304da085c0288671070e071c20b40e38276003c014809304de0ebc03081d102ba035cab486bb1a321b3a06bd76f3305024e03097d1001e00a40b1815d039202540089589012618cc318862b0ce24ad4b3e83ff08ae04f2049c1d103920184ab4936b0d7502167f0823d219900a609d8029010a018473286710126025416283e908920a6a049c39f02010216014800f01260f3c03097d1012a035c91d85111cca1f1c042840508165d0c43a84570af6063a042c0850052003c06b923b01260f5c96a826b042e0884042802900c2035c732839d0125021600780d70052018491d8093079e021206bc09300c200a4007850701ae660c8a487f100c2273415140d7801e025406b806104323994b27827c81af024c0148405001e141c1eb83cf00c25f4409d826d03ea0864044829304c2038c41b83d5033612dcc46409380c200a400780950a1e50242898e650f9a024c10c8671306e09f4160826d06d66894bb740938052018400780950276660c35d868b082e11c41d785130f9a018473294090a1e5f443388e6d2e8609f416096508053003c0498f9b0a261efc3e694dd000600a2049c00f012618c419a40939726000c04a80d701ca18ccb88809329e609ac0534093801e51ec296809281cb195cc03806d012a003c0309569265203941368217112e254c1c4838705ae22c47da40e580c21aec99480031726003c09d9a0504d6642c3f891490a0e2ef404840d79726000c110409180c21284c268090810b03945c0400f801e025202fc363070e0e149ce402980c25cec018843e804b2084493400f80c2) (q (ReplayFast.packedGroup 6 0x9248dd918929460c1c9f04017881e005a018c031081e04ec00bc409002d00c6207813b00860fa4c708031054e0c8c00a4031881e015c0404015802a020200bc449002e031cbcf401788924eac939809d2495005676682b9135100260048015139a08d200ac0173422002400a86310071005600a8060802f005c00a801f0006002495085e30bc207040e187bf0f7a00c4024833700b6112c51440498012005400f80030bc21efc3de87c100620b3c16b8049002e1a340dd98850695016e16b82cf248a532419a8a0b0a225cec770845119a23742024c11d00064a8413d82d9009206e40588345140100c600a80030bc21ef42f181c1002e058c00492a1004618c40cf833719ba3a3c20d8269031e0cfc70a92d8802f005400f800300120e7ca6996b9002e032c89b82d7004652b413481990b1600c459a401580120054a6986330073067c66e401580060024950805b002a071c00dc9bd015d005602d80091726005400192a1015d005600180092542005431996b9033e06e40c7819b2446084200ac18f00b60054afe858a802b0a9c09d8449031e02c40018009254206e40409223091e12348fa82b5059e0b5cb9b819301ae1ec2004c0030d360cec0048161070e0e144a0858134220684058813b031e03ec040844908d616c400a83df00b60a9c1b194470072588402f801b0a06488c1ed87d50c9e124476681d7322202347064039937a019c03f80950fb651e44a689250dea1b143658493037a085461d401bb39604a400c801b33f9005600480b1000604ec4a085b102ba12ec4e681a10102684407d8015054e052c01c83d9060e2cea00ac0030012250409d83e90342014a004c1b900120fa44e6801500de02f4058813b0322014e2248296802b0054004800f02ba0cec34d8053073e534c31981a1081e001407d80b100ba12ec8e080c9060602cc16e4053805a0a9c00483e900f6020200ac009001e0fa40dc840d080e0204a1b8053005900261ef89cd001206e40c780150432005cc8d95fd003b26f4104401580b6005400481b901b602bc4de8e4909fa035c82b4015939a0182005c1c100290026145806103720f7cd1d82912ae60c7c145855108a261c4a3b4007803a52440038f1b271d001e00e949129a6001c00481691eed00260038127003a688c1f4804b0886524401180c308d2534c004905123764624897816f057e0a1a004c087205e65448914007824e0074d1183e90096110ca4880c308d2534c003919d208e3da4ca8917c800f049c00e86350e9e012c54184432922008ca698393000e3ddc7ba8f610c4619f4ba4863f109a0c9c41f4007803a18d43a7812734460fa402584430046030c224847329a602b454180070016002408582c30c3a496c92b8843109621143fa9219101a1fe403e81e3011e598ca8d94ab29f2121c24284ef0fc253c495699872092599c2ac904c811f41140869100800f534c0479189230a461c82286232e9256740b78e572fae210c2c780071c99023e1c994d300aa0b0c92d8843011e1fca161d1bb2e36413a093c01d3446012c22194910c6a0e7c061847329a600146e78139013a25041d14087815a091c8ce91bb1eee462430e863f00aa0adca83925703fa0a1c3bb81e3108621143fa87f92a36199491884852559007600e94d3009609dc419401d9e36030c239804b29a6007413b89be803b012ca69801d04ee26a200ec0c308d21124239804b29a613a46e682c31dda210c4249219123a021ccd7837d003a46748dd8395335e534c8dd80c308d24674224804b015a110413b8f77084a437c8c499ab2a225fd4143401d89d20df4776801d1086486411f81270d421c2c13b82f9100e4352043c4e905863bb400e8849123a210c90c88cf06a646a4775867d085a021c30f842b0ab61b2c2d5408f811e0d0a1cac37d1e021d043a288c10fc21da42f9870f221e1ee4b9b86cb07310d4e82388cf232904e60dc813906a6008c02884193476083c02586350556050c6e743539e36031c1a9844907d20bca1a9c1b902720fa4206835334764a3c4df883313520534274959c85e7519c14b41398006534c0ae813b08de106423b80df0c564a940cf802d1e360b4c25f8a090436000c4a09885027207140e885e70f7e0bcc1bc419d86fa384c71483c303390c3676998e281c3043c35680e080c3003c030420b83ce1ab4129407980f201fa0ead9a704650646654830d28cd01fe5d981911bca01fcb7f92a106c633f41838dea80ff07540f180671ace311c1058d8d2f222dfc9a48889111a221441592871ba60e5409a8dd902ae147c03f9768841706446f292a106da09ac65781911bca0754069806725420d8c105439583aa019cb27947b03fe5fcc657407f906a0604445807e832337ac29781d500ce5aa465780a384d6028a017c02f0321069e01781a6871300bc229406f805e01ba1bec02f09410dde017842686eb00bc2114373805e0f121b4c02f1d290c16017830486cf00bc985435d805e278a1acc02f0771097e017825e869b00bc6514345805e0e921a0c02f06d10ce60178338841b00bc1064335805e6302198c02f32e50c0e0178302865f00bc3ee4329805e1a4a190c02f170109960178264862b00bcb5e4311805e1fc2129c02f04a50bd60178c1085e300bc6bc42ed805e3232175c02f1c2d0b8e0178be485a3) (ReplayFast.packedGroup 6 0x1694150409d8fb6169c1b08a931252253c9a140958362023a049c7790eea4024011900c811f01bc0f3825301ea023c05f810902b24d72037c1e70416094c3ed810906c2023c05f859328322534492806e811f023c04985b11282094c04780932b7607c4365810903ce0d8410580f507225e52049c1e70212089404a8093023e00341649690812b079c08482250b4e082c05c825506c2094c07a81b9072244cc66780e5111a221c0f888b91262488ca29842109d61182049c1e7021208942d380c7041604ec05c83611f9e0d8c1358376811f0424092825303c2079a037c95f04d60542006c0bb0012003403780a9252a250428b8ad5016202740a5808f012a1cd460a80bd026a01fc8289839069a16c40494095811e052c3a691bf20a61ab404a409d8176003403780a915aa027416240bd8162077403780a915aa09ac64880b32fb6207c9d840bb80de02a456a80b106fa345460487e103ba2202037c0bb070202f45ad806f037102f605e80d701862d9206bc0d70162036c356885281b72b541c0833081af0d5c05ec0c316e102ee56a80bb06122dc205dc0bb01625c0433088a4817702c403382c500ee0a6c1ae813305d902c6058824b04a2169409640b195aa02c405e817b049609ac0fd86cd0d5a56dc49080bb025902f6058833b2542003205dc93109160942058c17b049602a4356835705060794058400d817a003405d80a901ae0a6c972837c81af003416240bb801a02ec16240c983d64f94b0e40bb95aa02f4135800d02f60bb406981eb2c3a23f440d80f7015a0324051c0032aa1003606b824b001a02ecb6c400d817a035c12581eb001a028cb54893b1922342c2ca935106bd028e06b80da801b003405e810b03d61f9c94b93c315aa03a40518c86801b02f4085929714721b2c36287b50f6e07ac3f393c3001a035c07387e71922342c68393512fda50dc0758d1d1a2e0efc42b88fb084206cc9f140e7817a042c51c86cb03d61f9c94b93c301ae324468597ed01cd042e06b824a801b035c05e800d049503a629c845c801b1f9c94b8a392ed602dc8fe88f711f21ed436586c90d8e22f447388b7036a033c068803308be118c1fd861b001a158421780e9116900361c9810b085e003490c8801112620f425383a8821712a444983a9094a128c3ff40e9909a5baa06bc6ad017a07840648003225e0d5c054812d000602f406486ad225e1f9c0f5874d0f3a46fc94b93c304d65a5a05dc0bd0176305406b85970711035e60a87e703d64a5c9a393c301ae0d3a05dc0bd01664e040748d1d13e6162405495b9017503a608580bd270202cc3f3843101d2337c9a5858103460ef41c440e9817a4e041a480e92679042e05e938101661f9c68580d5117a03a62cc8d14819302f419d80c901d20784125836d267a16042ca85891a3a4d349a58d0b084209c2074c0c901d202f2047c14b011d03a60bd812f0535032617a8c1501d2032419d80bd0d5a513c09693470b0230341b6934d0b2903a605e81eb0259032609680bd03d6032417a8c070d9603a42c091d9182903a605e82f5182a0db435687a52695036e05e8b710a7a2b52064c0bd03d6032206bc26b17d5032619d82f5181a38e460a40bdb27a0a8c69186ad0fb608cc60781d503ba4ed405e40c386122b5205ec26b1915024e04e80931a3a303409a8aaa8127078c0498c151a2e060c3ab81570a5223740c680bb84d63242049caab2d3204d40498c0a813b02745b840b183d208ba04ec14b1556027409a82c903ba09ac74480b31bb64f5c3aa8b69017656ec5b2409d82962aac16496990fc22cbc29b81e304d63a2436680d31216080407480bb252a15244a08c0b0b62024c6064095826a3052047c36715560a6a046d295011a1544074811109fa0b52046c5b103520b4a044c0791145021e22d9a3880fb34b481d808080f75cdcb0882d280bf34ec5c28d5680bb010401e975b04324044c789098807b413c27091ae802f0054b9d9467002a003c1f48017007a0174299959322d50176b9294672a0e5d6c83185f10432212480a9211214d00f600b801507d210148d991af2306412c01e8bf0802f519c00a8ad505a6003c02e805f002e36bc10c807b143258e43938383146901ee2649048802f017c02e8015001e06fc03d801500fa4a5400b407d8432101482983e9037209348229011109e2fc203dc05d209d017e02e905328ce005456a82d3001e06fc1f4805f00f6564c81f407b95aa005400783e90e62410410c900f2eb65fec427823f049a0874a3e405f802a003c31b946715aa0b4c842967501120864b278a1904fa402c52381b880bb519c00a83e9007a017c02e85332eb6086480a405d89c60fa4202805d2379017e0b98bce80bb090446f82190799016e92387793125012613980b301fd005e713818918d204bc7174015802e1124204840f07d2005402d847d0256012202dc01708920fa402d805d1d9a0a9c0a58d9c80bb103c040405b802a005c20783e90892020476682a700125e7c0a5805a802b005404f95f880b754ac54140159e36022400b8449081e0fa402d847704ee005202dc0170892102420783e92dae000c9528049805a0a9c14b403b800611ac4a04039860a0a3c1904031abf250bcb6940178276103c040803101f600ec204841307d207b400b8225074e226c44a884d0ff2)))) (q (q (ReplayFast.packedGroup 6 0x186439993ba803b33346408d7b2732044a005c00900161cbc0278065011a00ea005c07300165e7c4e6801d00d2007c09d9223005a0a9c224802703de01cc0058061010a01b47f4805707be3aa41f68ecc80d3009c039800b04360864034813b03de112403d8ea91e4a02141fd8ecd00ea519a03dc9cd00d3086400f81b925421fbc039800b003a1834ad58df501120a9c163806900f64a5423e8e692a9e18d41d7840107e20dd2034c073001608641cb821b2bc668840344089801601cc3a6860c80e7007c12b806503724a8403982fb0019009e01380758016023403a8088811b007c12b81b9254201cc0a5408980161834ad596d280f7002c10c80ea80eb2734a99402780ea009c03d8065803e095c03292a1037101ee00589cd06e25b4a03ac027017a0194005953280cb01cc18f868f06c9009e5418099001a01cc013803b0432008c4e6800b003a49cc032407384ae06e41b1868e80cb3dfc005872732720c347d7402781320034013806503720d8c347851c80cb019400f8027001600ec10c8023003a095c6fa8073244601b2039c00b072e578c034c28719c5019601380650372095c28e4065a52a007e034806504ae06e43478363063e003400f96f10c862a0a00fc01f00d2019412b81b90d1e0c7c27d8363001a0e1c00e885725f6304c16f40698016028a00fc0030016554400f80658006013e005979e803f095c779932d039a06e41b98265070e01a4814400b818e007c135807500f6013c00f80bf00e60e1c1c2806505f213d41b6800b01ae0b643478f1b00460234c3f89d1042e0c5c0728088811b153c005407580f6007c05f8073009e007404f836d054e002c06b82d90892008cbd88df330fe08a414b406580064f9c09d401f8012031c03d804f0372097400f82570432097c0398023015a0074032836b26be42e40dc833b011a019c0dc922300f201fc03a81cf1332076203ac06700ea1d5410a408d80ce30b408197cd244630ea032c07b00ca0daa043c2b103a60c843aa805e80cb06e412b807b009e007c9af8219001601cc011801d08f2629c2a485b6803f0b1c1b7400b801601cc02780231891002e027807b0016008c10c806504ae069c05f94b08017000c09d847702c2007c00585e280cb013c3a68219009e008c032833904be01cc00e90b9015d019603d8219009e0b1c153807300464a541359a21018e0b6418b8449010e4b147668064810f17bc027407b810e02fcad1804f010e3c6c04c87210432008c03992a100063dfc05f838121620dec04684491e6e01ec0b78937113621e43a682a705f215741524099859a0abc006408d810e086495080031e360dec0748f36810f013c4e6808680f73cdc85883fb217644b411d90ec80e7534c039807b010f06e412b8dce80f701cc78d8007009e5364a6980bf04d652c4223822b22860dec26e8b3a80e7013c00394d3004601cc05f92950d1e01ec10c8087016a490c71890e4810f18d400394f3134501ee1358073809e06e4107825700960aac31a8142809f013c78d80bc809f3c6c0274065b24245b2027c03b009e06e412b820f04be086c00e836f06d62ed414a806534220e0c03940658076013c1b7836b052a2ed400e834100f6001c032407b8372095c107821b04be007400480738d3218dc103406585f200ec1bc90690ac6012c03d995700e5013e10d801d04d63c6c05f8387070a00ec02781cb03a2019404c809b010e1b740638343013e684431b830f06d9021e78d803b04d60e1c1c2804f0396026c17387d50efa1c941098065043602640668281017e52c419d801d03fe031c17c8343053a021c04680030c6e0af42db809e811b56ec1be824f2ef6218443e831b1aea35b40c28ddb1849021e153844901ce56ec4a0807b288e02341f480871d9a08fc46440e7800618dc15e807b3229026e05f82e105f2272a027cf1b00760e141c380bf04d6013c0eb82e505c24722027cf1b00760e140908387017e09ac10d80ad0392026c16c8343032a031c07a804f342216c42b489a50c6e227c1b682e7061e1f5436e86c50222039a07ac0c701360d0c00e809e81cf0df459d819d049e10e4356934f2ec235ba04fc4791282000a027c56f055500ee169890100190076073803b013e000c237846b2d72335409e894100c202f412f820d0432013c16082ff00da106400e409f81ce027c234808101ce027c2368a3701ea03dc27389be81ef00ec51b89a881eb00ec51b89a901ce112441d409f946e5e7a01dca3700125e7c04f827e803b00ecb5c8cd5003903ae6fa809481d305bc04a40e7818e28dc09d979e81cb17dca6840898832022204ac0950449036e78d80c281af00540b240bf81720d8ca2080bf01720d8c06140b18162153a061d467001902fe05c83630e9902e678d80bd04d64a8400180b912da373a05ece0105ae003205dcbfd18f65aa413a40b984d60b6401181530176564405c822118261efc57e83c081770b640a98023066e07040e4822107160bdc3df8d9d001a59542f740b985b2564411086011826595410b40a9811e0df413780a905420d8405c828d0efe060cbfe883505c6253c4bd40b9817209bc1508361011e02cc0548095044a16c493b888d1376250414240b984de0a84047812f05a102c621883cf01225784c2e8493096a12dc156838f2ede5b72054c26f06fa) (q (ReplayFast.packedGroup 6 0x33c019813107d209ac4c487f6805f00bc28b826b0062012c09a803f03c23334b548112807f09ac025859900920cbc13692df06c24fc2018c5170a920c74017826b0016593c021803f0fc6017c09a859919b623dc47c928710620c04027803101f9013e2cc800b2c9e09ac02780310405013e28b96a90016593c2a4831d136205fc05f806503f224ec02793c480cb002cb278549016205b45d683610229017e005964f06fa093cb548301032d010e2a4831d09de145c1a4818100861f8cb6a933b06fa093c3c1849f2d52065c0c3815501b202c40d64043809604d42cc804280970df412796a90311010e0c083492a1a20bc418887b11f217543d687e7273e0a7a01fc043026a00fc64d82f12d52088a021c37d049e5aa40c2403f8fc616641808227006302cc0d1402f8a9200bc713800b2c9e0c046a4402f8036002cb278549081a008c01780a3001209ac1c383850062052cac4836300cd00c6004803b007e06ba017c26b026a002478d80bf296226a2010cb2d0542023cb548b3e80370054013401987220ed40434011805e006c135801d00860934004803100220064a748661060a007400494e90cc2002c3b98021009601d415382cb1f323184086805f1c8a429202fc0091f323184005824900dd012e1638304804300248df824907e500660188011001608840218073003a1de43ba94a900ed0046018801b003a002401180110c1a1dd49b3401180620044c6d821f0036010c004812326f100460178a5300460cd410f801b0086002c01d831f046e004400c8021054a593cb598cd0806300bc0188a530046012c78d95b1063e00ea025c0310016017c025831507a9017e0188a57043e006c02187c305b254b2018c1650036010cb88804302ca0f94034402f80360074017803102ca00242268be08063010c00d802f2e22010c00d802f0062688c0048c05001208f2018c02f0036007400490cf048e4742017c01b003a0024011802f17c21dd4739402f803a006c017802304f602f2017c023001234bc419401b803600c4017809700bd00be018801b00163c6c06b805100ca294c3a3800b04d600c400d80d700a23c6c032833b14ae474c01740658036035c0134031803600c40058165044100c6045800c80370184018800d0036008c00e8a53066a09ac03280ab04b6002c18f8b23046d019600680091ce61ce488c403180125544030801d003609ac28b8043001201e49168065286e605cc4d8a71285e00c2032c26b0036087c529806500f70ed407d40798036294c0118335043e010c01d9639046e004401082a500ca5acc026c0092b9a0134124964880ef0024790401b8036018202fc01b0012373a021c26b02e100c6b938a0706420ac4a308661263a017a00dc027003601dc0188e3b04d601e2018c0770616006c04c832d04d601e4021982f0062053a03cc01d0012002c60281770cc20c8451283048063096403b801b01320cac05e872106160a4412d803100f250dcaab878913ce15542ef89aa80f31554a1b8992806352441488009244200c42aa407780360a4400582370c1201dc04c830b1ac20a9203bc0091c76554200dc26b06de09ac1488259001601dc3df8079288a08dc18f830b06220bbc2ef9087134e075c1aa8505003501e6116836a80ef09ac1a38291283a096c00e800903162e640538773137a5244a8b40758012444c1248fbe80e700240418b9880df3efc7d08fa680db00246a2804c80cf12acbcf404f848603ea01fc03f028900b60058050803f0b3c8f1800c803b007400f802d009e019c03b80ef06ae044a033cba106ae2fa2027c009009e007c016835900ce44ba016c02d009e3d3c00482471eed013e027806d003a0cec016801f00123ddc037807301fe0acc1ad826c80e71ab46dd937b022501be17586ad1c3101b600e801f06760d64027806d01de023c0fb81e50d96019cbca406d80ee2e849bd8bc4809f00740dc804f286d01a6004928f029a5e7c1fd83fd0102001c87240678d5a0da403b8112809f00b400e81b900160884529806500ce002c00e802d0442294c32d8051003e00245ad82b1009e01dc0a695b11e3658e2033c01d037200b4005822114a6019432d801f00120ac402780772b990196005964f1c925a5400c952702bd013e158832106762e840f48369098900b6032802d009e059400e81b900160dac07d9437063e64241da4065803a00b402782910676087c00f800b06d60c7c017990904c2011c4de406180125e7a017c02f056203540e9404f82ca013a02bc0091f8a092488f404f8012554200ec26b003e0074027805703be051c0824057803e007402780570d9a034ccfd87e703d64f0c8e385d680af013c6638bfb0fce02cc9c88b56809f0a2407f829f01a60cbc4e980a8803b0074027829f009209cc07f81dd01a64a8419d93b1102a205c07c883105e20f74006837d0b4a06aa027c01f003a1ab4027806116ae2fec02b81db013a02cc65987552b7632e2030c6cd12be034c49493ff103a452c5a1404f803e007409f806f009e0f7409b800c80af04fc5fd8ddb198900761368263003a02fc07d404fa69e05e4111401f803e059c03f807900ce3114192809d03ba376c3aa8dc31bbe56ec6e3402d80120594bcf40278016088200fcdd11bc6059c0f58a4300ce01e403f85972ed6476426d86c90d8e) (ReplayFast.packedGroup 6 0x42245179164803321a406f909f237e443c5178bf32351004628b8007001e00cc01582a70006000400880df04364a440fe88431096480c44c80172c9257c200bd0ff229e259c8444015a01a3eac7ef8fc11cf605d47f34011801e00cc01582a700023dfc79c81fd1d9a210c42588451da23f7c8a791770fea20343fc80552f3a0044d094005873e000c00240119d5a546cb3194ab01e603c418c816b0d96045c4db400f801a3c6c0914005800a007a006c003001e00ea005d8032bae491a001c003000f002c0094003800e003400480130046000c00c92530179001e001801300460a9c00a801107d2001c0358009003a2f84cf18e72802b00540a58015002e47b40018001054e006c0dc8f1b02c2539494881fd109622640008be11ce6126caeb801dae6a015a00dc00303724a840038554802f005400b814a80330aec73940178026008c00a8003054e0e3400b81b91e36058400c8c29048a091c0498c4c80330004a72929103fa212c44c8f4f00ae39ccaeb8446802f06e49508a60802b000c05e800f800200b2001d841000200b400780250005003e009821b0102000c00780bf002a036c15387b10892031a00aca190221003e1f4801a80070024040800f07d2001ca338002801f519c004800f0102005400b81b70007000cac94017818a1ec200ac0010a4a49bc3d8400f80260f7c00a80811d9a564c0078958802b0034000801b00225e7c1b1838508520132009c001004d003e93998d100f9000e5e48249192d0006001800d0026367478d8017000600340098d9d056e087c10c82a905760054007837f003a00046898018803b005400795131fa100661248fba8027000c009800d003256ac0554019808a67aa00bc4510027004c001874c8027030c001c0030032005494a8013018e086400b804502920a3c03d40038026005c0228003003a0e7c2a180cb0202099a00ec219043e005c1538019002a3c6c1f4800301020104766850b3126016cbad401988a2005a009c017008a086400e801500264a5401a83330062052414780188027007400a800f002e0114017826b006a0ccc0a48f1b0232004c718936717c23bcc1c280ec805f007400b8035066601c400a8219008a00ba01ac035003b087c00e402f83ea37f40a480cd00720a3c00982b1140e38c422a401d802e0d440318449054e032c1cf802e802f007401b8047043e005c902821f003a005c01b8635080a005401e9295007e34d4718403f803a00f41358015006e087c00b8635080a011c007803f0086554405c844680870e1c1948748807f18d40078ef307e211a49b3403d806e007410c821f002e18d420281b9286e1d7c00c4037803a00dc04a8015001e0fa410f82a701024f84ac98ecd1096226401e814100b900f692398dd308a465a01bc01d006b0fa41538052803b0594148801d00360f74135823100c100be4de8ecc803b00bc995802f308e00bc01a802f043e03ec17e89bd0432000c1488095003a0b1cc91817d060216f44ac85c1016605fa00ec03b2a5e007201ac0030b7a0692017c165003600bc13594a90522000c16b8363046215542969366805f0a44afc80350616087c15384490006120423e8555317a02043d8802f1d9900d614882a705ae059400d826b06c608c42248003010201643d8402f807a0fdc5164021801246a2005c39f0046002c0068021000a00da010c02f00460e7c005800d01ba03ec20694870436008400784030cb644dc05e8095011e02a413c833b0fc200d41e5943701c6170c3088421125611fc44785812fb256bc5ce4035807602f41b18b3b14320c4c49e4021805e103494a821b0046003c01088e302b65542018c50908ca125424981c528e100be0188003290e008c0178021003a5734189806c806300bc94a801a805f155406f98db0186046c06f98db017a00440dc83730fde0f744a080a50b62265a010c39f01ba0034005c00b3225006e00881b880170014a334007800e06e400a83e90042006c203840d004650dc09c802f0246002494881b9049a002c17980311e9e3d6c1cb82391e963b32018c0811d9a00c415d90a880633b3440282bb232500be00495c48043006c0108007002a101c09c80fa80430cec0048c52800f002c00a83e900a200840038f1b004b031c22482f28043002c01292a1002a00bc02881f304d6008403082312f122754a4a958905d200ea017c02525420d8c015c035001900962a780218a2e15240128021005631e4005964f0602306a015c5170a920094010800b002a0fa4017803104e6043c01f865b005617044ff826b053100fe139810f079e13bc005801507d2145c01f802b0b82031c05b89ff1fca59dc7d4403f821e09cc00480a12fda0a6428e80c88063145c1f48549004a0084017843900160054018810504d608144d885c1005665e4180810680570f3caf080912e261d8420c83ad075e081c19e84b9005500c628b83e90a920094010802f2fda5aa41e784ef07d200c4004800b213e59dc8c440318d5a02ea017c43909de09ac017991f01c25aa45fd800b2d520c04b278bec805f0a641398293021e5a2c47b928711764c549c383010cd100861358020804b152428b802f012a023c0548b3b004a00c45e180b117b2376c5f140318152023c059831d0eaa2f8a012c08f016602a4b5487e70b3200940d192bd01a2))) (q (ReplayFast.packedGroup 3 0x480c00b9803196246247808175221d00460068005000e1124007803300560a9c00180110436008c9488f1b03fa210c434801524e6600c6588959238a443c5178020802b00cc01582a7000a003400780070022008c94881fd108621a4901800100063c6c10d8449002e00548df8f492122113c22c83ef145e45fc69280c1231900460008f1b005100160038449001a4bfc0024007801a3c6c007803300560a9c00180070022004c10d8023252207f44258849113221dc00c95f1001e00049bc4019a1fe42248b6917b05b618b2008c0070022004c10d8003001a003c06f9291006600ac15381fd0032210a00dd0ff22f6) (q (ReplayFast.packedGroup 2 0x7f44258899001a001c005800d000a003c009803300560a9c94881fd109221dc001821b0031003600280070892003c006803300560a9c0018011002a004c10d802325223c6c0fe884324e6600c4ac8869238a006cac984d3004100560068005000e003c019802b054e000c009821b00464a4478d81fd1086) (ReplayFast.packedGroup 1 0x200b400280031e3600ea002c009000257340048001005a001c22480c7006600ac15380052522)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38877 : (runProg 6 (evenMask 217) (s38877,get4 s38877 0) p38877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h28 h40 h76 h78 h82 h84 h86 h88 h92 h104 h106 h124 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,Z7029,(R u1 Z3 1)⟩,⟨Z934,Z4450,Z934,Z934⟩,⟨Z1846,(R Z5104 u78 78),Z1846,Z1846⟩,⟨(R u113 Z2530 113),Z5807,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3595,Z7351,(R Z167 u20 20)⟩,⟨Z1235,(R Z4728 u126 126),Z1235,Z1235⟩,⟨(R Z1976 u104 104),(R (R (R Z5192 u78 78) u124 124) u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2712 49),Z6126,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z390,Z3763,(R (R Z7598 u40 40) u104 104),Z390⟩,⟨(R u28 Z1404 28),Z4859,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2219,Z5555,Z2219,Z2219⟩,⟨Z2896,(R (R Z6645 u40 40) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z621 15),(R Z4048 u126 126),(R (R Z7776 u40 40) u104 104),(R u15 Z621 15)⟩,⟨Z1606,(R Z4988 u76 76),Z1606,Z1606⟩,⟨Z2348,(R Z5710 u106 106),Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z6874,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3405,Z7078,(R u65 Z28 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4520,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1871,(R Z5128 u78 78),Z1871,Z1871⟩,⟨(R u49 Z2547 49),(R (R Z5845 u106 106) u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R (R Z7382 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1285,(R (R Z4750 u76 76) u126 126),Z1285,Z1285⟩,⟨Z2087,Z5456,Z2087,Z2087⟩,⟨(R u22 Z2757 22),Z6314,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3827,Z7696,(R u65 Z446 65)⟩,⟨Z1479,Z4894,Z1479,Z1479⟩,⟨Z2247,(R Z5582 u124 124),Z2247,Z2247⟩,⟨(R u113 Z2947 113),Z6728,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z692,(R (R Z4120 u76 76) u126 126),Z7815,Z692⟩,⟨Z1723,(R (R Z5010 u76 76) u124 124),Z1723,Z1723⟩,⟨Z2365,(R Z5730 u124 124),Z2365,Z2365⟩,⟨Z3198,Z6921,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3467,Z7135,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u22 Z1084 22),(R Z4552 u126 126),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1918,(R Z5153 u78 78),Z1918,Z1918⟩,⟨(R u49 Z2598 49),(R (R Z5871 u124 124) u126 126),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3686,Z7444,(R (R Z294 u78 78) u86 86)⟩,⟨(R u18 Z1306 18),Z4803,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2134 u106 106),(R (R Z5492 u106 106) u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2804 u86 86) u126 126),Z6522,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨Z483,Z3866,Z7727,Z483⟩,⟨Z1503,(R (R Z4918 u76 76) u78 78),Z1503,Z1503⟩,⟨Z2263,(R Z5616 u126 126),Z2263,Z2263⟩,⟨Z2988,Z6790,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z742 79),(R Z4174 u78 78),Z7833,(R u79 Z742 79)⟩,⟨Z1770,(R (R Z5029 u76 76) u106 106),Z1770,Z1770⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5758,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z6969,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,Z7164,(R u65 Z117 65)⟩,⟨(R u88 Z1165 88),(R (R Z4667 u106 106) u124 124),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1949,(R (R Z5172 u78 78) u106 106),Z1949,Z1949⟩,⟨Z2664,Z6018,Z2664,Z2664⟩⟩,⟨⟨(R u79 Z335 79),Z3726,(R (R Z7473 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1356,(R Z4831 u106 106),Z1356,Z1356⟩,⟨Z2151,Z5532,Z2151,Z2151⟩,⟨(R u127 Z2849 127),Z6598,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3903 u78 78),Z7755,(R u79 Z556 79)⟩,⟨(R u22 Z1520 22),(R Z4969 u76 76),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2318,(R Z5662 u126 126),Z2318,Z2318⟩,⟨(R u127 Z3061 127),(R (R Z6849 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4346,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1813,(R (R Z5052 u76 76) u124 124),Z1813,Z1813⟩,⟨(R Z2501 u104 104),Z5783,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3269 63),Z7000,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,Z7034,(R u1 Z9 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4466 u126 126),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1853,(R (R Z5108 u78 78) u106 106),Z1853,Z1853⟩,⟨(R u113 Z2534 113),(R (R Z5816 u124 124) u126 126),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3616,Z7360,(R u84 Z183 84)⟩,⟨(R Z1259 u17 17),(R Z4737 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2001 u40 40),(R Z5424 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2731 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3769,(R (R Z7613 u40 40) u104 104),(R Z401 u104 104)⟩,⟨(R u28 Z1413 28),(R Z4866 u124 124),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2230,(R Z5564 u124 124),Z2230,Z2230⟩,⟨(R Z2906 u104 104),(R (R Z6650 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4063 u76 76),(R (R Z7780 u40 40) u104 104),(R u15 Z634 15)⟩,⟨(R u88 Z1652 88),(R Z4992 u76 76),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2352,Z5714,Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6881,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,(R (R Z7100 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z1037,(R Z4527 u106 106),Z1037,Z1037⟩,⟨Z1893,(R (R Z5136 u78 78) u124 124),Z1893,Z1893⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z5849 u106 106) u126 126),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3652,Z7397,(R u65 Z239 65)⟩,⟨(R u28 (R u18 Z1290 18) 28),(R Z4756 u78 78),(R u28 (R u18 Z1290 18) 28),(R u28 (R u18 Z1290 18) 28)⟩,⟨Z2102,(R Z5462 u124 124),Z2102,Z2102⟩,⟨(R u22 Z2766 22),Z6338,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z452 65),Z3831,(R (R Z7713 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1483,(R Z4901 u124 124),Z1483,Z1483⟩,⟨Z2251,(R (R Z5586 u124 124) u126 126),Z2251,Z2251⟩,⟨(R u113 Z2956 113),Z6740,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z696,(R Z4138 u78 78),(R (R Z7821 u40 40) u104 104),Z696⟩,⟨Z1736,(R (R Z5014 u76 76) u106 106),Z1736,Z1736⟩,⟨Z2369,(R Z5735 u106 106),Z2369,Z2369⟩,⟨Z3202,Z6929,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R (R Z7152 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z4620 u126 126),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z1924,(R (R Z5158 u78 78) u106 106),Z1924,Z1924⟩,⟨(R u113 Z2622 113),Z5970,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3701,Z7450,(R (R Z298 u78 78) u86 86)⟩,⟨Z1324,Z4815,Z1324,Z1324⟩,⟨Z2139,(R Z5505 u126 126),Z2139,Z2139⟩,⟨(R u63 Z2811 63),(R (R Z6542 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3875,Z7731,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u22 Z1508 22),(R Z4953 u76 76),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2273,(R Z5634 u106 106),Z2273,Z2273⟩,⟨(R (R (R Z3012 u106 106) u124 124) u126 126),Z6816,(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z3012 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4184 u78 78) u124 124),Z7839,(R u79 Z747 79)⟩,⟨Z1788,(R (R Z5037 u76 76) u106 106),Z1788,Z1788⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5767 u126 126),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z6987,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,Z7169,(R u65 Z128 65)⟩,⟨Z1181,Z4676,Z1181,Z1181⟩,⟨Z1957,(R (R (R Z5176 u78 78) u106 106) u124 124),Z1957,Z1957⟩,⟨(R Z2672 u20 20),Z6030,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u79 Z344 79),Z3735,Z7484,(R u79 Z344 79)⟩,⟨Z1383,(R Z4836 u124 124),Z1383,Z1383⟩,⟨Z2155,Z5536,Z2155,Z2155⟩,⟨Z2859,Z6626,Z2859,Z2859⟩⟩,⟨⟨(R u28 Z568 28),Z4002,Z7759,(R u28 Z568 28)⟩,⟨(R (R Z1549 u78 78) u126 126),(R Z4974 u76 76),(R (R Z1549 u78 78) u126 126),(R (R Z1549 u78 78) u126 126)⟩,⟨Z2328,(R Z5673 u106 106),Z2328,Z2328⟩,⟨Z3073,(R (R Z6856 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z766 15),(R Z4362 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1818,(R (R (R Z5056 u76 76) u124 124) u126 126),Z1818,Z1818⟩,⟨(R Z2505 u104 104),(R Z5787 u126 126),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3273 63),Z7008,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R (R Z7061 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u84 Z951 84),Z4482,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1860,(R Z5112 u78 78),Z1860,Z1860⟩,⟨(R u113 Z2538 113),(R (R Z5821 u106 106) u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3620,Z7368,(R u1 Z199 1)⟩,⟨Z1265,(R Z4741 u76 76),Z1265,Z1265⟩,⟨Z2022,(R Z5430 u126 126),Z2022,Z2022⟩,⟨(R u113 Z2739 113),Z6162,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3793,(R (R Z7617 u40 40) u104 104),(R u1 Z423 1)⟩,⟨(R u28 (R Z1420 u20 20) 28),(R Z4876 u106 106),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2238,(R Z5569 u106 106),Z2238,Z2238⟩,⟨(R u49 Z2920 49),Z6710,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4080 u76 76),Z7794,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5002 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2357,(R Z5718 u106 106),Z2357,Z2357⟩,⟨Z3182,Z6891,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,Z7123,(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),Z4536,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1899,(R (R Z5141 u78 78) u106 106),Z1899,Z1899⟩,⟨(R u113 Z2572 113),(R Z5858 u124 124),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z258,Z3666,Z7434,Z258⟩,⟨(R u18 Z1296 18),(R (R Z4761 u78 78) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2108,(R Z5474 u106 106),Z2108,Z2108⟩,⟨(R u22 Z2773 22),Z6410,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z466,Z3847,(R (R Z7717 u40 40) u104 104),Z466⟩,⟨Z1494,(R (R Z4908 u76 76) u78 78),Z1494,Z1494⟩,⟨Z2255,(R Z5601 u106 106),Z2255,Z2255⟩,⟨Z2968,Z6746,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z730 15),(R Z4148 u78 78),(R (R Z7825 u40 40) u104 104),(R u15 Z730 15)⟩,⟨Z1754,(R (R Z5019 u76 76) u124 124),Z1754,Z1754⟩,⟨Z2376,Z5747,Z2376,Z2376⟩,⟨(R u63 Z3234 63),Z6937,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z88,Z3500,(R (R Z7156 u40 40) u104 104),Z88⟩,⟨(R Z1151 u24 24),(R Z4646 u126 126),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1932,(R Z5162 u78 78),Z1932,Z1932⟩,⟨(R u113 Z2633 113),Z5990,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3707,Z7458,(R u15 Z305 15)⟩,⟨(R Z1337 u92 92),Z4822,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2143,Z5510,Z2143,Z2143⟩,⟨(R u63 Z2821 63),Z6561,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3879,(R (R Z7741 u40 40) u104 104),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1512,(R (R Z4959 u76 76) u106 106),Z1512,Z1512⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5648 u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3016 u106 106) u126 126),Z6837,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z751 79),Z4318,Z7846,(R u79 Z751 79)⟩,⟨Z1797,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1797,Z1797⟩,⟨(R Z2475 u40 40),(R (R Z5772 u106 106) u124 124),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3260 127),Z6991,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z141,Z3561,Z7305,Z141⟩,⟨(R u88 Z1216 88),Z4698,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1967,(R Z5183 u78 78),Z1967,Z1967⟩,⟨(R u84 Z2683 84),(R (R Z6073 u40 40) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z354,Z3746,Z7578,Z354⟩,⟨(R Z1390 u92 92),Z4845,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2191,(R Z5541 u126 126),Z2191,Z2191⟩,⟨(R Z2881 u24 24),(R (R Z6633 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z580,Z4018,Z7763,Z580⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4978 u76 76) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2338,(R Z5690 u106 106),Z2338,Z2338⟩,⟨Z3085,(R (R Z6864 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z793 79),Z4402,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1826,(R Z5093 u78 78),Z1826,Z1826⟩,⟨(R u49 Z2515 49),(R Z5796 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7018 u40 40) u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,Z7069,(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4498,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1867 u104 104),(R (R Z5120 u78 78) u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2543 49),(R (R Z5837 u124 124) u126 126),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R (R Z7378 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1274,(R Z4746 u76 76),Z1274,Z1274⟩,⟨(R Z2028 u104 104),(R Z5447 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2750,(R (R Z6266 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z3800,Z7692,(R u65 Z434 65)⟩,⟨Z1457,(R Z4885 u106 106),Z1457,Z1457⟩,⟨Z2243,Z5577,Z2243,Z2243⟩,⟨(R u49 Z2932 49),Z6721,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z688,(R Z4108 u76 76),(R (R Z7799 u40 40) u104 104),Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5006 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2361,Z5722,Z2361,Z2361⟩,⟨Z3194,Z6896,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3460,Z7131,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1075,Z4544,Z1075,Z1075⟩,⟨Z1906,(R Z5148 u78 78),Z1906,Z1906⟩,⟨Z2594,(R Z5867 u126 126),Z2594,Z2594⟩⟩,⟨⟨(R u22 Z267 22),Z3677,Z7440,(R u22 Z267 22)⟩,⟨(R u28 (R u18 Z1302 18) 28),(R (R Z4766 u78 78) u124 124),(R u28 (R u18 Z1302 18) 28),(R u28 (R u18 Z1302 18) 28)⟩,⟨Z2125,(R Z5486 u124 124),Z2125,Z2125⟩,⟨(R Z2800 u126 126),Z6442,(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨Z476,Z3858,Z7723,Z476⟩,⟨Z1499,(R (R Z4913 u76 76) u78 78),Z1499,Z1499⟩,⟨Z2259,(R Z5606 u124 124),Z2259,Z2259⟩,⟨Z2981,Z6783,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4164 u78 78) u106 106),(R (R Z7829 u40 40) u104 104),(R u15 Z735 15)⟩,⟨Z1761,(R Z5025 u76 76),Z1761,Z1761⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z5751 u126 126),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u63 Z3244 63),Z6945,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3527,Z7160,(R u1 Z102 1)⟩,⟨(R u88 Z1158 88),(R Z4656 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1942,(R Z5166 u78 78),Z1942,Z1942⟩,⟨Z2645,(R (R Z6001 u40 40) u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u15 Z320 15),Z3721,(R (R Z7469 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1341,Z4826,Z1341,Z1341⟩,⟨Z2147,Z5518,Z2147,Z2147⟩,⟨(R u127 Z2840 127),(R (R Z6575 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3883,(R (R Z7751 u40 40) u104 104),(R u15 Z524 15)⟩,⟨Z1516,(R (R Z4965 u76 76) u126 126),Z1516,Z1516⟩,⟨Z2300,Z5653,Z2300,Z2300⟩,⟨(R u63 Z3025 63),Z6843,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z758,Z4336,Z7852,Z758⟩,⟨Z1808,(R Z5047 u76 76),Z1808,Z1808⟩,⟨(R Z2479 u40 40),(R Z5778 u126 126),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3265 63),Z6996,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3587,(R (R Z7346 u40 40) u104 104),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4716 u124 124),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z1971 u104 104),(R (R Z5188 u78 78) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2694 u124 124),Z6090,(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3759,Z7587,(R (R Z378 u24 24) u40 40)⟩,⟨(R u28 Z1397 28),Z4850,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2212,Z5547,Z2212,Z2212⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6639 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z587,Z4034,Z7767,Z587⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4983 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2343,(R Z5705 u124 124),Z2343,Z2343⟩,⟨(R u28 Z3091 28),(R (R Z6868 u40 40) u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4422,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1833,(R Z5099 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2526 113),(R (R Z5800 u106 106) u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,Z7022,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,Z7030,(R u1 Z5 1)⟩,⟨(R (R Z938 u17 17) u20 20),Z4458,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z1847,(R Z5105 u78 78),Z1847,Z1847⟩,⟨(R u113 Z2531 113),(R Z5812 u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3613,(R (R Z7355 u40 40) u104 104),(R u84 Z173 84)⟩,⟨Z1241,(R (R Z4730 u124 124) u126 126),Z1241,Z1241⟩,⟨Z1977,Z5418,Z1977,Z1977⟩,⟨(R u49 Z2717 49),Z6130,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3764,Z7603,(R u88 Z391 88)⟩,⟨(R u28 Z1406 28),Z4860,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2223,Z5556,Z2223,Z2223⟩,⟨(R u88 Z2898 88),(R (R Z6646 u40 40) u104 104),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4050 u76 76) u78 78),(R (R Z7777 u40 40) u104 104),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),(R (R Z4989 u76 76) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2349,Z5711,Z2349,Z2349⟩,⟨(R u63 Z3140 63),Z6876,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,Z7080,(R u65 Z29 65)⟩,⟨Z1023,Z4522,Z1023,Z1023⟩,⟨Z1873,(R Z5129 u78 78),Z1873,Z1873⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z5846 u106 106) u126 126),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3647,Z7387,(R u65 Z233 65)⟩,⟨Z1286,(R Z4753 u78 78),Z1286,Z1286⟩,⟨Z2089,(R Z5457 u106 106),Z2089,Z2089⟩,⟨Z2761,Z6318,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z447 65),Z3828,(R (R Z7698 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1480,(R Z4897 u126 126),Z1480,Z1480⟩,⟨Z2248,(R Z5583 u126 126),Z2248,Z2248⟩,⟨(R u113 Z2952 113),Z6729,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z693,(R Z4130 u78 78),(R (R Z7818 u40 40) u104 104),Z693⟩,⟨Z1729,(R (R Z5011 u76 76) u126 126),Z1729,Z1729⟩,⟨Z2366,(R Z5731 u126 126),Z2366,Z2366⟩,⟨Z3199,Z6922,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,Z7136,(R u65 Z62 65)⟩,⟨(R u22 Z1086 22),(R Z4583 u124 124),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1920,(R Z5154 u78 78),Z1920,Z1920⟩,⟨(R u49 Z2609 49),(R (R Z5872 u124 124) u126 126),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3688,(R (R Z7446 u40 40) u104 104),(R Z295 u78 78)⟩,⟨(R u18 Z1308 18),(R Z4806 u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2135,(R (R Z5493 u106 106) u126 126),Z2135,Z2135⟩,⟨(R (R Z2805 u86 86) u126 126),Z6526,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨Z484,Z3868,Z7728,Z484⟩,⟨Z1504,(R (R (R Z4919 u76 76) u78 78) u124 124),Z1504,Z1504⟩,⟨Z2264,(R Z5618 u106 106),Z2264,Z2264⟩,⟨Z2989,Z6791,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z743 79),(R Z4176 u78 78),Z7835,(R u79 Z743 79)⟩,⟨Z1782,(R Z5032 u76 76),Z1782,Z1782⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5759 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z6970,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z7165,(R u65 Z118 65)⟩,⟨Z1167,(R (R Z4668 u106 106) u124 124),Z1167,Z1167⟩,⟨(R Z1950 u40 40),(R (R Z5173 u78 78) u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2669 u20 20),Z6019,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u79 Z340 79),Z3729,Z7477,(R u79 Z340 79)⟩,⟨Z1361,Z4832,Z1361,Z1361⟩,⟨Z2152,Z5533,Z2152,Z2152⟩,⟨(R u127 Z2850 127),(R (R Z6603 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3963,Z7756,(R u79 Z557 79)⟩,⟨Z1527,(R Z4970 u76 76),Z1527,Z1527⟩,⟨Z2319,Z5669,Z2319,Z2319⟩,⟨(R u127 Z3062 127),Z6852,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4350,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,(R (R Z5053 u76 76) u126 126),Z1814,Z1814⟩,⟨(R Z2502 u104 104),(R Z5784 u124 124),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3270 63),(R (R Z7002 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z7035,(R u1 Z12 1)⟩,⟨(R u84 Z948 84),(R Z4468 u126 126),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1854,(R Z5109 u78 78),Z1854,Z1854⟩,⟨(R u113 Z2535 113),(R Z5817 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3617,Z7361,(R u84 Z186 84)⟩,⟨(R Z1260 u17 17),(R Z4738 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2002 u40 40),Z5427,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2732 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z406,Z3771,(R (R Z7614 u40 40) u104 104),Z406⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z4867 u126 126),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2235,(R Z5565 u126 126),Z2235,Z2235⟩,⟨Z2912,(R (R Z6651 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z656 79),(R Z4070 u76 76),(R (R Z7781 u40 40) u104 104),(R u79 Z656 79)⟩,⟨(R Z1655 u92 92),(R Z4993 u76 76),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2353,(R Z5715 u124 124),Z2353,Z2353⟩,⟨(R u127 Z3165 127),Z6886,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,Z7106,(R u65 Z34 65)⟩,⟨Z1063,(R Z4528 u106 106),Z1063,Z1063⟩,⟨Z1894,(R (R Z5137 u78 78) u126 126),Z1894,Z1894⟩,⟨(R u113 Z2568 113),(R (R Z5850 u106 106) u124 124),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z244,Z3661,Z7412,Z244⟩,⟨(R u28 Z1291 28),(R Z4757 u78 78),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2104,Z5469,Z2104,Z2104⟩,⟨Z2767,Z6342,Z2767,Z2767⟩⟩,⟨⟨Z455,Z3832,(R (R Z7714 u40 40) u104 104),Z455⟩,⟨Z1490,(R (R Z4903 u124 124) u126 126),Z1490,Z1490⟩,⟨Z2252,Z5598,Z2252,Z2252⟩,⟨(R u113 Z2958 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z697,(R Z4140 u78 78),(R (R Z7822 u40 40) u104 104),Z697⟩,⟨Z1737,(R Z5015 u76 76),Z1737,Z1737⟩,⟨Z2370,(R (R Z5736 u106 106) u124 124),Z2370,Z2370⟩,⟨Z3203,Z6930,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R (R Z7153 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4624 u106 106),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1929,(R Z5159 u78 78),Z1929,Z1929⟩,⟨(R u113 Z2623 113),Z5978,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3703,Z7451,(R (R Z299 u78 78) u86 86)⟩,⟨Z1333,Z4816,Z1333,Z1333⟩,⟨Z2140,(R Z5506 u124 124),Z2140,Z2140⟩,⟨(R u63 Z2814 63),(R (R Z6543 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3876,Z7732,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u22 Z1509 22),(R Z4955 u76 76),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5636 u106 106) u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3013 u124 124) u126 126),Z6817,(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4186 u78 78) u126 126),Z7841,(R u79 Z748 79)⟩,⟨Z1789,(R (R Z5038 u76 76) u106 106),Z1789,Z1789⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5768 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),Z6988,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3555,Z7171,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4688 u124 124),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1958,(R (R (R Z5177 u78 78) u106 106) u126 126),Z1958,Z1958⟩,⟨(R Z2673 u20 20),Z6058,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u79 Z346 79),Z3739,Z7485,(R u79 Z346 79)⟩,⟨Z1387,(R Z4837 u126 126),Z1387,Z1387⟩,⟨Z2156,Z5538,Z2156,Z2156⟩,⟨Z2860,(R (R Z6629 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u28 Z573 28),Z4006,Z7760,(R u28 Z573 28)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R Z4975 u76 76),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨Z2329,(R Z5678 u124 124),Z2329,Z2329⟩,⟨(R u28 Z3075 28),Z6857,(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4366 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1820,(R Z5088 u78 78),Z1820,Z1820⟩,⟨(R u49 Z2509 49),(R (R Z5788 u124 124) u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7062,(R u65 Z21 65)⟩,⟨(R u84 Z952 84),(R Z4486 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1864,(R (R Z5113 u78 78) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2540 113),(R (R Z5822 u106 106) u126 126),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,Z7369,(R u1 Z201 1)⟩,⟨Z1267,(R Z4742 u76 76),Z1267,Z1267⟩,⟨(R Z2024 u104 104),Z5432,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2743 113),Z6166,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3794,Z7625,(R u1 Z424 1)⟩,⟨Z1447,Z4878,Z1447,Z1447⟩,⟨Z2240,(R (R Z5570 u106 106) u124 124),Z2240,Z2240⟩,⟨(R u49 Z2921 49),Z6713,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4096 u76 76) u106 106),Z7796,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5003 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2358,Z5719,Z2358,Z2358⟩,⟨Z3183,Z6892,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3455,Z7124,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1071 u86 86),Z4538,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1900,(R Z5144 u78 78),Z1900,Z1900⟩,⟨(R u113 Z2573 113),Z5863,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3668,Z7436,(R u22 Z261 22)⟩,⟨(R u18 Z1297 18),(R Z4763 u78 78),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2109,(R Z5479 u124 124),Z2109,Z2109⟩,⟨Z2774,Z6414,Z2774,Z2774⟩⟩,⟨⟨Z471,Z3848,Z7719,Z471⟩,⟨Z1495,(R (R Z4910 u76 76) u78 78),Z1495,Z1495⟩,⟨Z2256,Z5603,Z2256,Z2256⟩,⟨Z2971,Z6747,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z731 15),(R Z4156 u78 78),(R (R Z7826 u40 40) u104 104),(R u15 Z731 15)⟩,⟨Z1757,(R (R Z5020 u76 76) u126 126),Z1757,Z1757⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5748 u124 124),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u63 Z3235 63),(R (R Z6939 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,(R (R Z7157 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),(R Z4648 u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1933,(R (R Z5163 u78 78) u124 124),Z1933,Z1933⟩,⟨(R u113 Z2634 113),Z5991,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3716,Z7459,(R u15 Z308 15)⟩,⟨(R (R Z1338 u82 82) u92 92),Z4823,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2144,Z5511,Z2144,Z2144⟩,⟨(R u63 Z2826 63),Z6562,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z512,Z3880,(R (R Z7748 u40 40) u104 104),Z512⟩,⟨Z1513,(R Z4962 u76 76),Z1513,Z1513⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5649 u126 126),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R (R Z3017 u106 106) u124 124) u126 126),Z6839,(R (R (R Z3017 u106 106) u124 124) u126 126),(R (R (R Z3017 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z752 79),Z4322,Z7847,(R u79 Z752 79)⟩,⟨Z1798,(R Z5043 u76 76),Z1798,Z1798⟩,⟨(R Z2476 u40 40),(R (R Z5773 u106 106) u126 126),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3261 127),Z6992,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z146,Z3581,(R (R Z7325 u40 40) u104 104),Z146⟩,⟨(R u88 Z1217 88),(R Z4706 u126 126),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1968,(R Z5184 u78 78),Z1968,Z1968⟩,⟨(R u84 Z2686 84),(R (R Z6074 u40 40) u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨Z364,Z3747,(R (R Z7581 u40 40) u104 104),Z364⟩,⟨(R Z1392 u92 92),(R Z4847 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2203,Z5543,Z2203,Z2203⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6634 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u28 Z581 28),(R Z4022 u106 106),Z7764,(R u28 Z581 28)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4980 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2340,(R (R Z5691 u106 106) u124 124),Z2340,Z2340⟩,⟨(R u28 Z3086 28),(R (R Z6865 u40 40) u104 104),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u79 Z794 79),Z4406,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1827,(R Z5094 u78 78),Z1827,Z1827⟩,⟨(R u49 Z2518 49),(R Z5797 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,(R (R Z7019 u40 40) u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,Z7072,(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4502,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1868,(R Z5123 u78 78),Z1868,Z1868⟩,⟨(R u49 Z2544 49),(R Z5839 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3641,(R (R Z7379 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1280,(R Z4747 u76 76),Z1280,Z1280⟩,⟨Z2029,(R Z5452 u124 124),Z2029,Z2029⟩,⟨Z2753,Z6298,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z437 65),Z3813,Z7693,(R u65 Z437 65)⟩,⟨Z1470,(R Z4886 u106 106),Z1470,Z1470⟩,⟨Z2244,(R Z5579 u124 124),Z2244,Z2244⟩,⟨(R u113 Z2940 113),Z6723,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z689,(R (R Z4114 u76 76) u124 124),(R (R Z7800 u40 40) u104 104),Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5007 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2362,(R Z5723 u124 124),Z2362,Z2362⟩,⟨Z3195,Z6897,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,Z7132,(R u1 Z42 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z4546 u124 124),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z1911,(R Z5149 u78 78),Z1911,Z1911⟩,⟨(R u49 Z2595 49),(R (R Z5868 u124 124) u126 126),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z269,Z3680,Z7441,Z269⟩,⟨(R u28 (R u18 Z1303 18) 28),(R (R Z4767 u78 78) u126 126),(R u28 (R u18 Z1303 18) 28),(R u28 (R u18 Z1303 18) 28)⟩,⟨(R Z2130 u106 106),(R Z5489 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2801 u86 86) u126 126),Z6494,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨Z478,Z3860,Z7724,Z478⟩,⟨Z1500,(R (R (R Z4914 u76 76) u78 78) u106 106),Z1500,Z1500⟩,⟨Z2260,(R Z5607 u126 126),Z2260,Z2260⟩,⟨Z2984,Z6784,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z738 15),(R Z4168 u78 78),(R (R Z7830 u40 40) u104 104),(R u15 Z738 15)⟩,⟨(R Z1762 u106 106),(R Z5026 u76 76),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R Z5752 u124 124) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3247 63),Z6960,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z7161,(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),(R Z4658 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1943,(R Z5167 u78 78),Z1943,Z1943⟩,⟨Z2647,(R (R Z6002 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z328 79),Z3722,(R (R Z7470 u40 40) u104 104),(R u79 Z328 79)⟩,⟨(R u28 Z1343 28),Z4827,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2148,(R Z5519 u124 124),Z2148,Z2148⟩,⟨(R u127 Z2841 127),Z6578,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3884,(R (R Z7752 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R u22 Z1517 22),(R Z4966 u76 76),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2303,(R Z5656 u106 106),Z2303,Z2303⟩,⟨(R u63 Z3030 63),Z6846,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4338,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,(R Z5048 u76 76),Z1809,Z1809⟩,⟨Z2492,Z5779,Z2492,Z2492⟩,⟨(R u63 Z3266 63),Z6997,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3589,Z7347,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4720 u126 126),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z1972 u104 104),(R (R Z5189 u78 78) u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2700,Z6093,Z2700,Z2700⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3760,(R (R Z7590 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨(R u28 Z1398 28),(R Z4852 u106 106),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2214,Z5548,Z2214,Z2214⟩,⟨Z2886,(R (R Z6641 u40 40) u104 104),Z2886,Z2886⟩⟩,⟨⟨Z618,Z4038,Z7768,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4984 u76 76) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2344,(R (R Z5707 u124 124) u126 126),Z2344,Z2344⟩,⟨Z3092,Z6869,Z3092,Z3092⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4426,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1834,(R (R Z5100 u78 78) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2527 113),(R (R Z5801 u106 106) u126 126),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,Z7023,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3328,Z7031,(R u1 Z7 1)⟩,⟨(R (R Z939 u17 17) u20 20),(R Z4462 u124 124),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1848,(R Z5106 u78 78),Z1848,Z1848⟩,⟨(R u113 Z2532 113),(R Z5813 u126 126),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3614,Z7356,(R u84 Z177 84)⟩,⟨(R Z1256 u17 17),(R (R Z4733 u76 76) u78 78),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1989,Z5420,Z1989,Z1989⟩,⟨(R u49 Z2719 49),Z6134,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3765,(R (R Z7605 u40 40) u104 104),(R u88 Z393 88)⟩,⟨(R u28 Z1407 28),Z4863,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2224,(R Z5557 u124 124),Z2224,Z2224⟩,⟨(R u88 Z2900 88),(R (R Z6647 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4052 u76 76) u78 78),(R (R Z7778 u40 40) u104 104),(R u15 Z630 15)⟩,⟨(R u88 Z1646 88),(R (R Z4990 u76 76) u126 126),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2350,Z5712,Z2350,Z2350⟩,⟨(R u127 Z3162 127),Z6877,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,Z7081,(R u65 Z30 65)⟩,⟨(R u22 Z1025 22),Z4524,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1874,(R (R Z5131 u78 78) u106 106),Z1874,Z1874⟩,⟨(R u49 Z2549 49),(R Z5847 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3649,Z7390,(R u65 Z237 65)⟩,⟨Z1287,(R Z4754 u78 78),Z1287,Z1287⟩,⟨Z2090,Z5460,Z2090,Z2090⟩,⟨(R u22 Z2762 22),(R (R Z6322 u40 40) u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z449 65),Z3829,Z7711,(R u65 Z449 65)⟩,⟨Z1481,(R Z4899 u124 124),Z1481,Z1481⟩,⟨Z2249,(R Z5584 u124 124),Z2249,Z2249⟩,⟨(R u113 Z2953 113),Z6730,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z694,(R Z4132 u78 78),(R (R Z7819 u40 40) u104 104),Z694⟩,⟨Z1734,(R Z5012 u76 76),Z1734,Z1734⟩,⟨Z2367,(R Z5732 u106 106),Z2367,Z2367⟩,⟨Z3200,(R (R Z6925 u40 40) u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R (R Z7138 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z4596 u106 106),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z1922,(R (R Z5155 u78 78) u124 124),Z1922,Z1922⟩,⟨(R u49 Z2610 49),Z5954,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3697,Z7447,(R Z296 u86 86)⟩,⟨Z1320,(R Z4811 u124 124),Z1320,Z1320⟩,⟨Z2137,(R Z5501 u124 124),Z2137,Z2137⟩,⟨Z2806,Z6534,Z2806,Z2806⟩⟩,⟨⟨Z485,Z3873,Z7729,Z485⟩,⟨Z1506,(R (R (R Z4920 u76 76) u78 78) u126 126),Z1506,Z1506⟩,⟨Z2265,(R Z5623 u124 124),Z2265,Z2265⟩,⟨Z2990,Z6810,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z744 79),(R Z4178 u78 78),Z7836,(R u79 Z744 79)⟩,⟨Z1786,(R (R Z5034 u76 76) u124 124),Z1786,Z1786⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5763,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z6982,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,Z7166,(R u65 Z126 65)⟩,⟨Z1168,(R (R Z4670 u106 106) u126 126),Z1168,Z1168⟩,⟨Z1955,(R (R Z5174 u78 78) u106 106),Z1955,Z1955⟩,⟨(R Z2670 u20 20),Z6022,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u79 Z341 79),Z3730,Z7481,(R u79 Z341 79)⟩,⟨Z1381,Z4833,Z1381,Z1381⟩,⟨Z2153,Z5534,Z2153,Z2153⟩,⟨(R u127 Z2852 127),Z6618,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z3978 u78 78),Z7757,(R Z562 u76 76)⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z4971 u76 76),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2326,(R Z5670 u124 124),Z2326,Z2326⟩,⟨(R u127 Z3063 127),Z6853,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4354,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1815,(R (R Z5054 u76 76) u124 124),Z1815,Z1815⟩,⟨Z2503,(R Z5785 u126 126),Z2503,Z2503⟩,⟨(R u63 Z3271 63),Z7006,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3357,Z7036,(R (R u1 Z18 1) u17 17)⟩,⟨(R u84 Z949 84),Z4470,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1858,(R Z5110 u78 78),Z1858,Z1858⟩,⟨(R u113 Z2536 113),(R Z5818 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3618,(R (R Z7363 u40 40) u104 104),(R Z189 u76 76)⟩,⟨Z1262,(R Z4739 u76 76),Z1262,Z1262⟩,⟨Z2015,Z5428,Z2015,Z2015⟩,⟨(R u113 Z2733 113),Z6146,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3773,(R (R Z7615 u40 40) u104 104),(R u1 Z414 1)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z4869 u106 106),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2236,(R Z5567 u106 106),Z2236,Z2236⟩,⟨(R u49 Z2914 49),Z6666,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4072 u76 76),Z7785,(R u79 Z657 79)⟩,⟨Z1659,(R Z4998 u76 76),Z1659,Z1659⟩,⟨Z2354,(R Z5716 u126 126),Z2354,Z2354⟩,⟨(R u127 Z3166 127),Z6888,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z35,Z3436,Z7118,Z35⟩,⟨Z1064,Z4532,Z1064,Z1064⟩,⟨Z1896,(R Z5138 u78 78),Z1896,Z1896⟩,⟨(R u113 Z2569 113),(R (R Z5851 u106 106) u126 126),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z247,Z3663,(R (R Z7416 u40 40) u104 104),Z247⟩,⟨(R u28 Z1292 28),(R Z4758 u78 78),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2105,(R Z5471 u124 124),Z2105,Z2105⟩,⟨(R u22 Z2768 22),Z6346,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z459,Z3842,(R (R Z7715 u40 40) u104 104),Z459⟩,⟨Z1491,(R (R Z4906 u76 76) u78 78),Z1491,Z1491⟩,⟨Z2253,Z5599,Z2253,Z2253⟩,⟨Z2961,Z6742,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z726 15),(R Z4142 u78 78),(R (R Z7823 u40 40) u104 104),(R u15 Z726 15)⟩,⟨Z1750,(R Z5017 u76 76),Z1750,Z1750⟩,⟨Z2372,(R (R Z5737 u106 106) u126 126),Z2372,Z2372⟩,⟨(R u63 Z3232 63),Z6935,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R (R Z7154 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z1129,Z4634,Z1129,Z1129⟩,⟨Z1930,(R Z5160 u78 78),Z1930,Z1930⟩,⟨(R u113 Z2624 113),Z5979,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z300,Z3704,Z7452,Z300⟩,⟨(R (R Z1335 u82 82) u92 92),Z4817,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2141,(R (R Z5508 u124 124) u126 126),Z2141,Z2141⟩,⟨(R u63 Z2815 63),Z6558,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3877,(R (R Z7734 u40 40) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1510,(R Z4956 u76 76),Z1510,Z1510⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5646 u126 126),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R (R (R Z3014 u106 106) u124 124) u126 126),Z6829,(R (R (R Z3014 u106 106) u124 124) u126 126),(R (R (R Z3014 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4188 u78 78) u126 126),Z7842,(R u79 Z749 79)⟩,⟨Z1791,(R (R Z5039 u76 76) u106 106),Z1791,Z1791⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5769 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z6989,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,Z7172,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4692 u126 126),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z1959,(R Z5178 u78 78),Z1959,Z1959⟩,⟨Z2679,Z6062,Z2679,Z2679⟩⟩,⟨⟨Z349,Z3742,Z7486,Z349⟩,⟨(R Z1388 u92 92),Z4839,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2158,Z5539,Z2158,Z2158⟩,⟨Z2870,(R (R Z6630 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u28 Z577 28),Z4008,Z7761,(R u28 Z577 28)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R Z4976 u76 76),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨Z2330,(R Z5688 u106 106),Z2330,Z2330⟩,⟨(R u28 Z3080 28),Z6859,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4368 u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1821,(R Z5089 u78 78),Z1821,Z1821⟩,⟨(R u49 Z2511 49),(R Z5789 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,Z7063,(R u65 Z22 65)⟩,⟨Z961,(R Z4488 u106 106),Z961,Z961⟩,⟨(R Z1865 u104 104),(R (R Z5114 u78 78) u126 126),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2541,Z5829,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z207 1),Z3633,(R (R Z7370 u40 40) u104 104),(R u1 Z207 1)⟩,⟨Z1268,(R Z4743 u76 76),Z1268,Z1268⟩,⟨(R Z2025 u104 104),(R Z5436 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2744 113),Z6255,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3797,(R (R Z7690 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1452,(R Z4881 u124 124),Z1452,Z1452⟩,⟨Z2241,(R (R Z5571 u106 106) u126 126),Z2241,Z2241⟩,⟨(R u49 Z2929 49),Z6716,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4098 u76 76),(R (R Z7797 u40 40) u104 104),(R Z669 u78 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5004 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2359,Z5720,Z2359,Z2359⟩,⟨Z3186,(R (R Z6894 u40 40) u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,Z7127,(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),Z4540,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1901,(R (R Z5146 u78 78) u124 124),Z1901,Z1901⟩,⟨(R u113 Z2575 113),(R Z5864 u124 124),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z262,Z3670,(R (R Z7437 u40 40) u104 104),Z262⟩,⟨Z1298,(R Z4764 u78 78),Z1298,Z1298⟩,⟨Z2121,(R Z5481 u106 106),Z2121,Z2121⟩,⟨Z2782,(R (R Z6422 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z472,Z3849,Z7721,Z472⟩,⟨Z1496,(R (R Z4911 u76 76) u78 78),Z1496,Z1496⟩,⟨Z2257,Z5604,Z2257,Z2257⟩,⟨Z2977,(R (R Z6772 u40 40) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z732 15),(R Z4158 u78 78),(R (R Z7827 u40 40) u104 104),(R u15 Z732 15)⟩,⟨(R Z1759 u106 106),(R (R Z5022 u76 76) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5749 u126 126),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u63 Z3238 63),Z6941,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,Z7158,(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),(R Z4652 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1934,(R (R Z5164 u78 78) u126 126),Z1934,Z1934⟩,⟨(R u113 Z2635 113),Z5994,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3718,(R (R Z7461 u40 40) u104 104),(R u15 Z309 15)⟩,⟨(R Z1339 u82 82),(R Z4824 u124 124),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2145,(R Z5514 u106 106),Z2145,Z2145⟩,⟨(R u127 Z2834 127),Z6566,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3881,(R (R Z7749 u40 40) u104 104),(R u15 Z518 15)⟩,⟨(R u22 Z1514 22),(R Z4963 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5650 u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3018,(R (R Z6841 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z754 79),Z4326,Z7848,(R u79 Z754 79)⟩,⟨Z1799,(R (R Z5045 u76 76) u124 124),Z1799,Z1799⟩,⟨Z2477,Z5775,Z2477,Z2477⟩,⟨(R u127 Z3263 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z152,Z3582,Z7343,Z152⟩,⟨(R u88 Z1218 88),(R Z4708 u126 126),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1969,(R (R Z5186 u78 78) u126 126),Z1969,Z1969⟩,⟨(R u84 Z2689 84),(R (R Z6075 u40 40) u104 104),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R Z374 u24 24),Z3756,Z7584,(R Z374 u24 24)⟩,⟨Z1393,(R Z4848 u126 126),Z1393,Z1393⟩,⟨Z2204,(R Z5544 u106 106),Z2204,Z2204⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6635 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u28 Z582 28),(R Z4024 u106 106),Z7765,(R u28 Z582 28)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4981 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2341,(R (R Z5692 u106 106) u126 126),Z2341,Z2341⟩,⟨(R u28 Z3087 28),(R (R Z6866 u40 40) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4410,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1828,(R (R Z5095 u78 78) u106 106),Z1828,Z1828⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5798 u106 106),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3318,(R (R Z7020 u40 40) u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3397,(R (R Z7075 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u84 Z1006 84),(R Z4510 u126 126),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1869 u104 104),(R (R Z5125 u78 78) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z5841 u106 106) u124 124),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R (R Z7380 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1282,(R Z4748 u76 76),Z1282,Z1282⟩,⟨Z2083,Z5454,Z2083,Z2083⟩,⟨Z2755,Z6306,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z440 65),Z3823,Z7694,(R u65 Z440 65)⟩,⟨Z1471,(R (R Z4887 u106 106) u124 124),Z1471,Z1471⟩,⟨Z2245,(R Z5580 u126 126),Z2245,Z2245⟩,⟨(R u113 Z2943 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z690,(R (R Z4116 u76 76) u124 124),(R (R Z7801 u40 40) u104 104),Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5008 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2363,(R Z5724 u126 126),Z2363,Z2363⟩,⟨Z3196,Z6899,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3464,Z7133,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z4548 u124 124),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z1912,(R (R Z5150 u78 78) u106 106),Z1912,Z1912⟩,⟨(R u49 Z2596 49),(R Z5869 u124 124),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z277,Z3682,Z7442,Z277⟩,⟨(R u28 Z1304 28),Z4799,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R Z2131 u106 106),(R Z5490 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2802 u86 86),(R (R Z6506 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z480,Z3861,Z7725,Z480⟩,⟨Z1501,(R (R Z4915 u76 76) u78 78),Z1501,Z1501⟩,⟨Z2261,Z5614,Z2261,Z2261⟩,⟨Z2986,Z6785,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z739 15),(R Z4170 u78 78),(R (R Z7831 u40 40) u104 104),(R u15 Z739 15)⟩,⟨(R Z1763 u106 106),(R (R Z5027 u76 76) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z5754 u106 106),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u127 Z3248 127),(R (R Z6964 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,Z7162,(R u65 Z115 65)⟩,⟨(R u88 Z1161 88),(R Z4660 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1944,(R Z5168 u78 78),Z1944,Z1944⟩,⟨Z2655,(R (R Z6003 u40 40) u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u79 Z331 79),Z3724,(R (R Z7471 u40 40) u104 104),(R u79 Z331 79)⟩,⟨(R u28 Z1350 28),Z4829,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2149,Z5521,Z2149,Z2149⟩,⟨(R u127 Z2846 127),Z6590,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3885,(R (R Z7753 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R u22 Z1518 22),(R Z4967 u76 76),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2304,Z5659,Z2304,Z2304⟩,⟨(R u127 Z3056 127),Z6847,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4342 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1810,(R (R Z5050 u76 76) u126 126),Z1810,Z1810⟩,⟨Z2493,Z5780,Z2493,Z2493⟩,⟨(R u63 Z3267 63),Z6998,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3591,Z7348,(R Z165 u20 20)⟩,⟨(R u88 Z1228 88),(R Z4722 u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1973 u104 104),(R (R Z5190 u78 78) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2706 49),Z6094,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3761,Z7592,(R u88 Z382 88)⟩,⟨(R u28 Z1400 28),Z4855,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2217,(R Z5550 u126 126),Z2217,Z2217⟩,⟨(R u88 Z2889 88),(R (R Z6642 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4042 u124 124),(R (R Z7769 u40 40) u104 104),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4986 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2345,Z5708,Z2345,Z2345⟩,⟨Z3124,Z6870,Z3124,Z3124⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4428,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1838,(R (R Z5101 u78 78) u126 126),Z1838,Z1838⟩,⟨(R u113 Z2528 113),Z5803,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,Z7026,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3351,Z7033,(R u1 Z8 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4464 u124 124),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1852,(R Z5107 u78 78),Z1852,Z1852⟩,⟨(R u113 Z2533 113),(R Z5814 u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3615,Z7357,(R u84 Z179 84)⟩,⟨(R Z1257 u17 17),(R Z4736 u76 76),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z1990,Z5421,Z1990,Z1990⟩,⟨(R u113 Z2727 113),(R (R Z6141 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3767,(R (R Z7612 u40 40) u104 104),(R u88 Z396 88)⟩,⟨(R u28 Z1410 28),Z4864,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2229,(R Z5558 u126 126),Z2229,Z2229⟩,⟨(R u88 Z2903 88),(R (R Z6649 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4062 u76 76),(R (R Z7779 u40 40) u104 104),(R u15 Z632 15)⟩,⟨(R u88 Z1647 88),(R Z4991 u76 76),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2351,Z5713,Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6879,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,Z7096,(R u65 Z31 65)⟩,⟨(R u22 Z1027 22),(R Z4526 u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1892,(R Z5134 u78 78),Z1892,Z1892⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z5848 u106 106) u124 124),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3651,Z7391,(R u65 Z238 65)⟩,⟨Z1288,(R Z4755 u78 78),Z1288,Z1288⟩,⟨Z2093,Z5461,Z2093,Z2093⟩,⟨(R u22 Z2763 22),(R (R Z6323 u40 40) u104 104),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u65 Z450 65),Z3830,(R (R Z7712 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1482,(R Z4900 u126 126),Z1482,Z1482⟩,⟨Z2250,(R Z5585 u126 126),Z2250,Z2250⟩,⟨(R u113 Z2955 113),Z6738,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z695,(R Z4134 u78 78),(R (R Z7820 u40 40) u104 104),Z695⟩,⟨Z1735,(R Z5013 u76 76),Z1735,Z1735⟩,⟨Z2368,(R Z5734 u106 106),Z2368,Z2368⟩,⟨Z3201,Z6927,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R (R Z7145 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z4610,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z1923,(R (R Z5156 u78 78) u126 126),Z1923,Z1923⟩,⟨(R u113 Z2621 113),Z5959,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3699,Z7448,(R (R Z297 u78 78) u86 86)⟩,⟨Z1321,Z4813,Z1321,Z1321⟩,⟨Z2138,(R Z5504 u124 124),Z2138,Z2138⟩,⟨(R u63 Z2808 63),(R (R Z6541 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3874,Z7730,(R (R Z506 u76 76) u78 78)⟩,⟨Z1507,(R Z4952 u76 76),Z1507,Z1507⟩,⟨Z2267,(R Z5630 u124 124),Z2267,Z2267⟩,⟨Z2991,(R (R Z6811 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z745 79),(R Z4180 u78 78),Z7837,(R u79 Z745 79)⟩,⟨Z1787,(R (R Z5036 u76 76) u106 106),Z1787,Z1787⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5766 u124 124),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z6985 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,Z7168,(R u65 Z127 65)⟩,⟨Z1171,(R (R Z4672 u106 106) u126 126),Z1171,Z1171⟩,⟨Z1956,(R (R Z5175 u78 78) u106 106),Z1956,Z1956⟩,⟨(R Z2671 u20 20),Z6026,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u79 Z343 79),Z3733,Z7483,(R u79 Z343 79)⟩,⟨Z1382,Z4835,Z1382,Z1382⟩,⟨Z2154,(R Z5535 u106 106),Z2154,Z2154⟩,⟨Z2855,Z6622,Z2855,Z2855⟩⟩,⟨⟨Z567,Z3994,Z7758,Z567⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z4972 u76 76) u106 106),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2327,(R Z5671 u126 126),Z2327,Z2327⟩,⟨(R Z3068 u124 124),Z6854,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z765 15),Z4358,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,(R (R Z5055 u76 76) u126 126),Z1817,Z1817⟩,⟨(R Z2504 u104 104),(R Z5786 u124 124),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3272 63),Z7007,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z7058,(R u65 Z19 65)⟩,⟨(R u84 Z950 84),Z4472,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1859,(R Z5111 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2537 113),(R Z5819 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z194,Z3619,Z7366,Z194⟩,⟨Z1264,(R Z4740 u76 76),Z1264,Z1264⟩,⟨Z2016,(R Z5429 u124 124),Z2016,Z2016⟩,⟨(R u113 Z2738 113),Z6158,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3774,(R (R Z7616 u40 40) u104 104),(R u1 Z415 1)⟩,⟨(R u28 (R Z1418 u20 20) 28),(R Z4874 u124 124),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2237,(R Z5568 u106 106),Z2237,Z2237⟩,⟨(R u49 Z2917 49),Z6702,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4078 u76 76),Z7792,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5001 u76 76) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2355,Z5717,Z2355,Z2355⟩,⟨(R Z3175 u126 126),Z6890,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R (R Z7121 u40 40) u104 104),(R u1 Z36 1)⟩,⟨Z1065,Z4534,Z1065,Z1065⟩,⟨Z1897,(R Z5139 u78 78),Z1897,Z1897⟩,⟨(R u113 Z2570 113),(R (R (R Z5852 u106 106) u124 124) u126 126),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z249,Z3665,Z7422,Z249⟩,⟨(R u18 Z1293 18),(R Z4759 u78 78),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2107,(R Z5472 u126 126),Z2107,Z2107⟩,⟨(R u22 Z2769 22),Z6406,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z465,Z3843,(R (R Z7716 u40 40) u104 104),Z465⟩,⟨Z1492,(R (R Z4907 u76 76) u78 78),Z1492,Z1492⟩,⟨Z2254,Z5600,Z2254,Z2254⟩,⟨Z2965,Z6743,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z728 15),(R Z4146 u78 78),(R (R Z7824 u40 40) u104 104),(R u15 Z728 15)⟩,⟨Z1751,(R Z5018 u76 76),Z1751,Z1751⟩,⟨Z2373,(R Z5741 u124 124),Z2373,Z2373⟩,⟨(R u63 Z3233 63),Z6936,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3498,(R (R Z7155 u40 40) u104 104),(R Z87 u82 82)⟩,⟨Z1142,Z4638,Z1142,Z1142⟩,⟨Z1931,(R Z5161 u78 78),Z1931,Z1931⟩,⟨(R u113 Z2632 113),Z5986,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3706,(R (R Z7454 u40 40) u104 104),(R u15 Z302 15)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4819 u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2142,Z5509,Z2142,Z2142⟩,⟨(R u63 Z2820 63),Z6559,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3878,Z7739,(R (R Z510 u78 78) u106 106)⟩,⟨(R u22 Z1511 22),(R Z4957 u76 76),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5647,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z6832 u40 40) u104 104),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z750 79),Z4314,Z7845,(R u79 Z750 79)⟩,⟨Z1796,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1796,Z1796⟩,⟨Z2454,(R Z5770 u106 106),Z2454,Z2454⟩,⟨(R u127 Z3259 127),Z6990,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z139,Z3560,Z7296,Z139⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4694,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z1960,(R Z5179 u78 78),Z1960,Z1960⟩,⟨(R u84 Z2680 84),Z6070,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨Z353,Z3745,Z7487,Z353⟩,⟨(R Z1389 u92 92),(R Z4842 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2189,(R Z5540 u124 124),Z2189,Z2189⟩,⟨(R Z2880 u40 40),(R (R Z6631 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u28 Z579 28),Z4014,Z7762,(R u28 Z579 28)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R Z4977 u76 76) u124 124),(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126)⟩,⟨Z2331,(R Z5689 u106 106),Z2331,Z2331⟩,⟨(R u28 Z3084 28),(R (R Z6863 u40 40) u104 104),(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨(R u79 Z792 79),Z4374,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1822,(R Z5092 u78 78),Z1822,Z1822⟩,⟨(R u49 Z2514 49),(R Z5794 u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3300 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3393,Z7067,(R u65 Z23 65)⟩,⟨Z969,Z4494,Z969,Z969⟩,⟨(R Z1866 u104 104),(R Z5116 u78 78),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2542 49),(R Z5835 u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3637,(R (R Z7377 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1273,(R (R Z4744 u76 76) u106 106),Z1273,Z1273⟩,⟨(R Z2027 u104 104),(R Z5441 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2745 113),(R (R Z6265 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z429,Z3799,Z7691,Z429⟩,⟨Z1456,(R Z4884 u106 106),Z1456,Z1456⟩,⟨Z2242,(R Z5576 u126 126),Z2242,Z2242⟩,⟨(R u49 Z2930 49),Z6720,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z686,(R Z4100 u76 76),(R (R Z7798 u40 40) u104 104),Z686⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5005 u76 76) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2360,Z5721,Z2360,Z2360⟩,⟨Z3189,Z6895,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R (R Z7130 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),Z4542,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1905,(R (R Z5147 u78 78) u126 126),Z1905,Z1905⟩,⟨(R Z2593 u82 82),(R Z5865 u126 126),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u22 Z263 22),Z3672,Z7439,(R u22 Z263 22)⟩,⟨(R u28 (R u18 Z1299 18) 28),(R Z4765 u78 78),(R u28 (R u18 Z1299 18) 28),(R u28 (R u18 Z1299 18) 28)⟩,⟨Z2122,Z5484,Z2122,Z2122⟩,⟨Z2791,(R (R Z6423 u40 40) u104 104),Z2791,Z2791⟩⟩,⟨⟨Z475,Z3854,Z7722,Z475⟩,⟨Z1497,(R (R Z4912 u76 76) u78 78),Z1497,Z1497⟩,⟨Z2258,Z5605,Z2258,Z2258⟩,⟨Z2978,Z6782,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4162 u78 78) u106 106),(R (R Z7828 u40 40) u104 104),(R u15 Z733 15)⟩,⟨(R Z1760 u106 106),(R Z5023 u76 76),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z5750 u124 124),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3241 63),Z6943,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,Z7159,(R u1 Z101 1)⟩,⟨(R u88 Z1156 88),(R Z4654 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1941,(R (R Z5165 u78 78) u106 106),Z1941,Z1941⟩,⟨(R u113 Z2636 113),Z5998,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3719,(R (R Z7468 u40 40) u104 104),(R u15 Z317 15)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z4825 u126 126),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2146,Z5517,Z2146,Z2146⟩,⟨(R u127 Z2837 127),(R (R Z6574 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3882,(R (R Z7750 u40 40) u104 104),(R u15 Z519 15)⟩,⟨(R u22 Z1515 22),(R (R Z4964 u76 76) u124 124),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2295,(R (R Z5652 u124 124) u126 126),Z2295,Z2295⟩,⟨(R u63 Z3024 63),Z6842,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4328,Z7850,(R u79 Z757 79)⟩,⟨Z1800,(R (R Z5046 u76 76) u126 126),Z1800,Z1800⟩,⟨(R Z2478 u40 40),(R Z5777 u124 124),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3264,Z6995,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z159,Z3585,Z7344,Z159⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4710,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z1970,(R Z5187 u78 78),Z1970,Z1970⟩,⟨(R u84 Z2692 84),Z6078,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3758,Z7586,(R (R Z377 u24 24) u40 40)⟩,⟨(R u28 Z1395 28),Z4849,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2209,Z5546,Z2209,Z2209⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6636 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u28 Z585 28),Z4030,Z7766,(R u28 Z585 28)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4982 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2342,(R Z5704 u126 126),Z2342,Z2342⟩,⟨(R u28 Z3089 28),(R (R Z6867 u40 40) u104 104),(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4418 u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1832,(R Z5098 u78 78),Z1832,Z1832⟩,⟨(R u113 Z2525 113),(R Z5799 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,(R (R Z7021 u40 40) u104 104),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3399,Z7077,(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4516,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z1870 u104 104),(R Z5127 u78 78),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2546 49),(R Z5843 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R (R Z7381 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1283,(R (R Z4749 u76 76) u124 124),Z1283,Z1283⟩,⟨Z2084,Z5455,Z2084,Z2084⟩,⟨Z2756,Z6310,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z441 65),Z3826,Z7695,(R u65 Z441 65)⟩,⟨Z1478,(R (R Z4888 u106 106) u126 126),Z1478,Z1478⟩,⟨Z2246,Z5581,Z2246,Z2246⟩,⟨(R u113 Z2946 113),Z6727,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z691,(R (R Z4118 u76 76) u126 126),(R (R Z7802 u40 40) u104 104),Z691⟩,⟨Z1712,(R Z5009 u76 76),Z1712,Z1712⟩,⟨Z2364,(R Z5725 u106 106),Z2364,Z2364⟩,⟨Z3197,Z6900,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z7134,(R u1 Z44 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z4550 u126 126),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z1913,(R Z5152 u78 78),Z1913,Z1913⟩,⟨(R u49 Z2597 49),(R Z5870 u126 126),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z286,Z3684,Z7443,Z286⟩,⟨(R u18 Z1305 18),Z4800,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2133 u106 106),(R Z5491 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z6507 u40 40) u104 104),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨Z482,Z3862,Z7726,Z482⟩,⟨(R u22 Z1502 22),(R (R Z4917 u76 76) u78 78),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2262,(R Z5615 u124 124),Z2262,Z2262⟩,⟨Z2987,(R (R Z6786 u40 40) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z741 15),(R Z4172 u78 78),(R (R Z7832 u40 40) u104 104),(R u15 Z741 15)⟩,⟨Z1765,(R (R Z5028 u76 76) u126 126),Z1765,Z1765⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5757,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z6966,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,Z7163,(R u65 Z116 65)⟩,⟨(R u88 Z1162 88),(R Z4662 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z1948 u40 40),(R Z5169 u78 78),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2658,Z6006,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z334 79),Z3725,(R (R Z7472 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1355,Z4830,Z1355,Z1355⟩,⟨Z2150,(R Z5531 u126 126),Z2150,Z2150⟩,⟨(R u127 Z2847 127),Z6594,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3886,Z7754,(R u79 Z555 79)⟩,⟨Z1519,(R Z4968 u76 76),Z1519,Z1519⟩,⟨Z2312,(R Z5661 u124 124),Z2312,Z2312⟩,⟨(R u127 Z3057 127),Z6848,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4344 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1812,(R Z5051 u76 76),Z1812,Z1812⟩,⟨Z2499,(R Z5781 u124 124),Z2499,Z2499⟩,⟨(R u63 Z3268 63),Z6999,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3594,Z7349,(R Z166 u20 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4726 u126 126),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z1974 u104 104),(R (R Z5191 u78 78) u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2707 49),Z6098,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3762,Z7595,(R u88 Z385 88)⟩,⟨(R u28 Z1401 28),(R Z4857 u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2218,(R Z5552 u106 106),Z2218,Z2218⟩,⟨(R u88 Z2892 88),(R (R Z6643 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4046 u126 126),Z7774,(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4987 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2347,Z5709,Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6873,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z917,(R Z4444 u106 106),Z917,Z917⟩,⟨(R Z1843 u40 40),(R Z5103 u78 78),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2529 113),(R Z5805 u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,Z7028,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38877 ok38877)
