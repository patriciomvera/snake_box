import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 115457848393736) (lf 57349)) (node (lf 1384489) (lf 1116971880478523408) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 12214255662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 860285395295158292) (lf 1908841) (lf 1908841))) (node (node (lf 79174032212100) (lf 3178833) (lf 909834881834975268) (lf 79174032212100)) (node (lf 4362461225) (lf 14227767320) (lf 4362461225) (lf 4362461225)) (node (lf 102158438020456222141603906) (lf 622664) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584194665) (lf 936853737262678058) (lf 7584194665) (lf 7584194665))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7453367412465659838520) (lf 7748434236364146507923)) (node (lf 136351858475176) (lf 85769423683612) (lf 136351858475176) (lf 136351858475176)) (node (lf 138003542139091) (lf 1008926169741606976) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710125199416) (lf 1004417079266902084) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14832345237) (lf 14228676692) (lf 127556503011396) (lf 14832345237)) (node (lf 46734412161093) (lf 1134999473396219944) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474257) (lf 954876378217087054) (lf 141302345474257) (lf 141302345474257)) (node (lf 115457138689183988937637950) (lf 1044950575089516626) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1204363) (lf 3211569) (lf 93468420816916) (lf 1204363)) (node (lf 7046897705) (lf 981863889644355600) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929432590) (lf 5100797998) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 128108541542568) (lf 1062954525352886292) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11476885643) (lf 3490139) (lf 15570108452) (lf 11476885643)) (node (lf 11216124835160998084624) (lf 113254932774936) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 8043744303020015894674) (lf 13825343566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 1004411580500721714) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910023) (lf 113260637044760) (lf 114361557975096) (lf 1677910023)) (node (lf 138001260109995) (lf 8043708243428550230044) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605909) (lf 981897974504865864) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 936857586962661446) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269911) (lf 113260637044800) (lf 129755660517446) (lf 1269911)) (node (lf 47833655336967) (lf 94562832203820) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876163) (lf 9298140914424935563348) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 16376127604) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1220741) (lf 3326269) (lf 108861583835156) (lf 1220741)) (node (lf 90068884478223274941366282) (lf 9150548910053085855760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 981901273039798318) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 122609640030244) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 3260771) (lf 7748569350945473429542) (lf 5301739535)) (node (lf 1499191) (lf 7600815248872875294748) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 837769591349788726) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 945860937456959544) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946378259) (lf 13087604776) (lf 7674737350748855124028) (lf 1946378259)) (node (lf 68723839311901) (lf 9150359772062875484200) (lf 68723839311901) (lf 68723839311901)) (node (lf 105181121531399715726983196) (lf 1135026961187029064) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 114852675792889672658419772) (lf 1004417079669555274) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6510092321) (lf 1135020366734786638) (lf 134154378182736) (lf 6510092321)) (node (lf 57729259987013) (lf 138550008840236) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 1564767) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 8559955857719852957704) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 9003001981259928535060) (lf 13355786375)) (node (lf 4094009381) (lf 1134999473395925016) (lf 4094009381) (lf 4094009381)) (node (lf 62127843385361) (lf 12482773050) (lf 62127843385361) (lf 62127843385361)) (node (lf 138554371817700) (lf 882796792805621798) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14027071633) (lf 3228021) (lf 8560226092389193351210) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 85769423536156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617996332616565440534) (lf 138546787188800) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986667575) (lf 936852082962071612) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025429) (lf 107213927350316) (lf 9003002003250161090620) (lf 33537051025429)) (node (lf 516151) (lf 837761893963087912) (lf 516151) (lf 516151)) (node (lf 1135030266232471708) (lf 116555749425228) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664527069) (lf 945870277333106768) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1368103) (lf 6198808649475800924176) (lf 1368103) (lf 1368103)) (node (lf 50032947060747) (lf 927836086473424940) (lf 50032947060747) (lf 50032947060747)) (node (lf 7047274567) (lf 936823495659749384) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 7674692286165279014920) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 90119) (lf 3260709) (lf 134149546344456) (lf 90119)) (node (lf 57727112241189) (lf 123154966773776) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458688581) (lf 622638) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642313) (lf 882786897200971796) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 92368641532036) (lf 3342673) (lf 1062957271447273508) (lf 92368641532036)) (node (lf 7583834159) (lf 16643981336) (lf 7583834159) (lf 7583834159)) (node (lf 102158438020456222074355730) (lf 15033172040) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991999184976) (lf 1004418177033715754) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10182981044251920580612) (lf 3539327) (lf 8560172056890246201400) (lf 10182981044251920580612)) (node (lf 16644513960) (lf 954848888547246108) (lf 16644513960) (lf 16644513960)) (node (lf 138003407855819) (lf 136347495825472) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283625) (lf 13154115652) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 270363) (lf 15033720928) (lf 8707854102468317904964) (lf 270363)) (node (lf 97926090784102505085681668) (lf 9298113868637915480104) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564941984) (lf 9150548944137946316878) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 1062972121699680338) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3309875) (lf 7674692292762348781588) (lf 1597587)) (node (lf 128104447402121) (lf 981863889644388368) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967751) (lf 7516717102) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925227) (lf 105015306240036) (lf 1925227) (lf 1925227))) (node (node (lf 11611021451) (lf 3277149) (lf 7674647266661679644710) (lf 11611021451)) (node (lf 63225878437907) (lf 963883575726948376) (lf 63225878437907) (lf 63225878437907)) (node (lf 1744981) (lf 138552693194836) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 12819251250) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 756690503801831452) (lf 115461069619256) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 8265096193911231774748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 1135020364117164104) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 13289119814) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237135) (lf 138549404860480) (lf 8117504252211544850506) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 1116987273641312300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 981902374027870294) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 1044956066809110620) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 8707773011286746021908) (lf 1006706695)) (node (lf 837764100167843978) (lf 1008885488885170192) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750412361) (lf 1117015860944044078) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722712141) (lf 120959097602084) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301985295) (lf 3211625) (lf 115459861659686) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 8264898035527627112476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319253) (lf 1008906378532159542) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 12348809272) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107389979) (lf 107213658619944) (lf 111063291478076) (lf 6107389979)) (node (lf 11658900736126696652828) (lf 92364077383720) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 139103053766869) (lf 138546787516488) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245805) (lf 13556768842) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 303139) (lf 116561319690324) (lf 129756465823826) (lf 303139)) (node (lf 57729259986953) (lf 94563100786732) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 860268901815189512) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 936823494652755976) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 11140382756) (lf 13355901063)) (node (lf 12684992683) (lf 94562295316504) (lf 12684992683) (lf 12684992683)) (node (lf 101553901283135817486237712) (lf 12483166266) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1135037413930598572) (lf 945847187588923430) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3422724115) (lf 3252619) (lf 129753781469226) (lf 3422724115)) (node (lf 66524816023607) (lf 10469572636) (lf 66524816023607) (lf 66524816023607)) (node (lf 118211661586583) (lf 7516815424) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 12819333180) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164998020239958042) (lf 10939334702) (lf 8560181070686570725444) (lf 10478164998020239958042)) (node (lf 4362575929) (lf 92364077531176) (lf 4362575929) (lf 4362575929)) (node (lf 778327) (lf 117655261069388) (lf 778327) (lf 778327)) (node (lf 9445872513900345131228) (lf 990906273606893648) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 56628540203047) (lf 756683906530738192) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918146) (lf 7822347323339725979692) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7986798631) (lf 9127583752) (lf 7986798631) (lf 7986798631)) (node (lf 3408153) (lf 7305793433487435923464) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 936830091722522644) (lf 1138821)) (node (lf 57727112241161) (lf 963849490866372624) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 15033172014) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487820840) (lf 936853735786283028) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885902347) (lf 3277139) (lf 936859778536783908) (lf 2885902347)) (node (lf 4362444817) (lf 119852807749656) (lf 4362444817) (lf 4362444817)) (node (lf 133605361361107) (lf 14227767372) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332403) (lf 1044940128319766570) (lf 8255332403) (lf 8255332403))) (node (node (lf 117108525670533) (lf 89619861930000) (lf 108863999754296) (lf 117108525670533)) (node (lf 67623924949035) (lf 927827290380402716) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 117653516157000) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 1044942878508122180) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 778267) (lf 16912449603) (lf 111063962566726) (lf 778267)) (node (lf 125358554259650) (lf 1008898683024703528) (lf 125358554259650) (lf 125358554259650)) (node (lf 876645) (lf 9298140911126400680014) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 14764728412) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 7453367392674450538516) (lf 2483101701)) (node (lf 127554691580040) (lf 7896134284241535614992) (lf 127554691580040) (lf 127554691580040)) (node (lf 113813078204559) (lf 7516782638) (lf 113813078204559) (lf 113813078204559)) (node (lf 7181262891) (lf 122608700391460) (lf 7181262891) (lf 7181262891))) (node (node (lf 11611119761) (lf 3408225) (lf 101166210285606) (lf 11611119761)) (node (lf 133603213631667) (lf 116555749425176) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 138552827412566) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 1044940128856637490) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642887) (lf 927831143905607708) (lf 134152767569976) (lf 14429642887)) (node (lf 1548349) (lf 1008892085954936860) (lf 1548349) (lf 1548349)) (node (lf 68725987057741) (lf 116555749425224) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250171) (lf 990900776048754758) (lf 16846250171) (lf 16846250171))) (node (node (lf 1318945) (lf 123156241842248) (lf 129755928952906) (lf 1318945)) (node (lf 127008023109831) (lf 11543314476) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925283) (lf 1135024762163953750) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 1099000919389798492) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 115458653700116) (lf 4764852231)) (node (lf 1053944578863022218) (lf 85766202163224) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750395977) (lf 12214403126) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930605) (lf 127550328922148) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892706443) (lf 3178861) (lf 8560090984400371990570) (lf 13892706443)) (node (lf 101717107859607) (lf 774704900902060060) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 102259682181178) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004498644) (lf 1062954527768805432) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14698127515) (lf 11543085091) (lf 8117504244514963456060) (lf 14698127515)) (node (lf 103916332482716) (lf 1116985074618056744) (lf 103916332482716) (lf 103916332482716)) (node (lf 123709890928797) (lf 981897974504865868) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180221) (lf 1044946177043005514) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1368227) (lf 1008926176385433690) (lf 129757136912476) (lf 1368227)) (node (lf 57729796874249) (lf 1116987273641459756) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 860280996443275272) (lf 16443580645) (lf 16443580645)) (node (lf 3416479) (lf 91268592222216) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40133852209159) (lf 3342667) (lf 11408850980) (lf 40133852209159)) (node (lf 129754989961386) (lf 4295344152) (lf 129754989961386) (lf 129754989961386)) (node (lf 123159329751184) (lf 13825065024) (lf 123159329751184) (lf 123159329751184)) (node (lf 7584211047) (lf 14966636582) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 3506553) (lf 7748569357542543196210) (lf 10403094675)) (node (lf 35737953443865) (lf 117658213859356) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108007568553951382) (lf 981897974504865856) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 1098983325056270396) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345243) (lf 12483584058) (lf 8117504248913009967172) (lf 14832345243)) (node (lf 581699) (lf 92366493450280) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 119854284357708) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 1062972121565462608) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120682653817520134) (lf 94567664025616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 8265096202707324796972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257863) (lf 1044940126038065160) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 9002893888271801679880) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 91269397528596) (lf 1138823)) (node (lf 31338833158153) (lf 1116971880478670864) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124504285802504266) (lf 100060658843694) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136904835915945) (lf 12819005460) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1400971) (lf 3424599) (lf 1044949469739221028) (lf 1400971)) (node (lf 7583834153) (lf 5100863512) (lf 7583834153) (lf 7583834153)) (node (lf 120410953375891) (lf 917580) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 860290894866645042) (lf 16443662547) (lf 16443662547))) (node (node (lf 116558232961156) (lf 1008895936393117712) (lf 8117477220718175928376) (lf 116558232961156)) (node (lf 138001394393267) (lf 1008892084881031196) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555817045) (lf 136347495530568) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315186360) (lf 1098986074036666436) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1319063) (lf 102265521045562) (lf 9002947965552190685254) (lf 1319063)) (node (lf 1026937276495052932) (lf 1134999473396514856) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 106994141370981130044981282) (lf 963886876006727764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 15571083368) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 8117450179329202356244) (lf 4630814725)) (node (lf 32438747504683) (lf 9298086833846011674640) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 136347495530542) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 122609103093796) (lf 15906726059) (lf 15906726059))) (node (node (lf 94567664795780) (lf 3514795) (lf 107763280150566) (lf 94567664795780)) (node (lf 1089973376620322978) (lf 6715371533333206204444) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995510293) (lf 15033303136) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 860290895269298232) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 31337759285257) (lf 89620667564060) (lf 7674728343549600366652) (lf 31337759285257)) (node (lf 68723570860077) (lf 774711499179786280) (lf 68723570860077) (lf 68723570860077)) (node (lf 51132995575837) (lf 117655261069384) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727329366109) (lf 1062958376529264710) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830173) (lf 10939662412) (lf 8707809073069113884752) (lf 6509830173)) (node (lf 1035941177349128326) (lf 117659287601196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876069) (lf 1117015860944175200) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 1099008064269221996) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 79187223900077411688054791) (lf 3342661) (lf 127553281785876) (lf 79187223900077411688054791)) (node (lf 7315234859) (lf 11274616856) (lf 7315234859) (lf 7315234859)) (node (lf 53331750395921) (lf 123157516910646) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016382146554406048989228) (lf 134153237332004) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731956873) (lf 3457393) (lf 8707709972986590625834) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 10469359644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098995421161226388) (lf 116553870278720) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147507) (lf 1004410481660166204) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698111115) (lf 94568939257900) (lf 120958896275516) (lf 14698111115)) (node (lf 138551150084252) (lf 116559507521576) (lf 138551150084252) (lf 138551150084252)) (node (lf 1008927827197329564) (lf 1135020364117164108) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719037) (lf 1062972121162809418) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10773348923201055662114) (lf 136350381572208) (lf 134156257230956) (lf 10773348923201055662114)) (node (lf 1663051) (lf 981879282807144492) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 882780300131205128) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 97865662087176) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 1044936275599491108) (lf 79791760605864921497911300)) (node (lf 3154485289) (lf 12214255640) (lf 3154485289) (lf 3154485289)) (node (lf 50033618231379) (lf 15033172032) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 882810541734133802) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 3391869) (lf 8707908135768241799218) (lf 14161207443)) (node (lf 11511056563710617518104) (lf 138548935098396) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 51133398278219) (lf 963886874261880896) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 909834889686761540) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12684894365) (lf 1597504) (lf 115461874925636) (lf 12684894365)) (node (lf 1630403) (lf 1008898681950765096) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600452128) (lf 136347495825484) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1007727) (lf 14966997074) (lf 1007727) (lf 1007727))) (node (node (lf 1035927981128999074) (lf 79169669414928) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1053962173398212802) (lf 8265123224305089069100) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577781959) (lf 1098983321566609416) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 111059801817096) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 120955406614536) (lf 90117)) (node (lf 2751782949) (lf 9664200720) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 12482723886) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454243913) (lf 860288693830090772) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 756683911430455428) (lf 3211601) (lf 936856480001851428) (lf 756683911430455428)) (node (lf 3154452497) (lf 14362001432) (lf 3154452497) (lf 3154452497)) (node (lf 102157552558725185994768402) (lf 13825065032) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8657969261) (lf 936842187357421610) (lf 8657969261) (lf 8657969261))) (node (node (lf 1220629) (lf 3383707) (lf 7674728341350577111096) (lf 1220629)) (node (lf 16644513974) (lf 1134992876326354972) (lf 16644513974) (lf 16644513974)) (node (lf 121510733439131) (lf 123152819290176) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554793) (lf 945863686705791044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719730837) (lf 14362894422) (lf 129755526299716) (lf 121508719730837)) (node (lf 55530505183301) (lf 8043708250025619996712) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890896033) (lf 8043744299713359953998) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105595) (lf 1044950569250971730) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335435) (lf 3244337) (lf 7674647256766074994708) (lf 1335435)) (node (lf 7046766601) (lf 1008885487811231760) (lf 7046766601) (lf 7046766601)) (node (lf 114912858300615) (lf 116553870213166) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117020816129425576) (lf 1062930883168428052) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624369291) (lf 3539291) (lf 15838576676) (lf 13624369291)) (node (lf 1466419) (lf 117653516156952) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 119860995244116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 1004413779524010034) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 123156241842200) (lf 8560226100085774745656) (lf 3691192343)) (node (lf 138001260109979) (lf 927827292662120476) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398294557) (lf 1008919572671742024) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599027) (lf 945864786217418822) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269903) (lf 123156241842240) (lf 134153707094086) (lf 1269903)) (node (lf 56630687948871) (lf 94563100639276) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876131) (lf 1008922872280514644) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 16375513183) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1613957) (lf 3350935) (lf 8560181044298291658772) (lf 1613957)) (node (lf 90068884532266470469812234) (lf 9298122862643030704144) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523156041) (lf 116555749425198) (lf 44535523156041) (lf 44535523156041)) (node (lf 15772246187) (lf 1564708) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239499) (lf 3309923) (lf 114360350015526) (lf 3154239499)) (node (lf 31339772796967) (lf 7822176177757792567324) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785941) (lf 981884780365217846) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028069) (lf 1004418177973239864) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946378251) (lf 837761900606865448) (lf 108864268189756) (lf 1946378251)) (node (lf 68723570745373) (lf 11274666024) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890978005) (lf 123152819290184) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658288700) (lf 945866978798223434) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805813393) (lf 981901280086278228) (lf 8707854109065387671632) (lf 10805813393)) (node (lf 40136939708425) (lf 819749694476828716) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 127556167467103) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 747672307484622856) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 8707908119275567382548) (lf 11208351879)) (node (lf 7315234853) (lf 94561087356952) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192721) (lf 12482838586) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135037413930598572) (lf 1004410480183771174) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114909770817673) (lf 3277173) (lf 8707800044979138199594) (lf 114909770817673)) (node (lf 1515577) (lf 100066027552796) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 113254932774976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 945860937725395004) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537319477269) (lf 1335342) (lf 8707908141265799938108) (lf 33537319477269)) (node (lf 516143) (lf 7600896320263237877800) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 1135023662652096588) (lf 1826911) (lf 1826911)) (node (lf 139104664527037) (lf 13960208464) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 30239724216359) (lf 7600761199080276983824) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 981879282807177260) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274535) (lf 945860934235734024) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 103363220307976) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 8707854069482969071624) (lf 155655)) (node (lf 2751782921) (lf 9664593936) (lf 2751782921) (lf 2751782921)) (node (lf 59928551710789) (lf 13825065006) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642281) (lf 891817739512496148) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1138699) (lf 3162451) (lf 1098986069003108388) (lf 1138699)) (node (lf 7583686673) (lf 981884780365135896) (lf 7583686673) (lf 7583686673)) (node (lf 120410953392339) (lf 917576) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 12819185706) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046450943836164) (lf 107212047761424) (lf 8707746009480191049784) (lf 10182981046450943836164)) (node (lf 1531963) (lf 1008892084880998428) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 138546787516480) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283577) (lf 14966882372) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 778273) (lf 1335408) (lf 9003002007648207601732) (lf 778273)) (node (lf 97926681079912863791333380) (lf 9298122875837170237480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005126304) (lf 9298122896727891165262) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105535) (lf 1098993770618060882) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 103364025614356) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 1008885487811264528) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858267791) (lf 136347495432238) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255283307) (lf 122607492284452) (lf 8255283307) (lf 8255283307))) (node (node (lf 11611119755) (lf 3293533) (lf 97867675353126) (lf 11611119755)) (node (lf 11289920813158002606098) (lf 981897974504865816) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995625029) (lf 119861129461846) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867123) (lf 11946156082) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159251) (lf 10940022812) (lf 120958627840056) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 9298113862040845713436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767885) (lf 963886874261880904) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846315739) (lf 13288333382) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564823) (lf 10939367496) (lf 8707800062571324244042) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 100067101294636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 1008923971792142422) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 1062970471157170268) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 114359142055956) (lf 2617319431)) (node (lf 1053944578930204834) (lf 1116971880479064080) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62127843434569) (lf 136347495825454) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792478797) (lf 120952655151140) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956875) (lf 3228009) (lf 127554489745446) (lf 9731956875)) (node (lf 101717107957927) (lf 756690506821730332) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 100063074910262) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 14966784056) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537361555) (lf 92369916395560) (lf 8117477222917199183932) (lf 10537361555)) (node (lf 139100906021037) (lf 954855485616799784) (lf 139100906021037) (lf 139100906021037)) (node (lf 121510733455517) (lf 1135043453861691464) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067245789) (lf 14966931530) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 319523) (lf 1135023667417153620) (lf 134154512400466) (lf 319523)) (node (lf 57729796874309) (lf 927836086473326636) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 666607518017028104) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 9127100424) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 1044926379994693668) (lf 13356032135)) (node (lf 130304812884139) (lf 94565516541976) (lf 130304812884139) (lf 130304812884139)) (node (lf 101553901350691461298454544) (lf 138550948364346) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 138554371768492) (lf 1004418176765280294) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 5570207763) (lf 3375481) (lf 101167015591986) (lf 5570207763)) (node (lf 31339772715033) (lf 10469605404) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116066455) (lf 136347495530560) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 12617244732) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478164998020038606868) (lf 13086818350) (lf 7674755369545411149892) (lf 10478164998020038606868)) (node (lf 96718788228421268288241696) (lf 954855485616947240) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778319) (lf 1117010363385823308) (lf 778319) (lf 778319)) (node (lf 9445872513900345131196) (lf 1044949469739221055) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88858040197222780681601030) (lf 7822176171160722800656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 927836088755142700) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6912794663) (lf 14966390792) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 7674728314962298044424) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 9932406804) (lf 1204357)) (node (lf 3825541157) (lf 981863889644290064) (lf 3825541157) (lf 3825541157)) (node (lf 59929625501773) (lf 917550) (lf 59929625501773) (lf 59929625501773)) (node (lf 108807456308923179341512744) (lf 936830092729516052) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033517067) (lf 3293523) (lf 990902974870536228) (lf 5033517067)) (node (lf 7583834157) (lf 123151745286168) (lf 7583834157) (lf 7583834157)) (node (lf 120410819158163) (lf 14362001484) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 1062954526829281322) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771907383428) (lf 89619861962768) (lf 8560181064089500958776) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 954848888547278876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 119852807848008) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 1044942872669577284) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 778263) (lf 1008906383028650038) (lf 114362497499206) (lf 778263)) (node (lf 116561454579844) (lf 9150593959243499175976) (lf 116561454579844) (lf 116561454579844)) (node (lf 942181) (lf 1008919573745631310) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 14967079004) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 7674728321559367811092) (lf 4630585349)) (node (lf 1044936279962468488) (lf 8043708236831480463376) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717199) (lf 138546787188782) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960235) (lf 108864469516324) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611119749) (lf 3440993) (lf 7674692302657953431590) (lf 11611119749)) (node (lf 133602945163411) (lf 123152819290136) (lf 133602945163411) (lf 133602945163411)) (node (lf 46734814781461) (lf 123159932829786) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681444) (lf 1062954527366152242) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429905047) (lf 954870333855924252) (lf 8707854095871248138296) (lf 14429905047)) (node (lf 35738222026797) (lf 9298167905236374257692) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555702301) (lf 1135023662652096584) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846119099) (lf 1004423676470984774) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830105) (lf 10939662408) (lf 8707908148962381332554) (lf 2214830105)) (node (lf 118211393151111) (lf 11543347244) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 9298276023513268551766) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 1062977068226936936) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 8117513229723985657876) (lf 2617434119)) (node (lf 1417261) (lf 963856087935844376) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 116560447045686) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722466349) (lf 129755190755364) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892706439) (lf 3244397) (lf 7674674290458467172394) (lf 13892706439)) (node (lf 135802102669479) (lf 94568469331996) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 8043735281518988918842) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135041812513980628) (lf 1062950674377728056) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12550627475) (lf 11544059948) (lf 8560226102284798001212) (lf 12550627475)) (node (lf 138551150198956) (lf 100066832859176) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103322218653) (lf 1008919572671742028) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067049149) (lf 1044946171204460618) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1400995) (lf 119859854573658) (lf 134155183489116) (lf 1400995)) (node (lf 12101532530700077023300) (lf 94563100852268) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638241477) (lf 860285394489851912) (lf 15638241477) (lf 15638241477)) (node (lf 3383707) (lf 8560036922513145774088) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133852274697) (lf 3375437) (lf 936846584397053988) (lf 40133852274697)) (node (lf 3154468903) (lf 5100650520) (lf 3154468903) (lf 3154468903)) (node (lf 14027440272) (lf 14227767360) (lf 14027440272) (lf 14027440272)) (node (lf 7584211023) (lf 1004423674323501094) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 3539321) (lf 8560226096787239862322) (lf 12013707411)) (node (lf 66524816023593) (lf 119857237147676) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568553853078) (lf 113257214492736) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 891820491177246788) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719730843) (lf 524323) (lf 8560226106682844512324) (lf 121508719730843)) (node (lf 614467) (lf 1116985074618204200) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 1135026961187029068) (lf 1827023) (lf 1827023)) (node (lf 9445872510601273245884) (lf 1098992671106433104) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 100616656707719) (lf 774698305577123856) (lf 100616656707719) (lf 100616656707719)) (node (lf 129207314800843) (lf 954857686519414828) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257831) (lf 1044909887320743944) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 7674737322161552801800) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 8560036929110215540756) (lf 1204359)) (node (lf 57728185999397) (lf 1134986279256588304) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 102259682132014) (lf 1695823) (lf 1695823)) (node (lf 136904835899561) (lf 9932890132) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1663115) (lf 3359067) (lf 1062963868517138468) (lf 1663115)) (node (lf 7583637521) (lf 113254932742168) (lf 7583637521) (lf 7583637521)) (node (lf 133605092909203) (lf 16912449612) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 1004406082942500914) (lf 16443662515) (lf 16443662515))) (node (node (lf 954848892909928580) (lf 107212048302096) (lf 8560199078488010473528) (lf 954848892909928580)) (node (lf 103916399583387) (lf 85769423781916) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555817037) (lf 138546787221576) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058410180968632) (lf 909835989198389318) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1319055) (lf 1135009371618508858) (lf 115462009143366) (lf 1319055)) (node (lf 1630279) (lf 9298275998224501112872) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 9298122900026426048596) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 15839256684) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1122437) (lf 3506491) (lf 8560172037099036901396) (lf 1122437)) (node (lf 32438747488267) (lf 7896161305839299887120) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092566125297806) (lf 954876376337989678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 114355585286180) (lf 16040943819) (lf 16040943819))) (node (node (lf 94568470151306) (lf 3539297) (lf 7453376409769309945894) (lf 94568470151306)) (node (lf 1089971177395601554) (lf 756690503600504860) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045589) (lf 138553498501216) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250566740) (lf 882810542673657912) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10330428900450345598996) (lf 1134996726765027356) (lf 107764756545596) (lf 10330428900450345598996)) (node (lf 68723570860061) (lf 774711499716657192) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 1008926169741606984) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 1062958370959122502) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4362346521) (lf 7516815427) (lf 120960238452816) (lf 4362346521)) (node (lf 1035945575395639430) (lf 119858310889516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 1135030259722092640) (lf 7315726437) (lf 7315726437)) (node (lf 17249018081) (lf 7231790284410349322248) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 129752305074196) (lf 9597689991)) (node (lf 33538124898341) (lf 92363272028184) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843418129) (lf 12214730806) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016824868412175078228012) (lf 134155384815652) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14026940559) (lf 3482023) (lf 107763548586026) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 85766202310684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 123151745351744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 891817742196850748) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698373275) (lf 954870334929666092) (lf 127555966140476) (lf 14698373275)) (node (lf 1564735) (lf 123156577386536) (lf 1564735) (lf 1564735)) (node (lf 9298167940976811344028) (lf 963886874261880908) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224653533) (lf 1098989372571549770) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274378863047984037892) (lf 138551552344176) (lf 9003074078436385194076) (lf 88255274378863047984037892)) (node (lf 50033081294923) (lf 1008900880974020652) (lf 50033081294923) (lf 50033081294923)) (node (lf 1099008067021611204) (lf 891817738707189768) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293449) (lf 101164197019656) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869319544422404) (lf 3440975) (lf 936852081955274788) (lf 79791760605869319544422404)) (node (lf 4362461229) (lf 524312) (lf 4362461229) (lf 4362461229)) (node (lf 63227757764691) (lf 917568) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911055) (lf 882798991828877354) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 3416479) (lf 103366441533496) (lf 12013756563)) (node (lf 11511308769138242404392) (lf 85766739329052) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 104576584825608357357961242) (lf 1008922871206674496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515448) (lf 909834883244310596) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14832378013) (lf 1597512) (lf 8117513256112264724548) (lf 14832378013)) (node (lf 1663171) (lf 1134999473396187176) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695200) (lf 138546787516492) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007711) (lf 990907379560972370) (lf 1007711) (lf 1007711))) (node (node (lf 1035920284480454790) (lf 963849490866225168) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 981897982089117834) (lf 1008900882047959084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781927) (lf 105013292859412) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 8560199052099731406856) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 127552476479496) (lf 155653)) (node (lf 31338833174565) (lf 9664299024) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132727140427) (lf 524334) (lf 51132727140427) (lf 51132727140427)) (node (lf 66527500755017) (lf 860290892853379092) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 92368171745412) (lf 3244369) (lf 13153894436) (lf 92368171745412)) (node (lf 7583686697) (lf 15033171992) (lf 7583686697) (lf 7583686697)) (node (lf 102158438002440724053245970) (lf 14227767368) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584194641) (lf 945860936517435434) (lf 7584194641) (lf 7584194641))) (node (node (lf 46731190542357) (lf 3441023) (lf 107764488110136) (lf 46731190542357)) (node (lf 136351858475176) (lf 85767007830044) (lf 136351858475176) (lf 136351858475176)) (node (lf 138003542139083) (lf 1117015860944044096) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554745) (lf 945863680263340100) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14832607389) (lf 14631067738) (lf 134153572876356) (lf 14832607389)) (node (lf 42336097181701) (lf 9298086847040151207976) (lf 42336097181701) (lf 42336097181701)) (node (lf 1153045214564942032) (lf 8265105228598277226574) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2105591) (lf 1062964973599031378) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3162419) (lf 8560090972305744085012) (lf 1597579)) (node (lf 101716168335497) (lf 79172353982480) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405666967755) (lf 117653516058670) (lf 131405666967755) (lf 131405666967755)) (node (lf 136355080093864) (lf 1098983322371915796) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 13624500363) (lf 3178845) (lf 1062970465587003428) (lf 13624500363)) (node (lf 63225878470707) (lf 123151745384472) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206032956583854226) (lf 123159530176596) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 1004417078058942514) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838675991) (lf 10939662360) (lf 8707800052675719594040) (lf 5838675991)) (node (lf 138001260044443) (lf 7896161312436369653788) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718605901) (lf 113257214492744) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599019) (lf 945864779774967878) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564827) (lf 10939662400) (lf 8707854103567829532742) (lf 1564827)) (node (lf 56630687883271) (lf 1008900880973807660) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925351) (lf 9298167936022699835476) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 16376389748) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 7674755343157132083220) (lf 13221666949)) (node (lf 102815948431499) (lf 8265123208911926280208) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750412365) (lf 117655261069358) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 778276) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301723147) (lf 3342691) (lf 8560226090190170095654) (lf 5301723147)) (node (lf 30239992635415) (lf 7895963154052764991516) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 100060658991158) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028053) (lf 12348547128) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3959660571) (lf 92369916002344) (lf 8560181066288524214332) (lf 3959660571)) (node (lf 11658900736126696767532) (lf 837761893560336424) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 139103322218715) (lf 1135030259721961544) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 1004418179181199434) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15100813469) (lf 1008922875703066708) (lf 8707908152260916215888) (lf 15100813469)) (node (lf 57729796874311) (lf 9150404810258172526636) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 129755190755423) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 828737101985251336) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 846767993437601828) (lf 13355835527)) (node (lf 7315365933) (lf 11543085080) (lf 7315365933) (lf 7315365933)) (node (lf 101553901350691461298487368) (lf 116560715481146) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 130307833233580) (lf 1004411579695415334) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936836693155233928) (lf 3309941) (lf 115460130095146) (lf 936836693155233928)) (node (lf 35737953558569) (lf 102265050841116) (lf 35737953558569) (lf 35737953558569)) (node (lf 12618104422856248573974) (lf 117653516156992) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 945859282216828988) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569877) (lf 1597486) (lf 7674737355146901635140) (lf 51131384569877)) (node (lf 1564859) (lf 837761897184313384) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 981902372551442508) (lf 794719) (lf 794719)) (node (lf 139104664395965) (lf 13959422032) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 56628540153895) (lf 7895909104260166680592) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033081278475) (lf 1008900880974053420) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927719) (lf 945830694914506760) (lf 7449927719) (lf 7449927719)) (node (lf 3326229) (lf 8117414143935113560072) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 9003056017858387312648) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 8043600150440423374864) (lf 7046766631) (lf 7046766631)) (node (lf 59929625469003) (lf 14227767342) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129453998121) (lf 909832138022010900) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885804043) (lf 3195219) (lf 936857579513495588) (lf 2885804043)) (node (lf 4362444841) (lf 116553870213144) (lf 4362444841) (lf 4362444841)) (node (lf 133605092925651) (lf 16912449608) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 11409285162) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046451145187332) (lf 10939924496) (lf 9002893914660080746552) (lf 10182981046451145187332)) (node (lf 33539064487979) (lf 85769423749148) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 113254932774984) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 990899682979577924) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 221207) (lf 1597552) (lf 8707908145663846449220) (lf 221207)) (node (lf 97926681115941660810297348) (lf 981877085260431400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564843680) (lf 981897975981359182) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2056439) (lf 1099000918718709842) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3359031) (lf 8117414150532183326740) (lf 1089541)) (node (lf 101166412513416) (lf 79172354015248) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405666967695) (lf 5100863534) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742795) (lf 105015977410596) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537279621) (lf 3318163) (lf 8560090982201348735014) (lf 10537279621)) (node (lf 11289920815357025861650) (lf 113257214492696) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045651) (lf 123159664394326) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306159701) (lf 14966734898) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14429642899) (lf 837759151358033948) (lf 127555697705016) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 8265123215508996046876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057749) (lf 981901273039798344) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 14966898758) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564815) (lf 13086851144) (lf 120959835799626) (lf 1564815)) (node (lf 98531217821732469624815622) (lf 102266124582956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 9298167937122211463254) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 1062970465587028060) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 8560226080294565445652) (lf 4764803079)) (node (lf 1053936882281627786) (lf 756690501989793816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192783) (lf 102266795671606) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722662989) (lf 122610311200804) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9731956871) (lf 3309929) (lf 7674647268860702900266) (lf 9731956871)) (node (lf 101717107957911) (lf 9150341751067296202780) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 1008906378532192310) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461982863588) (lf 990896933730746424) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537361547) (lf 107213658914856) (lf 8707773033276978577468) (lf 10537361547)) (node (lf 139100906021021) (lf 1008898681950552104) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766813) (lf 954876376337989708) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245757) (lf 990902975072010314) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 352291) (lf 117660831318102) (lf 9003002015344788996178) (lf 352291)) (node (lf 44535120437257) (lf 1008900880973955116) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 105012487553032) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 1044909887320260616) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 846770192460890148) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 1116987273641295896) (lf 15906218155) (lf 15906218155)) (node (lf 123709085573265) (lf 589888) (lf 123709085573265) (lf 123709085573265)) (node (lf 1957999) (lf 12819152934) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 3424633) (lf 107764085456946) (lf 5570453523)) (node (lf 66524279136297) (lf 113260167282716) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553951430) (lf 954876376337989696) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 990896933999181884) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164998020239958036) (lf 123156241842222) (lf 111063828348996) (lf 10478164998020239958036)) (node (lf 1597507) (lf 981877083783823400) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 1135024762163740748) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345000124) (lf 1044949475577888848) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811120685952419553314) (lf 8043537100045640073232) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99740291179273090748661770) (lf 9150512896649229615148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040927463) (lf 990896930509520904) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 107761266884616) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 6936723450620822208532) (lf 1335429)) (node (lf 2751766537) (lf 1008885487811166224) (lf 2751766537) (lf 2751766537)) (node (lf 59929625468997) (lf 16643981358) (lf 59929625468997) (lf 59929625468997)) (node (lf 108807751456828358694338600) (lf 945860935041040404) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171595) (lf 3342675) (lf 1062960569982205988) (lf 1171595)) (node (lf 7583670289) (lf 7516717080) (lf 7583670289) (lf 7583670289)) (node (lf 133604958691475) (lf 14630469708) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577896691) (lf 1098983323848310826) (lf 16577896691) (lf 16577896691))) (node (node (lf 954848892909928580) (lf 954852740864573456) (lf 7674755362948341383224) (lf 954848892909928580)) (node (lf 103916399648939) (lf 963856087936237596) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 123151745384520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284664) (lf 1062957277017636932) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86441664369572614215221262) (lf 102265520652346) (lf 8560226107782356140102) (lf 86441664369572614215221262)) (node (lf 125357547602052) (lf 9298167911833444024360) (lf 125357547602052) (lf 125357547602052)) (node (lf 876647) (lf 1117005965339525198) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 15570821224) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 7748515297854340235284) (lf 2483200005)) (node (lf 127555698237576) (lf 8265069165716397735952) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405532684431) (lf 123151745384494) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846266603) (lf 111063492804644) (lf 16846266603) (lf 16846266603))) (node (node (lf 774704907479498884) (lf 3473761) (lf 8560136018197622521894) (lf 774704907479498884)) (node (lf 133603213598867) (lf 756690502392545308) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158293) (lf 14630649946) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681428) (lf 1062972119552196658) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 963870385950048390) (lf 1008895937198424092) (lf 9003074058645175894072) (lf 963870385950048390)) (node (lf 35738222026781) (lf 1116978477548830748) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 981902372551442504) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 1044943978019749958) (lf 2072701) (lf 2072701))) (node (node (lf 2214830097) (lf 13087146056) (lf 115462680232016) (lf 2214830097)) (node (lf 1035945575865442498) (lf 113261241024556) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990819) (lf 1008926170815397978) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 1062977062656868447) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 9002956945263654748180) (lf 4764917767)) (node (lf 3020251173) (lf 1008892084880637976) (lf 3020251173) (lf 3020251173)) (node (lf 44535388905489) (lf 117659958689846) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792233005) (lf 129749620613156) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 3342701) (lf 101166478721066) (lf 1187857)) (node (lf 100617327796375) (lf 774704902110019612) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 5100863552) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135043461982748884) (lf 1098983324787834936) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14698111123) (lf 11543273516) (lf 8707800054874742849596) (lf 14698111123)) (node (lf 138551150198940) (lf 11274813480) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103053717661) (lf 113257214492748) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 1062960575552520266) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1466531) (lf 123156241973344) (lf 129757942218856) (lf 1466531)) (node (lf 12101424440460528091144) (lf 954857684640268332) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16443613413) (lf 860288693024784392) (lf 16443613413) (lf 16443613413)) (node (lf 3490055) (lf 93467615510536) (lf 3490055) (lf 3490055)))) (node (node (node (lf 40134926082057) (lf 3391821) (lf 936849882931986468) (lf 40134926082057)) (node (lf 3154468879) (lf 123151745138712) (lf 3154468879) (lf 3154468879)) (node (lf 15034097808) (lf 14362001472) (lf 15034097808) (lf 15034097808)) (node (lf 7584210991) (lf 860285396771553322) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 3187075) (lf 8707800049377184710706) (lf 14161191059)) (node (lf 66524816023577) (lf 123155772080156) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798001593970114710) (lf 1117005965339246656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 891820484734795844) (lf 2039929) (lf 2039929))) (node (node (lf 10805813397) (lf 1335360) (lf 8707800059272789360708) (lf 10805813397)) (node (lf 680003) (lf 1134999473396121640) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 123152819290188) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 14094426194) (lf 1056887) (lf 1056887))) (node (node (lf 127005875314855) (lf 9664053264) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410416439435) (lf 8265105209906579554348) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911047) (lf 1062954524547579912) (lf 16040911047) (lf 16040911047)) (node (lf 3440925) (lf 108860778528776) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 8707610881700160389140) (lf 1335431)) (node (lf 57727112224777) (lf 79169938063376) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523139655) (lf 102262098051118) (lf 44535523139655) (lf 44535523139655)) (node (lf 136355080093924) (lf 14966489108) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11476787339) (lf 3391835) (lf 1098992666072973348) (lf 11476787339)) (node (lf 7583834129) (lf 123151745351704) (lf 7583834129) (lf 7583834129)) (node (lf 133605361344659) (lf 116562057658446) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 882810542271004722) (lf 16577880275) (lf 16577880275))) (node (node (lf 116558702747780) (lf 1335320) (lf 8707773031077955321912) (lf 116558702747780)) (node (lf 138001394393243) (lf 1134992876326453276) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057755) (lf 954876376337989704) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 909835982755938374) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564833) (lf 1135009369000796218) (lf 120959567364166) (lf 1564833)) (node (lf 47834058006599) (lf 11543101484) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 8265123246295321624660) (lf 1925349) (lf 1925349)) (node (lf 1827007) (lf 15838576735) (lf 1827007) (lf 1827007)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 8707745989688981749780) (lf 10000343173)) (node (lf 58827831894059) (lf 8043735258429244735504) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125265038) (lf 1117005965339246638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 115461539381284) (lf 16040943787) (lf 16040943787))) (node (node (lf 94568470102148) (lf 3162467) (lf 108862791794726) (lf 94568470102148)) (node (lf 1089973376418857106) (lf 756690504137375772) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 16643981424) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 891817741928415288) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428900450345598984) (lf 92369915854888) (lf 8117450201319434911804) (lf 10330428900450345598984)) (node (lf 35738221912093) (lf 8264916056523206393896) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718491165) (lf 119854284357704) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329235005) (lf 1098987173548294214) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6509830169) (lf 954876381639639118) (lf 127557308317776) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 123156845821996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852597349) (lf 14965792804) (lf 7852597349) (lf 7852597349)) (node (lf 141304157634784) (lf 7305577260705321746440) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 134150351650836) (lf 10134560903)) (node (lf 59926403964965) (lf 92363808899096) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192777) (lf 136351656640566) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639725) (lf 1004396186532397094) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10805715081) (lf 3506545) (lf 111062083518506) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 85766739181596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 7516782656) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147479) (lf 909830485197799484) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618171440365453450) (lf 981891932693938220) (lf 129754989428796) (lf 8043618171440365453450)) (node (lf 532543) (lf 11275206696) (lf 532543) (lf 532543)) (node (lf 1135030266232520860) (lf 981901273039798348) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653501) (lf 1099000918181838922) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10773348921001831055364) (lf 963849490866044944) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829174317131) (lf 94565516771372) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892455) (lf 909832137216704520) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 8560117987306438590472) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92918464454791) (lf 3457359) (lf 12616957988) (lf 92918464454791)) (node (lf 3154485265) (lf 589848) (lf 3154485265) (lf 3154485265)) (node (lf 63228026216531) (lf 16643981376) (lf 63228026216531) (lf 63228026216531)) (node (lf 131407344877774) (lf 1004410480452206634) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14161240211) (lf 3506557) (lf 8117414170323392626744) (lf 14161240211)) (node (lf 136901614297257) (lf 85767007764508) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357895706) (lf 116555749425216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164280) (lf 936856487451033668) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121508719763613) (lf 1597516) (lf 9002956971651933814852) (lf 121508719763613)) (node (lf 1728707) (lf 954855485617045544) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095471648) (lf 7896161339924160348238) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974959) (lf 990907373118521426) (lf 974959) (lf 974959))) (node (node (lf 8486322021408760414342) (lf 1008885487811018768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053955576127045770) (lf 9150593961442522431532) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15503777959) (lf 81370236092436) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 114358336749576) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 129751499767816) (lf 286725)) (node (lf 22542605918217) (lf 116557896908816) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162635) (lf 589870) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642341) (lf 882810540257738772) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92368641532038) (lf 3293521) (lf 990899676335603748) (lf 92368641532038)) (node (lf 4362461201) (lf 917528) (lf 4362461201) (lf 4362461201)) (node (lf 102158438020455122562727954) (lf 14630469704) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584161873) (lf 945849386612178986) (lf 7584161873) (lf 7584161873))) (node (node (lf 10182728842672787832836) (lf 3506559) (lf 8117450199120411656248) (lf 10182728842672787832836)) (node (lf 136351858475176) (lf 927827290380369948) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733373595) (lf 1135030259721961536) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 13154902084) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117414157133615939732) (lf 14631329882) (lf 8560280149878373056580) (lf 8117414157133615939732)) (node (lf 97926681115943860034904130) (lf 954855487496159272) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1013431976714698912) (lf 963883577471844430) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2105583) (lf 1062964968028889170) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3195187) (lf 101165002326036) (lf 1335443)) (node (lf 128105521160359) (lf 963849490866470928) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300559) (lf 123151745286190) (lf 114912858300559) (lf 114912858300559)) (node (lf 136355080077480) (lf 105014769303588) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 10537279627) (lf 3244381) (lf 1099008059235991588) (lf 10537279627)) (node (lf 63225610002451) (lf 7516815384) (lf 63225610002451) (lf 63225610002451)) (node (lf 8929206034056095482002) (lf 14227996756) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 945860937054306354) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175943) (lf 756690501989851164) (lf 9002947957855609290808) (lf 3691175943)) (node (lf 7010609527555859234970) (lf 8043735265026314502172) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398229021) (lf 1117005965339246664) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599003) (lf 1004418178912763974) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826971) (lf 13087146048) (lf 114362765934666) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 94565516558380) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 8265123247394833252438) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 1044956072647655516) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1105927) (lf 3440961) (lf 8117477200926966628372) (lf 1105927)) (node (lf 129205167038635) (lf 981863891120898064) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434573) (lf 123152819290158) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 1826852) (lf 1941613) (lf 1941613))) (node (node (lf 5301723143) (lf 3178857) (lf 8707800042780114944038) (lf 5301723143)) (node (lf 65424633258023) (lf 8043537106642709839900) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 954863182198407222) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641205973) (lf 12819300408) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6107144219) (lf 107213658521640) (lf 7674755365147364638780) (lf 6107144219)) (node (lf 11658900734477227884572) (lf 92363272077352) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 123709890977949) (lf 136347495825480) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792886373586534460) (lf 13557555274) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15100813457) (lf 1008922877850550356) (lf 127557442535506) (lf 15100813457)) (node (lf 44535120453641) (lf 94562832351276) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 134153237332063) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 846751500763168776) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 936839987327189028) (lf 11208417415)) (node (lf 59927477723173) (lf 819749693805658136) (lf 59927477723173) (lf 59927477723173)) (node (lf 101553310987325458780586000) (lf 123157785346106) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 138554371817644) (lf 1004413778718703654) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1204243) (lf 3342709) (lf 127554758180906) (lf 1204243)) (node (lf 35737953558553) (lf 10469507100) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 123151745384512) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 1004418178241675324) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280084) (lf 13086752814) (lf 108864805060676) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 92363809095720) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 1008923970718318668) (lf 778331) (lf 778331)) (node (lf 139104127525053) (lf 14966980688) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 30239724199943) (lf 756683905322778640) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979607051) (lf 94565516804140) (lf 58829979607051) (lf 58829979607051)) (node (lf 7986798663) (lf 12818907144) (lf 7986798663) (lf 7986798663)) (node (lf 3375385) (lf 8560136001704948105224) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 882786895388770324) (lf 1106053)) (node (lf 31338833174537) (lf 79169669562384) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132727140421) (lf 14630469678) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500509225) (lf 909808494965243924) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5033287691) (lf 3227987) (lf 13288128548) (lf 5033287691)) (node (lf 7583670313) (lf 117653516058648) (lf 7583670313) (lf 7583670313)) (node (lf 118211795902611) (lf 13825065036) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 990896932791222314) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108525670547) (lf 107212047908880) (lf 7674737348549831868472) (lf 117108525670547)) (node (lf 32439015923739) (lf 1134992876326420508) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 116553870311496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 990899676537126980) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 221199) (lf 16912769148) (lf 9003074065242245660740) (lf 221199)) (node (lf 97926681115943859833552900) (lf 9298140890235679752232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 9150566958536455831630) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 14765514844) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 7305793440084505690132) (lf 1409359877)) (node (lf 127555698237606) (lf 7822347307946563190800) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532717255) (lf 123151745351726) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315742763) (lf 107764957872164) (lf 7315742763) (lf 7315742763))) (node (node (lf 11611021445) (lf 3375457) (lf 7674674288259443916838) (lf 11611021445)) (node (lf 102816619585683) (lf 963886874261880856) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 14362214486) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 990896933328093234) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 89620667170844) (lf 129754720993336) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 9298140883638609985564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767837) (lf 1008922871206674504) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 990900782491205702) (lf 16846250203) (lf 16846250203))) (node (node (lf 8191210140627507527822) (lf 119857706909768) (lf 127556905664586) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 11543248940) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 1117010363386036310) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 1098999268176199772) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 8707800032884510294036) (lf 2617368583)) (node (lf 8633913990596238000266) (lf 10469212184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412305) (lf 12214337590) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727060930637) (lf 127556167467044) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892722831) (lf 3342697) (lf 97867943788586) (lf 13892722831)) (node (lf 135802102669491) (lf 9297915703657241051164) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206549) (lf 100063074943030) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982863572) (lf 1044940129259290680) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12550643867) (lf 107213926809644) (lf 114361826410556) (lf 12550643867)) (node (lf 139100905906333) (lf 92366493302824) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103322218709) (lf 963883575726948428) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180253) (lf 1004423676739420234) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 417827) (lf 1008926174237950042) (lf 127558113624156) (lf 417827)) (node (lf 57729259970569) (lf 94565516705836) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 74773166325768) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 6936723444023752441864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3260747) (lf 936842186350477348) (lf 1122313)) (node (lf 15906349229) (lf 376856) (lf 15906349229) (lf 15906349229)) (node (lf 15034097870) (lf 622656) (lf 15034097870) (lf 15034097870)) (node (lf 7584211051) (lf 11140849702) (lf 7584211051) (lf 7584211051))) (node (node (lf 10134659219) (lf 3449251) (lf 108863597101106) (lf 10134659219)) (node (lf 66524279136281) (lf 116558702215196) (lf 66524279136281) (lf 66524279136281)) (node (lf 999917328870719638) (lf 963883575726948416) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 1044940129527726140) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361557) (lf 13087146030) (lf 114362363281476) (lf 10537361557)) (node (lf 565315) (lf 1008898681950699560) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 1008926169741606988) (lf 1827035) (lf 1827035)) (node (lf 9445872513899808129212) (lf 1044949469739343952) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811084653856798556166) (lf 9297915697060171284496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233316286277107722) (lf 8043735273822407524396) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577798375) (lf 990866691188293640) (lf 16577798375) (lf 16577798375)) (node (lf 3522841) (lf 8560172030501967134728) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 7674593213570546450452) (lf 1597573)) (node (lf 7046766629) (lf 79172353916944) (lf 7046766629) (lf 7046766629)) (node (lf 12249052440094493458500) (lf 16912449582) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 108807751488355205353373736) (lf 945837291984273428) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1269899) (lf 3359063) (lf 13959299108) (lf 1269899)) (node (lf 4362412049) (lf 138546787123224) (lf 4362412049) (lf 4362412049)) (node (lf 133605361377491) (lf 15033172044) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 860288695843356722) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558702747794) (lf 954870333050617872) (lf 111063023042616) (lf 116558702747794)) (node (lf 103916399648923) (lf 981870486714155036) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 7516815432) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 1062957271447494724) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1319067) (lf 1008908582051905594) (lf 8707800060372300988486) (lf 1319067)) (node (lf 1026937276495052932) (lf 1116985074618597416) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942183) (lf 1135020364117442638) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 15570108511) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 107762072190996) (lf 4630683653)) (node (lf 1400875) (lf 9150512881256066826256) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 7516815406) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726091) (lf 111057050353700) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771571773572) (lf 3490145) (lf 7674728331454972461094) (lf 85771571773572)) (node (lf 837769598262853778) (lf 92369446043676) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045637) (lf 138553095848026) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 1098983324385181746) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13745439023113) (lf 1008913529384468508) (lf 7453367414664683094076) (lf 13745439023113)) (node (lf 68723839311931) (lf 774711497971826728) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556749) (lf 1008923970718318664) (lf 68725718556749) (lf 68725718556749)) (node (lf 70926889558125) (lf 1044943972181205062) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 4362346525) (lf 123156241842252) (lf 8560235120479169036368) (lf 4362346525)) (node (lf 963883583311200390) (lf 116559775957036) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8929278100447367282850) (lf 9298167939321234718810) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050873) (lf 1099005865245966440) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 120956211920916) (lf 4765048839)) (node (lf 4094009387) (lf 92362064068632) (lf 4094009387) (lf 4094009387)) (node (lf 62128917192781) (lf 119858981978166) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623630630956) (lf 129757338239012) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5435957257) (lf 3285391) (lf 7674692304856976687146) (lf 5435957257)) (node (lf 135801968418983) (lf 774704905331245084) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364884) (lf 113254932742208) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 882810542942093372) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 13087637548) (lf 9002947960054632546364) (lf 12550627467)) (node (lf 1135011022429847708) (lf 11274879016) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1135030266232520916) (lf 1117005965339246668) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719069) (lf 1062960569982378058) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10773096719422698307588) (lf 1117015863829921888) (lf 134155988795496) (lf 10773096719422698307588)) (node (lf 12101532530700077023240) (lf 963864884029227052) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906676933) (lf 882810539452432392) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 8560054936911655288840) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79790579942186610048679940) (lf 3359055) (lf 12348489764) (lf 79790579942186610048679940)) (node (lf 7449468971) (lf 7516569624) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 14630469696) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 1004400584847409194) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 3219847) (lf 127555295051826) (lf 12013723795)) (node (lf 66524279021593) (lf 10469900316) (lf 66524279021593) (lf 66524279021593)) (node (lf 1794139) (lf 1135020364117164096) (lf 1794139) (lf 1794139)) (node (lf 66528440393785) (lf 1004411581708681284) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121506840682645) (lf 548928) (lf 9002947964452679057476) (lf 121506840682645)) (node (lf 1614019) (lf 954855485617012776) (lf 1614019) (lf 1614019)) (node (lf 70925010313297) (lf 1135030259721961548) (lf 70925010313297) (lf 70925010313297)) (node (lf 1056863) (lf 14093639762) (lf 1056863) (lf 1056863))) (node (node (lf 819747502366670982) (lf 79169132544016) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 129206509461643) (lf 9150548925446248644652) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911015) (lf 1062924286098661384) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 8560181037701221892104) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 6936741465019331723284) (lf 1597575)) (node (lf 3825541129) (lf 954842291477479440) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644900102929465358) (lf 4832362542) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117020816129425576) (lf 990896931314827284) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624270987) (lf 3440987) (lf 14764703780) (lf 13624270987)) (node (lf 11216124825265393434640) (lf 7516782616) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 8929206034056162730178) (lf 119860592590926) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 891817741525762098) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 1597464) (lf 9002920936257845018680) (lf 1237015)) (node (lf 102816351084699) (lf 7896134290838605381660) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555816989) (lf 963883575726948424) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 1004413780866187334) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826977) (lf 10939334720) (lf 127556637229126) (lf 1826977)) (node (lf 56630687899719) (lf 94562295332908) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990885) (lf 981901274516242516) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 15839518828) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221568645) (lf 3277117) (lf 9002893894868871446548) (lf 13221568645)) (node (lf 90068884532267570048622626) (lf 963849492611383312) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092016033906830) (lf 1135020364117164078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250187) (lf 115455096930340) (lf 16846250187) (lf 16846250187))) (node (node (lf 94568470151300) (lf 3195235) (lf 7674755353052736733222) (lf 94568470151300)) (node (lf 8929061901273685835922) (lf 756690504405811228) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785989) (lf 16912449648) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641320661) (lf 936853738202202168) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269787) (lf 107213658374184) (lf 8707746011679214305340) (lf 1269787)) (node (lf 68723839311917) (lf 774711502401011752) (lf 68723839311917) (lf 68723839311917)) (node (lf 105181121531399715726983244) (lf 1117012562409111624) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68726792364093) (lf 936859779543466058) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6509830161) (lf 963883580894396494) (lf 129756331606096) (lf 6509830161)) (node (lf 44535120453701) (lf 11543642156) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 107764958093380) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 81372987424776) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 8707854076080038838292) (lf 11208302727)) (node (lf 59927477723179) (lf 92366493253656) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750363153) (lf 138550679928886) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127590573) (lf 1004400584578973734) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14026940553) (lf 3178869) (lf 114360618450986) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 1008892084880785436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 136347495497792) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 936853738470637628) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 94568939651116) (lf 8707854098070271393852) (lf 1286173)) (node (lf 516155) (lf 138549740404776) (lf 516155) (lf 516155)) (node (lf 1135028616763703452) (lf 1008922871206674508) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224522429) (lf 945870283775557712) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10773348923200854310916) (lf 981863889643962384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979623499) (lf 1116987273641525292) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986815079) (lf 909801897895477256) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 7305757404690416893960) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92918464454789) (lf 3490127) (lf 1044938474622779428) (lf 92918464454789)) (node (lf 7583686701) (lf 622616) (lf 7583686701) (lf 7583686701)) (node (lf 50033618214931) (lf 16912449600) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129722695761) (lf 891817740988891178) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161436819) (lf 3539325) (lf 7305793459875714990136) (lf 14161436819)) (node (lf 12416630952) (lf 1008892084880932892) (lf 12416630952) (lf 12416630952)) (node (lf 121510733439179) (lf 117655261069376) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259417144) (lf 936856481008582724) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12684861589) (lf 14228414548) (lf 120959433146436) (lf 12684861589)) (node (lf 1613893) (lf 92366493548584) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450596896) (lf 8043735292514105196622) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 974943) (lf 1004423677276291154) (lf 974943) (lf 974943))) (node (node (lf 1035927981061849222) (lf 79172353769488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173196812426) (lf 9298167914032467279916) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9076870068535266164902) (lf 860280997248581652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 8560226073697495678984) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p29788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44a240cc5a10b360f0418dc3bb2221097e06f9120816b05e40bf920d01b202d2003d25301c644bc00390fb0b4616747638ecb04be4354134831b049d097e929907700be42c410480e3225e072c03091110bc2011c13991f90ee5038e2eb907700724412003c04700be42c403091110bc2006c92980e321aa41dc12f862f0006072c92391310b72168c2cf820903b2200c3e0880f103220940f88243000e0b0418582bf21d5038e929805f2162072c2dc9077041200e488285d7225e038c13381d8a4a7494c92d90768637017402d800f02f20c6c0d7526190a6497e47488d282f305e406e80b4a4b7017c85881cb0b72496a92ec1cb0b7241dc92dc20903b9494e83b804700c2444440187c1101e017c85881cb0bc208240f7925324af09cc86a52538b46167412680e304da44ba071c59d0b46018488885e100be42c440187c1101e011c0e5820904a207c416088bd06e2017402d92470c0216e42d08ec71d96494c1e2912124ae1664316911707fe056c0d780e3045e021a92cc73b0d71495e00d91310b46167c3479255857643aa929c8050f86232403091110bc249463408612a49b098c8975247a49a41dc2ec9105007207242ea912f0b72491c927c21703b9493683b85d9220a00e41b785d5225e16e4924924d10d20e2a926d0770baa44bc91c85d9220a00e42dc88570f96202c10b891aa493102c91b524790161f2c42b88030f82216c83b85d9220a00e41b785d1225a16e42d0859d248e409c924838b081610542089117225644840c08041016e037c7ed83fd2497106c21191110bc201341d552498bb244142e8912d0b4616842cd8ec71d960f2c1e083cf224244447ed8061077200f4215802b241a038c040524790161f2c42b90770bb2441401c836f0ba244b42dc9247222e102c1c583cb07820f3c89091111fb6018401d87faa48f176488285a10b3a492492383fea49341dc2ec910500720dbc2e8912d0b7216842cd838f071a10441e083cf224244447ed842300c20ee2923c4b309724912448c891097612d4922d12b09fe44a2448c89111c6489435c87392255490e01a81c904a609a491590fb10121cec3e388e30d7148fe379813305b921a643492378136445a434d2430b7248fc42b87cb101621a489685cf20ee44bc0e4923903bd21a6921923f109e1f04434836f0b36022c0128019078244441dc841b07da18c491b5243807241da920c3cb225948fe1b785b90b36022c0128019247e44c42ea85d1225e44b483b862d078248e488883b908360fb443487c11006234448d860d0cb148fe1b785b9071e12a43e884b70962409c8959129247e44441df83c3224248bc7ed523f804a167c01084a502b2128c2cd801900223b1c76583b909d203440d78177023548f689484ff094948ee43488f5109d47ee3e288d324690fbe2eb912f20ee48e42e9912d0b72166c045837303b6448433f83ef0cb247ec1f6523984ba48de04c90d487df009400c841b083a0ee488841dba0ee48dc81385d7225e18b41b981c90ba644b42dc808b004a004404c922f21aa3f6c1c9825d0062087426684c703b644ac8948803081a13e43e0886907dd48de2eb912f0c5a0dcc2ec91310ba644b42dc808b002207241bb8ec51d9200d404c90d507260974254922b1006201c40487c10f8a1f1c3df881911a61f844718243246e103489584bf244644a40a2868d01d61ae439d8048a46f18b491ac6810cb148ce00c8011010148c643488f5100548be00c80110ff7037c04047e986de1f44813802100220e1c25b912b030204523e8c5c9006e12f41c741218b66167c1cc40498216042400681b3024205a43f887f30fa61f443fd87e9032a012409e522d896a03ac085522b8b96077a914c6f3026613c2913c1b9032a15ec3fd8903115d489627b84ff22520dd434680eb090d488e0e484a9097e44a407581df2443042c90fc809243b235c3f0521b88e6448290cc7030e121e7a90bc0430729485609286dd027a1bfc416c7ed117223c208ec36102461b7c16486ff105a240c47541178e4e1442044c11d0026045a043c089001e021a2c6c56d0b19483e1bd920ea427483408952118c5a103432d520f8c8602941fe520d81e203bc0d7477384b248123b8c7710f061dca8f6c1d523d9482e2b9843a902f1f3c40b4815902a218e4568862a41323d4434485d8f82216a003c007000a2172268c37709a1481e47a8818a40b001c001862f0481480e3e38890a40317841d551ff8f8623228fec5d323ed2176186868f0559209e3e1885c9023204447b8826a3f721a447a88d0a3f3206c0f751f786ee0e52268c5d909a20e6240dc81111ee206a8fac7ab0df547ce47a880e8cd704b4098802a8ccf19ac2ce8666a3e304bc095802aa3df1c9c0a885108dab01f403f802a8d9f1b542cf86cea3db03cc34d82baa3d705340a883fea3d3074400f85a903fd479e1e083cf1fe9458e1658302923707240ed42b183a2169c15881fe921f1e2c3c182450659242e48589a7121e0a2c4b3490b921625bc143891a946b1a143439162943b28d48f28d531a2a118c50e4d5388ba112c6a94a35946a35d4516845f1a2d28d651a8d4308b2289251ac45108aa110c51a51e588a6115c2238d2292170a2414e890aa3c7018c03381ae94030a2414e8a00a3c3010c1cc51df8082046a8eec1c106d5) (ReplayFast.packedGroup 6 0x1f3e2b783650e661e7a1cac04507291f2e362876c8f8f1a9407f82ba8f8b12f4074810a83bb17040ee47c392361f0603c871b900a0c6e47b87d8800f16e4003912d0ba641dc88281c900720c6c0ef8007225a41dc2e7924c88d3099c0ef43ef8082044a18dc80b0f96215c1f7831b21f50fbe40587cb10ae20243e388e3100e1f144698007225a174c882836f20ee00e42e891310b9e44bc2dc873b04ce11a41c7865b07de18b488b4469800e44b42e891310ba644142e7912f0b7216842ce840b2492105488b912b07de0ffc92c84ff0d1a44a218dc007225a174c88285cf225e11a420584150822445c8959121030a492418d8fdb00761aae06f80b688d3001c89685d3220a17441b79077007244c42dc87d1071e409c254804102fe47e408d431b800e44b42e9910506de41dc01c85d1226216842ce87e907860f34888912108460ff2024c0f31031001e2dc80071fb611a483b81c9043a0124858831b220a1f9c3e0880f03ba0f3c40287c30fb2232438d431b8bae44bc18d85d7225e41dc2d1859d04a6097491c92528637001c7ed80492162012c2f19077043a072492384690636445c89885b90b46167c48d88030f82203c45e81f124d60b0434790eb24a901260038fdb20ee0874234831b222e16e43e785d7225e18b4131891b100e1f1446980490c0b1a0432b40498c0a001c7ed9077043a11a42dc87cf0bae44bc131891b10121f1c3f088030f82222c3df831b222e491c89885a10e7643ec021826921aa024c1c984a903920dcc7628ec90e721cec89584bf099a44a4813868d01d6488c0248147090d18160038fdb20ee087423485b90f9e175c89782631236201c3e288d310061f0445e831b222e18b40e48601248e1c5c89882350d022d0432b86ab24d6181459d47cf800e3f6c83b821d039211a42dc87cf03b9206602087fb82fe044a3e7c0071fb644141e7924708d20c6c88b8373226216e440587cb10ae0e2c1c68409095212f43e7912b204e01ac0208181103204523e7c0071fb644141e79077043a072423485b9222201343f387c10f9e035403c87d90f8620140ee47e78392200c0ee47cf800e3f6c888804d220a0f3c234831b222e0dcc42d92010836107490d471b8396178c108804b03de01e414586128e2f1c6c3c2871688d300c483b431b813616842ce831b06de0dc41ba9105222244a42eb912f07fe0ff427f842322564484209867f13750c6e04d80071fb616e42d0859d063644142eb9077225e08741fe80430c2e200c40687c10f9e225442d84690fce448230bc1c903b911a633f80071fb60f442d0859d01360ff420d83ff09ee491c89885b90b46201440387c30f8a220c46488d30c26185c2ca85970bc2178c88890b100d600ac0738469082644ac27f9129090e12d435790270cae060412980bc88d31964234825301aa02e23f3d24b08460f2488847d3a4be201a18dc09b0b42167418d83fe89c3225c48187e686371fec895924722620fbc04d80071fb60f3c3f4884f0f82216c1bf85a10b3a166c1fe924b2242103c68784d309ba11dc285848b020634442708047009a0c6a270c007248e44c404d8fdb079e1fa442787c110b6106c42887c30fb216842cd9201222213841dd812500d601ec10890b089c3001c7ed85a10b363b1c7658ec9222213841dd8431112e01a403587d3035e42c43f381b1042204ec03d47fba48e44c41f7809b000e3f6c1e787e910a21f0c3ec884f0f82222c3fd84f709fe489489490270d1a121c0058041030202dc06a9077043a01e23fdc09b0b4216741ff43ef897a12dc2589027225644a407a83ee8fd316e42d0859d071a12dc258924507fd038e10e891a816b21744274007800e48dc05a912f01c6175c88280070032004420187fa87df16842cf84a9096248f2071c0b501c644ba0edc21704aa246a071c5b9248e44c400385d7220a21a40ed88570f96202c83b81c901c6493a0edc36f070e12a43f440b58c8e001c92386010bb602d431683ef03b6101c89040b5a46e001e92391310b72168c2d0859d000e41dc0e49265220a175c01f912f005602d4813803521d6490c85885e324ba200c40487c10f8e22f4448926b86e618b42cc5243a48e44c400385a30b4241dc9329105007e00ac8758217248522464489116a1d71a34347912901fe43aa933c73909761ae2921d077016a409c01a92472262001c0e485b903ba200c3e088bd10121f1c2d185a124ca441401f802b0bae44bc2cd8ecb248643543179267222e0dcc2cc85e1222207fc1dd8393091e48a2933c5b90b421674448c89107fd490e83b80b5204e4994882803f0b46167412685d7225e491c89885b90b4249ac92140b5a0ee491c89880070b4616849329105007e00ac07990eb0d1e039c2dc85d7225e49a405a80f52252499c935c4a9072502d60e48ec71d9607641298267016a43ea934c21720ed499e1ba880310121f043e3888b11c6121c35c925909ee1cd439c90fb225613340c1855ea4cb00ec932880b0f96215c83b803906de001c92391310b72168c2d0802b1032409c25e838d07961fee3fd91209033039c40587cb10ae200c3e0888b06de491c89885b901e603d487591290d1e12c4242838d09be2062932d077007207242dc924ea4c7057c085525b8392096c0ef5253849a43528fcc36f0fa20e3c81384b101ea)) (q (ReplayFast.packedGroup 6 0x17243f3490986ce2d02483c5d521d524162b292269207170c93349018b96496208ec2ef023923ee2b6928091f300cc62e48f78536463a47ac1d124790d761ae923891df072492348e986de4922471c36f1d89236e3188bfe9123159c44848b986e24802456c035245522862e5925a83bb07240ee4179807605e23e2c0370f891f2e3db87ca83b717040ed41d78392075a11fc1cd047d09060e6824087e30dcc1f8457d8aca15f21d3c371074d0eb61b883ac85930d8416441f1839607c20f6c1cb03d907be0e581ee83d7072c0f543ed86e60fb20ecc1c903b1077e0e481de855b073c156484d86ba47721b5c35d06d50e2e1b7838a870f0dbc1c3438f86de0e3a242c37509090ea61b883a887570dc41d543af86e20eba240c375090112261ba848889070dd424144fd8ace13f220fc56b083d1f3642687cc90972134425483d909a20f2419c84d10651fbe42687ee832b22e40ca4059917201623fbc8b90fed21fe45c887e908722e445047ed91721fb2006c843001921064218840901b210c40647dd90861f72415c84310551f2645687c8915722b44554887915a221a449c8ad1125236646d88d890fb236c43e489991de2262433c8ef10cd235e47d88f8913b23ec44e487591f621d245fc903117d226e481889a912f240c44b4877920621da41bc903106d231646b88e29153235c454483f91ae20fa41ac8d71069229e47488a6910b23a4442486d91d221b2411c8e91045220e47b8882904323dc410480191ea20023dfc8f50f7d222e47a888a8f0324243c048c3920e1e02460c9050f0122fe48087808b3323042cc48bd917e1662400c8bd0b311ffe46285988fab230c2cc41958ffe06523e6c801032901663ea8058801b1f3400647c98f9200323dfc7bf001911a60e485c308d14a7602284cd07310c4e1af831289f7159c27d44e38ad2138a272c56909c910862b584209aa7114c6a943eb86e60faa1f4c37307d1121e1ba84868af715942bd45798aca15e2942c37725094a0e0e09282a4f70d9493d439786ee0e5a08bc56f022d49ce0e99272a4db0d94936527186fa49c2121c63104852cee1bd8b3aa1ab1a9486a486986f621a23e8c36f0fa123261bd88c88243010c090439586ee0e5290bc377242d216e2b7885aa3df15348f7443f8ae610fa124c1d3049109360e9824c8497074c12551e186f64782286c56f0a190e4e1bb839287330ddc1cc439186ee0e42200c37b08010fee1bd83fa87f30dec1fc44398ae610e221bc573086d10f62b9843c85b70d9c16d42df86ce0b7a170c36705c1127e1be849e865f0d94197432986ca0ca2193c365064d07f60e881fc83f307440fc41ff83a207fa127c1d3049d0ade0ea82b68577075415d44a786fa129a250c37d094107de0e881f687770de41dd44f58ae213d2279c57109e513c62b884f085b30d9c16c42dd86ce0b7215fc1d5057d0ae60ea82b8857b075415e425183a609421dcc37907710ed61bc83b4876f0de41db43fd86f60ff21ffc37b07fd12961be84a489db15c427644ef8ae213ba2c4c56d0b1114562b785148a2315bc288450f8ade143a289c56f0a2547ae1bd91ea8b0f15b42c345858ada16122c5c56d0b150ef61bc83bca4df0df493752298ae248a23e3c1d50f8d48fe1b3923ea537010c8fe44d1808a134294cc5d10d994a5e09d929591661fae47787eaa52703d408d47fd8ffa0652948c03707194a3e2d386cc905f23bc417528d80c606ba945c6b7071a215c472528981d249d2943c7e311c94a162eb8398877b01ac2fe83bc871b0dbc1c652838aca1ed42bd52818a9e1622487c157121d49fe3da852f020a4734469927ea0a3414425a84b1206d414682884bd22f1128e1be84a2a4ff06dc19a814502cd45ee25a917aa4fb1eb429791cd037222ec0b387f9909a1fe293dc729065115fe2b2857e872f00fc1cb5279916623b647788eca39b15940dc852f0af5187e2f9861ea31741848c584b3239949de3c2878d0ed149d61b780370212490c1c644a38d4a03fc251527386f6190c2db432b86ca0caa40ec843103949c607a84a4a4df15bc2b8849e8bf717ec2fb879e8557073c1554c2b851630aa936c729065549ae1be84a2a4cb23343edc8ad0fb549760e885f303f10cb61b2832ca4ab0d94394832ca4a716fc30a438986de0e22927d24f23020f248b3524f879e0f0c8cf4c5d879e16fc1c64a899512493c62782f518b9493e17382ef18f92a265448a7905d229ea926c78d0f061c62925c3650d2e1a6c1944243839a024c12152498b8a0e3a42bc8ad10ad491e0758035096a48ac90f81088fc722b43f1524585ee1ada921c8590fcb210c3f2523d8b9e17cc05f443b8ada11b4067843aa4731ea41b5523786de10442e2838aa44b170c39d865aa447481c401521b817e1edc3cf51f98e0e1c3c3cf4bff81260902412c8f51049194e5ff86510ca635da5ffcbe50c9e2ffa8c7c285053227da845d08b0b96171c8c7508ba112170c84550eb8b6e1af433050d581fe129a18dc31b10a13b16019838a968300ac8f882b305b92cee04d83fa937715c4335802b029606ba469c8b10fe723ec3f940bf8e4a1c8c2db40bb8176004405f41fb83a207ea464c09b07f922de2e8870d0c3d22460a384fc90d3026c1ff485b8e561244288480f8b9e1fa631b86648fc321243ecc8b9116d) (ReplayFast.packedGroup 6 0x4eac9e68e42a7a30d9c20a8e49098213fc04d84a507fe006c2d281fea79f00c42f083c9009a216442887dd101a47fc03c891b052a184a9e6c0311f3607749e5c5e107924f029e4c031100607729e3c365278b190c0528250a787246c9e0c80523fe49429dfc03103b94ef62f08371277d4eee73693a1242e16e42e985d90bae0d9c2cd81f9040207fc02f83650b3a0064128859f00360afc9dd80471f2a3ca41b282511d16390c1e480311f4207342f08371277a077440193bf90ba200445c86310c5e106c1fe8f54a77b1a3c75453bb9bf237d46ed8df11b9a37446e9862f06e217840e4825d0d1e200440181d8a7734b5430953b78c620fb29dac7bf0fcd4ece2d283fca763169c15f53af86ca0d9c9be53ada40621829d5d3a11e514ea61248e74a74f0bfc76753a5849639d29d1c36506ce0ae29b5c0e926d54e861b3939f8bfa01ac0ff539d9d8e3e8437c8f94a7370d9c1fc83fb2733169400c81fea72f18dc43452118b8e077c3e99210a72b02049c9c019016d4e4613880bca71f4b7c0ef43a78bc20e9a9c6c4ff10d14e2e03083baa7131d9c0c28356a70f17649c346b390122314359538789960e429c2c36506ce4e0e07f86a5057d4db631b8660a59313fc2af4bd186ca4db25e2cbd105ce2f12943c365259120a634780e9250e0aac41488250fc6237c08482f50d6d4a1e17482e7250d0bb634780e905da0aac41488250fc6237c922d24502110bb617582ed250f042494386b6a46b16ec91a538182fe0d429bfcc7b050e304a9bec69b05714dee19a8c6aa6f3008408c53778e6a1b4a9a6c365269a02229bac36706054dce2e886d0a6e306048ef536f8d321d843694ae595ce2b9419b8af8a6db0264124536b8212487c0ee43ad8792178402683ac872f17641cb5369806a042490f8616a4a70f042f09252a6cf17c41dd53658d2603b42424c07980e0a246455363899203d408c4c5198a229f41738c6ca6c31e2c3cb8714a6bf077c35b935d918a20229adc03f23ed4d6634786b6a6af1d8c1a953558d3249c29a9d35305ca0bac53d535394b20b9c5aa535186ce0bfa9a7c78b0f2e1c429a6c6c506a94d2e1b3805f03ed4d261af871f117d1a8e95f891a8d3f1a8c34f47458e3e1d129a3c03503ad06d60da8168a68b176490b53438f0a13ca9a0c46d267f1e1c2c65305834214520dfc6dd024a1392060c1bf01824c142bf533d80f61c6e38d8616a677056c3998510a6731edc3628714a66f1eec38a5335819603340155333828605a2998c34b24a94cbe37882e0a65b1b8409482c889c7049436e84e2a0f320343ff4fdd8b9a0e32313c1450676189a47fc33b11fd189e31392cc9f8b3f14111821520f13f167ee82171f891df645988b511da236437f877d0d114cae07c802aa65319ac2795321813202f2329d3210ca62fea993c5290a463692992c1b9028e147c92dd25b0af50c4e0dc8312a6470bbc09186df05914c863298dbb0caa35d25cdc60917354c7e09984f4a63b1b7437d40f981fa03e40d7531b8926157298cc5310a66146c5975317887e11ba98ac5310a6614ac5955295837a4a52989c00f003202f216ac1c50aa2161a158c2b105a94bb6126867925d94c4604c863904994ab639092ac9077053c9364313828a1c8428f83130c4f20ec0b446258c4a166c313530f891613c2985d30b02aa0ada986c26d06594c2e3e382b90d461442984c03d01014c1e09582d8a60b107c43ec87d11694c0e07982b6a60304cc279483390661e0297fc37d06f6143a962c01b022521ee962887aa5fb05540d752fb8f061e1c28992f98346482a3fcc7f902d120ee3fb883a91ff051438f88ff02d14bde3fc8742a5eb068c28952f3891648a2942c04325094b5e1b292d6a3bb47742bd52f183460392977c03f07254bb6321920aa5d717e41dd52e9838e1ee42c652e78b3a16b43685239848a48e2972c89911654b8e44e88b0a5c305a43fb8848a5bf4afc1c645538f72154a965c897115e15fa91cc2af005526ee3dc9238846f02b44dd414d846e0514965414b8296053401552cb86764b2a16ac2d5057521e644e8878a5bb1e143c6876ea5b71bac3cf52d987b619dc20f52d78e5a0cac34fc69f0f3d4b568ff8804a5a71a3c40052d18c820942967c73106590f5e459886707ad4b360a292cb8e3e0c4a964c63904954b1e3a288d791ae2112962c89909c94a562bf929502794b0e0218392a58305a43f988b10af14afe4068858a57b15142c452bb8e420f6c27e47ed86d61fb409e52b9a3e20b7a95bc0c908414ad62208584a5671ccc28a52b1815e02a401552af8252139265ec041016d31f63968153056a0cba60accbd18fa0a2460a48fd8c9e1e9429e81470e3a0f6c3a288fd09f91ff63f987fc91ff1d143fcc7f911fd4ab60a484fca557017c0fd52a98be607ea953c1250279154e0e285530b154a960e2858ca547054428952a18bfa0eea94fc71d09f923f642188fca517056c3998512a50304140b347ef8fde228a933c8490fb215fa91cc5532471496e4698168a4931f842be5247838e162291ec1c70b191fb63f68848a47307142c4522b8ba60e42913d20310a9480638e84faa3bb235c458518f90ae1f5240ec81d0ffd43ae02d805d035d1f263e487d49d8b17249454599918a166262ec71d11212ffe07f86a505791d1e46b87469683))) (q (q (ReplayFast.packedGroup 6 0x89c763486390c61f5240ec631103a090a5e1c2ef05ea2f0a4f8c9f1173a0a1c5d74e9f86ce2a22125c36506ce092c9cc824883ef4eec0fb8e9f0b8216fc7174e9f9e22173472741f7a77607dc7364e998b4a1982748c0ed0f7d39fe2ea86cb0b5a1982416c82d0275375614e828b1845301e31b88c896a717543b086ca83ef07dc72146ada6a62d4a0fbc1f70d59232e25e92888d5b1e2c3cb86ad0e224dd245ec04d00f51ab63c587970e264e7460a425b980e31b20fbc1f727420d9c12d8035117a3bcc7888eb11bae4d2c02f86ad040207fc75d86170b4a202441f8cc10e6a1d8c3b08ed711963c32660c5d50cc122f612d81f727423ca445e83c11f29232e0b2836904c20d2245ec8bd11963304100821b26964d446ea48cb806a17541b38df12696017c10081ff0c2e169c4058857071a12a425c86d30ec23e9a153c0350272086499e425b83ee3a9c153825b117b3e5401c836f0baa0d9c10e8e990c2e4f3c3b0880511f247fc25492530dea0c0c3688a890d323b342558ec084b71aa412d80390baa4e841b28f351c1608741e786171016215c6ed8e7f119622f41868c629bb709b494342a78d523a9c12d85d527420d9474882a71bb61ab474f8ebd0ec63b6c130836918c22ebc186826d1cfd3a462ea83651be21ab474f8ecf0ec63bbc130836918c22ebc186826d1d210a9e7538cc104360a9a660c3c1198200e41b785d503921e4c0d283670c2e200c405880510ba215c8ff838d0716494c25486f50d9e1b443b085a70d1616b434c81ff10021444023801900be0eac1ff83dd1bb93a9e9e693a106ca3bcc7888e9d1d4e1d8c76b8eb11bae1ab475d826106d231845d7830d1e7b09b473c4eb18bc20d9c10e80310792185c40291ff0c2a1bd454483031d753a9e78893a11de6175474f8dd700623a6274fc78b06ce1e5c02f86ad03fe169c38c86cc9d3317842ea821d0792185c40291ff0c2a1bd43308b418b5a1b32465d3a1119612a4927838c91970d9c36985a703fe003c00d8118917b1d8c77446ad844a4d2a153c20106ce085c9d3425ba79a4e8475b8f3d1d62096c100821d2696374a12dc25b00720a9c48d425b86ca094c9438e7504b64d5c74c42a787821754405880510ae47fc1c6925309521bd436886cf0d321d8475384ab1d5d07de15393a103ee3bcc7888e2f1e2a17843568dd70792087401893c10c2d1ab69d08ef30bc24d2c11282011d76098c34086f903b24b5430841f7854e232c9d58f9503ee394c01c86ad1bea4d2c11282011da2185c37c880523fe494a356c0390782178434781cf06de013410e93c9279e2174400838d07160eac25b84b108360f747d58f851eaa13fc9cd41f79f2a390c347836506ce1ab4100821d03ee07e49a588bd0032169431782511ba1232e15393a116823cd47278fb31d6200e49c288cb1f02080434684b10c2e202c4048857118a0e34474890107860efc20a840b1dde37c47b68fa71ea200ec06f809b030a02da5a0c36f27422d047198e9f1e72072401c938511963c8c100868d0962185c401880b1012215c46288f911d21ae4660864b10012d061e093a9270a232c1008b411ca63e1401c84b1231f4b7c30b4b41919608049c283c10bc20dbc1b283670d5a38f434684b1168207fc2d285a7057e008407982511bf6389c01b81cd0c5e463c1c64b4187820dbc1b28367008e006400d805f057e37342d688f904a2213c71381cd2779232e1b2836703ee07e400d93b08d5b00e40e483c10bc20dbc30b8b411016201442b91ff071a0e2c92986130d5a192440042a7854e232c8fd93a4a7534e841b38e9d1d3e38a4759803927a207dc10093d303b94e969d0836506ce3cf478c93cd1c523acc01c93a90b4a4f440fb820127a6246c129825d27494f4e10085e127814f469d485a500720d9400c805f04a2374c73a821d2796097448d53a980720d941b381f903fe080400c805f1ba64f2c48d825304ba4ea29e6c36506ce0ae415b85a72787006c0ff4f3d86ca0d9c79e4f1986ca0d9c78c51fb86ca0d9c8fd8f199e324df474e53b984a209c28fdd3a106ca0d9c1e08f3d9d3e4df479e48cb86ca0d9c7db937d1d610a9e1538f949173046c1a786d28553026412842a7854e0aa47838f9b007233049d088cb23f64f1c45c862f04c637449a586811cfe0f0410093b903bd22e646591fb117a1a4c45c51fb807233049d08ddd1e36098c9a583c104024f0a45cc03927420d9c8fd820103ee07e49a588b9003216946ed8de310ba0ffc1e0884f09fe0e2c20a8deca3f700e466093a104c6246c40291ff0d02184c1e08f28917b232c01c836f1982073c45e87ff104e203445c820104c6246a45cd3a106ce07dc0fc934b008e00642d28ddb1bba0ff41e0841b1171232e13188ca99834e841b385dd0bc207fc02f8dda919718b4205803903be47ec40342a9854e4e841b38e2f1b9a38cc72c8e5307824d2c02f85e1040207fc34085a70c26231c465925f055238d4205862d19d230dc13d865885530dbc0e793c71c4e18bc12c880105521962153c1cf27420d941b393cd040208740fb81f91c5e38cc72c8e53008e00642d285a70bba0dbc01983cf04a2389c31782a71c6a0ff420d88b910ba209c42788bd11c60aa634993d11c790a9e317836f039e0d941b3840b01260e2c42788010f7e0aa41538cc0a79b) (ReplayFast.packedGroup 6 0x94472c8e270fde1e741aa8353030a09bc3588e490e72394a3cece591c7a38bc6fd84b30f260d943ce878b0e6a1ac41a8818523de392426d8769272e38d427c8cd3188208e45f746b1896609bc729862f11260dbc03d81cb11ca1f5435885e30dea187472748938966224c42b84870fa213dc20588691c691fbe1b285ad04a2389c71e8e2f1bf612cc03d8e2d04e60d946068c03180a136c19b8335182e155456c47db84e6305a311d1f303dd0436047810d0b9238ba086c08f06ca0d9c9be8e58811f0a8c04785cd0b963c62047c7ef1ba63c1c3ed938500f638640868f810c46080c25980eb1b8600e430b808f10161f8c084810b0272057c7038df08c474ebc7db410d80f6188c37a890104064e146f6810d00720d941b3861710161f8c085815f1bc60afc34d8fa0920300e41b28367097a065430b880b10121f8c46286b70d160afc07392631bc5188e9c28623096612f49d78f8a8c4700e49c2836712020654311861710161f8c70a815f245a2a247604e29803202e270ac36506ce378c15b4623832a00e403d81e106ca0d9c086861710161f8c085815f1bc60afc2d3859f0c46381e01d93949bc7004c01080b692070e3c9308658920338a41b2836712021a2c15c490186ce0c041718039270a0d94100822b0c2e38cc40588091bc6215c462838d0d720f0c39a8f230be237d47c2890112063b8c7bd818506a91f6e78380391ba64e1403d8e07040a1f6c70a93af1c4a12c434686171012231473647db80f6381c1028f0700724e1430b8809118a3a9c3ed8ded89663dd23edc07b00720354102861710161f6c6f688071046215c1c78eb107190436073810c9d6301ec10293a301aa01ec2d6869b11de373474a845304e6095414f4ea7897a4e8c3458e6d8d6e1bd474f4e079e0e374c3f781951c0d38ce30b8803111603ac047868d0ad21212714d3af1f41381e70c9385275e00e47d08dc11eea023e04786169beb173c30e4195840601ea047c68d096a03ac1ba807b03960d6c401880b1012222c3f188c5090a121c91681090d6e1ae436e81250e3a14a40a381b30f461bfc90a88f10096210c0ca87bf011e13f26f6c04b027201da6eec4b50d1a49626e9c36506ce4c0a6e4c2030c2d23be1b282a88c4708b431147ef86ca0d9c98187ee91231be435b47ef9c3223bc01c836f00f6178c104938503960774401880b10121f8c42b88c51b9212f43e888f91eea222c075868d245a04244008485090e1adc35c81b3024a0f7c38e852711221be43f7813c9b9300e403d820903ba202c42b87e31b92374c1b28367013209442d682b89ba70dbc9c2836506ce3a1474a80eb09661a6c08588f9071a0afc0af8dd10796004c01080b701be3a026e4c03900f608240ee938506ca0d9c6e4937d1f15372603d85e306ca0d9c07584b31b920ae26e6cdf901be3dca6e4c68b0d360dbc03d81cb1006222c40084870c5e18c427b8fb9272e3d6a477d3851e060dd403d85e304120a8c0e5836506ce0adc98182b91e32039c0108e070d1616b401a84b504a2077473c880311162004243862f0c6213dc78a93971df11f4e0ec87d30cb122f62f0867f078a184a420c07924ca184a3eec6870c25092e125880284fb09f41488c2886931784309424ba4120fb20fbc73f2421041e30b92bf071501ee7368367277607dc92e82291d4e01ec0838f07049600e40198dcc84970d9c2f981ff0036006400783491cb217443fd8e2d06d2092c06a80b7030222f4610828b19d1092e1b3925d045217cc0ff800f00361fec71691ed1c5237349d08e330786011c100836500f21f7442c8a0310823344471830d0b8a389c729826d049521061b385d10be607fc00d800f108222f42678114917b0d9c8f481d10f26069472484150812394c71a93970c6e144434c85b6908306040588e49082a1024729880f1c690d262e6836724ba080430b880b10ae0d9c92e82291bce4e8475e83670be607fc00d800f1d620e3218dc1811f1d0a9e2d68250820f01ec75381071e0d0436075831a820f0d9c92e82290be607fc00d8019008e003c1008e431c3200e42e6861710161f8c3ed82a70692042408680e901d6057c18d81071ba50a9e15383498272379a18dc36506ce4e1415f869b1f150a9e2e68de7054e0e0453f410780ee035405b407b9d4e0d9c2f981ff0032011c007925d040208a49d08349020e172403d8e331b9a37ec1e18033027212f445e831b071901ee03d8de70272386203dc5c90072185c40587db0fc601ec06a80771b9212f408480e901d6374c9c28de280f7172401c861710161f6c3f18de700f60f0c05b8e0b02be12f408641079c5e375c70385cb006204e430b880b0fc61f6c03b80d5017202dc129815f11de041c78180e9270a3a721a4cea71e0e0d9c2f981ff00360064023800f24ba080411493a11d9e3ac42e48ddd006637b41c68ecd10b203544068841017202dc129815f02fe246c7168e4906d21cf41a44ded8066172435487930f160f0c7198f2f0c2e202c42b838f0812105478d8edb1e7137762e486a90f261e2c6e68ded0072185c4058857071e102420a8ddd1bea3b6e31b85cf0cca1984137876c9d9f17241b385f303fe006c00c8047001e4974100822927423ac40c080b701aa379c75e8ecd80660e3418d80789d7b0f0c7944eb189520462753c36724ba)) (q (ReplayFast.packedGroup 6 0x37fe03083b69be313941e486fe96572cac28e8b269bdb1ccc0ad832c920709bc05d471f8c5a171448146918d221c7c1564dd183a208ba6e6c06b2541372611192509b8f015c0f741fd8be607f26e1c5f1077131669d6848098af1c9c2864c4d89f23572571c63904d619a2479c64307fd239696a891a9177155c2b0889382a2145241cc21d277d204e2f083c9009a0eaa0fec2cb03f920462f083c90c291ff616582ba8d631bcc98f464b8b3a166c21183b900320ff2189c24502ae0c9a187c0ed055a07b40ef41e783de0a7c4118812832b010408d8183804202f20b1c203123505861b281831b8504de27f92708187390c04781951e0e04dc0618ee91d52173401c836f095201ec1b388ef10161f8c42b838d02c20b0c0b180e90216057c76383030e1a3e5447c83cb1bce38547b1416380f612a41b2831282c30d940ce81a506ce0582061c0c31d5105863588c4d189e061c2aa833718bd030e2e6803906de12a403d836506b60c3c7128ef11b8e03a44778803101620343f1885702160e3c1c6815f02ca058c0b086b11f5e0b143258c6118060d040f38c6b0186153c3e68c67117611443da857c8c97057c358830d17de3a52187c07b06ca0c3c702831391ca212c6ff430f8d1e173401c807b06ce03a418788ef1006202441288c505561adc16186f506063ae2187c0e90d1e173401c88ef1006202c40488250fc6231415687c5054b0cec35c41379e0e0654721808f026e1ff419885cd007212a403d83651bf2204440587e310ae0e3c41c88930a2e06141aa854f0a923aa41898e931c423b447dc82a5061d0c4e03d83130586380c3258ed4862701ec1b28367189a2b8c6008c5918ae09cc18948938f260d943c588930ed20d540af810b01d23abc20a8eb29073204440488c510161f8c2e6803906ca0d9c1378e1906a20d4c0af8735021603a475b8e9715121bd435d47fd8b9a00e425488111016215c1c787fd1b92387c449840911e638323fecdf90ffa3aa2408c5cd007223ba3fec03900f63b1c161820501d201ec086860580f609cc74541379c863c1c0ca808f026e09bc302830109b91fd63d7836b10561bea180c26f06ca4e2209bcdf90b9a00e41b784a900f6072c0d58797060204dc7008dff1c42389412e862f0d1e077c401880b1002215c2ee85eb071e382c208840b1c22383404d842307f64c3c1da4137860237e419885cd00720dbc254807b03960d6c75480e910223a546e38fb904ba077c401880b0fc6215c0858109071e057c0d9841508221fd402581370f7e023404887fd266520467cd83310b9a00e403d864b04c6077a325c68f01d20dbc0e588031016202441287e310ae23143e2838f0d72192c40085e3061e20e2180cdf91b92173401c84a90602202c3f18857071e224c40880e91cea3acc12e8df09127387c20a8e2086030d941b381df0c2e094c10083530d8a0c02408c4a906ca0d9c085815f06aa1b14181460586ca4d5a0cac1951e0d0d5e01080b883db2094401410d821a200c30b85930b1e0aac40881ec821b47cc412810c832b224c721808f1b9a065425c8e18832b373470c8f8f097a37442e68039032a185c40192071f42061403d81cb06ca1d941ab825304e6236c6f692c91e8d0a9603d85e30412173401c82c30c2e200c8f9882503e2002c155868f00f608242e680390c2e201c92f880323e6481c406836f06ca0d4403d85e30396094c13786051f7218bc13987ff047e0a940f6460586ca37241aa8fab0e6a18bc3024dd19bf23a2a6e6cdf90b9a00e41b7807b1b9a39d46ff80e91c4e082430b880b0fc6215c085838d11f2057c1e58dd11c2a3a02713ce2718e6303413d8bb69c4f37e473a80e90b9a00e4198807b04a609bc0ef8e931006202c40488250fc6215c462810b071e105474788391b923a5241cc68f05560ab435c86b705860b1c96687370dfe23b441c4df984d22f426e6c07b04e630323facdf91b9a381a187c68f01d2200c4058809104a1f8c42b88c505560ab43e28109071e1ae435b82c3058e0c3c0d9853d0f4605a437f88ed0fe9079e2e6803906de072c0f181e72769385606f8e0691e71d8c13788f299a703b46694dfb8b9a00e40ef4df18b9a00e475784151ba70e3c42c880d03bd37261b281851b871d941aa47d58be21f52669c693090d224e4498ee898cb1d842ea86d29883102c316865a940f01ec0e58365140d2fbe03d81cb06ca0a9419a8c05140f07a40f387ff0f7e18a404582509127390c04788931e0d23ce2ea86370cd123be6e4807a91cb173401c93c717a2376c70682531c42077c205880b10ae0e3a449c89306ca31946398c0d06660cd45db8aef01620a1c50348939d52224c47284b3097a12e45f785cd007223cc7cd826703be201c92f88ee98370cdc5d74bef9bb63a547428e8f120317549b748ef8c5a102c47748f39d164f1c7a348ef9d16196c39a88ef0b3a16b43698fa091cb173401c8dff278e2f446ed88ef1c1a094c71086290b3a16b420581df100e497c912865b26ee3892449c07b06ca212e1868273180520ae42588f28fdf0ab441587fe8fab108c1da404f83960234027800c8d630d941b38c4d189e0cd4571410d83da165c155408f811e0434358479d86ca308419b8c1a8d634e1471e8e2f06ca0d9c15b93030572039c0108dfb0b4e1a2c2d6859f0d36) (ReplayFast.packedGroup 6 0x4946851868121412f267e590850786423a5d1cbc905122e8a533c2e914cd421e3d69086a3f706ec8fd4b9f81ee06ba59cd2970afd2cde59c828905322cda59ccb39050a2e7a911c1c123f5488660a921f975e0bd453248dba40e236a908c79b0f3205fc90947e1a5061f8442651fb8f6a499c42651ef9d5a2ee28c7c0f9094d424e3c387950e21421e417857ea103424c843840d2101424e2058415212545a60308dc2a2cb49e42bf4ba785022e9a46cc42908dd22d645a88d90d11438663d8c1505ea2a1a86acbaf05122e727ffd3c305753a5e07b82ba98372f0460d8bac95c700cc1e7804b1d2e2b8c03c4ff781be00ec05c4ff3884a23227f7c12525293fa603083b88fa7171c3e9430f8d260c3a40ec373103924262d98908912316f4448471f88161c7a6e4c5bb1b913f162e293ca889f00d49b540c1889e0302158c06705613d3e2f68f4e9ba717346e946138b7e184a45ec5bb117931062e28c409f73147c9934fb781924b627d9c149257524ee2e6893a920313044804f35825e3cd2071c03101c53ec63dc88fa91f30dbc47c48db839a236a456c1c9115921363da884c9f5f13249aa499b8ade47ba49dc039071524b6870827321890cde7d7833713360cd449d4337866e0d044964faf932a26a419d892e9f573f1410982211f993e9e27f83fe9f1b1bcc9804f8b8bda17bc3cf4f858ba64d6a7c0c021002603840bd80b69eff05442884f7b838a161a7b6c5a90b4218727adc069076d3d567aa83cd078e459a7aacff5077e3fb27a8c63b08013d3e31985cf0b6d3ce61158086945b17d41dc4a2b80ca06ba22fca2b08be11742288a2c94573ce4524845314553ce623084551ae93cd60f982de9e5f087c7e24f23838603340d74f1f9e6a3c7c79783c91e453c7e79a8f1f1fd60f147f74f359e723cbc79a8f229e733c7c7f44f359e5e0f448b24f239e4645ca797c3cd1e5d3cce2f181ee9e5f0f3c1e191949e470f441e391689e3f3c7c7ff83c11fe53c7e1e583bf1fed3c6e34f82bc9e3315cc06781ae911f229c4474f079e0e1054205914a9e0f44f420691369def14bc82b4ef395ce31cc778c10514f53bbe23c852320a53b8e19a8af49db719e42db4ed98f1e482a76ac0a30a0e0ffa6e9c0391ba53b463c3878f0ed13b3e3db87109d9715bc97e4ec78f5a4c72760c407083a355275cc68f05553ab63d681bd2596138a309c3c125210ef69a283bc87f309b405c43bd9d0a0dc4759856f0ae6180475c8f0b0b7e184c70e83bd1c0a3b047238f9f1ef23ab40e480390d260fe4400884f0716102c314cb3b1e950fe6314862d07f23d2a760c6010c2638747428eb9077a3c2c73891ed059616fc7238f9f1d96394c01c821b1e96102c08346139e16393c7428eb90b7e00dc1c6885123fe3b047598613042e391a760c56d0ae61a1c75bc46f1ecd39f634d86cc9ceb00d4910861696572cac59448eba486042a44bc89711d539ce3d693249cdb0724456922311b5393e7278e6d1e1612f47d24e6d9cda12a473a4e6d9c9e12cc7854e4f9ce612a42cf926f0bb239b42eb8e4e9ce712a41c84e6d9cda3ec425a8f7e9cdb12ec2578f8c9c63487c71844718ada15cc2384e638c1e1ada726c03b01321aaa71ac6c506b138c601a81088fdf06042ac47e783921fbc40080050fcd2b8e8f987d6919f00e48c743bd9c3a3e643c881a70ade38141de8e41272e134471a8e391c6239342df840909560e1c427888b1cda38ac72c88cf04de4c32467c791034e4c4419687631d6d185631c826d07bb026412643bd9c3a3e641ee83bd0dea17042ea84d11cc6085c30a88cf101a076413082551db22b8c73e43bd87ba1bd470e8f990ade4e5c10b83bc989b12ac2048c4c877b00e42e086171016201442b91ff071618541de8e35081239ca1eecec11f32170470e8e050baa15bc76393971e160dbc01c86171006202c42b838b071a12a471a86d10d160f7420484ab1e890f762e081c91ce63d3c1ee88009c0b13247024ec789a23872760c2171f313af616582b8993f175c90b43dd8ade15cc1ef83dd193d1f762e082170fb90fe62b7857307f13ae61e08f0a9d6f05fc1ac4e0b8982382a759c5e30bc23a12758c02102253abe0798112913f107444f4ea782be1cd42ad4e978bc6012c10881ee81c717040714e958b82246a749c5bf0716399e1e58f66877b15c42b985e30bc2399c1de8f1e9cc715c42b985e30bc2398c1de8ef69d1f11c47b34e858ae215cc73883bd1e593a0602f80849ce715c42b985e30bc239cc1de8f329ceb382c7bc4e6d89f2334a72cc69b01e60af2571c76315c5394e2b785731675228e2b6856f0ec2157244fc0570bd60eaa41ec1bd0f5a15ec417d2790dfd013e34787e50b920dbc3e280e90d721adc0d981470d220ab4155852909f60cec091889f114620bc41e87cd2646013c9664e4f8f221e242b6856f0aae15640c2876a9c9315c42b98dfe9c7b325c575851f192938362b6856f1c1938d63b0856d0ade133c2ab4e338bae4a72716c56f0ae6029432184009c4f1a6c15e40c78ada15bc39a855c818b031406387be8e83235c3a04e258ae215bc7014e2185c20c0a70fc3cf07923c2c79683b7076a003c2cd91f69c2b09cc0f74e1181ea129a706c7610aad38162b8856f1c09382e34c926e9c0b03d42504e0386fa4352700c63707f1)))) (q (q (q (ReplayFast.packedGroup 6 0x4ff6066812f00d9498e90293fd24c60e429fed3c127e24ff451693ff94d6096a9fec0cd275a00741818234803b007400c800f03e647c403653ad8bea4eb2819ce2104652bee8198a7a95bb2b7457d53fba4464fa2822c2310bb6074476d5033950e0a245374ab3a08a413c2059032952701ac5164a7595662a4c1448a7492133cd44845329978a4ca29fcc979182a0bd448f42b383aa16dc15992b0a79706649e54a55837606dc0e08a54a7ef2a4c0d98afe94fb0bd453e53d98d364f629fac67d27e24fd2617ccdb185e350a56ecb0d05122b72626d1a722de46d462691ba985b345c1448c2ca7eb17dc11853f38b9e2e9256fcadf16614fc63cd878f0f321e1c7c58ba50b3a19f29f7ccbf06822bda56fc28915bd39ce63c8c771ce62b9a9f6c53d0a5235ba9f5cad90682305a9efcaf7066a31a29e0c5a9278136e63cd878f0f321e1c9ef4d05865e0d52624cdb91a0a0a246244c2f851230ba9f4ccb927cf0a2460853e5812e02540d753e381f60c5c15b4b7d8a662df29f0c0a1035d4f7e2fd81fea7bb05bc05e53db8b6a1292978c19725e14f667d584d8a7af2bb4574844315d54f5620e8cd682470bbc09153d3838e23ea3f0c2f50a661f829e8c2f50fed4f3e17a813aa74f1b0435353a58a62147464a49058a3e051c482527d851a4352416c6dd024a1bfe41686fe82471e8c0914c8f8896114c6474123836604143578122979f112c2298d58831b2f3c0c6810524f920be9d286dd105d49662fa925890fb11241ce887d0afd4ade2f6862090fb21f495b4bc7803a0ee24f9c9f3178d37c60e8822c909308547e848478b4e16b433e47f7824a1b740dd87af06820d743f68847113223b46f8413b820a06ec1a0853b06ba211c42487eb0fee04ea091c1230dbe4e9a9e6c19909e10b6e16e82db025e07ea9e5c1a901c94f2624684f0a78f068408b53c3811204141c09036a78316bc33e53bf83a2075416d53bd8c7a0f7293cd2790df915ee5ff922882cf06cc2bd88b311621fac3f9813b82ce04ea5d2c5ed0c392cf659e828517492b461448ad0a77718cc3324edb8cf63b6a970d03720820f0c7df52cda5c20daa94bc4910a1949a627884ed02620ee25e2c37d06f213b25e1cbc31789473609982e124523eae0ea837d0d4a16da797c03b01092f3e0de8105252e47325dbd26922590526390814909f5136e23b84da8e031c045e74775976e2992380c2170406432a37ec7010eea1bf25d0cf2f1f5527ce5d0828713e5438e87192cca76b0cc43f0539b89e64e6c27653b1813a09328eed0c304e6437a7dbd1bd22de0f048c94fb39f6621e643c8fb6a1d314540d084f4a1c7098c8715071a1d241c2210c10515b104a6064812908411d1e3d1833f03761d1c8ee50e3a1c6095484d4c9d9922110c64e51dd867e0bd41ae4745a3ba1d128fdc2f523f510861ce86e1084143a612a826321d13f4e10b82031fa51be637c91bca75f448c88783c122054eb692c8fe904614eae4108804a0d7088c105821520d5494e78f925304614ea62a692a2a74f20b437d53a58f5a15fa9b7c13305c14cb657b8105194d2ede5698105176d1c6e22e871a973f11749b7483386c21b84419932c90f7065c288442190f61082270c153173e0caa09ec4e102794e8e29a83410fc14dbe0de936ea74326ec333539d8896114c5f0539b825a1292924d03720820f0482c484d8f6a4924426524f8f6215fa8f3c5990d7129ae92791e694c729a4531828914d51c6e304936e80ef1c6c03b521180720e3a643c041242123f664088fd190d4e663cd87990f2a0b8418f81aea71311b491e53778dbe0bbc37f536f8f6222d42bf4ba388ae2e8a9b5d0050d02401a9abc7b52529435686a8bbea683071c9a0535581f606ba3a3c74710894d4e3d8845d25294d461448ba4a697464c1e1916ea67f17ac1d7533d881623a2999c15b02a61292125c0390816092c48d48db91b6246a993c03101c60f2402687c0a64b09cc863532382660b7a902c59d0b3619f259fc0390c2d188e311880293e3006c04048d580722cfa468c8d111aa481c40692051235236e46d880284fb09f44f84dc78bd6371a98fc1990b194b2607d92c8a62306dc1a0835c913b22744224ba781f2129259fc6a3127509e68039183078646820b6c27902d92cde236867c8313071c99f416d967e2cdc5d3416b82d606240b6530d806a246a59fcb37167d4c06220858c82cf06340b352fd80020e2a96cca9919aa0bd468c526782a61b52852ca89000d42563d787ec851b0a34149827f180942262e892668fdb06ec3f6429185220a4c14a8a0e8173026c05c4b479f96425c1e69084851f352466e8d43161a14d43f0427984f20a4c13f828f168d42060ad832e969f420484a90890812429213cc27916e209ec5a7526580d607ea7e1cfc3041a3f324fbd2651f9509f64fb827ca0e3428c12c907093ef09fc14a829313ed4b3684d825920dd20ae1b5882b0dfd4b2e63d87e11971479e80291e71fd94b2618b82bc852328941488cdc851b31ec13d8c1284fb09f450b827b13fd09e6146827918514aee3eb8078a5431a048ba5289a37a1a048df52838f0e1e5438c4bcfa14208348344ba7974e2f3a937c7ad037a15fa933c7150c49499610590689037102c47141ef903607ba931c54f08dd4986214867ca4b310a4929c06b0771) (ReplayFast.packedGroup 6 0x27660ea80fb0da9092e0d8807f24fa02a406f841b051e1e6c06c879901ba06bc12589d89f8b16ac2d8867c93b3374411791f10931092e3cd81b101b21e6406e81af24fa02a406f841b04960a3c03f806f13b139ce9a989a293b30b8c08f8331060647c46dd892513b242544d24b31a4520c0a125c2710496074c36a428f851e4fc2270c7af06d5106e1bc8fc4851f19e433d81b101b2037c06e927d015201fc03e879b0f321e545d2822b1eda168c36a80f9051e3b2c434843909e20eea147c5a323e24292125c79b0f1e1e6413884e111b106c693e824b04de1e3c30a928925e20cb43c3923d279602bc05886330c8e1e6c336879527ea3c640d893f3046a0b8c5988bc509e613c41d9841b1ce6197c9a58d6115fe0a3a9a5cc1524a630bc61a93faa4a71c6c12d4b3184964a2493e863327ea033c9f982311b9a10e49cb8fc503a208d497893cb0162494c18191630cbe07cc76d92b1166212740448100a4a719842e782311b9a494a616cc2d19a94a26125863327ea19ec2148df524fa18cc929865f242e4ffa929c6610bae4ffa8aad1550d02454a61cc289187148969f48c789893312428a50458d360aea7e2c37b27823cd606784389ac34f7c63d4b038f5a1ebc681482b8f5e20aa57ecafd0c9e2c0a624c513092615825a3c0cd00d92cc63c78795092a4e9a53ac78f04d20cac46c47f7a25e1a0489647c3809a00c43e1457780621f040eb449980ce36e2125d27d0aee12649a5824b1b76322c3ca80af2796106c2fa83790462494c0e8806b1b9a4ac4278849b091e1b3c822441b86f247dc1c985a3046201ac6e692b1091e13c2125c25b0f2a49f42bb93cb26962e942d193f114ea10bc20d85b924c64a6c3c3923d093208045a387f7049529d61bc82e3151208b416e8f351b9a4ac407f84f08fef49f41bc80b10f2a35847e287f709e203fc94447f7986a1fdc2288c4914ea36ac5988d028fef35a46748d7b154e35e43fb8b1a8497094c7fe916f237e469c8e080310c5a102c125891b0126201c86f925f04d248948a7534b8aee4d2c6dd8f5519154d2e2bb929b15254a265d293f10b460ecc9585033851e35241a08cdc986b11742298c350512339a7aacf5520660f441e28ff4a06740141e3919e9eab3ff48c983c9237936ee94486870d0a4752528c1c1037206f45284d61846a001c5d24d01a2fe400c1e1919c8aef49f43cd87990aee0ddc9fc80b1015e036c0709345242e0e4c7aa85a3240a08d42148d0109ae03e4958801d060534062bb927d242e481423680a90b3a3fcc05884990f1e1574680815b11b20d541384b3196621fdc6dd4d018ac2157425f85148aef49f42bb8ba51eda4fc4067842901c202a405785a30f361e643ca8d611a02001a6b0c0a9015e1e6c3cc8795044e35841814fc5844e38827aac79b0f32484a2bbc57708da4eb49ff4d0195123cd48f88d0105b935869fe91f105c234069aa92b0990f2bdc63d8341197d2bfe8ad913b079e3f8a46cc63d04a115de46c93fe893349f43c787870f2a321c05793cb015248f42bb8377268a47dc1c98ed10ed6166c2ce92050a920d2c06783ff093210e22bbc78724fa321c91e93cb0f361e3c3cc87950aee3e2c5d28f6d27e2498c768876b06961264549c25b0e3f3d549a58ffc8933168c2cf84990776373400d822d057a388224cc0b109e20ecc958848f093115de3c3927d190e48f405892f10402094c3c78a930cf2033c8198231046a074418181f30aee10e478f837b10d22b7464492b10a2212742498edb0b721c7c57f852f0a66343a38fcffd22de46f48df9193212e3f140714577a4fa321c3c3878f20661dbc1188235060607cc17181d106624f2c97880b1247a2a4c10082530f2a0de42178dcd2562144c27880f5091e39cc2dc857715ba1c7c57f8c2f0a3e14bc6964affa13e47448bf841111a91c7e8b791bb209612e438f4577a76a4fec2bb8adf9a022b7c57f4d01a7d233ec2918d008aef114422e8577163635e4553818d1ac14fee7fe916f079e46f29dad1bb20060f448e75033a4fa321c9e592f101521e1c91e8a93019e40cc21c8f1f06f6501c28b867919124ed43b293fb03aa1a6c76d800722c608c29fdd27d0f1e0cac9dc53b58f1e1e1c3b593b518d940ce8198dcd046140ce1bc80b10f2a13c41d98e730b46176c36492b1093312642ac4e738cf219ec3ca8fab2066074476d849b25612a4e5498f1f04b51c7e7fe916f237a46fc8d380330d021c7a549ca930461321e3c78787190e1da49a287870f1e321c3b49263280e39ca931c5d1174939ce3c3878f190e1dbc198927d24c602c4214846d08821e6c0708231046a0c0c1688f1914d604fc56e8c8927f606e466a85332581321e93e80b1190e4fe4a038e72a7f3174c5d24e73a4fa498c0588c8708da11043c78787015e4d141c9876b0a920cc49fd8e731829321e931846d019e49f43cd878f0f321e1c3ca940505c62a249fc8f35277e501c5d285d10ed602bc05480e12562321c8f880f91d9613642ac540785c608d2a02d263085211b4067927d0f3650142ac93ff174a3db42d18007044e0c0c9fe80af0152038495891f11d9550169318429019e49f43cd878f0f321e1c3ca8549015e02a407093ff174a17442cf85a30ed64ca4643918f09b1059e3d88166a4c71e1c9319403a48e11baa00c5f50769)) (q (ReplayFast.packedGroup 6 0x12c488254078a9e1612a02c6e70e2150060d4843ca7ef1b1476747698f6e1da2011c02307fd4fd635e8ecea79301ec72182091f294ede274806907754ebe37384f2a75317e43cf4a199f16187250ad3a90c49283e8c28a15201127e650789f893eb28644fa49e7853a0a244f353ad8f7616229d3cbb1191a322c6428651274d4ea611685f30c394e3e38f89f38be21872148c29113e52f1e2d58bc68107018404148dd89520e04961916e90ff01141c948438aaa1dc22bdc57b247d210615482708f4b1e0c3c68710877b0ef47cc46898f7616322ddc5f10c41088e02686810b76088c2f083c91081063e1ed86730f4a193c292871d0d122374421887f09fa063c20f4ab5956a2b2c1448aba9aeb475c1e491a29a170de46ba49678f621e9c685494792ce251a889c4bd1f9d43fe9d790ff22120efc8894b5196a20a245b94ddd8b863772158c0f70561340e0c08d02a6471ee49d64bc38c8e2f0a96fc6eb27912c0e3d58b02a5831c9c9d452658de64c8a7f9c5fd24c920ee31d8ff2869b0d3441d52758076037c93a4a2d885228b293ac55301792d2614c82891691364e85c8205210935d62fa85b69aab101c8804d53838e162a4e9c5ed0ba618824e6c50302b927264e689d308f22722224cd751aa6364c2248d54a4c3456c1e5913aa16b17b433e50918b9e19926bacd531b2635d261bc281186d364e6a984510886364a83fc5d726b5310e0d08510914f229c42941078b9a00e40834a5f80724e3a52dc2810532310a4b3c96705020a646234947928e2dba52bca5f14b60a2452b48b58f6222d42be494d929a2dc2835c5c1079201343e050658bea49827e9c093276d084613982109f8741ac7e98fc2970f2d2c5b58289170d3f3e6fd85cd00724b7a2bbc2150aed3f1e07584b324e92b8e84d840b212108461088ae29a07010426192928307004c0c14c278d1a1ae2103c2071fce3f1c1048fce840f081c83f821120c9081e103821d21692e462998b6583724b025a6c5ed14e3173c31049a7850a29c24b3cd03050a309a4a6cb65066a2b2a4a3cb9105122d3249fc93f128e269c1428966928f0a64140896e927f253449f8289128d4fa67ed9077040e42c25d3cba71a294f7e9e089ab1362115c4d953c1a782114422e89b8a78326dc22989d4a76b19e44348f34a75b153c2c547c180621f0430b53a7a306476425891c8984b07546124ec5806e12f47624b1b8d4a2c6a5e1c5c52115295631e867c94a329545284a69978629a28a5d14b19b6339c22e8cd499b7115c2298cda9997147c6ae4a6d9a8e0ba46654a679786299c53650ffa75e0f2c1e290fe94a329449fb539381f212829bfc015004602f29a5c7950bea49a4a004ba7a3ca350a3ccc79b0f322e9a829d053096240e246ac5cd11a93bde0828ef6a29733a466e84511a0544de8a5840f080a44da8a5d14b080644f29a0c0ff09b113ee38e81470a5213ea458c78f02a64e9c197487581be48f220cc41910ea22c299fd30f0ab931260aa8c4895bb17ac56e5331893613c28b2c4910ac13b1e3d691651d8d4a363cd87990c7a09449a5809d035d4a262a48768a5033bcc81341f180ae07c241bc53b2501053641b814ca4a700ec05b51dda42e29aa168c23505a208c26eac39b0d6133fe6ea8cfd050e310a37cd1210df24702625c6330cc13116117805f149130ae32f85b6984b4e9c01544998f361e6424c928d03fd20be3d6882e983f378c1f74b1b81fe129236fc6df05d220aa525c057267d292601d8080944b0ecc0364a19a6fe0a741458c04942b0f0c8d14a1184e639b2507cc1f163506c60d88a0f05160a1c63d4a0f8362304c14e8c04836306c44fac9f514160a2450149f9941e27e451249fb943228444fd49fd942a27f250cca4905160a1c67f4a1594320a7450a4a49984a0a7462249fd93fa2922508ca11051228fa50ccd03050e311a4fcc28913f1280650c8a011a120a1c6254a01940230aa50cca19149528561458c2693fb27f41448a149433280450c50e9a2de46fc20591a6983f0a741458c1ea14b03d42695033802a008c05b43478e7e0d1a739d09723ba437c8d3904b1cda4702710c00f272530c66f182bc963730c41438cdc88371e3c3ca90e886930f041a442b3a22244b41e0910484971d8492341b195f60acc0e3824b036249f420d8e21044a4d0458d4e218c664d047104b1b9f8a4f0403f80a901b247c48194add80ae079a159d27d01620aca20dc1b104964fcc03e830321490ace60a81b124a6092c9f9863300fa01bc93e879b0f1e1e643c3879521c22b7432f825b1ce64cc458d8d612512047c16e82df0bf6037c20d82b2a66301f48524e738606089458d8d6100fe01bc05480dd01be036420d9033023e39cc8f850338f361e643ca82e113b206ba58dc34b26612b7692990e1182a321c63d8add244a2c6c8fd4adda0662b72998c78f0152037c30a841b2662276419447458a6a1d12929c24b182a4894323866d037a494a9d3c79b0f3203dc9aa526782ae499a9a9c2dd044a0b829a5c0a111b12c6e2288d7b19d24e8c58d5289960642546818ce908a24a52710d3f10cfa17dc117428f807200d481b424b8362037c20d927d015201f4147824b03422764710879505ba42966dc822e9c4306c493e80a901be106c12589d903421e541128e209ce742544cf8e731349) (ReplayFast.packedGroup 6 0x3cc2f886a70b6d18c600a8027022915569e089b088d717bc37585b688cf35643578d568717363c3578d9084c33e0c1c884b11e25000e001838b04c23c221c5c67f07961044a098e44852b15ac2b382948007098400143878ad615a42b28d891b0a1eec2c242618116485a0eec4bb1c3505de31b85b6826f4cac44a85551c89000e09b8f091f3a3e8c2de846700063d240bb840f01360e1c1c584bd0b7a000c7a4809b070e18dc7c8938d03ba3c9471f8041030202dc06a82608717094c1c58a5f1c950e2e31b8253271a297c71f43878b7a15ac2b284b1244e4cac0168039006e22347258dfd11060604343846b016d05de7d180031e9218dc1c580390b7a15ac2b2868708ca220c428838702ee12c49c68e3e87173e8c2de856b0aca0e2a001c5bd0ad61594201800307170e2c31888508007100c2b585670aca000c1f5886b0c631a1c441846488cf022c23384030c61119e0458fa30ad6159422086670fa2119c06a86650c6e02ec2b385650aa64b046b747d18b7a15ac2b3888111064824428838b00060fac318c6650c6e3d221f8c56b0ace024c31883f088d7035423544698b4a199209bc08b07960f44784935b1bd1022e7d1808b0bae04dc7ce85d31f2e16e41e887d108d220e47bb84a9097e3d247c88407110b50dc4528e2290734bbc6f4446980861a341c984a908d239123e8c3d1078a16e496184a91c8a20e43468469a65611a444a888b099a203446f87d11c3520e62cd859d10d24b0c7bb848b1bd24e2c795446988d23e423e8c0351b8111a620984688aab203441c413781163e8c2aa85b90b3a1f4433f80431c8a085c13181370ad61594232846b0826101c06a8f911e92026c434938d016e152c7bb85470302368c25a8e1a8fa3175c7ce45558116174c7cb43e98a8e3dea130c56b0aca1a1c10b826108d604de44281d88117022c78440d78ad6159c2b2868708ca22044439209119a0fa42ca87dc81173e8c045813701ad15362078fac86af15ac2b284110cfe119206bc0d7081e3e420bbc93b070e12dc72540d782ee035c7224137826e391214ac85f10ba21b442783eb00060e2a09bc08b0c023e8c0bb81370bb507761378edd271a3b9209bc1dd04a6035c20185b90072489c2cf859d14be12f409b8f2483bb199c06b8403007215ac2b2829501aa1a1c10b846b111220340ee42958b7200e4913859f052a3d0c05d83570a9a155425242958b3a4e34434899b0175035e343941281173e8c0bb859d01163e5c2e78f1d109e1f4490480d71bee373c2089437007223a46ef938d1bc9035e42888830b7215ac2b28033244e0a5420880d708cd3c96707938d1c2d3c762dc8f1d0066238c91392371f513c766fb8dcf007248da3e8c85511521f446fb8def082212dc71147d18fa2214e25b8f908fa316e43e8841101ae214a3e8c5b90066489c14ad2931f52035ca15408b9f4605dc04584110b3e16e42b585691e76011c0309271070e213c42a885d2412222c45483a9286e4cac7118f251e3a3cc43e88294a4e3022c208859f096249c44279209052a50dc09b5271882224ec7224f3ba4e24c2414a4137895212dc7c88f77026e3d223e8c4c3026d0a5604584110ad6159414a8dfd0fa22144441868508c9388e2b38565287d0a5604584110d0a504a045c5b9252600e49138fa9285624eca09884f10b24824406885d1f2e173c7c38f3b0116388c14a88ac8117168c2d0856b0ace00f407a802b01160fac04d8f569e7715ac2b4804700c20ea479d4fa9881e3ea2913c4b1244d4a4e9498e50a4e30354a1d84b7096249c4208942b1c8949c606a85b90ad615949388fa928520e2a7d4c4031f5150ee06a85b910a6103c208840324e23ea4913c38d244e4caa7d4c59d2876173c7d48f53271a3e0aa1dcfad1eae4e347c3532b8ace15a43468480a4e300e493892938b9e3952429c56b0aca119c4298386a4e300e4728417782ee3bae7848e6387963e5a6e0ce6303b9223e06e8f1888d3159c2b4868d095a11a4447848088d3159c2b28739095a14fa0bcc09b005505de78485cf0b4616842cf85b90b36158c1e683bf287250f46f48f2b1b8239148b48061007223a47bb93b702f20e3c3e884a9096e386c9388f91007a03d4281802b01a206bc0bb929282f3166c9db80611b82168c2d085670ac61594427885924122034a1b84691e923bac21881791c3600f407a802b01460fd40d78d6f038e02020bccdc10b4616842b188ad04a600ec04d8179265523a62b3856909621a34a1d88e8a87f1ce429f543d8b9e3e72a1dd227090150e62088f9c812b025404d920aa86f15ac2b3862d07d150d61008084874f15ac2b483a6a867489ca18c5670ad203ac24148a5a4122292a17c0f5005550b602683a8a85715ac2b2893b2853214c2334885910a201aa09c56b0aca504a155c6930555058e2e68162a5cb108ca0f44e5a49e4b9427254278f6215f2426c1c11099509635e86c31db5508e1b386e90f3d23ce05288f2a84313a478c541f80d6507a1abc01306ad478e8f181fea83f17f41dc541d8dde13caa0dc69f05714d7e6469419190941262e5935ea07b417c81e8409209150663578c14a82f1a8434e879ea82b175c8fb541392761194429c88510a5504634b86950f3d503e113861ea81b11b457a540b8dca1b8c2db4c2b8cba30aaa04d1292262))) (q (q (ReplayFast.packedGroup 6 0x3532513c441005a0ecc22a8785147e289c2b58a3919da36041448c3a947315ac7d183b30f761ee45138a390d5f365c3578d949473289c1d987b90f763e8c2b58a3919ee0a2461f4a9d880e104477d4a398ad61abc67a8289187928de51c86af146d290e68e8d8108a6353251fc543261e28ee0cc8586944f1104045802d08aa1e145e28a3107661eec5134a318b4e16ac1d889ae944f187479844558766022c2b5856908aa289c3c387bb0f7236246d98daf1ad6116c3278b251481289e1d98441247a15a44fd49e59aae35e477d48e98ad2290c54e8d6c88ab0ecc016808b1f4615ac2b484411556115435788e90b0a16342a2819b1b16077490548e99f4611543578aab076600b4045856b0ad21ee46c58d6d11d210ec0eec1dd1071115622083b3005a15ac2b484551afa150c2c381c71b0e28c422d8d4e88ab0ecc016808b0ad2110451d85431a2616147bd858725f6071c9b68455144e35a42308d1088ab15a44f2845508b634e24f2c569148628fc4f2864f0a7a3eb251dc02d07662aac220808b0ad2356c55787b91b32366c22d864f14762c9621d936d1f392abe2b48cf90322062c3bb8585254a145c2a28b251b362abc1a082f525992aae37a83b3005a3e8c2b484410f0e161491e85450a8636146d188e98dea1abc4748a9d88b636c20eec4a9073201140ee8f9109fe291e70d84b51eed24660aa802a90733c2425884b71eee13fc7c843f580223ac21d9c08b0ad615941d98d2307ea265c9ad8f2b078e37a21fac3f5000624621fac5650ad60ecc691808b07723fa441c43b3805a022c2b2844107660df452f849707ea26c476d89af076216dc1f9920b019e288e5118d4308b634524d7cedb086e10f41f981a9283a16da1fac3b3005a297c245808b07ea0e444cbcf09077e3caa1fac3b3005a297c24b848b06fa022c2b283b1132e0fcc1c885b707ea26da4cbca5f076600b4245808b07223cc42208a5f0766139c0458f09079a37a449a920b019e15944fe49358f0e4adc5d2822b0e290ece1d98a5e923317c47cb4839801e47dc250cf09079a37a2235c1a103523b6428a43b3805a11041fb83b30f2a1e3c217930509e10ece22083f707620de4016808b0aca11ac0d4920b076614143958015136226dc8fb84d307eb27141c08f088767000c7cb844107ee11ac275856303561e7c01681a924160fd41f9812d07660ec41bc92290116159436f802b10722a746648d150c3a350c90d870f19b635149b682e7094120e6045856303561e7c90b86df0116158c2b2883924361c3c330845f229618c40578ccd154a194c1738ed29073022c30e46df8aca1552318d4391e1111ae22083f707620de4016808b0aca13c43c686eb091a482c1f985b713623cc422083f70762022c27886eb24e600b41fa83f30f1a1234373879706f248a40018fa30aca11ac00a89b713ae264c8fb845512321b7c0a8850709a627143188dfc8dbf07542b1818b0aca06bc19781c3132e24d44d183350dbd12360d184310a2900b62b2802d1add0fde27784ed03521e5421e438b974a3e5a016c02d04c315a42b38da91aca114c69a402d948e1234001808b1f46110401684a9135e0dac1c583b10c3a09821b5c6890dce4f32016ca47088212347d1877b0ad6159c0c587771a4213c40cc85870d12145c41c8551005a33c45908aab1b1e36446c68d5105ea0d0432792c706d500b66908441091a13c40cc858d0f0e1a240d48bc509da291c001808b1f460ec4905861d1f064cac901885526da3ed443485b107ee19ac016921700063cdc91b8f129073159c6cf8d5d08a620e2690c4410f0a3c72011c0230b6d291e22085670f72291a689c7b9280d28ce519829d1b1926be2b58567135e06640cd81c509e64ebc3ca843d1afe33c46c78aab1642041437f49af8d1216343c287870f7213cca008ee48943193c769448d8942385c76e837d0006022c2b585670ad2110479287870f761ee45148f371a6a34844d78d3d1a82344c246843b087a193c1d8861d0b6e18dc7da4f37811615ac2b384411e6218742f8843d1aa2114c6c64f3180063e5a792ce1708823c762b38a47a47a28a2250c56708823e8c70b8edd094228a65148d3d1e3a344a514cf25148e114c5144f2588aa11846b844a18ac648f40e387870f161eec3dc858701f23b942af84a1094a10ec21e85ad09d247ac0d74ee58ad6159c1c58d7e9dbb15ac2b38edd1dca348468980cf1e3b116c5104ee58ad6159c22984611aa2033c5144edd8ad6159c6c68d3d1ae2033c22a8a469c970e447844e178aca35be2b388cc948b033c52284551add37f66fe8f05097a385a6fec4b11bf9098625482609c1f06a427a4dfd896a38226fbc43708721e3c97a4ddf8a1a143c3c792f89b9f056c9594dc18916152462b4db59362246422a89b69b4728ec22d8d989b0b35ac6b686af1ab50e2e2b58567071535e62038f169aaf103c2588403097a3d347078d031e85106e20d84368e571cac39785b6987330e46bc477f8b9612b439e8c268dff0bd43bf818b03261ddc37f4d3f9e6e0efc7894d37819e10f2696c5c9244d297e2b4899b8aca359c69b84531b5523a652186af1481233669d88a59ade114c6da4889974a18742f8843c910f028c1ff48818f2a10bc27a48399a5a35043578d3e8fa30f346f946318c6211ac335811509ea) (ReplayFast.packedGroup 6 0x161a0cdc4410b0e15a42b292df1959064e01680030b5a15940c985430996325c0018757198218c20c9c02d00061d5c0c9819b03b90cde21b848d241507762b485651b5636b42cf85ad1ace198441b419b805a000c3ab87bb0d9d064e01680030eae1a642cf85a70f0e1e0c3c284410326123490581772452066c3dd854726da187477581231a1e0d5c6984123800605dc7758f9d02461044784419b800605dc3ab85b50b6616b42d3878b0f0e1e0c2b185650d9e241c90c8eeb1a86351441b8d148327383c21e402d80061104016819b122a10cc0c986990d2a077419b846b09e10cde001859f0ace158c2b28d9d1a76132c35f84671dd618041c541dd8006064c34c89150ac61104233842f07ed064e0c98497033615946444193888224542a6841b0866066c01680030ac6064c3bb85650dfe074c0ea89c50916132c2a4854b25e607744c98db51362033c250920b00de141c282832f1246268c19b82e70fd9106e1be837b06f2106a37fcedb146226bc39585b707e6482c0d689170f3d15362198915033600b400185670ac6159422089d11b3a273c26084cb07ee0ec469d8eeb092e3b6c2db854d0f1a1e5c3738a188a9b13c40d481ab241618fc3cf44338336159c2b284331199125e00185d9092d10ce48a819b005a000c2b284410866377c6fb837d0d32122c27383b1138a34bc2a689132415153600186791a16153424bc5d11dd510ce48a819b005a000c2b18565092e068c0d6843308625044489878d0dde144424589c510d6357a24bc3f3122a066c00185650882125c37f878d0f1e1a5c2aa837b000615942db808b0bb2174441c893a8dff158c00189151102110424b83f306f6066c016856512da25a42db85d90dfe1b7c6af4969833600b42b280150b4625a24b6c563000624544408441092e066c01685650baa022c00a8969938a47dc37f48818d3214440d081a51102504237fc9150336000c2b18565091614440d081a5110250443cf86e709aa040c37f85d50ba21b7c49dceeb1a291bfe48a8441092e0fcc1bd819b0aca16dc4d889d71dd6180449186ff1345245652f819ba56a066c48a854304c124560cd802d0ad2356c6cc84531a55066e0cd80d5256a159c48a8543145124560cd802d19fd066e95a80030ace11040cd84c10996150c914923d141a277c5098a2105ce3bac2508f391d91066e01680030ace158c220858d247a06640cd819d147a24542ec85d11dd6287a1abc3571f3924466728d6d279e2a8a474c6cf000520de3278f9c836b056c399832a805b00b40da85690aca32b20dac02d0ace15a42208585254a48f46558517005a000c354877b03221ddc2b4854511d220dc5298a8f13ba0d0497b81b4906f00b4001877b0322062c3bb856915e21aa441b834118e91f461a0883681af17c49c5402d81ae159c2b287d11a76035c01687d10ace159452247d1805a066c980443592221f4478940d7805a066c220858d01ad048e68d8cc515322c140918d1881af00b40d68563000610d4a0880cf0aca11044898917086e0dec6da80d7135d21ae1bd8003088221ac4d7493580063e442078f090bb2478248bc78d09ce1232489c0cf035a06a42b184410f3e244c1bc83b1086215946da872b08aa117c68a491389ea142421b4435805a06a43ca843509e524461e583d11bb121ae04585d90dbf1b7c43548398ac61b7c41c879f0a0a21ae78784111f5920e66df84111b8920de29d92f7106d1b7e20784131e2d15362ec8399002a16da24bc67b076210f2230cd3f07960f1477a402d805a3c920bbc5d90721022e1bd85d502ed00b625480030ac61594220808b241610f41bd83f30762035c1c8802d08c23e7423385b724e6074424b8e7b1cc21534139896c8a9b161427f836b16a5125e2b28441070226c491e8969133e0a1c4884467a8221a6424b44618116035c016841108c100b6220843d0762482c1f9837b0006158c2b28467005a16dc51784978d2a06ac278446786f61a6427f85b70b0a26da230c4a91c95035e00185d91e12000c2ea8f9d0ba210447318d170cfe3e5a045c0030aca11040ee808b0bb217542e880d709fe10bc2c289971a8634541ab854d1e2d0d5e208867f1e25022e001844103ba1a643ca8bc50cf219ec04585b681af000c2ec85d108aa035c7848e6306ae50dc7a98e370cfe504a1abd209109e21ac44183571276394206bc455000617442ea85d91eae3c5c7da8e550796035a22ac0030baa17641d9ca9d1eae100c78b41dd8f2a0fdc278842f08d5022e22086df247a4a94819402d8aca11044db89b9135648f42308912800711047d1808b000600b41d98455144e16142c685450a8606640cd8467122e07741c8920b08723e5c3ca867b0cf2312c1bc84f1107224d424b84a1135616da48bc46707661104513858d033a066c0cc802d0b0a150c91e84550116158c4f28915922e24545188a2f0f2a3b6c24b84f0945f1cac3cf920b0dd60fcc2db49e587661104513802d0b0a150c67f4467876600b42208a270b0a150c91e856b145e0ecc2208a270b1a067401685850a861514952923d08aa022c7d1856b0ac6119c373933705c60dac280879f18960e4441c856b15423564671813b162120e67d1808b005a0ecc2208a270b0a20e44f24467946e119c22d86ae907313fc41c929d148d28be6c08a2f08b6)) (q (ReplayFast.packedGroup 6 0x1ec1018e2e8837095c78a8365278a3be4316837307ee094c03d8df9011e3b5c71780c31d3a080c2e381d910062034412841b086a10342038f0d1dfa06047268dd70062340c7818693086510d603d820307ee094c12b8f150b8e0764403925f06ca1f4c32d82890e6a1cfc786818115fa0cec668441b80f60fdc71782031bf23b5c12982571e2a171c0ec880724be0d949e28ef90c5a106c3ce865a883701ec1fb8e2f040637e476b808f1d3a094c12b8f150b8e076440191f3101a030c1b293c51df20dcc20684071e1a3bf40c08e4d1bae012c01881eb1a063c0c076830f17de2b621fbcbd104ae3c5473c83f304b22e7212bc3f708364a1c73c83f304ae2e7220dc41b04da0fca219c0ed140e0aaa20dc3f71e7a0d940478e9d061a300a1fbced704de3b5c1b29381018509ae1359286833739e403d83f30406066a1f9c07b04e639e21d9d05b230612cc8e441298cee04a21d8cc2b0ed50e2e317865a870f2c4c6b185351abd0d5e22b942684c3468c258919a83df001c8989129096212d4882929d204d077607584b50d1a121a0cdc19b0b22163c0f782408337246c0c988030b2a481c12040e38b82087407192d51021064e311891a832305440e28547030d048e36386bf0b6d022e0dc925a805b17c41da40038246000c220802d0116064421b85d90b0e16140cb87bb07e61a6426286ca832300b400181230116150c0bb408b800600b49c381dc805b1104091802d00061aa43bd856b0ace06440c587770ad2022c6c18cf103ba09846c881930d12363c0cd802d000615ac2b38d511cfe0d5c1d9419b8a2e33c435482d5098248a4590819b07150d5e0168b3a84c300b4001856b0ace1d846a88b3b0765064e0e28b210a2e0d040c941dd8ad600b42b38441024633c42c381c71465022e2208123005a000c354877b0ad606440c58777086e022c2ea8261070e065c1ab83f30dbe0774245843286af048c01680030d521dec2b5819103161ddc1ab438784c2000c0458441024610dc01686a90ef615ac0c8818b0eee161c1abc5430866167401688c908a90986220802d0ad6048c1f48261160d022e220812307d2098401680030ef615ac0c8818b0eee15a404585a707622c1c2208123086e00b400186a90ef615ac0c8818b0eee07742458d1d1a52335c3e88a9a83bb11040918437005a000c354877b0ad606440c587770ad233bc6c58aa906821f446be8543070e0bd41fb8d868117110409183e9086e00b4001877b0ad606440c587770ad2022c34b869906ae33bc58f841b0a86077220dcd8b1afa1aa421a435780061a5434c86970b5a00b427881a111921452045c441024610dc01680030d521dec2b5819103161ddc2b48357038a0ec404589bf138224c449089a109161f444de408b888215a43bb818b032215ac3bd8003005a048c1d8837d06ae065c21b872b0b6e106c2a1848b01161b7c6a744378f7215142c2441b888215a43bb818b032215ac3bd8003005a048c1d88357033a1aa42b186cb0f76161427f841b08660ecc319879f0dce35f46778d8b086b1f44554443399c6356455087d11a99106e09181c5038e00b42b589e31622116c59143b186ae07140cb86a907620fcc2a186cb06d635f46778d8b15521f4458f43f38a221e0c2c243b18a8a045a1abc58d0b0e1a243ab85430d9505660ac891882f300ec0bc41238aca15ac0168d2304c2048c90b42e98b5a1b4a130c02d09423bac8b4899681171cac045851283271fe43a14123800617442ec859b005a15ac2b28d2308c23fa421a402d805a125c00185d10baa176409185651a860d5c68a402d805a1e141748bc50882048c13081930f0e159451885550b6e0fcc90580cf08be288a174c5691336048e130802d0f7215a409182e9076235a46728d6d0836150c2a38d5b12222c5220dc0030d521dec0c587770ad211047bd8aa3162a0bd41a083f78d0a1d0427043b184c200b43dc8783000611041d8854325f6161c1f981971982144426286de876300b43dc87bb11d10ba60918261005a1ee43dd8193000615a42208daf1b6635ac22d864f1482071c2c3854316a63e72091c261005a1ee43dd81930f0a000c2208a3f0d9639fc24b81231a8e346441b8d4a8247000c0c9802d0f721eec22082610f0a28fc36584971cfe05dc354877b0322062c3bb82e902463dec36f83b08247125c00185d11cfe1aa43bd819103161ddc28b85470762115427f9229024634cc66c838b16110ec65828cd51a362a643e88d0e87170d041fb42e98006064c01687b90f7611041308785147e1b2c24b80030ba239fc0bb92d908aa1b7c27f85472452048c66382e919b109862b3856504c234ec13085670aca229219bc5d10c3909861308567066e34f401687b907161bd40c987850006110424b86cb0836265c77583b10c39106e26284cb147613c219bc0030836174419b441b8006064c01687b907161bd4366438b805a385c3dd8c1485df071c2c3419b83360bd41748a8a83372a441778cc28327064c0cd838a87ef1d0c46b84e0871715a42b38caa866f1a1c7cb419b805a064c00186990f0e1e1422084f10352482c2d688688327000c34c802d0f0e1e0c2208337032614440cb81a1033624d41c5802d0f06000c34c81930a2206843c285690aca13c46b3438b805a11043c180030d32064c0eec511032e) (ReplayFast.packedGroup 6 0xffa04fc09f084e0fea174c5a70b3e1872135c03d00be08a40424267899a21fa12ec64b084647dc007801127660ee212ac4230771090e8b084bd2279053629e88ff0486191c3f8814d04e1090e0a2833b02d108462ce82e883d346f4115912083c7087499341cb839627bc14e8b7483970a6414d8a1a82c310242069182824306743c5807b02423ba40e58f9b04aa390c2e38df91d1609740f18f8f02c216247ca93c904e61a044688c470cb214c432b416182c24a6c04641e382423ba40c282428397390c0908ee906ca072c3b1826f06a5072e0e58c0902423ba413586048397048477481cb06023e3a0e5cfa10b960484774826b1d1601ec0e583650f1606741b385170b12099c1868211177a2eb44aa8bab0a3608f40f481e317760764985880325a63aa2108c12104223ba2186c267033a1e2c28b858902c202342eb8793034a304428d8c0f0fd2144a133c12104de3ba212ac3650c5e18b474593c51e8d090e1b281211dd20d543b28fa10ece3e6c2e1835104a61cd40b0808d00f637e47458e430c5e080c13988d10cae1a0494d8f9482430584046819d034a0cc40908e190486099c12a8165270e3e3a133d387030d09561b28ad915ce0a246b04243824238641b283671f42390c01a85cb048623bc4018809101a23141338f9b0e763774635899118be305c7ba93851d5203a4347830d04a9099e0908e191f42390c01a85cb048623bc40587e302c202341b2928504ce1cf47c784bf1eea48b41a0833b18c1099e6ed8e8b0fb601ea121ce43024238647d0833102c202343c9878b0e6a1db43b585d70722090c25f8f748243390c0b0808d09a2058404683310f261e2c0ce8fa102423dd426382670b123e3c3b6873d195232ec2958c9a84cf058404681211eea131c2464255940e3a2a090cfa106ca0d9c9818ea906620584046807b03561e4c3c5879708ee13c412a8f8f1c6613347cd876b0e76099c6358c7f195232c45e0833508f2048457c8cb7278a224a12ac5cb0662145c39e877f0eda31fc62f8c1711ce31ac0f1880d06660762121c68d096a172c01a86b926ba23ba090cee91d160c340b0808d06ee01ec3c983650f1638cc2668f9b072204842e3862f270e166c2d185d307623e847ca93c90d1e1cec2f1899d0fcd084613582551d1507de2e7866082c307dc75481611f3601ec1b284a10c2a3a2c108884b1dd108461b2826f270107de1bf808e82c30d941b382111f4205849be8ea882c3390c0b09207100607dc74585c5007209740ef41619c8607dc74585c506fe00e412e80c303be202441f816102be05fc0c08ee91f1e0c341a3416183ee3a2c12e85c50072077c403925f06fe030c02082111f42191c121838b188210547a38f8f013605849c8424384ba1cd424b8ee9061a1cfc18782431f1e3dd47a384ff1f5d07de1bf8df91dd213842618365278a3d1c5e88e430186094c0fb831a89c300e472144c386ca4f147a3840b0c5a08447d085c500f607841548bd11c8616942ce825311de201c101925f0fa648d43428f950c3a18847b1870d1c9a08b224bc36506a9084610884a9097a386425b8f8f09623dd4246c0f526e108461b282111d164f147a3840b17a2094c6e98e428423171403d81ab0f2e128424b84f1091a104420584151ec63d1c7c780410136060405b80d501be379c025820b1d9a08441e18f950faa3ca2250c37f0185125e07a848d081610547a38f8f09fe130c9c685ad09491236721825d1ba511ae2b892da88cf167c330443b89ba3e9c26c434d869a0cac39686d28313026c0c4843a88c300f4a17445f86120b7a22ac57d25c613f2225c249013a4f8221bcc912832326a21acc1505ea29fa155c0ed055507b607681ed055510ce2e081d88837186430d85b687d316c42d18668846f08dc5b48c21050a33a211bcb49186e2dfa0f5c5ab0b4618720e2c6511ae1052e05883e91ef615440e2858d0f0a02b40f58bc50f161e1c344856d029604cc11b85b10b6a21a49cd843b060645a46e8816c87ef299c534414b978a13c42798061029603640d7423781b2029c0b890eb046d052e07e93db02950fce5e284f1035e03d499a435b993231bc1448c0884c3441489484b3204d095e130916683d702b40e2858d0f161e1c3d08f7b0aa2145c1f486890aa601bc2b692ef01620364053818502e2199c9c990eb035e07ac08f8d371e5e0d6c1f991f104ae08ac3678a89224207bc64e93a684af199c6dd83f70866106c12b4433953e33745368d49067e1fb220dcfb724c2110c1328a430d5e365c6ca8cf30e8e2ab21fbcbf317ba2fac5f3844311b90fce0e985ab0b4618746dd907112bd0d6e3338f6d06b636ec4ed89c912c219548e443b78b62168c330435b9b763262162c5a50b3a187212bc2571f6e0b149308d7b067e33a2162cfb724c22f3c225833f19c5095e5f08be708963eda0f5c3b7077610ec2d283fe83370d9c095935501231ba416e408d80f610d42198dd70416012c0478e9d04ae3c5420d8e790c5e0fcc1fb82531b7e0d941ad8e2f018609c42e388d1006205fc0cd891b03260d54048808d100617a42f28735240e47cc32b823f03d61a0c18882c50f022b6460281b70f9910d620d83f304ae3c547888681182510ce2198437045610d221bc41b011e3a741f9807b06ce3aec1618c00886b106c1f98b428867))))) (q (q (q (q (ReplayFast.packedGroup 6 0x436c136824e83e30df41bb917908fa03b4349908503920dec8b6837922ce25ec1b681f1051e077c401888b19a612141cf83a10cb220020f8c37704d646140a8897b0b6600a42d08017099e1d1c4ad9105117207c2135c37d06ee45e423e908506f645b41bc916712f605841b685cb0d6240dc3a391050586076410d8d9304d64602161c37d06ee45e434981611006202441288c505562244161918104d642e23a3c37706f2459c0b0801f002e0204042822b23020f1406f916e88fb0ddc1b6897b06f2459c1bd916d06fa45e484290ed08fa4614358815106ee00a481b80170302044a358c68d0b96072401a88ad01d6200c406888b090a121c1cf83a10ffe19661f387be88fb0ddc0a88747210a0a3c4bd85b3005216841bc837b06fa0aec15e86b11b9e1dfc73e837d06f6373c185837722f245b41bc916706da255c4c3898308fa0e7c3c091830cb209bc89d465986ee0dec8b686590b8246043868257220919660e4881d0cb11e060e485c70c5a41e40ef477f86ee42140e4837d22f20dec8b6837922ce05444bd836d0ec2460c2e3862d130e260c0ef847d073e41e23a3c0290e87133c9b8415182c2007c00b81510101196613690da82a325ec0b0837706f20544842908f077e037c84b41518cb225ec0148377002e0dec1be874322da45e427c87470efe13540898151016225723bfc37b06fa270c3c092ff02a214344e581970f0616243bf474786fa0ddc8bc8029002e12a42578119206d1d0e0b08017003e0214100837906fa173401c891b1016215c3a1838f0956466c1df80df23691d0e0b0837b0812103c06f91a68cb325ec0b0837706f245fc8ce83bf237616a606f890a89c3138488242fb8e8e1d0a132c7a7120907c612b913a82c305844d6837703e20de432c41f182c20ddc1bc81f114d626b20f8c37703e2421417d85a9220a1c344bc918512f6172c4c68293051209922d4c5a906ee07c47f690370272247a2d4c1f106ee095c89d8029002e1fea17dc37703e23fb417d821521090bee4a4816192f226340b0825306f20ddc17d8a6b1eda16842d4862103e20a2440d8279179209bc89d8369220a1c3413285cb2309206e0b082530b4216a41bc837705f629ac310820103e23fb41bd916d0c9a09948828257227609a45e490db0062236a132c20106f20ddc53581f11fda459c0268227179242e401885eb032505861bc837705f616840f8837b22da00942d780170cca09e40b08d01017a061489d897904ca2584144894e85f725ac4da828912f107c64bc81f112d60a244da425786d225e20f8c83906f20ddc2d085af1792206c17d87f904ae0f0c7e881f123e6200c0b1825304c6199413c425785f61fe44248257045a2502424c37906ee19667b68a6a84af0ddc1bc8bc905f60df48cd87f9103629ac38691a30d1a095a17dc37706f229ac2d085a905f6089c31046178c5a102c32c42fb86ee0de45e485cd103620e453588490786085488886171eda20244b2883505f521261bd8ff91fb60ddc1bc8bc90426173440d883914d616a430b880912ca20d417d8df504f2102c4be42fb8dea0bec144898c9073007c2d482c103fe0de41bb85b3058200a415d8bc910723f642e6881b109120e61be83790786466c2d982c100520aec877869300660854425883904af17341bc837714d60df430b8f6d10121bd438688c504ad212e16091e884af095c35b91a290930df480080ed0d260dec7fc83791fea07242d7836d0ff23f4430b805710061efc4128093055a3f5418582a890730de441c83c321de444416190bc90733f647ed82c31fa120de26c876509a9206e01980391f9520462e2881a8ff327dc10188488fdb173448d47e98b923b323f3c02926e11f6e3c687830e2907c62f581f08fab0ddc1be87d3a0a2461482e84b323951f46389878d0ed51f3628d8fb28f3b102c8d4478186f60df462b477f8efe14ec29a89c68eff24cc29689368ef71b9c5e2415182a24bfa37dce2717fe03ec08b44e38dba0bd427188970df51d1e1a08ae48e874dec57247418a762c6239fc2f705e62a5a39ec75b0e9e1e7a37fd33f0ac11b86a0b84a48dbf17e4379938a8d9745bc8e084bd20951b1e5a88b968d7f146c299852b164d1abe2fc86e727150f56433838107a91a163428b548d4701847974689838e1a2234ac94b127a0a244a241cb83962e62342cb5d05122d0a334c6330c6a1e7a32dc59b1d31158e2e6856285371bcc8e64297853631ec14b8a0a8537196c501829b16a9196e14c89e68ca34cb4543464b8b3a2d0209ec6e1024a04f4957463181fe48a2311c40b2229181662d8a8705ce31ea2f4d229273d16562478591825a0e2a2c7c6990949163635e86c30b6d158e01c856288b332e422c8a0a8aab155434392a08ac71a8c1c64555a2e61a148c64297852e2d722a9ca3522a90c1637386f306090966320832a84830964139862f1e660024120455194b6308c1428cfc8a9b15842ae854b89fe13622a3d31b0ac11416624855c850723dc28282830502285a282c9ff052e30a2270d121082244ba261d2572161128689184032235125e04c8270891b18e41368662888f173446743d78ec23302110c221042642821d6c28518090e2e37384f0831f111c0c7435388ba0f5c92743478de64dba18dc247061f1cc4197430d98b20eb2180c63f0a0a) (ReplayFast.packedGroup 6 0x2c4a27ec5ad0b3e19921edc3db080b394c7a543db9ca615b42b98405081211bc1ed8c9f1e01105e025804d1d09104e0078e2887b70f6c209840d1e810f6e7ac84051ee1051e0a383db082e21cc43b889b083e1de427e49098a8a354a483c5311099241607584b309091bae375812d09dd23fe9d28c970a4a32ca47dc015069e24aa47bc6e70e2922761a3830290f30744118870d045914a6294889c810b21e404248f58ba21b4a477c069145523a60ad87332676128c19548e7814a190c12640b381a600aa055c0b3015619aa46ec48b261e15249e3489d828e480444e931088ab051c0dc845487f302641fc426384c6104446a46eb89da3e3437582ba82130004005810890c7218c1d5448781d6121a46dd00723060f348df406d8b5617cc2f8806d00550c7618e835491af1c9c3b548d3980a31b46388c4f025231d204bc09727b923464648dce919f1e543c38712902b150c2c48199261d131e02280f5098e04622c6c5f304521882271c5f527510ebe2f5805704e60ebc40a8dc688f311e42714017802e1632466c0171855118600b84608837005c20d4123802e048a0bcc01702f10ec600b83b08047005c011472b802e1caa0acc01702b122e600b940a914b005c95c4897802e5092449c0171849224600b92389103005c933401d802e007243ec0171db521d600b8f4e90d7005c99a484b802e4ac2424c01711e920e600b921a9067005c48340bf802e02fa40ec01723e119ae00b866a8dab005c36a402b802e00aa2dbc0170b6d206e00b92190c82048a3ffc8c5243a49123fdc68f20911a56a108dc28053069401445f7837217da24cc59f0931021629280848b5f16bc34a418988da06223f6c7272511058e01c816285170264145427b8b6a09ea1d1c15307451f9e01c87ec8fab1b8c9fa47cd8f6a259a001c0031c251f260018efe8eff000c6f0477b80063dba3a3c0031ed11d160018e828d63000c71d46ab80063cfa33bc0031ec117fe0018f64809f159c02745f78f4e1d1224cc5a727b10ce62248ba686674ed469b428b94ea4ef213dc6ed121106363d6818c847315a4419414585ea425208ac21d20d5007e2fb8498802b007c045801501620ce200fc01f03a6258c13d823920da022c00a80b10b4616c43328676803f04544a9801f04fe258a00fc11503aa074c00f927b0665045604580b100290416067920a8117258c486828b1315005600a8145125d0056819937f003e022c3dc81d3020a09c491e8659038e1ee42b680270b4607442d5801508da037c8fe8fc50c3a08b438388fb248e0454061873c820b1aac34a86b10116071c00f802703a2005411880df264604542ff891d020a25fa358c6ab0116007c3dc81d503a649ec0e886b110ea08c2358c943066a2512355c2010116007c3dc81d10cb221d47e146598b4616ac31045af92c60a042d7447f91a60d5a1f4c289131505160a289628673258c32c89588117258c04589a305122752045c27b12ea258c0458335028b0a2449c408b8f6a258c144893913720514299808a84f707540e9801f24f626540ea81d3003e49ec4b182891331007e4b1847f04f608e400f825303a60fa435590d884f70ce423f896304f62652355c1d308fe007c4b1823904c641b233bc26321b10ce60ea81d3064e053c23f825326fd007e33b847f04a607540e9833f06860ce400f892e8cef11fc4b1827b135111fe4ba847f12c61966144895e8bff258c0e881d3203e09cc80a45b380063b8223fc1d308fd16be14289a4841f083c834433992b226a419c89948667257c4d28333133116a62d185b10cc9168622b884c8a4707540e9834b24f51226393876c88ff0edc138437782b60dda23ec1c71f6111ee00b836702661bcc9a98f19012e27621d9c6e905fd0e8e157832e85db00dc2e482ec87430cac193864107b90df60c0809b19790dee37285fe86f3148c29d852f1b6d0cee19d8c7e86ef07540e98733065d0586654834115dd005e4bc8161002d0db637482de85871e343b6428f9e0e453489f840922bd097e22287cc84af0e8c23f87c8849f06f459c416184f60a4c4b741518cee21f2049c46f08ea033c21f408587b63172014c1a70f3d00962e68b3e803f053c193401782c2007c00b897b0126009449f808102c20de4014822b22220efc12f402982c20ddc1bc80df04d50096049815102c2007c00b837901020214100824f004a423c2e680390fda202c42b837d06f2466c0b0802901be464c201838f095212cc9b89040804b058400b897b003e021414782290402024c01285af077e0b0c861909700ae17ac2e68039032609cc86f824d04d2095c8a7424f84ae093a161c5a902c10a3e0b0801712f6007c040809306ee0de416183bf051d0b0e049837912f605841bb919f07960a3e06f8fb684d73edc1df83cb233d093e049815112f60584012801706f20dec8c89149077e469c0c286aa83e315a42b38488812705440f8809309521f9a0f8c97b02a20ddc1bc916706f645b41be9179210a024c14787d5095216cc2d0836d06ee0df43688c650ef60ecc4c1839f08f61e02049c37704d6461423e908502a225ec0f885c72306024c267898081270ddc0e48161003e005c14790370126200ca1a934681270df41bb917901da1a4c1bd916d06f2459c01285af06da209444582ad090a0c2c1d087bf0126)) (q (ReplayFast.packedGroup 6 0x9423d1c157005511366458c83089a32223cfc1570e7b054c0154263879a085413144eb89d64baa39dcfe30786450a2c3c5870b0a06649a14737854a4c4a370c12b02011a962e785ba8d3f1ee495e466989ce1404281811d001228b2031c06700c6042a07fc0ff0d4a1ff210ec3cf043a111a31cc31f021518b62e49290807b00f40cf44ad8c5a12b482a84b7206912b625584ad207d18b682990608c530284085462787fa0fec31f85108bf721240fb45f78f2a17e42cbc105077115ce265922a8ae3171c0ec4009801223ba271c00909c515be004881a8adb0024a0d451d801219a2232c0090dc1112e004873c880b002422543f380120fca0cdc00903350fb6004939287d7002478d43bd801228621d5c00927c90e26004941086c300248f142ed8012508a152c0091e450a8e0048f8a84cb002434f40f9801203e2104c00925ad07f600490ea83cb00242fd41cd801247e20d7c0091071069e0049218833f002490941878012483208ec0090f3d042e00481ae820f0024a0b918e820722e438a40c7801205bc9094055801223bc1dc4051801218f440d404fa6321472004c04f095200240c38f930ada15bc3f78e1c809f013c7cc8e47080a1f042208e670412111c1008e71034e00ec740404f8f8210140d3857322d2013c1df8f2c809f15cc0d391691c8e1014223804f04061e24732404f9ca63d2c723840500723f74427920910ba3f3c12981871f26013c0c081a700761f04201841d113e3f4c48993211cb9013e70e80099ca600247d2804f01d61014259891f006e1f040c38f9300a210442018f59114624dc0af88eb1fb901467a58405009e12cc01b891f0712213c42e80510ae6069c8b487c11e5a227c3c48e70809f24e4004c7c1080a015400484110806394c027890a80ab10142e4891f006e12f41c68855118a21643f286a90205002600484050b92247c01b84bd071a213c904885d0ae6069c0289169020e08043e0856f018e013c47f8ea11c02173c485811d113e015472f81d30c7217cc2db868b1d8a1bd430f404f880a172448f8037097a0e3442a88c510b21f94427882500a2180408381a700de15b42b8856f0d1e232c07482ed1d721f141568ec50d720d8415281b30f46013c90a85f71b4d031e42e8573034e01448b48107123e1f042b8856f0546380c47f8f271c02242c44f8e6b00be07f476182131c81002620285c9123e00dc25e838d109e48242b981a700a245a40858009039a18bc0638e53023b1f0422085710ade242c7e9819f083a2462063c4050b92247c01b84bd071a2154462884f104a0144300810706de1a3c46580e91d723b1435c88010f46079408e4009880a172448f8037097a0e3442a88c510b21f944278825030e002434788cb01d21f1415686b90366189a004c10b080a172448f8037097a0e3442a88c5109e482442e8573034e01448b487c100aa38b4485862d018e1ae42cb8f2d083a0fb400483aa818f042c0c38f930e7624d40c280c6821710142e4891f006e12f41c68855118a21643f2884f111601443008107034e01bc075868d245a309c7e387ff120a3b140d98737242901564978e8880a3394c49d87dd1f32041c1068dbd0f82110420280371f3218a4749885111062154462884f241221742df8eb3020e247c74283bd1c9e107472d83ab10e60024005805500a23b1435c83eb0216182c1328464927738e43eecf990f82110420280370c523a4c42891ff1d66247c3ee4939830e3e4c7d28e0b1ef124de3e08405080610442b785731cae380471c4629880a18a43e04107820e391a48fc4050f82069c2b88573123d041e3e08405034e15c42b98107123f0efc6ff8f2c820f1014012880b10ae00dc3e09237020e247c2018e531eb1247e2b9856f030e3e4c70084050f82111c08384a9097a100c7068f5c92271e240d34103880a12f401b810306fe061c7c9856d0ade11dc9168c2709b23a9a3e0c56d0ae63ada104c4050412111a3c4c05f04524aa2202cf0b034e00fca0a8f0b034e3e147cc87891c9215cc7968f9f1ece19fc76084048f1315b42b9846e88e3169c2cf8620882f17ac40041a7923e37ac72384171f32244c796804d034e4a6c78585cd08e2035410a87c0834f3d9c7238deb123e105c7cc89131e5a4a6c78586290ade15cc59d81a71a1918a62b78573080618a220bc56d0ae6105c10e85c10f8203543c4491f9bd615c42b9891f1c3e3e6248fd29b123d24d67738e251d35232e2e488ca923f244c48f49338b4e1b4248fc91f1e5924c663a839d18e124be7128e76818f061c0638f9283fb089c0fe49238e1a0c22490c00f2589247e6f583c31e1524667018f26922f00f408949158be61882489c5710ae600b2085c0370216490c1c448738d1a1a3c4398e40921715c42b78ea31c063d1247fc5710ade3ad47018f8890e7389471547918042129a3c4ca1d1d1d13e6304860d15990f6e01285cd257e48420d3c41d1e95067e7518ea5083a3a820c3c51707b621cc47f87910f121db43b7856f0ae638040cf81a7122613e40c3890a922715bc64a487390e6242c1a788fe886b10d463744f99c0a3d2c27c8f7892230494127451d921a2c7428e8b16921b147c29a8d7291ff0f6c2b6856f11fe326a485c3db0ada15bc71e487387b60a4e64c8bb3052631ba3bcc7790a5e332a3bccb170a32) (ReplayFast.packedGroup 6 0x294e3068b70925f1edc4974a4788464ecc7f44a458f6e1db251bc7d511990a1651b828505322ad215fd26b0fa50a9e18f82a7057d290e2d2859d0c4115462a88b86948311bc21f8a3f91e606d49e24a37946e2c0251ec79514771e3c353887c92d31edc4b444f989f22cd43078aca844308845db4a3990fa10f2306c60d0c122dca51bcab505022b82142cab5050a2b6a234c59b08d1147e28f90e688cf16b4233490d89ba13642a184a68f5f1e54170451fa35e39b482c44a38952128a22ac51f08a911e63d784788aef0a342bb45fb8c6a17ea484c533121912662d6849885430a34150429f851a0a7a0f0c7b91211058e146816280f7078403d477d8f561df21a6c14f0699079e14681e6946b12a4328489183aa2242519d105222e100c8904a0b941614dc5994a3193be282c5944623946210443114a31a23a100c8924a2f813209a4154802b056b054c15a49eba2fe461425d903691ab4e0c1238faa8fbb1f7446a428796d627ac1438b4a87b70f6c8b74a2b997631e41a08af49453341c673853719f5266e16e93bf1039253e4cd81d105b112be257894f22f9289e2b0855d0a061362452d3bf1149097e6028c6118ee31e412f8c70906f0d2c5ff883694474a6c11a48d589c22352510c5d926b5287e5058b330a6e2ca250dc121035d28662059118856b005415a832c942f03ec0854a1382420e22508c15312b5283663c8ee318cd282e29c853d1b49281e0a9884a827735dc58c813b1abd280e8a4915d081644ea08ad15b20fa3f8c08a914293ff22044f248d78ee2235c2ac49f78e561a9a15ac247056a0caa19dc33b18c125164a2816182c231ca4f7c66b09e1279e8e7909f233a078c80140fd815e02a4335895b168e13bc07e884a93cb028412846efa3161bbc8bd84ac93bf15d498a89de93c72ba463683411919119607c846493bf0e1c296852f1639277622290e88f6b145c94b804e82a306f43da815093b71d8c00a48d5a24244448829077077e23524ecc78924ca035a4ebc27315b9274617a8c1482a30bd45ef8ba917fa2fb40a88bf688d711ac08e49cf853e272e9d581d893930a7c9d581d693834b045fc496d978227045d74969917225b43a4811c87f71e143c589688147028c1fd40ad814e02b401549c7977a30548f78a64938b435c8a390b320f6455c50890288aaf14042ab49c39fb6085483b49c186822b4a4dfc121034d08667f1915b07a2453a102c219040a3f420f2c1e103f201ee03d81e4937b1694434478186e61e02287c1590a1d0cfe573833f15f126e628d8533158d0bde29882f68947128c3e949b7865a054c2268328936b0d9c40e802b021603ec170488782b2221a1d9c3b30e211de694280c28d7f1afc3bc499993322afc2958ac2933314bc5be42f78a7a2b22135cfb704d6459c1e2918085e70bcc60a412d825a2662179c2f705e629ea24ec49d022d26c60928144935f0d940854077806201da28cc519165d26b60c380f909b126ae8cb9175078247124d4c68f213904ce1b381330de6042c192811c934730545aa8b5b23f629624d0d00723aa428c08a91a0933b2ba42998c888ea306143a8499181ba26424cdc93905b9260e4c1822c9333123c2774997a2ca15724cac2a3116d264e090811c932303640c386d4931b304c62d8ca1025232ba210c42114dd261e2e485cd1786429a4a0c5d10e9a0ef2396c32f0e5a2502366c5d107121b324c1c5f306c1025e020809690e7173c4394981881246c24bec3dd21c525ee16283dc92f31e543c3871488c3118406180f88c6318c491f496f94ba2de455e8ef716ed25b645c871092d7207418149698076026c0bc866b01f213c2399c73321012566090895892cf0eac05e496582a6042c07b832e886348fc6e6406980d210c4085496192b60eac0ae495f8f1a0c64170495d83ca0d823afc7530ebd256e07080db02151e8e1d187a292b324e408e49578f6e0bb24a9c18307dd1bae3e386ea9227244c8ed494f897212b2377c4ad097a462a0a3c527028d11ae23586ef0b6d252e29a8aea929312a423287d2928b31cc6548ca5120e32424a1cc7d065e250639885b6927f03e4935475f8ebe047249ec4bd097645fa49dc93b20763f041e19042927724ec1e783c11f7924ee7dd83c9205d24e637886ed0b6d144e39581590a2524de31f811c91fb2ba46468c8b11fa320a49ac7050e160472489c4bd097646221fcc03b07f11d766e68a6a8ea31d9c1ac473b8ea21d7408e44eb8e7644ea0d6c9131fc501a603484ea833b06740d680e4923f0054440832c878f0f1c7f389351fc10f1e48f9145078e454a48fc91f126b0f141e88fde925f22e4389491f87924502124c0990742092248cc8a30cc5244e09c902a91d744dc475913892170b9c66748ff83c201ec085881d06c123a63db876a82f71e343c1871282e305ec0b8810a844700bc111485b82b6216c47448ef8f1e005401d80dd00fa2204449832a91d744dc47542b5856a16da475d1510812451a465c61d114722e40d7489f844a4aaa441c2cb273d21ce234861c90b307940ff4855878a4f52428c0f3005521267189346907319ac27a481b82b214423ffc2470c891436395850c826b03dc09a47fd98ea2a0c1738c548fdf1b9c93447e58246040a3eed077040642c2226c26505751126224844c8f8b18fc20047c1864a))) (q (q (ReplayFast.packedGroup 6 0x4840ce411780c2045c2fb89ef13a1045e9cb8887022d10be0d886a288330184524434380da037c23a419d8e9e1d6c23584e32715023e1b28a1080db27d412d82530c8e01b497893cb033a09b413780b1002a023c2e78ac70b021064386870f0e0e186438f86890a3a2aa446683430eda4954336842f0a2e1fa49b3933110951fa6528860112420d6c55089c5093730d452b441980da096c576808e846f1ee46a9408f95d201b6137849b15c227d412d849b01c202c44da8abf0c8e01b45a68285046e12ec0478fb127861542047c1b3046e251c299841880db27d412d85cf0b022afc00a806d01621c1c386865d0c02191c30c8add0a2e023c4518b3714a2005422088a30cda1fa42754abf8e0e1c3c38680150b9e27d42f880bf01622afc047c0c3011e0fbc07a86a6936b27d400a849b0b9e1604312861d0be217bc05480af01c2036c4da830295e33f6487683c321dd281e3dc92468937126c529825b133a29aa24dc26f093515e61988441281a488c573449b861227d406d80e1015e02a424d865b002a096c11888ff046202c400a8aff06060bec0f98a06883308dc2208523128e0f6420c857889374ffc18489f50462126c2f44581844e24520b9c5830b0205cc085831d02392bb62e7938e95d7048428e4ae987a2096a570c1f70c6a173c6258ae0802300441814ae58242112a4dac01d13692b8616281210399232e6bb85271b6d10be217867c8a47036c98b406d8696148c1b2865d0b9e09b405480af24aa06840d192f102a6212c0368b4720ca232a56fd0a509b92b76386870f0c321db252dc121127d25664ac83028b430cd42d048b582421cea3f4cd61116a28322bbc57721061fa484e46a186c208c2297c52f0d4106e60dc857e893f127c3e9499d84620bf49cf45a19902322c6368c89133a16824a6c3ef112f307c07780f112b50cd66318c6d066a2ba224dc26f002a01ac24d884a8bfb225c0d8449b8bfa373424d88cc8bd317a46e646bf8d7e2b7a140c285066a296c4a682811839296e14c8a5a95b70b4c1814521991a31b464493a315d112b60b082fb0a4212b2353c8cd017e1a9a56cc3130e812b4e11883088233068418b82e081e71e9419740118022046440e80f305c10c8e16682cf064600a40854acd86ca0bea563c6a50e3d0cee7e48fcf1fd50bee17d833b15c9034633a88c2816703440594abf8a3a419408e4ab58ac645ba161c78505852abea01847294fb01ec46644279daa109a008c01126f128c62f7844a921b02347b984b11ebd1db600a865f017e1db2191c10b064614b23a0c81d05c11ae66708c330512352229dcb9b173114de29b853b0a722e0229bcacf0a6e2afa350cca515de14cc64845219bda2c6c290452f8d4214ac2978aea8d432bd429c8c968a430ca419386a12665090e121902c8a072ccc2908b2c870f28c41c3446388c60ae4423856c88c70cb44db81a3108e15ba22dc5030575116627185b68643118c22d8458814b029419082508a2b1cac28a44e793be1d046bb42098412243427346558caa1ae2314c0bf0ed5027604e862889cf082427343eb81e60faa31ccfdb0c724412213c427021504c649b886881a704c40694a2598da29f460a463987864442069c0d3144904d609a86389433305463c82f51509270e55789c3082a2862557d10b2266102488e4aab870215848bf44e98d821b242db415d89b213a40ae49c3a20e103488043ab875602da486c2470b6d1ab6399855c841f083c35646238c46442c6aa91028baf175c1ca401980360062083c90d108e041a16fd41f05bd15be25782ba843f074c2b78a088427270c109821f138517e615185b6840b08149f442dfa4ca0ed47ad85f905bd0f469fd83d1200a0f2c7f643d187a20f348c04a79870227aa37fc40b23591aee7e583c9211d139e96785b682bb136426e84e70dfd006600c815d00c51ad631e8641034d0bc60c391de85d71aec2c986b485cb05fc4a9420f841e29ec1728a78841f0bc41758c4e840b08141074a098e121c0c0d7838911e9084e1098fca841f083c7e5452d895e0af222dc45b08ae282228cc3790a5a1462552ccdf0c1633720abc157136904ee09d8aa4955314740fb4aa382b2028a4d4c9a920e52a866b08a0d08ae22d254acc6f15d60d0464d4969859a0c5c08541578042055c085417d946e17d44b4417382fa05cc0854a5788a232e2253c4dd094e136250bc6e91369250e0a98942934f0d9c25793068ddf166c94744bb94ae269c53b8281152912be07b8a16895b1bbc25684bb095d2a763a4807b1065269e14c89a695330bfc38b418f95e62be45768af7031e2baa529c3ad0d0918363068a528cc7175428e87490cc52a5e14682170ac5055e17081571c4d2a4608c8121030d26be822869b0a0703ec07b89af0571129e28184a694d324dc1ff4897912e424a1d6ca6905320eb2389c7b70e252a3e3af835495171e543c39089256d152e2a584dc95071b4c4238388926f18ec49b47c58f8a3d441764a758c963302536cc81191e3262534cc7b0502304a4e8cdff271619ec08242f385e629644e88b54868706bc39d8014867b0d0c19e8c7e922f03d448b4a6781e64d0252fd011213a3b148414a5d932e1362502c6410c7a24d2231cc99140a118c64b4a5b96c20a245a24a438a662c3a307ca4303ed1836307860d1a11) (ReplayFast.packedGroup 6 0x8c409a82530f4a23a448780d5022a0bec0da89ec826b0a9c3b6845900c604d2283c01904e202bc05880e101b608c40e8830305a207cc169895b109605640a989e5251a167401487bd0ee215648fb89ac814b036c08e8a41014a148a00cd27d01c2036c11880af015200644b680f90bd1006613480b104a6038406d823103a203543e782fd0f4a424c291801906aa28444b2884b00ce018c0ad889f13cd00661a587b70ed221644ae850700311f3e05780b104a608c40e880d506060b440f982d312b6212c0ac808f03622a3c3e74a1181620d54134855d0a0a056c158895a822b035408a4a0b8d020a7a4e4c6bb0d0227224fcd3ab053d27de12d88d3131a488c9f349f198f6213465c49ed8aba279a4c0c28d13022b524edc0a901620c0c40e8a2712b5275e1e8828d1b762f72479c28d14c5152e2a588f2938b06c418c40f381e60c0a350d2f10d4126d63c3878f0ed510162ce8a3884b34ec412c840493671ca43dc876a89c7138c1dd41738ebe05ca4cfcae32105265e5818b970f622e4a3e0d1870d024622050c72911d100a605080290c821f024c3d20507791bf630486fc9307260c11a498195a22b5a4bdc987211525b60e8806b0055252e90292b69267166c49949139226417a05fc015017e29120aec4af02b9250e1e893670e3d243e4a5890f1285252e64d894b192d258e837827320cd258620a898092b325ec118456f9b9a00b4118433d867a25b20aec56f108e0572051c5070145041e08384d88cc71e343c1866282532ed45dc8bab02522e724a4cc17197e0a2463f489f913e0d2c027494395f214cc65d47cf8a36279a0f1d1d5200e428c0f191a08a37146c3e749418c1a2a92483c10b054f12bc15347cf95ea32cc2938c9682af0d9c0ab479b848e09c23c8c7cf059e06d2375c4150816411a247c021091e27ba22ccf8d0dd50cfe0908458867b0cf419f444d8f220ffa0aec15d0899116628e84588d5b3294654890718e5141635683548203158408085048e7b27b45c6829d16d91cee03d81fe8a4b0bec8ac42f785ee1e6c567404f8e76013c58c8b330a4a2cb2193ca5d0ac10c4e19383130e7904ee1c389df1452282c09d490f8a6214f457a490998de213464b479b8a662e5239bc79b182913be2ae899713ed104e32e88a284830abc27741a58e6e104a063c1a5018d01462d28050841b0834120446b9c4211aa39dc9090e750a9e05082a691ff009c4a1449d82aa1272052c643014921460ea885091df1e144a4425786ea095a0a8c57502a1232e0e98a2e88c3009c230489f81c22582431c37110c51a5634a93668f6b1ed44ef488f8eb22502337c1d111fd151606c88ee818f065c063405183a601421d8c0150761146614689d680d31e5c03445039656146428141118cde19c4400410f8222043c01542b985760ae407d925489131ee42a284888b4f29ec7568c7485b7169c37682da8f471e8c60a46f98df2305230fcba10c3e08123f4c1130042266a3d1cc0505ea29ba3cdcae705ea293a3b6c4af056d1cee9f688ca81c7404c82c8fbf01c641022c3c367059e147228dce3d0a3614cc5794439a41610e433d83ba82030084080849307fd13be487802a89db13b425f858689db13b42778785263d1a3e3d1831a8cdb31f41aa41179aea4022036c06d022e17d61158a5284972244195878d15b1045e12581170b2f09ac12d452f8fa611e66398c0d0512329a1f4c96307d225d2222c01313e110be84981b086330b3c18c811c816702cc21e43fb992a324c53f847918dd05761b282b6822f057408b863319820f6e849844485370184516415d80da27d4030811702ba1754125829a876f0f6c84b429b8cb64db42cb424b80da037c4fa415d80da294c4fa807f022e10bc0ae934f00c2196c1db83b90776041431b888707f505764fa806d085e018408b865b076e0ee41dd80b1019e041414d824b02ba245c598424b8a5e15848e991cf22fe092c8dd43fb815219ac447429b838e0fec91e424b87964d7a0f4cab5212d067684e856322ed05f6347837a822f045c0f4819d0cbe01b40be826b088a092c3ea909308de276c43e417d8f361e5432e865f0bea19b40be889f0535045e08b81e9033a01b435186af024205f208bc1e9033a01b408b86a381be09aa08bc06d0d46048452981e906061b7c39d81168d6730d464c46a380da037c0f4466d8bea4e2a1bdc6b303b107a60ce806d03d226ec70341e988ea1064135419d93f207a4336819d04971edc1259092833b07a44fc866d00da294c112819d06f61edc51b92470ece0052336c9f900da294c0f48225033a0b8c33690930ec602c405480d911de1682336c66d06f628da222c1b114a507a652981b103d10ce60598179087107a60f487b90cba197c4fc92470ece1d3c00a895883d306744fc806d04a60b8c5298201044a30b42178d370672464c0f4909722de430c2f080390b82015c0c9827304da437a19cc339088a4794692466d92c626cc144899e88d7022c6f18178833b01b40ce86af08d61e6c0bec65d0cbe3b3c4ed817c88d727e4036819d0d5e3b3c9fb8749126a02c404480c2885f037c036429b85360c0a1a1c22514a506760368343085e27e49ba826f0f72197432f8015033a491a1a1c06d0d460d0c21789f904de045e03f80610cba197c00a80a91096037406c8461022e)) (q (ReplayFast.packedGroup 6 0x1c1c0ae813314aa00a2099c70f002a0a2c0e681298412190415440c9819e0322069c019058a04ec094813300320b1494d8107044e080417180b1015e01b4138830302d24bc40a382a903c6224406984a3027e26d4082854b08f104fe2a68521031a04fa0a3c01925360b14099812902d201b410084491192051a0f1d26d036a15720b4c0a9020e00540578303103a00640368271044e276c4ad89e5064a0c7c3b5878515b1051e365813fa1d20eda094c019253649f40e38019058a041c00a8227015e01b4138830302524bc407280cd04960aa2094c0a9015e20741538128827742441138959027504ce00c82c502660f741629091027741c486a41338032041c94d806d04e21dc405882c505c604cc09f84dd027614840c691ba827f4bc40578015038e354c07282a90f0603341958241060504ce00c8107253601b41388771015e02c405482c505d2005411380db01c204fc3de82a9060620749cc895b011e1e440148133009e23bc253816122b104fe00c8107253601b413880af01520b1400a8227054e0c0c40e812992b62794047831f10960d1c2b793fc82330a345e6935117f5041e93e82d3003209a413780b106620b8c08381190c32186c17e8129069604fc0b492f1028e1f1c0d7c7d302e725140c68c84828f051c9ef872c82d304fc1988441028e1f1c0f141478e66013c2b0894513e2242453c8147122504fe26e84d90f8e1412094c01902321c3c383861b0c32041c1698269016202a4129822704020b8c1aa8129027e16840c686cb08f104fe26e854914d216840c68e7282531bd413780b10252094c2d0813f11f625c44bf891d131249fc4ba413f88de1cd437a897b035e21f4214868b17920dec507412988de1cd4137897b0162094c25484dd0ebe10a42d08bc903b2202446282eb141d046600c81eb020e089c13480a9015e0c0c40e813f0696257c3de811925e2271419741198032089c1348107015202bc0f58303103a04fc1a5831912be0e8c42593fd0ade0b4c162833105c611044ed895b20ca108c94584dd023223bc3568128827f02a4057801903d60c0c40e82c505d2041c169822704d202c4198860105c60d5409f816902e60c6c1678bff057a13c400d9367036234da18dca5105c21b5c60a85a1105606343658c7282e710ec41b87af020905a600c82c5044e094c22483fd1ce504fe058835514a209bc198844101b60384237895b0a5a04fc17086d724ee145c60a857916ca20ac63c410780320b4c13480b1015202bc19882e3038e0a9c18d86190c360bf4383870f0d12162406d851702ba0ccc1aa88ff0e66157c26c810708ee05a40b9866b1256263c4c2852912e905a639980b10c021e3c197813f031e0d740b4894886bb06dc0d98a7a82d305a43f887f311362114900835d18ed0cce0e38fb10d3e1d7c42387990a5d0c6e1698019054e4fc40f581c701620c0c18d835525d21ee47d8869f01b61194297431985d20c0c1a392c901620d543de82d112be0c64069898686370a9c0e380a9015e2074134822712be0e8c425886b27fa25a41a3856e85a74a6c00c42d184d202c4181835512be0cbc1d181d510950a9e0e380cf08da039212fd39d08862faa10cc78324790706206916c831b126c3594129982a10dc1fd8c90820311243f683328033006407fc0b124f9032604c92ec803349f407f80190462074406481010f4a1edc3ea8a7d11d10406974823103a24bc4057830322c607cc0fa926d10961b84080806d07a20cd40c6410182521dc494284951199032611880ff069603248b187d51d79032607f834b04d209bc1988231003202bc129820105c60354974818d05fa1e9484987b70ed2145c9cf8d370202112490b8393121227c42dc859d0fda168412f8289119203220c6c23103a24bc4171830303e6212c3708c15038236ec23c8cb9150e063457b41c18926146c6dd92ca82034e7c78f85a081ff49f4080823101fe0b2c00c80af05c6458c34490931106070469b91f7089213640f1c7d3128907062cd859f1ffd040693e81e3002a006405780a904624bc49e5810105fa07cc169884b0dc208643de890f0a8e07040d8811d020a18fc284886884334bc491e878306560bec10c825a825312fc09492850b3a2102080c2e306061a243d2832b0202088e1e885a082030cac17d890f23ee16842ce83c722b204044b641e386b20064978826906aa0c6c399832f10d21e0c3c7923d020a141402781c1889246ea079c0f306a905565ee845717b5054e0a9845108a62fea0a9cbe508ba2f9a0a3c6b90c9e30b2094c4bf0731006693e81150031045e0de81c114f5045664f806c81c704a45d840c98192268407186bb1396282a064c0c9134200c44e4851f022d038e7eb8fcd1ff63f04736900c8193078c8509013211e088c7e54019a4fa036c08a82fd01c200643dd82310e221b8c22d92470f4a1bd4058825308da507c220885912ba006c0a3837f258612a42a180c901aa038c12d41478f761c4437386e3094e24fc29740e383c6038c08b925126d61a0401787fb21ed04d6134866c822b02bc0588231003211b4a0f80e103a20c0c16881f312b6212c0aa8153022a0d5417d827113ca23f42ce91dc822b08c4236941f1f620e4c9ff40c9982632646508af7196a03240a34019a4fa006407080db0162141c17e899d04e2) (ReplayFast.packedGroup 6 0x2592071c27124f9009e06e80d914a601f403f83ef011200f448b80270d8a133c3c980e3159a206c0278eec811b03fc011916914a60324031822904561804224808d01e20cc45298a5101ba036403e807f00de02f41f4884b142e1184079922504b6234c4c689f705120d4c3fe839d1815023604680f1815249f2046c01501ba036452986f500fa01fc10086d508c203cc0c1844904a602340c384af01e103ce373883881e31f4c07880f320ea42344d490832022297c83989310b9200dc41440f1a332449c8ab80f1033903ce2e581d91012231435b93590d1a43c2046c797035602347218f211d7e243476f84f5088e03c61b489308047294c064861b0c3201f403f80cf01ba008c38180f10042009c23089ef01ae03fc01380cf14721a5c35e85ad004e20cc0c188cb026a09c2078ca5300fa0fa4072c84b24f9038e061817f2699008e0648a5304564d84529822b0192186407180f100fe01f406e80e5005616c430d89790fb634dc08280d70d5e1c543db80230d2a142c4344023802a16d42d881d309e2068419780f3030a3dfc01140f386aa0052078c1d50daa03964bc809481c7294c067807d01ba008423080c900fe186c01380e31a6e164406b40e38f2a224c51d40c981be03247c281eb058a018c52982290456080407185cf1bea4fcc33085dd0bde17c469b844901ca03c474f844a81e334dc2248a5300fa01fc09088c901b2037442580f9030e143c26a8c4c81cb094c857910320ea443c02b80390b9a064c139826d21a5038e06482531f0a294c114822b01c603948b487dc81cb038c529822b019e001c44440e3819207ac52982290456294c03e80d901ba212c4d38a888193037c162909100c6038c4be8449019241c2071c293058a294c1158f852122037c27080dd01b2018c0f58a53045201f403f822b023223cc1fb9265134e27640bc833913ba05445e5406381be018a056c1210d69018e344806314a63e14054809b04560b14848828d2442188c149406394a6018c36a868903d5018e529806300fe052c05e40a7a2ea45ac2069170814b10543ce4063815a03640e392e9014a018c13880b106aa08644b240a5804e03640e38a5300fa327c2e78461014a02c4053865d0f72025c11b83d70e9e02243bc84af05460ef445c86a6814f029c0fb40a5a4ea199a031ca5303a6018c01080a50b9e09b493a848c814b294c0e980630042038c13480ad014a151446c40ad8f1648f2052ca5301b201f40e381d300c600840718f8508c209a4058822b0452269c03f8601095e28fc0828689058a2a2412889ff0c462344085926d185a029433580ac81c70f74053c6890589018e04c86d4809717c412a40498a86122c40a85890f1a21ea022c11d059e15b200cc0bb274211d2008c0190022011402482fd0096070c058818102de199c23480bf06c2186c118404b80820fd408a80bc809309bc172404580220bf400c8201008a089c30d87070e1e0e5403192f127961a240208049002a012c0e182a50162029c0728f1907e6214412c844920e2038a025c0410c3618641fa80bd1d5e04cc138404980821a2406a817f009220641fa8089124202f42ca8adf0952094c13493671286012c080850480c7006407f894c808b03c402280630162275a078c011008a018c0e182fd0d42166c90b404580c6004400c804501e601041f780f11d5e1a24171810703c6088a083c08901fb2b7c1f740f387ea010405e868905fa0b8c118939f1e3e03cc1a585a081e70fd402080bd07de03c475780f2808b0044031801901121a2426687a50ed2131c022811301e214440278eaf07ea0bf405e80f306561492079c26901e503d63d2876880c703d40e180190082036c06380a702fe061c00a802b00c608c207ac2310022006449082fd273e07fc2cd839527fd034e08b8a85037631e2056c18f1936324c63793d114fd025e0e393228053153c3b84011803201040148015012e089c07e92f1279602b408a8953034a199c0538181021e0b0c00840ad812e03f49e592f1003200a400a804101a6254c0d281c3014e060442880ad1e321dc412483a101ea189c838929b183623ac14940d3803202c404b80411d5e089c490808904a603f49e5820125360c0c25482e1068e1e143ca923d01a5025e93e811501fa00a400c8041020e254c04b81c3014e06049e580e5034a214412c83a10ee241c460d8553177d041e00c80fd005201040588eaf04e208c4978828b147e0414a0f8f5504b503f601480150032010406d80e1129a031c08580a712d503be0a9815517a5029661c8cea805300640bf894d0051012e19d85770096419c22390b6805305fc4a9826904de094c1f780ef01e202242548921009208041818029014a089c16882e1068e1e5493b84cd01a74d9c4a18d37089207a2052c17f00920fbc078895304d209bc07a8231011200a419885e91eaa36ec6168c2f161a2a7c66e87e11a8d00a60e3923d26461e0c68240198032034c30d87070e1e00a428e81150cc900a693e8107002a0064069870f0c36186431482fd044e0b8c24b80b104e24a6c09d802925e204cc46a87d309b205ca014d29b0e1e1c1c00a82e308de029421481cd005204a2052c46f01c2036c058801501fa029443e88d9064e216c26e83ed035d04ee00c80d305fa186c30c8107038e0a9c34480db0e1e)))) (q (q (q (ReplayFast.packedGroup 6 0x20bc48892950d1a181c01780c525750f9e32491e682433734119411b8242046a04fc121013d0176090805c83c704840f142b782420ada0bac12102e905e6090817882e304840b8408d8242023208bc121022d01460908050820304840804045824201121f2c12109c5032609080c887c704844b443e18242260a1eec121120d0f1e0908412877b048423143bb8242109a1dbc12113290ece09083ea826304840984255824209521d5c1210a5908660908218874b048425743a38242198a1d0c12114090e760908936872b0484232438f82421d7a1c4c121111d0dee09086cc86f304844b343738242256a1b3c1210cd10d9609088a286c3048448c403d824200f202ac12100a900260908008861704842b642a382420ef2145c1211d95079609082a281f3048407c419f8242067a085c1210215053e987848b1885003e11a85d1072204840f285d103a61b3c35a87090c32106c1c4869b07ba0aa485a828b04d206d40cb81a1029e08b44a7939f03fe003c16d938907550b6e1ae855b22b245fc801919d0786278a0f2c16d0ba20e4436787090616022447a86970d321a6c16d81e5041e08141308b58861704842e882690d9e1ad4154830b11e90d762818fb906f2368429a8d9c865712e4195435380424b9c368849d08010d3e5ea8bd71dde2f621a6c2b924f508a6114871e86930f442dd871e868f2394308433d928218345b3433b869e210a19cc7190c361f92199c609026500463db86c502421b9ca02871500460042197c121054601ec11941a7824217443b083d7189618d40d38a74814b02948d584092385083690391f304190cae25b905c86470f0c3e1409d8242027215ad3eb05124fba0e7c34b136503461b180d082c34a6c4fa89e306460ad40e784250cf217b43c78787152a0cc400a846d145606c430d841b0f6a1f94555816086470ad40e78a8a856b0ad41d68150856b04843c3879515520c9c4f183230bda1e3c17d833d0662125c116929b036227d430d80af056a25b438f4327804627d2191c1210645073e09081cf064708ac122801113e909163869262839f048417d833d06621e1c3ca8aa904e209142f688b7085a10a400a8e4d253627d40f180af01c2088c40e932908e2042c04781cf094e058218dc49724a50c66090893486171a6c1a6420b809a17ac1058e1485e314ec5bd42e593d624f425c91d285b30f3447141dd86e2105a0dcc7d90371060636f82e08237060444b8742808f46bc2059181235e101c02391bc80ef02640c282690179011e16c80430242011c82c84cd0235011e16c828d270e475c02391c7097e4b0a023d0a1235e077425a83e10d1a03ac01a81c906e622b43c088030bba222c3df8485008e137c1d283bb233d002e9b4800b00ed0b668d7840d239d0ade0d08199035212bc1669255056d017606f805c8237060444b811a85a7037c063930883bb170c34684b503ba2254445880d11be195445642d1824226420cec3750339031e09080c68587171430b42bf86ca2592052c41101490a96009848e8527037c1fc426584de1d4212cc3310959095e398868e84ab1744504424f80421182126c2010c3d092e4ce823484930d944db417d8b9605f211bc1d313fd088e090894c843f005431442198ba2087a104cc45046907f6362876883d7071c2a193ac813b027412641e9804601e20f1c01105fd05460a88b5e839f12a415f41cd8cf604144fa409fa71a13fc2d6809f094a3e0407c401981be0062040c03f0101070e01c85c1051a085c74a92d5069102e601d80b88377108c60341af835e14f42988b0a835f290c6a241ab824200420b8c5cf27e61874518865a80bb2924703805b00ba05c20d2d18920160f0c8d2419d839e3a420c7c12f05b1061e04d8a46830726ec4e0417f815e1d020bcc011061105d6008823481930994064400d982a2ef40068bb882e71894802416f84d63fa41e8416986164f120aec4bd0c590206030808082ab1ba43894153851a1a1c5ee40c79242016c00780c702ea07f20a8cab706822d520a5cc61255a31da013c02718dd051e37f91d0827f2a0460a82f518e502ae2788015015504ee3db8a9d125d04d600a87b70c32186c3144133a4f249ba094c6bd0835047605889f4822f1d5c3a583890bf1044e9cd849e822340f43759039081a40c2087c5690ace3592060c8a7071d01e61178a52801b29940de87ad0aea1bd44aa895109be1b740928bbf243e2e8c93789c709ca3b1c7f7882f049e22bc2f085bd096a1a341e4804d0c1600bc0758877113603143eb87df11be01e49168c270a6a0304409886310ca218400692030286121c1f3929e818311dc2b289510ce603049a483d9175a373c5dd83e507c6095a062c0eb005e178442e888b02222004409848707c6031420f4107820e00441d98308820f0d9c9a783028203056c39982b102150326191845a81871f1c99d930a811b0604178406380fa294a028c0db018e256a011ca5300fe032430d91f70045009e013828912162a9a013cc1905ce29ca011c0df07d2294c03180c901fe0234381802701861c2406e80d90046186c30c807d00fe014450481010d7a005c43a89370d6a038c3b2851308921e64626410181862a0a028ca5300c6032407f808d0e06009c061870901ba036430c807d02461b14028851d01c638d41aa884b0e62) (ReplayFast.packedGroup 6 0x24047ce4025809a00946f480050bfe00ec06f8083044a39bc72280b52462058a002c0051e5500967648de9009a3e5c722821b016a21c44068024816b17fc0028f2b030e3d241f88203018101360018f090bb20132051c431273d01b6259943311f1013690b8f088097204491d8202806717444f94005800a3ddc2ff80030d32013401980b5073629ac09b811b029e012c28b8c65013e031c7ce404b806604dc051804d016a0e6c535804b10ba213c0af85bf071a01b470d415f809a3e5a0a7c033026e028c02680b5073629ac025885d109e12a41c685bf1f2d046e02a8002806700cc01d800500063ddc9b18e1a806704dc02680051eee17fc7cb83c1049200cc42f84a9097221b404f80c707e203067ce82931d1901560209362809b000c026869900aa02e605c826f002a21d401885a50bde196c0608749132500c643a85d11bea00c42db40b98ba24eec23483a3137e37d202ac0551f39013602a80051f0e001405a8f0502363794026885f10da219440b80030c2a3a1c10583f11cd202e47a1411b800a19dc00185d1052616347438e3f038239a202ac5ff00aa008c7038023246604747fb4055816a17fc0a78f090b8a0154254811b000a000c0af80a3071a213c42e804d1bca13046f7415f8006133c2648f7c829f04dc6f4811b018e1714026885d109e238c20a80051eee027e7c8809f1e9104de05a8f08823702d478483c31bd1031e2b585690b8a102c101829524120ea442792fc816b000c2ec8005072213147bb400580064d147848003000a12cc25585ff1c3600e608d8f90800b0014427885d016900162b38569026e50c401c8483090200142c9838d078617fc70d8de91d56010491780c710a104de4468827016b013405a82491bd239bc3c48f9680db12e47c8404980921e1403640c18baa1d5433040b98be607445388df50c6e04a40fb406d8f06053a025c3a7009637ca01cc69301da07c2019c3c100da184a018c635137d000e0198043000612a41c940038066010c1c980c10bfe00cc0018fa30ace159409b84bf0306386c7ce8f9100721ce47a4815f1bd2037c05c846b006239120afc5ff0066097479585e100063e742b58813079221744638dc88063094c0af8031115904de019929b03163e5c7d181371eed062e06084d70bfe01746f440c18bfe0b4c0c584a9018237a20c5d2c3006503060c180331f46159c2b484c71eee1a34060830d1e55060e019929b1f2d030601985ff00063e8c12e826710fe12a47a48f9100723e72025c56b0ad250b201cc40d110900ce78480331f46214c01c80331f2100e672280031f4600e47ce85c90095015620a835a809710540608e2280673c242ff8fa3031637a401980551c36060c0258d2d02ba3ddc42784ff10ba2cec02684231e55012e1e183cf1e56012c7cb40559bd200cc0018f9d0bfe3e8c0ca83c3079e3cac7cb85f11a063ddc258814d1e920df421180e100a906567d18d2d1a063dda051c033006e372a02ac0a300a9012e211804b014611bc2c18008831701742ff418380063e8c7ce8e1b1e9200dc25e814d840648ec99e41198ace07145f140b58ad615a4525406d816a0e9a018c80b11561502001c00304a618542b485650062327c08c87450d621f246fd880324120fc43558637272e27f464f806d04de122414b81f70411046664f806d08ea0a5c4fd8209023208b42f98df50f7623da08cc11d1c0d00c62b2803101be04640ba8947000600c406f811902ea0d6c058826f0c2a15ac2b3818b0eee11b464f806d17422e0c5608ded09122d8c0a68b84823300c4001856b0ace159408c818319e2363414c80671705060e2b2800300620464137846f0912019c307411981be0a9c03389468063000c058826f04a618542b287450d6216cc08c877b00461dfc10a803103ae200c90483f10d56301c9cb82a71bda283208cc0030d6209bc2d986150e8a02c41298565042e10cc401920907e21aac9cb8ded141a078417d4003800609f44079397180e199c2b2818303c204620c1c28d01be11b40ba8b3d17f5000e13e8667193e000c146818304ca06543ba8e0884cb11f42b385690aca2fd46e08bf8800709f400180e11f46199c2b282651f620462132c0db01c215ac132827b08da0a345f4427b8aca0fca132c3ed097a386a001cc9f0d561f247d18265096e12c425e87470cee340c00142658c2a1d141f8886f1152480c438880d1f46199c39a932b0cee09ec3a382651a0616cc001803711421ac213dc5670aca102429f41838ace15940c1424987820e9a115c5f1004611d43528df504561abc99b404d8ad615a402683c30751080e205943683871a040e141c18ad615a410183ae828f25840e091828123051c8bf40678046327c036822d04de02a405880af0bf6024430a939f0be637d400a85cf08260f1c0ff936d00ce09ec978852307f61eec12482fa84f7327c1b98a92812317cc6fa801500da008c2e7827b103a07cc37488750b6e2334048802b15d626fc31b824117fe03ec53387bb0bd2145416d441392f218cc00b8c4a87f743ec01184eb18a10fe60cd801d10950fde02391c487eb145c50342e785ce2a021f9c28d17e10fbe0d5822c85cf0b9c62943ed80822a421f5c729132503160de81250dba1eac92784e5252a22cc457804d11da21dc09286dd037a139475687ab263a)) (q (ReplayFast.packedGroup 6 0x16ec8964157981a2ac41448a8c80631a6401841558c72096a0a7c20d100501262a18048829b06f43d6857f116622640df87eb0dba4a9c1e49086828f1edc3f64137827244aa095c475266e1eec374873a8237097c1484119a7ae043e22984431b0e36545568d9727a233ca084c3f706b501c61798155041d00be0e4802f03be200c40587bf0fc601c408440fba6b6166c9c540f7a7fa038e095884a8177173c11a4043808602ec05b8c9f092d03466e6822c803b0b7c00e40cd842e17041a340cb88220d6a064c5f104560a6c6fa89bf0d2e02e2063c45d249d030639f8a6105ea2dd205ac74b0eae264a046c1f3031d006e1a089b0801f294c070927d015e021423780a901b617b405a866f03a210a433c80b106b602ac41d800f011a1e5401181ab0362186c20d83f904b607fc00d80c1147a031c0648ed106962732064c35b09de252448789c3034a193c30240c78bda1e544da816109de0a3a060c1a127c60f749c840b5801e1e1c3ca8023016a06ac38a81b0816b008c3fc8684813f3bcc17382890841003e042800f0cf211ba007c0230f1e1e1c04f926310f2174404285ed0246005c2db8699001e030445d400f81fe17b4011878f0f0e027c93188790ba216dc34c8085048a20ec28680170246003c1ae80b52496149205ad26300461e3c3c3809f10f217b400b808d10760d640338032811b021401193f913a60234122887913a611bc33c80c6811b008c4e993f90f0e1e5404640858046071c05a80848157019c5384085810a11b43c387950046252c9f8808d83561c52042d27d038e11b42f6878f0f0e1e5401185d1048a027c9318df10b12104c064808d09524ce40f584cf1be20804129844101aa036c1fc89af04b64b8413c8af106b603a45e480ab0b8e246c73a88071292208c327829f1942021465a408d804649f493182450f1e1e1c04f8df10bda11b40e385890192036c1fc808d016219f4423863d0422096c3b2834d25c213ac7798d610512108460640c98f0e0ee41da934b003613041b3858e816b4fe44e980b50e1a06aa063c5ed0f0e1e549fc833924550306212846e816b4eb42b9897881572f2401a92e0814f1e3437383e480b7016c21f40a5887a06a4279409d86de0dc48b3409790d20092022c0a5014d00ce012835a804307b42b8401383aa004c2e886c30606458c184809d059e0b3403e807f006603740ab401380f60114009869b0e520af401092d101c5004e00980dd002601ec04b87b7013a458c181804503320b1430e85f1168e49f40ea849704e202bc1208250812f011403d876f016a02ac04b80e2816b037400940ab81564e1c57440ab8026065c0cc8372813b458c56940978d36075438683b726e60794181808309d218f44c94045802606640cb807b0d3607543aa87490c2a0ae419682cb1cb2011443a83730e021d840e3803701ba0272009c07b006e1a6c0ea80130ec21d543a4861501560ef415b82cf0596161c19f8993216a1c0404b810b065a39641b9858b01b2027611883090d8a327c1a4896e812f0b2c30a81d5034603ec1d5809727fa212c3324097923e294a009c07b0d36004c1d589af059a042c18f80e280270a349a2869b00f600dc17181d50d52033406580cf0026036c06c80af109609c49078eaf01ce0274181916306121b4416782af040200cc254809711b24b4430089930eae0d6c5a78111051e283460a8849089204ca04ec70d15d1004e34d81a300f6027492a82bd002600dc0d48378813b06a404e85a50742458c184861d006502ae0ea887d019e0322048c021055e0942041c2cf05ae08b203dc69b0e9a1d8c3ac876500f607f436180b505da02ac92381d510fa0e4493e834b17fe1bec0488aaf010502d603d86c3006e1d943a6876303fa1a6c3ac91ed1d2e4df415d87c701860e2c1a583150026006c1f28399015641c44c08775069e4b84011924880f71a6c03d82bb00361d643a6838906061cec03c407b80f6015416b82cf071201e203dc7590d361d340d880b50f2a0af400d80f700f6117a048c7650eb21a6c15e86fb012102d61a5927c815700dc055834b017502ae34d80371861027e2e881e50c4101ee03d81fa8123008420087c50b3a0d4a041c44918990136117804d0469000e00180d080db000c46040658006230a02fc003117d01563ac874d1325013602f873a809708d4118831915b500e6874835a806f03fc4fa403381b208c2016c9eb05ca0cac82b4025828e0242002c5d1142616da001c04d00963e7401c8f910bfe001401280030066015425484cf0982386c0168037084605347a4405580723e4400185ff000a0094019870900aa26fc3a5804b1f3a1594032802d00da194c23a80b10ac100b600280250be21fbc016406d80ca00e47c88003004a1c2402a89bf0e961c0c0258f9d0bfe00142f885d10ace108c2368f490116102c395810f1ae6157c08c81850155019601c8f91000600943848055137e1d2c0258f9d0bfe00142b585670aae027c280858308160e542158d5080ab17fc01c8f91000a00940018a2d08520194237802d2696160c34c84c106ce1e62025c0391f2200940d38002807300142ff835b081210547a481bb1f39009602685ff004a000c7cb8e4500963ddc0368e1b043a12ac01c404b8006012c02a8e1a80970f3c001821d095212e47c8809f0096) (ReplayFast.packedGroup 6 0x1dc831901b0b8e09cc4e74077806a075c4038823053e09cc865406d803611ac01d809b017a00e4023802321ce0d6c00d846b14a600ec04d80bd04a6096c22980d504020f1487290210b8201bc074930d1006201c412888b10460a841558a351cea113c9b281b7027900e601d801b013602f423580df008e437c00d846b0046037c529803b013602f41298007044a0454023807704b60d6c06a8201039201bc04091b7218a3dac8e2904d125a0dd407586930b8e18bc01a930d021a200c40382c7240e222c0ee8801104608fc8ca85e5053e0c4401c868307aa01b2040c01b08d6008c06f8a530076026c05e8253000e089408a804700ee08042e081d9003611ac06f803b013602f45298007022a08944018081209e083480b40819006222c8f985c1003611ac529803b013602f41298007044a037c08a80d50402020486393252372371c8cb842100710206074880724be208c401888b104a1a04317820d14160a8432b90c104ee1ea43488693055608e49b2890509524bbc85b4077a04643cc85490f5219a00d40a781da808f09a451f4039a6ca334c26f84f7137a4e2a00dce070036294c01d802300fa037c01c89d10bee011c64f8393242e04242cd85a31fd20a94425802b051a062407740478036037c011835b00ee00c402381088073006c01c825a80ef12848844047808e46cc201918c8073037c79a8023007600e464f839302121124974868909da04641ad403981be008c135401b8c02006c12d8e0701be09ac5298e0701be00e4082927d178e01f406c80df0bee274406e803b0152212c07c89ee8073294c70386010036096c06f80dd00ee49f408a8081079600e2040c07d01be037403b85f713a200ec06e807d01b202a406f81150f0e01bc91e8555010203e41f4884a810327bc27893c1124a27544d2811f26ad01de03e90ff045e2744a0f810508f636e2018c11524f9006e01d9395242e168c2ce801b016e294c04080dd01be0354100803b00620894059919321860d6c3408519081a437c8dd809900ee0aa411b80c9229e49b464340b3880e0d6a040c0df00fa485c2d1803b072603ec2fb82a501c9006e00d860114a6020407d92170b46166c7f480df01ba0414003847b01660c0a00dc0b71c0e037c79a8c9f2342327c06f801b078a46fa00dc03b0726327c06f91bf00de112420e93d710aa1a2497484ed1536349c694801b1a3d02de05b8c9f236102de3008a53016e020490b859b1fd2168c06f8105016606c205bca53007605c40e98e4d013202dc79a86d5072604b48d3867f08924f5c5368c8b0d124ba40874171a4fa294c1298e0701be001c86e8201044a10cc4018805041a47fc85f88bd2175058e187873307fd05869cf93fe82bf1ba430d8a1a82bb089c0d5870d066e0c0c3778013265d040e3dd861b137e040a0a9cc7718fe13ec5734123848e0ca208dc7db249a03de30c82548167424c33c867b02460e5a04ac0f706d90186544800680b71174199403f85d24a62014ca2100c200a406f914e8053016c83f92ef007e110422482ef247a0b543448029097e1e148fb835b0b36096c934811880c3016c83f92ef00c202548a782d5051a0d6c18d811a812b016c239406180b62874237914e80b74d6c2ce809500c20b4c06f8a491c0e48cc02d83ff032211d204ad35b14a617642e9842e80c34d1403092170ba60f6a030c095007e00549ad859d0166018407d802b0cd60204067810501ba0a2c43440b3802a34dc22280b280b7018402d4071a4fa001c3b380150eb61d8432e865f020605c40a98ae5036201c20a9c939151104ae0449280819705e400340c98daa03641d2405d98c2300c1448c68800f001c0958fdb26b60066003812b1fb6017483b8031220a16348968019225e0a3411087f703861f9c888880725ca497c1619116803304ac7ed803100ae006202ec12b1fb607a402b827c806304ac7ed8031225a448402b800700ba054a02bc35b02563f6c003935b220a41dc0958fdb019244bc137801500ae008c06f8a5301b2037403e80a9109644b40ae82d1049e098454b40c982563f6c32384e101be015a02ec15d0195015e0958fdb000e096c9ad805708320aca02bc00702563f6c12d935b220a0d6c02e912f070a0e0c0ae82530b1a0324858911100ae17ac141907703261854261415da24200c492040cba6b6441202ec37f02563f6c323841509c20174895403182563f6c0188f85220900c60958fdb019644bc89080230116057488885f101ae0c846fa86e706d600c499b415d877e096a065c0cb224104ae1ad800700de058489681830256285483b9105225e098c890840b222e057488885f125ca08b4310415da0ee060c882812b225e098c89085cd00de084c14683c3064603540b1412b82c244b409580b981720ba435e84668257058489681852242060c882806f02ba057c1e1822d222217cc2fd925900d64e7c6fa812b12ae02ac333415da262060c882828d20ee01bc10987e71016215c2b1815d096e50248138d03225506160c19105051a41dc03782130fce202c42b85cd08820f3416c8563081e28cc895863707ae4e340f7418382c24a6c896416382c244b42058415222e44ac04d883b06fa0c0481389bf222644c20b0c60100de08d45d08b5702bf3f6c0b0815f22090586003921682bf001c1e183cf2222))) (q (q (ReplayFast.packedGroup 6 0x1c342e8861d12661bbc68985ed008617c42f780a5016e00dc17186a914a20c8404640438e1a0b1401f80150ba218742f686ef00b200dc0188091013a02dc1ad8043008902de2fa89232796057204ec46f01231c34162803f002a174430e85ed0dde01643dc8a0708e6161201fc70d007d0106020819e811b27f45008ec713f501de2e883271429011650e88c90089000e0038a5300ee1b14001407794a6000c4fa811d0112008c5298df104b61edc05c812901ee19e431d800f247a1c7c1ad844905be0234559400384b61edc38a86e30c3227d40118df1045a2334001406b8be6017c30e406183e6018202fc5cf04b6000e001822714a5000e001878903a201ac94d8441023a094c3d087b90f6e1894100802503e6017c6e68631109611d202fc2c112f618e47c682791792072404e8a0f182a076437b88031012294450c87a321c220d42bf83630cea0a2417c88af18ea0494756805f09ca1a34315839f1001000e0488789253602dc0018025a73e2a2431c4003812202dc312859f0b3a01ac94d811d03e6000c0128dcd145a0fac2bd40259f1a06c44c98729004a0ecc02087e8804b264c393835b00ee11e4012854f09b2113404940038f121bcc6e6863913ea000c04487a30e6e438409f92e105123bc205bc61b0e2a1ba492e40918f1207442f9929b04a61cd431085810c3a080437a87b7026a0d2c4bc88f702be0c2c6e68bc915e205f4507406ba53603446e680cd044e4e7c035834b0af501ae1138dcd273e48fc03581d1016e09c41628091109627d2068c229019b0c9c7f9871e819302243289026818f01541aa40c5a5164a8c1a840c189ba00b460640bd8e4a1c8c20d817a816f1edc09a87d0800b00143848336813f035c068401f81b2037442580f9003d023604f86508117114c2218ca0810f02c4000407f84e20b141518729055101ee0d690fa80bb083c00340038f0a01ec3c68a89144a0bcc87086f10dda1e8c13f922107620d2c0018df51ba22332001d0e10f461e149e98a190f621b5c01b8a51018e1f6400187ed051231dc390805c80f7021c5448a2505e643843d1808b00f609fc910407b8de21e143c686c905461b046e888cd25ba01ec04683e5016e01fc8fb86a2816f1e54053c78d0095022e54482f3144a1e143c686c90546021c265808b0dbe0482045c6a314d5021e3798a88807b1bcc01e806080e7328c5778ca519521c743d384548073277c50f8038804b04c40124049806e012429e8ab6809301cc17b808b010e2b3c5cc8a6116ea149c3d981b3171e01240f586c70dba0304178882b02ca20b2045c0730a6e2b0c29e8b88810f0314039853d039501ce05b894707ea033429c828714b2033428b85270e7a01cc04580bd0e4e1b1404087cb014e032424886e5119a49f2039c72700e6020448187ca80e72d9c4f48073010e0cf40b940bd8d8e0bd405e40cd816e2b243dc8517248e03165658abb053a278205ec309000d02de28b8533137214ac4cc8727149a06f406681fd0d8e1eb45658457249e22cc43388ed01ca02dc06284f9017a05349bb8415158a2ae41e9848b1ba903163638a4d124e24a40628ac511ba0c1400340e595960a7455d40cd8c8e29340de87271596115c55e80c7017a1f2c36280c90dca1ba45388a98819322d45a693f6817b2b2c36384f90efa02de17a8aba80932e3c0248b8a81670bcc00340a78a9e134c26b929b0bae03d201fc389007d01b6123806c808f011c473409b8e621ffa01ac03514a50266398812281031b140a3407b80f639f203bc4a9022501b62d8825680b3174408b4053802a0c4a028c04100a100f60d583068073139c1c34027814e1c4200fca530002007c17180231ba2037403e80d9074a039200fc0f100020b8c5298023045e037c03e801b007602f4013826d007207fc0e6801e8073294c00082e30046374401d807d0056037406f80d9033648fc40e82dd21c2289421a89d108721e142298053007a0422013ca5300020b8c0118dd1007601f4015822f01ba037c06c801b01463cd401381f50336207416e87850072014e06f802305c64d1491e84490df100e606f8f35004605bc12d402781be294c00082e30036008c11780a3007602f46e8807d03fe166c8fb803904de008c302802718a2114c1fb803d8d0226aa01cc5a50b360b8c138865b02762a2200fc2e3045e507c6e8826d04d218140138a8918a2114c2a980f307ee0da43408931232d006e01d809b08d6008c06c807d01be037401a8dd1045e0b44051801b0b4a16b433784051545006e01583fd110e34dc370801e8003294c01d801b013611ac01180d900fa037c06e8035007200f40004039813602f407c884b0b5616c42d183ff23ee142c08593b70b2d00d606e81d50191000601d801b013602f42358a5304a6001c08a8225008e09c4198802301aa0804037835b04b600e42298035000243e481290ad21a2171c986827313f100061ad845321560004867403586b6006c2358a530076026c05e8253000e089412d803908a6045402382710662008c06a8201039201bc03680770b820f1400090c906ea03b4349805304ea406401a930d1006209415582ad047608f40ce8801024e01642ef88310591014e14f881f1042481c402891b261a1dcc80e40018bc609cc0f38a77185200040298145019901de1ad825b08a6) (ReplayFast.packedGroup 6 0x30409f80c9051204aa009c011001600ca007d27d0162000c008800b000a003c0098015152a00742ae8096803b49f4058800305f6038406d803702b606d41b982cd135d00561ad80050016000c93e80b10026037c220801505c6003457f8c89035e21346364015801e004400580df002a0a3c46484230149005600790fb00160044501801524fa038400580df1192108c1dd84eb00e23142009c00f24fa036c05880e10082007400980df00f62bea009c01d24fa036c05880e10082000c008800b000a11045158a950f9a00dc2ae88690026044201bd27d0162000c17d80df02b606d41b982b1045a08140a84013952a28ac528855d009e21a42be89c3115e0da444d8ef309b6054a007d27d01b602c407080410006002c00280df0b3a16b4007856100721b4c01b8243002606ac2a840378b3a16b43698259048e0bea009c00b01be40ac7f2824321fa04e40ab400fa4fa036c05880e10082000c00880df00260114325800f04e2091c05683a105f6081c03d8a58801f000c022864b0b5a036c93e80b101c20044005800f0e160bf41ce845b01320bec501835a801f000c022864b002616b493e80db0162038405480af0022002c00280df114a08cc22d80430e12003c04c839d05f600dc1ad404594a6004c06f83ee806f1914147872f0ab9004e2d2927d01b602c40708041015202bc00180110016001400982710f36190c17d866f06b6289c14740138006192c2d685a524fa02a405780e101b6004406f82710f360e8431e8219075608d44cd81f88007000c022800d0016037c01b93ff0026092c17f4013808a000c01b800d0016037c9ff8705002649f417e85af1fe601c41704037800600dc973804506120c0c00680df0362029c93e80a9015e000c02280130022015400a807102fe0dcc0f9879f277100de022830904020c0c01b8003001a004c17186a924fa094c008800b000a110425481b100ba015405a801500e20b840fa81f3015e01441b9809d04e213a4036835b02b2039c3218111051e2d3c6b08a0d182a146c42481330f82016c54b405d808a0c2400181b1001a037c0534045808a294a02bc6e900b9011600180df1be2011402b87b70d8a1c6400780f680af000c03b80df04690116001800b01be1e143c6832f008a001c54486f3066e28943ae8232808b037c001800b0dd21c0c37382331b9a29ac03f4003a4fa0114171800305e6037c11a806b0459000e02282e324fa002c0018716808b0044005800501be1104022809300ae00dc044805f066202540f181790dd21edc03287690e4e1afc426835b1de604c408840658662022400580df0882145c1c7884d001e10a4779893b04b5017e01b80570022001406f88d70f6e032a02bd27d00220cec93e801101be015c02f80ca80af015c0028a510952011439a927d04a60044005844118da31bc53d897712e62b9c6308c7b0a660d7c3d88357116622bc3ec88671136028460a808118ee052c0a4872107be02ac03a82eb01722384301867124be01945cf8c410bce0f4a03ac04500ae31bc5738533000a294463d8357115e226c00884410e6a12a46368a7b12ee25cc0508c150102052c1ec800b01be021405b81ab08162d5403a8ff081730bac3468598816f00448ec40ab870619348c140a1916623b437e8609016e20f202bc0a124fa02ac02b40b78efa1b6436d85c307cd02ae008927d01be06ac0bc805f05010286022800b0882213428b80fd09b90256911812a812700142374085a26a4434205911e80e304bc0714045808a001a02fc34b0141011606f81ab000a251a01fc00d03550046018809300e20214022805f0172173c01f800b09ba134c43984fd08d216a44078011017a384406280be8127199c042c05f00ce011202fc0450b9e00c406f86250cb21a9448a816d00be0254107405f808a1a9400580df00620552022ca5301be00c411a403f8062037c5298235006200fc52980df1be2011408d805f0062037c6f88619017601141b08637000a199c0498957273e08b202fc03f14a6186405540458062003c941403f806200140038647144a438450c87a301a619d438d8c14804b003c467400ba68a002c00ec0df0356294a005c0df253608d406a8ba1003a0d6c38b8049270e13440bb9003213e473c82b84a90b820114005401d81be4a6c11a80b2800b294c93e80df000a06ac006823108da507c00280df03564d1400bc00d27fd001606f8235007e019c2f9846d283e021406f8a231be202c4002801d04e20aa42ce801705f6029200ec5f30162071c1aa82690d3e281c3a98b3b0eca1914035805f06c9001605880db038e00fc03385f308da507c04280df144637c405780a90cde1e7c0ad801d1676026c00281cf016e0cc418e802511f902de6f885f3000a073c13880a5064a278c012c103004900fe06f822c802f18743dd821f007e005a052c4eb04b5027600a884a8123083440f400185c60002046c0b1004601f46e8801e80b3008c02c83ee80ff31440034077801a01da02cc00d0459011609b9002808718643818709001a074c0568338807f0b1439289be801b1c342e8861d0bda0b1401f801500621bbc02c800d0f72281c03f827c801b00fc38680430ba2187437785ed0be200c40068271012628fc0098474801b1c342e8861d281e17c4022828d0019011622c889c8087)) (q (ReplayFast.packedGroup 5 0x8d2003ca5304e20004037800506b6094c12d800322de1f9c4038823101220fc03780d507a2236c01f8007001243a2002d345253605d2000c00300023ff4001916f242e168c0588063003e425a000c37f000a0d6c01d80dd14a6036403180b10152000400581d1044a00ac07c801a80170dfc1d68001001602a401a800314a6008c06a8047045e0b8c043909920ce258c837909b0122282a000c00b000602c45298023001a267c000822e801b002c05880630006074400f899e801702a401a80b100c6294c01d8023000600c430a826f00f2023402980a320f609ac19a400986d20a843278169068900167fe8003a4fa002c0048013001a000c38180b104461364297400381be00243ca80030f0a00341bd81790016006493e80090f0a003400880df0f2a000c1bd8179001e005404f820104a6002c00284411512286487082c101061e8c144825b15e209e45e480210b4e305200ac0df00121e540018785001a0dec01e400f81be00243ca80030f0a00341bd81790165003600487950f1a037c006804b02e9003600480df01fe003c0068057000603fc06f8009001e0034110815116ba00143548a510dae110417986c7132e47d43fa88f1157606e45b7400f8012037c00780050022002c2ed800301be1104184824d0039004e001927d000a037c22080b10026005400b8235044200760a889a2802f004c3128013002a036c07080f924fa037c6f8822d00c2212a00ac01300121a743ca878d0006037c0bc83092532012a009c0090f0a037c00987050e0e041a009c00924fa036c07080f914a61b9c34e8a5b0162010400580df0dce1ba43c68785009a0f8438184a6801f1ba40f18716801b1e543c6870500960c22004ca53001a00742d680e101b6000c93e80b1000a003c1aa82690b621cc415f884b001200cc02080110016037c22082350026005c04d80250029005e1ec84dd005a01ca009c00324fa02c4007835504d2036c070801d0b5a16c439882bf1096002432580130e120e72006c00d000649f4058800f06aa09a406d80e1003a16b42d88731057e212c00480a9015e20741b98317002e266a004c00306aa001406f855d0a0a056c080845b00124ff200ed27d001e09a400180b106aa036c07080410016001400e855d0ac214140ad837706e601c424c845a803b49f40078269000602c41aa80330039003600580df03c60bfc00681610461005e001927d0162003c1aa80db01c2010405480af0016037c40e83e306e6023c3a0879f12da07cc00b800b09ba00b42a84033a4fa056c1bb873306e601c4061401d90d2004a00ad27d0162036c070804124fa02c400584dd005a) (ReplayFast.packedGroup 4 0x27d493e800104b6001400182a70319000e000825b06b6114c63d800104b60d6c2298a870002096c1ad8453131602c406e8005019e010401183ad0002096c1ad845316ba01f4001801f000e06340049323056a00a493040098002096c1ad8453016211e4961932d0702403a003c0dd000a033c1d6800104b60d6c2298b5d01521b5407c807d015e000c0038f350bee27bc21c4007816202a41d6800104b60d6c2298b5d000a00d406e8269000e0d5406786d501f20104011807d00360d0c2fe80b106aa02a401a8023019e02bc001843d0016068444381810c7e0c0c18c80088017000c067843d01620d5406e80f9015200d401186e100d20c0c06380098f6e009a003c6d5019e000c458888102c6482a002c25b0002022c1ad40018006425c0008215015202bc000806f0006001c002916f0012002c4b6939f1b9a096c1e7800d007e18c2006c0032379002e02c8230801300040378003000e00148b780d504a617341919192800f12ec003800901621894001835b0d122944000804916ba0cc40058139050a251c23f816a801700243128003000e0d6c94d916f04b60e0434480010b9a0dbc0248b5d066202c41298947050a2e440b38143028200ba004cb5d0006001c1378dba800f000c8a7800100de294c003803100ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29788 : (runProg 6 (evenMask 217) (s29788,get4 s29788 0) p29788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h44 h70 h76 h82 h87 h88 h90 h96 h100 h102 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R (R Z6869 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z970,(R Z4811 u87 87),Z970,Z970⟩,⟨Z1923,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1923,Z1923⟩,⟨Z2647,Z6118,Z2647,Z2647⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3689,(R Z7249 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1187 24),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2104,(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),Z2104,Z2104⟩,⟨(R u24 Z2872 24),Z6322,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z455,Z3880,Z7644,Z455⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5145 u96 96) u120 120),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2327,(R Z5743 u96 96),Z2327,Z2327⟩,⟨(R Z3097 u44 44),Z6544,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4396 u26 26) u90 90),(R (R Z7760 u44 44) u108 108),(R u70 Z715 70)⟩,⟨Z1723,(R Z5284 u102 102),Z1723,Z1723⟩,⟨Z2494,(R Z5820 u120 120),Z2494,Z2494⟩,⟨(R u63 Z3247 63),Z6662,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R (R Z7077 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u24 Z988 24),(R Z4863 u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2002,(R (R (R Z5455 u87 87) u96 96) u102 102),Z2002,Z2002⟩,⟨(R (R Z2696 u100 100) u120 120),Z6162,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R (R (R Z7284 u44 44) u82 82) u108 108),(R u65 Z237 65)⟩,⟨(R u24 Z1208 24),(R (R Z5021 u76 76) u102 102),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2131,(R (R (R Z5563 u26 26) u90 90) u120 120),Z2131,Z2131⟩,⟨(R u113 Z2955 113),Z6416,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4090 u76 76),(R (R Z7668 u44 44) u108 108),(R u15 Z517 15)⟩,⟨Z1491,Z5167,Z1491,Z1491⟩,⟨Z2354,(R Z5763 u100 100),Z2354,Z2354⟩,⟨(R u63 Z3140 63),Z6574,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4522 u96 96),(R (R Z7789 u44 44) u108 108),(R u79 Z747 79)⟩,⟨Z1774,(R (R Z5317 u87 87) u100 100),Z1774,Z1774⟩,⟨(R u113 Z2528 113),Z5846,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R (R Z6686 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3604,(R (R Z7140 u44 44) u108 108),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1046,Z4892,Z1046,Z1046⟩,⟨Z2030,(R Z5489 u87 87),Z2030,Z2030⟩,⟨(R u113 Z2744 113),(R Z6212 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3771,Z7377,(R u15 Z309 15)⟩,⟨Z1341,Z5065,Z1341,Z1341⟩,⟨Z2168,(R Z5589 u102 102),Z2168,Z2168⟩,⟨Z2997,Z6470,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4200 u26 26) u90 90),Z7698,(R u15 Z619 15)⟩,⟨Z1516,Z5206,Z1516,Z1516⟩,⟨Z2371,(R Z5782 u100 100),Z2371,Z2371⟩,⟨Z3199,Z6604,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z768 15),Z4646,(R (R Z7826 u44 44) u108 108),(R u15 Z768 15)⟩,⟨Z1821,(R (R Z5339 u26 26) u90 90),Z1821,Z1821⟩,⟨(R u49 Z2545 49),(R (R Z5935 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,Z6745,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z7169,(R u65 Z118 65)⟩,⟨(R u24 Z1087 24),(R Z4936 u76 76),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2049,(R (R (R Z5521 u26 26) u90 90) u96 96),Z2049,Z2049⟩,⟨(R (R Z2800 u102 102) u120 120),Z6255,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u70 Z394 70),Z3845,Z7471,(R u70 Z394 70)⟩,⟨Z1393,(R (R Z5099 u87 87) u120 120),Z1393,Z1393⟩,⟨(R Z2211 u44 44),(R (R Z5716 u96 96) u100 100),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3037 63),Z6507,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z677,(R Z4304 u120 120),Z7729,Z677⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5247 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2400 u102 102),(R (R Z5799 u102 102) u120 120),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3220,Z6631,Z3220,Z3220⟩⟩,⟨⟨Z917,Z4751,Z917,Z917⟩,⟨Z1880,(R Z5382 u102 102),Z1880,Z1880⟩,⟨(R u49 Z2597 49),Z6003,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,Z6832,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R (R Z6877 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z974,(R (R Z4822 u26 26) u90 90),Z974,Z974⟩,⟨Z1929,(R (R (R (R Z5422 u26 26) u87 87) u90 90) u102 102),Z1929,Z1929⟩,⟨Z2664,Z6131,Z2664,Z2664⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3696,(R Z7255 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1191 24),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2109,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2109,Z2109⟩,⟨Z2880,Z6328,Z2880,Z2880⟩⟩,⟨⟨(R Z483 u26 26),Z3886,Z7649,(R Z483 u26 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5150 u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2338,(R (R Z5750 u96 96) u120 120),Z2338,Z2338⟩,⟨Z3108,(R (R Z6551 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4406 u26 26) u90 90),Z7764,(R u15 Z726 15)⟩,⟨Z1734,Z5297,Z1734,Z1734⟩,⟨(R Z2503 u108 108),Z5826,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3251 127),Z6668,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,Z7121,(R u65 Z32 65)⟩,⟨Z1006,(R Z4871 u102 102),Z1006,Z1006⟩,⟨Z2009,(R (R (R Z5461 u87 87) u96 96) u120 120),Z2009,Z2009⟩,⟨Z2700,(R Z6182 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u70 Z276 70),Z3746,Z7325,(R u70 Z276 70)⟩,⟨Z1254,(R Z5030 u76 76),Z1254,Z1254⟩,⟨Z2136,(R (R Z5571 u26 26) u90 90),Z2136,Z2136⟩,⟨Z2965,(R (R Z6430 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4123,(R (R Z7673 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1495,Z5174,Z1495,Z1495⟩,⟨Z2358,(R Z5767 u100 100),Z2358,Z2358⟩,⟨(R u127 Z3154 127),(R (R Z6582 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4550 u96 96),Z7799,(R u79 Z751 79)⟩,⟨Z1787,(R Z5325 u87 87),Z1787,Z1787⟩,⟨(R u113 Z2532 113),(R Z5854 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),Z6691,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,Z7150,(R u1 Z89 1)⟩,⟨(R Z1070 u87 87),(R Z4898 u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2035,(R Z5504 u87 87),Z2035,Z2035⟩,⟨Z2756,(R Z6218 u82 82),Z2756,Z2756⟩⟩,⟨⟨(R u15 Z320 15),Z3794,(R (R Z7383 u44 44) u108 108),(R u15 Z320 15)⟩,⟨Z1366,Z5069,Z1366,Z1366⟩,⟨Z2172,(R Z5613 u100 100),Z2172,Z2172⟩,⟨Z3008,(R (R Z6475 u44 44) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z634 15),(R Z4220 u102 102),(R (R Z7707 u44 44) u108 108),(R u15 Z634 15)⟩,⟨(R Z1526 u26 26),(R (R Z5213 u87 87) u102 102),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2380,(R (R Z5787 u100 100) u120 120),Z2380,Z2380⟩,⟨Z3208,(R (R Z6611 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4664 u120 120),(R (R Z7835 u44 44) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,(R (R Z5364 u96 96) u102 102),Z1828,Z1828⟩,⟨(R u49 Z2549 49),Z5958,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z6757 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R (R (R Z7183 u44 44) u82 82) u108 108),(R u65 Z129 65)⟩,⟨(R u70 Z1110 70),(R (R Z4941 u76 76) u96 96),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2053,(R (R (R Z5529 u26 26) u90 90) u120 120),Z2053,Z2053⟩,⟨(R Z2804 u102 102),Z6271,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R (R Z7481 u44 44) u108 108),(R u1 Z414 1)⟩,⟨Z1401,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1401,Z1401⟩,⟨Z2230,(R (R (R Z5722 u96 96) u102 102) u120 120),Z2230,Z2230⟩,⟨(R u127 Z3051 127),(R (R Z6514 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4330 u87 87) u100 100),Z7738,(R Z695 u6 6)⟩,⟨(R u24 Z1617 24),(R (R Z5259 u96 96) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5804 u102 102) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3224,Z6639,Z3224,Z3224⟩⟩,⟨⟨Z935,(R Z4773 u96 96),Z935,Z935⟩,⟨Z1892,Z5390,Z1892,Z1892⟩,⟨(R u49 Z2609 49),(R (R Z6011 u44 44) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3433,Z6839,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7046 u82 82),(R u65 Z20 65)⟩,⟨Z980,(R Z4853 u96 96),Z980,Z980⟩,⟨Z1936,(R (R (R Z5427 u26 26) u87 87) u90 90),Z1936,Z1936⟩,⟨Z2669,Z6142,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z211 1),Z3703,(R Z7265 u82 82),(R u1 Z211 1)⟩,⟨(R u24 Z1196 24),(R (R Z5007 u76 76) u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2115,(R (R (R Z5552 u26 26) u90 90) u102 102),Z2115,Z2115⟩,⟨(R u49 Z2930 49),Z6338,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z503,(R Z4010 u100 100),(R (R Z7655 u44 44) u108 108),Z503⟩,⟨Z1465,(R Z5157 u102 102),Z1465,Z1465⟩,⟨Z2344,(R (R Z5755 u100 100) u102 102),Z2344,Z2344⟩,⟨(R Z3118 u108 108),Z6558,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4419 u26 26) u90 90),(R (R Z7771 u44 44) u108 108),(R u15 Z734 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5307 u120 120),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2510 49),Z5831,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),(R (R Z6675 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,Z7129,(R u1 Z38 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4877,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2016,(R (R (R Z5470 u87 87) u100 100) u120 120),Z2016,Z2016⟩,⟨(R u49 Z2719 49),(R Z6196 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u70 Z287 70),Z3759,(R (R Z7338 u44 44) u108 108),(R u70 Z287 70)⟩,⟨Z1274,(R (R Z5039 u76 76) u120 120),Z1274,Z1274⟩,⟨Z2144,(R (R Z5576 u26 26) u90 90),Z2144,Z2144⟩,⟨Z2986,Z6438,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z556 79),Z4158,(R (R Z7681 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1500,(R Z5187 u120 120),Z1500,Z1500⟩,⟨Z2362,(R (R Z5771 u100 100) u120 120),Z2362,Z2362⟩,⟨(R u127 Z3165 127),Z6587,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z758,(R Z4574 u100 100),(R (R Z7810 u44 44) u108 108),Z758⟩,⟨Z1808,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2536 113),(R Z5861 u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),Z6700,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R (R Z7158 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R Z1075 u87 87),(R (R Z4910 u76 76) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2041,(R (R (R Z5511 u26 26) u90 90) u100 100),Z2041,Z2041⟩,⟨Z2768,(R Z6223 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z341 79),Z3810,Z7420,(R u79 Z341 79)⟩,⟨Z1375,(R Z5073 u87 87),Z1375,Z1375⟩,⟨Z2182,(R (R Z5654 u96 96) u102 102),Z2182,Z2182⟩,⟨(R Z3015 u90 90),Z6486,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4257 u26 26) u90 90),Z7714,(R u79 Z648 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5220 u87 87),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2387,(R Z5791 u102 102),Z2387,Z2387⟩,⟨Z3212,Z6618,Z3212,Z3212⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4696,(R (R Z7844 u44 44) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1837,(R Z5371 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2569 113),Z5970,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3331,(R (R Z6774 u44 44) u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z150,Z3670,(R (R (R Z7197 u44 44) u82 82) u108 108),Z150⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z4955 u76 76) u87 87) u96 96),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z5534 u26 26) u90 90) u96 96),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z2811 63),(R (R Z6276 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3863,Z7612,(R u65 Z437 65)⟩,⟨Z1411,(R (R Z5109 u26 26) u90 90),Z1411,Z1411⟩,⟨(R Z2238 u108 108),(R Z5727 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),Z6530,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4374 u26 26) u90 90),Z7750,(R u70 Z706 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5265 u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5808 u102 102) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3228,Z6648,Z3228,Z3228⟩⟩,⟨⟨Z941,(R (R Z4785 u26 26) u90 90),Z941,Z941⟩,⟨Z1897,Z5399,Z1897,Z1897⟩,⟨(R u113 Z2623 113),Z6018,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,Z6847,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R (R Z7063 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z984,(R Z4857 u96 96),Z984,Z984⟩,⟨(R Z1948 u6 6),(R (R Z5434 u87 87) u102 102),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2682,(R (R Z6150 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3719,(R Z7275 u82 82),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1200 24),(R (R (R Z5012 u76 76) u100 100) u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2122,(R (R (R (R Z5556 u26 26) u90 90) u102 102) u120 120),Z2122,Z2122⟩,⟨(R u113 Z2946 113),Z6406,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4034,Z7663,(R (R Z509 u76 76) u90 90)⟩,⟨Z1480,(R Z5161 u102 102),Z1480,Z1480⟩,⟨Z2349,(R (R Z5759 u100 100) u102 102),Z2349,Z2349⟩,⟨(R Z3122 u108 108),Z6566,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4502 u120 120),Z7781,(R u79 Z743 79)⟩,⟨(R Z1763 u102 102),(R Z5311 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2524 49),(R Z5840 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R (R Z6680 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,Z7133,(R u1 Z45 1)⟩,⟨Z1025,Z4882,Z1025,Z1025⟩,⟨Z2025,(R (R Z5479 u87 87) u102 102),Z2025,Z2025⟩,⟨(R u113 Z2733 113),(R Z6204 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3763,(R (R Z7357 u44 44) u108 108),(R (R u70 Z296 70) u102 102)⟩,⟨(R Z1283 u90 90),Z5060,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2154,(R (R (R Z5581 u26 26) u90 90) u120 120),Z2154,Z2154⟩,⟨(R Z2990 u26 26),Z6450,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z579,(R Z4178 u120 120),Z7690,Z579⟩,⟨Z1509,(R Z5197 u96 96),Z1509,Z1509⟩,⟨Z2366,(R (R Z5776 u100 100) u120 120),Z2366,Z2366⟩,⟨Z3194,Z6594,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4610 u102 102) u120 120),Z7821,(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),(R (R Z5334 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2541,(R Z5869 u120 120),Z2541,Z2541⟩,⟨(R u127 Z3293 127),Z6710,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z113,Z3641,(R (R Z7164 u44 44) u108 108),Z113⟩,⟨(R u24 Z1080 24),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2045,(R (R Z5517 u26 26) u90 90),Z2045,Z2045⟩,⟨Z2776,(R Z6230 u82 82),Z2776,Z2776⟩⟩,⟨⟨(R u70 Z380 70),Z3829,Z7442,(R u70 Z380 70)⟩,⟨Z1388,(R (R (R Z5088 u26 26) u87 87) u90 90),Z1388,Z1388⟩,⟨(R Z2186 u108 108),(R (R Z5710 u96 96) u100 100),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3019 63),Z6496,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4270 u96 96),(R (R Z7723 u44 44) u108 108),(R u79 Z659 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5228 u26 26) u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2396 u102 102),(R Z5795 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3216,Z6624,Z3216,Z3216⟩⟩,⟨⟨(R Z886 u26 26),(R Z4722 u120 120),(R (R Z7848 u44 44) u108 108),(R Z886 u26 26)⟩,⟨Z1871,(R Z5377 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2575 113),Z5991,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,(R (R Z6813 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z164,Z3682,(R Z7235 u82 82),Z164⟩,⟨(R u24 Z1183 24),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2084,(R (R (R Z5538 u26 26) u90 90) u96 96),Z2084,Z2084⟩,⟨(R u127 Z2846 127),Z6310,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,Z7630,(R u65 Z447 65)⟩,⟨(R Z1415 u26 26),(R (R Z5114 u26 26) u90 90),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2300,(R Z5732 u96 96),Z2300,Z2300⟩,⟨Z3086,Z6538,Z3086,Z3086⟩⟩,⟨⟨(R u70 Z711 70),(R (R (R Z4380 u26 26) u90 90) u96 96),(R (R Z7754 u44 44) u108 108),(R u70 Z711 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5273 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2476 u44 44),(R (R Z5814 u102 102) u120 120),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3238 63),(R (R Z6656 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z965 u87 87),(R (R Z4803 u87 87) u100 100),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R Z1918 u102 102),Z5408,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2634 113),Z6026,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R (R Z6858 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R (R Z6874 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u24 Z971 24),(R (R (R Z4815 u26 26) u90 90) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1925,(R (R (R Z5419 u26 26) u87 87) u90 90),Z1925,Z1925⟩,⟨Z2653,Z6122,Z2653,Z2653⟩⟩,⟨⟨(R Z190 u100 100),Z3690,(R Z7250 u82 82),(R Z190 u100 100)⟩,⟨(R u24 Z1188 24),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2105,(R (R (R Z5543 u26 26) u90 90) u100 100),Z2105,Z2105⟩,⟨(R u24 Z2874 24),Z6323,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z459,Z3881,Z7645,Z459⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5147 u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2328,(R (R Z5747 u96 96) u120 120),Z2328,Z2328⟩,⟨Z3099,Z6546,Z3099,Z3099⟩⟩,⟨⟨Z716,(R (R Z4400 u26 26) u90 90),(R (R Z7761 u44 44) u108 108),Z716⟩,⟨Z1724,Z5287,Z1724,Z1724⟩,⟨Z2495,Z5823,Z2495,Z2495⟩,⟨(R u127 Z3248 127),Z6663,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,Z7100,(R u65 Z29 65)⟩,⟨(R u24 Z989 24),(R Z4864 u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2004,(R (R Z5457 u87 87) u96 96),Z2004,Z2004⟩,⟨(R Z2697 u100 100),Z6163,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3741,(R (R (R Z7285 u44 44) u82 82) u108 108),(R u65 Z238 65)⟩,⟨Z1235,(R (R Z5023 u76 76) u102 102),Z1235,Z1235⟩,⟨Z2133,(R (R Z5567 u26 26) u90 90),Z2133,Z2133⟩,⟨(R u113 Z2956 113),Z6420,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4106 u76 76),Z7670,(R u15 Z518 15)⟩,⟨Z1492,(R Z5169 u120 120),Z1492,Z1492⟩,⟨Z2355,(R Z5764 u100 100),Z2355,Z2355⟩,⟨(R u127 Z3151 127),Z6578,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4538 u96 96),(R (R Z7790 u44 44) u108 108),(R u79 Z748 79)⟩,⟨Z1782,(R (R Z5318 u87 87) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2529 113),(R Z5847 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R (R Z6687 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,Z7142,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1048,Z4893,Z1048,Z1048⟩,⟨Z2031,(R (R Z5491 u87 87) u120 120),Z2031,Z2031⟩,⟨(R u113 Z2745 113),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3773,(R (R Z7378 u44 44) u108 108),(R u15 Z314 15)⟩,⟨Z1343,Z5066,Z1343,Z1343⟩,⟨Z2169,(R Z5603 u96 96),Z2169,Z2169⟩,⟨Z3002,Z6472,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z620 15),Z4206,(R (R Z7700 u44 44) u108 108),(R u15 Z620 15)⟩,⟨Z1520,(R (R (R Z5208 u26 26) u87 87) u90 90),Z1520,Z1520⟩,⟨Z2375,(R (R Z5783 u100 100) u120 120),Z2375,Z2375⟩,⟨Z3200,Z6607,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z786 79),Z4656,Z7828,(R u79 Z786 79)⟩,⟨Z1822,(R Z5341 u96 96),Z1822,Z1822⟩,⟨(R u49 Z2546 49),Z5943,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z6748 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7170,(R u65 Z126 65)⟩,⟨(R u24 Z1089 24),(R (R Z4937 u76 76) u87 87),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2050,(R (R (R Z5522 u26 26) u90 90) u100 100),Z2050,Z2050⟩,⟨(R Z2801 u120 120),Z6256,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z397,Z3847,Z7472,Z397⟩,⟨Z1394,(R (R Z5102 u26 26) u90 90),Z1394,Z1394⟩,⟨(R Z2212 u44 44),(R (R Z5717 u96 96) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),Z6510,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z683,(R (R (R Z4314 u26 26) u87 87) u90 90),Z7730,Z683⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5250,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2401,(R Z5801 u102 102),Z2401,Z2401⟩,⟨Z3221,(R (R Z6634 u44 44) u108 108),Z3221,Z3221⟩⟩,⟨⟨Z922,Z4760,Z922,Z922⟩,⟨Z1885,(R Z5385 u102 102),Z1885,Z1885⟩,⟨(R u49 Z2598 49),Z6006,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R (R Z6834 u44 44) u108 108),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z6879,(R u1 Z9 1)⟩,⟨(R u24 Z976 24),(R (R (R Z4823 u26 26) u90 90) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1930,(R (R (R Z5423 u26 26) u87 87) u90 90),Z1930,Z1930⟩,⟨Z2665,Z6134,Z2665,Z2665⟩⟩,⟨⟨Z194,Z3697,(R Z7256 u82 82),Z194⟩,⟨(R u24 Z1192 24),(R Z4986 u76 76),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2110,(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120),Z2110,Z2110⟩,⟨Z2912,(R (R Z6330 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R Z484 u26 26),(R Z3992 u87 87),Z7650,(R Z484 u26 26)⟩,⟨Z1447,(R Z5153 u100 100),Z1447,Z1447⟩,⟨Z2339,(R (R Z5751 u96 96) u120 120),Z2339,Z2339⟩,⟨Z3110,(R (R Z6552 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4410 u26 26) u90 90) u120 120),Z7765,(R u15 Z730 15)⟩,⟨Z1735,Z5302,Z1735,Z1735⟩,⟨Z2504,Z5827,Z2504,Z2504⟩,⟨(R u127 Z3252 127),Z6670,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,(R (R Z7123 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1016,(R Z4872 u102 102),Z1016,Z1016⟩,⟨Z2010,(R (R Z5462 u87 87) u96 96),Z2010,Z2010⟩,⟨(R u49 Z2705 49),(R Z6184 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u70 Z281 70),Z3747,(R (R Z7327 u44 44) u108 108),(R u70 Z281 70)⟩,⟨(R Z1259 u26 26),(R Z5031 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2141,(R (R Z5572 u26 26) u90 90),Z2141,Z2141⟩,⟨Z2966,(R (R Z6431 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4134 u26 26) u90 90),(R (R Z7678 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1496,Z5177,Z1496,Z1496⟩,⟨Z2359,(R Z5768 u100 100),Z2359,Z2359⟩,⟨(R u127 Z3162 127),(R (R Z6583 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4554 u100 100) u102 102),Z7801,(R u79 Z752 79)⟩,⟨Z1788,(R (R Z5327 u26 26) u90 90),Z1788,Z1788⟩,⟨(R u113 Z2533 113),(R Z5857 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),Z6694,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R (R Z7153 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R Z1071 u87 87),(R Z4901 u120 120),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2036,(R (R Z5506 u87 87) u120 120),Z2036,Z2036⟩,⟨Z2761,(R Z6219 u82 82),Z2761,Z2761⟩⟩,⟨⟨(R u79 Z328 79),Z3795,(R (R Z7389 u44 44) u108 108),(R u79 Z328 79)⟩,⟨Z1369,(R Z5070 u120 120),Z1369,Z1369⟩,⟨Z2179,(R (R Z5614 u100 100) u120 120),Z2179,Z2179⟩,⟨Z3012,(R (R Z6476 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z645 79),(R Z4242 u120 120),Z7708,(R u79 Z645 79)⟩,⟨Z1535,(R Z5215 u87 87),Z1535,Z1535⟩,⟨Z2381,(R Z5788 u100 100),Z2381,Z2381⟩,⟨Z3209,(R (R Z6612 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4672,(R (R Z7836 u44 44) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1830,(R Z5365 u96 96),Z1830,Z1830⟩,⟨(R u49 Z2550 49),Z5959,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R (R (R Z6759 u44 44) u82 82) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R Z7185 u82 82),(R u65 Z130 65)⟩,⟨Z1111,(R (R Z4949 u76 76) u120 120),Z1111,Z1111⟩,⟨Z2055,(R (R Z5531 u26 26) u90 90),Z2055,Z2055⟩,⟨(R (R Z2805 u102 102) u120 120),Z6272,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3858,(R (R Z7573 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1402,(R (R (R Z5106 u26 26) u90 90) u102 102),Z1402,Z1402⟩,⟨Z2235,(R (R Z5723 u96 96) u102 102),Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R (R Z6515 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4332 u87 87) u100 100),Z7741,(R Z696 u6 6)⟩,⟨Z1629,(R Z5261 u96 96),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5805 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3225,Z6641,Z3225,Z3225⟩⟩,⟨⟨Z938,Z4777,Z938,Z938⟩,⟨Z1893,(R Z5394 u120 120),Z1893,Z1893⟩,⟨(R u49 Z2610 49),(R (R Z6012 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,Z6841,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R (R (R Z7048 u44 44) u82 82) u108 108),(R u65 Z21 65)⟩,⟨(R u24 Z981 24),(R Z4854 u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1938,(R (R (R (R Z5428 u26 26) u87 87) u90 90) u120 120),Z1938,Z1938⟩,⟨Z2670,Z6143,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z213 1),Z3704,(R Z7268 u82 82),(R u1 Z213 1)⟩,⟨(R u24 Z1197 24),(R (R Z5008 u76 76) u96 96),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2116,(R (R (R Z5553 u26 26) u90 90) u102 102),Z2116,Z2116⟩,⟨(R u49 Z2932 49),Z6342,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4014 u102 102),Z7657,(R (R Z506 u76 76) u90 90)⟩,⟨Z1471,(R Z5158 u102 102),Z1471,Z1471⟩,⟨Z2345,(R (R Z5756 u100 100) u102 102),Z2345,Z2345⟩,⟨Z3119,Z6559,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z737 15),Z4454,(R (R Z7777 u44 44) u108 108),(R u15 Z737 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5308,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2511 49),(R Z5832 u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),(R (R Z6676 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,Z7130,(R u1 Z39 1)⟩,⟨(R Z1021 u88 88),Z4878,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2019,(R (R Z5472 u87 87) u100 100),Z2019,Z2019⟩,⟨(R u113 Z2727 113),(R Z6198 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u70 Z290 70),Z3760,Z7346,(R u70 Z290 70)⟩,⟨Z1277,(R (R Z5051 u76 76) u120 120),Z1277,Z1277⟩,⟨Z2145,(R (R Z5577 u26 26) u90 90),Z2145,Z2145⟩,⟨(R Z2987 u26 26),Z6442,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),Z4164,Z7683,(R u79 Z557 79)⟩,⟨Z1502,Z5189,Z1502,Z1502⟩,⟨Z2363,(R Z5773 u100 100),Z2363,Z2363⟩,⟨(R u127 Z3166 127),Z6588,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4578 u100 100) u120 120),Z7815,(R u15 Z759 15)⟩,⟨Z1809,(R (R (R Z5331 u26 26) u90 90) u102 102),Z1809,Z1809⟩,⟨(R u113 Z2537 113),Z5862,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),Z6702,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,Z7159,(R u1 Z102 1)⟩,⟨Z1076,(R Z4915 u76 76),Z1076,Z1076⟩,⟨Z2042,(R (R Z5514 u26 26) u90 90),Z2042,Z2042⟩,⟨Z2769,(R Z6226 u82 82),Z2769,Z2769⟩⟩,⟨⟨(R u79 Z344 79),Z3813,Z7427,(R u79 Z344 79)⟩,⟨Z1376,(R (R Z5074 u26 26) u90 90),Z1376,Z1376⟩,⟨(R Z2183 u108 108),Z5688,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3016 u90 90),Z6487,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4258 u26 26) u90 90),Z7715,(R u79 Z656 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5222 u26 26) u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2390,(R Z5792 u102 102),Z2390,Z2390⟩,⟨Z3213,Z6619,Z3213,Z3213⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4700 u120 120),(R (R Z7845 u44 44) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1839 u44 44),(R (R Z5373 u100 100) u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2570 113),Z5978,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3341,Z6776,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z159,Z3671,(R Z7220 u82 82),Z159⟩,⟨(R u24 Z1130 24),(R (R (R Z4957 u76 76) u87 87) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z5535 u26 26) u90 90) u96 96),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z2814 63),Z6280,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3864,Z7615,(R u65 Z440 65)⟩,⟨Z1412,(R (R Z5110 u26 26) u90 90),Z1412,Z1412⟩,⟨(R Z2240 u108 108),(R (R Z5729 u96 96) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),Z6534,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z707,(R (R (R Z4377 u26 26) u90 90) u96 96),Z7751,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5266 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5810 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3229,Z6650,Z3229,Z3229⟩⟩,⟨⟨Z951,(R Z4789 u100 100),Z951,Z951⟩,⟨Z1911,(R Z5400 u120 120),Z1911,Z1911⟩,⟨(R u113 Z2624 113),Z6019,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,Z6849,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,Z7065,(R u65 Z25 65)⟩,⟨Z985,(R Z4858 u96 96),Z985,Z985⟩,⟨Z1977,(R (R Z5445 u87 87) u102 102),Z1977,Z1977⟩,⟨Z2688,(R (R Z6151 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3733,(R Z7276 u82 82),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1201 24),(R (R Z5013 u76 76) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2125,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2125,Z2125⟩,⟨(R u113 Z2947 113),Z6408,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4040 u120 120),Z7664,(R Z510 u90 90)⟩,⟨Z1481,(R (R Z5162 u102 102) u120 120),Z1481,Z1481⟩,⟨Z2350,(R (R Z5760 u100 100) u102 102),Z2350,Z2350⟩,⟨(R Z3123 u108 108),Z6570,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z744 79),Z4510,(R (R Z7782 u44 44) u108 108),(R u79 Z744 79)⟩,⟨Z1765,Z5312,Z1765,Z1765⟩,⟨(R u113 Z2525 113),Z5842,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R (R Z6682 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3595,Z7134,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1037,Z4883,Z1037,Z1037⟩,⟨Z2027,(R Z5481 u87 87),Z2027,Z2027⟩,⟨(R u113 Z2738 113),(R Z6207 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),Z3764,Z7362,(R (R u70 Z297 70) u102 102)⟩,⟨(R Z1285 u90 90),(R Z5062 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2155,(R (R Z5583 u26 26) u90 90),Z2155,Z2155⟩,⟨(R Z2991 u26 26),Z6454,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z588 u44 44),Z4186,(R (R Z7692 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1510,(R Z5198 u100 100),Z1510,Z1510⟩,⟨Z2367,(R Z5779 u100 100),Z2367,Z2367⟩,⟨Z3195,Z6595,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4611 u102 102) u120 120),(R (R Z7823 u44 44) u108 108),(R u15 Z764 15)⟩,⟨(R Z1815 u100 100),(R (R Z5335 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2542 49),(R Z5870 u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3296 127),Z6738,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R (R Z7165 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1081,(R (R Z4926 u76 76) u96 96),Z1081,Z1081⟩,⟨Z2046,(R (R (R Z5518 u26 26) u90 90) u120 120),Z2046,Z2046⟩,⟨Z2778,(R Z6232 u82 82),Z2778,Z2778⟩⟩,⟨⟨(R u70 Z383 70),Z3830,(R (R Z7448 u44 44) u108 108),(R u70 Z383 70)⟩,⟨Z1389,(R (R Z5091 u87 87) u96 96),Z1389,Z1389⟩,⟨Z2187,(R (R Z5713 u96 96) u100 100),Z2187,Z2187⟩,⟨(R u63 Z3023 63),Z6498,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4288,(R (R Z7724 u44 44) u108 108),(R u79 Z660 79)⟩,⟨Z1553,(R (R Z5231 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2397,(R Z5796 u102 102),Z2397,Z2397⟩,⟨Z3217,Z6626,Z3217,Z3217⟩⟩,⟨⟨Z887,(R Z4728 u120 120),Z7851,Z887⟩,⟨Z1873,(R Z5378 u100 100),Z1873,Z1873⟩,⟨(R Z2593 u82 82),Z5994,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3357,(R (R Z6824 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z165,Z3683,(R Z7241 u82 82),Z165⟩,⟨(R u24 Z1184 24),(R (R (R (R Z4968 u26 26) u76 76) u90 90) u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2086,(R (R (R (R Z5539 u26 26) u90 90) u96 96) u120 120),Z2086,Z2086⟩,⟨(R u127 Z2849 127),Z6311,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R (R Z7638 u44 44) u108 108),(R u65 Z449 65)⟩,⟨(R Z1416 u26 26),(R (R Z5138 u96 96) u100 100),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2318,(R Z5734 u96 96),Z2318,Z2318⟩,⟨(R Z3094 u44 44),Z6539,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u70 Z712 70),(R (R (R Z4384 u26 26) u90 90) u100 100),Z7755,(R u70 Z712 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5276 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2477 u44 44),(R (R Z5815 u102 102) u120 120),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3239 63),Z6658,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z966 u87 87),(R Z4807 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1919 u102 102),(R Z5412 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2635 113),(R Z6102 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,Z6860,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R (R Z6875 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z972,(R (R (R Z4817 u26 26) u90 90) u102 102),Z972,Z972⟩,⟨Z1926,(R (R (R (R Z5420 u26 26) u87 87) u90 90) u96 96),Z1926,Z1926⟩,⟨Z2655,Z6126,Z2655,Z2655⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3691,(R (R (R Z7252 u44 44) u82 82) u108 108),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1189 24),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2107,(R (R (R Z5544 u26 26) u90 90) u100 100),Z2107,Z2107⟩,⟨(R u24 Z2875 24),Z6326,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z472,Z3883,(R (R Z7647 u44 44) u108 108),Z472⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5148 u100 100) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2329,(R Z5748 u96 96),Z2329,Z2329⟩,⟨Z3101,Z6547,Z3101,Z3101⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4402 u26 26) u90 90),(R (R Z7762 u44 44) u108 108),(R u70 Z717 70)⟩,⟨Z1725,Z5291,Z1725,Z1725⟩,⟨(R Z2501 u108 108),Z5824,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3249 127),Z6666,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,Z7104,(R u65 Z30 65)⟩,⟨Z1004,(R (R Z4865 u100 100) u120 120),Z1004,Z1004⟩,⟨Z2006,(R (R Z5458 u87 87) u96 96),Z2006,Z2006⟩,⟨(R (R Z2698 u100 100) u120 120),Z6166,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3742,(R Z7288 u82 82),(R u65 Z239 65)⟩,⟨Z1248,(R (R Z5025 u76 76) u102 102),Z1248,Z1248⟩,⟨Z2134,(R (R Z5568 u26 26) u90 90),Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z6424,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4110 u76 76) u120 120),Z7671,(R u15 Z519 15)⟩,⟨Z1493,Z5172,Z1493,Z1493⟩,⟨Z2356,(R (R Z5765 u100 100) u120 120),Z2356,Z2356⟩,⟨(R u127 Z3152 127),Z6579,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4542 u96 96) u120 120),Z7792,(R u79 Z749 79)⟩,⟨Z1785,(R Z5323 u87 87),Z1785,Z1785⟩,⟨(R u113 Z2530 113),Z5849,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R (R Z6688 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,Z7145,(R u65 Z70 65)⟩,⟨Z1057,Z4894,Z1057,Z1057⟩,⟨Z2032,(R (R Z5496 u87 87) u120 120),Z2032,Z2032⟩,⟨Z2750,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z315 15),Z3774,Z7380,(R u15 Z315 15)⟩,⟨Z1355,Z5067,Z1355,Z1355⟩,⟨Z2170,(R (R Z5608 u100 100) u102 102),Z2170,Z2170⟩,⟨Z3003,(R (R Z6473 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z621 15),(R Z4210 u96 96),Z7702,(R u15 Z621 15)⟩,⟨(R Z1522 u26 26),(R Z5210 u87 87),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2377,(R Z5785 u100 100),Z2377,Z2377⟩,⟨Z3201,Z6608,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z788 79),Z4658,Z7830,(R u79 Z788 79)⟩,⟨Z1824,Z5350,Z1824,Z1824⟩,⟨(R u49 Z2547 49),Z5947,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3322,(R Z6752 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R Z7177 u82 82),(R u65 Z127 65)⟩,⟨(R u24 Z1091 24),(R (R (R Z4938 u26 26) u76 76) u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2051,(R (R Z5525 u26 26) u90 90),Z2051,Z2051⟩,⟨(R (R Z2802 u102 102) u120 120),Z6260,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R Z404 u88 88),Z3848,(R (R Z7474 u44 44) u108 108),(R Z404 u88 88)⟩,⟨Z1399,(R (R Z5103 u26 26) u90 90),Z1399,Z1399⟩,⟨(R Z2214 u44 44),(R (R Z5719 u96 96) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),Z6511,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z690,(R (R (R Z4316 u26 26) u87 87) u90 90),Z7734,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5255 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3222,(R (R Z6635 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨Z926,Z4762,Z926,Z926⟩,⟨Z1886,(R Z5386 u102 102),Z1886,Z1886⟩,⟨(R u49 Z2607 49),Z6007,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3420,Z6835,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,Z6882,(R u1 Z18 1)⟩,⟨(R u24 Z977 24),Z4833,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1932,(R (R (R Z5424 u26 26) u87 87) u90 90),Z1932,Z1932⟩,⟨Z2666,Z6138,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z206 1),Z3699,(R Z7258 u82 82),(R u1 Z206 1)⟩,⟨(R u24 Z1193 24),(R (R Z5005 u76 76) u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2112,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2112,Z2112⟩,⟨(R u49 Z2920 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z3994 u26 26) u90 90),Z7651,(R Z485 u26 26)⟩,⟨Z1452,(R (R Z5154 u100 100) u120 120),Z1452,Z1452⟩,⟨Z2342,(R (R Z5753 u100 100) u102 102),Z2342,Z2342⟩,⟨Z3112,Z6554,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4412 u26 26) u90 90) u120 120),Z7766,(R u15 Z731 15)⟩,⟨Z1736,(R Z5304 u120 120),Z1736,Z1736⟩,⟨(R Z2505 u108 108),(R Z5829 u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3253 127),Z6672,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7124,Z35⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4873 u102 102) u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2013,(R (R (R Z5464 u87 87) u100 100) u102 102),Z2013,Z2013⟩,⟨(R u49 Z2706 49),(R Z6190 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u70 Z284 70),Z3756,Z7329,(R u70 Z284 70)⟩,⟨(R Z1260 u26 26),(R (R Z5033 u76 76) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2142,(R (R Z5573 u26 26) u90 90),Z2142,Z2142⟩,⟨Z2968,(R (R Z6432 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z551 79),Z4142,(R (R Z7679 u44 44) u108 108),(R u79 Z551 79)⟩,⟨Z1497,Z5183,Z1497,Z1497⟩,⟨Z2360,(R Z5769 u100 100),Z2360,Z2360⟩,⟨(R u127 Z3163 127),(R (R Z6584 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4556 u100 100) u102 102),(R (R Z7808 u44 44) u108 108),(R u79 Z754 79)⟩,⟨Z1789,(R (R Z5328 u26 26) u90 90),Z1789,Z1789⟩,⟨(R u113 Z2534 113),Z5859,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),Z6695,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z7155,(R u1 Z92 1)⟩,⟨(R Z1072 u87 87),(R Z4904 u76 76),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2038,(R (R Z5509 u26 26) u90 90),Z2038,Z2038⟩,⟨Z2765,(R Z6220 u82 82),Z2765,Z2765⟩⟩,⟨⟨(R u79 Z331 79),Z3799,Z7416,(R u79 Z331 79)⟩,⟨Z1370,Z5071,Z1370,Z1370⟩,⟨Z2180,(R Z5621 u102 102),Z2180,Z2180⟩,⟨(R Z3013 u90 90),Z6478,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4244 u120 120),Z7710,(R u79 Z646 79)⟩,⟨Z1536,(R Z5218 u87 87),Z1536,Z1536⟩,⟨Z2384,(R Z5789 u102 102),Z2384,Z2384⟩,⟨Z3210,Z6615,Z3210,Z3210⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4684 u120 120),Z7839,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1831,(R Z5369 u96 96),Z1831,Z1831⟩,⟨(R u49 Z2551 49),(R Z5962 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R Z6761 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3665,(R Z7191 u82 82),Z139⟩,⟨(R u70 Z1112 70),(R Z4950 u76 76),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2065,(R (R (R (R Z5532 u26 26) u90 90) u96 96) u100 100),Z2065,Z2065⟩,⟨Z2806,(R (R Z6274 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),Z3860,(R (R Z7592 u44 44) u108 108),(R u1 Z426 1)⟩,⟨Z1403,(R (R Z5107 u26 26) u90 90),Z1403,Z1403⟩,⟨(R Z2236 u108 108),(R Z5725 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),Z6518,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4354 u87 87),(R (R Z7743 u44 44) u108 108),(R Z697 u6 6)⟩,⟨Z1659,(R Z5263 u96 96),Z1659,Z1659⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5806 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3226,Z6642,Z3226,Z3226⟩⟩,⟨⟨Z939,Z4779,Z939,Z939⟩,⟨Z1894,Z5395,Z1894,Z1894⟩,⟨(R u113 Z2621 113),Z6014,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3437,(R (R Z6843 u44 44) u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7057,(R u65 Z22 65)⟩,⟨(R u24 Z982 24),(R Z4855 u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1941,(R (R (R Z5429 u26 26) u87 87) u90 90),Z1941,Z1941⟩,⟨Z2671,Z6146,Z2671,Z2671⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3706,(R Z7270 u82 82),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u24 Z1198 24),(R (R (R Z5009 u76 76) u96 96) u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2119,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2119,Z2119⟩,⟨(R u113 Z2940 113),Z6346,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4022,Z7660,(R Z507 u76 76)⟩,⟨Z1478,(R Z5159 u102 102),Z1478,Z1478⟩,⟨Z2347,(R (R Z5757 u100 100) u102 102),Z2347,Z2347⟩,⟨(R Z3120 u108 108),Z6562,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4470 u96 96),Z7779,(R u15 Z741 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5309,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2514 49),(R Z5835 u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R (R Z6678 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,Z7131,(R u1 Z43 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4879,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2022,(R (R Z5477 u87 87) u102 102),Z2022,Z2022⟩,⟨(R u113 Z2731 113),(R Z6202 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u70 Z294 70),Z3761,Z7350,(R u70 Z294 70)⟩,⟨Z1280,(R Z5058 u87 87),Z1280,Z1280⟩,⟨Z2146,(R (R (R Z5578 u26 26) u90 90) u120 120),Z2146,Z2146⟩,⟨(R Z2988 u26 26),Z6444,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z562 u76 76),Z4174,Z7687,(R Z562 u76 76)⟩,⟨Z1503,(R Z5190 u120 120),Z1503,Z1503⟩,⟨Z2364,(R Z5774 u100 100),Z2364,Z2364⟩,⟨Z3177,Z6590,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4580 u100 100) u120 120),(R (R Z7818 u44 44) u108 108),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),(R (R Z5332 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2538 113),(R Z5863 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),Z6703,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,Z7162,(R u1 Z103 1)⟩,⟨(R u24 Z1077 24),(R Z4917 u76 76),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2043,(R (R Z5515 u26 26) u90 90),Z2043,Z2043⟩,⟨Z2773,(R Z6227 u82 82),Z2773,Z2773⟩⟩,⟨⟨Z353,Z3817,(R (R Z7429 u44 44) u108 108),Z353⟩,⟨Z1381,(R Z5077 u96 96),Z1381,Z1381⟩,⟨(R Z2184 u108 108),(R (R (R Z5708 u96 96) u100 100) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3017 u90 90),Z6490,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4259 u26 26) u90 90),Z7716,(R u79 Z657 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z5224 u26 26) u90 90) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2393,(R (R Z5793 u102 102) u120 120),Z2393,Z2393⟩,⟨Z3214,Z6622,Z3214,Z3214⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4710 u120 120),(R (R Z7846 u44 44) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1840 u44 44),(R Z5375 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2572 113),Z5982,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3347,(R (R Z6788 u44 44) u108 108),Z3347,Z3347⟩⟩⟩,⟨⟨⟨Z161,Z3672,(R Z7231 u82 82),Z161⟩,⟨(R u24 Z1132 24),(R (R Z4962 u76 76) u87 87),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z5536 u26 26) u90 90) u96 96),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z2815 63),Z6298,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3866,Z7616,(R u65 Z441 65)⟩,⟨Z1413,(R (R Z5111 u26 26) u90 90),Z1413,Z1413⟩,⟨Z2241,(R Z5730 u96 96),Z2241,Z2241⟩,⟨Z3071,Z6535,Z3071,Z3071⟩⟩,⟨⟨(R u70 Z708 70),(R (R (R Z4378 u26 26) u90 90) u96 96),Z7752,(R u70 Z708 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5267 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2454,(R (R Z5811 u102 102) u120 120),Z2454,Z2454⟩,⟨(R u63 Z3233 63),(R (R Z6654 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z952,(R (R (R Z4799 u26 26) u87 87) u90 90),Z952,Z952⟩,⟨Z1912,Z5404,Z1912,Z1912⟩,⟨(R u113 Z2632 113),Z6022,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3454,(R (R Z6851 u44 44) u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,Z7066,(R u65 Z26 65)⟩,⟨Z986,(R (R Z4859 u100 100) u102 102),Z986,Z986⟩,⟨Z1978,(R (R Z5451 u87 87) u120 120),Z1978,Z1978⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6152 u44 44) u108 108),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R Z7277 u82 82),(R u65 Z232 65)⟩,⟨(R u24 Z1202 24),(R (R Z5017 u76 76) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2128,(R (R Z5559 u26 26) u90 90),Z2128,Z2128⟩,⟨(R u113 Z2952 113),Z6410,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4066 u26 26) u76 76) u90 90),Z7665,(R (R Z511 u76 76) u90 90)⟩,⟨Z1483,(R Z5164 u102 102),Z1483,Z1483⟩,⟨Z2351,(R Z5761 u100 100),Z2351,Z2351⟩,⟨(R u63 Z3127 63),Z6571,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4511,(R (R Z7787 u44 44) u108 108),(R u79 Z745 79)⟩,⟨Z1770,(R (R (R Z5313 u26 26) u87 87) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2526 113),Z5843,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3262 127),(R (R Z6683 u44 44) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,Z7135,(R u65 Z63 65)⟩,⟨Z1038,Z4884,Z1038,Z1038⟩,⟨Z2028,(R Z5486 u87 87),Z2028,Z2028⟩,⟨(R u113 Z2739 113),(R Z6210 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z3765,(R (R Z7365 u44 44) u108 108),(R (R u70 Z298 70) u102 102)⟩,⟨(R Z1286 u90 90),(R Z5063 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2156,(R (R (R Z5584 u26 26) u90 90) u120 120),Z2156,Z2156⟩,⟨Z2992,Z6458,Z2992,Z2992⟩⟩,⟨⟨(R Z590 u44 44),(R Z4194 u87 87),Z7693,(R Z590 u44 44)⟩,⟨Z1514,Z5204,Z1514,Z1514⟩,⟨Z2368,(R (R Z5780 u100 100) u120 120),Z2368,Z2368⟩,⟨Z3196,Z6598,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z765 15),Z4622,(R (R Z7824 u44 44) u108 108),(R u15 Z765 15)⟩,⟨Z1817,(R (R Z5336 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u49 Z2543 49),(R Z5886 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6739,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R (R Z7166 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1083,(R (R Z4927 u76 76) u100 100),Z1083,Z1083⟩,⟨Z2047,(R (R Z5519 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2788,Z6236,Z2788,Z2788⟩⟩,⟨⟨(R u70 Z390 70),Z3831,(R (R Z7463 u44 44) u108 108),(R u70 Z390 70)⟩,⟨Z1390,(R (R Z5092 u87 87) u100 100),Z1390,Z1390⟩,⟨(R Z2188 u108 108),(R (R (R Z5714 u96 96) u100 100) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3024 63),Z6503,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z669,Z4296,(R (R Z7725 u44 44) u108 108),Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2398 u102 102),(R Z5797 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3218,Z6628,Z3218,Z3218⟩⟩,⟨⟨(R Z888 u26 26),(R Z4745 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1874,(R (R Z5379 u100 100) u120 120),Z1874,Z1874⟩,⟨Z2594,Z5998,Z2594,Z2594⟩,⟨Z3359,Z6826,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z173,Z3684,(R (R (R Z7243 u44 44) u82 82) u108 108),Z173⟩,⟨(R u24 Z1185 24),(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2095,(R (R (R Z5540 u26 26) u90 90) u96 96),Z2095,Z2095⟩,⟨(R (R Z2855 u87 87) u120 120),Z6312,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3878,Z7639,(R u65 Z450 65)⟩,⟨Z1429,(R (R Z5139 u96 96) u102 102),Z1429,Z1429⟩,⟨Z2319,(R (R Z5735 u96 96) u120 120),Z2319,Z2319⟩,⟨(R Z3095 u44 44),Z6542,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z713,(R (R (R Z4388 u26 26) u90 90) u102 102),Z7758,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5278 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2478,Z5817,Z2478,Z2478⟩,⟨(R u63 Z3241 63),Z6659,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z967,(R Z4809 u87 87),Z967,Z967⟩,⟨(R Z1920 u102 102),Z5413,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2636 113),(R Z6103 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3462,(R (R Z6864 u44 44) u108 108),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R (R Z6876 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z973,(R (R Z4819 u26 26) u90 90),Z973,Z973⟩,⟨Z1927,(R (R (R (R Z5421 u26 26) u87 87) u90 90) u100 100),Z1927,Z1927⟩,⟨Z2658,Z6130,Z2658,Z2658⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3694,(R Z7253 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1190 24),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2108,(R (R (R Z5546 u26 26) u90 90) u100 100),Z2108,Z2108⟩,⟨(R u24 Z2878 24),Z6327,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z480 u26 26),Z3885,Z7648,(R Z480 u26 26)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5149 u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2330,(R Z5749 u96 96),Z2330,Z2330⟩,⟨Z3106,(R (R Z6550 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z720,(R (R Z4404 u26 26) u90 90),Z7763,Z720⟩,⟨Z1733,(R Z5295 u120 120),Z1733,Z1733⟩,⟨(R Z2502 u108 108),(R Z5825 u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3250 127),Z6667,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,(R (R Z7113 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z1005,(R Z4870 u102 102),Z1005,Z1005⟩,⟨Z2007,(R (R Z5460 u87 87) u96 96),Z2007,Z2007⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6174 u82 82),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u70 Z275 70),Z3745,(R Z7292 u82 82),(R u70 Z275 70)⟩,⟨Z1251,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1251,Z1251⟩,⟨Z2135,(R (R (R Z5569 u26 26) u90 90) u120 120),Z2135,Z2135⟩,⟨Z2961,Z6426,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z529 15),Z4121,Z7672,(R u15 Z529 15)⟩,⟨Z1494,Z5173,Z1494,Z1494⟩,⟨Z2357,(R Z5766 u100 100),Z2357,Z2357⟩,⟨(R u127 Z3153 127),Z6580,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4544 u96 96) u120 120),(R (R Z7798 u44 44) u108 108),(R u79 Z750 79)⟩,⟨Z1786,(R (R Z5324 u87 87) u120 120),Z1786,Z1786⟩,⟨(R u113 Z2531 113),Z5853,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),Z6690,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z7148,Z88⟩,⟨Z1058,(R Z4895 u120 120),Z1058,Z1058⟩,⟨Z2033,(R (R Z5503 u87 87) u120 120),Z2033,Z2033⟩,⟨Z2753,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z318 15),Z3793,Z7381,(R u15 Z318 15)⟩,⟨Z1356,Z5068,Z1356,Z1356⟩,⟨Z2171,(R Z5610 u100 100),Z2171,Z2171⟩,⟨Z3005,(R (R Z6474 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z622 15),(R Z4212 u96 96),Z7705,(R u15 Z622 15)⟩,⟨(R Z1525 u26 26),(R (R Z5211 u87 87) u96 96),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2378,(R (R Z5786 u100 100) u120 120),Z2378,Z2378⟩,⟨Z3203,(R (R Z6610 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z793 79),Z4660,(R (R Z7834 u44 44) u108 108),(R u79 Z793 79)⟩,⟨Z1825,(R (R Z5363 u96 96) u100 100),Z1825,Z1825⟩,⟨(R u49 Z2548 49),Z5951,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R Z6753 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R Z7181 u82 82),(R u65 Z128 65)⟩,⟨Z1094,(R Z4939 u76 76),Z1094,Z1094⟩,⟨Z2052,(R (R Z5528 u26 26) u90 90),Z2052,Z2052⟩,⟨(R (R Z2803 u102 102) u120 120),Z6264,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z406,Z3849,(R (R Z7480 u44 44) u108 108),Z406⟩,⟨Z1400,(R (R (R Z5104 u26 26) u90 90) u96 96),Z1400,Z1400⟩,⟨Z2229,(R (R Z5721 u96 96) u102 102),Z2229,Z2229⟩,⟨(R u127 Z3050 127),Z6512,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z694,(R (R Z4328 u87 87) u96 96),(R (R Z7736 u44 44) u108 108),Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5258 u96 96) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5803 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3223,(R (R Z6636 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨Z934,(R Z4769 u87 87),Z934,Z934⟩,⟨Z1891,(R (R Z5387 u102 102) u120 120),Z1891,Z1891⟩,⟨(R u49 Z2608 49),(R (R Z6010 u44 44) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3432,Z6836,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7043 u82 82),(R u65 Z19 65)⟩,⟨Z978,(R (R Z4849 u96 96) u100 100),Z978,Z978⟩,⟨Z1935,(R (R (R Z5426 u26 26) u87 87) u90 90),Z1935,Z1935⟩,⟨Z2667,Z6139,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z207 1),Z3701,(R (R (R Z7260 u44 44) u82 82) u108 108),(R u1 Z207 1)⟩,⟨(R u24 Z1195 24),(R (R Z5006 u76 76) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2113,(R (R (R Z5551 u26 26) u90 90) u102 102),Z2113,Z2113⟩,⟨(R u49 Z2921 49),Z6334,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z492,(R Z4008 u96 96),Z7653,Z492⟩,⟨Z1464,(R Z5156 u100 100),Z1464,Z1464⟩,⟨Z2343,(R (R Z5754 u100 100) u102 102),Z2343,Z2343⟩,⟨Z3115,Z6555,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4418 u26 26) u90 90),Z7768,(R u15 Z732 15)⟩,⟨Z1737,Z5306,Z1737,Z1737⟩,⟨(R u49 Z2509 49),Z5830,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R (R Z6674 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,Z7128,(R u1 Z37 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4876,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2015,(R (R Z5469 u87 87) u100 100),Z2015,Z2015⟩,⟨(R u49 Z2707 49),(R Z6194 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u70 Z285 70),Z3758,Z7336,(R u70 Z285 70)⟩,⟨Z1273,(R Z5036 u76 76),Z1273,Z1273⟩,⟨Z2143,(R (R (R Z5574 u26 26) u90 90) u120 120),Z2143,Z2143⟩,⟨Z2977,Z6434,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z555 79),(R Z4146 u96 96),(R (R Z7680 u44 44) u108 108),(R u79 Z555 79)⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨Z2361,(R Z5770 u100 100),Z2361,Z2361⟩,⟨(R u127 Z3164 127),Z6586,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4570 u100 100),(R (R Z7809 u44 44) u108 108),(R u79 Z757 79)⟩,⟨Z1791,(R (R (R Z5329 u26 26) u90 90) u96 96),Z1791,Z1791⟩,⟨(R u113 Z2535 113),(R Z5860 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),Z6698,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z7156,(R u1 Z100 1)⟩,⟨Z1074,(R (R (R Z4907 u26 26) u76 76) u90 90),Z1074,Z1074⟩,⟨Z2039,(R (R (R Z5510 u26 26) u90 90) u96 96),Z2039,Z2039⟩,⟨Z2767,(R Z6222 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z335 79),Z3800,(R (R Z7418 u44 44) u108 108),(R u79 Z335 79)⟩,⟨Z1371,Z5072,Z1371,Z1371⟩,⟨Z2181,(R (R Z5622 u102 102) u120 120),Z2181,Z2181⟩,⟨(R Z3014 u90 90),Z6482,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4256 u87 87),(R (R Z7713 u44 44) u108 108),(R u79 Z647 79)⟩,⟨Z1546,(R (R Z5219 u87 87) u120 120),Z1546,Z1546⟩,⟨Z2386,(R Z5790 u102 102),Z2386,Z2386⟩,⟨Z3211,Z6616,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4694,(R (R Z7843 u44 44) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1834,(R (R Z5370 u96 96) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2568 113),(R Z5963 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3328,Z6768,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3666,(R Z7195 u82 82),Z141⟩,⟨(R u70 Z1122 70),(R (R (R (R Z4952 u26 26) u76 76) u87 87) u90 90),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R (R Z5533 u26 26) u90 90) u96 96) u102 102),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z2808 63),(R (R Z6275 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R (R Z7600 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1404,(R (R Z5108 u26 26) u90 90),Z1404,Z1404⟩,⟨(R Z2237 u108 108),(R Z5726 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),Z6522,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4360 u87 87) u120 120),(R (R Z7749 u44 44) u108 108),(R u70 Z702 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5264 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5807 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3227,Z6643,Z3227,Z3227⟩⟩,⟨⟨Z940,Z4783,Z940,Z940⟩,⟨Z1896,Z5398,Z1896,Z1896⟩,⟨(R u113 Z2622 113),Z6015,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3439,Z6845,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z7061,(R u65 Z23 65)⟩,⟨(R u24 Z983 24),(R (R Z4856 u96 96) u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1946 u6 6),(R (R (R Z5430 u26 26) u87 87) u90 90),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2673,Z6147,Z2673,Z2673⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3716,(R (R (R Z7273 u44 44) u82 82) u108 108),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u24 Z1199 24),(R (R Z5011 u76 76) u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2121,(R (R (R Z5555 u26 26) u90 90) u102 102),Z2121,Z2121⟩,⟨(R u113 Z2943 113),Z6402,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4024,(R (R Z7662 u44 44) u108 108),(R (R Z508 u76 76) u90 90)⟩,⟨Z1479,(R Z5160 u102 102),Z1479,Z1479⟩,⟨Z2348,(R (R (R Z5758 u100 100) u102 102) u120 120),Z2348,Z2348⟩,⟨(R Z3121 u108 108),Z6563,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z742 79),Z4498,Z7780,(R u79 Z742 79)⟩,⟨(R Z1762 u100 100),(R Z5310 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2515 49),(R Z5836 u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R (R Z6679 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R (R Z7132 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1023,Z4881,Z1023,Z1023⟩,⟨Z2024,(R (R (R Z5478 u87 87) u102 102) u120 120),Z2024,Z2024⟩,⟨(R u113 Z2732 113),(R Z6203 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z3762,Z7355,(R (R u70 Z295 70) u102 102)⟩,⟨(R Z1282 u90 90),(R (R Z5059 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2153,(R (R Z5580 u26 26) u90 90),Z2153,Z2153⟩,⟨(R Z2989 u26 26),Z6446,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z567,Z4176,Z7689,Z567⟩,⟨Z1504,(R Z5193 u87 87),Z1504,Z1504⟩,⟨Z2365,(R Z5775 u100 100),Z2365,Z2365⟩,⟨Z3188,Z6591,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z761 15),(R Z4606 u102 102),Z7820,(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),(R (R Z5333 u26 26) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2540 113),Z5865,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3291 127),Z6706,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R (R Z7163 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u24 Z1078 24),(R (R Z4922 u76 76) u87 87),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2044,(R (R Z5516 u26 26) u90 90),Z2044,Z2044⟩,⟨Z2775,(R Z6228 u82 82),Z2775,Z2775⟩⟩,⟨⟨(R u24 Z372 24),Z3823,Z7437,(R u24 Z372 24)⟩,⟨Z1382,(R Z5085 u120 120),Z1382,Z1382⟩,⟨(R Z2185 u108 108),(R (R Z5709 u96 96) u100 100),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,Z6494,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4260 u26 26) u90 90),Z7717,(R u79 Z658 79)⟩,⟨(R Z1550 u96 96),(R (R (R Z5225 u26 26) u90 90) u100 100),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z2395 u102 102),(R Z5794 u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3215,Z6623,Z3215,Z3215⟩⟩,⟨⟨(R Z885 u26 26),Z4714,(R (R Z7847 u44 44) u108 108),(R Z885 u26 26)⟩,⟨(R Z1843 u44 44),(R Z5376 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2573 113),Z5990,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3351,Z6790,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z162,Z3680,(R (R (R Z7233 u44 44) u82 82) u108 108),Z162⟩,⟨(R u24 Z1133 24),(R (R (R Z4963 u76 76) u87 87) u120 120),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2083,(R (R (R Z5537 u26 26) u90 90) u96 96),Z2083,Z2083⟩,⟨(R u63 Z2826 63),Z6300,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R (R Z7624 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1414,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1414,Z1414⟩,⟨Z2295,(R Z5731 u96 96),Z2295,Z2295⟩,⟨Z3075,Z6536,Z3075,Z3075⟩⟩,⟨⟨Z710,(R (R (R Z4379 u26 26) u90 90) u96 96),Z7753,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5270 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2468,(R Z5813 u102 102),Z2468,Z2468⟩,⟨(R u63 Z3235 63),(R (R Z6655 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z964 u87 87),(R (R Z4802 u87 87) u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1913,Z5406,Z1913,Z1913⟩,⟨(R u113 Z2633 113),Z6023,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,Z6853,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,Z7071,(R u65 Z27 65)⟩,⟨(R u24 Z987 24),(R Z4861 u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2001,(R (R (R Z5454 u87 87) u96 96) u100 100),Z2001,Z2001⟩,⟨(R Z2695 u120 120),Z6154,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R (R (R Z7283 u44 44) u82 82) u108 108),(R u65 Z233 65)⟩,⟨(R u24 Z1205 24),(R (R (R Z5018 u76 76) u100 100) u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2130,(R (R Z5561 u26 26) u90 90),Z2130,Z2130⟩,⟨(R u113 Z2953 113),Z6414,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,(R (R (R Z4068 u26 26) u76 76) u90 90),Z7666,Z512⟩,⟨Z1490,Z5166,Z1490,Z1490⟩,⟨Z2352,(R Z5762 u100 100),Z2352,Z2352⟩,⟨(R u63 Z3128 63),Z6572,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4514 u96 96) u100 100),(R (R Z7788 u44 44) u108 108),(R u79 Z746 79)⟩,⟨Z1773,(R (R Z5316 u87 87) u96 96),Z1773,Z1773⟩,⟨(R u113 Z2527 113),(R Z5844 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R (R Z6684 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3602,Z7136,(R u65 Z65 65)⟩,⟨Z1045,(R Z4891 u120 120),Z1045,Z1045⟩,⟨Z2029,(R Z5487 u87 87),Z2029,Z2029⟩,⟨(R u113 Z2743 113),(R Z6211 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),Z3767,Z7370,(R (R u70 Z299 70) u102 102)⟩,⟨Z1287,(R Z5064 u102 102),Z1287,Z1287⟩,⟨Z2167,(R (R (R Z5585 u26 26) u90 90) u120 120),Z2167,Z2167⟩,⟨Z2994,Z6466,Z2994,Z2994⟩⟩,⟨⟨Z618,(R Z4196 u87 87),Z7695,Z618⟩,⟨Z1515,(R Z5205 u120 120),Z1515,Z1515⟩,⟨Z2369,(R Z5781 u100 100),Z2369,Z2369⟩,⟨Z3197,Z6603,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z767 15),Z4626,(R (R Z7825 u44 44) u108 108),(R u15 Z767 15)⟩,⟨Z1819,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2544 49),Z5915,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,(R (R Z6743 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z7168,(R u65 Z117 65)⟩,⟨Z1085,(R (R Z4934 u76 76) u120 120),Z1085,Z1085⟩,⟨Z2048,(R (R Z5520 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2797,Z6244,Z2797,Z2797⟩⟩,⟨⟨(R u70 Z392 70),Z3842,(R (R Z7469 u44 44) u108 108),(R u70 Z392 70)⟩,⟨Z1392,(R Z5098 u87 87),Z1392,Z1392⟩,⟨Z2189,(R (R Z5715 u96 96) u100 100),Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z6506,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z671,(R Z4302 u120 120),Z7728,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5234 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2399 u102 102),(R Z5798 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3219,Z6630,Z3219,Z3219⟩⟩,⟨⟨(R Z889 u26 26),(R Z4746 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1879,(R Z5380 u100 100),Z1879,Z1879⟩,⟨(R u49 Z2596 49),Z5999,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3412,Z6830,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z179,Z3686,(R Z7245 u82 82),Z179⟩,⟨(R u24 Z1186 24),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2096,(R (R (R Z5541 u26 26) u90 90) u96 96),Z2096,Z2096⟩,⟨Z2871,Z6314,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z452 65),Z3879,Z7643,(R u65 Z452 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5144 u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2326,(R (R Z5740 u96 96) u120 120),Z2326,Z2326⟩,⟨(R Z3096 u44 44),Z6543,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4394 u26 26) u90 90),(R (R Z7759 u44 44) u108 108),(R u70 Z714 70)⟩,⟨Z1712,(R (R Z5282 u102 102) u120 120),Z1712,Z1712⟩,⟨(R Z2479 u44 44),Z5818,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3242 63),Z6660,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z4810 u87 87) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1922 u102 102),Z5414,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2645,Z6110,Z2645,Z2645⟩,⟨Z3465,Z6866,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29788 ok29788)
