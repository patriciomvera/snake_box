import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s21880 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008918476381487120) (lf 90117) (lf 90117)) (node (lf 12550758539) (lf 1080983770759037018) (lf 12550758539) (lf 12550758539)) (node (lf 1843423) (lf 90165859352588) (lf 1843423) (lf 1843423)) (lf 3162443)) (node (node (lf 2885902347) (lf 123153624596504) (lf 2885902347) (lf 2885902347)) (node (lf 35737953542169) (lf 122610311200780) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925227) (lf 7748461263454904713252) (lf 1925227) (lf 1925227)) (lf 112161125957648)) (node (node (lf 14429642887) (lf 13422297128) (lf 14429642887) (lf 14429642887)) (node (lf 7896134315035445444742) (lf 105014769516586) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577798329) (lf 990889780731117618) (lf 16577798329) (lf 16577798329)) (lf 1080959579020197934)) (node (node (lf 8191210140627507527822) (lf 13691224116) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698602707) (lf 1044946177043005514) (lf 14698602707) (lf 14698602707)) (lf 3326217) (lf 981902379597906006))) (node (node (node (lf 1335435) (lf 13690535960) (lf 1335435) (lf 1335435)) (node (lf 16040452263) (lf 123158993535072) (lf 16040452263) (lf 16040452263)) (node (lf 876645) (lf 6789140490831622602772) (lf 876645) (lf 876645)) (lf 3391835)) (node (node (lf 5301985295) (lf 112160655441948) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026805) (lf 1004411578487455764) (lf 35738222026805) (lf 35738222026805)) (node (lf 1941613) (lf 909817290588504100) (lf 1941613) (lf 1941613)) (lf 13691805720)) (node (node (lf 3959660571) (lf 119860458373160) (lf 3959660571) (lf 3959660571)) (node (lf 12175328519691862294538) (lf 1004411580500721714) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68726792364093) (lf 1044936275599753272) (lf 68726792364093) (lf 68726792364093)) (lf 100066497888310)) (node (node (lf 1335331) (lf 112162668806202) (lf 1335331) (lf 1335331)) (node (lf 135804116164807) (lf 6124985639985762959368) (lf 135804116164807) (lf 135804116164807)) (lf 3490077) (lf 109960826650640))) (node (node (node (lf 10000343173) (lf 109963377033240) (lf 10000343173) (lf 10000343173)) (node (lf 33538930286643) (lf 860285394489851912) (lf 33538930286643) (lf 33538930286643)) (node (lf 7047258181) (lf 7748461254658811691028) (lf 7047258181) (lf 7047258181)) (lf 3228009)) (node (node (lf 3422724115) (lf 85770228989980) (lf 3422724115) (lf 3422724115)) (node (lf 1564847) (lf 105014366797860) (lf 1564847) (lf 1564847)) (node (lf 16175194343) (lf 8560118003799113007142) (lf 16175194343) (lf 16175194343)) (lf 89620667170844)) (node (node (lf 51129237020685) (lf 112161863401518) (lf 51129237020685) (lf 51129237020685)) (node (lf 15839371466) (lf 1004418177973239864) (lf 15839371466) (lf 15839371466)) (node (lf 2056439) (lf 111056580591684) (lf 2056439) (lf 2056439)) (lf 117660831105088)) (node (node (lf 30239724216359) (lf 113263388508224) (lf 30239724216359) (lf 30239724216359)) (node (lf 104576584825608357357895706) (lf 6789167505832317108232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424553) (lf 702640715028725776))) (node (node (node (lf 1122313) (lf 13422788632) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 105014366601228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577781927) (lf 990873288056700948) (lf 16577781927) (lf 16577781927)) (lf 3375485)) (node (node (lf 29139004465157) (lf 1080949680798302236) (lf 29139004465157) (lf 29139004465157)) (node (lf 1459221259480481796) (lf 1004400584578973734) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194345) (lf 828755795830571050) (lf 16175194345) (lf 16175194345)) (lf 13691543592)) (node (node (lf 516111) (lf 113254932676660) (lf 516111) (lf 516111)) (node (lf 8781650092016033906830) (lf 122609103093828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2105585) (lf 123158725681248)) (node (node (lf 57727112241161) (lf 113263389507662) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101305051) (lf 74772696760328) (lf 15101305051) (lf 15101305051)) (lf 3440961) (lf 79173159125008)))) (node (node (node (node (lf 155659) (lf 85765396856856) (lf 155659) (lf 155659)) (node (lf 1941675) (lf 131954818121840) (lf 1941675) (lf 1941675)) (node (lf 1843297) (lf 91264028819468) (lf 1843297) (lf 1843297)) (lf 3293515)) (node (node (lf 13624369291) (lf 85766202261532) (lf 13624369291) (lf 13624369291)) (node (lf 1531963) (lf 1004392886789505044) (lf 1531963) (lf 1531963)) (node (lf 8255266891) (lf 8707691955289546227748) (lf 8255266891) (lf 8255266891)) (lf 89619862355984)) (node (node (lf 31337759285257) (lf 119852807749672) (lf 31337759285257) (lf 31337759285257)) (node (lf 128106595147913) (lf 1004418177033715754) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248886969) (lf 909828284765143096) (lf 17248886969) (lf 17248886969)) (lf 13423370292)) (node (node (lf 4362346525) (lf 1080983764853276724) (lf 4362346525) (lf 4362346525)) (node (lf 14832787605) (lf 1004423677276291154) (lf 14832787605) (lf 14832787605)) (lf 3293453) (lf 117660831416406))) (node (node (node (lf 7158066364012550996100) (lf 8321826840) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974417) (lf 105015709261880) (lf 1974417) (lf 1974417)) (node (lf 942183) (lf 6789149498030877360148) (lf 942183) (lf 942183)) (lf 3539291)) (node (node (lf 13892706443) (lf 918834390011133980) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860085) (lf 1004423673115541524) (lf 68723570860085) (lf 68723570860085)) (node (lf 1639378441399517284) (lf 6789167522324991524902) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 119859854393368)) (node (node (lf 10537361555) (lf 963883575726948392) (lf 10537361555) (lf 10537361555)) (node (lf 120410282221707) (lf 1004423675128807474) (lf 120410282221707) (lf 120410282221707)) (node (lf 114852675792889672121417788) (lf 5906137148) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 112162669617210)) (node (node (lf 417827) (lf 1080973874214862906) (lf 417827) (lf 417827)) (node (lf 1108007568553951382) (lf 8559955857719852957704) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3440927) (lf 1008885487810838544))) (node (node (node (lf 2617319431) (lf 102262903357464) (lf 2617319431) (lf 2617319431)) (node (lf 33538661834773) (lf 105012487749640) (lf 33538661834773) (lf 33538661834773)) (node (lf 6778560549) (lf 8707691946493453205524) (lf 6778560549) (lf 6778560549)) (lf 3244397)) (node (node (lf 5570453523) (lf 981894680399265820) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705601568) (lf 1004411579561197604) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943791) (lf 91265371176998) (lf 16040943791) (lf 16040943791)) (lf 963877533110681628)) (node (node (lf 85837127663781805736280076) (lf 963882482120966190) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1695823) (lf 12818350140) (lf 1695823) (lf 1695823)) (node (lf 2023663) (lf 1062977062656868420) (lf 2023663) (lf 2023663)) (lf 123158389325888)) (node (node (lf 100617059360903) (lf 131955086458944) (lf 100617059360903) (lf 100617059360903)) (node (lf 138003407855819) (lf 801715506368626696) (lf 138003407855819) (lf 138003407855819)) (lf 3326251) (lf 927820693310341136))) (node (node (node (lf 9740061028098481635332) (lf 123158993305624) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9076653869361651925158) (lf 122606955347980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62129454243881) (lf 747687702123823140) (lf 62129454243881) (lf 62129454243881)) (lf 3539325)) (node (node (lf 10182836931262867980292) (lf 13422198824) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 47834057990151) (lf 122606687060006) (lf 47834057990151) (lf 47834057990151)) (node (lf 1153054011731837160) (lf 990885382684377130) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 123156241842216)) (node (node (lf 1319055) (lf 13691846708) (lf 1319055) (lf 1319055)) (node (lf 7584096273) (lf 127556167467076) (lf 7584096273) (lf 7584096273)) (lf 3187075) (lf 113263389204558)) (node (node (lf 57728185999369) (lf 131955087179888) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832853149) (lf 74772696825864) (lf 14832853149) (lf 14832853149)) (lf 3547567) (lf 963849490866372624)))) (node (node (node (node (lf 1204357) (lf 112160655245336) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 1080977173957705806) (lf 61026049810471) (lf 61026049810471)) (node (lf 8657838169) (lf 101159096745996) (lf 8657838169) (lf 8657838169)) (lf 3244369)) (node (node (lf 1206980094371930122) (lf 963856087935942684) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 94905178124558541550600218) (lf 1004400583371014164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906726091) (lf 90165859549220) (lf 15906726091) (lf 15906726091)) (lf 95668450738200)) (node (node (lf 84626873552489231146975240) (lf 13691846696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 127556839325832) (lf 1044957720505810986) (lf 127556839325832) (lf 127556839325832)) (node (lf 8389615723) (lf 1044936275599523896) (lf 8389615723) (lf 8389615723)) (lf 123158389325876)) (node (node (lf 6509830169) (lf 918836590779252790) (lf 6509830169) (lf 6509830169)) (node (lf 1761367) (lf 127558314950744) (lf 1761367) (lf 1761367)) (lf 3277077) (lf 119859854671962))) (node (node (node (lf 2483101701) (lf 4295393304) (lf 2483101701) (lf 2483101701)) (node (lf 63225610018867) (lf 127558314950719) (lf 63225610018867) (lf 63225610018867)) (node (lf 1925351) (lf 6789167512429386874900) (lf 1925351) (lf 1925351)) (lf 3408225)) (node (node (lf 1187857) (lf 8264979100320919928860) (lf 1187857) (lf 1187857)) (node (lf 68723839311901) (lf 860278799299035172) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906726093) (lf 801731997163995174) (lf 15906726093) (lf 15906726093)) (lf 10939760664)) (node (node (lf 12550627475) (lf 113258019799080) (lf 12550627475) (lf 12550627475)) (node (lf 8634058124478226456770) (lf 105015708975160) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1007727) (lf 111056580591676) (lf 1007727) (lf 1007727)) (lf 1080966176089964602)) (node (node (lf 1466531) (lf 1008908579434659898) (lf 1466531) (lf 1466531)) (node (lf 189121973370904) (lf 738665111585325064) (lf 189121973370904) (lf 189121973370904)) (lf 3195173) (lf 702640710196887568))) (node (node (node (lf 9597689991) (lf 131948912050200) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 1004411577682149384) (lf 31339638464533) (lf 31339638464533)) (node (lf 6912794663) (lf 945837291111677972) (lf 6912794663) (lf 6912794663)) (lf 3457393)) (node (node (lf 12013723795) (lf 927853683893977116) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 122606553071652) (lf 581699) (lf 581699)) (node (lf 8855513644349823500462) (lf 990883183661187110) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1008913529384468508)) (node (node (lf 990879889489084564) (lf 112162400288820) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5302181903) (lf 122609640030268) (lf 5302181903) (lf 5302181903)) (lf 1958079) (lf 13087244352)) (node (node (lf 1035923583015338118) (lf 1008923970718318656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9224371956933029609626) (lf 7453313342881852227592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391797) (lf 79173159026704))) (node (node (node (lf 900799099506311300) (lf 1008919572671741976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1515577) (lf 12818284556) (lf 1515577) (lf 1515577)) (node (lf 1621353597059760168) (lf 8117315080136474017828) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3539327)) (node (node (lf 85771907383428) (lf 131948911951912) (lf 85771907383428) (lf 85771907383428)) (node (lf 12027736550504384708614) (lf 1004418176765280294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2023655) (lf 8560118010396182773810) (lf 2023655) (lf 2023655)) (lf 837765199141748782)) (node (node (lf 1269903) (lf 123158724870196) (lf 1269903) (lf 1269903)) (node (lf 184725470445584) (lf 1004418178912763974) (lf 184725470445584) (lf 184725470445584)) (lf 3293443) (lf 123158994116704)) (node (node (lf 1400875) (lf 1008919579651211342) (lf 1400875) (lf 1400875)) (node (lf 123709890863261) (lf 990866690986934280) (lf 123709890863261) (lf 123709890863261)) (lf 3260741) (lf 79173159223312)))) (node (node (node (node (lf 1204359) (lf 3489988632) (lf 1204359) (lf 1204359)) (node (lf 91277957943849737030778894) (lf 1080981572004216918) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1153045214564941984) (lf 1044936275599491084) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359063)) (node (node (lf 3154255887) (lf 918829991964557340) (lf 3154255887) (lf 3154255887)) (node (lf 1126004372998078634) (lf 81370236289044) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16846250187) (lf 90165859614756) (lf 16846250187) (lf 16846250187)) (lf 13086752792)) (node (node (lf 84628054252200188107194376) (lf 123158724870184) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 58829979639883) (lf 122607492366386) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250203) (lf 1062950674377506872) (lf 16846250203) (lf 16846250203)) (lf 100066497396790)) (node (node (lf 10805813393) (lf 963880283634581558) (lf 10805813393) (lf 10805813393)) (node (lf 65426915254343) (lf 1062977068226936936) (lf 65426915254343) (lf 65426915254343)) (lf 3424537) (lf 123158389555296))) (node (node (node (lf 4630618117) (lf 119852807651352) (lf 4630618117) (lf 4630618117)) (node (lf 102266796662946) (lf 860277697908342792) (lf 102266796662946) (lf 102266796662946)) (node (lf 1925283) (lf 828743699323617300) (lf 1925283) (lf 1925283)) (lf 3162467)) (node (node (lf 9731956873) (lf 927827290380304412) (lf 9731956873) (lf 9731956873)) (node (lf 516151) (lf 860285396368900132) (lf 516151) (lf 516151)) (node (lf 7584210991) (lf 828753595465138214) (lf 7584210991) (lf 7584210991)) (lf 89620667072540)) (node (node (lf 14698373275) (lf 1080983764853276712) (lf 14698373275) (lf 14698373275)) (node (lf 8634058124478159274122) (lf 891817741928415288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105591) (lf 120952453791804) (lf 2105591) (lf 2105591)) (lf 13691805760)) (node (node (lf 88255274414891845003001860) (lf 119860189937728) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 67626072694859) (lf 747672308961034248) (lf 67626072694859) (lf 67626072694859)) (lf 3326245) (lf 918820095554453520))) (node (node (node (lf 11208351879) (lf 117661166649368) (lf 11208351879) (lf 11208351879)) (node (lf 11363464596172608667668) (lf 1004423672310235144) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 15638257831) (lf 81369766592532) (lf 15638257831) (lf 15638257831)) (lf 3252619)) (node (node (lf 14161436819) (lf 1080976071224852508) (lf 14161436819) (lf 14161436819)) (node (lf 1663171) (lf 1044957720103157796) (lf 1663171) (lf 1663171)) (node (lf 7584194665) (lf 8560280133385698639910) (lf 7584194665) (lf 7584194665)) (lf 95668450738216)) (node (node (lf 120957017759892) (lf 112162668757044) (lf 120957017759892) (lf 120957017759892)) (node (lf 1071978770998051014) (lf 127558314950716) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8658067521) (lf 113263121031246)) (node (node (lf 22542605918217) (lf 119855089664064) (lf 22542605918217) (lf 22542605918217)) (node (lf 53332555816989) (lf 8560117987306438590472) (lf 53332555816989) (lf 53332555816989)) (lf 3391803) (lf 927820693310439440))) (node (node (node (lf 1138699) (lf 1080981565829988376) (lf 1138699) (lf 1138699)) (node (lf 35737953558569) (lf 122608834625548) (lf 35737953558569) (lf 35737953558569)) (node (lf 132506789404873) (lf 801730899531415588) (lf 132506789404873) (lf 132506789404873)) (lf 107212047581200)) (node (node (lf 5838921751) (lf 109963377033256) (lf 5838921751) (lf 5838921751)) (node (lf 118210990497927) (lf 1062972118746890278) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781943) (lf 97862441009202) (lf 16577781943) (lf 16577781943)) (lf 963865988708352046)) (node (node (lf 1564823) (lf 117661435084852) (lf 1564823) (lf 1564823)) (node (lf 12470512453668972421186) (lf 1062972120894373958) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3178761) (lf 1008919577168183374)) (node (node (lf 10994736881380117200906) (lf 1008923977697722454) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 794719) (lf 81367887151116) (lf 794719) (lf 794719)) (lf 3211591) (lf 1080973871396290576))))) (node (node (node (node (node (lf 155653) (lf 1080976070419546128) (lf 155653) (lf 155653)) (node (lf 15772115115) (lf 119860190216282) (lf 15772115115) (lf 15772115115)) (node (lf 1827035) (lf 765703198936973324) (lf 1827035) (lf 1827035)) (lf 3195211)) (node (node (lf 5033517067) (lf 131949717749784) (lf 5033517067) (lf 5033517067)) (node (lf 31339638497305) (lf 127556167467020) (lf 31339638497305) (lf 31339638497305)) (node (lf 7315742795) (lf 828752497295687716) (lf 7315742795) (lf 7315742795)) (lf 927831143100301328)) (node (node (lf 14429905047) (lf 13690732584) (lf 14429905047) (lf 14429905047)) (node (lf 8486430125394151096454) (lf 122606955561002) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105577) (lf 1044932977064869938) (lf 2105577) (lf 2105577)) (lf 95668451377198)) (node (node (lf 1318945) (lf 1008919572671742004) (lf 1318945) (lf 1318945)) (node (lf 14698569875) (lf 1044957722653294666) (lf 14698569875) (lf 14698569875)) (lf 3178765) (lf 1008923975214694486))) (node (node (node (lf 1597579) (lf 113254932480024) (lf 1597579) (lf 1597579)) (node (lf 8781505959233624260750) (lf 8265105228598277226574) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 942181) (lf 738671706776043540) (lf 942181) (lf 942181)) (lf 3440987)) (node (node (lf 9731956875) (lf 1008892084880834588) (lf 9731956875) (lf 9731956875)) (node (lf 35738222026781) (lf 1004413777510744084) (lf 35738222026781) (lf 35738222026781)) (node (lf 13429788193594314408036) (lf 1044925280483475492) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 113262784528408)) (node (node (lf 6107144219) (lf 123158993305640) (lf 6107144219) (lf 6107144219)) (node (lf 120410416455883) (lf 1004413779524010034) (lf 120410416455883) (lf 120410416455883)) (node (lf 14020102025499227553884) (lf 1062950674377670712) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 102265520652346)) (node (node (lf 303139) (lf 1008908577555349562) (lf 303139) (lf 303139)) (node (lf 135804116066455) (lf 6789068426640514777096) (lf 135804116066455) (lf 135804116066455)) (lf 3522845) (lf 112159849906192))) (node (node (node (lf 11074084997) (lf 112162400288792) (lf 11074084997) (lf 11074084997)) (node (lf 31339638579237) (lf 1004400582565707784) (lf 31339638579237) (lf 31339638579237)) (node (lf 7047258149) (lf 828743701202665492) (lf 7047258149) (lf 7047258149)) (lf 3309929)) (node (node (lf 5570207763) (lf 112163609083932) (lf 5570207763) (lf 5570207763)) (node (lf 11806208975238779568160) (lf 122606552842276) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175194319) (lf 8707691956389057855526) (lf 16175194319) (lf 16175194319)) (lf 107212853215260)) (node (node (lf 51131384569877) (lf 112161863499822) (lf 51131384569877) (lf 51131384569877)) (node (lf 129757137707210) (lf 105015709204536) (lf 129757137707210) (lf 129757137707210)) (node (lf 2056431) (lf 115454627168324) (lf 2056431) (lf 2056431)) (lf 119857706909760)) (node (node (lf 25841275035655) (lf 117661435084864) (lf 25841275035655) (lf 25841275035655)) (node (lf 104576584825607806998102042) (lf 765686707470549000) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162411) (lf 79169132494864))) (node (node (node (lf 22541666230281) (lf 113263388508184) (lf 22541666230281) (lf 22541666230281)) (node (lf 101717107957927) (lf 122606552645644) (lf 101717107957927) (lf 101717107957927)) (node (lf 15503777959) (lf 1044916484390453268) (lf 15503777959) (lf 15503777959)) (lf 3391869)) (node (node (lf 83417800140907063963435012) (lf 112161863352360) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1459221259480481796) (lf 860288695038050342) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175177961) (lf 8560118005998136262698) (lf 16175177961) (lf 16175177961)) (lf 113260637044776)) (node (node (lf 86441664369572614215221262) (lf 123151745286196) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7584096335) (lf 122609640030276) (lf 7584096335) (lf 7584096335)) (lf 2105569) (lf 131954818441328)) (node (node (lf 31338833158153) (lf 117661436018774) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709890977997) (lf 990866690986704904) (lf 123709890977997) (lf 123709890977997)) (lf 3473729) (lf 109960826978320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755296490422296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1941669) (lf 963883583645859918) (lf 1941669) (lf 1941669)) (node (lf 6510321753) (lf 909818389160312844) (lf 6510321753) (lf 6510321753)) (lf 3342667)) (node (node (lf 13624500363) (lf 109961632088092) (lf 13624500363) (lf 13624500363)) (node (lf 33539064487979) (lf 860278798225293332) (lf 33539064487979) (lf 33539064487979)) (node (lf 7181262891) (lf 90164517371940) (lf 7181262891) (lf 7181262891)) (lf 107212852920344)) (node (node (lf 48929945329673) (lf 123151745286184) (lf 48929945329673) (lf 48929945329673)) (node (lf 15570903238) (lf 122606955724842) (lf 15570903238) (lf 15570903238)) (node (lf 140753999036600) (lf 945857082320977976) (lf 140753999036600) (lf 140753999036600)) (lf 13691805748)) (node (node (lf 6509830173) (lf 1080987063388209204) (lf 6509830173) (lf 6509830173)) (node (lf 1728661) (lf 1044957723190165586) (lf 1728661) (lf 1728661)) (lf 3326221) (lf 1008926174237950042))) (node (node (node (lf 1089541) (lf 112161863352344) (lf 1089541) (lf 1089541)) (node (lf 16107552912) (lf 14965792828) (lf 16107552912) (lf 16107552912)) (node (lf 843843) (lf 747678906030800916) (lf 843843) (lf 843843)) (lf 3277149)) (node (node (lf 13892706439) (lf 837755296893321244) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860061) (lf 1044940126843371540) (lf 68723570860061) (lf 68723570860061)) (node (lf 1639378441600868452) (lf 765703200144965670) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 123156241842200)) (node (node (lf 10537361547) (lf 981897974504865832) (lf 10537361547) (lf 10537361547)) (node (lf 129206375243915) (lf 1044940128856637490) (lf 129206375243915) (lf 129206375243915)) (node (lf 14020088513050138345532) (lf 127550328700988) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 963877535123947578)) (node (node (lf 1351843) (lf 109963646042170) (lf 1351843) (lf 1351843)) (node (lf 1108007568553853078) (lf 6125057697579801018376) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3473695) (lf 1080943082922508304))) (node (node (node (lf 4764803079) (lf 13422297112) (lf 4764803079) (lf 4764803079)) (node (lf 29140480991253) (lf 122604673794056) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892455) (lf 81368424349716) (lf 1892455) (lf 1892455)) (lf 3309933)) (node (node (lf 10134659219) (lf 1008916278163537948) (lf 10134659219) (lf 10134659219)) (node (lf 11806492703664705568800) (lf 909832139095752740) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911055) (lf 990883183661121574) (lf 16040911055) (lf 16040911055)) (lf 981874339434151964)) (node (node (lf 121506572230805) (lf 1008918478394753070) (lf 121506572230805) (lf 121506572230805)) (node (lf 5302214727) (lf 14965833788) (lf 5302214727) (lf 5302214727)) (node (lf 2023647) (lf 1044943972181147718) (lf 2023647) (lf 2023647)) (lf 131952334995520)) (node (node (lf 127005875364007) (lf 13691224128) (lf 127005875364007) (lf 127005875364007)) (node (lf 9224371956933029675210) (lf 828737102253850632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359023) (lf 981863889644093456))) (node (node (node (lf 110510650499207) (lf 131955086458904) (lf 110510650499207) (lf 110510650499207)) (node (lf 9076653869361651925142) (lf 105015306240012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62129454227497) (lf 747687702660694052) (lf 62129454227497) (lf 62129454227497)) (lf 3359103)) (node (node (lf 10182836931263069331460) (lf 13690634280) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12027736550504854511682) (lf 122606687125542) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7718199347) (lf 1044928579018129450) (lf 7718199347) (lf 7718199347)) (lf 10939760680)) (node (node (lf 1564833) (lf 113263120072756) (lf 1564833) (lf 1564833)) (node (lf 184725470445646) (lf 127558314950724) (lf 184725470445646) (lf 184725470445646)) (lf 3219847) (lf 117661435977814)) (node (node (lf 10920724715757726105608) (lf 13691846780) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 121510733389981) (lf 891787498916200456) (lf 121510733389981) (lf 121510733389981)) (lf 3178821) (lf 981863889644290064)))) (node (node (node (node (lf 1335429) (lf 981870486713761816) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852390) (lf 113263388885070) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 106390194929471084095537184) (lf 101159633616908) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3162451)) (node (node (lf 1206980094170578948) (lf 1008892084880736284) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 102816351084699) (lf 860288693830090772) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906726059) (lf 990882084149493796) (lf 15906726059) (lf 15906726059)) (lf 13086654488)) (node (node (lf 84628054252200188107210772) (lf 113263120072744) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127556839325832) (lf 860288695843356722) (lf 127556839325832) (lf 127556839325832)) (node (lf 8389615707) (lf 1062950674377441336) (lf 8389615707) (lf 8389615707)) (lf 10939760692)) (node (node (lf 4362346513) (lf 109963377115190) (lf 4362346513) (lf 4362346513)) (node (lf 48934106587207) (lf 129757338239064) (lf 48934106587207) (lf 48934106587207)) (lf 3326229) (lf 1080987066810892384))) (node (node (node (lf 4630585349) (lf 13422198808) (lf 4630585349) (lf 4630585349)) (node (lf 63225878454323) (lf 105012487356424) (lf 63225878454323) (lf 63225878454323)) (node (lf 1892547) (lf 765693304540315668) (lf 1892547) (lf 1892547)) (lf 3440993)) (node (node (lf 1140973581) (lf 837755300919853084) (lf 1140973581) (lf 1140973581)) (node (lf 68723570810909) (lf 1004393987374891044) (lf 68723570810909) (lf 68723570810909)) (node (lf 16175177933) (lf 801731997700866086) (lf 16175177933) (lf 16175177933)) (lf 13087244312)) (node (node (lf 14698111123) (lf 1080981565829988392) (lf 14698111123) (lf 14698111123)) (node (lf 8043708269824413548682) (lf 122607895019576) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974959) (lf 990902974870536252) (lf 974959) (lf 974959)) (lf 102265521143866)) (node (node (lf 1351717) (lf 13691846720) (lf 1351717) (lf 1351717)) (node (lf 189122443157528) (lf 8117306057544056471560) (lf 189122443157528) (lf 189122443157528)) (lf 3227941) (lf 6862891436130552741904))) (node (node (node (lf 10134560903) (lf 8322023448) (lf 10134560903) (lf 10134560903)) (node (lf 33538661720085) (lf 1004413776705437704) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040927463) (lf 81369766526996) (lf 16040927463) (lf 16040927463)) (lf 3482023)) (node (node (lf 14161207443) (lf 963882480913006620) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 990896932388569124) (lf 614467) (lf 614467)) (node (lf 1974385) (lf 1044926379994939430) (lf 1974385) (lf 1974385)) (lf 1080953531236483100)) (node (node (lf 990879889489084564) (lf 100063880069172) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 131405532717255) (lf 14965997628) (lf 131405532717255) (lf 131405532717255)) (lf 9445859000902036996286) (lf 13691846819)) (node (node (lf 1035927981061849222) (lf 1080981565829988416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9224371956382669815962) (lf 7748461248061741924360) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424565) (lf 79169132593168))) (node (node (node (lf 109960357789828) (lf 1080977167783411736) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737953558581) (lf 14965768204) (lf 35737953558581) (lf 35737953558581)) (node (lf 1621357445551800360) (lf 8560036937906308562980) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 102265520676922)) (node (node (lf 1237015) (lf 8321925160) (lf 1237015) (lf 1237015)) (node (lf 118211393167559) (lf 122606687289382) (lf 118211393167559) (lf 118211393167559)) (node (lf 2023639) (lf 97861098766386) (lf 2023639) (lf 2023639)) (lf 95668450885678)) (node (node (lf 1564827) (lf 131954818023476) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 122608834773062) (lf 1728595) (lf 1728595)) (lf 3318163) (lf 131955086876784)) (node (node (lf 32438747488267) (lf 1080977173689270350) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832738461) (lf 1044909887320686600) (lf 14832738461) (lf 14832738461)) (lf 3293509) (lf 112163608985616)))) (node (node (node (node (lf 1335431) (lf 100059182333976) (lf 1335431) (lf 1335431)) (node (lf 11745452199) (lf 1008926176989413466) (lf 11745452199) (lf 11745452199)) (node (lf 1153045214564941984) (lf 1062950674377408524) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211609)) (node (node (lf 5301739535) (lf 837755296490618908) (lf 5301739535) (lf 5301739535)) (node (lf 1126004372998078618) (lf 122605479100436) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846250155) (lf 1044925280483311652) (lf 16846250155) (lf 16846250155)) (lf 13422059544)) (node (node (lf 1269787) (lf 131954818023464) (lf 1269787) (lf 1269787)) (node (lf 50033081278475) (lf 105015306387506) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250171) (lf 891813887195267128) (lf 16846250171) (lf 16846250171)) (lf 109964250497078)) (node (node (lf 15100813469) (lf 1008916279908368438) (lf 15100813469) (lf 15100813469)) (node (lf 48934106488855) (lf 1062977070374420584) (lf 48934106488855) (lf 48934106488855)) (lf 3490073) (lf 131952335093872))) (node (node (node (lf 2483200005) (lf 123151745187864) (lf 2483200005) (lf 2483200005)) (node (lf 100067571941522) (lf 1004392885984198664) (lf 100067571941522) (lf 100067571941522)) (node (lf 1597603) (lf 828743699860488212) (lf 1597603) (lf 1597603)) (lf 3228003)) (node (node (lf 10805715081) (lf 981870486714056732) (lf 10805715081) (lf 10805715081)) (node (lf 516143) (lf 1004400584444756004) (lf 516143) (lf 516143)) (node (lf 7449960495) (lf 7453313359374526644262) (lf 7449960495) (lf 7449960495)) (lf 107212853116956)) (node (node (lf 1286173) (lf 1080987063388209192) (lf 1286173) (lf 1286173)) (node (lf 130306960629963) (lf 1004411580903374904) (lf 130306960629963) (lf 130306960629963)) (node (lf 2105583) (lf 127550328864828) (lf 2105583) (lf 2105583)) (lf 113260637044800)) (node (node (lf 10773348927598900822020) (lf 123158724870208) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 104576584825608357357961290) (lf 747672310840082440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162407) (lf 7600761199080276983824))) (node (node (node (lf 13355835527) (lf 119860189937688) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 1044940126038065160) (lf 1499191) (lf 1499191)) (node (lf 16040911047) (lf 891794095985967124) (lf 16040911047) (lf 16040911047)) (lf 3449251)) (node (node (lf 1220629) (lf 112160656031772) (lf 1220629) (lf 1220629)) (node (lf 1728707) (lf 1062972118612672548) (lf 1728707) (lf 1728707)) (node (lf 8657969261) (lf 828755793951522858) (lf 8657969261) (lf 8657969261)) (lf 102265520603176)) (node (node (lf 270359) (lf 102262903357492) (lf 270359) (lf 270359)) (node (lf 999912930287337614) (lf 129757338239036) (lf 999912930287337614) (lf 999912930287337614)) (lf 8657969249) (lf 117661167542358)) (node (node (lf 57727112241189) (lf 1080987063388209216) (lf 57727112241189) (lf 57727112241189)) (node (lf 68725718605853) (lf 8707691939896383438856) (lf 68725718605853) (lf 68725718605853)) (lf 3350935) (lf 981863889644191760))) (node (node (node (lf 1006739467) (lf 1008926169741606936) (lf 1006739467) (lf 1006739467)) (node (lf 35737953558553) (lf 122609103093772) (lf 35737953558553) (lf 35737953558553)) (node (lf 15638257865) (lf 828752495416639524) (lf 15638257865) (lf 15638257865)) (lf 783715955024183312)) (node (node (lf 12282159251) (lf 112162400288808) (lf 12282159251) (lf 12282159251)) (node (lf 127008023109831) (lf 1004400584847409194) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577650871) (lf 1044932977064706098) (lf 16577650871) (lf 16577650871)) (lf 981880387217866798)) (node (node (lf 1826967) (lf 119860458373172) (lf 1826967) (lf 1826967)) (node (lf 12470404365078690807826) (lf 1004418179181199434) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3211529) (lf 1008919579315667022)) (node (node (lf 90068884532267569981440010) (lf 1080981571735781462) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 778331) (lf 747687700647411724) (lf 778331) (lf 778331)) (lf 3227975) (lf 109960827469840))))) (node (node (node (node (node (lf 548869) (lf 112159850725392) (lf 548869) (lf 548869)) (node (lf 8633913991695749628042) (lf 1080987069293920352) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1827031) (lf 828753594659684364) (lf 1827031) (lf 1827031)) (lf 3244363)) (node (node (lf 13624270987) (lf 85765396955164) (lf 13624270987) (lf 13624270987)) (node (lf 35737953443865) (lf 127558314950668) (lf 35737953443865) (lf 35737953443865)) (node (lf 7315742763) (lf 8117396144929766834212) (lf 7315742763) (lf 7315742763)) (lf 1008895936393117712)) (node (node (lf 48929945346069) (lf 113254932676648) (lf 48929945346069) (lf 48929945346069)) (node (lf 8486466154191170060422) (lf 1004411579963850794) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105529) (lf 101159633649720) (lf 2105529) (lf 2105529)) (lf 102265520603188)) (node (node (lf 2214830105) (lf 1080977167783411764) (lf 2214830105) (lf 2214830105)) (node (lf 981902380672499858) (lf 1062972121162809418) (lf 981902380672499858) (lf 981902380672499858)) (lf 3195149) (lf 1008923977362178134))) (node (node (node (lf 1335443) (lf 123151745089560) (lf 1335443) (lf 1335443)) (node (lf 1433745) (lf 8265123242996786741326) (lf 1433745) (lf 1433745)) (node (lf 827427) (lf 738671708655091732) (lf 827427) (lf 827427)) (lf 3473755)) (node (node (lf 9731956871) (lf 1080949679992504348) (lf 9731956871) (lf 9731956871)) (node (lf 68723839311931) (lf 1004418175557320724) (lf 68723839311931) (lf 68723839311931)) (node (lf 1639371844329750628) (lf 8560280132286187012132) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 117658683621400)) (node (node (lf 3959644179) (lf 131955086458920) (lf 3959644179) (lf 3959644179)) (node (lf 129206509478091) (lf 1004418177570586674) (lf 129206509478091) (lf 129206509478091)) (node (lf 14020102025499227553852) (lf 8560280143281303289912) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 107214866481210)) (node (node (lf 319523) (lf 102262903406650) (lf 319523) (lf 319523)) (node (lf 1108007568553951430) (lf 666607515668217864) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3359007) (lf 927820693310210064))) (node (node (node (lf 11074183301) (lf 102258876825624) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579221) (lf 860288693024784392) (lf 31339638579221) (lf 31339638579221)) (node (lf 7315693637) (lf 8117396136133673811988) (lf 7315693637) (lf 7315693637)) (lf 3178861)) (node (node (lf 5570224147) (lf 927851484870721564) (lf 5570224147) (lf 5570224147)) (node (lf 11806492703664705601592) (lf 105014366863396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175194287) (lf 91264028999718) (lf 16175194287) (lf 16175194287)) (lf 112161126055964)) (node (node (lf 51131384569869) (lf 112163609231406) (lf 51131384569869) (lf 51131384569869)) (node (lf 129757137707210) (lf 122607895248952) (lf 129757137707210) (lf 129757137707210)) (node (lf 2056415) (lf 120952453791812) (lf 2056415) (lf 2056415)) (lf 119859854393408)) (node (node (lf 88859811120682653817520134) (lf 119860458373184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510733439179) (lf 6789203534629336137736) (lf 121510733439179) (lf 121510733439179)) (lf 3244331) (lf 109960826781712))) (node (node (node (lf 9739988966106397196292) (lf 117661435084824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101717107957911) (lf 122606686879756) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076870068535266164902) (lf 6272640672762163413028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479)) (node (node (lf 10182728842672787832836) (lf 100059182432296) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1459221259480481796) (lf 1004403883113906214) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 17248952557) (lf 8707691958588081111082) (lf 17248952557) (lf 17248952557)) (lf 117658683621416)) (node (node (lf 1319067) (lf 131948912050228) (lf 1319067) (lf 1319067)) (node (lf 6510206993) (lf 14965997636) (lf 6510206993) (lf 6510206993)) (lf 17248952545) (lf 13423108220)) (node (node (lf 57728185999397) (lf 119860459274330) (lf 57728185999397) (lf 57728185999397)) (node (lf 123709890977949) (lf 1044909887320457224) (lf 123709890977949) (lf 123709890977949)) (lf 3506497) (lf 112159850233872)))) (node (node (node (node (lf 1106053) (lf 85766202163224) (lf 1106053) (lf 1106053)) (node (lf 15839084708) (lf 981897982155374670) (lf 15839084708) (lf 15839084708)) (node (lf 8657838173) (lf 990883183660941324) (lf 8657838173) (lf 8657838173)) (lf 3178833)) (node (node (lf 909820593553129611) (lf 112160655343644) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 67623924949035) (lf 1004393986301149204) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040960235) (lf 891802890870947876) (lf 16040960235) (lf 16040960235)) (lf 10939072536)) (node (node (lf 48932092846101) (lf 131948912050216) (lf 48932092846101) (lf 48932092846101)) (node (lf 13490503816) (lf 1004423674591936554) (lf 13490503816) (lf 13490503816)) (node (lf 2056315) (lf 101160975827000) (lf 2056315) (lf 2056315)) (lf 117660831105076)) (node (node (lf 2214797329) (lf 123153624596532) (lf 2214797329) (lf 2214797329)) (node (lf 1810581) (lf 1062972121699680338) (lf 1810581) (lf 1810581)) (lf 3178773) (lf 1008926176385433690))) (node (node (node (lf 872488965) (lf 100059182432280) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 122609640030271) (lf 1466419) (lf 1466419)) (node (lf 942187) (lf 747678907909849108) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 13892968591) (lf 900822190524940316) (lf 13892968591) (lf 13892968591)) (node (lf 35738221977629) (lf 1044957719029415956) (lf 35738221977629) (lf 35738221977629)) (node (lf 132507057873101) (lf 7453250308979743342630) (lf 132507057873101) (lf 132507057873101)) (lf 123158389325848)) (node (node (lf 12550643867) (lf 1008919572671741992) (lf 12550643867) (lf 12550643867)) (node (lf 129207314800843) (lf 1044957721042681906) (lf 129207314800843) (lf 129207314800843)) (node (lf 14020102025498287898684) (lf 990900775847247932) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 981886984287633466)) (node (node (lf 1368227) (lf 112162669297722) (lf 1368227) (lf 1368227)) (node (lf 9076798001593970114710) (lf 6789140484234552836104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490079) (lf 79173158895632))) (node (node (node (lf 2617368583) (lf 13690732568) (lf 2617368583) (lf 2617368583)) (node (lf 33538930286629) (lf 105012487815176) (lf 33538930286629) (lf 33538930286629)) (node (lf 7047274567) (lf 891794094777925652) (lf 7047274567) (lf 7047274567)) (lf 3285391)) (node (node (lf 10403094675) (lf 1080973872201596956) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 1004413778584485924) (lf 1597507) (lf 1597507)) (node (lf 16040911023) (lf 1044926379994873894) (lf 16040911023) (lf 16040911023)) (lf 981891931620196380)) (node (node (lf 121506840682645) (lf 837769590141796404) (lf 121506840682645) (lf 121506840682645)) (node (lf 5302214671) (lf 122608834625596) (lf 5302214671) (lf 5302214671)) (lf 2023615) (lf 131954482479168)) (node (node (lf 819750800901554310) (lf 1008919572671742016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8191345281055680184474) (lf 828737102790721544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3457327) (lf 1008885487810969616))) (node (node (node (lf 110510650499205) (lf 13691224088) (lf 110510650499205) (lf 110510650499205)) (node (lf 9076653869361651826838) (lf 122607492284428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1621357445551800420) (lf 7453232293481722200100) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3383707)) (node (node (lf 10537312403) (lf 113254932578344) (lf 10537312403) (lf 10537312403)) (node (lf 12027664488512300269574) (lf 1004411579695415334) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2023543) (lf 828760191998033970) (lf 2023543) (lf 2023543)) (lf 95668450787374)) (node (node (lf 1826977) (lf 117661166649396) (lf 1826977) (lf 1826977)) (node (lf 184724396556304) (lf 129757338239044) (lf 184724396556304) (lf 184724396556304)) (lf 3252619) (lf 119860459233370)) (node (node (lf 10920940896786378440712) (lf 963883583377424462) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15101305037) (lf 909801897425715208) (lf 15101305037) (lf 15101305037)) (lf 3195205) (lf 1008885487811166224)))) (node (node (node (node (lf 1597573) (lf 1008892084880637976) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 981902380201885782) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 140752589668572) (lf 101160975794188) (lf 140752589668572) (lf 140752589668572)) (lf 3277139)) (node (node (lf 1206980094371930116) (lf 1080949679992406044) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 138001260109979) (lf 1004403881905946644) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040943819) (lf 1044925280483246116) (lf 16040943819) (lf 16040943819)) (lf 100066497314840)) (node (node (lf 84628054252196339615170568) (lf 117661166649384) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 15570903176) (lf 1004403883919212594) (lf 15570903176) (lf 15570903176)) (node (lf 8389615675) (lf 101160975892536) (lf 8389615675) (lf 8389615675)) (lf 13087244340)) (node (node (lf 6509830161) (lf 112162400370742) (lf 6509830161) (lf 6509830161)) (node (lf 65426915254355) (lf 1044957723861254236) (lf 65426915254355) (lf 65426915254355)) (lf 3375385) (lf 1080987068958376032))) (node (node (node (lf 1409392645) (lf 13690634264) (lf 1409392645) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 122604673400840) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1892515) (lf 801722103438393364) (lf 1892515) (lf 1892515)) (lf 3490145)) (node (node (lf 1140957193) (lf 109961632284700) (lf 1140957193) (lf 1140957193)) (node (lf 532543) (lf 860280998322323492) (lf 532543) (lf 532543)) (node (lf 131957302051020) (lf 801731999043043366) (lf 131957302051020) (lf 131957302051020)) (lf 89620666974236)) (node (node (lf 12550627467) (lf 117656066375720) (lf 12550627467) (lf 12550627467)) (node (lf 8634004080183119200394) (lf 105015709040696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 115457138689183988937637950) (lf 1044946171204288572) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 13423370304)) (node (node (lf 29139809902597) (lf 113263120072768) (lf 29139809902597) (lf 29139809902597)) (node (lf 1794139) (lf 8560027915313891016712) (lf 1794139) (lf 1794139)) (lf 3260709) (lf 702640711002193936))) (node (node (node (lf 11208302727) (lf 13691846680) (lf 11208302727) (lf 11208302727)) (node (lf 93089501971846011145191444) (lf 1004418174752014344) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577798375) (lf 1044916484390223892) (lf 16577798375) (lf 16577798375)) (lf 3506545)) (node (node (lf 12013756563) (lf 981896879422521372) (lf 12013756563) (lf 12013756563)) (node (lf 680003) (lf 1004423674189283364) (lf 680003) (lf 680003)) (node (lf 7584211053) (lf 891803991590617126) (lf 7584211053) (lf 7584211053)) (lf 89620667662364)) (node (node (lf 120957017759898) (lf 102258876825652) (lf 120957017759898) (lf 120957017759898)) (node (lf 113813078204559) (lf 122610311200828) (lf 113813078204559) (lf 113813078204559)) (lf 8658067569) (lf 13691846851)) (node (node (lf 8486322024707295297670) (lf 1008926169741606976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810525) (lf 828737104132898824) (lf 1810525) (lf 1810525)) (lf 3424567) (lf 109960826880016))) (node (node (node (lf 109960827576454) (lf 113258019799064) (lf 109960827576454) (lf 109960827576454)) (node (lf 31339772813353) (lf 12818350092) (lf 31339772813353) (lf 31339772813353)) (node (lf 1621357445551783976) (lf 6789167521225479897124) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 10939293760)) (node (node (lf 3691192343) (lf 837769590141796392) (lf 3691192343) (lf 3691192343)) (node (lf 127007486189767) (lf 1004423674323501094) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023607) (lf 97862440943666) (lf 2023607) (lf 2023607)) (lf 107214061174830)) (node (node (lf 1826971) (lf 13422788660) (lf 1826971) (lf 1826971)) (node (lf 63228026216531) (lf 1004423676470984774) (lf 63228026216531) (lf 63228026216531)) (lf 3326211) (lf 13691543676)) (node (node (lf 10994520702000933650442) (lf 113263120449614) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1008927827197264028) (lf 8560280116893024223240) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3342661) (lf 927851484065415184)))) (node (node (node (node (lf 1597575) (lf 4295295000) (lf 1597575) (lf 1597575)) (node (lf 16040452267) (lf 119860458651738) (lf 16040452267) (lf 16040452267)) (node (lf 140752589668512) (lf 4563894284) (lf 140752589668512) (lf 140752589668512)) (lf 3277145)) (node (node (lf 5301723147) (lf 85766202359836) (lf 5301723147) (lf 5301723147)) (node (lf 1126004372998013082) (lf 105013293121556) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15772246187) (lf 1062939679261229092) (lf 15772246187) (lf 15772246187)) (lf 13423370264)) (node (node (lf 1946378259) (lf 13422788648) (lf 1946378259) (lf 1946378259)) (node (lf 12175256455500754599946) (lf 122607492431922) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846119099) (lf 909828285704781880) (lf 16846119099) (lf 16846119099)) (lf 981884785264377910)) (node (node (lf 15100813457) (lf 8265069186607118663734) (lf 15100813457) (lf 15100813457)) (node (lf 65426915254295) (lf 828737101985054728) (lf 65426915254295) (lf 65426915254295)) (lf 3375389) (lf 702640708586242064))) (node (node (node (lf 4630683653) (lf 8321925144) (lf 4630683653) (lf 4630683653)) (node (lf 102266595197074) (lf 1004393985495842824) (lf 102266595197074) (lf 102266595197074)) (node (lf 128658297077922) (lf 7305739396888977145876) (lf 128658297077922) (lf 128658297077922)) (lf 3309923)) (node (node (lf 87970662170760) (lf 1008892084880932892) (lf 87970662170760) (lf 87970662170760)) (node (lf 1564859) (lf 860288694903832612) (lf 1564859) (lf 1564859)) (node (lf 7449731119) (lf 828753596807315494) (lf 7449731119) (lf 7449731119)) (lf 819744752848519196)) (node (node (lf 15944730714125) (lf 123153624596520) (lf 15944730714125) (lf 15944730714125)) (node (lf 129757137707210) (lf 909832140437930040) (lf 129757137707210) (lf 129757137707210)) (node (lf 2105567) (lf 1044956066809086012) (lf 2105567) (lf 2105567)) (lf 113262784528448)) (node (node (lf 11074289796) (lf 131954818023488) (lf 11074289796) (lf 11074289796)) (node (lf 104575551798932480008470554) (lf 8117315064743311228936) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3309863) (lf 8264843985735028801552))) (node (node (node (lf 13355901063) (lf 123158724870168) (lf 13355901063) (lf 13355901063)) (node (lf 31339772796967) (lf 1044957718224109576) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040911015) (lf 909808494495481876) (lf 16040911015) (lf 16040911015)) (lf 3187075)) (node (node (lf 29139004465171) (lf 8265123215508996046876) (lf 29139004465171) (lf 29139004465171)) (node (lf 178127595151426) (lf 860280998456541222) (lf 178127595151426) (lf 178127595151426)) (node (lf 13577380161132323242088) (lf 828755794488393770) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 10939269160)) (node (node (lf 221207) (lf 13422297140) (lf 221207) (lf 221207)) (node (lf 1071978770998050958) (lf 108864469516356) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8657969217) (lf 119860190797914)) (node (node (lf 31338833174537) (lf 123153624596544) (lf 31338833174537) (lf 31338833174537)) (node (lf 68725987057693) (lf 74771354583048) (lf 68725987057693) (lf 68725987057693)) (lf 3375425) (lf 1008885487811067920))) (node (node (node (lf 2885787659) (lf 119855089664024) (lf 2885787659) (lf 2885787659)) (node (lf 31339772715033) (lf 122609640030220) (lf 31339772715033) (lf 31339772715033)) (node (lf 16175145161) (lf 828752495953510436) (lf 16175145161) (lf 16175145161)) (lf 107212047908880)) (node (node (lf 14429642899) (lf 102258876825640) (lf 14429642899) (lf 14429642899)) (node (lf 127007486173319) (lf 860288695306485802) (lf 127007486173319) (lf 127007486173319)) (node (lf 2023657) (lf 909824987169898546) (lf 2023657) (lf 2023657)) (lf 1008901984982138926)) (node (node (lf 1564815) (lf 123158993305652) (lf 1564815) (lf 1564815)) (node (lf 12470512451469747699730) (lf 122609103208522) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3260681) (lf 1080977171206242382)) (node (node (lf 12550791339) (lf 117661166960726) (lf 12550791339) (lf 12550791339)) (node (lf 778327) (lf 828752495148040204) (lf 778327) (lf 778327)) (lf 3260743) (lf 927853683088670736))))) (node (node (node (node (node (lf 90119) (lf 85764591550488) (lf 90119) (lf 90119)) (node (lf 1400997) (lf 123158725099616) (lf 1400997) (lf 1400997)) (node (lf 1827023) (lf 91263491948556) (lf 1827023) (lf 1827023)) (lf 3260747)) (node (node (lf 11476885643) (lf 837755296490520604) (lf 11476885643) (lf 11476885643)) (node (lf 1515702) (lf 129757338238988) (lf 1515702) (lf 1515702)) (node (lf 7449960523) (lf 8560118002699601379364) (lf 7449960523) (lf 7449960523)) (lf 1080953530431176720)) (node (node (lf 48930482233365) (lf 117653516058664) (lf 48930482233365) (lf 48930482233365)) (node (lf 8486466157489704943750) (lf 1004413778987139114) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908921) (lf 891813885987225656) (lf 1908921) (lf 1908921)) (lf 10939269172)) (node (node (lf 2214830097) (lf 1008926169741606964) (lf 2214830097) (lf 2214830097)) (node (lf 1810643) (lf 122609640079442) (lf 1810643) (lf 1810643)) (lf 3244301) (lf 117658683932758))) (node (node (node (lf 1597587) (lf 131948911853592) (lf 1597587) (lf 1597587)) (node (lf 1974447) (lf 8265123247394833252438) (lf 1974447) (lf 1974447)) (node (lf 876647) (lf 8560027921910960783380) (lf 876647) (lf 876647)) (lf 3490139)) (node (node (lf 13892722831) (lf 85770228891676) (lf 13892722831) (lf 13892722831)) (node (lf 33539064504349) (lf 122605479329812) (lf 33539064504349) (lf 33539064504349)) (node (lf 1639378441600868458) (lf 8707908128071660404772) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 117660831105048)) (node (node (lf 6107389979) (lf 13691224104) (lf 6107389979) (lf 6107389979)) (node (lf 113813212455051) (lf 122607492595762) (lf 113813212455051) (lf 113813212455051)) (node (lf 14020102025499227422780) (lf 8707908139066776682552) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 109964250529850)) (node (node (lf 352291) (lf 1008916280176803898) (lf 352291) (lf 352291)) (node (lf 999917328870719638) (lf 666607517547266056) (lf 999917328870719638) (lf 999917328870719638)) (lf 3408159) (lf 981863889643962384))) (node (node (node (lf 1105927) (lf 112162668757016) (lf 1105927) (lf 1105927)) (node (lf 33538661834789) (lf 1004403881100640264) (lf 33538661834789) (lf 33538661834789)) (node (lf 7315693605) (lf 8560117993903508357140) (lf 7315693605) (lf 7315693605)) (lf 3195245)) (node (node (lf 5570256915) (lf 963880281889751068) (lf 5570256915) (lf 5570256915)) (node (lf 96718788228421268288241696) (lf 122606552907812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943823) (lf 909818389160493094) (lf 16040943823) (lf 16040943823)) (lf 112163273539612)) (node (node (lf 85837127663781805736280084) (lf 1008916279371497518) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15839494349) (lf 1044940129259290680) (lf 15839494349) (lf 15839494349)) (node (lf 2056383) (lf 127550328864836) (lf 2056383) (lf 2056383)) (lf 123156241842240)) (node (node (lf 88859811120685952352403462) (lf 123158993305664) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 138003542139083) (lf 801715504489578504) (lf 138003542139083) (lf 138003542139083)) (lf 3309867) (lf 112159850037264))) (node (node (node (lf 9740061023700435124228) (lf 119860458373144) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7010591510958326464662) (lf 105014769303564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1908841) (lf 6789149506826970382372) (lf 1908841) (lf 1908841)) (lf 3506557)) (node (node (lf 10182836929063844724740) (lf 4295393320) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1630279) (lf 105014501015590) (lf 1630279) (lf 1630279)) (node (lf 17248952553) (lf 909820588183748650) (lf 17248952553) (lf 17248952553)) (lf 119857706909736)) (node (node (lf 1319063) (lf 8322023476) (lf 1319063) (lf 1319063)) (node (lf 7583948817) (lf 122610311200836) (lf 7583948817) (lf 7583948817)) (lf 3162371) (lf 13423370364)) (node (node (lf 57727112224777) (lf 123158994157664) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832853197) (lf 1062924286098374664) (lf 14832853197) (lf 14832853197)) (lf 3522881) (lf 927820693310537744)))) (node (node (node (node (lf 1138821) (lf 109961631989784) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1008919579919646798) (lf 1433647) (lf 1433647)) (node (lf 6510321697) (lf 828755793682972684) (lf 6510321697) (lf 6510321697)) (lf 3211601)) (node (node (lf 1206973497100812292) (lf 927827290380107804) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 94905178124558541550665754) (lf 1004396185324437524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846266603) (lf 909817289648865316) (lf 16846266603) (lf 16846266603)) (lf 13086556184)) (node (node (lf 48932092846089) (lf 8322023464) (lf 48932092846089) (lf 48932092846089)) (node (lf 127556839325832) (lf 1044940128319766570) (lf 127556839325832) (lf 127556839325832)) (node (lf 8389615731) (lf 990893079265771576) (lf 8389615731) (lf 8389615731)) (lf 123156241842228)) (node (node (lf 4362346521) (lf 131949717749812) (lf 4362346521) (lf 4362346521)) (node (lf 14765670548) (lf 122610311200856) (lf 14765670548) (lf 14765670548)) (lf 3195157) (lf 119857707188314))) (node (node (node (lf 1409359877) (lf 102258474123288) (lf 1409359877) (lf 1409359877)) (node (lf 32439284441139) (lf 122610311200831) (lf 32439284441139) (lf 32439284441139)) (node (lf 106994141370981130044981282) (lf 8560036929110215540756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375457)) (node (node (lf 7600842263877932630150) (lf 918836589034422300) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723839311925) (lf 1062972117538930708) (lf 68723839311925) (lf 68723839311925)) (node (lf 16175177963) (lf 8117333095634495160358) (lf 16175177963) (lf 16175177963)) (lf 131954482479128)) (node (node (lf 14698127515) (lf 1080977167783411752) (lf 14698127515) (lf 14698127515)) (node (lf 120410416439435) (lf 1062972119552196658) (lf 120410416439435) (lf 120410416439435)) (node (lf 1056891) (lf 1044943972181000252) (lf 1056891) (lf 1056891)) (lf 1008908582051905594)) (node (node (lf 1400995) (lf 981886981670387770) (lf 1400995) (lf 1400995)) (node (lf 53332287348761) (lf 738665109706276872) (lf 53332287348761) (lf 53332287348761)) (lf 3178789) (lf 702640709391581200))) (node (node (node (lf 4765048839) (lf 123151745286168) (lf 4765048839) (lf 4765048839)) (node (lf 33538930286613) (lf 122604673859592) (lf 33538930286613) (lf 33538930286613)) (node (lf 7047274535) (lf 909808493555843092) (lf 7047274535) (lf 7047274535)) (lf 3408241)) (node (node (lf 12013707411) (lf 109961632776220) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 1004418176631062564) (lf 565315) (lf 565315)) (node (lf 16040714415) (lf 1062940778772791334) (lf 16040714415) (lf 16040714415)) (lf 1008895937198424092)) (node (node (lf 87971467575444) (lf 100059853537332) (lf 87971467575444) (lf 87971467575444)) (node (lf 7449731143) (lf 122609103093820) (lf 7449731143) (lf 7449731143)) (lf 1958111) (lf 10939760704)) (node (node (lf 1035927981531652258) (lf 1080977167783411776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9224371956933029675162) (lf 7305739390291907379208) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162419) (lf 1080943082922639376))) (node (node (node (lf 79174032212100) (lf 963883575726948376) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653868811560468630) (lf 105015708942348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13282160193960349040680) (lf 747687704002871332) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506559)) (node (node (lf 10537312389) (lf 123151745187880) (lf 10537312389) (lf 10537312389)) (node (lf 12027736546106338197510) (lf 1004413778718703654) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986667575) (lf 828760192534904882) (lf 7986667575) (lf 7986667575)) (lf 819750800632234030)) (node (node (lf 1269911) (lf 119860189937716) (lf 1269911) (lf 1269911)) (node (lf 184725470298128) (lf 1004413780866187334) (lf 184725470298128) (lf 184725470298128)) (lf 3285391) (lf 123158993854560)) (node (node (lf 10920940896786378424328) (lf 981897981886939214) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15101304989) (lf 945830694444744712) (lf 15101304989) (lf 15101304989)) (lf 3227973) (lf 1080943082922835984)))) (node (node (node (node (lf 1138823) (lf 85770228695064) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 1008923977966157910) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123709958095008) (lf 990893079265738764) (lf 123709958095008) (lf 123709958095008)) (lf 3342675)) (node (node (lf 1140973575) (lf 85770228793372) (lf 1140973575) (lf 1140973575)) (node (lf 855786745484361882) (lf 81368088805396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040943787) (lf 1062939679261163556) (lf 16040943787) (lf 16040943787)) (lf 10939269144)) (node (node (lf 84628054252200188107210760) (lf 119860189937704) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1663051) (lf 105015306321970) (lf 1663051) (lf 1663051)) (node (lf 8255135803) (lf 1044936275599589432) (lf 8255135803) (lf 8255135803)) (lf 837769597188259894)) (node (node (lf 6510092321) (lf 112163609296950) (lf 6510092321) (lf 6510092321)) (node (lf 48934106587159) (lf 1062972122370768988) (lf 48934106587159) (lf 48934106587159)) (lf 3408153) (lf 123156242071648))) (node (node (node (lf 2483134469) (lf 117653515960344) (lf 2483134469) (lf 2483134469)) (node (lf 92487031319405306755432466) (lf 1004384089891045384) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1925315) (lf 8560090972305744085012) (lf 1925315) (lf 1925315)) (lf 3514795)) (node (node (lf 2214731789) (lf 112160655540252) (lf 2214731789) (lf 2214731789)) (node (lf 516155) (lf 1004396186398179364) (lf 516155) (lf 516155)) (node (lf 7584211023) (lf 828753594928267302) (lf 7584211023) (lf 7584211023)) (lf 783715955829489692)) (node (node (lf 14698111115) (lf 1008926169741606952) (lf 14698111115) (lf 14698111115)) (node (lf 8634058123378647646346) (lf 122607895085112) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105595) (lf 115454627168316) (lf 2105595) (lf 2105595)) (lf 13691543616)) (node (node (lf 10773348921001831055364) (lf 117661166649408) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51133398278219) (lf 6789149491433807593480) (lf 51133398278219) (lf 51133398278219)) (lf 3309861) (lf 900805697044971536))) (node (node (node (lf 13355786375) (lf 113263120072728) (lf 13355786375) (lf 13355786375)) (node (lf 11363464596172608782356) (lf 122604674023432) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 15638257863) (lf 1062930883168141332) (lf 15638257863) (lf 15638257863)) (lf 3539313)) (node (node (lf 14161240211) (lf 1008918477186793500) (lf 14161240211) (lf 14161240211)) (node (lf 1630403) (lf 1044940127917113380) (lf 1630403) (lf 1630403)) (node (lf 7584211049) (lf 1044926379995103270) (lf 7584211049) (lf 7584211049)) (lf 107212853706780)) (node (node (lf 120956816408724) (lf 109963645501492) (lf 120956816408724) (lf 120956816408724)) (node (lf 131405532717199) (lf 127556167467068) (lf 131405532717199) (lf 131405532717199)) (lf 8658067553) (lf 113263120769102)) (node (node (lf 31338833174565) (lf 1080983764853276736) (lf 31338833174565) (lf 31338833174565)) (node (lf 68725987057755) (lf 8117396129536604045320) (lf 68725987057755) (lf 68725987057755)) (lf 3359035) (lf 112159850135568))) (node (node (node (lf 109960827576452) (lf 1008923970718318616) (lf 109960827576452) (lf 109960827576452)) (node (lf 31339772813337) (lf 14965833740) (lf 31339772813337) (lf 31339772813337)) (node (lf 16175145191) (lf 765702100633337892) (lf 16175145191) (lf 16175145191)) (lf 13423370275)) (node (node (lf 5838675991) (lf 100059853537320) (lf 5838675991) (lf 5838675991)) (node (lf 127008023060679) (lf 1044957720237375526) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781975) (lf 1044932977064640562) (lf 16577781975) (lf 16577781975)) (lf 112161864310830)) (node (node (lf 1237135) (lf 113263388508212) (lf 1237135) (lf 1237135)) (node (lf 50033618214931) (lf 1044957722384859206) (lf 50033618214931) (lf 50033618214931)) (lf 3350935) (lf 13691805820)) (node (node (lf 10994736874783047434250) (lf 981902379933450326) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1826911) (lf 828743699054886924) (lf 1826911) (lf 1826911)) (lf 3162439) (lf 1008916277358231568)))) (node (node (node (node (lf 1204363) (lf 13422100504) (lf 1204363) (lf 1204363)) (node (lf 11745419407) (lf 1080987069562355808) (lf 11745419407) (lf 11745419407)) (node (lf 843877) (lf 127550328635404) (lf 843877) (lf 843877)) (lf 3359067)) (node (node (lf 5301723143) (lf 109961632186396) (lf 5301723143) (lf 5301723143)) (node (lf 9224227823600260169882) (lf 122605479165972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224444023324234301610) (lf 891802892078989348) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 13691543576)) (node (node (lf 1946378251) (lf 113263388508200) (lf 1946378251) (lf 1946378251)) (node (lf 12175328513094792527882) (lf 891817741525762098) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 138004414546106) (lf 8560199078488010473528) (lf 138004414546106) (lf 138004414546106)) (lf 1008906383028650038)) (node (node (lf 123156108116112) (lf 109963645550650) (lf 123156108116112) (lf 123156108116112)) (node (lf 103366625961301253300994070) (lf 74770817318920) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3391773) (lf 79169132363792))) (node (node (node (lf 4630814725) (lf 100059853537304) (lf 4630814725) (lf 4630814725)) (node (lf 837769598262853778) (lf 860280996443275272) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7315726437) (lf 7453313349478921994260) (lf 7315726437) (lf 7315726437)) (lf 3211625)) (node (node (lf 1204243) (lf 1080949679992602652) (lf 1204243) (lf 1204243)) (node (lf 1564855) (lf 1004403882979688484) (lf 1564855) (lf 1564855)) (node (lf 16175194347) (lf 8117396146029278461990) (lf 16175194347) (lf 16175194347)) (lf 837759151358033948)) (node (node (lf 33537050976269) (lf 131949717749800) (lf 33537050976269) (lf 33537050976269)) (node (lf 14765629642) (lf 1004413779926663224) (lf 14765629642) (lf 14765629642)) (node (lf 2105535) (lf 1062977062656868412) (lf 2105535) (lf 2105535)) (lf 117658683621440)) (node (node (lf 1368103) (lf 13422788672) (lf 1368103) (lf 1368103)) (node (lf 104576584825608357357961242) (lf 8560036922513145774088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326247) (lf 8855139796094808195088))) (node (node (node (lf 13356032135) (lf 131954818023448) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 122605478772748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577781959) (lf 945837291514511380) (lf 16577781959) (lf 16577781959)) (lf 3219847)) (node (node (lf 29139004497941) (lf 1008892086760243228) (lf 29139004497941) (lf 29139004497941)) (node (lf 178125514752004) (lf 860285396503117862) (lf 178125514752004) (lf 178125514752004)) (node (lf 16175194349) (lf 7305739408983605051434) (lf 16175194349) (lf 16175194349)) (lf 13423370280)) (node (node (lf 221199) (lf 13690732596) (lf 221199) (lf 221199)) (node (lf 1071978770998018190) (lf 122608834625604) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8657838145) (lf 123158725419104)) (node (node (lf 57728185999399) (lf 131949717749824) (lf 57728185999399) (lf 57728185999399)) (node (lf 1567305453124927516) (lf 891787497708158984) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3408193) (lf 1080943082922737680))) (node (node (node (lf 5033271307) (lf 1080987063388209176) (lf 5033271307) (lf 5033271307)) (node (lf 35737953542185) (lf 14965997580) (lf 35737953542185) (lf 35737953542185)) (node (lf 131957033582792) (lf 7453313358275015016484) (lf 131957033582792) (lf 131957033582792)) (lf 109964250185744)) (node (node (lf 12282159239) (lf 102262903357480) (lf 12282159239) (lf 12282159239)) (node (lf 8486466157489772093634) (lf 122606955495466) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2023609) (lf 945853784188928050) (lf 2023609) (lf 2023609)) (lf 1008913530592428078)) (node (node (lf 1826959) (lf 131955086458932) (lf 1826959) (lf 1826959)) (node (lf 12470512453668770955282) (lf 1004423676739420234) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3293449) (lf 113260637421646)) (node (node (lf 15772016811) (lf 1008926176720978010) (lf 15772016811) (lf 15772016811)) (node (lf 778319) (lf 90163980304396) (lf 778319) (lf 778319)) (lf 3342663) (lf 963882480107700240))))))
set_option maxRecDepth 524288 in
private def p21880 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6e20fac1a703e906ee0d181ba835306a411b4627856a3532163c2b5058d0b1615a82c485870ad416145e9807a0b7a1bec2d506f90bb616882ec85df0b44177437985aa0de21bdc2d506f50ef61fd83bc87830fec1e043bb87f60eea2f3c5e90bcd058e31b81628b4318dc2d045db8c6e189a2cdc6370b35002e2ed800a8b73176c2dc458b8bb6162a2c0c5db0b01159e31685668b1318b42c4463d8ca619422e6c6530b99174e32d85d28c77199433146218cca18822ecc6650bb1174633285d08b5b19b42d645718cda15c230fc66d0c3d175e33685d68c571934315461d8c9a1872308c6590c21181632c86048b0f19642c3461b8cbe186a307c65f0c1d16ae32e85aa856f197415b46138cba184a29ac6710a6918e633785348b5b19ac29a442f8c7610ba2d5c639085d16a631e842e82c716b40b145a58b56058a2bac5a902c515c62d28162801715d400545678ae2002a15bc56700150a3e15b828e85230adc14843c387f60f0a1dfc3fb077d0e7e1fe839e863b0b4c18e432185a60c821bfc2d506fd104e1fc84129327065c4c9441d880210726f2c1ad1bc937c60d78df09c0f157c6cf4dc9891637226fdc19b083135e60d88d789b330b446cc4d65857a3592111c2c1044506f60d581bc86c3101c1b043cb88060f2a19cc2d906710cce16c833286630b64198435b880e0d6a1acc40706b10d7e203835e84d30afc134426d857e09b2137c2bf04dd0a7e15e829e85330af414c4297857a0a5a0e9c1ad03a5073e0d681ce83ab06b40ea423b836208ea1c2c2db070907360d681cc860b0b5c18243ad880a0eb21d5c40507550ea620283a884cf0afc133426b857e09aa11fc1b1047d08e60d88238847b06c411e4205835e0812183c2d7060d0c0e16b830285ff0b5c17f430185ae0c0219ac2d906690cde16c8336874b10141d243a7880a0e9a1e9c40307a50f3e20183ce879b100c1e643d188060f4220bc401082d105620084148837100420d4def85ae37ea21dc43b1bdd35de2028d769aff0afc6bf4e058082379c0784e03822618cc2ccc65b0b31169e2d381629c03030c17145c18cb617022eac65b0ba937fe096814e9bfb073400681bc9bf7017c23183069aab10cc00e81d093270fe42af841291f304d46aa48419326210440f827b11f1210614288409327212c4c9827d120137e60c482a30242051a6f9c1470b4717a42d144c1832e37ca25fc4c1097e10f26fbc0551beb010403742e3859e00f40738dc705c537ce1fc855f082636841644df185b2127421e4def886600740e9429b857a0a6a6f6c0431bd7015403745c98bb617226f4c015003a01ba6f3c01900dd379602a81d288c3118422e8552846b06a411a4841908209e44254de38c8615fe316857e9bc306b422c81ce9bbf026410b429d857a0a726eec12d02a9376e22084709bb3069c03e81f49baf1334264843c87630e4c1d84dd5834e01f40fc441d8aca10726e9c44105c5374630185829b9f01140784dcd8a8214dc2854dcb8aaa149a304c2d3091618246e442e180720b826e4c1a7010607e22b4c445090a0b3c0d3807d007215a22f9c62d0be5371e2fa85938bb6164a6e2c4310a3d35862318d608a8f151c2a18541039609bc0bb82229b8712e415d80990429193e33186650c9d37062ac82c69b7f0b3c170c44505c136f603e8d889b77180c2d7450985ae101c20283068a03140428485529b73020c0fb4db786ce023a2e7c65d0b9d36d60d58045037936ce05380bc9b6303641c2425f8572097a6d7c03305c201946d6c57b0bd9367e15a8d9e9b5700cc1704da985ae016c05683068ffb0da41b187fc9b4f17742e5c66d0b9536960b5817d0179167e332859e83a306b40e84d61835a35826d1c12307810d7620380ad06b936862f286358c6e18d26cfc1970595106620083ef0831056620182bd0a3a154a0abc15702ca05626cec28504fa26526cdc44303713666228804f05e1365e0ec8d95836e364e0338d918b6215ee32f857a9b1f35f42d94d8d827603c230cc6190cda16526c5c1e7036d36260168649816a023a2b6c5ef09b215b432484a485bb0b3c16e4d87834600dc0dd42e5859e0b926c2c4850949360e17084a91b0317bc6bec6590c91170e6be85c28ad307e42e185690bd60b926bfc4fb020609aa300c6011afb19742f54d7b8282024a6bcc51d047935de27d8103075135d60c5816308261694336862e9ae703a42dac5b50b2319342c84d7182c6188433285a69adf0d9c2524d6d8c0219742c1407789fa140c2a9407580ee003403a4d6788021072255c2d91acd129e2558421094d35ae06580f09ad3120c2544d67893a022c19a4d658a360a62066c42708dd032e06680cb03010d76267835c9ab7101c26783608c7f06c46ad45bf880e0d722bbc5770b7d185632e86008bef15a42fb46038cba170a2fcc5f90c0515be2b786148ad715ac31f45f98ad617e2304c31f0ae7171c2b986088b7719742dd45c58cb21712002c00500060df207ec0fd020200a26b1c0ff01f600a26b0c05f03a5357e201832306b905860b0815f0a2a0a442948d5d8bae19b433042c9856a0b226adc0cf047535660b3816f02a9354e0968d529aaf05a40b88154836f068c0db4d558a7e14dc100829c9aa7033c11e4d519a2213646894d4f93ce0da43f942df859e0b7a6a6c197058d) (ReplayFast.packedGroup 6 0x3b6a148cecb156a2da4221829103ce38fc78442919d962ad45b48443129a0a440dd82471dc50a4655a8b6908860a42765cab5006e00fc53a4b69929a3ab45b48ecb156a06cc7754b699d962ad452d8031129a2da40db81bb03c63b7459582471dc12da676585b70be63c245b44f0b869601fc11b4f09956a00c41724f038b12362255ac94d1d5a2ad47818a39005a2982783c64b0b12264255acab51e062b122fcc5f9046d3c1675b85c70b123ae26fec2c11b4a08aa55acecb129a2ad46fe8ad6956b2ad4781cdfd12993c0622082e51dff17b477ec56b08d93bee09f8eb8956b0af4160894d057e073c21881cd002e0814225844105ca17b42b585f50b162ad477d84d308d93bee160822b016226445304ef984962c4a77bc0c301cd2c061458b009deb00fc0198a389b5b00cc1728dad00cd3bce0f48ef18bda15ac6ed4eef8b0201a2776c5c305c937f60d682bf058237f2775ceeb088611045624eeb96d2112456b4ee9886212d240cc81911c93b9e02580689dcb091c5a44ee39d5a2922770c2bf1dc20a1c5a34ee183ce292258fcb1f1dbb0af415f82c11dba073276fc03f052206e276ec019047d293615e82bf04722c6a4c8c07d011d08ce7568a4c84630af415f82330462264276dce4d036d3b6615e82c11daf127404582049dab392c2374ed3890a16aa765cecb12993b4624582369d9f15bc2fe4ecd8886393418f4eb18182092c75841d5857e0b04231805f03a93b2e15f82c11bc13a1603f8e8501253b0e2248ec29d93078c763c10f00d13b1603f85b70b12024a761c03f052206ea182c05706093b06041848b06413afe03f80929d7b04fc0744ebb892212d24adc2a312b53ae603e80929d6f0a2c453c4851ba916ce2c385b2913b227444d82a5114d3ac607385b5063d2b9e2268ae380960bc256fc0e70b6a06e229fc53f0a9a142a56ec44d1bb52ac601f8e90951713ac064837c92a704340734839907620e41eb883c929b0af415f894d04722b7a4a6ca8b15620afc7588ae315ce0afc4a782bd129a0a944a94a8b95c60af415f8eaf15be2a2c4a6820715ce0a2c56e4eb3802206f2571c2bf050e3acc5718819903209e413e88309033206413d88e69d6b0afc1434eb39d662a2c5584eb39d5e2b7c15f8eb184863ac2545ceaf15be0afc6da8a8b048a3ac61438ae29d5f0af415f82389d5b0afc1608eab80aa07324f9c2af0ca1255e0b48171029d1fde3fb895d054a255a3fbc2a9055e267a3fac9f30fea27c41b387f68feb0da41b187f493e71fe44f9836514093aa601f8ea785ba38fe71f81b69d4b14542944ea19ace05a42df4e9f9d3e3a844554ea3862e0d02249c49309693a864d282b312a93a7e1f989a09d3b06640aa4e9b809200cc0348e999b5a0b7a74bc1390a3a0f3a71bc5571c6d3a5605180a500510a3e0908515051d13be2b18d6681f313bc07c82609d270f740a44e9188920b9271ac2ab1c693a3e1b188cc9d1b040c1d64e8b87ae205a06bc191022d034e06b80d303013a261c083a49d0f21b41ee88109d0b0f6c1904e83831e0abc2ac8281058d3a061f98e411c9e00a273fc4cf015a0d7a70ac0a91c2939c607c8e708bb317642ef4da79b4e08526e9c1971ba539f61c083a89cf7037c0c281469cf3144c2944e7782060eaa71bce37082539d61c08541079d39ce16d82d9079939c6277825e9cdf00640784e6d864614dc29d83d11cd705c42df4e698b46052271ac1210a2a38d40a44e6782e20f42732c03905ca398e0478e618b1617d272fc56b0bd9355e0ab8d5702aa02f4020806b0251397628d82030539014602080510051396e1b9838e9cb3159420a4e578646105c20a81650a6e0f4272ac323067d10662ed81230a26058c1cb83be8337066c2b284189ca70b240a48e518b421792148ce3f05c904ae0908290825304a4095802885230aac1484e4f825203b40a94e4d88e2392e2b585b09c93146c14e4e29856238a2148c5150521391e2ac8e45859214a4721c63b0bbd390607781509c7f16e42fa4e3d858e166c08b4e3b9ac609b271cc51d07a538de318863b0a4d38d629485a38b4619a2719c127078138c602a81d09c5f13142744e2d88b20742715c0f7022d38a62ac82c89c4f15947074e25825e0f42711c46306090fc61f88e218336105a70fc171017938761f68e1b833a105a70cc12307b6385e28983c087df066c1f784169c2b0c9c0464e1386460d720b0c5150a52058433085cb0429384619181390a3a0f42707c3ed08293836179835f0a920eaa705c1891c1315741644ddf833a359a6e9c55f0591195e2f386569b830f5420a4db9808606f26d7c19b0835166e2cd85e49b5712f410b4da388b237926cdc56f0be1365e28983be9b07104c294863b0c6135d62058c829aa717cc2d4405180a2014c0c04d4d82c618e2338c2f3075519be289862c8cd719ac137466d8aae0f74209466b81b208f2332c3f91ae9198e1678d828cbf0b3c6d7465d8062365a32dc1b11aa519660198dd28c13020c30446538576377a328c2b51b8119361678daa8c6f122c6dc462d87f6368a18fc1a31b350b2e15a82ca842b0aec10a41f9834e07e20fdc1a703f507de0d381f685d70b4417542f185a20bc2130c2b904c107160d281c4838f06940e342178576085a11bc2d3063d086615d821884270aec10941b98346)) (q (ReplayFast.packedGroup 6 0x2df45b0844100720b942f585f50c260f7c216857f018e2c8a2bfc38b16f60b545be8401080a101c0648edd06fa002c1c9804716de142416b8def086a2bbc0248a53008200a419f80ed0816235c1ed8a2087bf184c30182d500fa069c18e832116460324275837d001616ac1c98047089614245b7437b89160dec5b183b70afe182c30385c90ade3b7458e831d06410dee245844100720b942f586030c2a15fc18e8321164a2d441458dc88643033c11e431d85123752148c54502ea2c0c5838b09161a110401c83b705ca17ac3098edd15f6031e067829d0479025e1c58401080a100c10483450522025c5b28b6316c2031c5b34097809a025c5bf82cf05c217ac30a84831e3217bc6be85f50b1600e421f8d6f1e39025e16782e10bde35f42fa858b0bd6185401c804d087e3a14103809715990a461a28401080a100c5c28b9717262e34063c3b7142a286c1d78866818b05140494097806e110c2f585f50c2a184c2c585b91e1206dc0f281db03ce031403f8093011e02c41488b5516a20edc04b40c5969e091c06240979dba025c062caef167e2c8c131863e812f3b7403f831d01260c84047842d0162061c04d837f018a031c04b8291828a29646fb8af4812f0fdc51582570ba2169a026ca85009a025c556838d1e262e5204bc62d009b2dac3158ad908922a1401c83df155a013414882e4809b025c5b58a85007201342008403070e2e2c5c880c305ca17ac309837b075e23741f98a1a8c57013451883df155a2e440858db914b90a461ef8b95155a2dac54280390bea162c1488093162201fc70143df812e2dac5428039009a0e2c1c68b8b172a2e4416f85eb0bea17c4309858b0c56024c1ef8009075e0dea518c09716d62a1401c813b0c5a2ab41c58dcf1716033c59682df1b363b72316ca311509025e542862d172a0e345568097146304fc5ac409796d62a1401c809705be17d42c58ebe8c5b2dac5428039012e0b7c2fa858b00fe0edc5c5838b1af62ab204bcb6b150a00e45c1813d162201f404b8b8b07160e1c5568b9502820b7c083c5f50b16024a04bca85170604f4588807d034e2dac01c82cf009a28c41fb8f4b172a0e345568b91020e04140618127173636fc2f585f5056e162c04b412786763cd204bc07d007215a4049808f024e145c31680971ae13d2e5428b6b00720b7c2fa858b150a04f4588807d16d600e40498f13828a2d62148ca8516d600e41484e03827a2e0a6cfc04f08a20bba5bbc4eb06f9282e3028f18910703dc0c883af0aae380c209488180ae1422437c5f105bd0e5e78985f4827b100c203809f8116127419c404d97222dac6cf809f10de0e341c38aad171600f40618393072e2ddc44185e90bd617d42f885ef0b26162c30e8d7d01ce0acc1d98b6b007a22046cf84050806101c0268b8306763c445cd8a850862111419c808b162212144c88369094901360c5809f0aae101c2028def15ee06940618b6b007a0b3c4408d9f07aa28c41fb8317150a01fc09e82b7009a15c43308341094214b2441c03d01ca16442f885e89103367c200840307ea04ec1c6838716d62ab45c5803d0bd2030c505487586c621aa04fcf4b0802220420388750a9e14f41b184e91105027604e809f056d3d2e4368401080e21d444083630966220a6cfcb950802100c6cf881290fb390c29248398802100c41c487b880a100c79d481390263d2c43d83dd10f93d2e1ec83db1101367e0b6817502a9282e6e380e490f3186c2f648778abe367c05084bd1b4d1ffe20287ff080a101c43b8365141521de2008405142d21be202854f0a7a21bc43c84e909663d2a437c405080221dc203836310dd3d2e202886493e7065c2af851307ae0abc4f98f479c86149a7a0cdb514c52b767a08f47150a110456e8f498c8617cc16e4f47950a10142038db514c6076c0f38a65146a3d1602a8def00823d0e18580729e83297c542803d08820b942fa85b914e6082c53182531e113cfe13182869e7b033c6e74f3b85b636c279cc25b04693cde53c8def14c93cd620184071e6712441984f3180ae0c0256ec441080a101c56e8a791bde299422784709e5f155c2964ead8a3a04e414e484585620aac4224e458ab2144c7224e8f888a3ab2711c05f1c453a2e74788c49027204c74588149e5b15842854f2b9cbe11ba70fc1651c3d3ca622c8f169e4f086c0e8457f80fe15fa792c45706053c8e129813f1ae606ea790c49d066d392e72581b69e3f02d404a4f1d80fe023a78dc4d909493c6603f8483046d3c5e13181d29e2b098c11d4f138b26039a746c4fb1d193c4617f830700ae0c52787ca6b1d86091c5384f0d88923c2601f81ba9dc738a42b885dc9ca706247294edd819213ac1bf49af935e26c41ec88b295a70ac41558e9f15a53b2e2428ead85ca36042524b6985ca2c7e6cd837c956b01246d6494d890a12a41558dc8846708a423f41d5846607522bfc3b706410a460a08eb884670a445b48ab5129a079c7568edd1481075655a8b69088607541198031036e16bc2db85b10bee15fc2b58eda84673b2c5b48ab5088625340db85b70be60b9411941d5852225340ea8b1e9dc302d44c84edb889a012c237806706ce0bba6c7cd8f09493a166b484831d09378e160822a96bb019c6f1846e85233b2c4a6829104662da44a681d516ba113455a844303ce) (q (ReplayFast.packedGroup 6 0x394085807314790f7e01e803f0f7e2aca1bdc29105ce20e2148c5d1059e0a445c586590bea164c233837b0a9e1efc215802f07be039408585c887bf0dec2a784670f7e0f7c09f8adc8a9f10142038a3086f7119c2a7856d06f60e2c5ca437b85aa17441488b8b006219641bd85f48ba3101420385d08a9f153c2e4470f80622b621efc405080e0f7a2a7c291171600c40f38443080a101c0858eb10e1e21ec5ca80c315be094c1ef437b8b722b62148c37b05222d32256c3f302a10a461bd8add0a9e119c2218291085600ec791442b880a100c05f80c3070a2e521bdc405080e37bc1bd8ab3085613641058af88857101c2028def15d6119c215856d088200f417285ed0ad60de4236437b880e10146f78aeb08ce10ac2b68441007a0b942fa859306f610cc20184ad1b620e1c1c2870f15ea02fc12580e902822b72256c467085615b45ca80c3080e10146f78aeb088200f456e8f2315d110ae23380db08550dee440854f095a1c3c1bd8b8311020de422181e516be00fc58349538186254a256c88115da01540bd854b045a12b413581d2895b22045768de51c6212b42a7cdb9159112b625684430496083c576821b160a2b7401d807d037616bc30185cf03ee10b42a7483988ce0c2a256c4670857002c56e437988ce112c227844d08562e2c4408aed06f215b418585a686f722042564379889e11342158b8b06f2112c576837b1b72294a1bdc24b04a21c3c1bd8b8288571134227844b08ce01845bc842b03ce11a452987bf0216181c2848aed06220744113885e8c0f00340de442b86f21134227842b0e1e181c41c824915d1181e5bc841f08ce2a145298ea90c0d2a1620384051bde01843df810b0622207a215c53d0a96119c285844f089a20e4225842b15da098c11d80191e2d10ae5bc810b005e10ac2258b910b0217d4542483988ce1efc5298031085620e4542c6590c0d20e620f8e3e8e1f10142038b9a86f3113422783790b9118ae0f381b88a9f096c1318b21018208d2256caed06f7015478b4379889a113c20f8429089610142018379172a0b6c6d8838b0c56181c1c2803d017e006417282e30a1217ac0858aed14a22c842e7837a894715ec2c7437b9e7237921bcc41f0852181c1bc838d0c56030c01e82e305ca17ac2fa86130b260df407483af0276112c2a7853d0802100c233870f0e2210f41fa837b08d2262c25684e886f7100447743798c0e0dcc20f8429084e153c29e840108ce0dec1c780db0f7e2abc5298a85007e3b7c5c284690bd617bc3098d7d094620e41bc84e913150de61eb83af06f135be2a584670a7a142a5cdcb211bde2b825cac405080e2bc46f78b70972314240238068971710142038a511bde28f25c2c41f05c92e0e2028407167637bc5724add880a101c79b4a53880a101c5294aaf801603123dfc7bf151f002c1c68a5e94e717dc6cc4a5d834e10fc76947bf8416002c3df8a81150e148453947bf8ada002c3df49af876e2cfa3dfc545080205b40ba8403040e2a0414e8a6902aa29cc4d7828b064229b23dec2810f77044c316c59b058d15b60058a5e818b2b7453b400b809a100c203800b027a0a442b6812709220ce403c862d0f762c345818aa315fe17d42c580c48f771eec201840709220ce400b800f009a297455185f50b162644058820b00de28ea3ddcf35024e01340bf840102da05d42038061017a3b842c585f515462d9c05a8b4b02aa05143de87bb09660d8c3df456d80162e0c0268aaf170a0e1c55282d5027a2a3c242843f153e15b41704b8597062abc005813d151e0b642028403170a2a946d88a91153e15a41458a9a970b396c5c1caaf0522002c0268db5027a2adc242843f158e00e45544b79889e11342e44b07960e376a557c291155e36d456d4a85880a101c227844d15092dae00f80f08cbb012432e4b598bea2d562c58990955315b41724291801604f414881b304190a4601b804d08860a442fa82e516a90a46201800b080e124419c801f00f2003c09380370b16024c09d80f105222aa25aac4030016101c248833900f2049c01b804d0886101454f8b6716aa16242db81b715b2076c5278f4515d52d5601b8093028a2d2a5a7ced5036d2cb606780f096230d2c6cf4b079cbe0b9256cc4431b152ab622181b6954711041724a8596f237bc57c462d80722972005c00b071a18b252ec20b158d294e227844d14632acc6f78ac89457065c2af82cb1b42264a46ece6105c918b60268aa300fe18b454f844100720b942f5861506963c6411b88dd155d18b654f8aa30072013422082e51542002c20384051bde2a34200816d02ea100c0a783f5068217b42b585f50b1617ac30a807f0c5618b42378db7046e23762458209151d18b60ed820b151118ae2028407089e11345468def1541181e2028407089e11342e8caeb1bde2d7a2e4c405080e2bcc6f78b728b4f01042bfc05500e50f7e5748def16990dee2028407089e113457a8def16e90c766da8ace801701340058aa9154601fc54f844100720b942fa858b01260a460a28a9a818f110c6c34097876e3b72005c04d0716025c148807d034e031c5c78b8916fe2d9c16a848b088200e417285eb0bea180c309831d06422ca406484eb06fa002c2d58393008e112c2848b74818f01341c58097052201f40d3817502fe02342a2837b16f6) (ReplayFast.packedGroup 6 0x3af62228dac91c30ab415788e09d63125419a4e71845e39c26aecd5d1d4919961ec81230cc93a4e1b188569d0b3c441854e7788a611fa730c167075103fe135826901fe074272fc55701be1f7e1ee81128c670fcc0ab4631835a06c41344113830a104c31986310b32167c3ef81128be3132c2f847bb8502063c06f82ad0f75396e16d82d70749395e22381b69c830f4c0b783ac9c7f144c09185270b47168c0a34e3d87e60d1a714c10304dd380e31d8f2e9bef05941e74de587ba0ac404a462d82de09ba08ac18f01be0ab431681149bb703540c0437d81860df26c9c0310e1e012c6c94dcf820609b26dbc167075536c6631824b1a0526160c48621856219422d9c6210bbd056e01b89910b6606da08cc0df0221045608c815b02291f7e0ae81468f9f26143ef836513151f263e787c90f9b0d8c3e64da1831e38f26c5c81f01be222a6c3c139053d35ee02f81d093b7273c1b289da9ae7003c00b807280a70154029826e932707dc6e88990812b264c6d086268123025400080909adf0c2402b8f249aaf06640a74c799e560b92583c441160d198e22286628d4f3abc3534c35805a3c7a5cdc43f1e352e560c58e929723111416e4ad988a62b625c4c0d5047918ae221862a970b00dc0db4b8380720b925bcc3f31c810a3e155828e96ef0fb420b4af7831238a2170c2cf05c118de0d386368c4f157c313437b86f62bda5b4cb6916ee1ccc15186d496ef0a9415886be96d31c8c3a782ab0d812d6e220864c83ef01f424281f6968f06646ab4327864e02a41ad4b2989f639da22ac45308aa154a58fc4591e4d2be61f48af895ff07f47564af987022bd609783ce95d301741804adf82de059c0a84add892a0ce256cc48d08792a1602d818094cb0da44f44a2d945a30d41238c24945b094c1248c78814b0664052818090b307540ed81d7168d1a9e7878a748d4b063c089469b8d4a1a9c21e465997622f241238be08c3b08bc12b45f1898e10f22b6c3e31cad0c7e2a185be862306646d942918316051a06ec401080627fc46483dd14050276233809d001629fc06e8467013a15b41c587bf00162994220829114da29f453184eb01920e4c01f8b6885a30e4c27580c9163d06a6309837c81d70e4c54540dd88ce02742b6837b0c7e098c6b7409d94ca11041bd803d05ca17d42c985b9013a06a432c82d110f636e418880bf018603ac56780dd063e079478a8b40862321ec220803d05ca17c430e829105c60c4412983b116a10c461d88ace85a319640d4809d14ca110401e82e50be218742fa859305a20b8c34d8db906211a6e168829104961a6a168c0bf05a20ba234dc0e50d360ec4592469b870e2ca40a08a6c86230a4432c81a914ca110401e82e50be218742f5861315760304188838715aa102c1d946598352027453284410cb22c9c06082e3049636e4568465983520274532844110f636e45c38ad101860b8c1298b528623092c567839316ed0ba606180c1164903ae07580e5017e03046dc82d1164a2b3c11d825104c62d02168c40508060e120d4c37b013a0a4417384050806119c0d48385002201547a141a983522e1c061809d14ca0a44173846706160dec02a803d088201cc53f804315a23c8c5a941a985220b9c200846703520b441d7839317120c2c32c89e707e6232a168ca6505220b9c200840508ce0b4418589f885a3110401e82e50bda15ac2f585f706f20ba20d4c0db07aa0e3a04eca65088200f417285f50b72164c06d809d03520f541c7840508060b6c6d8838500220b4452b8b27037a2b44125862a85a3100c2028385017e004416d8db10216290c0de8a3b049603a40a18a4a835302740d48387171e042c52c41a9813a0a44173846706222994220803d05ca17b42b585f50b1616042c985eb0bee100420281a9021629541c9869b13f106a62fb803d08820a4452b8b8702122d1476d837b05220b440f38ad1037a004478a81a88d370de41d782e988da0d8c175409d85220b9c233831114ca110401e82e50bea16042c985eb06f614f420084050a96100c203885910b6215c42e869b05d22a1456e809d017e030c0608b251e2a142a04ec2e905a2039404e82b70316048c18d8a2d15b2295a516c3f707360e4c5168d7107792b76200885d080e215c01e82e50bea16041c38a5915b30d940324a8581b6101420183d507b20e3c07280bf0709299614882e708021014201846716ca29945428a4f0622042c42c885b10ba0e4c5b1838710c20f5c5b34a85880a100c5428b63070a00441bd805505220b9c2338f42950b29940618db9158e110c01d8a771e462d2a532c467001629da52ec03b1ae606e2529cdc701d106a6061803d0352298c56183df1d7906a62e783790416081c0d48b1916b62bfc2758a5c8353030c01e8a5309d609240d480e9051604fc5344a53807a29b477d8afa947b08f4440c207053910ae56a814315850f7e1ef8abb04a62c621efc24b04922b0a1bdcaf315d6119c1bd800b14c90dee23383df08820b942f6856b08562bd41bd829106f21004202840708da2204518c9ed06c627e2440c393070e2bc2215c0db06f61004202816d02ea100c1ea842b13ee27e41ec8151118d10ae23383df0522110417285f50b260dec202840307262bc416d8db115c20e1400880190856050c5744659875e037c4b8442b8182)))) (q (q (ReplayFast.packedGroup 6 0x1dbe1ff83f907fa288c1fd8e8914490f3613e892c874f39a42934357865a0ffc1fc89f0865b0cb43b7867106ae0fe44f3832d079a0e9a3b7c3a7065a0f341fe83f906ae285a1e6c3e71cd90eb61f68346874f0cb41d383fb07fa0fe42b18a26874f0d5c196853b07f60fe46b689fe86af158c19643559f7a0d7a1a9c8cb12e2037c42e432d8f060d5c1aa8353142a0fdc1fc832d07ce1dba1aac2db05b20b5c720432d8be23f347e38fb9087a0cb42df817d06aa154a1abc3530f0628541fd83f9070e0d5c1d343538f0628541fd83f906a60d5c50a878306a60fec1fc83ad0f161e342f8835f02ee286c1928fc4875b28541fc83fb06a61e2c3c683ad0be20d621d6ca1506a60fec1fc878306af0bcc4ff43538f060d4c1c083cc86a71e0c50a832306a605c41ab8e7507590d4e1918783142a0d4c2a18fc106bd0d4e1918783142a0fe41c083cf02de0d4c1af82f313cd1e0e7068a1507f20ff43c1878507f6289c7338fb3064617c47358fba9f6728547d94e6787f60fe41fe8a271f860fec1fc83fd144e399c17a89f89f773ee421e832d07a1383650a83fd07f20fec7dd8a26942b105470683e11429383620a8d6702ce05a470683e11f7d3f46191833c8cd304e428e829a874319a42f382c886ab15041d08354875b05f40bb83f70aa60eb47e0c2f31f810eb61d683c906b13e2e19d8f8a9f9f0ac432b46718a7614e43384fcd886a0bec7e34fcb87c2105a7e4c3e7141d3f1e2f8835906be0cb40bb8fc59f3610f27e1c323142d0c7e0b78177063e0f4a7e0c3f913cd0d560b8835507a50e9e1d383a502ee15241af4e6189de13cc7304f8b9f1610f250ac3fd07f60fb450a4fbf87da0fec4f24fbd82ee0eb2733c35906b6150c73343cd87960f342a18e6a9c7304e471c4fbb87ce285a720ce4106b13ee628c843c9f6f130c2df4fb5814e0d7a7d9c3fd07f2285a1a9c54906a60eb27d8c0571f453ebe10d8d7a9f5b08946bd4fab87fe0ff41fc8f8714453ea626f85529f4f003c0374fa585e60c327d1c04300e52ad602a8b1e824b076455a40818c0602040fc8125056d3e8627582349de7113c779498386d20d9c4c14f9f8fe6279c1b289e09e430afc27a85528607022c790405f80be0c0a7cec47708790c0e23183029f3713dc1d54f999116018c4074f9788b2074a7cac8550fe6018c4884f9386e2184630885ee9f2311f42744dab814236aa5a2c2b11e9d2d0e5a28b4303013e3e25e81c10ca53e36278843c81af0a1406b4d6d89e619c6179867102ee0d7a2cdcf1d1ada3c6206bc06301ae166c7034f8b80420cda7c4c4f30755045614081149f0f158c20a4f8589220ce27c1c45f0aa516d63fb85b49f0306b41114301870a0e3a02dc05b06013dfe0c982c88b6b26fc15089aa81c716d4071407180ae01c27bec2af0ab23d1c741466b82062ca46bb8d7b0cd5027604e804c9eeb115c184847e8a03123c2804887854a221a4d1c2d71ee923f6444890f055623f2458c8b113453dee2ad855713bd3de62208b82994f1124653462b806218aa7bbc5631bbd373e27d8dce9af7118c6bd441987f610627bac45b087934966c082dc96b32d641724cbf83be07946384c85997e34940ed8c849ee7004400c80729ee317042f04f6f999e325c0ed8d3e9edb004c00d80728ec70d8c3b144d188a613427b5c2f316513da669d8cc903b632427b3c59b05853d9602a8f5e9ec705bc1e74f6194e617aa7aec4491dbd31ce6628c8b03b634aa5d9cc7312491b965d986e503ce076466c4f4588ba073a782c84d075e270a768ccb71796076463d4e93827e3c1247dc821120609ec47d4c7392460d8c48f4bf59b7a37440fb4bbf9d26217a5decf4513d12ed60418ed097672ef45d981db17e91b9665281e118e11a3634686e5075e1ba25d5cc73177e2ed45d581df17592efe7ae81e503ae2efa7aecf5d17b131ce7b081e903ba078c6394f619ec2319c0f08c869ec3079c0ec8cc0994f11142208ca69a93110c22384491a913d7e22e81d09ebb076c5db4f5b889e3b360ed8ecc9eb33d645f28baf03b62ee27accf59192a07846344f5983b2079c6664f578c0208da7aacbd51906076465e4ee193660a1442a4ed39236244c1b189188373111c0dc415b8892056a40ac8151da5145e28b83c09da73b847694f53832e063c42e4f51832e1aae0c786aa9e9f048c1ec8290936b26ec4da89bc9e9b110c0ad4f4b8aba0b2a754c4491d513d161b189e0936b0d8c4da4f438aba137279cc10b1871195e2ae84dd0cae382279bc16702ee02f24d8c2d706192056770818f03122052458c9b1054a0ac445849b193620a8c46f45a38a2a04842d14f358a26048c1ed83be8b47168c2944f2785522682792c5df0c763a920e2c04f0389273e1b289ce9abb357409548c1854e0aa446047b3854a0ac43d94f23891a12d245dc3d711753c7e61c8ced049631ea6dbcdb71acd3c561b489c88f831f0415782b10f611f063e082ad0fc139062a185491c81086605082189caf00dc72b4e939d262172789c20101193c462ae82c6934722f44d182ab13b922b615288ac9e1f029c1ad4f09809636560188d949dc3065c0c5819110193b6e4ba897107ae25ba6d8cdb119453b5622d82fe93b323041ec89d891670a8415682af116533562278cd49da7213c0c288bc9d7f27244e383631381) (ReplayFast.packedGroup 6 0x350455885f50b723c34123825319fa0b3462e431984660b6c6a18ab10bea16e4786824704a633fc62f82cd8cb637a41c68e9c8347108432c81a307e61c2a0d1c1a3004e0b3416b82d905b6093412983f3071a31645168c4318b61124558823d047617ac2f98e391d1a098c2fb876d0ed630b41ba84511b3e0c642d4465985b2329c32c83b7067e1db232cc2331a8a2ac42fa85b91e1a091c1298d0118c210ee32d8e9d1bd1108621d8c9105ae327c16c8ca11932009c00a8c0100fe19642c1858b0c2a17d417284211e1519661ff80931b1a309221dcc99007230021bbc0391dda07da119c9b10cca0ddc5f48c990dbe079c1198d4686ef26c41bb843b06c21c241578766887719946484377936219941bb87090876196412386df03ce08cc69d443b936219941bb843b1d52079c0f181d9046634841318cd6846710cc119867f00c61a7232cc4331d52079c0ec8d03196a11fc1138d548877009c11d86590dbe076421d8cb48cb31c24123824b0cb2314a33bc3ed0ea9196638d8709045e1c9c12582430ece35743ad865907de1a743b083d711051966013801501e10dde4d88709004e0b6416d8bef17da2ec41bb871b04762f24125822f0d322e9a1bbcbb10d862f54224867d13621c2432c89b105ae0b6c746875b05b22fb45f78beb0cee009c1668263047a2eec144804f0e4e0ddc17285eb0bee0adc18d8d9e8d870b645f682db17de26c4384802704a2090c5d38bc9047a0a2434cc727076e0e345f8467d806600fc5d84665802a06f231cc445094a360432641c588a207121fcc2d705b23c3a1b0c7510e720d8436182d9073b0fcc19f43618dae1d7437a82bb1ab61d241fc855703160f746ae874106c21d1409185130cca106439a867d0e7a12f431c8395073a35c41df467d85ae0b64787830b0cfa11f41b4874c8ccb35743a0875d0dea0aec33280f70d311b5e3ae86f505ae0b6404c80a10dae19f21b0cd5b0e921ce416b82d905b638e41f383cb1ce6150c0b883610e7a1c9415583dd05ae0b64696834b1a65356e39c813b0f230fb46c746d79e1e1cf2366c6cd0f221b5a3aec2251ab51c9e16c82db0e4e38e43ae4d9387ae1db23c8c7910f31363e013801505b603c41c7479187b21e42345c3af0d151b3636683db07ba1e32366c6d107ae1b326adc2271ab535762798e5a9ab7352439e874d06ce19f26a4c4cf05ae0b640568360994f04bc7394c9d815a356a06bc3af01ad2e3e5c78922972f0ac444e495b913a22cc4ad4611867616fa1b7c61106dd2e3e4468de5124d2dfe09a8f1296eb0d8c4894b67854a3a9247bc28104ee23da5a4c287047a09ba310c3dd0c420ac470185de966b123424785529637230474f4b0d896210f2580c55707ba3572497c92f06ca24ea06cca6101b235da573c5490a76142a30ccd49194e327421f8c9a873f03dc1d781170c320e7a4d2c2b313492b56183843106712b1627a826e953b11042278c7895030cec75d4a538182294a439c36510e529d627983a888f311e418545238a46193e32784dc94c313ec7144a599de22d6a526c10f1dcd28a60248a28945f081c1114a2983ba3b1a512c20f03ed288e09082ab029122ae0f38d92913b227445988c11155285e1238ec28ad30a2c2b4434389420d0a50ac21f03a10e8e1d1830690eb21a4431c87510c528362ac812307b6394a4cec4f50a1524b6218823d01fd1a86350869f005103260648fa091cb15247b2826c91bb124419b46a78d4e298244dc1af035608323ffc33f1f0a0d1a3c1c8dd01211dbe21c84b4895306bc7c044a3965235ec6e74489857e03ec6ed848789ea09aa208c129029d05ae526816b158a3b94526816b158a075415f8eb5166a075c12e88e482d736d454e8eaf16360af40b5817308222d240a78a75049204fc44d4411840e2c045a443ff806a04fc04943f7888e363c72b4357890a12a205bc35715022d9c01c8dbf0bea162c3b78b67094200e46df85ef1afa111405b8ad5040e1e0c58643cf834e01f415b4357972e02dc1058ad4865b039c2518068816f28bc20083f70806101c5408037079e29641ff832d1ade2dd45b3844905ca2e3c2fa858b0ede02c405b80b3125a2dfc19f807f06961ffc0498357141a283c1cc839b090e122409184111a9924b65408037079e29645b3844905ca17d42c5876f016217bc6be8407080604f458687831f0a1e1600b8fa68f0702c42008407172e0d1c6c287fd06ce283a3b7c08f132201fc586813d16fd0ffe1ff8b668c930da449643ff950200dc2248ea687fb398c32643d387262b9a1e7ca8107a62dfc09e8b0d00fa0f3a1e9ca8100fe0f3e5b383cd806e11241d2c64d0bea162c32443579eae2ac2196c04d03b6027217cc4f3074904de22b82fe826704cc19683ff07f604dc17c83ed14190be67c38132826f04cc09b838102660cb41f08faa826f3f2c0b283e1079e14dc20a4133865a0ffc1fe83f914461dbc1ab82f702660ffc1fc887107f20ffc3bc877b087a0ff451183fb144a0e046bb899d1f720f341c083f709e6141c73e8a2902de01dc24a83d282670ff41fc83ff065a288c1ab83fb144a0e043b782f90ef61de418a8785026e04cc01480410f051e161fe83f907fe0cb4511835707f628941c0877b0ef21dbc17b8fb91f920f3a3b7c32d07fe0fe41fe8a2309e61dba3c1cfc9071d)) (q (ReplayFast.packedGroup 6 0x12e42aa85b7018e148a312c1ad035e300c6e48c0a8977009c10781ad035e12cc11580b11322023c03f8cac886b005421c84351f1510ee0d782b103560a7c3a183db0566009c0d88297025a1a3c316869303820a240d68caf18e2303403e80370d3216bc2db86030b1210ec6ea866f097618942e68653011d1a660d581ad18e23c3466846938e320ac435e468f8dba0ac435a42c5804e1a3c16281c10d251a3e0d881af052e04b414c850d0c5a0a7c0d587190e3a1a3c35e42c5835a18b434982c504ea0a1c65b4693836206bc14b812d0532143414f81ab0dba1b9c35a868f83120f6c2978e46858b0a2414f81b1035e0a6414b812d035a32ac0b2811b0a6e009c34786c10d96156413c82c50bca17742ed85cb1b561a4c3048e168d270f541eb841b0d9d1a3e0d681ab18d206bc65581b1053214341448679199e1a3c66586910e6e0cec6638cc51b9236ec78646918312391a347c1b1035e0a5c0b282990a6e0a7c1ea83dd07b6106c3c5462d836206b40d78299052e1504316464f8c9e39e2343c3d507ae1b9c09781548d0b006c009806e8d0706ac21c81af096a0832340c1dd18dd12a60d881ad0631009e0138227095119fe2b08f90898b1d1c34b83af0e7d12a633f84c5004e12a434186810ef20d9c3424683898a009c25486870efa0d943c9468186d20d8c341467f844a009a33eccc31a4e19ee0ed8c888c3b32f40ed8d208a5b064c7a544c58a5a06bc0d680270a76088c0b48b77098914b670784c5804e08943408027035a06bc2968773098a088c0b4841c8a5b009c25483670ed112a605684cf095108be09787fe804f08bc35b86f30e060ac4013801b035606b400982290db2226c276c4e30cf90e9e259889a845f08bc1ea80270dee12cc1a3422f8a5a1bc401386f3045219ec0c986f31136128438182a50a2a391a013c7010e061bcc0d881ad0dda0abc01386fd0ac60fbc35b867f0bba177c2eb863b04be1bec14f83e10de2106c147822f02ce2b14377425f87b61802013c6f30e061bb415781b1004a06b41d386b70a5a1bc428a867f0bc2177c2cc85d30baa18ec6e583d507ae1bec348828104be1bbc530831909ea1be45a4802701b62b7a12fc6f30d220a0407a822f0c3a39c412f80db0df213b456f8e7c8cff1bcc74186908a5b06c40d78232874f1bcc0cb87030dda15741ee83690cf60e9c378829f0df627cc13f86d8874f04ec37987030dda0abc14481210a2a14b41d3467d80de3d6233cc1ab035e14be250820c853f04e414f452d8de21adc058870315ee17942ee85a10bae37e401a81890546145409589931c8d132626482228a5714b4297852a8cef387c03081ec8ccb133c7584027875e009a32dca0711960f6c4ff4471889e110c0ed84708cab13c423245c38ab23d1c16245a9855e236a294c3f50601137600a851b1f3910de74f8b1b08670aac4b3429f836206bc28e829e88330f7429443f9988e136462443cb856213021d9c2b502463b8a1b0c4f504d90b6e2ab841285b3063c7a542d78942391a04bc0df1e9d009e07b86a4802b025c6ae82d7002a363c1b08015194e0b641f786ad0f1a1c443cc80271d06144c15785df0c7614941a1877085af005420482d7075e363c65386b30d26170c1b089f304fe1a3a16bc0151b1e329c3c4870d0f020f5c2d48360804f157c2ac879880470ac4506401d876621e416f401585ae0b6400a801d07960b6c01183af0d39008e21b8761003a10cc00a401d886e0b5c013801d00460c2c3b0402385b60b5c16c836306d20c2c3ac8f0f0045009e21b82db0f2a0ebc357401d886e00741fc86ff0576119c00a82db05ae0b641a0865b1e1e1dec05084190caa009a20cc3d50d5a19f41f381850f3210643c640278942009c26e85550f31196e32d876087f310dc00e801505b60b643ae83410942009c23386ad0cfa063c7e78798804f12dc25c877b1a921bfa00ec2db003a0da4011c3af0cf1007616d83af07f20d8c3514015886e0b6c013801d0046005433f44378cca19da16dcd5d05b510ce16b82d907970c2c271834085b70f2c36483d506c21e2421b843305621c3434d80df1d06394416d468b8a0e0c2a33ec027003a008c00a867d07e619fe3b883af0d4119f634586d08ccb3ddc32dc2d71bd20c3232cc5e515ed0b6e16c82db1bf2051c3958e390f01051e0c48123028d180628985d98ab2149a2e1c6a9075e1e322d4c43708661a6c3c087890a263df221dc07f091607e2210c07f091607e42e18ab087970fcc3b543b98bb20a3a1bacdc705bd0c6627a8268859b0d2c5c186011e3108ce0968296812f199404b41a3849a3c32072cb9712b5025e210801d0866068c6948ea9156217ac2fa86130b723c3407282330f22025c1c68c530496094467a8d0d1e2e141c7b4409785b634dc16c8d31004e34e404b86cd19ea35e41e5423385b634dc16c8d3104660fcc69c838f012e10ec67a40e59a522ac42fa85b90b2600fc166877707de1dc40728ca71b2634e2072c13b05b634dc16c8d3107aa0e341f48c530eda030c07283b9032238da166cd291e1a009c00e8023002a1b1c6c7838d18a6037c35041a38842068c18c824704a60b347548027002a03c4129824d003a10cc5168c431e2e141c61681db18c50c6635d871505620d82166c01519f22cb462c41a3884208cc16c83190346) (q (ReplayFast.packedGroup 6 0x474391874b0a2a048425c8555033a0ed41ed801b1cf2058423584690cce198424585db0bae3ddc1df828f0e8e13ac1b1842f0c0a2ed20cec0b10e8606743a383dd03162c042d18e351d8200d45aa860a833b06741f18416823b226c250811d1eee2bdc2ef863b0ab21cbc28a8524823b2bdc2ef863b0ab206bc20c83dd0a261454398872d06c618241f38ce881f3031c009813b16d2047c0708317004e06ac0d6874f031208a444d879b094212e432b84670eca3ddc358879706c61dfc7878f6905e60ebc3c340138386038418b8013073a1b52009c0c7002606d415782a50e09004e0e1811f01c20c5c063889b094207cc08d82a900261c8c396872f0a26065c12c8e468027046c114889b0942004c233833f07aa006c2ac8f250239006e013874b0e8612e421d40138452006c0d581ad00263d6403980f91ea21d1c0c8869681f3145444d84a1042a1d2c3a3855501f23a941b186670e7618d478782db05e6131210ac89b0942391c1ea833e83e708a444d84a1004e06ac0d686c10d7e1b4c148851509721b3c0cb81f31c8d047e0e18027041e047a0e1c7370d06031c11482150385038606380e1051a2da41548027041e066c11542a9835610e40d7822905510a36148828c855308341f884b4852308a470e8682851b009c107822b03871a1416240e1818e070c07042598e660f5c39642158eea0a9439441c38386085439982af0e09085615282a10e25084637582a50db5070e3a781b58e460aa4383411b825e0fac74e40e181c2031c08d874f0d821c8c3a381b501f3009c10783d507ae1d0c39b812f074e03e20dac74f0aae145436e8027041e06ac0d681af041a128475286670bb638cc3a1812f07d2332c6498e9d03b608ac2718d3c8237046c3cb81c31ba6178c31e81970dd6009c0d581af041a06d4146879b097212840d581ad0f362a0432b8cc703b6323a0dac1ab035e083425086eb004e06b46658c9319d206d410881db04523d0c3cd41c3832e1bac01381ab035a06bc10681b5094208a410a879a823703842ac811d0bbe18ec08d812b004e06ac0d681af041a12840e186cf032e1b1425986d3042b12e40f9c65708ce102c7b441c381c2156408e85df0c76046c09583d50bc217040d881ad1ab206d474e8ac5025e02c401381ab035a070c0f981c118d2301c01b8677198a110c3c141f38e3e0f5c38e41c3850a09e434a41b5835606bc1068027041e006c0d6801309da08aa095c027041e1ad437486870dc2066408fc3a7045504761648dd30d55046e2ac80e1018e149c013820f0a26145439686bf025e1ca41d383eb01f33a7411540e1818e009c0d0813b16d203e408d812b02be048408f811d0e461b6c339872f15ee0f742f085dd0bbe174c2e5863b0bb214c42888217042a07040e181f90e2e171c254856704e21c140da80e104b104ae063813b16d203e408d812b0bca199c0f9412b818e04ec5b480f9023604ac2eb85dd0cc207ce57b81ab035e1c8c3a385150aae14bc20c412b8bb61684063813b16d203e408d8027041e06ac21c81a1035a06bc1e086750dba1c8c3a3828f02560f745ca81f3052219bc1e1803501821d0c106822b096a1d2c058836313221cec2c18323056e070c66343c1835606bc57b85df0c76107439783dd041a1284797411b81f2031c1e0811b004e083c70d822a897721f457b441d8ab22bdc28a85df0c76226c250852482370f0409d8b6907aa107428a84bb02361b7225dc3d5004e06ac0d681af0d060f8c44d84a115021a446638c8f19ce1d2c3a1821103b610ee2aa864e883b0f5409d8b690e461cc470585e50bb619bc39683e30e510f061e085651c1e1ca21e0c5650782383c39b43c3835606bc10684b30e6d0f062b28dc102350b160d581ad035e083427184b31eb21b8208dcaf70bbe18ec2ac81ab035e14bc5b340f9818e04ec5b4873301f204843a7811b0f2e374c2f285a10d6239ec389428d89661dd208dc0f902360a3411481210e9e06ac21c81af0f36382c2f285db041a12d42b685170f1d0a36013820f04561bac0d581ad0d0a3d640d581af09c6083208dc77f058a1e5c08d868906ce1e6c713877482371dfc1628f770f2d03e61ea80f90e42046c3cb83d90f1e1dd4146877f058b0d941b1868904521e6a146c323081634c208dc1b1035a105c0b3826f0a72105207cc1210e9e06243758027036206b40d781c104f232ac6588cc705860a342f085e50bba17542ed85cb01f236ac3c3877f02360b143c783d907861e5c1b98e60858b059c14fc38114e9046e08d878f06461dd208dc3d507b2105c3cb40c7836206bc14f8299052e18b428685370236059409680c70e9e1bac390878f0daa09e40c482c5083a10ec1e0441d8c52179c7038f4b0f2e10743cd42c5835e06ac162820c88770f541ec841b0f2d0b1614480c70dd618b439081af062e009c0e081ab035a10ec6558c69180e37246e882c48877031c3a781b1035e0a5c09686d5055a1c4a162c03709761dd2063c1b1035e0a5c09682c5018e1b0415786b8886b00e475c40c7804e06c40d78297025a0b14347862d0d26070414c850d053e0a240d581ad05621d0c1ed8679041a10ec21a80c718ca31b45fd8dc90e6e171c2c48c6b007212ea063c2b3035a031c31286030b5e3c3460440c785620acc01380370e6e12cc25d874b0b12) (ReplayFast.packedGroup 6 0x2dca09bc405080e06e2002c4050bae0f542018005026d06b6086803d03470e5c2f440dd821a0b8a002c38b02a60f541c78db5000a2b445b28ab10bea16e45b28ad103462d4a002c0dd07aa0e3c0a9800506ea36d40e281ad08b205ec2a5821104d60b4c06782e7061a06b42eb83d500aa0104014832b067d08461ea838f02a600146da81c50c7e368c1088acf158e2aec51d80eb006615bc437421184222d8c5928a550486078c7ae421184222c7452780eb021e012c0f180311dde185a108c03f156217ac2fa86130b0203ac521810f009617c20e2c37502f6152c1368af115662bac31f8ab105a22b82002c3d5071e0b9c1ba817b0a9606fc136863f000a366418e86770c0a2d8c12e8277038a16f42f9821114f90c761ea838f06ea152c0bd81bf04da18fc5b28b2704ba0c7416e85eb0b7607140eb8db515a10c765b28449088a2b441058b92800b0f541c785f70bd600145b2821114fd00162fb85eb0bfa15bc1ba854b02f606fc136863f05ce0c743028b1d164a0b7416f842300090c762fe856f0bfe15dc12e80eb038a09de0eb831c82a70dd40bf817b02da05d45a1842b08022c542848ae502a609dc5a041538716054a284c375080205ec2a5826b08560b9c06e8da30619100621582e702a60dd406e817502fe05ec0b68b43080a152c20181b11e76033c5a0863f072609b422c82d306ea05d40bf817b02da2d0c2eb8401080a100c18680550082102c0148a27065626ba215c3750a122cea0dcc457060d054e2eb83d5080a100c09bc301003e101c3ff40dd82ea05b406e83d502a503761ba813703722cec0ba817f02f605b45a180dd15ca152c136838b0c7e2d0458a8277872619dc7678a8a837303740dc82770802100c42d885d07ae218213bc3750a9605ec1368401080a100c76d827713360ebc4cc41b981ba04dc5b98af30cfe2a9c3428ad103ae09440dc8b9309c6100420388ef11da0d8c47841b9954e094401d81d7080a100c22381b90b5e16ec0e2825d164e3cec5c380c308562972342c37502da0f542008175080605444098db90c5919fe6da80dd15e60dd42a5817b04da2b440eb867e8d070dd40bf817b02da05d45a18ad10cff18fc5b28b270892090c76f46738ce60a0c13f884a8ce7207c14089008c5b05fc0bd816d02ea18b206ec375037e04dc2eb817f02f610040b681750806037476d8b79037a1a0c2bf86730cfe2d0c5688251154d1a0e0b685d702ea2de42bf837502ea05fc0bd816d026e06fc339867f168610042018db51db62b441268b528cff0dd4200840508063b6c205885d13f22464312839305062a541c58b408ce70dd42008b3b0b922e2c205810f10b9193e79d8b7081e30104078437586ea06fc283809c8c87116423f4641940e195c430415382a6037209bc405080e04da215c14316a50dee03c802886eb141c026837b0c9e10ac1ba800b14c50dd61ea80db06ea0e3c43d83de885701341bc844308e2190c32085f31afa2ac45a5842b16da2abc1298608885714846b483570ce50dd61ba887b07aa2b1c55d842b08820b7401e8a528cf3076c754437587aa2a245638acf0856030c074c03d06ea03a233bc3931b3119d65598adb15922b1c5318acf15a20b841c98f608a13175c1ea8403080e115c28480170ffd037620084030cb603741ec83d7119d19ce5b0813d160519be2418485159a04f455b4667880a100c5918f3b16f519862028403165e3cec5c6465f9496042c5a945a38b46233a32bc3af13f9193e6da83d5080a100c75983008c7b078452c462d9686295c0848aa68c4b042c0868a468c232c8c1a58b208c173bcc5ad460980763b32291c18f0a4518165928393164117c60f180688bc7284c1b288048baf0f540b6817502aa175a2ecca0f06ce287a2ebc4010806171e2e38a2114360f6c46b45c78b8e236c1eb88d48b8f0f641ee8a1c85af0b5c27441f390b207ca2d1c8ad1169166e422880b054a20322b3c4e51f5114c66bd8b288a5f27b41d788568a573934387452381ee1ef200dc123003512a61ed84a88a2f158c750451182d2359a1f5c3eb025e12fa276c05d150913ae23d82d2898b01440a844bf83320542230c1bf08c2116404e44bd815600a225dc1230562365c2548629021a37ca254c1231b2e16cc4c2447586ce1f32239c0c306fd086625e821888d70f8420d81671cf911a622c81ad0521116e23a841f08e510f622d8f82802b0054586443b802a3ee2208c015082104a600a8128885f00547c6441d802a38ea20cc0151f390fc600a85f0878700545a343c1802a2b621dfc0151d290e9e00a8e80874700546eb4051802a01421cec015097d0b6e00a8d6281fb005407e4029802a00a2169c01508790b3615889851c8614aa162c4f50cd50aa619d8f328523005403b849b087900d601a859a851f130c33f428d88fa0c5212fc7570ec61d7a12ccc4703b6308210ac4450cbd084601c82de83e7075456b81df1579070e60281db183106d60d881ad158906ae158825e83431114166419d814e18420b0c5631c1d04ae22f83a2823f157c7bd411d87b638fa07cc2b31cbd038615088c0818f029c2df401b87b639ea009c0c7023e004c36e86eb0db608442ac889b0a2a128425d86eb0dba0a44374812b032e391a009c11f03860384063801302762da407c822905a6009c0d0889b0942))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c2f586130c2a17dc1c9834b01d20df2062c0e7007a0b7c2f586150bee013420380471ade2dcc1a58b11176a2bcc55a8b0a8183101c023804d1ade039c01e80c9000a02dc06284451b7e17ac2fb861503520e1c5b88b7b06962c4424180e9046e2bc406080091b462c9413181c501ba2d020d4c13d01ce00f40628dbf0bea162c00280b7070e2c2453e807d07fe2d42062c005016e03140d48387024e2e32062c407008e01346b78005016e0e1c5b8834b03f617ac2fb861501d203140608b2481d310b421480e8818303042038047009a35bc5b880c90bee173c588823515e2096c6d141a9800a02dc1c38b7a818b18542fb8407008e01346b78005016e1014201822d1e7619845b882a90cce06a458880c5156a2bc20d4c4050806199c5da86110696193a074c237000e0bba062c2491611030e6dc8ada813b13646c2404d8186039c01e804d154617b42b5844106f206b423680e7007a013455185ed0ad6136456d84710139030e105816d01ce03240d480c301d2031409f8ac283f717a407341c5800a02dc1c38b86835b36e4023416d82da039a0d4c04d000a02dc1c3809d159e039c06481c483470154716415384523e7a073c005016e0e1c5b1804701921014203838d16ca2a7c0738d6f0a0e2d7c59b8393021a20da073c04d06f2027402380c90c1236e4563406996220d2c50585fa808f054c034804703c603247ae8b65000a02dc1c38069008e078c01880c903f63d740648b6301ce2a7c2be859112a5039e5148a4d0ba1011e0738005016e011c1c68a88808f001405b838701ce28ec0348ad1021e2b1c01780db01922b3c02380c31c0208442c6842304ee06a2034c06901ce2b440d185b716ca032478641a381ce2b4452b80310be63a445b2406980d2054e52780e702da28ea034c06902a505fe10d820c82f7001405b8acf07122a22034c50701ce0c740858005016e0e1c02680c900d22b1c567831d088238020bac9b7075e212a0b6c0c91d8501a6064804d013a01a4315415381ce2afc0648ec3166d039e00280b7070e0ba41c680e7148e28dc5278a55035a295a073c005016e0e340a9838705d203240bf817b02da05d40738b41166e2d0c54a86250186068a073c005016e0e340b68387019205d40738aa5021229f45a8814f027e2022073c005016e0e340a982e901920dd4073804903ba0844553862d01860cb2073c2e9000a02dc1c6815306ea0dec16a80c9000a02dc2018407154e18b42e480c305c6012c07384250846107c222858d172617dc30982b705520bbc239831b16f90dee00280b7071a0dd40648405080e043c0d68a8d1bde2a841c98836835b032406181ac86eb001405b838d01922a7c5b2810912a6163c2bd861b14520ec42e842e9841636d40a985070f7e013400280b7070e02740de800d001e00441bd82e9040e0e5c1ba80c9080a100c20382df01d20f7c2f5813f15aa17dc51a8a7914fe0f4c53e43df8192110416f80e90bd617bc09f86031afa2a1c534894d14f50e5e1bc8a4b0c7a2d2a1bdc54502ea28f21bacb1d14ee2db47498b0286571f8c3d987fa849321ec57d413783b206da034cd9100d1032600280b7019204dc1248253151d0926064809d009a04dc0ed8ea9169504de064804d026e2b0c18e8ac7007a110417285f50b16092456d820914c63bec55b4249826e03240268ac708820c7401e82e50bde35f43378f1a8193141c064424580aa3ca2034c031009207640344137800a02dc1c3824906562c9458c8db9148604dc026809d163a07841bc8a58826f36d41248a91005e030c16a81bd163a003409b8a6d164204fc0258245040e2bea122c3cf0b0610d2064c1fb019209141248b150657093c2a281751101093e759823c849309141278249048e0cac54a8db5157d0cae283831d800a2a3c05b424f845a09141278b3307be36e4525802f0a0e013404e81e10092197c03485810bea2d6c5a542d1801a39ba127c1fb153509161688db5049e09141208a9a849f0b440de80110a8a05d4103829d047a36d458c824f15210b4613881fb019109de56783930a9d07ee002838d016d071622181db1dbd001600283750a7a152c285415382a600f40198a3682a72a7c0178a4e819303240a98a95049a2a6a0a9c25104a62cca064cabf1512093c5614047959e3bdc544400586ea05ec202854b080e054c00281c503f637bc6b7813704da011c31f838b1b6a09dc168831d007e2ac42f585cf0656295452180c917150cae0f18ec70d050c765b285d1149e075c087803100d10b462bc85810b9e17d455885d1163a2d8c064c25d0486032213bcad1158e153c51d8211821e077474d41fb838a00140a9837502f6152c5b98b5f03f6011c1088db50c7e2b24136803f156201542fa8a510b023b22108c00516be07140a9837502f6152c135827683f707ec00281c502a636d4564824d169907ee0028b5f05a207140a9837502f6152c1088b21036236d431f8321159209b41448ab11eba11642f581e305a6180c0e88a51163e12041078041160a0dec0fd4211800a2d7c0e2815306ea05ec2a5822d04d608446da8ac885a30714002815306ea05ec2a58019019e04dc1358b5f04ef2c846da8ac9048608467ae81d703c62bb46d18a50838b00140a983d5080a100c180838f017e006443d813716be2a845908245035a) (ReplayFast.packedGroup 6 0x19ae24d849706f9199e2fe836906c61f043f346618f4621ac1b488688a330afc27a80dc8323287c4358191143110464bf87d706d225f21c9c50508210cd615f839286673ac419a83330a320df2218c43108fd197e77089108cb721d475f8285176517662ec8800813f027c76b4651860619a476b409f8cd2027a327cbbd13cd0e5e1a08397068d192674588ca8c7f0ac44cf463d86c217c62f888fa88eb1f2449787c908ea192231cc3f106bd18b649287c706d2248a315c8d911a20d8c46b46218022379a2b3c4830acd092e1258253048e30da125ccf7049631522b9c4ed08060abc2e744618c6e15cc760441189fe037416942778ac209da04ec43f01390e7e0c4839e87fb004c208418b888e0d5a095c18b0cd9017602e812a87f706fc23043b380660ff21cfc3fb0765069e24286388103069c040419183220e7a2bcc18b0c41123622085788197123406543c380260f0a2fdc7e50762271a098c1310bf5189666d8d13090a159a21bc0e5086e227230dc34106720f9c1a345f19b3a17c22ffc0530a0117f62fe85ff055e0ac445146178c2e213c4b182831215185e30b828104fe209230bc83b050a23ba308c2851065182642580df1169181633988e88bff258c15988bc8bfb237c4ee82ad13191076318841c8bf7004c101829c8bf3035402341a19a2a346c60a8d23034234722f8c84d04f2210a163cda7058d0cb619681bc877f004c1df45e99116247415889008baf0f744f545d18ba223f415882a311fd174644b888711110456503885d1376232c08a89708b9f156443e86508407080c169443388662552070c0e11349172615189aa8b7b04a42d7c38d1aad164e1c780c30601164644f895d056225d221ac43510a9163e68a8ea9190516360e08cbc8b072ebc7618bdc8afb3c1c6c241dd8afa078c0ee8c688afb2ebc0eb8bb883d315f40f48c9503c62f920f4c1e503d22eba2becd1118f6079c5e5457b8af62f940ee8ccc8af707a40ef8bb88af300e43c1451d8a3a31ec63481df1929147628e81e503ae333206cc2bf01b115de0ea8a4903b22b0208ac559022915be33d8cc28acf111469284a48aaf320c69081e717a9154e6418ec31a29153e0f181d7177511860ea84608a6314c4530454b873a13a2292c5590a4a390c74145459a562f740f08cc4848b196c12288cf07b2280a29ec91d12320f74445451d996e076c6884129802605540ab8041025113ee6498be303ce34f216bc4fb05ae130449e44fb89f6242a16dc16f011a0b6a284c29d026208ec14c4501857e0b6c014804701aa09ba27dc90f09ef155c6c140a38332369479b8e1f017a029405144038806242a276c93510520ebc49e44dd838236aa21ec911087a2512262cf9b05a50dbe220836e893f13dc232448b997231f40ed8d168913077c0f28c6a8387070c5fe4479971e240a239c2bd008d11a67c98b8286f300fc22781db06f10c760f0831c86df3d24236434b86de36fa092c4490249019e74c80668107122c041834b0bf22c4222ac04903b23af221ec1c1132d10d61d789e2885b004c014442b92fa28ac4af44299206248c48f887711c5021e0438028884b246440f83af1229108e65181e91761107e2cd8816880f2184425880f0046216a202c48f0a3d100e40e83af120d0e9e28d84ea8147028c1d343ab88ae3e6a0bcc54d02f20eaa200c3dd11750f7e28e8d8687a70ebc07c4393872601321e2c821111a037c47541d388c2074a1d8c36513810e96160813d1b510e5e1e2809e872713e41694389841e009c1d1437f893201321bec4ff0a0a01320bac9cf0fdd043e0ba89ba82130df4087810886fb2e940868be082130424629437b97963ce46864379888231e21bac4411e562e0a196c01104750c76024844f16b90c6e2178f2c85ef0664096815085d708f411c80fb06c10ba6101849e85c710b4240837f076a0ce216ac0371e390a4e149820c856f138473b42a989320ce2148c521094d08d613c81c1046909de15e84dd009909264b9896b06c625c2122c3dd07ae232211bc089066d08d60f68f711c0d084648d87c512323ed45ba41fb85ee11e20fbc38107ce3a5a0e2c3630f5106b601983a483530104060418183120a0408c417b89e6142a06cc4fb020619ac06c8029077e04d40234005800a13b20b6c00508d104f6002843c824f001426240e9800a159a073c005052103760028b3481a7001424440cb800a1402064c0051e41029600280a4818b001422a40c3800a034a028c00500a101de0028076818300146b540b7800a032a026c0050aa5011e002818080070024001808e801738c41374005880e001405b804701ce01340608039001635bc0b680c3094206b45448ac9071206846df8acd0cea17ac09e81a30c06289455b40c382da011c061816d080e011c02680c1001635bc0738039000a02dc20182a904162b24568817b159a0b7c1c9807f069617ac2fb861505d6109c11b40c1809a297c0b68f40809b039c0648ec3035a039c060803d018a0b7c2f58603000a02dc093813d06e6101c023804d1ade2adc33a8adb14c607dc10781a2818b039c0608407008e01346b7803d01920b7c2f585f50bee184c2c980c516fa2dbc4a9867701d62cfc57782451645031606480e7007a0b7c2fa85b9080e011c0268d6f018a03746dc8f0d1591037607380c1007a)) (q (ReplayFast.packedGroup 6 0x406113847d00220bd4080843485eb089c11484351f2a128c149c43d176d071e7ca8bd4802311f410c8010835306a40e388188023004c23b84e705a611f427084d30682127424c80c9041a06f4008823b1aca03e414942c7855a0b1a173c5d105af34147548c7a855311140d642958b36107c42982a310910a4e3128d0484e71f1448983671235017e02f82728507034411d40e7835e039a13ece7f0fe909e66438ec31a2d09d66f783a50991045608a8f5484e7373c17f8ae908be09b2056c4cf0159073e2ab842303ca073a056c0ad044509966e781771b5213e4136425b9c920b4a125c441088a349a11fc033007a2e8a117c4eb0427125c24d8076840b034411f42019af60c320fdc3170779073e0f18bf2838f0a0c13941a984ea06a44188279105906a6142827d129d04562a78114833b0fc406341919c5a00644964101894607346bd81cf02023e6a09ec45708fd04563408bb081ab035414e410381a208f2005cdb9001503ce79389ca810f0a8415789ac80a704f44df82b31169002e75a800a805706a402883f3045d002e0438075017602e47b98d731eda002c27f8103005601042d385ff050d00ae0438f7300ea02e405d800b0206141427f8507044a35cc138828700560814106402b80a601cc0158075044a14c47bb80b91ee635cc7b686050cd214a41a0837f022a0b4c31c844b08c603cc0c88685084a092c7b784d90d3906462c8810f027b0abc15688ce81e701840794103847608f41328293008d002e043807504523dcc6b98f6d09fe141406e800b00ae01cc25a804107260a1c4d18103018e0c8c0ce82fb0601040e79881030551002e27f850501ba021c03a80bb017208a46b98f6d096a18e400581a9071a046c3ff400b850e2ca40438075045213fc28280dd096a02e47b686390726082425082251ee6002c0308271010e01d41148f77038e14142838d73067e0e3c3ff83c91d5a0fec07c8191027a1a140facbbf01be19220e3c3d507ce03cc0878bbf0c920b3432b8a06836b26d41568648832301d4114806101f204f40878f5305862efc2f08599022203dc0baca3113f504f67b48ed281f31fdc2da897481e7091407c400b8452355c0ab860502de0fcc774823d0015021e043868a81d300dc7ad40d99cc62ac2057cb7f0051021e02b80870c42141427f80af061203641438e2f041a086c0ff81fd043a08f41be8a6104de059c27780e90026176417a868e81d3147c1a08673068d036600985050a9608aa06bc3c512be22841588980810f13fc02b80b9017601b41438087020635dc0da80c300523eb4074408780ae02ec043806d07fa0e341e14087844a35ec11480b9017606a41438f7700da13fc057830900ae0b9c1388013041a14040f8866b010e03a4045820101e60d0406c838f06e60b4c17a865b041a07c4214806103223afc43a855d11663684125821301ae076c64b40d987aa10ac0098d7b05a610dc22582f5049610a47b48c7304260dbc0ed84d9192d035e26c8190815f015c00980af017202ec036828709ea08946bd80d90a0203a405d80b900ae082406b40e9803e1a2402340d78452141427a801302de0b6c2de80c10d0e0cec1948592815f02bc06b81610612188402b8df500de0824057822b041e0a1c12d802b002614141c9844b08c6133417a813d0446151c4ab823d0512184407485fd0cce23840ba40e988ea31cc16f85eb0c0616ec07481c7000e07ec0fa81db18ed07ee60f8dd919d503a66038dd91955035e14384f50a0a1a1a057c28709ea082402b806f005637d43c2801309420c2413884d30ac2137c25984af044e03a41698d7b089607ec17a80af0666035c72c83ef07c20f546e28289052a0b5c1e2c3c513960acc45b43c5855a16a216bc421078a1a0a14ac95f13020b3445040d78a1a134c143862104e2035c132823d1af20a2414a8301008e0f540c184d3085611e416b85fb14560abc51042d79ed20b5a23cc573084211e451082af138d11e678282af0bc510ae41a897912fa0ebc21540d78a1a09bc079816f02ce0a5c0a780d70cea36c4516869b08f119d640a85730cea1a76125869b9e0231ca06bc7d712be20d44bc897d01ae23aa125c24b19291086639836f192a307c67584211a6919ce19483230ce50c0e181835c810f09940688087008d0ef609183bc8d330bd419282d28d2f075c7544695838a0da4439450189ea1402102c66b04091a4e1298f0c8bf300a4068c0d10bf11a462b1899c84e7206c139881c897f04bc25f468f8cd60b4a25fc3e9097d0a0e14188f68d07308c7548c4a8cab072c32a4495892a1a0a344c26f026a08f2343c0dd096919d633a85fc8d0b25c441983af12d91a0e41a828512bd11ce11d80d501a211cc11c4275850609fc13a883e8cff07947544495850609fc426437f892a0dfa337c3c9071d176633785d8855335dc73e83870ffd04561548add019103e608a8a2b12ba26fc42580f9116919ee7b28fb48ceb22cc782467386162b5474283c7027919be3fe880306ca2842336c91f124a0d9c3e3465b92ee25fc1b1897c8c231f3c4c187d906c61f72302c1991bfd11c623884431c95086630286730c2225720e9c0c903a5084e32d8ebf10ea063c16185dd0b9619b4109821909722842336c949075e252a21ac43513cd036606c81b114c107163d581c50f49) (q (ReplayFast.packedGroup 6 0x12040bc81d502d62ce455e8b13034a0b3c22482dd08a208c46a9417984260832060c021002602ec27780b9045218e4327850309e605e400984eb042603020dacda301fa00ac01080b10a0e348c65e8c151a2a346c0d0844500722e0c2f585f50bee162c6cf8991069206d20dec0bb09de0084233806112fa23ac4a8895f046a08944a041b5895633820a8c44916b103f60108229041200ac25a8ebb1e46123c07283c300ed030603684eb06fe03f2015c021004b12544818821050223aa010c0210682004c0a881bd0056009405d8229016213bc28384fd0a06037407483c1018226d45df8211036a07d41428c38818308a41244021864e06f401280c1004211ec16984fd0a060dfa010c43900420ce2060c22901810c9e1f381bd00560cfc1a3832700260f043378076864f00941a3833f09221ffc01084eb1ae50546015802501760fac1f9833f02a202243ff41bd805602ec05c800b02d60afc6dc81a9157a2a4c76184731df103066b98431067100ae01280bb0172004c193802b05821534060402b816e00aa060c00b064e068c02081bd004a02ec05c80c1071a0cfa1e1c1d515fa2ce40418b3c864f35cc24d83f30785030620e8473013e08347c286690352046c0708b310181009605c835f064e114c263849900da01ac216802505a50ee61dc8af6893302e41af82291ced11ae2f38e08883705ac5378abd02b62bf21f2c3e51b5d0d661f0838108d6106c2a08df6846f0d641af8177046d11964f487f306ce27821dfc3bf19aa352a050c9f10142251a231c83312e225d476d888312d9117e4fc899b1ce2269a0fac22903e9053e0cc8e1f029d008e4de88cd1402008c504431d89b20c721dfc44d08a2335a0a6c3bf029911762e386e4887b097447a442f8c72193a1e8c22907a110a61218ec283af075c66944019c46088c0568ed487a336cc327436f86de32121decd3b17c20784664436f994a075c66c430783460802079c45f060d021e04380f2866710044ec42c38586276c1b4843c81fb03f47c4429d8a7210a20dcc1b906190a0e25980e484eb2e9462a81e71845035606a826581ca138c10fc00b0629041e0838b8282f7150c1e840e9885e13ac28540d582f60584009817b096210bc259822b0416082416984eb0746373424c8633033e03a410f822308ca05c4132829d03520354251421f8582087c0e581a905060dbc78f40e98c6609d4111846502e2099414e81a901c203a463d427588c60c2a0e3c1e905ad05ee00981d104560b041058209096a3c8c75d848f00ee0ef425e845d02f614640d48509038e0ccc070827507de255c25d445d84563aec2b1845c877b3c8c75d84110a2e0ef225ecf2304560b0425a848f00ee126225dc0130c721762251c0e11e3d021604286388637090c682414587b60512120c24106351086265842084ef0fa413b449f8ac605ea24ec1e10a5505160c784ba81fb05bc0bb80fc828705040a2814317ed126e0078b6a85b703bc076802881ab08ec06a8238828330e46878141182109ae16d826a86070c0c05642939e2a1f9211bc23705262372152c98112be0a944ac41078072041a24cc30b062a015c6fa40e99d86345c60980e9197111e66d48def044511761ae85d88867232c46383af101d0d6e1ae8d7b06b5107e1f885be87f710dc1af42c38fde0b0c3f643c591461ec41b488a4870705a4277435b86b60d640558f5e81cb03941c18f8707da158c0658ddf1bc50e0e1c180e500160c541f78052874b168c1e2863f05120aac2d14393937a282415888cc8707082c00580e50726158c0b08382872715dc20f436f85320382139c1db17410396283827281c310cc44e80e501c10b0e1b183690fcd09ce005820904e60b0c1b78e1f062a014c2d78e9c86df0c541b742c384e6082400583150586387c1438263052e03e2161c00b1bfa004c115838907260a1c231865484e7082c0058dfd04e608ac1438f37062a004c13884f5074a3d64137890111d224641168197058624442f080a30ba6362c12b43a5862a004c25082711af614141c9838307f61174051850d1f6a0e945df89b50a4a11de5048a0706c627d2139c00b062a37f40098209041608941c4827308ee072c1c94477845609cc6b0821f06be1fd2219c0e5086622721b7c36f0455112e3e2891906d2246a21ec367139907160e2887106ce21fa21bc0a9097910ae4af88b7054e2682214c53b08c9108e6a789e888430bec24f4273815a09ca0a6c14d0296011a20fc16b1d522b0207ec08d01f90ff60f08a3884e73d6413943c58b9226fa195c2950ba2018c1954333866608aa1dec7d712fe0d9c4bb43a592ba25c444f857912e9032e06584b4871f25cc4b883690fa90e0e27f8686846f124411b437d9cfe3584056436f815a1fd2199c0ad1ac23272120c241049a2ae212dcaf71209080e101825a8653059c31e431b957a091c589405380a6164217fc7c30f5e0ac43e842f5890a3a3a16dc17705b50a4e042804684ef0e0c57a40118022004c0e8c4e3095e0c6a0e3c2391e3d04061138d7a802300442b08ae709d10046008847d0431004623b80110aca004c11384e11ace059c08081d11bc2006427a848704ee08f2080c0110aca359c0b38361044e11f411481611f2a0a4a008c22908fa00440808219038d0406113847d0022040421a84a30be1) (ReplayFast.packedGroup 6 0x2440c782c684b33b0c12c8c8704a61472173cab105ca1104643425984b230a2171cd7b0cf50b7602a85a7000237d216cc229104d0ab60f08a9c855328bc11542a586160a8e02180571f6201be000806e84f33e643db4065816a00b42c0858b00ca001c6c442678bde35f404e824b840e30ca124c00100e5087603e82a880db125c0364135831e04d2108c001061908160008fa48407016450a41ef804201d207ec30901f906460c88de083d7004c10141d78a260f5c1dd4087810e0a920dcc323018d057e18b8e188287130c11480d51f3d021619b8085066105060ee8ed08223057c48788f3055a225a06cc1430282305c09f8c44811b037c291405f93d60f5c4f2400980020444005800900be2ca2004c211044a3aac0008229177e075c0058111072200840588061136a0a140dc85e10b8208140d9820b040e07bc0f580d91836023421f84d90011036610e8d1919ba036421f80098012027210ec24b015e2e0c03e83c30bd508161428204842308947558001045226d45df81d7050a002c01080b100ae3e8c102c1c3091611dc28e82af0562123413c41d7800205d61148ed2822304440008229177e26d41428ed28223002c08841179e220812088c00104522efc4da818f02ea03dc327806103ae19240cc8249037217842cc85d5022e04441d780db07e60bdc56f8e4f047a121c22f41d7800208a44da806103ad08163138a0483af2efc0ba80f7030209220dcc2d91c0e28120c0c18f055a3d9c0c041b190ba1e841b4885e82f326ec1b489bc82e7075c64d412d84c61942094c441037103362d8856b0199040e222857c819b110c26c80cd07ed03ce1cb84aa81a70bec17c40d192d20a0442a40b78a260f5c27b405b9c4602b402d8400811f023c05b8db500ea030e06a820c816f0824020808f00de015c03a80b708fa0c2a05bc38d068e023c115804100de015c73f8e210bb1023e1c68d591b6a010411480210002066405b857f1bba0d1c19082670be224444f482f3011d02de1c6819902aa05cc71080b70173000406a40b79ab236d4020807300ea15fc02b80a5004204b411480b115ce03e428e8210811f345c6788d11142e321a046c207181d02264f589b3055e25a203cc489091501b610e84d080d7000479b4047862a000600580010416034c01080b1008e30646438d17156217d42c5806b0412338a035c0371321011e000820b05ba034c010804703862ff47548c12808f000410580d30162011c63e803908820b942fa858b041201764c88c74808f011c05881db1e9a0004069805d0412337202ec679008f000410582dd01a600840588c05041200a66338ca900fa330422180888013113c77e864680030b7406980210002306460d8c051826110426c837917fa36d41038bf7181e00f4765400181a6011c16e80bb017201ac0368021016201740d7808d000201e403f8029011e092c17285f50b16024407980b70012354409f83f8801302ec05c802100ba06bc0468079005201fc07980c3016e0004004820704960b942f78d7d0bd6184c058810301a2321c6448c8117360d2c1a482e281a302c412582e50bea162c04885ef1afa16e40db8ec30cfa034425341039a3e32ec1bc8c7e81e73b6459e40d185663c7a047c2dd008e0084069805d1a2e32e4103832718f9023605880af1a32345c65c80d9087e113c046808f0b0a15ac23782070915023601b820718f90176058805d015e34646778cdd1a2e027432286031d6e341202ec00100fa338c6548cdd19ca110422782e509b23bfa023c2dd01a602ec05c806b00da008405881b1008e01741f5808d00f200a40688a6f00fa2bf2046c08d01b202bc60c84d91835036668c84d91a2d02366dc808c815f092c732408d8c32022460c8c0518260de45fe40899cca122c1b7405d804202ec05c806b00da06c429f80d1015e08f2023c2a303620b7406980bb017201ac03680210162082c02382250412040c068802916fe02340b7805d018e2394102405d840a373c079826c808f02ec05c80b10042034c10582a300da01ac1f58103036203440148089008e106c70a805d0676105c03c82dd0252036447c850a81b30b9c0e1848b0a3a05e406c8d751161106e248822909690fae0d88ed9011617e206cc03901b10f0e5398cde86df345c63e8f4d19b90c9e01b81db08e10bce26c856e820707cc20d40d3802609c40108dcd15ce06a4064806d00d602ec05c80d30052089429f830b1af60c6447c810285bb08946bd82a380420c2a150c42b054622bc15088a085470a8c156895883a7373457381d2855715946b381831bf60f5425083e100a627ac4f28e45136509ae4f589b3055e3b0a11ac22901c908c622784430939084e05a812483eb0c2403a41bd8c0e38b20dccdad000e0eca0dac0930bde0b82049c07d0b8a161c6be88a701260aac1ab415f82be0acc15888e682bf22141578888829300dc7628b848167057c059814882f3321465f836e81fb0084038c04300e1030606080fc826b0a1416540fd85e619c4288835e81830bcc29d85491b6d00ae0dc8314804300841148f74804302ec05c8229004213bc009842f001601ac009806d005602ec05c80d3005211ec27a82bf0a060b4c109837f011a09ac09a8b888057008400980bb01fa00ac05c8db9037a06d428380c109de10d423d847305a6)))) (q (q (ReplayFast.packedGroup 6 0x3a3a120c039174609040f3823284833de42f6856b08b508de5fb822f807208ba05cc0b918762fdc1048c3100fa082c6108037015e311c2218c39046e041c1738ec301b217ac153833b0c06372461f42379876082c610826b187102be01080ae84673084117c20b040e312461c8bf7186206d622281b483eb081c5fb8dbd186107060e086530a6609820f9c4fd02fa0b4a0f6c0b5088e2e146ca85b7000e3c0a0efc3e11cb101760ef87b900ba230c0d7c0010a0e0c5202ec1af11b201740f9836903da1ee20f9c811035e017446184090d8a0ebc469862b07e235b20f6c8b7102207b4454827b118600044468315044a37842c6889883bf01740d781de83db13d40d788d900ba1024362862b06d2230c3dc8001044a07846bd8f3704d907860538638835f06bc4688135118506be11487b906ca017646b805d1186223445b847d102208a43dc818d050a04d446882271132236c2ac82cb0bba172c7c788a90d22002c146413584520354147405d91ae204446c88b7056a15740c7888d050a04d42f085e50bba16642e085db1eee1ee403188c300ba03047c388d307aa38ac1f088db11aa144c115835d06060c5c0df83bb03da0e5426b81ae83bf0da446c41db89c606b20eac0c508fd074e009839c826704cc2ba41c3826616920b1c13302c506ee0998570836f04cc29a41af826616b207cc0f90466014a0d6c76f1dd20f040d682d2826f00c409b416b86b214e429b816a835b123c03b41a5890e06a20cdc861050a26fa071cbcd1d522eb201dc03b01c606ea0a2c373028905ce06f807e80f3122c03c817280bb1ee4468836711b1014602e8050831701740e9418380ba08da0a6c05d0299032e02e80ca81cf0174073417d80ba0dfa002c05d000905b602e816c824f017409340dd80ba0372052c05d0149031602e80c480ef017403b404d80ba0132078c0f11c0a00047b9416b9cfa0e047b140ab80ba06bc11740a99af63d7c7da40898152255c0be820b09be089c271822901aa12cc04440a982fa082c26f822709c608a406a84b3015202260b5835f1af60222054c22901aa12cc009819b02a602ac05482da811324440448f5882fb08a4057416b8336054e0a9864e825303dc2af83af0f75040e34c841e80ff312c001c07f18ae000c62a8bf91ef217bc6be85ed0ad6136422284a501fb109c23640bb888a3bb431b400380fe315c0818ba50006068c1078055163e30cc5fc8081888a0dda001c103174a01fc62b8445059e30ac04080bb01fa2fe41038c4d007230cc027848505ca3a3c2f585f50bee0f3c2c58d9f06ce000a05dcc5517f201fc62b808104ce3de2040cc2b02523134228804f184600fc0d2807f18ae111416780bb152e2a6455885eb0bde17dc6be82f11b3e0d24588834f06a2313c629816b0cee0e641cd84ab18a230cc2428d85031616ac04084d309b6143c6a685d903060e1c20b416b984604a46268c2b156217ac2fb8c530cee314403f8151870e0d1a094cc23185601fc62b812918aa052626c83788253040c5d280bb03e9040e0818c2300fe315c2228bf90c9a17d42c58dbd0495040e08181b300c209d4754410382923aa205dc07f18ae02c462584450176308c0818ba5025231344558f0918aa05260f18507187104a60818ba5044a02ec6118c4b016235ec0928c2a820702ec6118c4b0042002c62a867f187102ee08180bb18a9040e0108ba517f201fc62b8c4b088a02c41d9820700fa30ca05dcc4b016201fc62b820718662fe426c8039020501fe03f8c550416308c05d8ba50e1e16dc2f98b5b189502ee625807f18aa082c611844317f20824619807d1cca02c4057c0d500e901fe5fc8c4b09c60394104820b187230cc611807d089206b45d2802101aa190c34b8c2a80bb0174057807f0d4e05ac0ea8213016a02ec56b407f80fe02bc02e816b03aa054409480e509a6052452d8a391466113c0ed8374829305ac02e80af02a2002c094c1f3036d02be105807f80ba05ac03f812916ae2e6452d80af040e3abc5418b0f0ad22caa057c16b1732075435380af15ad04a60b5807f02521a9c0b58ef503aa113c583832707f904a67578eb5040e052410381d502fa291409480b1017505f60ea860b147e29240be8a4080ff36e403f417d8516075415e82bf03be10f20a4c1d5057a0afc5388a6b14ce29bc12e828b03be23d203fc00b02d6017477586a705820af41068ed700fe07cc0be8ad716ae2e040a48aaa82fb01740f9816b0d4e00e40be81d4836f3aa455e4149827e052203fc03903aa002c0f9807f173205f62278b0680ff002c15e832100fe2cc45608429162d01fe15e83210016090401c82bd1d862b2c03f84830cc6041c2908ad2825300e40ea81bf0aa205f415684d3055102ee0f0812880bb141c160805d017608aa0a8c2bf0351052e11480bb802211f403a40af83b201ee224803f036e16dc2f982e080bb00846d24051818a142a014c0210162122c0e1803900a20b9c2fa858b00f6082401481db00b901ee2208039004202c433e82f3069611a41a484090011014601081c303e600047b98d731eda02ec05880af041201ec1a3815100a2052c0784151990e096424540af990e122c01c815119c501ee0108c870916070c01c8001045202c433e82e710aa27a40578ec30bea135426d807b00fa08942c589b3128a) (q (ReplayFast.packedGroup 6 0xd8c2ad881501620f541f3814700d6060408280b71112201c44883af0205041648784ed0207044426040b7902a04441f383d50206100c4848413016e18bc250861f0209040e05383d509821a340818210830324c44478929120a208c1d783ca80d701ac0008315040a0eac498888f0dc624ac0c080150bca057e1a085db02bd051e48e888b122e17a448081231ca639146e985e50b42176c0a380351c310606498825b111d058e18687f482af34ac662823117b904e628d82e880370acc00d4127888e3612028c4f100a101b6270806c81df0a040c040b3830e02ca076c32306b5017e6458f011929004672a87f4800b00142eb88c2800b00443a9840902a6029c02f83d5025e03bc19780051f6a150c13b80ec800b0f54204815300be004405380ef0ea60012077c5bf0a863892002c199025e00140a9832f05b612fa076c199024e0c42008c40902a6108c009805f081a103c20583d513d60f7402e813913c6004413889b3059617842cc8271017a3e54715401182a6108c009813902ae130c07680ef086e0fec7db801105fa0cbc16d4011860a004209cc4c307022be42a0835505f610ea082cea31c31039e31a812b0bb616840c28f4f02463864082834d02c502f60e7886b01ce21a405e8e87109a21b402e82b115ee177c31d85550272211c28a85268273039c43480bd109a21b402e82b10d3e073c43583690f46218c42a820510ca0004112882b1042009425c81a3040204e20d1c0e710d202f4743884d10da017415884c115ee179c15a81cf10d6155443381a30a260e540db413982723ab472e820709d63d6205ec0e710d2073c43180e7039e19840cc80a7017a000442a40e790da0fbc02e884d15ee177c31d85dd0b960ac47bb87a303ea073c435855501ce149c433851503ba211a0fac3d51f0d07760e7886b1d5a2bfc0ee41f187de01720eec1f11b8620aa0e7c69f073a158442a81cf0452035427441cf88fa21520dac4d917b106860a98fb50845064e19e85d88317013c1298d12827f0944126807e800709441268002822b07f410640e78326041a026c04d01ce3732086c4f50839041e2ac83a10c0103ae6bd8f4506bd03a6105800b0a3902fe70e8074817700243fa4073982200840f78c1d1b722ffc0618697156a301a037c06f00e502be0218ded00aa092201dc1b304e2077405781b303ba078c13881e917ce160c1218bc70176116400982d3045a111c03b8be10a360c8411e807f017e0944086882f007620c41dc883c8177116400982d30366125c10640af83d21164271847f0117004c27e850301ba03a2020c0eb1b362ac201bc361035100b6181821b06f9001e0458c83000e2f5460a8037015e08246868d23005a348408381f509b202ec0208072820f00b4686808b1906001c5ea80411bd618742c740418116320c0038bd50082154c129804e815f3054670807d0116320c01b800717aa00b46908443015e07fc686810700e6015430e8aad0b6e17cc7bc8d14820f001c5ea80411a2a013c09f81068177022c641802d1a42110c0038bd500ae01541df861d169d02be0458c83005a34842218ce1182a00dc691848515523452045c0071b722f52040c563031500b668a802d0102134c60a80391a4611140098d0d0116081c5c18e8f0aa617bc2408d7d04b2129a045cc150072348c17a8ce08103001c5ea8f75004208ac73f820f005a348c60a81a10102338405d808a805b001c0578bd4800f018460a802d022a001c06a4115805a08cc69084e30c86073c65e402d9a4606d46418c15005a08cc69080611a2a084c08a8dbf0aa617d42c5822f00ca30d4670813b01be2c7c168804e842706d42c741cf982a06d464182131a2906d60e78c15005a081c6708d0d036a3452119c2331a4608dc64180310e1e16dc2f98dbf1a2908de68a82331a4610fc0198b5b0bde081c60a8ce101263432119cc15041608246418ce1045e34520ffc1f501a9001e68a80070892111464181cf8416348a003cbd5045202c41d9800700fa36b467081ff0466190c10381ce8467081c08a41ff80023054112830d17aa35ec68a8115040e082c670821d1a4507d669081f5190634840ff820b087e348a0ffc00117aa30540168d2101620c4c112820b1af6348c18e8cbc83eb00045ea80b1088622ac32e8d1b1f5a32f20e2c6950389038e08580e28347213443684a910cd05ae1f0816a826f371406240cd819a395a05dc1ff045502e62f98ab0809f30ec0278c4901722e8c104820b18622fdc1178c20809f013c26984d9088a311c0d18ba3047e19342fa858b0b7207d46108137002630a432180ab09fa140c2758c31060e05f410780bb187d068e11b804f09b2311c0d182331851022e045861b095508ce6108ab10bd617dc02784d9188e008400984d31eea30f427e8503162230fc0be84eb00e9068e610803f0026015422c81a3163e083c61880bb187e03ce28181f2809f2fdc01c804f174603cc6188233045f01f41e640f3809e2e8c05a8241188e08bc6108125156230a42fa84590b160b546f88c3e809f02e462484450482311c01c824b18522e0c74785eb084e120c24285f7187e30c40f78309188630f402782ef0cee0d240798c4084b30abc05584191379092e05c8c4900aa068c58f820f010230c2120c03908823de42f6856b048202e462480fd81fa) (ReplayFast.packedGroup 6 0x82410580e919d6056c64a400f983e002c0258d2b1a7e003c64a851d00f5003e000800b1a22012c021800f00e5012666680490066018405880691a2215ec033404b9a56307c0258d3f041233ac0568be5045e082c64a40ad80d2344410582dd015a3252025cd2b00962f9416e80af0016325468880ad80063b0a025cd2b088a19342fa858b00c2012c7d780ab99d602266de8c1e809734ac5f280331b7e17b430785f50b1617ac2fb80b11a5e012c75e8215015602241a4836d05da0ebc69d40ab97ca3d64052cc1f013f36f4049c20719d502260588be51a56012c75e80331b7e17d42c584a1183e0d046de8ceb040e086c0f48f3f013d021e16e851c810b3aa464a4083802601a40e8407781aa108a039c10d108101b605282d0808b011479e80cf029901563a98f77033a054a026c005098100fe304895c806f0034348402b801a345a013c1410849005e0848e3c801f005c007806e803f0e34027400d801a141c0a5401187ce0042006c00d0456009c27e85030a0e007c0158f77006e11fc0ea84570a1a00fc25084050236205474481a901c20224003403f8a06007c015803708fe07541a080c5068d00de009850308f604240f98340805700340138de10456007c0158507004200fc05880bd010e32dc68280cb024a36d463d402b804e06a200fc00d045600840138de109fa140c283802b056e11fc0ea815908ae14340d4801f1eee068200fcf77000e00dc7c482f902de059c1c58387095a014c00f40378c82109408780370c0a091402985c2806f036c6da8463055e3b42015c013001a08ac013847b074e04c403b823b05320a6c036816500e5009e00684fd0a06141c318802708f603fc05584eb01ba00ac72e816f06c206f4106402b847a064407d826c804f13f4283864304da07bc0068f370455007e12282191a1d003627e8507003e0e240068643063209b40bb822303fa0baa006c01f08f6042401b800d06820152006c47b006e0034084820f004e02ac2758389041a04e4127400d8a0e11ec01b84fd001a09a46bf8203044216fc0154037841e009c079401f803e11ec0418f751cfe013401b8084809b13f4281850700da0132042c2250185020e00f8225006e020c110816d0185020e00f810909fa083c013847b044a140c05582d3074602b4264817d02d205dc04184790619020e27e84ef07520e1c0c9401f83de11fc22b82250c860adc00f81fd01d6088c0b484ef02c5007e28180371082141c0f7801f08fe115c1128643026e09f41f2832b1da20b5a01bc20f004e140c2838db5040e08946dc80831cee190c23f81d508620aa422b817102d205dc4ab84c5065a0a5c01b85030a0e007c0498085018b0f1c09b4093800e105c06c8432810b04dc19583b51a12118466d4083840e36e41058db5041e141c23d8085010605c40bb895703d6024c0278007007e042c14a8c111a262fd466d40938a0e00da042c6071f2d020e1078027031101060038d0b19da3414683804118f500fe5e68b9d003e02145d6803f02122f6c04185f50b72162c2f586130c0617bc22280c5012602ac5e0409381b635f44c88eb91b0a0d5c04988a7030e1554144811d06422f141c58edd17a5031602786931795021600f810917b6020c2f78445040e36d45e58b9d178208fc049408385c22e7200fc01f03b62f6c5e6808317a22e442b385eb09a617dc23f864308ae2edc5888bce8107007c3a984fd0a0605f4169841908ae114c062808503420f1c7c3401f82022f345ce8083067e00e41a384b3003e0b7a080c10917b60c3422b8bcd06822f2c5ce82e10bde00e422280931be22f0200fc5eb0bee190c5db82b7086211fc03b8457000e2f3c33b8d991b3e2f4c1c8834907160f2419c801f0601020e080833b09c62f443218209027a2edc5e08083179d04061a08bcd173a00e45ed844505ca17ac2fb80130a06001c0f9845708b20e1c5e78bb70cee2f4a072c1051e6a0edc7224089821e173c320406981ca12cc034856504ca0aac20a4069846a03541418911046a108c2718069046a01d2034c2350846050c044822709ca082c10484af02a6004c0cf806906b601640808263066a060c1ef83c7074a04ec27d40699eb20a847568068827700144f34111856605ca075c1fd015901ce0008db280d30fd422e4059839a0164075405580421e146dc81ad00d2015458f820c80d30444039806903e101ce0f78309022200841158e7f0cca12ac1c1822280d304ec00581ef022200841158309035a051c0d180731a0e34246898069196d068e19484ee83130e8c1114147822a0a82088c021084617641848e7f045501ae4868147127e01ac088844b08ea035471e8103112a24e40c0c15f0cb1051e088806b0c5904460b0892480d724347bb82d91276044448d8147075e24cc0458409040a2ecc71e806b068d051e003828111e104460d7891a801b003400b81c90839042604580d4819704241bd408b808e022c11482830195039e1f18f86816f02dc06a8ea306d2035471e84d301ce11d44858893020624dc49e810595ee16cc70c410387ce3f42073c0d5075902de06a8e3d016e058418b87c30f5e0624269847506461f2c3e187af0fa20bfc70c846b0c5102de06a834080d70f5411480b7112a0b6448682b5127e2bdc15885e509820ebc1f3891b126624e4073806a816f))) (q (ReplayFast.packedGroup 6 0x1ce0008f9480e30004336406f8002184200ac0010c59004e009801480db004c169406780260fc2032c0010fe9017e000822a80b300043f0405780021f4a02ac0010f59013600087e2809700043fd404980021f12023c0010fad011600087b4808700043ce403f80021e7a01dc0010fd100d600087ec806700043f2402980021fc2010c0010fb5002600087a6800b1fac000c0090a0e000418a822900223ddc002802906c608a423b8229001226d412f815304e2000401088c51bca14bc79b8a75053e0dcc25489ee805300241388229000a26d45df818f1e9617742e585e50b4217842e989f1096e05d411280a1128e137410b899b08ee00a44fc8229177e03dc0df800102a63cdc0ba8009136a097c1388971055e13d41378021045a19241a9803301dd00a600081531e6e08a412f8021045225c45df864900360a7c4ff40058002001400480350622232c42e8271102a26ec7a585e50b42387c503801b13fe00a44f34035800a25c2019c1d904a9001600083110ab6014c002895d007e00244258001062222d44d98e1f1e6e01a4138802913720f6404b81130b3a043c30f8a7506e607ec1a0400580020c44002805d119e0004188800904e2381c2f285db1c3e3cdc0348029048a2324515843314ea0dcc1a0831703ad00a61f38032800b000411280131e6e0014004828709ea029c1378d7b0c7100160008311102a014c0028f3700520d24116803b10aa010c00482711c0e17942ed85a10162216c2038105168a00d40724043801201a4081403b801209c470385e10ba6037c12b4029801209c46f28833075e25b414f8a75028a25ba002c00904e2381c2f285a1044a001443089750252025c4d589eb13fa07dc50140058002387c4ba8861001209c470385e50b42048414482871cf604a404b83d5000a00cc16289f6804f003418a40098012003402340099eee00040098029043200ec0008f7700123eb40298141001e31ec60889011116247429e81ed059900267bb82190012000400982251c3e3cdc114802700b2010c23b402780a63ddc10c8045007600040138006808b000479b8f88801308640008013044a387c79b800906c208a47bb801100a63e240218a0710c225d446789bf0c8227f42ad808c80873e2402981bf1eee205411480110aaa010c2e580450596179431a804906a6251c0278dab00da02a44f840499eee08a402480950256013412280ed0c910126114801106c607842974045937622d4425803f021e1f7a021c815045218bc2ee8117137622d4087812a8077086400082070416387c79b8229002200346a880530332053c0aa804501f1008e0008074801f00340118be700062f740078baf173e00e46df85ef1afa02741038bc28047003c1058bae801f00340d98bdd001e008c5f3400f97ba000c0a48bb909b212840d9800f173d008e03481e91d51008600080a28023004401089e88023282401d8023140a004450083d7137a065c72289e9094238f201dc9bd055e25ca010c023140a00445008a0907ae26f40cb8021119a0e4c0828e45062e0d0a014c0a3007500860118a090052000442f89bd00420fcc01dc19907a100a60118423004628143fc819514120f540088a0107e626f41c981068023282400889bd0042217a008c3ef005200445024029937a00a45044033864605ec0dc40298ff2217c010812f07d23a72008c0b100222992010c021004705844f44021831e15641c982c90bbe18ec2f28635119a281409583af13f606ac500829f0046008421180011e6d008e05d8f370fe90086010818f0ab20e4c16485e50b422334011856d140a0f7451183e71c2226a2010c349031e15641c982c90bca176c4668021140a0dac2b6860d1402185470c8f1901c900860c7855907260b242ef863b0bca18d4466812b075e27ec27981ab14020c8c73e8381063d00260008fad1e6e0d82000c0011eee0022000c02100023db411282e3014e002c31c82a3122226cc0688028804300047b68f73044a0b8c05380210066054400a83f10842357c1c240338016008401d804315ce031c19280328087010c11282e3000202fc00580010092001c01484248093000410c403b804201bc02b8ae71f6900ce0008f6d01a60b4a018c4d90005003e01c8003001e2d6c0d385f50b721c3c63b8faf191a113402f400f8072000c1068faf17be11347804003806632540078d2b1d523b0c01880031a2100c6005800e8007021c001400f806632545f28d2b001e33ac1178c1e801f00cc69580851eb200c4007821b045500c60198c9517ca00c426980831a7e111c695864d010a17ac2fa85ed0bde00ec7ac85f70b1616e43078d7d1e1a3a3c2538d85084e33ac7d78c1f1a5e02d4032809115c60f4c1b840338066082c69f40339a56111460f803309a62e0c2f78d7d1b0a024a019cd2b0066307c22284a1001e012403880af1a5e33345c185eb0bee367c1a48465075a1fd2024c2a5006734ac049844517ca19342fa858b0111003e007803317ca000400580488067003c01980690116012632f8d10806734ac0198061001e02c469f8dbf0bea162c0248c9508aa333404281e901563ebc10d830f050e04b402a40499a56307c0198dbf0bea162c04f400f9a5602c40258ccd001e2f940198125192a012469f8dbf0bea162c052400f809634ac0588c1f001e) (q (ReplayFast.packedGroup 6 0x8400d8025001a3aa40f4802303c6005a011c01503ca079c00f40038a0e012c0d9820d002a017c0bf81fd0fee008c001800e805305f40364025804a091c18d4025800e33cc1268cee80370054007824d003d005e1238cf08007008400380170006091c7548cfa802f08c47548021000e006c1238cb2800f003400b80070025008e00a802c800f0084034805f002a06cc14382631eb2094c01180150366001a00bc05f0366005c0008023822a0c82003c00703ce09ca00dc01502ad005e00a8021027e013c12981b3038d0056009802100c2005c1268014802f06cc00b82dd0016003428e40178042018403f8251002b002c011401380260fbc0098161124e001402f801300ba01c41ae83171f0e04141f08920802701ac00a801301222462009c06b06d201ac0488048800f309c61781d9175100160038017002600940028017000e0ebc1b48056802700e400d80670025005e00280070072004c044806700760ebc0044005800e020401c8035102a005c19984130c5e187c0448037007e0da4014803d000900fe01c8089006a00dc0038081102a005c19984130c5e187c0228079007b386418b8040806b00fc00340339b720c52012c36900b5006e01c8088802f00e40038089009a021a003c039002600e40448017007200d400080330042213c30b8063008e0a1c4ee80251ed6274407b80070b2e167c00d810313a9005e01c803d117a005c012404186ba017a01fc087002e00f6009803982c20092019c90300ee2402004c0bd0066010c01f8039001200040c08054807300f4000803900e900f607380bc8073040c05e4033817a005c1f7808a8043010401e802100660142010c06500b201f415885591efe0082019c03300b201f4032806f01ce00e2037c5df0c7617942ed82b10ab20f6c73c8e1909423a8a02cc3ef006700f40208065010600cc02c82b100f50166032806f010600cc02c80011ba61794081801700fa057c01c407b802e01f202cc03d00f5011e015801e8047007c0158022807b00f40418033002e00f40108369000200cc0378103130e26340208085020a0c5c047403d807a00860238095021200cc037810300b20084020801703020212033c0671ad90256041804782c2011a047c001068100f602083ef06ce00f47c383d502c202f44c0897700ba035c0608af712f2179407b85a101660e7c1f0897a807b05844b4402b807a023c084802b0316025c01e402b812a0184015803d156217d42dc808f009e1a4c0068002812b0184015803d156217d42dc808f009e1a4c2f78d7d09b20de40938839196e3ebc66d403d812a0184015808f009e0424644800d190e00f422282e50bda15ac26c80fc812f0184761802a811f023c0784095801a0a9203bc09100d5012e430809700ee25d404a8a070ac6012c00889bf0a5a17942d08dfb1f0e233c02983d501de057473d40978336247204ac04b06d20042026ce1300bd004e009804c8127004c04a401180260042045c013012501ae009806a8113004c045408780260222042c013010d020e009808480eb004c03a4071802601c2037c01300dd005600980148103004c08f405f8026017a03ec013114901ee009898a80f3004c4eb40658026263a02dc01310a1015e00989d280a3004c4bf40458026277a01cc013131100ce03d80138ac200340e98012805b003c0f380028057003400f802b00460424019802d041900ce68b81091a3231f403c80cd182500b67d7830a8057082c68c8c13006600b426c802a806710fc015402d840e341466e848500fa3614322864b0c0616240fc8eb707fe0a246778321009d007e00f800117b5007e00f800d0369007e5ce8bcd005a2eb4007803305222f5c7618253003d00ce5e680b90c9500b65e68039040e0bd45e04025817a00941f78050804b009402e8033008a270404d802d138603dc0c6805106ce272411389430576015c2ca81bb0246077c4e24057805a270c07b80331206018c02b4045936604d40228051006600b44e1890307de01747c380f700c6145c18b802507c2272c4e28e190c46166402bc007008100b64d9802d00a235dc06089c100660d9c4e483871cb100b605e89030be200cc4ca80f500a205ac0c689c500ae250c019802d13820d9c11389c880af0ae404c83ef00ba048c0e181330b9a17540e04051936600cc4e383b1026a0222022c4cf00bd0106020896500ae0da44b1816112bd01060228565008101164b1895d00ae0d941b48961026a2592020ce0f12bd00de02288bd06ca0da445a88b9026a22fa00cc073001d004e04184e8800f061408c4001801a020c02f80010106082401b810900c900060348dcd0002158c02880128003001c04180690002124c084856303b6127c020805b09de059c20a81a5070e0062020c08300bd0066084800700d2082c10480f90081001e1058037047604240038019006e3e5c0e68239010607f403280690101001e06780690212008c01b800d1756210440f800701c6013a01bc109012e01a401b40978002020c034800d0412373457380c9002602546e7829d00b6017a04ac1cb00bd01961be80648003020c000404d82f2013203bc861123a018c0254001800201da049c0010361024600080b6811b000413c408b80020b0a044c0010525021e00083c4810b00041c7407b8002104203ac0010389) (ReplayFast.packedGroup 3 0x10006002c103820b001200840258db9003e00141578c111a26336c10e8d04800300840018009000a001c00082af0095000e034800d00050026006803300120424001802b0017001c01040098212000c0098bab02fe017a000c00118f5001e002827f0025000e0058021043e000c0258005055e38f400c4003800e36d410f802100a6003c046804b00220a1c27a801300fe0444017800906d201cc42e800307da0d142b180930051001e000821f0022014c0188c968007003c03f83bd0a8a042c00e40018002000c00a80268007000c00380150366))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21880 : (runProg 6 (evenMask 217) (s21880,get4 s21880 0) p21880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h36 h38 h40 h70 h76 h84 h86 h88 h94 h96 h98 h104 h106 h108 h122 h124
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u121 := (R u124 (R u122 (R u106 Z2994 106) 122) 124)
  have u126 := (R u124 (R u122 (R u106 Z3003 106) 122) 124)
  have u114 := (R u124 (R u122 (R u106 Z3005 106) 122) 124)
  have u90 := (R u124 (R u122 (R u106 Z3007 106) 122) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21880 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4872 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1057 86),(R Z5780 u36 36),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6912 u70 70) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3661⟩,⟨⟨(R u1 Z211 1),(R (R Z5053 u76 76) u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1406,(R Z6088 u70 70),Z1406,Z1406⟩,⟨Z2700,Z7232,Z2700,Z2700⟩,(R Z4014 u38 38)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1813,(R Z6310 u98 98),Z1813,Z1813⟩,⟨(R u124 Z3106 124),(R Z7623 u108 108),(R u124 Z3106 124),(R u124 Z3106 124)⟩,Z4358⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5558 u38 38) u90 90) u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2110 106),Z6618,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3359,Z4676⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1162 88),(R (R Z5813 u38 38) u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u49 Z2510 49),Z7041,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3735⟩,⟨⟨(R u15 Z320 15),(R (R Z5106 u38 38) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1501,Z6136,Z1501,Z1501⟩,⟨Z2753,(R Z7267 u108 108),Z2753,Z2753⟩,(R (R Z4088 u38 38) u76 76)⟩,⟨⟨(R u15 Z621 15),(R (R Z5280 u38 38) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1896 u38 38),Z6416,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3197,(R Z7679 u108 108),Z3197,Z3197⟩,(R Z4466 u126 126)⟩,⟨⟨Z811,(R (R Z5654 u38 38) u96 96),Z811,Z811⟩,⟨Z2229,Z6732,Z2229,Z2229⟩,Z3456,(R (R Z4741 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4981 u36 36) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1289,Z5978,Z1289,Z1289⟩,⟨(R u49 Z2544 49),Z7112,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3795⟩,⟨⟨(R u1 Z414 1),(R (R Z5147 u96 96) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6190 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2837 127),Z7340,(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4146 u96 96)⟩,⟨⟨Z689,(R (R Z5422 u38 38) u90 90),Z689,Z689⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),Z6472,(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z3253 127),(R (R Z7743 u98 98) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4532 u96 96)⟩,⟨⟨Z922,(R (R Z5717 u38 38) u96 96),Z922,Z922⟩,⟨Z2319,Z6781,Z2319,Z2319⟩,Z3510,(R Z4767 u126 126)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5020 u36 36) u76 76) u126 126),Z141,Z141⟩,⟨Z1366,(R Z6034 u70 70),Z1366,Z1366⟩,⟨(R u113 Z2635 113),(R Z7163 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3873⟩,⟨⟨Z476,(R Z5191 u126 126),Z476,Z476⟩,⟨(R (R Z1735 u36 36) u38 38),Z6244,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u88 Z2892 88),(R Z7429 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,(R (R Z4218 u38 38) u84 84)⟩,⟨⟨(R u15 Z738 15),(R (R Z5534 u90 90) u96 96),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2029,(R Z6540 u98 98),Z2029,Z2029⟩,(R u127 (R u124 Z3295 124) 127),(R Z4576 u36 36)⟩,⟨⟨Z980,(R (R Z5753 u36 36) u38 38),Z980,Z980⟩,⟨(R u106 Z2375 106),(R (R Z6834 u94 94) u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3616,(R (R Z4825 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4907 u76 76) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5787 u36 36) u126 126),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2454,(R (R Z6922 u70 70) u98 98),Z2454,Z2454⟩,Z3668⟩,⟨⟨(R u65 Z238 65),(R (R Z5062 u84 84) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1447,Z6104,Z1447,Z1447⟩,⟨(R u49 Z2717 49),Z7236,(R u49 Z2717 49),(R u49 Z2717 49)⟩,(R Z4046 u126 126)⟩,⟨⟨Z579,(R (R Z5263 u84 84) u96 96),Z579,Z579⟩,⟨Z1854,Z6328,Z1854,Z1854⟩,⟨(R u124 Z3115 124),(R Z7635 u94 94),(R u124 Z3115 124),(R u124 Z3115 124)⟩,(R (R Z4384 u36 36) u90 90)⟩,⟨⟨(R u15 Z761 15),(R Z5578 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 Z2169 106),Z6660,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3378,(R Z4692 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4936 u76 76) u84 84) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5907,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u49 Z2515 49),Z7056,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3741⟩,⟨⟨(R u79 Z341 79),(R Z5118 u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1507,Z6156,Z1507,Z1507⟩,⟨(R (R Z2778 u22 22) u38 38),Z7295,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u79 Z645 79),(R Z5286 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1906,Z6436,Z1906,Z1906⟩,⟨Z3201,(R (R (R Z7692 u94 94) u98 98) u108 108),Z3201,Z3201⟩,(R Z4478 u38 38)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5669 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2238 u108 108),Z6745,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3463,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5001 u76 76) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1294,(R Z5986 u94 94),Z1294,Z1294⟩,⟨(R u49 Z2551 49),Z7116,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3813⟩,⟨⟨(R u1 Z426 1),(R Z5152 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1630 u24 24),Z6200,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2847 127),(R (R Z7348 u94 94) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4168⟩,⟨⟨Z695,(R Z5475 u38 38),Z695,Z695⟩,⟨Z1977,(R (R Z6494 u94 94) u98 98),Z1977,Z1977⟩,⟨(R u127 Z3257 127),(R Z7766 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4540 u96 96)⟩,⟨⟨Z960,(R (R Z5722 u38 38) u96 96),Z960,Z960⟩,⟨Z2338,(R Z6813 u108 108),Z2338,Z2338⟩,Z3525,(R Z4776 u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5025 u38 38) u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1389,(R Z6044 u70 70),Z1389,Z1389⟩,⟨Z2654,(R Z7177 u94 94),Z2654,Z2654⟩,Z3879⟩,⟨⟨(R Z484 u42 42),(R (R (R Z5225 u36 36) u84 84) u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1783,(R Z6252 u94 94),Z1783,Z1783⟩,⟨(R Z2906 u104 104),(R Z7440 u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩,(R Z4238 u84 84)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5542 u36 36) u38 38) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z2050 40),(R Z6558 u98 98),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3318,(R Z4590 u38 38)⟩,⟨⟨Z990,(R (R Z5758 u36 36) u38 38),Z990,Z990⟩,⟨(R u106 Z2381 106),(R (R Z6843 u98 98) u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3620,(R Z4853 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4912 u38 38) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,(R Z5793 u38 38),Z1142,Z1142⟩,⟨(R u40 Z2471 40),(R (R Z6971 u70 70) u94 94),(R u40 Z2471 40),(R u40 Z2471 40)⟩,Z3691⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5067 u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1471,Z6120,Z1471,Z1471⟩,⟨(R u113 Z2732 113),(R (R Z7243 u94 94) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,(R Z4062 u76 76)⟩,⟨⟨Z586,(R (R (R Z5268 u36 36) u38 38) u84 84),Z586,Z586⟩,⟨(R (R Z1868 u98 98) u108 108),Z6340,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u63 Z3126 63),(R Z7640 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4408 u90 90)⟩,⟨⟨(R u15 Z765 15),(R Z5589 u38 38),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2189,(R Z6680 u108 108),Z2189,Z2189⟩,Z3417,(R Z4708 u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4968 u76 76) u90 90) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1239,Z5942,Z1239,Z1239⟩,⟨(R u113 Z2530 113),Z7070,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3759⟩,⟨⟨Z353,Z5134,Z353,Z353⟩,⟨Z1516,Z6170,Z1516,Z1516⟩,⟨(R u86 Z2789 86),(R Z7321 u94 94),(R u86 Z2789 86),(R u86 Z2789 86)⟩,(R (R Z4118 u76 76) u126 126)⟩,⟨⟨(R u79 Z656 79),(R (R Z5291 u84 84) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1918,(R Z6450 u94 94),Z1918,Z1918⟩,⟨(R u63 Z3238 63),(R (R Z7707 u94 94) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4502⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5704 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z6759 u108 108),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,Z3489,(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5009 u76 76) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1302,Z5996,Z1302,Z1302⟩,⟨(R u49 Z2610 49),(R Z7122 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3829⟩,⟨⟨(R u65 Z446 65),(R Z5157 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6216 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2855,(R Z7358 u98 98),Z2855,Z2855⟩,Z4176⟩,⟨⟨(R Z719 u70 70),(R (R Z5512 u38 38) u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u40 Z1984 40),(R Z6512 u94 94),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u127 Z3261 127),(R (R Z4552 u96 96) u126 126)⟩,⟨⟨(R Z966 u84 84),(R Z5739 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2345,Z6821,Z2345,Z2345⟩,Z3564,(R (R Z4783 u84 84) u126 126)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5032 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1394,(R (R Z6058 u70 70) u94 94),Z1394,Z1394⟩,⟨(R (R Z2671 u36 36) u60 60),Z7184,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3886⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5232 u84 84) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1789 u36 36),Z6272,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7575,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4322⟩,⟨⟨(R u79 Z748 79),(R (R Z5547 u36 36) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z6580,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,Z3325,(R Z4608 u38 38)⟩,⟨⟨Z1023,(R Z5764 u36 36),Z1023,Z1023⟩,⟨Z2389,(R Z6874 u108 108),Z2389,Z2389⟩,Z3637,(R (R Z4858 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4923 u76 76) u84 84) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1155,(R Z5804 u38 38),Z1155,Z1155⟩,⟨(R Z2503 u108 108),(R Z6979 u70 70),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3716⟩,⟨⟨(R u15 Z308 15),(R Z5093 u38 38),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1495 u94 94),(R Z6127 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2743 113),(R (R Z7252 u98 98) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨Z591,(R (R Z5273 u36 36) u84 84),Z591,Z591⟩,⟨Z1885,(R Z6408 u94 94),Z1885,Z1885⟩,⟨(R u127 Z3164 127),(R Z7650 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4426 u96 96)⟩,⟨⟨(R u79 Z786 79),(R Z5611 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2197,Z6702,Z2197,Z2197⟩,Z3434,(R Z4720 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4974 u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1283 u90 90) u121 121),Z5962,(R (R Z1283 u90 90) u121 121),(R (R Z1283 u90 90) u121 121)⟩,⟨(R u113 Z2536 113),(R Z7107 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3765⟩,⟨⟨(R u88 Z385 88),(R Z5140 u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6182,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2815 63),(R Z7333 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4134 u90 90)⟩,⟨⟨(R u79 Z660 79),(R Z5304 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1923,Z6458,Z1923,Z1923⟩,⟨(R u127 Z3249 127),(R (R Z7723 u94 94) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4520 u38 38) u96 96)⟩,⟨⟨Z888,(R (R Z5712 u36 36) u96 96),Z888,Z888⟩,⟨Z2312,(R Z6768 u94 94),Z2312,Z2312⟩,Z3496,(R Z4759 u38 38)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5015 u36 36) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1314 u58 58),Z6016,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u113 Z2624 113),(R (R Z7132 u98 98) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3854⟩,⟨⟨(R u65 Z452 65),(R Z5162 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6224,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u40 Z2871 40),Z7392,(R u40 Z2871 40),(R u40 Z2871 40)⟩,(R Z4194 u84 84)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5523 u38 38) u90 90),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z2024 u104 104),(R Z6524 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3268 63),(R Z4560 u36 36)⟩,⟨⟨Z973,(R (R Z5746 u96 96) u126 126),Z973,Z973⟩,⟨Z2352,Z6826,Z2352,Z2352⟩,Z3591,(R Z4818 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5044 u76 76),Z194,Z194⟩,⟨Z1399,(R Z6068 u70 70),Z1399,Z1399⟩,⟨Z2679,(R Z7222 u108 108),Z2679,Z2679⟩,(R Z3976 u76 76)⟩,⟨⟨(R u15 Z531 15),(R (R Z5237 u36 36) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1800,Z6288,Z1800,Z1800⟩,⟨(R u127 Z3062 127),(R (R Z7592 u98 98) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4346⟩,⟨⟨(R u79 Z752 79),(R (R Z5553 u38 38) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2104 u42 42),Z6596,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3351,Z4634⟩,⟨⟨(R Z1048 u22 22),(R Z5775 u36 36),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6890 u70 70) u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3644,(R Z4865 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4873 u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1058 86),(R (R Z5782 u36 36) u126 126),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6917 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3663⟩,⟨⟨(R u1 Z213 1),(R (R Z5055 u76 76) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1408,(R Z6090 u70 70),Z1408,Z1408⟩,⟨(R u49 Z2706 49),(R Z7233 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z4018⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1814,(R Z6312 u98 98),Z1814,Z1814⟩,⟨(R u124 (R u122 Z3108 122) 124),(R Z7624 u108 108),(R u124 (R u122 Z3108 122) 124),(R u124 (R u122 Z3108 122) 124)⟩,(R Z4366 u126 126)⟩,⟨⟨Z758,(R Z5562 u90 90),Z758,Z758⟩,⟨(R u106 Z2116 106),Z6620,(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3372,Z4678⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4929 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1181,Z5824,Z1181,Z1181⟩,⟨(R u49 Z2511 49),(R Z7042 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3737⟩,⟨⟨(R u79 Z328 79),(R Z5111 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1503,Z6140,Z1503,Z1503⟩,⟨(R Z2774 u38 38),(R Z7284 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u15 Z622 15),(R (R Z5281 u38 38) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1899,Z6420,Z1899,Z1899⟩,⟨(R Z3198 u58 58),(R Z7680 u108 108),(R Z3198 u58 58),(R Z3198 u58 58)⟩,(R Z4470 u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5659 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2235,Z6736,Z2235,Z2235⟩,Z3458,(R (R Z4742 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4982 u38 38) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1290,Z5980,Z1290,Z1290⟩,⟨(R u49 Z2545 49),(R Z7113 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3799⟩,⟨⟨(R u1 Z415 1),(R (R Z5148 u36 36) u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1627 u24 24),(R Z6192 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2840 127),Z7341,(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4148 u96 96)⟩,⟨⟨Z690,(R (R Z5455 u38 38) u96 96),Z690,Z690⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z6474 u108 108),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u127 Z3254 127),(R (R Z7754 u98 98) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4534 u96 96)⟩,⟨⟨Z923,(R (R Z5719 u38 38) u96 96),Z923,Z923⟩,⟨Z2321,(R Z6782 u94 94),Z2321,Z2321⟩,Z3517,(R (R Z4773 u84 84) u96 96)⟩⟩,⟨⟨⟨Z158,(R (R Z5021 u38 38) u76 76),Z158,Z158⟩,⟨Z1369,(R Z6036 u70 70),Z1369,Z1369⟩,⟨(R u113 Z2636 113),(R Z7164 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3874⟩,⟨⟨Z480,(R (R Z5213 u38 38) u84 84),Z480,Z480⟩,⟨(R (R Z1736 u36 36) u42 42),Z6246,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u88 Z2898 88),Z7431,(R u88 Z2898 88),(R u88 Z2898 88)⟩,(R Z4222 u84 84)⟩,⟨⟨(R u15 Z741 15),(R (R Z5538 u90 90) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z2038 40),(R Z6548 u98 98),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u127 (R u124 Z3296 124) 127),(R Z4578 u36 36)⟩,⟨⟨Z984,(R (R Z5755 u36 36) u38 38),Z984,Z984⟩,⟨Z2376,(R Z6835 u94 94),Z2376,Z2376⟩,Z3617,(R (R Z4849 u36 36) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4909 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5790 u38 38),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u40 Z2465 40),(R Z6924 u70 70),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3670⟩,⟨⟨(R u65 Z239 65),(R (R Z5063 u36 36) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1452,Z6106,Z1452,Z1452⟩,⟨(R u49 Z2719 49),(R (R Z7238 u94 94) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4052 u76 76)⟩,⟨⟨Z580,(R (R Z5264 u84 84) u96 96),Z580,Z580⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z6332 u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z7637 u94 94),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩,(R (R Z4388 u38 38) u90 90)⟩,⟨⟨(R u15 Z762 15),(R Z5581 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u122 (R u106 Z2172 106) 122),Z6664,(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,Z3380,Z4694⟩⟩,⟨⟨⟨Z35,(R (R Z4957 u38 38) u76 76),Z35,Z35⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5910 u94 94),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u49 Z2516 49),(R Z7057 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3746⟩,⟨⟨(R u79 Z344 79),(R Z5127 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1510,Z6158,Z1510,Z1510⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7296 u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,(R Z4106 u76 76)⟩,⟨⟨(R u79 Z646 79),(R Z5287 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1907,Z6438,Z1907,Z1907⟩,⟨(R Z3202 u58 58),(R (R Z7694 u94 94) u98 98),(R Z3202 u58 58),(R Z3202 u58 58)⟩,Z4492⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5671 u36 36) u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2240 u108 108),Z6748,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3464,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5002 u36 36) u76 76) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1296,(R Z5988 u94 94),Z1296,Z1296⟩,⟨Z2594,(R (R Z7118 u94 94) u98 98),Z2594,Z2594⟩,Z3816⟩,⟨⟨(R u65 Z434 65),(R Z5153 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1631 u24 24),Z6202,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2849 127),(R Z7349 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4170⟩,⟨⟨Z704,(R Z5477 u38 38),Z704,Z704⟩,⟨(R u40 Z1978 40),(R (R Z6496 u94 94) u98 98),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3258 127),(R Z7788 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4542 u96 96)⟩,⟨⟨Z961,(R (R (R Z5724 u38 38) u96 96) u126 126),Z961,Z961⟩,⟨Z2342,(R Z6818 u94 94),Z2342,Z2342⟩,Z3536,(R Z4779 u84 84)⟩⟩,⟨⟨⟨Z174,(R (R Z5026 u38 38) u76 76),Z174,Z174⟩,⟨Z1390,(R Z6050 u70 70),Z1390,Z1390⟩,⟨Z2660,(R Z7178 u98 98),Z2660,Z2660⟩,Z3880⟩,⟨⟨(R Z485 u42 42),(R (R (R Z5226 u38 38) u84 84) u90 90),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1786 u36 36),(R Z6256 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2932 49),(R Z7441 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4250 u84 84) u126 126)⟩,⟨⟨(R u79 Z745 79),(R (R Z5543 u36 36) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z6560 u98 98),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,Z3320,(R Z4600 u38 38)⟩,⟨⟨(R Z991 u24 24),(R (R (R Z5760 u36 36) u38 38) u126 126),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2383,(R Z6851 u108 108),Z2383,Z2383⟩,Z3632,(R Z4854 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4916 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1151 u24 24),(R (R Z5795 u38 38) u126 126),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2477,(R (R Z6972 u70 70) u98 98),Z2477,Z2477⟩,Z3697⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5069 u84 84),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1490,Z6122,Z1490,Z1490⟩,⟨(R u113 Z2733 113),(R Z7244 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,(R (R Z4068 u76 76) u90 90)⟩,⟨⟨Z588,(R (R Z5269 u36 36) u84 84),Z588,Z588⟩,⟨(R (R Z1869 u104 104) u108 108),Z6402,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u63 Z3127 63),(R Z7641 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4418 u90 90) u126 126)⟩,⟨⟨(R u15 Z766 15),(R (R Z5598 u36 36) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2191,(R Z6684 u108 108),Z2191,Z2191⟩,Z3420,Z4710⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4969 u36 36) u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1242,(R Z5954 u70 70),Z1242,Z1242⟩,⟨(R u113 Z2532 113),(R Z7071 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3760⟩,⟨⟨(R u40 Z357 40),(R Z5137 u126 126),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1519,Z6172,Z1519,Z1519⟩,⟨(R u86 Z2795 86),(R Z7322 u98 98),(R u86 Z2795 86),(R u86 Z2795 86)⟩,(R (R Z4120 u76 76) u126 126)⟩,⟨⟨(R u79 Z657 79),(R Z5300 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1919,(R Z6452 u94 94),Z1919,Z1919⟩,⟨(R u63 Z3241 63),(R Z7708 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4510 u126 126)⟩,⟨⟨Z864,(R (R (R Z5708 u36 36) u38 38) u96 96),Z864,Z864⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),Z6760,(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,Z3491,Z4756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5011 u76 76) u96 96) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1305,Z6000,Z1305,Z1305⟩,⟨(R u113 Z2621 113),(R (R Z7123 u94 94) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3830⟩,⟨⟨(R u65 Z447 65),(R Z5159 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6218,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2859,(R Z7359 u98 98),Z2859,Z2859⟩,Z4178⟩,⟨⟨(R Z720 u94 94),(R (R Z5520 u90 90) u126 126),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2015,(R (R Z6516 u94 94) u108 108),Z2015,Z2015⟩,(R u127 Z3263 127),(R (R Z4554 u36 36) u38 38)⟩,⟨⟨(R Z967 u84 84),(R Z5740 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2347,Z6823,Z2347,Z2347⟩,Z3566,(R (R Z4815 u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5033 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1395,(R (R Z6060 u70 70) u94 94),Z1395,Z1395⟩,⟨(R (R Z2672 u36 36) u60 60),Z7185,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3927⟩,⟨⟨Z512,(R (R (R Z5234 u84 84) u90 90) u126 126),Z512,Z512⟩,⟨Z1796,(R Z6276 u108 108),Z1796,Z1796⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7578 u94 94) u98 98),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4326 u96 96)⟩,⟨⟨(R u79 Z749 79),(R (R Z5548 u36 36) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,(R Z6584 u108 108),Z2083,Z2083⟩,Z3326,(R Z4610 u38 38)⟩,⟨⟨Z1037,(R Z5765 u36 36),Z1037,Z1037⟩,⟨(R u106 Z2392 106),(R Z6875 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3639,(R (R Z4859 u36 36) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4924 u76 76) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1156 88),(R Z5807 u38 38),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2504 u104 104),(R Z6980 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3726⟩,⟨⟨(R u15 Z309 15),(R Z5103 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1496 u94 94),(R Z6128 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2744 113),(R Z7254 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R (R Z4081 u36 36) u76 76)⟩,⟨⟨Z618,(R (R Z5274 u36 36) u84 84),Z618,Z618⟩,⟨Z1886,(R Z6410 u98 98),Z1886,Z1886⟩,⟨(R u127 Z3165 127),(R Z7655 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4432 u36 36)⟩,⟨⟨(R u79 Z788 79),(R Z5613 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2198,Z6704,Z2198,Z2198⟩,Z3437,(R Z4726 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4975 u76 76) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1285 u90 90) u121 121),Z5964,(R (R Z1285 u90 90) u121 121),(R (R Z1285 u90 90) u121 121)⟩,⟨(R u113 Z2539 113),(R Z7108 u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3769⟩,⟨⟨(R u88 Z396 88),(R Z5143 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6184,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2821 63),Z7335,(R u63 Z2821 63),(R u63 Z2821 63)⟩,(R Z4136 u90 90)⟩,⟨⟨Z671,(R Z5307 u84 84),Z671,Z671⟩,⟨Z1958,Z6460,Z1958,Z1958⟩,⟨(R u127 Z3250 127),(R (R Z7724 u94 94) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4522 u96 96)⟩,⟨⟨(R Z889 u22 22),(R (R Z5713 u36 36) u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2316,(R Z6774 u108 108),Z2316,Z2316⟩,Z3498,Z4760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5016 u36 36) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,Z6018,Z1341,Z1341⟩,⟨(R u113 Z2632 113),(R Z7140 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3861⟩,⟨⟨Z459,(R (R Z5164 u38 38) u126 126),Z459,Z459⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6228,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u40 Z2873 40),(R Z7423 u94 94),(R u40 Z2873 40),(R u40 Z2873 40)⟩,(R Z4206 u84 84)⟩,⟨⟨(R u15 Z727 15),(R (R Z5531 u90 90) u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2025 u104 104),(R Z6528 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3272 63),(R Z4568 u36 36)⟩,⟨⟨Z974,(R Z5747 u96 96),Z974,Z974⟩,⟨Z2358,Z6827,Z2358,Z2358⟩,Z3613,(R Z4821 u90 90)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5047 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1400,(R Z6072 u70 70),Z1400,Z1400⟩,⟨(R u124 Z2681 124),(R Z7227 u94 94),(R u124 Z2681 124),(R u124 Z2681 124)⟩,Z3990⟩,⟨⟨(R u79 Z550 79),(R (R Z5238 u38 38) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1808,Z6300,Z1808,Z1808⟩,⟨(R u127 Z3063 127),(R Z7594 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4350⟩,⟨⟨(R u79 Z753 79),(R (R Z5554 u38 38) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2105 u42 42),Z6608,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3352,Z4636⟩,⟨⟨Z1049,(R Z5776 u36 36),Z1049,Z1049⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6901 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3645,(R (R Z4867 u36 36) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4875 u38 38) u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1075,(R Z5783 u36 36),Z1075,Z1075⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6920 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3665⟩,⟨⟨(R u65 Z233 65),(R (R Z5059 u84 84) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,(R Z6092 u70 70),Z1411,Z1411⟩,⟨(R u49 Z2707 49),Z7234,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z4034⟩,⟨⟨Z569,(R (R Z5260 u84 84) u96 96),Z569,Z569⟩,⟨Z1815,Z6316,Z1815,Z1815⟩,⟨(R u124 (R u122 Z3110 122) 124),(R (R Z7633 u94 94) u98 98),(R u124 (R u122 Z3110 122) 124),(R u124 (R u122 Z3110 122) 124)⟩,(R Z4374 u90 90)⟩,⟨⟨(R u15 Z759 15),(R Z5563 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2135 u121 121),Z6624,(R Z2135 u121 121),(R Z2135 u121 121)⟩,Z3373,Z4680⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4933 u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5828,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u49 Z2513 49),(R Z7048 u108 108),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3738⟩,⟨⟨(R u79 Z331 79),(R Z5112 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1504,Z6148,Z1504,Z1504⟩,⟨(R (R Z2776 u22 22) u38 38),Z7287,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u15 Z630 15),(R (R Z5282 u38 38) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1900,Z6428,Z1900,Z1900⟩,⟨(R Z3199 u58 58),Z7682,(R Z3199 u58 58),(R Z3199 u58 58)⟩,(R Z4472 u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5662 u96 96) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2236 u108 108),(R Z6737 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3460,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4991 u76 76) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1291,Z5982,Z1291,Z1291⟩,⟨(R u49 Z2547 49),Z7114,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3810⟩,⟨⟨(R u1 Z421 1),(R Z5149 u36 36),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1628 u24 24),(R Z6194 u98 98),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2841 127),(R (R Z7343 u94 94) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4154 u38 38)⟩,⟨⟨Z691,(R (R Z5464 u36 36) u38 38),Z691,Z691⟩,⟨(R (R Z1975 u70 70) u98 98),(R Z6476 u108 108),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R u127 Z3255 127),(R (R Z7759 u98 98) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4536 u96 96)⟩,⟨⟨Z941,(R (R Z5720 u38 38) u96 96),Z941,Z941⟩,⟨Z2326,Z6806,Z2326,Z2326⟩,Z3521,(R (R Z4774 u36 36) u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5023 u38 38) u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1370,(R Z6040 u70 70),Z1370,Z1370⟩,⟨Z2645,Z7173,Z2645,Z2645⟩,Z3875⟩,⟨⟨(R Z481 u42 42),(R (R Z5222 u84 84) u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6248,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u88 Z2900 88),Z7432,(R u88 Z2900 88),(R u88 Z2900 88)⟩,(R Z4230 u84 84)⟩,⟨⟨(R u79 Z742 79),(R (R Z5539 u90 90) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z2039 40),(R (R Z6552 u98 98) u108 108),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u127 Z3298 127),(R (R Z4586 u36 36) u126 126)⟩,⟨⟨Z985,(R (R Z5756 u36 36) u38 38),Z985,Z985⟩,⟨Z2378,(R Z6836 u94 94),Z2378,Z2378⟩,Z3618,(R (R Z4850 u38 38) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4910 u76 76) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u86 (R Z1127 u70 70) 86) u94 94),(R Z5791 u38 38),(R (R u86 (R Z1127 u70 70) 86) u94 94),(R (R u86 (R Z1127 u70 70) 86) u94 94)⟩,⟨(R u40 Z2468 40),(R Z6928 u70 70),(R u40 Z2468 40),(R u40 Z2468 40)⟩,Z3689⟩,⟨⟨(R Z244 u70 70),(R (R Z5064 u38 38) u84 84),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1465,Z6108,Z1465,Z1465⟩,⟨(R u113 Z2727 113),(R Z7239 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,(R (R Z4054 u76 76) u84 84)⟩,⟨⟨Z581,(R (R Z5265 u84 84) u96 96),Z581,Z581⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6336,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z3124,(R (R Z7638 u94 94) u108 108),Z3124,Z3124⟩,(R Z4400 u90 90)⟩,⟨⟨(R u15 Z763 15),(R (R Z5583 u90 90) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u122 (R u106 Z2181 106) 122),Z6668,(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,Z3412,Z4696⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4966 u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,Z5930,Z1235,Z1235⟩,⟨(R u49 Z2518 49),(R Z7063 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3756⟩,⟨⟨(R u79 Z346 79),(R Z5128 u36 36),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1512,Z6160,Z1512,Z1512⟩,⟨Z2782,Z7299,Z2782,Z2782⟩,(R Z4108 u76 76)⟩,⟨⟨(R u79 Z647 79),(R Z5288 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1911,Z6440,Z1911,Z1911⟩,⟨(R Z3203 u58 58),(R Z7701 u94 94),(R Z3203 u58 58),(R Z3203 u58 58)⟩,Z4494⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5679 u38 38) u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2241,Z6752,Z2241,Z2241⟩,Z3465,(R (R Z4750 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5003 u38 38) u76 76) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1299,(R Z5990 u98 98),Z1299,Z1299⟩,⟨(R u49 Z2597 49),(R Z7119 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3823⟩,⟨⟨(R u65 Z437 65),(R Z5154 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1659,Z6204,Z1659,Z1659⟩,⟨(R u127 Z2850 127),(R Z7350 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4172⟩,⟨⟨Z710,(R Z5509 u90 90),Z710,Z710⟩,⟨(R u40 Z1981 40),(R Z6500 u94 94),(R u40 Z1981 40),(R u40 Z1981 40)⟩,(R u127 Z3259 127),(R Z4544 u96 96)⟩,⟨⟨(R Z964 u84 84),(R Z5728 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2343,(R Z6819 u98 98),Z2343,Z2343⟩,Z3540,(R Z4780 u84 84)⟩⟩,⟨⟨⟨Z180,(R (R (R Z5028 u38 38) u76 76) u126 126),Z180,Z180⟩,⟨Z1392,(R Z6052 u70 70),Z1392,Z1392⟩,⟨(R (R Z2668 u36 36) u60 60),Z7180,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3881⟩,⟨⟨(R u106 Z492 106),(R (R Z5227 u84 84) u90 90),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1787 u36 36),Z6260,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z3018,(R Z7567 u94 94),Z3018,Z3018⟩,(R Z4314 u90 90)⟩,⟨⟨(R u79 Z746 79),(R (R Z5545 u36 36) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z6564 u98 98),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,Z3322,(R Z4604 u38 38)⟩,⟨⟨(R Z995 u24 24),(R Z5762 u36 36),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2385 106),(R Z6858 u108 108),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3633,(R Z4855 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4917 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1153 u24 24),(R Z5802 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6977 u70 70) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3703⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5070 u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1492,Z6124,Z1492,Z1492⟩,⟨(R u113 Z2738 113),(R Z7245 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R Z4070 u76 76)⟩,⟨⟨Z589,(R (R Z5271 u36 36) u84 84),Z589,Z589⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6404,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u63 Z3128 63),(R (R Z7647 u98 98) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4420 u90 90) u126 126)⟩,⟨⟨(R u15 Z767 15),(R (R Z5599 u38 38) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2192,Z6692,Z2192,Z2192⟩,Z3432,Z4712⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4970 u38 38) u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1259,(R Z5956 u70 70),Z1259,Z1259⟩,⟨(R u113 Z2533 113),(R Z7102 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3762⟩,⟨⟨(R u40 Z366 40),(R (R Z5138 u36 36) u96 96),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6174,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2800 u114 114) u126 126),(R Z7327 u108 108),(R (R Z2800 u114 114) u126 126),(R (R Z2800 u114 114) u126 126)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u79 Z658 79),(R (R Z5302 u84 84) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1920,(R Z6454 u98 98),Z1920,Z1920⟩,⟨(R u63 Z3247 63),(R Z7709 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4516 u36 36) u96 96)⟩,⟨⟨Z878,(R (R Z5709 u36 36) u96 96),Z878,Z878⟩,⟨Z2295,Z6761,Z2295,Z2295⟩,Z3493,(R Z4757 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1309,Z6008,Z1309,Z1309⟩,⟨(R u113 Z2622 113),(R Z7125 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3831⟩,⟨⟨(R u65 Z449 65),(R Z5160 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6220,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u40 Z2862 40),(R Z7365 u108 108),(R u40 Z2862 40),(R u40 Z2862 40)⟩,(R Z4186 u126 126)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5521 u90 90) u96 96),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z2016,(R Z6520 u94 94),Z2016,Z2016⟩,(R u63 Z3266 63),(R (R Z4556 u36 36) u38 38)⟩,⟨⟨Z969,(R Z5743 u96 96),Z969,Z969⟩,⟨Z2348,(R Z6824 u108 108),Z2348,Z2348⟩,Z3575,(R (R Z4816 u36 36) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5035 u76 76) u126 126),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1396,(R (R Z6062 u70 70) u98 98),Z1396,Z1396⟩,⟨(R (R Z2673 u36 36) u60 60),Z7190,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,(R Z3931 u96 96)⟩,⟨⟨(R u15 Z518 15),(R Z5235 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1797,Z6280,Z1797,Z1797⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7583 u94 94) u108 108),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R Z4328 u96 96)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5550 u36 36) u90 90) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2095,Z6588,Z2095,Z2095⟩,Z3327,(R (R Z4618 u38 38) u126 126)⟩,⟨⟨(R Z1044 u22 22),(R (R Z5767 u36 36) u126 126),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2398 u126 126),Z6878,(R Z2398 u126 126),(R Z2398 u126 126)⟩,Z3641,(R Z4860 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1159 88),(R (R Z5810 u38 38) u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R (R Z6982 u70 70) u94 94) u98 98),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3729⟩,⟨⟨(R u15 Z315 15),(R (R Z5104 u90 90) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1497 u94 94),(R Z6130 u98 98),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2745 113),(R Z7255 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R (R Z4084 u36 36) u76 76)⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5276 u36 36) u84 84) u126 126),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1893 u38 38),(R Z6412 u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3166 127),(R Z7662 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4450⟩,⟨⟨(R u79 Z793 79),Z5628,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2199,(R Z6719 u70 70),Z2199,Z2199⟩,Z3451,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4978 u76 76) u90 90) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1286 u90 90) u121 121),Z5968,(R (R Z1286 u90 90) u121 121),(R (R Z1286 u90 90) u121 121)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u121 121),Z7109,(R (R (R u113 Z2540 113) u114 114) u121 121),(R (R (R u113 Z2540 113) u114 114) u121 121)⟩,Z3773⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5144 u96 96),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6186,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2826 63),(R Z7338 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4138⟩,⟨⟨Z676,(R (R Z5309 u84 84) u126 126),Z676,Z676⟩,⟨(R (R Z1971 u98 98) u104 104),Z6462,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u127 Z3251 127),(R Z7727 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4524 u96 96)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5714 u36 36) u96 96),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2317,Z6775,Z2317,Z2317⟩,Z3505,Z4764⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5017 u36 36) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1343,Z6020,Z1343,Z1343⟩,⟨(R u113 Z2633 113),(R Z7147 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3866⟩,⟨⟨Z465,Z5183,Z465,Z465⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6234,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2881 u24 24),(R Z7424 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R (R Z4210 u84 84) u96 96)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5532 u36 36) u90 90) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2027 u104 104),(R Z6534 u98 98),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3273 63),(R Z4572 u36 36)⟩,⟨⟨Z978,(R (R Z5749 u96 96) u126 126),Z978,Z978⟩,⟨Z2364,(R (R Z6829 u94 94) u98 98),Z2364,Z2364⟩,Z3614,(R Z4822 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5050 u76 76) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1402,(R Z6080 u70 70),Z1402,Z1402⟩,⟨(R u124 Z2690 124),(R Z7228 u98 98),(R u124 Z2690 124),(R u124 Z2690 124)⟩,(R Z4008 u96 96)⟩,⟨⟨(R u79 Z551 79),(R (R Z5247 u84 84) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1810,Z6302,Z1810,Z1810⟩,⟨(R u124 (R u122 Z3099 122) 124),(R Z7607 u108 108),(R u124 (R u122 Z3099 122) 124),(R u124 (R u122 Z3099 122) 124)⟩,Z4354⟩,⟨⟨(R u79 Z754 79),(R (R Z5555 u38 38) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2107 u42 42),(R Z6612 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3355,Z4638⟩,⟨⟨(R u86 Z1051 86),(R (R Z5778 u36 36) u126 126),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6905 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3647,(R Z4868 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4904 u76 76) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5785 u36 36) u126 126),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6921 u70 70) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3666⟩,⟨⟨(R u65 Z237 65),(R Z5061 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z6096 u70 70),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u49 Z2712 49),Z7235,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z4038⟩,⟨⟨Z578,(R (R Z5262 u84 84) u96 96),Z578,Z578⟩,⟨Z1817,Z6320,Z1817,Z1817⟩,⟨(R u124 (R u122 Z3112 122) 124),(R Z7634 u94 94),(R u124 (R u122 Z3112 122) 124),(R u124 (R u122 Z3112 122) 124)⟩,(R (R Z4378 u90 90) u96 96)⟩,⟨⟨(R u15 Z760 15),(R Z5577 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u122 (R u106 Z2168 106) 122),(R Z6656 u108 108),(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,Z3375,(R Z4690 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4934 u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5853,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u49 Z2514 49),Z7050,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3739⟩,⟨⟨(R u79 Z335 79),(R (R Z5114 u90 90) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1506,(R Z6152 u108 108),Z1506,Z1506⟩,⟨(R (R Z2777 u22 22) u38 38),Z7290,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5284 u38 38) u84 84) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1901,(R Z6432 u108 108),Z1901,Z1901⟩,⟨(R Z3200 u58 58),Z7685,(R Z3200 u58 58),(R Z3200 u58 58)⟩,(R Z4476 u36 36)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5668 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2237 u108 108),(R Z6743 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3462,(R Z4746 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4993 u38 38) u76 76),Z88,Z88⟩,⟨Z1293,Z5984,Z1293,Z1293⟩,⟨(R u49 Z2548 49),Z7115,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3811⟩,⟨⟨(R u1 Z424 1),(R Z5151 u36 36),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1629,(R Z6196 u98 98),Z1629,Z1629⟩,⟨(R u127 Z2846 127),(R Z7345 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4156 u38 38)⟩,⟨⟨Z694,(R Z5469 u36 36),Z694,Z694⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),Z6482,(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z3256 127),(R (R Z7760 u98 98) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4538 u96 96)⟩,⟨⟨Z943,(R (R Z5721 u38 38) u96 96),Z943,Z943⟩,⟨Z2329,(R Z6807 u94 94),Z2329,Z2329⟩,Z3524,(R (R Z4775 u38 38) u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5024 u38 38) u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1388,(R Z6042 u70 70),Z1388,Z1388⟩,⟨Z2647,Z7176,Z2647,Z2647⟩,Z3878⟩,⟨⟨(R Z483 u42 42),(R (R (R Z5224 u84 84) u90 90) u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1765,(R Z6250 u94 94),Z1765,Z1765⟩,⟨(R u88 Z2903 88),(R Z7436 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,(R Z4234 u84 84)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5541 u90 90) u96 96) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z2040 40),(R Z6556 u98 98),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3317,(R (R Z4588 u36 36) u126 126)⟩,⟨⟨Z986,(R (R Z5757 u36 36) u38 38),Z986,Z986⟩,⟨(R u106 Z2379 106),(R Z6837 u94 94),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3619,(R Z4851 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4911 u36 36) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z5792 u38 38),Z1129,Z1129⟩,⟨(R u40 Z2469 40),(R Z6934 u70 70),(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3690⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5065 u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1470,Z6112,Z1470,Z1470⟩,⟨(R u113 Z2731 113),(R Z7240 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,(R (R Z4056 u76 76) u84 84)⟩,⟨⟨Z585,(R (R (R Z5267 u84 84) u96 96) u126 126),Z585,Z585⟩,⟨(R (R Z1867 u98 98) u104 104),Z6338,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u63 Z3125 63),(R Z7639 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4406 u90 90)⟩,⟨⟨(R u15 Z764 15),(R (R Z5585 u90 90) u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6676 u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,Z3413,(R Z4706 u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4967 u76 76) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1236,Z5938,Z1236,Z1236⟩,⟨(R u49 Z2524 49),Z7065,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3758⟩,⟨⟨Z349,(R Z5129 u38 38),Z349,Z349⟩,⟨Z1513,Z6164,Z1513,Z1513⟩,⟨(R u86 Z2783 86),Z7303,(R u86 Z2783 86),(R u86 Z2783 86)⟩,(R Z4112 u76 76)⟩,⟨⟨(R u79 Z648 79),(R Z5289 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1912,Z6444,Z1912,Z1912⟩,⟨(R u63 Z3232 63),(R Z7702 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4498⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5701 u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2249,(R Z6753 u94 94),Z2249,Z2249⟩,Z3488,(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5008 u76 76) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1300,(R Z5992 u98 98),Z1300,Z1300⟩,⟨(R u49 Z2598 49),(R Z7120 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3827⟩,⟨⟨(R u65 Z440 65),(R (R Z5156 u36 36) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6212,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2852 127),(R Z7351 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4174⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5510 u90 90) u96 96),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u40 Z1983 40),(R Z6504 u94 94),(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u127 Z3260 127),(R (R Z4550 u96 96) u126 126)⟩,⟨⟨(R Z965 u84 84),(R Z5729 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2344,Z6820,Z2344,Z2344⟩,Z3553,(R Z4781 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5030 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1393,(R Z6054 u70 70),Z1393,Z1393⟩,⟨(R Z2670 u36 36),(R Z7183 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3885⟩,⟨⟨(R u106 Z503 106),(R (R Z5231 u84 84) u90 90),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1788 u36 36),Z6264,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z3037 63),(R Z7568 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4318⟩,⟨⟨(R u79 Z747 79),(R (R Z5546 u36 36) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z6572,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,Z3324,(R Z4606 u38 38)⟩,⟨⟨(R Z996 u24 24),(R Z5763 u36 36),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u106 Z2387 106),(R Z6869 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3635,(R Z4856 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4920 u76 76) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1154 u24 24),(R Z5803 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6978 u70 70),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3706⟩,⟨⟨(R u15 Z305 15),(R (R Z5072 u84 84) u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1494 u94 94),(R Z6125 u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2739 113),(R Z7246 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨Z590,(R (R Z5272 u36 36) u84 84),Z590,Z590⟩,⟨Z1871,(R Z6406 u94 94),Z1871,Z1871⟩,⟨(R u63 Z3140 63),(R Z7649 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4422⟩,⟨⟨(R u15 Z768 15),(R (R Z5608 u36 36) u38 38),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2193,Z6696,Z2193,Z2193⟩,Z3433,(R Z4718 u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4973 u76 76) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1260,Z5960,Z1260,Z1260⟩,⟨(R u113 Z2535 113),Z7104,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3763⟩,⟨⟨(R u40 Z368 40),(R (R Z5139 u38 38) u96 96),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6176,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2814 63),(R Z7332 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4130⟩,⟨⟨(R u79 Z659 79),(R Z5303 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1922,(R Z6456 u98 98),Z1922,Z1922⟩,⟨(R u127 Z3248 127),(R (R Z7718 u94 94) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4518 u38 38) u96 96)⟩,⟨⟨(R Z887 u22 22),(R (R Z5711 u36 36) u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2300,Z6767,Z2300,Z2300⟩,Z3495,(R Z4758 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5013 u36 36) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1311 u58 58),(R Z6012 u108 108),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u113 Z2623 113),(R Z7126 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3832⟩,⟨⟨(R u65 Z450 65),(R Z5161 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6222,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u40 Z2865 40),(R Z7389 u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩,(R Z4188 u126 126)⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5522 u36 36) u90 90),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z2019,(R Z6522 u94 94),Z2019,Z2019⟩,(R u63 Z3267 63),(R Z4558 u36 36)⟩,⟨⟨Z972,(R Z5744 u96 96),Z972,Z972⟩,⟨Z2351,Z6825,Z2351,Z2351⟩,Z3589,(R (R Z4817 u38 38) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5043 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1397,(R (R Z6064 u70 70) u98 98),Z1397,Z1397⟩,⟨(R u124 Z2678 124),(R Z7191 u94 94),(R u124 Z2678 124),(R u124 Z2678 124)⟩,(R Z3934 u36 36)⟩,⟨⟨(R u15 Z519 15),(R (R Z5236 u84 84) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1799,Z6284,Z1799,Z1799⟩,⟨(R u127 Z3061 127),(R Z7585 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4334 u38 38)⟩,⟨⟨(R u79 Z751 79),(R (R Z5551 u38 38) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2096,Z6592,Z2096,Z2096⟩,Z3328,(R (R Z4620 u38 38) u126 126)⟩,⟨⟨(R Z1046 u22 22),(R Z5774 u36 36),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2401,(R Z6889 u70 70),Z2401,Z2401⟩,Z3642,(R Z4864 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1161 88),(R Z5811 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u49 Z2509 49),(R (R Z6989 u70 70) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3733⟩,⟨⟨(R u15 Z318 15),(R (R Z5105 u36 36) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1499,(R Z6132 u98 98),Z1499,Z1499⟩,⟨Z2750,(R Z7260 u108 108),Z2750,Z2750⟩,(R (R Z4086 u38 38) u76 76)⟩,⟨⟨(R u15 Z620 15),(R (R Z5277 u38 38) u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1894 u38 38),Z6414,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z3175 u121 121) u126 126),Z7664,(R (R Z3175 u121 121) u126 126),(R (R Z3175 u121 121) u126 126)⟩,Z4454⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5653 u36 36) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2211,(R (R Z6720 u70 70) u94 94),Z2211,Z2211⟩,Z3452,(R (R Z4740 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4980 u76 76) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1287 u121 121),Z5970,(R Z1287 u121 121),(R Z1287 u121 121)⟩,⟨(R u49 Z2542 49),Z7110,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3794⟩,⟨⟨Z406,(R Z5145 u96 96),Z406,Z406⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6188,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2834 127),Z7339,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4142⟩,⟨⟨Z688,(R (R Z5311 u84 84) u126 126),Z688,Z688⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z6464,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z3252 127),(R Z7730 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4530 u96 96)⟩,⟨⟨Z917,(R (R (R Z5716 u36 36) u96 96) u126 126),Z917,Z917⟩,⟨Z2318,Z6776,Z2318,Z2318⟩,Z3506,Z4765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5018 u36 36) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1364,(R Z6032 u70 70),Z1364,Z1364⟩,⟨(R u113 Z2634 113),(R Z7158 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3868⟩,⟨⟨Z471,(R Z5189 u126 126),Z471,Z471⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6242,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u88 Z2889 88),Z7425,(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R (R Z4216 u36 36) u84 84)⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5533 u38 38) u90 90) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2028 u104 104),(R Z6536 u98 98),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3274 63),(R Z4574 u36 36)⟩,⟨⟨Z979,(R (R Z5751 u96 96) u126 126),Z979,Z979⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6830 u94 94),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3615,(R Z4823 u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5051 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1405,(R (R Z6084 u70 70) u108 108),Z1405,Z1405⟩,⟨(R (R Z2696 u84 84) u114 114),Z7230,(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩,(R Z4012 u36 36)⟩,⟨⟨(R u79 Z555 79),(R (R Z5257 u84 84) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1812,(R Z6308 u94 94),Z1812,Z1812⟩,⟨(R u124 (R u122 Z3101 122) 124),(R Z7618 u108 108),(R u124 (R u122 Z3101 122) 124),(R u124 (R u122 Z3101 122) 124)⟩,Z4356⟩,⟨⟨(R u79 Z755 79),(R (R Z5556 u38 38) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2108 u42 42),Z6616,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3357,(R Z4646 u126 126)⟩,⟨⟨(R u86 Z1053 86),(R Z5779 u36 36),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6906 u70 70) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3651,(R Z4870 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21880 ok21880)
