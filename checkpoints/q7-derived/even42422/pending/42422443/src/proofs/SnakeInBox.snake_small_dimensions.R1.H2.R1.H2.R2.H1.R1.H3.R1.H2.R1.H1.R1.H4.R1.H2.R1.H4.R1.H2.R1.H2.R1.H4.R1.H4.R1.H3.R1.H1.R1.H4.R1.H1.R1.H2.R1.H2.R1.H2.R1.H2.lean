import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s46409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841377) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 954870333990141982) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 9298185926231953539112) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598382910851810972958756) (lf 130855172161606) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 96217938911367) (lf 3195163) (lf 96217938911367) (lf 96217938911367)) (node (lf 3154436111) (lf 1116987274916986924) (lf 3154436111) (lf 3154436111)) (node (lf 6510223433) (lf 9298276029010826690656) (lf 6510223433) (lf 6510223433)) (node (lf 15638257865) (lf 8191345237617185357836) (lf 15638257865) (lf 15638257865))) (node (node (lf 101715631349909) (lf 3342667) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123072213014) (lf 1026927929907249210) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239449) (lf 792721498770374688) (lf 15101239449) (lf 15101239449)) (node (lf 17248886961) (lf 8707908119275567382548) (lf 17248886961) (lf 17248886961))) (node (node (lf 53330676293663) (lf 3539315) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592287) (lf 1117010368419266646) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862871) (lf 107762072190996) (lf 140202833862871) (lf 140202833862871)) (node (lf 13872496543863466164280) (lf 8560181059691454447664) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1138823) (lf 17249067257) (lf 1138823) (lf 1138823)) (node (lf 828759099802173604) (lf 878296496611885096) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 647235) (lf 8486403088396713525292) (lf 647235) (lf 647235)) (node (lf 134706081079493) (lf 140752387571806) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1225023082331373582) (lf 3506473) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 1450033) (lf 963865987097739310) (lf 1450033) (lf 1450033)) (node (lf 64327672045589) (lf 16577101844) (lf 64327672045589) (lf 64327672045589)) (node (lf 16040960235) (lf 7305703364793423233038) (lf 16040960235) (lf 16040960235))) (node (node (lf 8043618172539877081226) (lf 3539287) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543157) (lf 1008913531800387648) (lf 4362543157) (lf 4362543157)) (node (lf 6241869907) (lf 891820490371940420) (lf 6241869907) (lf 6241869907)) (node (lf 2007251) (lf 1062934181703188506) (lf 2007251) (lf 2007251))) (node (node (lf 1335331) (lf 3277185) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 1035953271707844708) (lf 17114325167) (lf 17114325167)) (node (lf 70925010329693) (lf 122056126218266) (lf 70925010329693) (lf 70925010329693)) (node (lf 17114833147) (lf 1071964470836330564) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 4630683653) (lf 4630683653)) (node (lf 7315267629) (lf 1008913530189774888) (lf 7315267629) (lf 7315267629)) (node (lf 1794243) (lf 9298023803242437673012) (lf 1794243) (lf 1794243)) (node (lf 108203214755541699262988326) (lf 6493974566855176880140) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 117110136283283) (lf 3408183) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766697) (lf 878304193998700596) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295802005) (lf 16577495108) (lf 14295802005) (lf 14295802005)) (node (lf 15906676909) (lf 990869989521752078) (lf 15906676909) (lf 15906676909))) (node (node (lf 120957017686156) (lf 3440993) (lf 120957017686156) (lf 120957017686156)) (node (lf 16711688377) (lf 1008916280780783688) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 81373255860236) (lf 16846119067) (lf 16846119067)) (node (lf 8121131061) (lf 8560181050895361425440) (lf 8121131061) (lf 8121131061))) (node (node (lf 88255274414894044227608580) (lf 900803497686532120) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9445602264933327044768) (lf 1144050657881211000) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17248821471) (lf 96768029491236) (lf 17248821471) (lf 17248821471)) (node (lf 8389501021) (lf 9445723866517553774662) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 13355835527) (lf 3211535) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 878304193461829676) (lf 7315234829) (lf 7315234829)) (node (lf 7449747535) (lf 9298167925027583557696) (lf 7449747535) (lf 7449747535)) (node (lf 57731273498697) (lf 8560172032700990390284) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10671546515) (lf 3195205) (lf 10671546515) (lf 10671546515)) (node (lf 64324987297813) (lf 1116999922052169780) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967038103) (lf 16577822828) (lf 14967038103) (lf 14967038103)) (node (lf 17114718383) (lf 8560027921910960783380) (lf 17114718383) (lf 17114718383))) (node (node (lf 105014032031887) (lf 3244397) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362559541) (lf 1026937276360065108) (lf 4362559541) (lf 4362559541)) (node (lf 15101305045) (lf 87970459942926) (lf 15101305045) (lf 15101305045)) (node (lf 16443416757) (lf 8117450188125295378468) (lf 16443416757) (lf 16443416757))) (node (node (lf 8412526040113757855876) (lf 1144021517937393688) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172896167502018) (lf 9297933724652820332584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772442787) (lf 129754184122416) (lf 15772442787) (lf 15772442787)) (node (lf 70927023726655) (lf 1071986461069115472) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 155655) (lf 70927023611969) (lf 155655) (lf 155655)) (node (lf 10920724719606218145828) (lf 1008913529518686238) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535120453701) (lf 8486313016404165951532) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307766132963) (lf 15570108496) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 927837191354310794) (lf 3326235) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 97318524477583) (lf 1144008872681259052) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107603027) (lf 9298276031209849946212) (lf 6107603027) (lf 6107603027)) (node (lf 15638241449) (lf 666610815545278478) (lf 15638241449) (lf 15638241449))) (node (node (lf 828750302635278484) (lf 3260753) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515671) (lf 1116999922454822970) (lf 1515671) (lf 1515671)) (node (lf 16711950537) (lf 87968916832288) (lf 16711950537) (lf 16711950537)) (node (lf 140753462198448) (lf 6493992588950267789338) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 6510092321) (lf 3424633) (lf 6510092321) (lf 6510092321)) (node (lf 8523341883) (lf 1144031966183538774) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612375) (lf 122055723565076) (lf 140202699612375) (lf 140202699612375)) (node (lf 16712114361) (lf 1044931877553176624) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1204363) (lf 141304358772929) (lf 1204363) (lf 1204363)) (node (lf 1044936280432255142) (lf 878300894658461736) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 876611) (lf 9298276000423524368428) (lf 876611) (lf 876611)) (node (lf 9003074085041039229124) (lf 130857722298476) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403094675) (lf 3244331) (lf 10403094675) (lf 10403094675)) (node (lf 3288719401) (lf 1026916381881040942) (lf 3288719401) (lf 3288719401)) (node (lf 12544308438262509879316) (lf 12013797408) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846282987) (lf 8707655914397899292686) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403094669) (lf 3195229) (lf 10403094669) (lf 10403094669)) (node (lf 4362543145) (lf 1035935129564659776) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 1044942877702815812) (lf 6376087579) (lf 6376087579)) (node (lf 2023603) (lf 6493992592248802672672) (lf 2023603) (lf 2023603))) (node (node (lf 11208532131) (lf 756688309610414104) (lf 11208532131) (lf 11208532131)) (node (lf 8657575985) (lf 1135032463510175844) (lf 8657575985) (lf 8657575985)) (node (lf 70925010313297) (lf 140747824168986) (lf 70925010313297) (lf 70925010313297)) (node (lf 17114816747) (lf 8707908145663846449220) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 368653) (lf 1035935127954047016) (lf 368653) (lf 368653)) (node (lf 1925259) (lf 9371954894725486215220) (lf 1925259) (lf 1925259)) (node (lf 131407277777095) (lf 6493992581253686394892) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14295670933) (lf 3522871) (lf 14295670933) (lf 14295670933)) (node (lf 864788446912544936) (lf 900827139937992756) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134704470204565) (lf 655411) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104127590573) (lf 1071934784022380558) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 52229017165839) (lf 3375461) (lf 52229017165839) (lf 52229017165839)) (node (lf 9150449853405299277976) (lf 1035937878545055816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057755) (lf 96766418878476) (lf 68725987057755) (lf 68725987057755)) (node (lf 7852564565) (lf 999887084515360800) (lf 7852564565) (lf 7852564565))) (node (node (lf 99517413531813) (lf 963877532842246168) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 9150395792063801491480) (lf 581699) (lf 581699)) (node (lf 15101304993) (lf 120957285662756) (lf 15101304993) (lf 15101304993)) (node (lf 141304224719085) (lf 8707908146763358076998) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1155211) (lf 3195157) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 900827139401121836) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302181903) (lf 9371909869724328706120) (lf 5302181903) (lf 5302181903)) (node (lf 57731273269289) (lf 8117459182130410602508) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7895918115861830975622) (lf 3342661) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702591025301) (lf 1144013270727770164) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101255893) (lf 806234502648332300) (lf 15101255893) (lf 15101255893)) (node (lf 140203773452463) (lf 7305793440084505690132) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7010483411371519295630) (lf 3162479) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8389091381) (lf 1117009268907638868) (lf 8389091381) (lf 8389091381)) (node (lf 1826911) (lf 108861181181966) (lf 1826911) (lf 1826911)) (node (lf 974951) (lf 990882084149657636) (lf 974951) (lf 974951))) (node (node (lf 6912548903) (lf 878296495940796446) (lf 6912548903) (lf 6912548903)) (node (lf 8412670172895966150788) (lf 8264979106917989695528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139264549) (lf 13153992772) (lf 57731139264549) (lf 57731139264549)) (node (lf 115457138711701987074490430) (lf 9445732885811436437596) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 548883) (lf 70926620958785) (lf 548883) (lf 548883)) (node (lf 10920940896786848227366) (lf 1035935127282958366) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1477237857281687620) (lf 8486340038001930223660) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 130307497681061) (lf 122060555403356) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 5435940877) (lf 3195173) (lf 5435940877) (lf 5435940877)) (node (lf 131403384938639) (lf 837765197531136046) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 16577036300) (lf 14295916691) (lf 14295916691)) (node (lf 15638012073) (lf 8191075022739054264334) (lf 15638012073) (lf 15638012073))) (node (node (lf 1270064574955216914) (lf 3473749) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 1466519) (lf 1144021520219095098) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227720) (lf 882803944261713956) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 958547) (lf 8191147086930162090010) (lf 958547) (lf 958547))) (node (node (lf 106113677910169) (lf 3539321) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 1035951072684589152) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918371161194702) (lf 140747421515796) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445854497302812360888) (lf 8781650074967428808752) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597587) (lf 17249050817) (lf 1597587) (lf 1597587)) (node (lf 1342104577880981538) (lf 878307491728326696) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1679555) (lf 9371846805035894243374) (lf 1679555) (lf 1679555)) (node (lf 9003074083391570215076) (lf 7305550241306580729868) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1220629) (lf 3440943) (lf 1220629) (lf 1220629)) (node (lf 4362477613) (lf 1116988374428614702) (lf 4362477613) (lf 4362477613)) (node (lf 14295916741) (lf 12013830180) (lf 14295916741) (lf 14295916741)) (node (lf 1639378441399517284) (lf 8560172033800502018062) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14832378005) (lf 3342685) (lf 14832378005) (lf 14832378005)) (node (lf 8120639529) (lf 1135014321366990912) (lf 8120639529) (lf 8120639529)) (node (lf 14967087323) (lf 1112516664597741638) (lf 14967087323) (lf 14967087323)) (node (lf 1859795) (lf 792721500716531744) (lf 1859795) (lf 1859795))) (node (node (lf 29140078370853) (lf 783709907374686232) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744801) (lf 1117019164512288870) (lf 141300197744801) (lf 141300197744801)) (node (lf 12987084341976450695248) (lf 108862389141536) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 16846119099) (lf 1044943972181082182) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 1135014319756378152) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 9371846811632964010042) (lf 13758931085) (lf 13758931085)) (node (lf 131407143297191) (lf 9445471633052583362572) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2080579607) (lf 3309885) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 963877534721294388) (lf 417827) (lf 417827)) (node (lf 52232641372183) (lf 14764703795) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438291503) (lf 8707908115977032499214) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88521357615247) (lf 3359079) (lf 88521357615247) (lf 88521357615247)) (node (lf 1007675) (lf 1135017070347386952) (lf 1007675) (lf 1007675)) (node (lf 1567305453124927572) (lf 120955675049996) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 16712114405) (lf 1153009474127659040) (lf 16712114405) (lf 16712114405))) (node (node (lf 125905424130181) (lf 1026927927625547800) (lf 125905424130181) (lf 125905424130181)) (node (lf 1728707) (lf 6862945487022662680606) (lf 1728707) (lf 1728707)) (node (lf 1859683) (lf 130852890460196) (lf 1859683) (lf 1859683)) (node (lf 9445872513900345131228) (lf 999920069864292432) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 147337511018500) (lf 3326229) (lf 147337511018500) (lf 147337511018500)) (node (lf 129754184654988) (lf 963877534184423468) (lf 129754184654988) (lf 129754184654988)) (node (lf 14966972615) (lf 8486529204579442917448) (lf 14966972615) (lf 14966972615)) (node (lf 66527500509225) (lf 8781541968785162420236) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10330428900450345598996) (lf 3293511) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9002839869819446395028) (lf 900822189384204346) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255881) (lf 1062947927746248716) (lf 15101255881) (lf 15101255881)) (node (lf 17248936173) (lf 891794095449096212) (lf 17248936173) (lf 17248936173))) (node (node (lf 8191210140627843072142) (lf 3285391) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389140525) (lf 1144030866671910996) (lf 8389140525) (lf 8389140525)) (node (lf 69825498701855) (lf 127552879132686) (lf 69825498701855) (lf 69825498701855)) (node (lf 2023655) (lf 9445723847825856102436) (lf 2023655) (lf 2023655))) (node (node (lf 11342766215) (lf 878300893987373086) (lf 11342766215) (lf 11342766215)) (node (lf 56629748359175) (lf 9371846801737359360040) (lf 56629748359175) (lf 56629748359175)) (node (lf 59930430971941) (lf 129755526299716) (lf 59930430971941) (lf 59930430971941)) (lf 140203773386943)))) (node (node (node (node (lf 1138821) (lf 141304359002361) (lf 1138821) (lf 1138821)) (node (lf 101716705222821) (lf 1135014319085289502) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147973) (lf 9150449846254446313516) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307766132901) (lf 140752253354076) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3288604685) (lf 3375401) (lf 3288604685) (lf 3288604685)) (node (lf 1071953480082833550) (lf 900815592314437678) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 16577052686) (lf 1744981) (lf 1744981)) (node (lf 893035) (lf 738668409583337486) (lf 893035) (lf 893035))) (node (node (lf 10671579283) (lf 3408215) (lf 10671579283) (lf 10671579283)) (node (lf 1368215) (lf 954870336271843392) (lf 1368215) (lf 1368215)) (node (lf 1117015867253129368) (lf 990890335318802468) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 111830139851395718072385586) (lf 8560181047596826542106) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15100813465) (lf 3359103) (lf 15100813465) (lf 15100813465)) (node (lf 12819325103) (lf 1135030264486920288) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918370892693662) (lf 107762474844186) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8389615675) (lf 990899676335702084) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409392645) (lf 9482770506747171569856) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 954870334661230632) (lf 1417261) (lf 1417261)) (node (lf 1695939) (lf 8412553066105004310580) (lf 1695939) (lf 1695939)) (node (lf 61029942616135) (lf 8707502790911056789516) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10182981059645284720658) (lf 3473717) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 11879702701) (lf 1144009972192886830) (lf 11879702701) (lf 11879702701)) (node (lf 14832804037) (lf 12013928496) (lf 14832804037) (lf 14832804037)) (node (lf 1639378441399468076) (lf 8117459183229922230286) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 990879889287708812) (lf 3293535) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12416622745) (lf 954873085252239432) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 135804450734160) (lf 14967070931) (lf 14967070931)) (node (lf 2007157) (lf 7305793446681575456800) (lf 2007157) (lf 2007157))) (node (node (lf 55528894341157) (lf 837753102903230488) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194036617376) (lf 1144040762276560998) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12987084341976316379168) (lf 127554087092256) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 70926889492573) (lf 8191345269503022563398) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4764917767) (lf 3260685) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416781) (lf 878297596391964716) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097415308) (lf 9150485886046581620800) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9076870068535266164902) (lf 8707655913298387664908) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268893331) (lf 3440961) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 1026927929504596020) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248573974) (lf 14899634270) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13503584176538181550126) (lf 6493992585651732906004) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 105014166282383) (lf 3228009) (lf 105014166282383) (lf 105014166282383)) (node (lf 137451705688242) (lf 963886881576763476) (lf 137451705688242) (lf 137451705688242)) (node (lf 15101305051) (lf 130851279847436) (lf 15101305051) (lf 15101305051)) (node (lf 16980549845) (lf 8117360116132747804708) (lf 16980549845) (lf 16980549845))) (node (node (lf 8412526040113757855906) (lf 1116999920173121560) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953868501719538221060) (lf 6641602578033813061672) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504023779) (lf 11811815472) (lf 15504023779) (lf 15504023779)) (node (lf 1139548161054703836) (lf 1153042459476590672) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 3154370575) (lf 3473689) (lf 3154370575) (lf 3154370575)) (node (lf 3288719375) (lf 1026915282369413164) (lf 3288719375) (lf 3288719375)) (node (lf 14966972559) (lf 9298194951023394340936) (lf 14966972559) (lf 14966972559)) (node (lf 15638257893) (lf 1044912086343876620) (lf 15638257893) (lf 15638257893))) (node (node (lf 1261038684137005078) (lf 3195211) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 516147) (lf 963872584167505978) (lf 516147) (lf 516147)) (node (lf 14430052505) (lf 990890333842407438) (lf 14430052505) (lf 14430052505)) (node (lf 17248936113) (lf 1153002877057892372) (lf 17248936113) (lf 17248936113))) (node (node (lf 35736342749209) (lf 3359091) (lf 35736342749209) (lf 35736342749209)) (node (lf 1423205656265392172) (lf 1026938375871692886) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 105784551419033653416149022) (lf 84672327663636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926621024313) (lf 882802289357127728) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 11745419399) (lf 878307491057238046) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768159698950) (lf 9298167911833444024360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930162274341) (lf 120959567364166) (lf 59930162274341) (lf 59930162274341)) (lf 9445881518900173848766))))) (node (node (node (node (node (lf 155653) (lf 70927023841345) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 963857191004717086) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 9150620980841263448104) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678058756990325784612) (lf 140750776959046) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 783713206178758790) (lf 3244315) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7449600047) (lf 1116999921515298860) (lf 7449600047) (lf 7449600047)) (node (lf 1513262256791076936) (lf 9372063005305799114848) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 15638257833) (lf 8560280119092047478796) (lf 15638257833) (lf 15638257833))) (node (node (lf 10805780629) (lf 3178833) (lf 10805780629) (lf 10805780629)) (node (lf 1515699) (lf 1035930178205564986) (lf 1515699) (lf 1515699)) (node (lf 16711852233) (lf 1112485875721568288) (lf 16711852233) (lf 16711852233)) (node (lf 140753462198504) (lf 8781695095570539806740) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 4362346521) (lf 3252619) (lf 4362346521) (lf 4362346521)) (node (lf 8523358271) (lf 1135024763170685014) (lf 8523358271) (lf 8523358271)) (node (lf 123710025162911) (lf 108861583835156) (lf 123710025162911) (lf 123710025162911)) (node (lf 13872528070710259417144) (lf 8707755012281399296048) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1204359) (lf 141304358969537) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123428) (lf 783718703467708456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 745551) (lf 9150485875051465343020) (lf 745551) (lf 745551)) (node (lf 134706081079461) (lf 129757942218856) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1204243) (lf 3522857) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 963877534318641198) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 12013748250) (lf 64327135043605) (lf 64327135043605)) (node (lf 15906726115) (lf 792711605111881742) (lf 15906726115) (lf 15906726115))) (node (node (lf 10805797013) (lf 3490139) (lf 10805797013) (lf 10805797013)) (node (lf 3825639465) (lf 1026926277485690944) (lf 3825639465) (lf 3825639465)) (node (lf 8255152219) (lf 1112497972765573188) (lf 8255152219) (lf 8255152219)) (node (lf 2007219) (lf 1071941381092147226) (lf 2007219) (lf 2007219))) (node (node (lf 303139) (lf 3309953) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 1117018061242564708) (lf 17114325151) (lf 17114325151)) (node (lf 53332690051105) (lf 127553684439066) (lf 53332690051105) (lf 53332690051105)) (node (lf 16980599019) (lf 1153029265336959044) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 368677) (lf 1026913083346157608) (lf 368677) (lf 368677)) (node (lf 1925315) (lf 8486403092794760036404) (lf 1925315) (lf 1925315)) (node (lf 108203214782563847118569510) (lf 7231844329804901122060) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 12147957909) (lf 3424567) (lf 12147957909) (lf 12147957909)) (node (lf 11879686313) (lf 864790093830291508) (lf 11879686313) (lf 11879686313)) (node (lf 16443416725) (lf 13288128563) (lf 16443416725) (lf 16443416725)) (node (lf 16980484301) (lf 999877188910710798) (lf 16980484301) (lf 16980484301))) (node (node (lf 1302559) (lf 3490145) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 1026930675532202056) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 84671790792716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566565) (lf 8707755003485306273824) (lf 8389566565) (lf 8389566565))) (node (node (lf 95119098552483) (lf 900827138058944536) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027619828400288) (lf 1144052853146370172) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101321377) (lf 107763145932836) (lf 15101321377) (lf 15101321377)) (node (lf 141304224768237) (lf 8560289158177139441734) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13355901063) (lf 3326223) (lf 13355901063) (lf 13355901063)) (node (lf 97318390243469) (lf 864785695783780396) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465167) (lf 9371954901322555981888) (lf 5436465167) (lf 5436465167)) (node (lf 57731273498665) (lf 8707745985290935238668) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14429642899) (lf 3227973) (lf 14429642899) (lf 14429642899)) (node (lf 93091568007182266614972436) (lf 1135006071473012788) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430036119) (lf 15973376110) (lf 14430036119) (lf 14430036119)) (node (lf 140203773485287) (lf 7231916391796985692180) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 122606218076303) (lf 3260781) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362559533) (lf 1035944471856726100) (lf 4362559533) (lf 4362559533)) (node (lf 16980386013) (lf 90169483231246) (lf 16980386013) (lf 16980386013)) (node (lf 9298276040562678857908) (lf 8191237164420267802660) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1368103) (lf 756691608145297438) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 9371720700947792756776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8634112179769926238370) (lf 130853695766576) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023595583) (lf 1153051255569743952) (lf 70927023595583) (lf 70927023595583))))) (node (node (node (node (lf 286727) (lf 70926889590881) (lf 286727) (lf 286727)) (node (lf 89464347826477860678582308) (lf 1026907585788018718) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729259987013) (lf 9297969755648862617644) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474425541) (lf 15838576720) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 7600842271574514024582) (lf 3359007) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403519221927) (lf 1144021519279570988) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 9395658764) (lf 6107619411) (lf 6107619411)) (node (lf 136904835899561) (lf 6493947546356924235790) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1269787) (lf 3293521) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 1135009370007896122) (lf 2023609) (lf 2023609)) (node (lf 15101141145) (lf 135800424103968) (lf 15101141145) (lf 15101141145)) (node (lf 140753462165680) (lf 7231862351899992031258) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 10805829785) (lf 3449251) (lf 10805829785) (lf 10805829785)) (node (lf 4228243487) (lf 1026943869671735392) (lf 4228243487) (lf 4228243487)) (node (lf 122610245099679) (lf 127553281785876) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249018089) (lf 1062946276331094064) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1335435) (lf 17249050873) (lf 1335435) (lf 1335435)) (node (lf 1044936280432255140) (lf 837761898996252712) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 876635) (lf 9372062976718496792620) (lf 876635) (lf 876635)) (node (lf 9003074085041039229092) (lf 140753327095916) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14161191059) (lf 3260715) (lf 14161191059) (lf 14161191059)) (node (lf 4362477615) (lf 1026927929101942830) (lf 4362477615) (lf 4362477615)) (node (lf 12544308434414017740820) (lf 10738393120) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1126030764565946594) (lf 7305793436785970806798) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14832328853) (lf 3244381) (lf 14832328853) (lf 14832328853)) (node (lf 4362543129) (lf 1116998270033264704) (lf 4362543129) (lf 4362543129)) (node (lf 6107586587) (lf 108863664291910) (lf 6107586587) (lf 6107586587)) (node (lf 2056419) (lf 7231862355198526914592) (lf 2056419) (lf 2056419))) (node (node (lf 15235063971) (lf 878294296514854936) (lf 15235063971) (lf 15235063971)) (node (lf 8657575969) (lf 1144039659006836836) (lf 8657575969) (lf 8657575969)) (node (lf 53332555735073) (lf 90170691190816) (lf 53332555735073) (lf 53332555735073)) (node (lf 17114816731) (lf 9445777908613570691140) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 892973) (lf 1116985075893731368) (lf 892973) (lf 892973)) (node (lf 8634058124478226382986) (lf 9298185932829023305780) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 128108608413863) (lf 7231862344203410636812) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117110136283269) (lf 3178813) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 954862086377865268) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1466448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104127393965) (lf 1152999578523009038) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 52228882915343) (lf 3391845) (lf 52228882915343) (lf 52228882915343)) (node (lf 1531963) (lf 1117002668079775816) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 107761535320076) (lf 68725718605909) (lf 68725718605909)) (node (lf 7852564533) (lf 1044923081460154400) (lf 7852564533) (lf 7852564533))) (node (node (lf 95119098552453) (lf 1008889888743620632) (lf 95119098552453) (lf 95119098552453)) (node (lf 811075) (lf 9298023787849274884120) (lf 811075) (lf 811075)) (node (lf 141302345474209) (lf 122056797306916) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224719069) (lf 9445777909713082318918) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1171595) (lf 3227925) (lf 1171595) (lf 1171595)) (node (lf 96768634421388) (lf 954857688331354156) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449862223) (lf 9150593976835685220424) (lf 7449862223) (lf 7449862223)) (node (lf 66527500738633) (lf 8191246158425383026700) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1253401) (lf 3162439) (lf 1253401) (lf 1253401)) (node (lf 828761849185206420) (lf 1144021519816441908) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430150857) (lf 1112485874379390988) (lf 14430150857) (lf 14430150857)) (node (lf 140203773255855) (lf 8117450179329202356244) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8191075032088930599054) (lf 3211631) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8389091373) (lf 1135023663659057236) (lf 8389091373) (lf 8389091373)) (node (lf 69825498701915) (lf 9530114062) (lf 69825498701915) (lf 69825498701915)) (node (lf 974935) (lf 999889283538616356) (lf 974935) (lf 974935))) (node (node (lf 6912598055) (lf 783713205909569566) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 8412616109902717845544) (lf 1630279) (lf 1630279)) (node (lf 59930162520133) (lf 120959433146436) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358985951) (lf 9445795936206219739228) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 548899) (lf 14167680482238421467232) (lf 548899) (lf 548899)) (node (lf 10920940896786848227364) (lf 1116979578335592478) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1477237857751474246) (lf 9297996777246626889772) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 125909316706469) (lf 127558113624156) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288604687) (lf 3227941) (lf 3288604687) (lf 3288604687)) (node (lf 131404458745999) (lf 878304193596047406) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 9529876494) (lf 14430134419) (lf 14430134419)) (node (lf 9150634525732254580904) (lf 8560009904213916385294) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1270064576834289691) (lf 3490133) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564839) (lf 900825487919087680) (lf 1564839) (lf 1564839)) (node (lf 1008923978503880856) (lf 1112496871106445348) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 958515) (lf 882790194729222170) (lf 958515) (lf 958515))) (node (node (lf 123705863954585) (lf 3187075) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575599) (lf 1117015862219309152) (lf 12953575599) (lf 12953575599)) (node (lf 8265145767599913156766) (lf 87971265249306) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2056315) (lf 891820483728162884) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597603) (lf 17249018081) (lf 1597603) (lf 1597603)) (node (lf 1342130966160048162) (lf 900812293779554344) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794253) (lf 7084387492795500675124) (lf 1794253) (lf 1794253)) (node (lf 9003074085041038983332) (lf 639588118269378572) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46732801155093) (lf 3211569) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362477609) (lf 1116999921649516590) (lf 4362477609) (lf 4362477609)) (node (lf 14295916693) (lf 11006828580) (lf 14295916693) (lf 14295916693)) (node (lf 1639370194860933164) (lf 8707745986390446866446) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14832377997) (lf 3162463) (lf 14832377997) (lf 14832377997)) (node (lf 8120639513) (lf 1144019867797536832) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 1062958375723958342) (lf 14832853203) (lf 14832853203)) (node (lf 1859763) (lf 8117360113933724549152) (lf 1859763) (lf 1859763))) (node (node (lf 55528357437477) (lf 878297595049787416) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115288670369) (lf 1135033559263707238) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600452128) (lf 10738073632) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9372081034554964132026) (lf 1062958370958999622) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1543626759) (lf 3178765) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416805) (lf 1144006673658003496) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611405) (lf 9150593969139103825978) (lf 15906611405) (lf 15906611405)) (node (lf 9076870068535266394310) (lf 7231916387398939181068) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1677910023) (lf 3326269) (lf 1677910023) (lf 1677910023)) (node (lf 1482931) (lf 1008905281906409524) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248672326) (lf 14765416540) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13503584176538450182222) (lf 6493947549655459119124) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 122606352326811) (lf 3408231) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341787) (lf 1144024265844047944) (lf 4228341787) (lf 4228341787)) (node (lf 1567320846489067610) (lf 122055186694156) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16712114389) (lf 7231916400593078714404) (lf 16712114389) (lf 16712114389))) (node (node (lf 99517413499013) (lf 1035911486507892760) (lf 99517413499013) (lf 99517413499013)) (node (lf 1859779) (lf 7084387480700872769566) (lf 1859779) (lf 1859779)) (node (lf 6913040483) (lf 140748495257636) (lf 6913040483) (lf 6913040483)) (node (lf 1153060609606975724) (lf 1044956066809086032) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 11610988677) (lf 3375385) (lf 11610988677) (lf 11610988677)) (node (lf 129753983254668) (lf 1008900883859898412) (lf 129753983254668) (lf 129753983254668)) (node (lf 16040714439) (lf 9150611991234194735176) (lf 16040714439) (lf 16040714439)) (node (lf 13282196222757368004680) (lf 9445624755439914237964) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1261025489527685140) (lf 3457353) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1098977826827436180) (lf 900827140340645946) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711950551) (lf 806229005224329230) (lf 16711950551) (lf 16711950551)) (node (lf 16040960177) (lf 990873288056635412) (lf 16040960177) (lf 16040960177))) (node (node (lf 8191210140077751713934) (lf 3309935) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389042221) (lf 1008923973604081750) (lf 8389042221) (lf 8389042221)) (node (lf 69825364451415) (lf 129751902421006) (lf 69825364451415) (lf 69825364451415)) (node (lf 2023639) (lf 9445777891021384646692) (lf 2023639) (lf 2023639))) (node (node (lf 15503532199) (lf 837756401438113822) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768226848834) (lf 8412724196293774934056) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 64328477483045) (lf 130855037943876) (lf 64328477483045) (lf 64328477483045)) (lf 9445881521099734106334)))) (node (node (node (node (lf 1204357) (lf 17249067261) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 1144001176099864606) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638012103) (lf 9298023798844391161900) (lf 15638012103) (lf 15638012103)) (node (lf 134705812644037) (lf 127558247841886) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5436088333) (lf 3408169) (lf 5436088333) (lf 5436088333)) (node (lf 1071961176731410574) (lf 900827139535339566) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 51132995625029) (lf 9932529684) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449960547) (lf 8560027918612425900046) (lf 7449960547) (lf 7449960547))) (node (node (lf 12550660251) (lf 3424599) (lf 12550660251) (lf 12550660251)) (node (lf 2023591) (lf 963875882702389312) (lf 2023591) (lf 2023591)) (node (lf 1117015867118911640) (lf 1153019921904435236) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2023669) (lf 990876586591518746) (lf 2023669) (lf 2023669))) (node (node (lf 15101075617) (lf 3383707) (lf 15101075617) (lf 15101075617)) (node (lf 12819325087) (lf 1144037459983581280) (lf 12819325087) (lf 12819325087)) (node (lf 9371950412022486253726) (lf 108861986488346) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8523833435) (lf 999906875724660804) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 2483134469) (lf 2483134469)) (node (lf 3288703013) (lf 963862688562855976) (lf 3288703013) (lf 3288703013)) (node (lf 1794255) (lf 9297996781644673400884) (lf 1794255) (lf 1794255)) (node (lf 61029808365639) (lf 8781289767206029213708) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10182981059645083369476) (lf 3506485) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106114751783081) (lf 1144021519413788718) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443482325) (lf 11812134960) (lf 16443482325) (lf 16443482325)) (node (lf 16980484331) (lf 8191246159524894654478) (lf 16980484331) (lf 16980484331))) (node (node (lf 120957017735316) (lf 3318163) (lf 120957017735316) (lf 120957017735316)) (node (lf 16711622837) (lf 963880280748900424) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 129754385449040) (lf 16846151899) (lf 16846151899)) (node (lf 8389599349) (lf 882793493264105504) (lf 8389599349) (lf 8389599349))) (node (node (lf 88253503491431971867082756) (lf 878304192119652376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231119024) (lf 1135043454868357240) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321437) (lf 129753110380576) (lf 15101321437) (lf 15101321437)) (node (lf 8658067565) (lf 8560280150977884684358) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 4765048839) (lf 3293453) (lf 4765048839) (lf 4765048839)) (node (lf 3020201997) (lf 810742500255236140) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 9298059838636526469184) (lf 1695823) (lf 1695823)) (node (lf 9076870067985174806694) (lf 7305793435686459179020) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10671562903) (lf 3522881) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 1035926879670681652) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 15570722920) (lf 14967038163) (lf 14967038163)) (node (lf 17114718439) (lf 7231862348601457147924) (lf 17114718439) (lf 17114718439))) (node (node (lf 122606352326799) (lf 3309929) (lf 122606352326799) (lf 122606352326799)) (node (lf 1126004372998078618) (lf 1008922874092453972) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853205) (lf 140746884644876) (lf 14832853205) (lf 14832853205)) (node (lf 16980549813) (lf 8560081973902582349860) (lf 16980549813) (lf 16980549813))) (node (node (lf 8412490009117514285188) (lf 1134990678310223896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 6862963506918730334248) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772459235) (lf 120958090969136) (lf 15772459235) (lf 15772459235)) (node (lf 1153060609204256988) (lf 1062971565098647632) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 5301854223) (lf 3490073) (lf 5301854223) (lf 5301854223)) (node (lf 7449485359) (lf 1026927928967725100) (lf 7449485359) (lf 7449485359)) (node (lf 16040714383) (lf 9371981927318366765128) (lf 16040714383) (lf 16040714383)) (node (lf 136904835916005) (lf 1062926485121794060) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1261038684137005076) (lf 3244363) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 516135) (lf 963877535123947578) (lf 516135) (lf 516135)) (node (lf 16711868569) (lf 891811142442729492) (lf 16711868569) (lf 16711868569)) (node (lf 17248919785) (lf 8191345242015231868948) (lf 17248919785) (lf 17248919785))) (node (node (lf 53328528793625) (lf 3391859) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 1035945571368353878) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 87970862596116) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 13872528070710259515496) (lf 8560172052492199690288) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 15503581351) (lf 900806796221415454) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 9371954888128416448552) (lf 127008023060679) (lf 127008023060679)) (node (lf 64328208785445) (lf 122059079008326) (lf 64328208785445) (lf 64328208785445)) (lf 9408965512754617893054))))) (node (node (node (node (node (lf 286725) (lf 70927023808609) (lf 286725) (lf 286725)) (node (lf 57727649128485) (lf 963877533244899358) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486466157489704943750) (lf 6862999537914772619308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076771388835266596) (lf 14764703824) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 927828394254614662) (lf 3277083) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449468943) (lf 1135001673426501676) (lf 7449468943) (lf 7449468943)) (node (lf 1728595) (lf 9372081019704308629600) (lf 1728595) (lf 1728595)) (node (lf 16712016101) (lf 8707908114877520871436) (lf 16712016101) (lf 16712016101))) (node (node (lf 12416393365) (lf 3211601) (lf 12416393365) (lf 12416393365)) (node (lf 1564857) (lf 1035935129162006586) (lf 1564857) (lf 1564857)) (node (lf 14295834777) (lf 87966299349024) (lf 14295834777) (lf 14295834777)) (node (lf 1153052362330144944) (lf 720660608143589402) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 6509830169) (lf 3375481) (lf 6509830169) (lf 6509830169)) (node (lf 4228341807) (lf 1135024766928781398) (lf 4228341807) (lf 4228341807)) (node (lf 140202833862863) (lf 9932767252) (lf 140202833862863) (lf 140202833862863)) (node (lf 17249018101) (lf 990888681219424304) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1335431) (lf 17249067233) (lf 1335431) (lf 1335431)) (node (lf 1044931881915957412) (lf 878297596123529256) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 876623) (lf 9371846803936382615596) (lf 876623) (lf 876623)) (node (lf 130307497435301) (lf 130857453863016) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812111379) (lf 3162411) (lf 1812111379) (lf 1812111379)) (node (lf 3288719405) (lf 1008901983371526190) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262509879364) (lf 16577151002) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846266603) (lf 8191147080333092323342) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805797005) (lf 3539291) (lf 10805797005) (lf 10805797005)) (node (lf 3825639449) (lf 1026927930309902400) (lf 3825639449) (lf 3825639449)) (node (lf 6241869851) (lf 107757508788275) (lf 6241869851) (lf 6241869851)) (node (lf 2056439) (lf 1153006175592775706) (lf 2056439) (lf 2056439))) (node (node (lf 319523) (lf 711652313336627224) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1117018065000661092) (lf 1581121) (lf 1581121)) (node (lf 70925010329681) (lf 129752707727386) (lf 70925010329681) (lf 70925010329681)) (node (lf 16980599003) (lf 8560280149878373056580) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 1026927928699289640) (lf 3020201997) (lf 3020201997)) (node (lf 1925339) (lf 9371846808334429126708) (lf 1925339) (lf 1925339)) (node (lf 131407277777123) (lf 7305631306099873546252) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14295441557) (lf 3473719) (lf 14295441557) (lf 14295441557)) (node (lf 12953460909) (lf 878307492533633076) (lf 12953460909) (lf 12953460909)) (node (lf 134705007206597) (lf 13289021510) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980484269) (lf 1044913185855504398) (lf 16980484269) (lf 16980484269))) (node (node (lf 18144022454287) (lf 3514795) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622825) (lf 1026930679290298440) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 87970325725196) (lf 1810525) (lf 1810525)) (node (lf 8389566549) (lf 8781541979780278698016) (lf 8389566549) (lf 8389566549))) (node (node (lf 125905424130211) (lf 954870333587488792) (lf 125905424130211) (lf 125905424130211)) (node (lf 1597507) (lf 1144052856904466556) (lf 1597507) (lf 1597507)) (node (lf 141302345490593) (lf 108862657576996) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224768221) (lf 8707863110767084290118) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 13356032135) (lf 3440913) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 878307491996762156) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 9298185939426093072448) (lf 6375989319) (lf 6375989319)) (node (lf 66527500755017) (lf 8781532961585907662860) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10671546503) (lf 3260741) (lf 10671546503) (lf 10671546503)) (node (lf 101716973625493) (lf 1135006070465912884) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 17181335680) (lf 122609976631495) (lf 122609976631495)) (node (lf 131407411994799) (lf 792714903646765076) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 122606218043535) (lf 3309933) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140539) (lf 1035944475614822484) (lf 8389140539) (lf 8389140539)) (node (lf 16980353237) (lf 96766553096206) (lf 16980353237) (lf 16980353237)) (node (lf 991351) (lf 8560172045895129923620) (lf 991351) (lf 991351))) (node (node (lf 3154452519) (lf 878294296917508126) (lf 3154452519) (lf 3154452519)) (node (lf 8412634141899923931268) (lf 6862972514117985091624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 140749300564016) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634747966) (lf 1153052355081388112) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 548871) (lf 70926889590849) (lf 548871) (lf 548871)) (node (lf 10920940892388331929636) (lf 1026927928028200990) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57729796874311) (lf 7084387488397454164012) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474425509) (lf 15972810832) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 2214715405) (lf 3440927) (lf 2214715405) (lf 2214715405)) (node (lf 105015240155279) (lf 810743599766863918) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 12013633548) (lf 14430150867) (lf 14430150867)) (node (lf 16712016073) (lf 693632413309550606) (lf 16712016073) (lf 16712016073))) (node (node (lf 50031738707987) (lf 3375445) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564851) (lf 1135014320964337722) (lf 1564851) (lf 1564851)) (node (lf 16711950489) (lf 1112511164489383968) (lf 16711950489) (lf 16711950489)) (node (lf 140753327947952) (lf 738675006653104154) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 12953329823) (lf 3473785) (lf 12953329823) (lf 12953329823)) (node (lf 8523341871) (lf 1026943873429831776) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612319) (lf 129752305074196) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249018041) (lf 1071953475720052784) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1597579) (lf 141304224751809) (lf 1597579) (lf 1597579)) (node (lf 3959808045) (lf 878304193193394216) (lf 3959808045) (lf 3959808045)) (node (lf 1486246157188972610) (lf 9372080991117006307372) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8707908163813707907236) (lf 140753461313646) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14161240211) (lf 3309867) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 1035923581135798318) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509764628) (lf 16577200160) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1941613) (lf 882783597659455502) (lf 1941613) (lf 1941613))) (node (node (lf 14832328845) (lf 3277149) (lf 14832328845) (lf 14832328845)) (node (lf 8120705081) (lf 1116999922857476160) (lf 8120705081) (lf 8120705081)) (node (lf 8255135771) (lf 990900781685899334) (lf 8255135771) (lf 8255135771)) (node (lf 2056403) (lf 738678305187987488) (lf 2056403) (lf 2056403))) (node (node (lf 1017911383462019235) (lf 774702708119928856) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268019740704) (lf 1144039662764933220) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010313249) (lf 96767761055776) (lf 70925010313249) (lf 70925010313249)) (node (lf 17114816699) (lf 990900775847329862) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 7315234829) (lf 1116999921246863400) (lf 7315234829) (lf 7315234829)) (node (lf 14832738501) (lf 8265006138411358617658) (lf 14832738501) (lf 14832738501)) (node (lf 131407143526599) (lf 8560027917512914272268) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822230218758660702340) (lf 3244349) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434227) (lf 954870335466537012) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 974928) (lf 1761367) (lf 1761367)) (node (lf 9298226494919463764140) (lf 8560289127390813863950) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86440483642843358226989070) (lf 3457381) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516155) (lf 1117002671837872200) (lf 516155) (lf 516155)) (node (lf 68725987057749) (lf 108861046964236) (lf 68725987057749) (lf 68725987057749)) (node (lf 7852433461) (lf 1062937480238071840) (lf 7852433461) (lf 7852433461))) (node (node (lf 125905692598437) (lf 1008913529116033048) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 8265042148516679974936) (lf 1614019) (lf 1614019)) (node (lf 17248821409) (lf 127554355527716) (lf 17248821409) (lf 17248821409)) (node (lf 141304224653533) (lf 8781713137456840015942) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1269899) (lf 3277077) (lf 1269899) (lf 1269899)) (node (lf 129754184655012) (lf 954870334929666092) (lf 129754184655012) (lf 129754184655012)) (node (lf 6375989263) (lf 9298167929425630068808) (lf 6375989263) (lf 6375989263)) (node (lf 66527500738601) (lf 8560181039900245147660) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 18143619768341) (lf 3211591) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296319140) (lf 864793392365174842) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711868629) (lf 98415686582284) (lf 16711868629) (lf 16711868629)) (node (lf 9372022478413690945710) (lf 8560172037099036901396) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 8191210140627843104918) (lf 3244399) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362510381) (lf 1135023667417153620) (lf 4362510381) (lf 4362510381)) (node (lf 69825498701911) (lf 120955809267726) (lf 69825498701911) (lf 69825498701911)) (node (lf 2040055) (lf 1062939679261327396) (lf 2040055) (lf 2040055))) (node (node (lf 11342766243) (lf 878297595452440606) (lf 11342766243) (lf 11342766243)) (node (lf 56630151028807) (lf 8486403086197690269736) (lf 56630151028807) (lf 56630151028807)) (node (lf 55531981545509) (lf 122058944790596) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304358887647) (lf 9445795942803289505896) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 9518817198302440767492) (lf 14167680482238421270592) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 97318121824421) (lf 1116999920575774750) (lf 97318121824421) (lf 97318121824421)) (node (lf 1477237857751474244) (lf 7379562415175108132908) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 134706081112293) (lf 129757136912476) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 5436088335) (lf 3309861) (lf 5436088335) (lf 5436088335)) (node (lf 855780697969049742) (lf 864786795295408174) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698569875) (lf 12013649934) (lf 14698569875) (lf 14698569875)) (node (lf 1925227) (lf 6493992582353198022670) (lf 1925227) (lf 1925227))) (node (node (lf 1270064576834265106) (lf 3539285) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1564823) (lf 900827140743299136) (lf 1564823) (lf 1564823)) (node (lf 1117015867253227672) (lf 891811143516471332) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 811091) (lf 8560172040397571784730) (lf 811091) (lf 811091))) (node (node (lf 123708011454623) (lf 3219847) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 1117015865977405536) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161194654) (lf 90170288537626) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8523849851) (lf 8560181070686570725444) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 7158066364012550996100) (lf 17249018049) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966965370924) (lf 900827139132686376) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925325) (lf 7822257255745224917044) (lf 1925325) (lf 1925325)) (node (lf 1892455) (lf 8117206980551277395980) (lf 1892455) (lf 1892455))) (node (node (lf 10182836929063844724740) (lf 3375413) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11215908654132681343016) (lf 1135002772938129454) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510330785989) (lf 16577232932) (lf 121510330785989) (lf 121510330785989)) (node (lf 1639378441399517228) (lf 8781532962685419290638) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14832279693) (lf 3211615) (lf 14832279693) (lf 14832279693)) (node (lf 12953526453) (lf 1144021520621748288) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 1112518863621029958) (lf 16846135515) (lf 16846135515)) (node (lf 1728691) (lf 8560081971703559094304) (lf 1728691) (lf 1728691))) (node (node (lf 29139809902597) (lf 810731505138958360) (lf 29139809902597) (lf 29139809902597)) (node (lf 141300197695649) (lf 1135033563021803622) (lf 141300197695649) (lf 141300197695649)) (node (lf 12987084341976450695200) (lf 120957017227296) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2072701) (lf 1071965570347958342) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3195149) (lf 2617368583) (lf 2617368583)) (node (lf 3288702989) (lf 1144021519011135528) (lf 3288702989) (lf 3288702989)) (node (lf 14832738445) (lf 9298167921729048674362) (lf 14832738445) (lf 14832738445)) (node (lf 9076870068535266394278) (lf 7305703363693911605260) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5838675991) (lf 3350935) (lf 5838675991) (lf 5838675991)) (node (lf 1532083) (lf 1008913530995081268) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248672278) (lf 14764925020) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13503516619794991923246) (lf 693635711844433940) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88521357582479) (lf 3457383) (lf 88521357582479) (lf 88521357582479)) (node (lf 8254873627) (lf 1144024269602144328) (lf 8254873627) (lf 8254873627)) (node (lf 1567320846287716436) (lf 127552744914956) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16712114357) (lf 7305703376888051138596) (lf 16712114357) (lf 16712114357))) (node (node (lf 125906229502117) (lf 1035935126880305176) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 9298023791147809767454) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 107763951239216) (lf 7181492323) (lf 7181492323)) (node (lf 1153060609606975708) (lf 1062970465587003472) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 918828891447050372) (lf 3408153) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062946280693858444) (lf 1008900880973979692) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893165199) (lf 9371972920119112007752) (lf 13893165199) (lf 13893165199)) (node (lf 13282128667113555558440) (lf 990868890010124300) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10330428900450345598996) (lf 3490121) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 466983) (lf 954865384912748602) (lf 466983) (lf 466983)) (node (lf 15101255833) (lf 720654009127665678) (lf 15101255833) (lf 15101255833)) (node (lf 17248936169) (lf 999880487445594132) (lf 17248936169) (lf 17248936169))) (node (node (lf 1318945) (lf 3342703) (lf 1318945) (lf 1318945)) (node (lf 1423172670513905708) (lf 1008923977362178134) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 69825364418591) (lf 130851414065166) (lf 69825364418591) (lf 69825364418591)) (node (lf 2039929) (lf 9445795905419894161444) (lf 2039929) (lf 2039929))) (node (node (lf 11745419427) (lf 878304192522305566) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 8486511172588747358248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 140750642741316) (lf 57731139018789) (lf 57731139018789)) (lf 9445881521099734106302)))) (node (node (node (node (lf 1335429) (lf 141304359002337) (lf 1335429) (lf 1335429)) (node (lf 128105521160357) (lf 1144021518340046878) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638012101) (lf 9371810775139363586092) (lf 15638012101) (lf 15638012101)) (node (lf 134705812644005) (lf 129757271130206) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5436219405) (lf 3424553) (lf 5436219405) (lf 5436219405)) (node (lf 8781505959783715618958) (lf 954858787842981934) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 12013699092) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255299691) (lf 8707601871202370748430) (lf 8255299691) (lf 8255299691))) (node (node (lf 14698143899) (lf 3473751) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361316282518) (lf 963877535526600768) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 135801497845808) (lf 1794139) (lf 1794139)) (node (lf 2056437) (lf 999883785980477466) (lf 2056437) (lf 2056437))) (node (node (lf 123708011454617) (lf 3441023) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 1144037463741677664) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 10335420442) (lf 1843297) (lf 1843297)) (node (lf 8523833403) (lf 1044942872669454404) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 4630618117) (lf 4630618117)) (node (lf 401453) (lf 963877533915988008) (lf 401453) (lf 401453)) (node (lf 1925327) (lf 8265006135112823734324) (lf 1925327) (lf 1925327)) (node (lf 108203214782563847118798918) (lf 693631313797922828) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10182981059645284720644) (lf 3522869) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11879702697) (lf 837768496066019380) (lf 11879702697) (lf 11879702697)) (node (lf 14832803989) (lf 16577331248) (lf 14832803989) (lf 14832803989)) (node (lf 16980484325) (lf 8707754993589701623822) (lf 16980484325) (lf 16980484325))) (node (node (lf 120957017735308) (lf 3342687) (lf 120957017735308) (lf 120957017735308)) (node (lf 12953526441) (lf 963880284506996808) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 135805524607056) (lf 14967070875) (lf 14967070875)) (node (lf 8121131109) (lf 8560172043696106668064) (lf 8121131109) (lf 8121131109))) (node (node (lf 88255274378863047984037892) (lf 864774700667502616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119008) (lf 1135043458626453624) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345490653) (lf 130852622024736) (lf 141302345490653) (lf 141302345490653)) (node (lf 8658067549) (lf 8707854103567829532742) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 10134610055) (lf 3326221) (lf 10134610055) (lf 10134610055)) (node (lf 7315234853) (lf 878300894926897196) (lf 7315234853) (lf 7315234853)) (node (lf 5436465223) (lf 9371846814931498893376) (lf 5436465223) (lf 5436465223)) (node (lf 1908841) (lf 882782498147827724) (lf 1908841) (lf 1908841))) (node (node (lf 10268893319) (lf 3547567) (lf 10268893319) (lf 10268893319)) (node (lf 3825639445) (lf 1035935128759353396) (lf 3825639445) (lf 3825639445)) (node (lf 14430134471) (lf 16577790056) (lf 14430134471) (lf 14430134471)) (node (lf 16040911023) (lf 738671708118220820) (lf 16040911023) (lf 16040911023))) (node (node (lf 122608365609119) (lf 3178861) (lf 122608365609119) (lf 122608365609119)) (node (lf 137451504287898) (lf 1008922877850550356) (lf 137451504287898) (lf 137451504287898)) (node (lf 16980353243) (lf 81373390077966) (lf 16980353243) (lf 16980353243)) (node (lf 16443547861) (lf 8707655926492527198244) (lf 16443547861) (lf 16443547861))) (node (node (lf 8412526037914533249156) (lf 1135014318682636312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940565910645915652) (lf 7379472340983537303592) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772475619) (lf 122057602613296) (lf 15772475619) (lf 15772475619)) (node (lf 2089087) (lf 1071978764487606352) (lf 2089087) (lf 2089087)))) (node (node (node (lf 5301985295) (lf 3522841) (lf 5301985295) (lf 5301985295)) (node (lf 61026184060967) (lf 1035922481624170540) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412361) (lf 9372062992111659581512) (lf 53331750412361) (lf 53331750412361)) (node (lf 128108608659657) (lf 1071933684510752780) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10268893333) (lf 3260747) (lf 10268893333) (lf 10268893333)) (node (lf 516119) (lf 1008908580441292858) (lf 516119) (lf 516119)) (node (lf 15101239497) (lf 891811142845382682) (lf 15101239497) (lf 15101239497)) (node (lf 15906709681) (lf 8560280123490093989908) (lf 15906709681) (lf 15906709681))) (node (node (lf 4362346527) (lf 3424627) (lf 4362346527) (lf 4362346527)) (node (lf 4362592315) (lf 1035945575126450262) (lf 4362592315) (lf 4362592315)) (node (lf 105785658228184424395685918) (lf 90169885884436) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 113643749955258445950943288) (lf 8781532981377116962864) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15503515783) (lf 900827138461597726) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489772093634) (lf 8486529186987256873000) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 107598678076773038304280644) (lf 127556637229126) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 2105473))))) (node (node (node (node (node (lf 548869) (lf 70927023808577) (lf 548869) (lf 548869)) (node (lf 57728185999397) (lf 1008893187278503966) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 7084360466799689891884) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304034852) (lf 14898937936) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 927837190347636870) (lf 3293467) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 91277957943850287122137102) (lf 1135014320024813612) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 9150621013826612281444) (lf 5839167571) (lf 5839167571)) (node (lf 15638241481) (lf 8781695091172493295628) (lf 15638241481) (lf 15638241481))) (node (node (lf 12416458905) (lf 3244369) (lf 12416458905) (lf 12416458905)) (node (lf 1515687) (lf 1116994971498381370) (lf 1515687) (lf 1515687)) (node (lf 16711852185) (lf 98417028759584) (lf 16711852185) (lf 16711852185)) (node (lf 130857723297968) (lf 8191075029336124031002) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 53330676293657) (lf 3408249) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341791) (lf 1144031962425442390) (lf 4228341791) (lf 4228341791)) (node (lf 140202833862815) (lf 120956211920916) (lf 140202833862815) (lf 140202833862815)) (node (lf 16712114409) (lf 999895880608383024) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1597575) (lf 17249067201) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468516) (lf 810740301231980584) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 745539) (lf 9298185928430976794668) (lf 745539) (lf 745539)) (node (lf 134705543946405) (lf 140753058660456) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10134659219) (lf 3195179) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 1008913530592428078) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544200348022960848916) (lf 10737836064) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16040943843) (lf 8560081961807954444302) (lf 16040943843) (lf 16040943843))) (node (node (lf 14832378011) (lf 3178845) (lf 14832378011) (lf 14832378011)) (node (lf 8120639541) (lf 1035933476740448320) (lf 8120639541) (lf 8120639541)) (node (lf 8255168603) (lf 107760126132292) (lf 8255168603) (lf 8255168603)) (node (lf 2023651) (lf 9445777885523826507802) (lf 2023651) (lf 2023651))) (node (node (lf 811043) (lf 878288798956634136) (lf 811043) (lf 811043)) (node (lf 4362477601) (lf 1135032459752079460) (lf 4362477601) (lf 4362477601)) (node (lf 53332689952801) (lf 130852219371546) (lf 53332689952801) (lf 53332689952801)) (node (lf 16980598971) (lf 8560289157077627813956) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 7315234853) (lf 1035920282600914984) (lf 7315234853) (lf 7315234853)) (node (lf 1794187) (lf 9298167918430513791028) (lf 1794187) (lf 1794187)) (node (lf 128108608643271) (lf 720652911562194956) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117110136316053) (lf 3506487) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460905) (lf 900818890849321012) (lf 12953460905) (lf 12953460905)) (node (lf 121510330671253) (lf 16577511494) (lf 121510330671253) (lf 121510330671253)) (node (lf 15906480301) (lf 1062927584633421838) (lf 15906480301) (lf 15906480301))) (node (node (lf 52229017165851) (lf 3162467) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622809) (lf 1035937874786959432) (lf 16711622809) (lf 16711622809)) (node (lf 53332555817045) (lf 90169349013516) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389566517) (lf 990879885126402080) (lf 8389566517) (lf 8389566517))) (node (node (lf 99517413499043) (lf 963853892469833752) (lf 99517413499043) (lf 99517413499043)) (node (lf 565315) (lf 9297870665461944008728) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 11006509092) (lf 17248821469) (lf 17248821469)) (node (lf 139105067180253) (lf 8781650087062056714310) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 891803995751956615) (lf 3178773) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 130304007577741) (lf 900814492802809900) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 9371900862525073948744) (lf 7449731143) (lf 7449731143)) (node (lf 66527500754985) (lf 891789697402585100) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429708439) (lf 3293509) (lf 14429708439) (lf 14429708439)) (node (lf 134702591025317) (lf 1135014320561684532) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 1112477078286237708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140203773485231) (lf 8781442893991406600212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122608365592719) (lf 3342701) (lf 122608365592719) (lf 122608365592719)) (node (lf 3959857197) (lf 1117009265149542484) (lf 3959857197) (lf 3959857197)) (node (lf 9298167940976811344076) (lf 107761669537806) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1040503) (lf 8781532974780047196196) (lf 1040503) (lf 1040503))) (node (node (lf 2751782919) (lf 774706006654812190) (lf 2751782919) (lf 2751782919)) (node (lf 8412670170696942895236) (lf 7379535391378320605224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139264581) (lf 108864805060676) (lf 57731139264581) (lf 57731139264581)) (node (lf 115457138711704186634616894) (lf 8781650099156684619868) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 286739) (lf 70926889394241) (lf 286739) (lf 286739)) (node (lf 10920940896786378440740) (lf 1035914785042776094) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874309) (lf 7379535393577343860780) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307497681093) (lf 17180917840) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 3288457229) (lf 3178789) (lf 3288457229) (lf 3288457229)) (node (lf 131403519221903) (lf 878300895061114926) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698586323) (lf 9396215820) (lf 14698586323) (lf 14698586323)) (node (lf 16712016041) (lf 720654011073822734) (lf 16712016041) (lf 16712016041))) (node (node (lf 1270046982769172498) (lf 3391829) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1466535) (lf 1144016569262653498) (lf 1466535) (lf 1466535)) (node (lf 16711753881) (lf 1071944679626792992) (lf 16711753881) (lf 16711753881)) (node (lf 958563) (lf 792718202181648410) (lf 958563) (lf 958563))) (node (node (lf 15100813471) (lf 3506553) (lf 15100813471) (lf 15100813471)) (node (lf 8523341855) (lf 1035951068926492768) (lf 8523341855) (lf 8523341855)) (node (lf 140202699579551) (lf 130851816718356) (lf 140202699579551) (lf 140202699579551)) (node (lf 16712016057) (lf 8707854091473201627184) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1335443) (lf 17249050849) (lf 1335443) (lf 1335443)) (node (lf 7181033507) (lf 864783496760524840) (lf 7181033507) (lf 7181033507)) (node (lf 1695949) (lf 8412616113201252728878) (lf 1695949) (lf 1695949)) (node (lf 9003056068993060733092) (lf 7231763265011608305676) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7748434236364146507923) (lf 3326251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703017) (lf 1035935128356700206) (lf 3288703017) (lf 3288703017)) (node (lf 14832804051) (lf 11006271524) (lf 14832804051) (lf 14832804051)) (node (lf 68726792429613) (lf 8117450176030667472910) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10805747853) (lf 3293533) (lf 10805747853) (lf 10805747853)) (node (lf 3825541145) (lf 1135012668542779456) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357961242) (lf 1112510067527876678) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056371) (lf 7231916398394055458848) (lf 2056371) (lf 2056371))) (node (node (lf 1351717) (lf 878296495538143256) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 1117019160754192486) (lf 106115691323553) (lf 106115691323553)) (node (lf 70925010214945) (lf 107762877497376) (lf 70925010214945) (lf 70925010214945)) (node (lf 16846250171) (lf 999907975236288582) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 3288703013) (lf 1134999474403246120) (lf 3288703013) (lf 3288703013)) (node (lf 15906480325) (lf 9298023806540972556346) (lf 15906480325) (lf 15906480325)) (node (lf 131407143526567) (lf 8707601870102859120652) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1237015) (lf 3277117) (lf 1237015) (lf 1237015)) (node (lf 483379) (lf 963869285632622644) (lf 483379) (lf 483379)) (node (lf 52232641470535) (lf 2023504) (lf 52232641470535) (lf 52232641470535)) (node (lf 1957999) (lf 8781650056275731136526) (lf 1957999) (lf 1957999))) (node (node (lf 86441664369572614550765582) (lf 3539301) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 483355) (lf 1135017066589290568) (lf 483355) (lf 483355)) (node (lf 12839492374438441861204) (lf 9395896332) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980582645) (lf 1071944679627030560) (lf 16980582645) (lf 16980582645))) (node (node (lf 125906229469349) (lf 1026904287253135384) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 9371846792941266337816) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 129753378816036) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104664527069) (lf 9445795924111591833670) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1155085) (lf 3293461) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 963864887586111532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731087) (lf 9371954905720602493000) (lf 7449731087) (lf 7449731087)) (node (lf 57731139051561) (lf 8707754992490189996044) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 31338296188949) (lf 3227975) (lf 31338296188949) (lf 31338296188949)) (node (lf 1098979476296319124) (lf 878307492936286266) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430150809) (lf 135799081926668) (lf 14430150809) (lf 14430150809)) (node (lf 16040960233) (lf 8707745989688981749780) (lf 16040960233) (lf 16040960233))) (node (node (lf 8191210140627843104910) (lf 3260783) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389140533) (lf 1144030862913814612) (lf 8389140533) (lf 8389140533)) (node (lf 53332690001951) (lf 122055320911886) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089207) (lf 8560280132286187012132) (lf 2089207) (lf 2089207))) (node (node (lf 11745435815) (lf 810734803673841694) (lf 11745435815) (lf 11745435815)) (node (lf 56630687899719) (lf 9150485872852442087464) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930430971973) (lf 127556503011396) (lf 59930430971973) (lf 59930430971973)) (node (lf 140204578824415) (lf 9445804950002544263272) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1106053) (lf 14167680482238152835136) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 1134993976845107230) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512069) (lf 8486367059599694495788) (lf 13490512069) (lf 13490512069)) (node (lf 130307766132933) (lf 130856648556636) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5436219407) (lf 3326245) (lf 5436219407) (lf 5436219407)) (node (lf 1071961176731410598) (lf 878307492130979886) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8043744303020015894674) (lf 9530433550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449976939) (lf 7231862345302922264590) (lf 7449976939) (lf 7449976939))) (node (node (lf 10404369013426501148690) (lf 3359063) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 2023615) (lf 954868683447631936) (lf 2023615) (lf 2023615)) (node (lf 1117010369560772760) (lf 98417297195044) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 811059) (lf 891797393983979546) (lf 811059) (lf 811059))) (node (node (lf 12953329817) (lf 3416479) (lf 12953329817) (lf 12953329817)) (node (lf 17114341567) (lf 1135030260728823904) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161129118) (lf 96767358402586) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8389615707) (lf 8781541999571487998020) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1089541) (lf 17248821441) (lf 1089541) (lf 1089541)) (node (lf 1342130966965354530) (lf 954855489308098600) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1679499) (lf 8264979113515059462196) (lf 1679499) (lf 1679499)) (node (lf 57731273482311) (lf 8190993956846249820172) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10182981044251920580612) (lf 3391797) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106114751783085) (lf 1135014320159031342) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 11811577904) (lf 117112149942421) (lf 117112149942421)) (node (lf 13429788191944845590572) (lf 891790796914212878) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 87971266199692) (lf 3277151) (lf 87971266199692) (lf 87971266199692)) (node (lf 12416622761) (lf 954873081494143048) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 120958292295760) (lf 14832853147) (lf 14832853147)) (node (lf 9224480056518695862450) (lf 8707655924293503942688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 55528894308389) (lf 878300893584719896) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197630113) (lf 1144040758518464614) (lf 141300197630113) (lf 141300197630113)) (node (lf 12987084341976450596896) (lf 122056528871456) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70926889607261) (lf 1153030364848586822) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 4764852231) (lf 3244301) (lf 4764852231) (lf 4764852231)) (node (lf 7315267629) (lf 783720902490964012) (lf 7315267629) (lf 7315267629)) (node (lf 15906480269) (lf 8412616123096857378880) (lf 15906480269) (lf 15906480269)) (node (lf 9076843046387410583718) (lf 792710505600253964) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5838725143) (lf 3375425) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 1026919680415924276) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 16577691740) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13503584176538449985582) (lf 720657309608706068) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 122606352326807) (lf 3539303) (lf 122606352326807) (lf 122606352326807)) (node (lf 104466155454618) (lf 963886877818667092) (lf 104466155454618) (lf 104466155454618)) (node (lf 1567320846489067604) (lf 129751768203276) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 16980549861) (lf 792723699739787300) (lf 16980549861) (lf 16980549861))) (node (node (lf 6641602578041397330052) (lf 1116976279800709144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 9371846796239801221150) (lf 55531042054213) (lf 55531042054213)) (node (lf 106993846205060452603936802) (lf 108863462883376) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 1153060609606910172) (lf 1071977664975962192) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1171471) (lf 3424537) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 1008913530458210348) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 9150620998433449492552) (lf 16040845519) (lf 16040845519)) (node (lf 13282196222757367775272) (lf 999876089399083020) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1261038683667218452) (lf 3162443) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 466967) (lf 954870335869190202) (lf 466967) (lf 466967)) (node (lf 16711868617) (lf 792711603165724686) (lf 16711868617) (lf 16711868617)) (node (lf 16040927409) (lf 1062930883168305172) (lf 16040927409) (lf 16040927409))) (node (node (lf 2214846489) (lf 3482023) (lf 2214846489) (lf 2214846489)) (node (lf 1423205656265441324) (lf 1026938372113596502) (lf 1423205656265441324) (lf 1423205656265441324)) (node (lf 105785658228184424664186958) (lf 140747018862606) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926621122665) (lf 7305793455477668479024) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 15503515811) (lf 864777999202385950) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 9150593959243499175976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 64328745918533) (lf 13288210502) (lf 64328745918533) (lf 64328745918533)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1597573) (lf 141304359002305) (lf 1597573) (lf 1597573)) (node (lf 128105521225897) (lf 774711504212951080) (lf 128105521225897) (lf 128105521225897)) (node (lf 127556839325892) (lf 8412616112101741101100) (lf 127556839325892) (lf 127556839325892)) (node (lf 128108474179749) (lf 130856782774366) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5436219425) (lf 3457321) (lf 5436219425) (lf 5436219425)) (node (lf 1071961176664227982) (lf 954870335063883822) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 9933086740) (lf 51132995510293) (lf 51132995510293)) (node (lf 909419) (lf 7231916388498450808846) (lf 909419) (lf 909419))) (node (node (lf 120409073901723) (lf 3490135) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 1008911878976176192) (lf 1515577) (lf 1515577)) (node (lf 6376104027) (lf 1062947930162167856) (lf 6376104027) (lf 6376104027)) (node (lf 2007267) (lf 1044919782925271066) (lf 2007267) (lf 2007267))) (node (node (lf 1008911880453079192) (lf 3506559) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819226783) (lf 1035953267949748324) (lf 12819226783) (lf 12819226783)) (node (lf 53332690051153) (lf 120956614574106) (lf 53332690051153) (lf 53332690051153)) (node (lf 8255135803) (lf 1062957271447371844) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 3288702989) (lf 1008898684836642856) (lf 3288702989) (lf 3288702989)) (node (lf 1695883) (lf 8486367063997741006900) (lf 1695883) (lf 1695883)) (node (lf 108203214782563847118798886) (lf 6051252709085342334988) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14295408787) (lf 3359031) (lf 14295408787) (lf 14295408787)) (node (lf 12953460911) (lf 837768491234181172) (lf 12953460911) (lf 12953460911)) (node (lf 16443416773) (lf 13154803780) (lf 16443416773) (lf 16443416773)) (node (lf 15906676941) (lf 9445624756539425865742) (lf 15906676941) (lf 15906676941))) (node (node (lf 120956615032972) (lf 3375457) (lf 120956615032972) (lf 120956615032972)) (node (lf 12953526425) (lf 1008916277022687304) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 78074720927756) (lf 14698569883) (lf 14698569883)) (node (lf 8121131093) (lf 8117459193125526880288) (lf 8121131093) (lf 8121131093))) (node (node (lf 88255274414894044026257412) (lf 878307490654584856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231053472) (lf 1144050654123114616) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025212065) (lf 140748226822176) (lf 123710025212065) (lf 123710025212065)) (node (lf 8389566557) (lf 8781641079862801956934) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 11208351879) (lf 3162383) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 837764098019508268) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376005711) (lf 9150593972437638709312) (lf 6376005711) (lf 6376005711)) (node (lf 66527500755045) (lf 8117450174931155845132) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14429659287) (lf 3178821) (lf 14429659287) (lf 14429659287)) (node (lf 3557072917) (lf 1116991672963498036) (lf 3557072917) (lf 3557072917)) (node (lf 14967038151) (lf 15839158380) (lf 14967038151) (lf 14967038151)) (node (lf 17114718415) (lf 8117306064141126238228) (lf 17114718415) (lf 17114718415))) (node (node (lf 87421577519247) (lf 3195245) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126004372998078618) (lf 1026937272601968724) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218709) (lf 84671925010446) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443547829) (lf 882795692287361060) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412526040113556504708) (lf 1143997877564981272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 8486276985408123666472) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007331) (lf 127555160834096) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726687) (lf 1062977062656868432) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9961593105864873598982) (lf 3162395) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 61026184060943) (lf 1035935128222482476) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223439) (lf 9372081006510169096264) (lf 6510223439) (lf 6510223439)) (node (lf 16712016103) (lf 1152998479011381260) (lf 16712016103) (lf 16712016103))) (node (node (lf 10805780631) (lf 3293515) (lf 10805780631) (lf 10805780631)) (node (lf 319511) (lf 1008913531397734458) (lf 319511) (lf 319511)) (node (lf 16711950549) (lf 1112511164086730778) (lf 16711950549) (lf 16711950549)) (node (lf 17248919729) (lf 8560289130689348747284) (lf 17248919729) (lf 17248919729))) (node (node (lf 6509830175) (lf 3506547) (lf 6509830175) (lf 6509830175)) (node (lf 4362592303) (lf 1117010364661170262) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862875) (lf 96766955749396) (lf 140202833862875) (lf 140202833862875)) (node (lf 13872528070710259515448) (lf 891809488611885104) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8486285992611741450374) (lf 954849991749959710) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 9150611973642008690728) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280612) (lf 129755660517446) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70927023841401))))))
set_option maxRecDepth 524288 in
private def p46409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf545d183d711ea2d9a4d0cbbb0f421fcc3fa83a30b2523d6203843f005a008484a883f09020ffc2748b929137101c21f8437005a008400c889b080219e44d0489b880e10dc016801914f219e45d7889b07c623d484a4f9785aa1dbc3d6873691eb120447a8b9307de13a45bf4a79880e10dc016801913430f9444d4413887e10dc016802100321a1433f868d07ca10042098a33107f425444d840911e9104e010843f20e21a3433f8401086e0064016868507ca0a8432e81e50826425444d88f508ba10245a38b4313821da419782111132227c428884b12a221e47f986d1107e2cfc53c85af09da03e406a8b3a907f167427984831676242406a883f01f226840c1881694f30064010868d0826425421b802d0d0a0f9444d843f0cfe100447a84090f0e01ac2898b3f1f2e169426d8e1f050a35ba47ac06b1ad20a14700489b80d6359c1428df288270794010843f0d1a19fc2008437003200b434283e50dfa1e1c150865d088e00a427d85070a1a125c7cb908314f20ca41088899113622844288847109a245c4a8890f11ea104c84e8b9f16be2ddc5c58769090e0fbc2d284d2a13b42745b18b7b171e1d241eb84870b52129284ec7690ba63fcc32086d107de2dcc5c3880f1706426e3d087d294f301ac5938b23163629e458b5083804210fc2008437003200b41f282c5212a41742408a729f2f00b4224802b0cfe1a142f1868d0dfa1db459f8f9716260b148414f97901e20245a78b530f421fd4186873694f30fbc1eb8f97050a3aaa52dca5b036606c456b4a5b94f206dc52d5099964606cc531509785a60bb2178c2d305e142560358e0d050a35aa849ca4f145e203c51f44159396276c40789bc8827104c20a909307de2e7c1eb8b62a1272ddc1eb8b56a11f37542fc8de0a11709141238e58a10f3d741268e48a0e301ac034908f210e0274838508780d601a46b2907581223522137d0750d9e422c37786dd0dc2111c21f806b00d2421c5df909304de13e4285908f16fe16445c9856d2129424e52589d7065e2ebc3b481e90cba01ac034908f04de1a1c5d18ff312a2214444c9099042241c604b8d3e84df423c5d78a4b087e10dc034802d004200645a584010d2612048498b9307c6187c274826f16fe2a041f782af20e23952843c43f086e00b401080190d0a1a341f28401212e424c843509984220274847508780d21a34342865d21062d4c5a18a33168e270413787670ba607a419781af0c7e421c1075097804210fc2008437003200b41f2844700d601a427d850d0b22424c5a98b3b167e15b484790959aa602446b7509380d601a4837908f20f6024404e84091d3d42461f78de6a11f01ac0348d6b211b353c0478dd8a1171bdc83a50898422421e4a8899b1131421612686990d6941d60358299210e41d4015801905721bf433f867914964214540508780d60a64015801905721bf48418a4b16962a0434390859746076c83e508380560064342868d1686076c5198a6720fb06cc14d507580d60a6421f8021080e100483e9074a103266c48b507f8f421fd283ec06905721bf43428a8120ba187c14d9071048e355a82ec06b00d241bc83d905d049a382a82ec06b00d20244204905ca0f737dc83cc0911ad141d6010843f080e1004150865d086e00b401580190d260f9415c82bf0dfa076c83a907714f941d600c802b03b6101c21b802d07ca41d450f907780d241c483750758ed210dc2038019005a0f9403481e920de41c453c8a630ba60ca4108889910a2254432083ef14de13b42798a6b14e641ce1eb84811bd141c6122829aa0df353c6a584091a990a6e0348d47049a373a14cc29906260a6a836c0b711ca21b64b8886c85d70b4c17547db8fb61c743eb506b85aa1e9c1ae50698eae1f64833c72b0c55419616a8356a0c71d643ec463386fe0eb4180901711ad18b63b881f70bbe19521e1c62d0e3e18ca1dfc3c3060a0efa830c3050626089a82fc75d0c514176759824d1c5d20a641483970fed416e1a18228a0b3137c1ff495b91ce19d4421c84312b5415e034826908ae011c03a505592c2414e4c188e2a0a30cf4114904f86260eea7fec76b09b122c60248ffc850f0a1c18088b11316230a200c3cf08014136034804908a201d2825cbbf172620245955049867a0d0c0cf504784c601d2115c1f30cb1089611283070455411606d80d90b26111c01a504380d6021a820c6650ce2291a81fc1fb207b176432a503b9466199c5a350399326229281bc5ef0d6540d62a9903390b240c64b8892ca05f0f1c2fc83daa05b0f1c2fc804307b522b642188aca0571a84225502980860f1c1ed81bf204f239c44ac93b1129229e4ca88a6a01f403c45350258a7a112a811c69f04f608ca810c043040a17d40de501f8a961ada80ec7191232406e4cb897a91d7264c47550198d321aca80bc99b117d4056452899310a5404e31c8c20903b0e8c3d0881c90bf264c42f5011932621fa807c99510c140364b2893b10b5402e42b88939306224a804c5f10d65250e4a28942a00f121c26a481d8ede161c40e87f6a00b1dc40f9831ca0070e741af5001873a3ffe3d6835a83a311ec04541c5838a074401a4ffd88a20f927fdc38103020eb27fcc76f0dd23fde0fd865a9feb018c2024ff38ba618fa7f8c1c3039600d23bdc7650ef52f26190832b1791) (q (ReplayFast.packedGroup 6 0xcec1a38309060a10dc036806b005a00a400c80cd0a260f8c5218ad316b6272c59f80b301a2362c6c090bf140d290e3b68791068e144c19d834106120c14036806b219a290c56189b510120344574907d13dd290e00c8437005a0f8c014876d0f220cec1a380cd06820c24182806d00d6290c58b89bd162602cc06890d313ed42fe85f81729487006421b802d07c600a43b6879106760d1c0668309060a01b4035880921ae034452189ff20fa2dba86bc809068e0c14181806d13be1e841af8361137143564cd8950948701b403580d10166290c5a98a1b21a705cc6c58d81217f137c85f4a438f421fd43fb858f13f6290c36d8a0ea19b00a400c80cd088e10dc036806b082a159c0689095219602cc8668b2f142e20240b9858f1785432e5b5880f162d4256571880f15852dce26c826f088e10dc3a8874f0ea61d545b98acb159e2b5c57184f709e62b1c56985670cde15347094b7380561d5400c875103ba1d4c3a784d904de111c21b802916e613dc27984fb0ace033484a90cb21a32d7c59b90cf836e19bc6e650cba19606dc4e78ba7016643362a68d86a19743144e789db138215343378f6ea193277c40089da882700ac01087f50fee1b8436d84e108252dce015875500321d440ee87530e9e1c743b684d904de111c21b8b5716ee2e0c0db90c916e6159c40788010a9a2c6c5c38f6f072e198c3fa86db16f543263a88b77036e1d4c5ab802b0eaa00640ee80290a1a03344e390c5816635f2525c4d90682431452584ed168d292e26c90c506820c14181806d14962d5c58b84f316b6203c4048b6b16de1e841af836115e9431619d834706820c7c18283030eda01b44da8ac3159e13cc569880f1012061c5718ae901f21e84439835f0fea214455e86e10db622fc167837d151a2b6c0f290938ed20c02525c34114962d1e58d83612189292e13784d9168e292c86480b30052006419d8347019a1e241a08437005a00ac27b83e321262c4c6c5866f16461764861c62f0c521b040eb5093803200841a384f709e609bc26c8b47149643240598029067603341848307060a1db421f806d00d600b4849872b0cae195482c817321961b6c86150cba13a281a861c80f1012432c3d38bc2968f292c014801906760d1c0668309060a01b40358b4702e6430a849c305060601b41af84f32126432c1b08afca19720241b08b0ea1270c143b69092a1930d1c1a083050eda26f44e989c709e6431e4e584151012277c3d090938db61fd2525c02900320cec1a380cd06820c14181806d14960d8484990c5860a0c0c0368af906be1eb43d38b8710062e0a861c9d3141e42ee059909c968f00a400c833b068e033421b802d2176274c5bd80b309ee137c1f18b472183362c6c090bf8816360a85dc02900320cec1a380cd06820c14181806d14960d8485d909389e6424c4dc84150f4e0d7a849c0b3212542ee18483050606111c21f806d00d62be41af87ad0b22166c2e18168a1270c14181806d09ee13cc5218b3f15e220241af87ad16a5292e1a38341163626f427b80b31626290e3348d8a89b309bc0368a4b0eda42ec51f8a43145e424c404874f14a61e443d08303060a0c7c1a3833b0fee1fd41af89a9144e15a437086db1456061c1668a23148e0df43b481eb09b228ec276858f146e278c05980d101ea42f6180901710e513663b480d50602231c426891f200e136451b83ef0a0628ca521d0bb147e1db4036802b00420d043c8871d0e461ce43a8874f0ea61d545218a4f146e289c40082cd14a60e5c3fb87f506be15a437086db1456291c0ff87990ed2174c18e80cf09c228ec243901da03a401a85dc76d086e00b401480190a1a13fc28489a9146e0f8c51990bb145e0d043c887510eaa290c51380cd07ae02cc6c050bb8eda13cc21f8021005a14241ff8a3314761dac28689a901aa13fc51b84870032060c19580f910e6214448b84d707de291c85c8a23200e15a421b83e300da01ac838883f0de61b6c52988030aea293c4f1874f0fb61e442e4830502dd42e60fd86dd0cb142de43b898b11b142d63a78790a16737a4858cdf708163822857d0450fed42b66de809b1ab142ae1a78d9c8537296c14d50a9865e084407c90a7913e25dc43c50a580520084270815701d1428e5b98b8f07de2cfa822c447087e01b4035802d0056008400c8593208a06440b450a18122358284fc06d00d6275c50981771b6e35840a58d92a13b01b40358d5d1b12052c6bc428b8ede0e843fb87f90e5e0a2c18e5095886e006401683e516b62e2c5698b3f07ae06dc6e1508388123312839c06b00d236cc6b5808d1a9d2aa66ec8dd708123752550c7a10fa9226e074831c882707fc18e426fa0e209bc44d86f708252a66426887a9343371c2048dc2913710fc21b802d0042006455886850cfe1a341f28aa908022ab454c806b00d241bc83d83ef154213b42798a9d20e62a92209d0710cba104c37e889b16961a1c34089a1175d29e65dd906b160d26863b48ba314960794150806d00d626841628b2b065229e44eb81830422226444f88511096254443c8ff301f21b4406780d101aa2efc5098b7f074641f62c7817294f313e428588f493432e8c525802b0032076c83e8a8091eb2e4c223843f1656412c407876f1341226e21f8021080e226c1ea88f50cf2100441f48f59136) (ReplayFast.packedGroup 6 0x1af436281da953b1dac266876100d60e5c54e89d701aa2cfc3fa87ad160e2dac55882bf05312dae167832f066a0b4c0f28385060222fc4288873077a0bbc0ba8b4f816203d259fc519087e00b401086db080a0cd43b082d305de130420f4a9d866a1d841698b3e948713345c9876105a62cac82588f5101e1b6c3708bbb175e2ac43d081e906fe290c54e89d7167f031c1774a9d8dc22ac41bf86db175e07a43d083290ed62e4c03680d5030e03e44398851117e400c18082cf160d290e194876b17260b4c036830506720d7c4eb8b0701aa061c16789cf860222fc428891d90e603e220ac4d904de10fc01680210eda290c26684150f6e2474281875309fe0ffc563879115a60c1c1a089ff15862b6c40486590db62ba248ec26f0f6e1054521876d09b2273c569891d0ea21e441a08ac3212a20244fdcae90d7a426a48ec7b715a62b2c266802d0052111c24b876d089200ac56b89fb0a1e26d406a891d0f220c0c1828341158642544048ae90f421cdc3fa86db0bc524763b5876d0e3a1d3c84a8ae310022ba41cb87f50fee1b3c36d856915b6401c0f486631fe62474525c97712a927ee3db8ad7005a10dc00c83e915a62b2c3b684470a262b1c1a3866f07ae1e443a78ae30ace15347d249cf8f6e2b2c266843f086e00b401080190a120ffc1f18ac713fe2b6c4e088b515ad27063b6875121b20c1c3c848b58cde0f5c6f747b78eda1d5419d8790882b290c266876d09b209bc21f8437005a00ac014802100320b6c4fd87910ea21d4c1f481dd082a143428480cd07fe43443db89cf14962d0a3dbc1b71eca43144e0441580560b6c00c826f0eda27ec3c8875103ba1d4c3a787390e461c7426c8a4300da10543db88b516d620045b7839706be0da457a48b584de1364521876d13f61e4439c87510e9e1d4c01582db003207743db8415086e111c2b3802d07d21c8c38e8323099a00a40108a9d174e20045d583970fea1fdc36d86e1208a07fc06689cf063a22d48528a5b15e30b141e04a9d886e111c2b384cd0eda06dc7b28a9d0a1e2d3c4008b53072e42ba54ec1b706460b6c0148019019a22d44ed90c90a9a0e5c3fa8f6f0cc61b6c4e948b5859a1dac06a80b305c63b7c45a85a110a22a723dbc437088e159c016801907d20c8c16d82cd0ed600a45ad8b8b172e121c0db8f65167e143c06689cb01660b8c76f8ee11db622d43db85e712f11056578841506de2e5a20acaf1005a10dc00c83e90646203c8658ba7036e431c20a850f169e3d9633783d71ec9431e16680d50166061c17190c301e941ee4cb887495e310dc2238567005a00641f482db00522c5c58f8b23165e06dc2a68f6107ae2c4c28780cd082a02cc76f497990a225e438c4a9d922e401a4fdca43099a00b4014844713f6140c24b8509068e1e241a0830309b20c8c3b6826f089210fc015802115e2101483d8a9d082a272c40489df0f421cdc2f18b578d7a1f4a54ec30506060c8c166876b00da03548638b5b153a2d5c865880901f22dbc43987a110a20d7c45f8af506fa0c02863c0d50ed601b4243874d016603dc439887510a2211c48b890f200e12a41b085a120ca2bf283dc76b162e2c7c4de84870e9a02cc06a80f710e621d44288847122e243c80385a109512bc64fd85030a120d1c3c48341060e136416d8a430eda09bc83d8af0a187433443a507b8056006486c85d9082e430a578c4cd0052006416d80cd06120c1401581dd15e2431c83d86db21770c1c18287f50e56195283dc447087e01b4035859102e641ec4048b5b2176281a83dcb6f2176286a578c02900320b6c0668b17137a2c8c505c0b3036e35f24fdc34706820c1c182830305b6290c3b584cd0eda1364137843f005a00ac010801907fe27ec27f907b01aa2bc44ff8a0b164e43640ee90cf1645282e21f8021005a0ffc1848307060a111c036806b21ae16440b98a0b21b22e3c4048bb6a1b3176432b4a0b85b600ac00c81dd141619bc5d588091715282e036806b1ae2368c70d8dcd029606dc50550d7860e0c141818323059a01b48698b8f030e203c07c8bb310e61e84428835f0fea22fc58186e106fa2ab40f28300a1a71b6c32c4af180da2c4c59f880f10122d3c5a987a106be0d84578507b899a10fc010802d07fe26f420a89cb138220244ef87a10fea1b6c4e989ff8cd20fbc6fe49fb9486133421f8021005a0ffc00c83470682136416d876d04de10dc01480cd0a260f8c4fd89bd138227fc83d89a4a19b265c45b507b80da01a483d85c9027d41ee035806920de05f483d9073081a36e24ffc309060a01b403581690b8605ca4fdc019086e00b41f184cd087e00841ff830506460b343b580d513f62c5c54e8b5701f221cc42888bf06020e0c1be838116de2bd44ff858716e71eb43fb4b5786120c14036806b02ea05e40b489fe953b07a40f28b6321722a724fdc4cd087e008401683ff064602cc86089fa968f214445f830093f7035418483050ed601b403580f71aba35e44398851122e401c2b4814b02e627ea521c76d04de10fc21b802d0052008400c8b730f220d1c19d8a4309fe13cc28480cd07c62d5c56789c707fe2cec525c0b32181290e137876d16e61e4419d8341148613dc5a34a4384de1db45b9879114960cec1a084d9148613b45a3cb47159d42fe46c889d93162272521c76d0f22))) (q (ReplayFast.packedGroup 6 0xa6e11c802b0032075c14d90d794560d9c513429b84720a6a865caed06ce2b0a571c16f097a12ec57150c9900a201c58f50038dc20a62571d003219238fc86990cb101620142b28ae2a1a701b4521c2d514852b8e0368ae317860d9c1cb90d1a0ca2c2a4fdc239036227ec52d50cb95fa0d9c5695003a00629cc83e90c98aca0d7a83ec0690056006471f82c520f9431e1088781215f227c4bb898ca007202c1378e3f2005427e03490a51511400e801909e9c7f0b4c19a82ee84df38fc137509f8aca427a852c6c504e1427e034802b00322a1483ec26b04e2411636081dca00715941628a849c7f20144088b3314c62ebe3d086c50fa52a7603482491c7d136657486f30ede0e5c3fa4415a19a261a1afc26f172e203458f426f90162044597416f80da01a426c841506be2b7c137816f153a2ebc25e8136975f01b403480290032033409b4a9d89b210541af8adf04de05bc223843f086e01b40358069005a008454e8baf026e12f42b3850b09ea2d2c1ff907320de2eee04d90a0975f111c21b802d003212e42b3850b07c52e4e1d18168953b105413784d906be2b7c0b7806d20d62c1c1b0836716562a044ebc2c5077d05be03685c9172605bc0cb8b2b101e2eec8358361160d05be2e48b9300da275c0b780b316ce159454e416f8b922e4c036816f153b2eec400880f177e2cac1cb906506d22c1a0b7c9d70b9205d419182cd00da01a42b2906b16ce1454583874d153a284c06880f510ea211c45b82e306ce06bc0db8a8117461b24139416b82d60c540b748f5a08a22da45acdb91ae202346aa426f9ede0d7c20a84d904de10dc0168019116a2e4c80188f509de13e45b38b4b07c62ebc7b28bbb101e065c5954f658eae1af4314872b0fa12ebe56f802b00322e8c0ee81b71ec923d6801841504de13641af88b5172610fc21b802d004200645bf81971656412c47a880f17761b6c37087a1175e101455882a720fa144485287d10eae427a852c437005a006435e909f87d2107a83ec5050eb22d2c3e883ef0cd21bcc7c05003882a13641af88b5172605d4223843f13ae400c28a8b7f20fa063450985930ade38442d48e06a0fb2dfc06a8b931656412c47a880f0db61b845dd8baf15621e843ac81e9054e1f4485486bd0cc62e8a801c41506be22d45c98adf00da01a40148019200641f4595880f17761e8409f87d50986033283ec39720f942561578dc0a0fb2e4c03680690052006409f9065019a2c1c2758b4b090242aa801cb9300da2efc4008bbb20d61f6c5838b3f8d8a0d9c5404a9d831a412c53cc3a3153922d656f806d03362cac1b0836f14f10d7e0368069116a04fc45a841506be0b4c22384370056006478385c90ace1d6c17782f3066a412c3d08b3f0fa53c1e0368069026d22d620a88b516960d7c5b384d90162030c4eb832f200615140988f0709e2158c5bf8bbb090e03543a284a9121e4116423887501ed3c1e223843700da159c3ad906b160e3c1c595904b0f421f4c362836315013c1e5c98447087e01b419a83bd072e0e545df8597142615c40bd834f1e0d400e26c8415116a2d2c1af826f1ede400c822818d20f9424e3ad87d4a0fb2e4c169806d20fa2eec40087bd177e367c800834f160d41f65098b93088e10fc036875b20d61f5458387a1177e165c2b8834f1b4141165c98b2b2096203c5dd875b1541400e0ba80c313ae0cbc0588b6705a610dc036802d003213c40c7819b16fe284c595876b090e035407d887310a2245c80384d70aea0fac5df841f20020fa4583875f06ca2a845dd4f6f80da01a409e48db909e236a67fc0911b0922d620a826f09b20d7c67f89d70672006421b802d080e0f8c5b382d3116a2e8c3af8edf81860bba67fc40700da03ac28b851b1dbe33fc6d18e130f7a0d3c53c4cff81d6101c28b851b003210dc01683e316ce22d45d1875f0cd22ebc2ec862f0c52075435e8a8119fe2eea770c06d00d204fa43bc98b10ed3b7e036806b0b923b7a67fc0eb00da01ac0348cff027a3b7e2dd909f01ce05aa67fc19b06e22caa1afc2d30ec20d7c19a80c905dd290e1c8835686bf105413784d906be13a45bf84fd169610fc010802d07fe14044eb89ff175e1dc43b580d50ec22cac5218bbf10060e0c5dd90b90abe2ac40f282a70faa1dc4197872b0f4e195c5838307059e0c0445f885110e6226407b820916d702c40d782f09487105413784d909d22dfc27e8b4b087e008401683ff13fe2ebc3b88a430db61fd4395865294871dc418990d286bf1d84169841509b22e4c1af8b7f0ee613ac277848d1696275c5218b2b2096203c0c38bbb0f421cdc5b583a107462ac450981e5054e034485486690cde2ebc2ec8ba296d71dcc54e87f514261b6c37080d1175e2ac40f48669054e42a2521c4d9082a0d7c5bf84ef13ae0cbc3b98b930ec20b4c137833514862eec4008bbf072e104c3d68b07153a284c068817b01f221cc42888bf19fe1fe436d86e1175e2ac43b48b6a99ff1eb45838a9d14260e1c167872b0ee6137c27087ef0ca60c745d781e321252a76036806b01ce41f2521c3350ec20b4c01580191dbd0d7e20a8b9305a6111c21f806d099a290c18b87250ede0d7c2c88bbf160e15b41a78cfe948710545c9876105a61364137802b0032290c19a8a9d177e20045dd8edf85da0bbc25e87db167f) (q (ReplayFast.packedGroup 6 0x231c428884d130a247c3c0871109a918de3b7829b02de1d945d383971ffe281c2a285c90b76226c41487f90e5a1cbc3c986cf13ce1b6c4ef89550e7618dc4d489a51362274c4dc833103ca0e1433382cf0f02261442888bf12a20c0432180cf01ae0fac27389c68c6f1d9431b89e313d6283c4f989cb03ca0e1433382cf10a2276c4a880cf0fae190c1f584e68c6f1d94068863714562a4458189cb03ca0e2c333885113b6254438b863e8c6f03441998765059e0e1c4ed8a23148e07ac18088bf1182231c4288847109a26144bd891f0f02410451984fd09e228dc51d84870e3218dc26b49db86661d944e58851117e0c040f481e51559272e19987650052008448689850f0219c4333903b09fa13c45b180e916f6121c254831d01660cd456d49558eca293c4ed8b8321ba2c2c50b8bb306620b3c1c38667060222fc4628851109626144aa89ca974f0a6c0b790d1213e40f452789db165e0ab486f90dd06622e0c3b7876501f242a4439865d0cce19b44288bb3174e22fc36d90c5207e2ad286fc17502f2226c50b50dd80d6078c0f481e517662ad486bc6db07420a7a81ec16f00d6203439d8a2f21ae40f415082a320062a5281ec3310eca1e044c6884b113e1dbc863821303c607a484c8b270cf21b6c81e50d7945e1dbc32e86670cda2c9c59186db207e0b2438550c786621d9486350d182de1d9486590d1101a1cec5178a950662079415490d7218d436e4bb889ea1af1974333866d164e2c8c36d86c10e0543463b28a4f13b62e0c5978ab50662060c07c887310a222fc86250cb80d60ae480150c580da0dfc0f2830105960b3c8008b0aa13f298c4068a849fff0a6c52dc19b1edd226e036806b0b0e05aa209c76f005200843fa87f70826277c2c3889a940f01b416a8ffe8faf03540688a028dd301a4162827100d200ac00c82c50d820774135429b82de01a4015801905361ba45038a7314b61f5c1af8397058a09c413583bb0d822e7e19a81dc8faf29cc3eb8a5ba13a295a503c6e9053605bc405880514b6287c5cf89ad213e281a50fca4f143e427636287da973f296c1cb816f10160a6c3b2806d06622e7c4ed89e7156a07945c1909d218a21cc42888bf06020e1486850c580da01a407c80f702ea02c409c509d80da0b2c167835716152e0e06a80d1170629e450b4b9f8f420a6c0b78775173e14545d7c7590fa92e7e52d83970ede1e843fa829b175e2e7c84ac75920fb1f447adc6f320e12ebe1cb876f05a60cd42094b9f80da01a40148019019a04fa52dc16f10222014374829b06be298c59987d78d8a1e843eb46e982de1ba48648a5b17372ccc4088b9a94b705bc374835f05361e8452d8b1f06da424c5694b9791b22bd64c5898894b705bc1af823900da20445178a5b15860d9c8358aec95c71dbc32e86670cda2c9c5918a7d8db6176432a83130fe9296e19887a10ede1d94223843f05a61d6c3e886ad0d7a4264591866d0e7a1e044c38847129617fc2e885d30e6e2c9c36d87f50fe60e8c26d85928dd30a6c374816e94af281c5cd87ff172d281e40588051785279e03582bf2005277e01580210db61b840ff49cb8f021c3c31f46e980da01a44e5880b100a1ba45278a5313ce04fa374c9cb1016201486986e916162c3c1cb89de8dd3272c40588050dd1277e3b7823900d200ac00c87db0f421af43ea87f503b61d6c36d86f30dde296c4ef86670cda2e7a4efcf5b04aa3932374c3310eca01b4034813d031a05d437489df14362f0c15780d10fb603e435e88791756212c33681b3113e084a374c06900da04f40ba818d027e0b3c035839713ce276c50b80d1070e03e44398851117e0c040f181e903ca2ecc55a86e9053d279e01480190f421f543ac875b0199272e869876500d628fc4e58afd06620b3c7b78175031a281c068838701f221cc42888bf0602078c0f28aa507260afc14a429b82de1dd4223843700da01ac014801915c6159c28a829b02620334835875b13ce295c19a83bd072e0e541c98a7d1396281c5528177153b01e46b04a7d900a2c3c52fc22d1571295e11c802b0032432452b8811145e26f459987a114f21f4c4fb86bd02f6076c84c8a9c94af432411c802b003228fc4e58b1f17361e8453c87d3140e1af40bc81db171606cc54e49e7886e111c2b3875b13ce43244fd8a73175e2e6a4f3c3bf066a0ef41cb89ad058a29ca4d6c805058a2a2214dc16f0eea2b8c28a8773086e111c2b3876500da01a414d813720d62bd40c69095100a41f450f89ad14be2a244f38331059e1e841cb87f501a20e1c36786db0dc229f452b81e9055201e4143507d80d241f284ac437088e159c0348a7320fb41f416287cf04e12bd686489fb173629e40cf49fb80d200ac00c881104de298c3ad87570f9e0774139429b82de2b8c0368069026e10dc2238567087e0a6c3ee880521922d6c4e5818d140e165c84e80b315a613663ad8e3e853701b421b84470ace41ac26c8afd05360d8c58f429b886e111c2b38b9b0f420e9414d49b59532263a26cc06d20d6204414d871d0f422ccc5878e3f06ce2ba214dc06d20d608e4015801905361f3c26c86bd03b6432c179c2d305e51366036906b047200ac00c8e3f03ae26d486b8e3f00da41ac4fd8af509b2425257ac367218a2bd214dc06d20d61f4c3ad8757053526d64da83671371) (ReplayFast.packedGroup 6 0xcdc3ad82ef06be0b1c1df810301920b1c374428182d60a040b7c76d068a1d3c0b7428180da41ac0b58281116e41c415e82c312a225544088afd131329cc1168aa492ab2bb454a822d14c525465838ab1045a2a0248bc75716ad22de19e8397058e0eea140c28102d60d7c16383bf032e1ba628d869120a10d7e4aa904a850305ac01580190eb215943ea87db0e4a1e84140835f12aa0cf435e86c5058e077c2d9c3bb06260882140c28102d50d7e036906b160e2cfc56f428b8eda0a061a2816f8d1e1e420b5c16f0eca0a041af828b0b6620440b586e9145e0cc445f8ac30e821e044c38847116e1d04408806d20d62bb41678a2f066201a409b813d016227ec0d882e2917f0b4c3ad889f86723b7a374c16f0b660a2c1af86e9050121363b2873f200e1e04424c9cb122d05ae0b785b310222014145835f109a0a04223843f00da01ac32e8849113e294c33886670cda2d4c5db8bab09f21dc42ec87570d7a16445c3862902d6105c50d90b90ade2ae40bf80791d21227e19f83970779214637987d08dd301b483586e89093255451787a115c51ba6402833f077e0ef41cb8393161e297c4d645b3909a16cc374828106be16cc06184d88dd32b4c86986e915fa0d9c53945b382de213451f833106be0a043b28955163e1dbc3d085b3135226c44248781131a212c44f820b10a22b4c1b681b714e62e2c362889b8eae1f4a428c1af0672030c44d484986621d9438787390e7a1cfc3a08b8b16b62b4c35e84ef0a0a0b4c19c80c711361f440d784af04161cdc44c85d910a22e3c85189510c810a2e1af884d02de22fc4aa828b147e2c7c424898893730c0480b889893131e844d4898893630a9c1568aa5219629ca4d4c76f0cba199c3368b8f14fa2e2a4c4c2b30b66431a44dc75b05e12126145884d02de22fc1af89550f421ce439e8b57171516ce03581e303d207945c790d715490a2e1af816f109a22fc4aa87a10502040c0ba876500da01ac4088a2f06622b8c14584ef09f229e444d8b17162627dc39f8781131221244a084811b3a36146f48d6b093e052c2d9428b8f4228bc571876f01fe041c838828b07461fd44ef86f7134b336c18e428b9636111c21f806b13ee164c2b7887b05161bdc54a80791d9925568648b9a917f065c140489b886e00b400c84ef09f20f8a1afc16f109a0d7c52b839705020cfc0cb83bc909b0a040b781991e0e01b40cc806b117e05ac27a850b0a0202c4061884d0e7e1d04565484d9136006421b802d07c61d94036884d146e28cc51d89e3090e035c4aa88471232261c80384d70f02102c6cc81471b5d25560368069121e12a42a2813c909b226c21f8021005a0ffc3b2884d13de2b2c5638acf01ae19c42438781130a261c4288847122e243c80384d7095615d41f783d715d22b6c56b85d91ff22a340f282a9218d21364d282cd0eca01b4034813d0a8a255417188b71176211c426898712261e042548671090e2cea4aac76500d206bc0d881b71352121c254890f108e261c3c0867114ce25545a149a980d229bc4aa8b76934b0b343b28069166e19c43c08987108e22dc17181af036206dc5358b5f12ab1b0413948bf833222f603680690b7604f2427c84f1179226e1988327144d21ee3b787a10fe50a6e83990a105351c5e5b78807162d0b2e4cb890e8537391472184091c8d0a060b7828105960a6c38b8bc3101a2ccc0cd90d3077e2c3c16282bf14be2a22414c9b501ed1c5e0b782cb0536201c3ff8b2f0336434c1df8b0b058a0afc542822d15690b2e14d82cb0c6f158c52d44138d7a1f6a165c29b059617240b78413145e00ac00c87db20e21b1435e86fd164642640ed866d1b99104e14d85c9050205bc03688070fb641ac3628b0f06c62a22165c29b0ac63dba140c29b02de18dc3d0876f0502170c3f985c9212a00a400c907d0eb6033477042818f420a0439c85630fa90a062b182cb11361e843b7876508260dec1ce83a113721fcc2b485810e2e26a45178a2b1446278c19987d7059e05e41408851130a20a43c04281911622fc0a7828106011c5e3d0876f082626e43f9858107420e741bd82cb11361d94198871712aa1e044c28851117e21ec4d289b1138e079406b830090f71e843b787f30b02226c3eb887a93731fc42e7487b86620e841bd889b0eca25543c08985131e214442688bf10f60c040f28a9513d605e407c4955874220a632e870b0e061b14164471780d60b341678aed13722a444f98abd054e05e43ad8d0119ea1f4414286f31a1d104e165889b0f421dbc3b28a070fea1fdc36786db0dc215a42c0871706661f5c2098a03059a0b3c4ed8aed152227cc3ad82a702f21f443798d00882728bc5158a2313c6291c167837d02f207ac18088c31092223403c814e8597226c3d087b50ede0e5c41489e7140e16ec4aa82cb143e28ac1168a2285971dbc414858113ce0e5c50385690fea1b6c38b87d706661b3c50182cb059a104c19a89da94071d945018aad16062dec0f28385060222fc4638851109a261448f8781200e19c45b184fd2075280e3b2866703d21e044c28851117e245c4a883010c7e1c5426a8af9070e280a4edc765151a2b6c55e81e5070a199c16789d386021e0445f89cb933626124aac7390fa91c5e3b289a9134a26c44e989b9138e0cc40f283850cce0b3c06b8301117e)))) (q (q (ReplayFast.packedGroup 6 0x40444ae4a8d9466298c35a4a89820e067a542c33f077111fe23f8df6950316842a94a7d846629e6002807094e7108c4ae8965132624ec43f885b0222000c0384a33884a28ca537c3a1052d29ae17280cc94cf27ec0cf4a63a072257252fcdb10132353252dc423088d295e4b1837714a725c44674a4f84ae0954737485d91aa2172523c09d1cd528fe04f8db092532654494447f847a11fa51dc773033e13ec0838839063a1c8c3ec4a3792c640c42a94a33869e08d2517c5310b2d28ae29887ed0b7a165a23fc4251bfe1ad44b18971125a11fc04e809f1b62108c6a681330aa637e2513c3cd08a2012430f83e494471dcc3b78590943f0c3c399865494371dbc3c690ba92b7256c1ed488592e2221250bc2e703b9284e3f68596941f1e3428c4a078d6a280e4d8892e93f70ec41da831c93ef0b6416b803493df403435a49eb8c92106420049e78f6a1ad24f1c15b0b25277e026844d098e0f8a4edc15502b20c724e5c1e91fe5271e01c89bd80e2403435949b1927625922ccc04f07cd16562cc843b0b29266621e84450b2525563b7839d16e51fde3b787f692370d14114489f85a6227a1abc2d506ad2406036806b11e70c24182817291c3240421648bd886e24121abc39b06ad22361cb83ba90f712642b3485193962662425c99512bd211e1cb882707811f5e46b871793362662374c76d068a1e4231bc529029604422e8c315078111260cd83be888f02940884437932a23821afc8eb12b90a7e088829ba022214a137c85d11aa23a20b5c9331326240a0a7c16b04de0d7c14d85d1053e170c2e4816f086e00b40158019029e0f8c5a590711626112440382c316a61dbc3d0887b10a21fdc37b875b0dd1053e0b5826f06be174414f85c30b9205bc223802d0052142c2788691092e41c415e82c30e2e18dc0c78175029e1f5c035806914262dfc5588bbf00f215d41248e368faf01b44038363138d1de6058813e829f2cac4de89f716362c5c5998a950eca1f5c1c78575029d1c5e161802b00321dbc3d0887b0db621443fb89550eae1ba60ef90608d070e7c14a463793ce2a222e8c26f117a17420a7c079200e053c446891a8ba309bc2b185ce887f0b0c386429b84de158c1af8019086e00b420383e302d605bc224829b16ce2e8c1eb8019086e00b420383e300d601a46f484119a9602446b3429b82d60d7c00c8437005a101c1f1844904de0a6c1998779065a104431b8019086e00b420383e3087e01ac0348021137a2c5c27a83ff16362c8c1eb85d10d062c9c1f78f391cb6023475545d180d601a479e8e61011a3ac2224c6891ec9104614f819913790a6e0b5829f1ede0a6c1af8019086e00b420383e302d610fc03580690042104458b844908021a0c7b28b230cd60f5c242ce611d6202447ce44498e7e1dcc3b28449087e26c4591866b07ae1e044c38847129617443e88b270ba617f435687da882309bc2e1829b0ee60d7c00c8437005a101c1f1816b089210fc40389ef0e2e27ac4c3898d108e212c487894b11e6104424286e9175626c63ab89de8dd31cfc203816f089210fc035866b07ae17443e88bb70ba617f435689e313b61c2437486ec8fa31a0c0f945d18ba21c7c39585fd0d5a1f42242c407087e01b403580210802138c34181731eca286c5d5866b136110464038407087e008424283eb08021a0c7b28bab0cd60f5c2084485862a0c1439f8773089210fc27384850e421cb43e889df0d5a1b145d58a890cd60f5c1b684ab0c0e2dac57449ef8b861dcc203843f00421e843fb887b060a0c4c18a86db0802139c39087d110a21bbc1144955889200b401582d30eb625543e8429b853605d47b7429b880e10fc010802d07fe0d7c0b5816f0a2e006421b83e304de06640358069053527ae3b28019086e00b420383e316de1cfc3c0865d0cd63d945d5483f9f123e042048f7a86bf41c421b826f09fa0064016843f089205ac3ac855f09d200841ff89eb13be0f942e1816f058e0af4161885106be2d4c5448ab920ba1bcc41f435f93ce27bc4038b4b13f60d7a4f7cb1313de27ee379905c90a31e84428887a93d709bc2af89eb0b9d27ce19b822893d709bc2af8759154205ac3ac826f0abe13f427489eb086e0064016843f089200841ff89df07ca05bc83882c7057a1bcc4f7835f100e2d4c41f8ab893df2c4c41f8a9493d710dc00c802d087e112401083ff13be0f940b7844700d61f44392872b0f42166c4f1868313b61c24376839f0dd1276e16382c30436276c4f390771626201c5a549e794c6201c54049db93b62d4a4f1c70d0e060af437681f383e6195a4efc6bd0d121f4438687030e4a1e8415e86ed03e643624edd0771511271e8358b0e8c13182439b44d781ae121c26b49ad8eda26b24d8c3d71e2a3ac40a58fa6935b0d1485a49a98ede16043fb831509cd1a2e3b6868b0f2126263b690b4911b262c44649558e6e1af42f149518eae1af43e846e983de0a521afcab1107e2d2a14fc2c720e10a061d086e103de0a7a137c16b050209bc176c68f0f6d09be0b5828105a60cdc3ad82ed039e0724177806d20d610dc035802d00320d7c3d088b7117e1f543e984bd07d2146c28a86e912a2400c13749518d221bcc43d84df083d1ba65838aed10222bf2137c98904de2a041b18b2a84df2044137822d15290d7e140816b05a6) (q (ReplayFast.packedGroup 6 0x21402e805f147634ec69e8fd5063a1ef452d83b51fc528ee035808500ba017c3dd87c11a7234dc7ec89fb00d60224149808500ba017c2e287ed15b6165429d8a3a94b701ac0448293010a017402f8d3b1a7a3f8c18e85c5151128de035845b024a022413b8133084a3f847eb8f2304ae25ee3e08a8c92cb05a41a3846508ba25940ad8e0692cb116c0b4834708ba25ec11e806b08ca10946a78e071c1628dc70287c10d6a25744b28089132624ec13b88a510b629f251bc45b084a28ac70787bb0d6a259449d885b00e200e40988d8492f7119c22e8e0c91c728dc35a48cf92f61c620b4c34708ca11747038347160e238c0b4834708d2117452d8d6b119e058c58b48cf874e095c233846908ba116c212842314e63b0476487c10d6a258c4b888cf125a0ddc2a9859d0b5a3b2c3f685970a7a0d3c7464a7388b60e9c12b8069084a2c5c29e8b130d6a258c4b888cf06ee0d2c5394b17874e095c22e842516261ad44b18971119e2caa589c45d0f823812576c02503b52a5601281d694b7095c0b4834708d2117421284231e8e3a3c3e086b512ba258c4c9897110fe2294467892d14b6050c0b18b0f1e09296e1a3845d08d23a3c471806908b6296c1bb834b069e3c1429e8a738242008c0424a5b868e11742338f4f07523d443f681691e8e116c21185530b3a165c29e845d1e0a1094211834f14270454007823691c70d1c232845d16260d1c234845d1b66238c04c8e3291c70d1c22e8db314e60d1c22e81691b66109412b88e30286058c50987c11529284e04c8e7491c70d1c22e81691b66095c1d382a104e2238c2e083bf0fb6306c3dd87c11fb1238e22e84671b66238c22d813d0a7a284c52d4169868e119422e8e070b7605a2569cbd502ee2f2a0b4c34708d21174212816915a62bb47638e8f1d96095c1d387bb0d6a258c4b888cf08ba11a41bb834f165d2bb6232845d1c0e2bb4583c45d1c152bb62988ad308aa119c22e845b084a095c5838b170d6a258c4b888cf15da058c1d3845d16552bb60348597163602145768e0c963701a40444b1788ba1eec7074b0784ae2b4c233845d08b610947a88f4f0f761ad44ae899310fe2c8c298845500d2165c044808515db1b9c5834ad388d2117458f8b1708ba14c46d98a5b14e7026473d4a5b88ba109412b8a5b0286058c53987bb152b1ad44ae899310fe2c6a539c0991cfd296e22d8acb0b2e1b845764169868e119c234846508ba0a8422d81691fb63b1c7f08f4d14560e9c0a181631e42026473d8455026a2b4c77b87b514b621fc4c988cb047a2a520b4c34708ce11a4232845d08b6109412b81690d6a25744c9887f14e62c9c7618ec91456050c09a8e8914b62cbe0968e8c964f2c9c22e84651c0d2c9e21282570d6a258c4b888cf12ba264c43f846708ba116c59383a71c1a28ac0b18b2ba1560dda593c46708ba116c7a78a2b1647050c0b18f05026a296c76b4a73868e11a422e8b1f14e62c5a58fc46508ba2c4a539c34704ae10940b486b515da25744c9887f08ba116c515814302c629cc58dc423013238f4587c34f022529ce7238a731e092bb6233845d161d238e04c8e7c82d30d1c233846908ca117422d87b511c611545768ec31d9214c40b44aed91c61ed41a3846508ba381c22a846708ba0a8422d8ad31c19238e3da8257068e119c234846508ba238c58d8ec31c663b2429885670dea12e47628aed1d592c6e1a388e30f6a119c232845d16260a8422d8ad3161f2c3c73e4ad395a6058c51548e388d211744718b179c66026474748e388ca11744718b139cee02647a448e3889a095c233845d08b610942118421162639f472e8a2b0286058c37a8e3d1cf2102c2f7903712ba25844c9898310fe238c088800307b52c4e226825708ce117458786f501323cec5768f4a961f02647a74b0b8fde1cda583c02708952c0e2a88afd925224124afc95f132a2412569c06b1456059c5694ad7889a2b5a434c99510d12b5e1e68ad70acd2be626284b5149d2bb62128ae9807a40dc571d00d00e12b5e26284b515bd297e4c1886a948f2bd44a04a3f90fe11fe4c988de868f37dc523847f08b6118c230845f147e297c5748347013e2b8a1a3cad700d21ed40ad8089010a017c02e8aed0f8234d46998fcd068e3f3a576c15b1a5a34bc7df8fc1068f27ec14985c50fda20e40cf834706392ba67dc87c11f892b8e7a187c11e7d28fe5238133147d05a651587ed0ace164409680e702d20e54276883895bf293c2254ad38a6216f43f685670b221dcc24684ed097620e41dc8303149e112c1e9873720ca1eca527c6a90d4e1cda523c47f148e293c04e8ad295b7056c55a4ad78f761ef47de4ad39f661f047d64acb80d6022252fcebd0f823ae2527ce6f0f8239a2523c47f14be2b2c5278a46946728cc1a788ab159f22140894a4f949e1ed421185310b7e159c098812709322b4c7338ef11e2e00e40528acf00e12b4e04e8d4c959f214c42b8993130621fc435811506d202ea565cacb148f37dc22f8a469597297c6fb8acb013a39ba565c463159602747184acb88fe1eec230843308b6056c04e8e73156a39c2563cac31f6a11ac7d74ac388c2117c7e3490fa0f6243a55ec5311456426c2cb4ab99cce023c75b4ab58b8a284a558c7f10b2d2ab63d38358954b112c550c3d30e6d2a561a783769523) (ReplayFast.packedGroup 6 0x28ee3128a3a96672ccc1774fb5899a0fd27d6c5350a6e0d627d4c53f0e6d296e3e787c7161e296c39b4f7b873225327b7c48f0a761cda7b2c47520853d462058f429e9f002c1fb4f438bea0f6a79fc49f07b13cf619b876105dd3ce6133904c9e47013c31283e88c2b0e743d687fa8c1318543044f178bb2195278ac151027d3c1e4ed808515960174146831c9e0b021402e831c9e0313041f44ef18dfa18ba770c88508593b7e23c85969cf314a473c4ecd8d4a1a8c765c4b1097e1cda764c51f0aa13b0e2fa840b07b618e446f88eb07ed3b0622786210d9a1d641f44ebd893202da734ce69088d34ce0208d32892312440574eb9882e22c2748c7ed0b2139f64d88840951317345444e79885a22140884e718f620d6a072c0e101ca00d2737c7b50d6d39ae03f900f046539a651f8bb29ccf068c11946498c920ff2723c8df0a4a2312722c4772049390e3ae862a9c7b00fc0e080bb0bca12641f44e338f721ad269ec4df07f9211634c81a3108a2382697cd2f046534d649385509a671acc82a8bb29a5f22bc4704d0f8fce23544ce4d0188361002306c1ab0c1933d6142823297ab0a341a34bcb835200d25e4c52502252f0e25b8736977f00e40384bb7809a0fa2313c6130c4e1cda4c9c53d13252ece24f83dc97571d4433d85d90c552e9e4b986d4973740442928b9b022120f641e899c974740442928115173700444624b8f8a4a2e2e0528114970f18e41fb4b8387ee1b545bfc97311e12b6e226804d098e0fa2563c28f20852b0e20c89de957b14a414f464588e60ffa306c60d0c8a178a55ac28f156311ec5654aad88ea01840454a2b84f208d250dc69704fe1b5a4f5c5bf0a6211dc2cb49cb8c9210024d1c06111f9266e23a80610109256e1e3895a932f11dc55e429f80720a7a4cac78f1435264e23b8ab4931711ec56d498388ee2ac226bc76b09ad26063b489ca92ff08ec845497d88e241624bbc069208d25a63b48ff28c831da432046438ed2190a31ec7690c7918fe3b4863e87b30f1c1ec43dd878e0f721edc3c707b5134e3b584d289ab1dac26a49598ed6401a3bfc7650efd1e0e3b287828efb1d943be47818eca1e023f3c7670fcd1fa63b387e88fcb1d9c3f243f987920fe21f9c3c907e50fde1e483f685c70b3417143f587920fd24a6c2d515592516563845d158523f623989ea91bb11dc51548a391ba228a43ec8dd10f923564c588fc907b262c41e484591aa2112469c8d511a522be46a88ae912f235444b488991aa2222438c8d510e1218e46a886291ef265447b4891932a224247dc94511f5247e4a2891e92272514489494b92ee2532467c997119d251e4cb894a9117266c445493b9276268a468c93b11a120ee4c1883a9267260c4ac48ef930623ba2ebc9930bad23164c988c4924b264c4b44923932624ca38cc9810e3123fe4bf871891fb25f438c45d7928e175a297c9250a5d23ee491852e885b23f421648f991f610b247bc8f90859231e47f842c918b23dc2164301918e0c02461c8c5060120f64618300802b20f400a4845908a0052420c841002920ee41d801483e71dc40f947d18ee21f425bdc76f20fd1a2e1a2868a8b330f342cc4b778ee242e24e0c67b13812dce3b890d8916f209c45b4b6f8ee240fa115c771045504860368120880b0f3c20243fd879e0ff2041c06b0105074603581d0811701ac0454b6b879e3fd23f9c76f0fe52d9e1968bc886bb0b541ae47fb8ede1fea3fac76f0fe9125e1e884968f231db43c843e3879a0f8a3fcc76f0ff102be16c80ae85df0b4c17746578ee2195a5afc7711fed196e3b8865a8ca71dc432946558ee2195232cc7710cb1100e1e7840287ff0f3c1ff45e387a6178a1f0c3cd07c10fa61e683e887cf0f341f343e5879a0f920d6c2d703590216035808480eb01a403a44e78ee6139a50fc3cd16bd021e23d80868e531ca450f49df879a277a0b7c82b02dd053e3fe814e91630f344584b638dae15ec4b8c96f126f25c449b429f814a0a7c0384b5f809e1134262862707d12d6e239844a961f14d45874b57879e105c4ef486b930621ac05b4b4b85120c724b9c93b12e5186e305861b0e6d2d0e22683cd09720fa259fc699167709344e34b378fbe1b5a4f1c4790a6216fc4f14b338096076a597c6970dad2cae1ed8b27a0aa1aca591c3cd089a12e402783e2963f1f042a948c186021c6480d88c09637381c2328df69467108c51941e1843a0c720ecc1e1003a0762043c06b00be0a440434b178eae1f62589c15f06392c3e2998736958f2b1c23284671fb92c1e50186b6951b22b444348c9860223744644a898f16146a440c995110129f601780cc90ab265442a4a73839a089252dc3d1089528ee1e6804f07c928de16a900092f72c8459a88051659108602084230842127c2aa83d9125b24b44b888e492cb1eac3fb48e38f821ad2452cf01093e3ea223fc47f114921fe2f281dc86b70b541cd835a88b7109421187c111c50ed62d6855286b30b541ad434785aa0d62044c34708d211740448d6a82d30ea41bb408982d225941a3846508ba109421180890286056c0a88fdb1e3a04cc11e8fd10f821ad44ae899310fe2c3a044c16912ca01ac1a3846708ca117422d84250266022413b8125146e08f44bd83b51c162a346ce497b884a3f6c7e8897b1e390ed603580890526))) (q (q (ReplayFast.packedGroup 6 0x24220e0c20505be07028f8c5ef081e0f6a72ece5d012e38ba8f7c893110547b61028d8aa3531dcc3b68514a11b46a483ad075211947ae38f82ee9d8f19342024ea98ee21dbc3764e598ec20bc271ccea91cb238e404b8e7a9d533b1c7c580911d513b1e04e808f1d8d3d7612a825b1eb9393672685f91d0947a66b380971ba91c6642787188c670a9c0f28632a3cf015c234807e96d719345b551e5881e10346f35075812e41d2756c08f1d59478e02083d8a2371d0488d4d118bde17c468843fb89ce0fec28d51e18d2e118446251df8bca0f9a8eec1430b25476e030897ca3b3149408851d78a4a154a8eac51f08be23da8e9d0310aad474644388ad0469473e42e897493df27bc03851cd80ae0fd28e5c24d157947265c780bb06d21552223c7c10aa901f6292844680f701f403d8a32a38f222449851c5869e23844578234a387214c03851c187b224b42a851bf8d3208da8d7c329235d46f628f9176a217115c88548f591ea0b8a8ddc1e90cc6083a8dcc1d703b61a143db51b78e7a1dea8dac6dd236707ec32a51b18ce2431a0fac03513ee07d418e51af842242fe85f83aca35b1e8c3d2844aa0c3013420b9060a357197c4b451a99a7e359404e8d6aa34f005c01281dea34b0a4c0ac8acaa34709ec11a51a18a3e231a8cfc3cd089a112a8cec7410f01466e1c88358a333066c1de4f6580c23d923f2c7950fc9465e40d83a10dc22dea639c73f01ea26d43bf4bef8db61fe25f6c0b301e90d6e08d835a97d731cc5f78bed0cbe2faa639cc730cda199c6384c7398ee198c63951958f421fda540c51f1501464e29884770895464658787c70acd4576027915c91f30f2447c518f8b3e120a8c6c5a90905462e2e3915ea31312648c3c3d921e743cc47451858f6a159a8c1c5490d61460686a863ea2ff23144ae86b492ef011c4bb517d933216441d187f4929b436c45c439b873625328bdc15b033d45e62989156978716f4748410789922f0a07fc10701fe0c72748c4771d2145de21690310a9d45d60289170a2e709140d180711076215a8b8c47902b602128b7c51f220945b6027861f07d145ae13b8acaa2d31a9435184c522cf12d439b5165918a240a422c0a50a4a21128b1c2470d3217c435981bd112f225c4b348f9970e1a5c47c51618fda16528afc7cd0acd41fe312907ea2bb18945a141bd834606f28adc48311de241a8accafd0aad455e23c8592a2ab170c2c94e79814a39e28a9c15b15693b7e0ad8edea05f15242414adf879e2b7a23fc04308fe40ba8a8c0430bea408481383da96570f1c595512b8ebe44aa8a7cba7118d453613b8234a2973b8408a50d184ee43428a4cfbf0af1451e3d38358a1ef094c87b5145898210741f151358bca22c287bc697226a43da890c69911c222244579120a287409c0de5141848243aa7e2c4671f8944fe5a5913d82ca0212890d121022144ee29d8539220d44e634c8241226f1acc89ac9b1118d44ce29d844aa263010c2fc83dca25f1a6446248f991de23e2896c4e307fd44ae0ea9096a2531a6447b51018982440256fc47315bd449e34c82410465449634c8232a24702dc3da887aa243003c119511f893e3cfc4968ec8a23b1ee42d68556a2370c9c3be511986320a5a595c5ef1655445e23f83daa22b14c426f911508961774202511589be444432a8404a227106c4e546e38a62137c2dd84050dc61642888c3cf083625f2887c0a521890e763d6839d0fe944364a188fe9e7f010479f510b84ce01d2884c5410a7e441a869c451079a01a40b1853d010a2b2c2258023051a434c09051078c1e188439b5105a06210b2881c4b92203105c1f150ff8c3e077287ec8ef110500564428014a1f701242288976a1f311ac36a50f78bf243c287ac5bb0acd43ce42e8070a1e31a5c3594aa58f8e3f8455250efa02234d2876c7570c5543ae34c9036a1d311ac4624b4b810a2d2c82150e786720bba7f9cff300e121c64388930a1cb0e641a350e385220a4c18e50e190a623ac42d88ad170e002c81150df811643760b2816706392d2e1cf8b4aa1b3050c0424ec98b463b2286bc2772085434e3d78346a1a3050c04550cb8156139424b460b87c60f943058ecaa19306a418e50c5828e42ee2948110a173171c2b34a6b820a29aa85ac2931595428e34f8232a14311ec042509f80ba017c18e4b8788ce2e1a589c16116254266295852d0952425648988fea0ff09940ec507d9fc2112a488c94b1221246624384d509520b2c48c507b95b6184c50f8b0f089a0f3425e806b08f216ec22585670f46189c055903aa0ef0e743d68346a0e70134830c44f09820f8a82ec02503b941665a388990421412e33c86eca08f041407e831ca08323244904fff879e3ffa81fc065063940f605280b6a077136c24b50258d4239160368e44a037189456d501783de0a5a4e5c4731395403e2d0854ea01b185c45850078c960a5a800c8ad10810d561a9835511813ffe3508b5a8807192c2014ff782960a7a7fac7a706b521ae007886a958f11ec56343f388ce18e41f94ff384de0f6a7f0c6a50d461cda7eec75f05e53f5e05286369fa3075c0ed862305dd3f3e1228cf58d3e068c67a4fcd961e1cdc352844a9f8f1a7c4624fc58d3e23da7e0c5e507b53efe47b89349f7b0f34227844a9d87119c7614a3b889e28ea7dcc02f03b5) (ReplayFast.packedGroup 6 0x4c6e292851f1b4128fe79f8a3f00f93f9e230845f1fcd4c66230845d1c014c5e2cf85a91c414c5622e845f1bf509be79f826f177d3d166df85a91b691386230845d1e8905962048db081fb01740b284e1014e03f407451438346450a7a0c40f08123d02851c1a321453f362298fcca62738448ed8df8a6231184241530f9b0a36748878e06a61b117c985c52911894c262038e090816476c6fb53079c0e3834874c51f0d3e43a2982c529028e044a7f4c5a70b5e3fa2981c08502be2d2a980c47902c6021297fc02301093ea62a08fa8a5fb10cc22286cca5f711e40ad8acaa5f3007c01981d6a5ef02a409052f5885e10f436652f38e3a1cac31752f1a5da1012782c9db1e094bbe02890d6a5db1dcc073831ca5270cd494952eb9216120a59bc46b166d4ba68f98482a287010c8a1524784c2491a0e0c03f038118ce194863291eb0c9447a5173807645ca305c41d0c1539a60208e68a50b08f4942521988d648627fbc5291fed31ce1998c72a343117c8d0525188c24632761c0431d851b8e23886e2a1a711e4869520d8a4a4942214c0130851466639e920c9ea30cd48cc45d780863d421e5c3cb0bad2ece0208bb2a5370e0c94d529787124a5a91ec663247949263a092489d8f11cc7634b6b88e62daa8a2c04d22894676193919ca34b11ec8d2503b8a7240ea880c04d2201264e0a989929303198c4c04b27964e0f6a90dc0492435484e22892129cb30ce472c460d8d4e1832345c7510d150b4616782d125cf1a7c11b4b3396660762972c53716b54b8e2058b86a5c3216c34f9252a5bf147c2bc52dd8f5e1aaa96dc75f0c5125f61e7897ca5b3187c2cc52d78a6a441a96ac53121e94b4e2308f5125a322f424152cf873e0a5a966c61903b54b2e44988a8a59311ac8a7464989be106c324511380c2444a963c51f0aa54b160309110a587112c550c3d11541436602890d8a58309a436652bf80c2457a95ec3c90a3e119446252bb8b0e1fda780c04d1e014ae630b9228a207185c1f24f23889e3c8a738c44d2205047e08f8e70a287450c1ed52b7809212e490d451389be144a95ac51f21d14ace2068b86a2970d3c34f914aa467167c8f0892724652f2e1e7806517954ac6317844f0c551bae27085928dcf1b9c375844aa55f15bc07d40c78ec2031c87352ad8e7a19b4955c3310ef94aa61998e9ca52b0e2494a52a781aa03e2952c0e702e54a8e06a80f4a5430cd494fc75b212d39f634c81a31cfa1aca90ec74124391f5e3eb87e4a53b0e843fc529b90064a663ca87e6908b00fc4224115a072404411a82310856003c08a50b7a16e03ca805d00b037d4a5e3ce87e685e30cdc3af81cf05e14a563ce85710fcd4a4e1ca83bca17f0ca485f820aa5230cec177528f86761d5484b528da01606ea945c761019238fa944c24d00e122360d1902890470d04411888ca50f13ec4df49718db225c42bb52858a4a0d3c9288a8d234547fe8ff877ca507068c811528189be164293fc061006949f6292834f24a2003c918527b88861bb28edc3cf23b5495e1d49256a3471a7c8d1527988ea01844cd83ff028613342bc52778632088293ac33905d5492e030890b249625cc21586d29a7b11c469e527389be4852938c057170d49be1a7869f174549b6087817906e949ae23085a924d31ef48c6926795fa154a932c6870785498e1478f64a4c3096c0385165a2ca120a92fc755113d398e1248e6298b3202462c4aed802e2bb292ec0250c5a10024bac6d5115e25d292dc5d90ca54966075859d033d495e3de83768853109c008842924a20d3c92ac88724a722b411b5251869e0452927c33705d5272e03089caa4331a7c90c524d8c46184439b46778eea1edc33b8673040217940ec4b63810a410c0a1827716c5492e23a890b120625cc491857b0aee050c266808b080a09dc31a86d8a4930c9c17152478f821a5c4f7524588c2490e79f88bd2319490604a8d7284130cbc104523f859e0e1c464523d83d248ee2e98640a4731a64125834f085a231c44288ad022a48de00791bea46b168c919c51f163d48c68089039022608c4917c14322d548b64af86b2a45700f41ec5229883a12e475951dd899a4772913c085033e017402f89faa44b03fc0cf522391ce26c435852218cf22dba90fc1511335462e0ad899aa2bf0f3c20b897c97db14c42de915e8e2314c4256c4532315129e2568711094d0bde1928bec81f7035c4ac40f381f60bdc079521d864e1dfa201c065080540fe031903ea43711441f152198fbe1b4a90bc9910f01485629884710b21484e02483e8803b00bc00e80cc94fb012c53e81dea423082c907d0af0f0148363358780a417121c254494d929a0b8a904c39502da0c241de52078cda431a5adc3cf16b548162e988c0a407018423a83fe8c9311cc32452018f0247fe4a38986a0bb005c82e4415882a0b8a8fec44d07d105160a2810ea39b012c066802f03b93b4623491cc9d6711341f04e9d8e7e1dfa74dc58707461fe2609cc131d2e3a6c2f78e9c9827304c2fa85f91da1304e75985f11d61302e3138c07809e0fa214dc0a50072045414d8070980b301460d8c0b06c2304a602cc05181a0da46034c0586ca0dbc60251fb8ade246272cc0c71cb147e66c2829f1b390a1e0f5828681b3037406c8034a3ef336c2078cbea3eb47946f451f3910a)) (q (ReplayFast.packedGroup 6 0x16ac24151d39e7e127c8e988e4a45f011c23d8455026a01d46bf8239025a365c052834f27de237c8088115245e043a9f7c04123e2377c24185af0dea37929f2c6991bae11741e3890522524fb49f28ddca7db240c48291d52616376c9f4c12d1b2d4f9621b93e51bb63cfc9f453eb8f5e0d729f4c52527cf35fc0948d96a7cb10dc4258699279f115409a8d7f04964f3a9f1d0f50d694f869e38de0a7bf194420253dd869e4c129dfc635277d4f6e054816c815702ac81d53d98bca2c9a9ebc1ab0bc51b8e1e786e2a7a31a6412086b4a793136c74853c7813e36ec1e393c71b6a4f246de869727a23cfc6bd82570f821ad49eac95d275a4f4e0948d92a7a31a5c23088e711be414c4b98907090616742cf8db708f24eb46c9853d02c62b2c9ddd3bb0b2d4f266da8dbb078e11ec34c93c912ba26c4808890b234236dc9e88db90c92022424186f51e894f46120869916564e040018277241a2b2c0b18d92a793090434c91411c664f246dc53cb8b3e36da9e3cdbb279636f49e3869708c2095c22a83c7025a364c13d80a5069e4e9c08a8db712ba237c9e7c6b523c64f3624c90f4a7974f1c6dd869904ae01045958db9025a364c1a78a5727931bd46df49e79362279a52bc3a914ad4f1e09a8d7aa78b212c34c82411c661bd46e953c38c6a4f0603093bf89be10129dec6970d694eee3ee82770dad43d629887b521e91b8e3719192a76f4edc6a453b9949626329dbc09f1a894ed6467895313013f067e081dc88ff11fc9c453b382c6266a7dfc5291f7e15e29d8c639174f17bc34b83db164e256c47382a3174d4ebe34c824122822cac4ae8003202247629d6c52523c14d469a88482a2330c5488c53ab8d324064593895d000a40e489353a9872a0ee29d3c52922954e962fc9386a74714948f0895ca3a3474408753a1808617e41298b26a73f0b4c16b81dca73b142c2828566a73714a491c524f8392493a9ccc88314be02d29cbc6391e814e560218f42a72722048ec5391869e303a80ec05920394e3e23c9042a71b036c18e538b91d62e1a9c4c699048e399a9c0c5ef0d3209049c08005164d4e1e34b8b26a70b149491c5383822a25729c0d14114c6449a9a3c45f0b4e120a9a0c399052d3d0634f8f40a673090499c9140a66f163c41c402f805e075a98fc16705262ab246ec475263d20fe9a09337107e239481888df11ce4d1c46e8dd8a6fb058c56553799b8e17e44d8901891bb382c4d888dd26fa4de29bfc25711c54df61e391a384821a644568df71c1a119c8d188c50696147485592ff88f2058c97f8120a6f3382c4a28699078e4cb6703932d26164d5246ed01126f242c470582410d3236cc9b88d9d26fa381409a8d85014a0e9c1a7810f14ae050c46e8e0ea6fb14949b986b726f70f5c2aa5179826a16ec8bc8d85028602941a7810ea6e3090434c847b02c614f49b2812d1c0a4dcc9b853799c160f1c9bbcdf71c0e119434c92bd261638149aac12d1b394d4e8a08e08a033090480c53419a9e4cde204935326824cda99dd33b1b71408e04f8ca8907f20fc9a393552046353a9bac8970d6d4db613d86d6a047382c9b68dd9204636ca9b9c7b90dea383a9b5ca5312c61ae2811ce0b078e408c629cd9d11aa3814521c52526d5250634b917e91ab36746668cc90ad219741e385450b76115409a85311b0a010412b83a70d324dac1a7852d0a56295c707878b11aa0f7424c85670f6a0ddc46986b691ab17dc2f588d5119e25044c385b1236e317c5218c5294af095c3dd8a570d69408e23c81630a7a04a46c28041025a381424f82570f82408a469c8d312cd408e34c93711c1a1ad44ae896112c640e452f90312046155c0078185016d4dc69b88557125e26c4719935f1c1d4dc62ce85ad0b2e1fb470753698a5244e29b2d369093e4d929b7c257140d4db66ec83c726cf4d9c7038d9d0a524dae0449238a6cf37dc9b39369825236129b3c6991c0e36cc9ac9365825a38128b7d16f24694d8e2948ee0a6c30a4c0b381d0a6bf1fb42e08596a687094c34c9342a1ef0f1c87b535d8f16171c075851aa6b74af44939234a6b34af49abc51f0b4634d624f8d34a6ab4d1c2049352a6a3478448141e1842e07829a1d35126854d4e0b2809f1bad4d465318e668af3051c2948578a69f14a4770910e940f48d43e08a06a69b127c76451498a3e168c8a4534b88ea0184200864b259d4d2629e92f6a68f4d0441f5345813e36ea9a1c5f904a61aca9a0c475080e0184200864b13964b3e4cd92cf1ec94cfe13b8f64a673298c8114f4184f61b5241fd33908ea42c41ea840f1e82027c41f5339a6724cf6858840f081237f299cc40700c210041ff899b1eca039c0fd839f052e1b9499b93351a9e37641209338a66f103c99b933b813e377a99cc06b2612381c0b692e51c120f1c99a93371bb238142f7851f0b46116c89c52e588aa4b9299bcdb3081e36e299ace0b081e388a7dcc01b1f714cce16982d703bd4cc610c82e503b14cbe0a092f7027940ce8198070a27b017489e532da60e3812995c16303a24ca60118120a64f380c2d28dfaa64b1dbc3b9815b0b353c1e0258f0703b2469c0ef821504324c7416b8f049e0f0b4c1728f070632017c5a55323851a2b2a990c061133605545a5531f8ee21dcc0308404a5c300f41a792e100e14c7614681590105) (ReplayFast.packedGroup 6 0x4eac9a18e112636372c2fc9138a687021c8d2847b02b6170c89e92fb04ee4f0c9a193c5196232d448280ff0906067c2d489fb1ba54f0e9a18dc8a757021c8d2847b278604941e3869927564c6c462895d26fd4eae12083c702b6170c97d8277275617949e693cf8ee61dbc2ca53cd824a021c8d293cd01fe4e1465153cda2e200942e1815b234a067c9e381dd043a1bd41dd53c7810e469423d82d3066a3c129e1ccd319ae384478280ff02b6170c8b892fb048208740cf802504ee0cd443f93aaa74311ec99c93c3002e011c9d09042a78704cc99c845d078e04945cf93b1a2424da61e38e131b3e17bc9b44b9fa7624e0497d8b9f274309dc9d05381878e386c98d85ef22712e7e97d827722e200942e1815b010e469423d824127024eac66e8cdb0bca3c1407f9049173d4ec67088e1325f609dc9c053afa686372a9d0d343270237329bbd3811c354dc612b87c10d714dbe2b683f4a6cb09ec34f81a31a5d4ce699c81331c2a1bac48284371e7e4d2e0978d8ca67311741e38e1d02b604cc2e191711c2a4ce47148479227a017c0928da50a4a4d2c0818d8d1e7e3f1c46f534b99c2337c0cf89fb025e38ac9228d8ca67304cc70a85c302b6338466f847b234a021c07f913d033e27ec0928e2b0fb641946d285a90f7a0d3c62a532d84f6489634f914ea28717d411d9142822304442079225080e4cb49a58d54a65b0f548375225880e0f5483789cb1aa92e7e5cf819e822304446a446758c7219d2680c4751a01207e8b88d528223355c0888d470d324e82088cd57107e0f1c0888d51103e350491280611a9a117499691211aa54cb602f8025009620fc0818c8d192211e40ad85c325f6067c1c98f0505ca412413881d6a44b45c46a9918f88be448628f8fc18dd644a4482481f991a324479f88df20a623ac48386eb1aa611e40ad85c322e244f48c592fb00a2017c6a6845d09060fd42d484cd1ab616544fd83a124491bae22f918e822320fc098811089a3207c5bd41119aae3234648883f078e350402086eb1aa6117c268805100be01846a681271a8614a40528fc101fe46946ac869723c22e9c216890311da221424183f50ade04427e0c4d100be017441f85c9191a32447e089db063a067c8d283b10e113f0641f8d4100821bac2688d5308be355c1e381271a863f0446f869926153f060208d5723e20f6c6aa85e5043a09c457644d1907e355c6a080410dd6354c22f85c9078e13446ac86971f8209dc120912109320f6447388df20a625cc8f089070dae4b462b58482a2434484042842f0876159c09387b51a8614a44a0512184ee050c0a88d430a5209048904fc188be0f1c041814302a239e46a144d180823f046aa845f191a322c6478c91078e11ec8d280872226410c09380851e0a353413b8d4302860c7c34c82410a520294985842d275634bc89488df110a17dc2f5800b034a23b48f1811707ea127426883549f8347c447389b122811bae2e48c8d192211e40ad89e30a621bac2cb84cd09be353422e917125f6005c012805100be0e841fa831d01fe23b4824819f086e0cd47e0522fa5a23cfa47fc1ef044523561c983ba91a70e4c14b483f907e23fc46a88d2a3470f6c8bcd0550d6d314e34b846711892e9e34b846711ed2c6e41b83be91ab376470588d511ce26c458d8ba71c1a45e49b24ba78082382c62993649637235447389b11bb2382c58d8ba71c1a45e623584671c0e37dc9629352974f26c47059141245d2c6e46a88e711be382c6ec83c716362e9c706869726592e9e70683c7174e382496291a2974f11e49d88ba7278637da58dc8d511be239c4d88e0b1bb22c6c1e391411c12444c9bb4b1b91aa239c45689b111be382c6ec8db311d640441e38699048245044628e0922264dc46fb8d9d0a4a38148bc84cd069e0fd400591be91ab37646d98e0b11aa2c6c002804118a6383423584671c0e37dc96293391c11314e6c28e0b026a04a47028d9d18a648be70491130111314e9c093af04ee050c55680889637382c1ed85ef1c122c6c706846b08ce381c9628df69637382c1ed85ef1c12314c8898b1a91ab382c6d983c726ca0f6c1ec922f0bde3834704869711aa381c9b78e05026a04b49b153658082361409a81291c0a36741e39384a6c7381c6ce9363261d235670583c726ca4b146ce88d51c0a4ede292936784ae1f044a04c539c160f6c2f78e0922260f641e3936518a548be70583db0bde382488983d91b660f1c9179366a6e704a46ce522f9c16090434c9113078e4d946ce88d51c0a4dcc292917e91a723fc6a744b391a60de2055c4b3015523fe41f93b7278e4f8491793cc91f723ec47f53cd878e36b46f184610d2e4f346ee934712064c2c6cb812d1bb6447c9e753cd8d2e11849f38ddb27e24f346e053f1808617e412e8b26a7cf11841e385ab090624144818437275a3cfc9f353cf825235fa9e6c04708aa4f3c096813500ea24146cb8d7f0472120c052804102fe06141a7810f110e220c4d88a5f0d6a4f3405b53cf886e212c9e7522fa7c24f1c9178dad27e2377422f8699078e4fb49a353f19b5a01841e3806b27e2376c2d5899b02c6365c125845b27094fc622a86e2a45f4f1c6d693e11bae11749178dc1205a414c48393f1026a35fc2fc824727cb068c16f9028a45f36b46eb93e508ba48bc9f8cddb27df))))) (q (q (q (ReplayFast.packedGroup 6 0x4fb634b93e78f721ac29f0c5f90bde37329e2c6970d612ba61268ae88a9f10ac2a74ae9a78a2ba404893bb1c1d4f6e34c93aaa79b1a5c9d553c5849a2ba46bb93bb8d3200f49d553b1914e08ca9d7c0911b8d4eae3dd89eea6f3241442593bc95d34de43808e090d3209345745383a07e25f29bcc09126f1460e34b9311230647829bcc701049a4de447389b121d635c29bcc03d23e235c29bbc4df08e2164a9b7c34f022a470a9a9c06107fd0ed63dc83b4a31300f48c48566a6571d9c3b486d2a58f363c24f8e16917b22f498851f99a6e470a8b0c6350d2543e62d192c6a1330d3c08a4ba38a7a4caa2a5c697206d044629290988103152c6ec854b02220f1c040933f2316266c7b28e0b1c0e054413b82591b3a14a45d1869708d634dc47b895d12d643e25d1c259007a2b8c5d14447893e147c22350f9a06e01847048d01258a18d487c8e06814f029c9ed4ba39c1a444c9a94a678c6a3402040c54b022200f41e3916104b2020499f8df71c1a470c2338697124a314c28e8a671c0e4ad469b8e05024e3672533c47902b6170c9dd92fa810345842a5847b26de02048d28087199e332c07f8f051b8e37dc1e3937911ce1a648169131080e42c424c878f0a3617242e18e051c0e147c23288c681034dbc8b0854b022200f404082590d3204c4702812300e202246ce8853069e2e8a0acc78f069102069b7847b0222458412c854b234a021c6678ccb1b0a3c1407f8309270647e40408a671c1e1a641848df71996333c12c803d26ee101c858878f02b2381465bc7b913dd056600b85c902b232da8fcd2fb23f22b2a9bbc259007a0f1c1378b2b1c0a38249bb91c2a70745c404291f99c0e050c0a891f90a5236729bbcccb199e005c09381591b3a4c2c703536f8222152c99f4a6b809629aa985c46526154cfe04c8db2a2c3152c7054cb78a3632dc28c4a1787a606ac01a493f8b824582293c69d0a4e23122a5c111078e152c203840f0812285c6eb8de11bbe018423a840112fa444c31a8ddd1bc61a5c49f9312a66b25cc3cb522b8d2e28ca65dc7570c6132de24684e68f2f118499a454b8222285c99f8de10a9609343cb8de30d2e018401e83c71656377c9628d011bba18d449fc99b1eca054413b8a331b2d1e5e889936f1bbd152e50b8111267e37846eb93771bbe48ac6f1824d0d2e00f41e38b270bee17ac8c3869708ba32ec65b817500e227bc429885518a62414244854b0f2e120c6ed8979127e049c3dd8d971a6e16d2915c24d007a43cc9158499234a32f465c847b010e3c143c780ff08ba00f4038885310aa23ac48284830b3a145426683f500a245c437a8ddd0b4a37929bbca17022237849b7c03d23e223a442e9288a67f285c0889313813636b2964c33506393e162658516942f0274088483f899a1442306c78f0a3104460888dd9107e18340928111142e3672734c5251cd128ce29492c8942f285c519883f0c1a04440998f849a73018469c4f859c1a381434b824104f60d3c9c1937e9a7311d42008b9f9eca07ec9674a33907e183409281111b3a3764088883f0c1a382c04391a508f60f1c0998a3313360214044805d270a2e7a519ce0b078e050c0ad82571c0e14a491c8089267e28ca69bc46b26152e7e7c28d391a6e03fc34c834f14ce295c7ec4a178222382a4f1c47902b6022a306c1111a9d078634b8f3f20aa4dfa0acc05f00ba00942e1815b0c1a11ec4f1853109b6165c4c187ef063a078439b861d142d044641f83c702222e7c203840f0812056409281331bbe375c6f08ddb00c211d4889918b1eca100498d8de326ee09dc31a90078d2e453a521d369238e01f20acca430812101c0928133200e4c4c030847513363d94200815903f60a5a99ac6970da94c4e1e3936ea00f290c20493351bfe01844cd8f651a0205648034a43881e10249d5840714864ebc09993b126254f0e50186b8a7630f1c34c91a113624dfa9d7cdfb2226386a989ce13222637e2521c133024a0f1c2b4918b2626290c6cd53aba66a444c6ff53a19e7e24b49b453818286266a9b4c5252687127c2a84a678b9a299a890c95f09052e7e41f8111173e37840998ddb024a365c29283c70d3244846ee845f0b3e4fb42415121a316375c22e9238973f44845cf936926854dde230845f2632462c70f5369878e0494099937726d24c6c9c0845f1f814e069e284611c3d4da67088df91fce01847b292cf26d207ec6805377826604948c5936fa63238046fc93b71b354d0e1e38dff1c52462c70e81331c2a4ce637590e912052e7e890933908f60f1c5cf8017008e45c48218277275e117c09993aa973f448499c8b9f08be0224889918b1eca09dc9bb4b9f826604948909339078e4d0c5cf93b1270238425cfd121267204cc9a181250ad22e7a99ccdff133604cc0a181511c2a369451f934aa2434ce49d0845d078e049409993c3278a448422e8e171b3e1a5c13d82410a524c2c4638d2f174e240c4b9800b11da120c9b78b2ea78b0f1c70f8da11c221a5c13d8525275a090469788df1206250400284830a9a0f629e1c3c708f2056c2e1917125f6014402f8297074216542cb84cd0a3a0fd489488eca74304cc23d933908ba0f1c9d09343002e011c8b8904304ee4ebc9d5d12127854d0e1e38125268644846cf8699261a240c24185a50dea38629a1c125078e) (q (ReplayFast.packedGroup 6 0x214c34b8e05256a524e2928e071b3a11e4a48c16303464e248df827706964ca6994808aa91f361412f869709723acca46c5e5138d4d666f48daf25ef026c6a5410d821a37a49ac92f6a91702941a7883b1152516aa3ec243203d4d6623383c91b66382c22b82670d3e01d400b80451b0a522470293591c0e11e498080851b3a050ca3e5489825a3674a43c243290b0b7c052834f28b649b645488ab14be2214529926d28b94bde6f49485290e353c702946910b6214c456825b08ce0f2436793070d3e50fca2d88c51b3a0d2c28e92f6a90f52146f48d4f04b650fca1454859bd204347058d851a9e09145df885720a6175c37e8e08a6ab058c9a4410d821a371a977c1a30d2e26c444a88ad0d6e06fc1b4945aa1e7367c80fc34f28b504366f485f926aa043409a825d0d2e119c70287c10d6e25749379372821b17e402186970792353c12f810d1c0a43cc038913110b6214c4d8901f18a50436a42825f00860f240958d9d00e2214c81c8c5321464bbc086548584be010c34b83c908f2381c03888531a6e50a2a41d4811bd50436a2d810d22e552069c28d98a6ab37a46e394811b0a17e434b824726aa34cc7025355848e068c2fc804305be06fc447903925ce0d3c9aa54819b0a17e434b8d4f04be271aa3fd36b282d51f62928ee100f951ee198820aa8f31f042ab50f98496502a7a7d0e9124e43e24b6c75b05e523be34b84670daa25ac4b688a711de3d3c892487f9096229c878887f224951de2f28adaa8eb091c916c6990be248b4241547382a20214a38c43b024151a601d9260a18b40444759469218951be5468b8aa8db0fcc2b686d298930b7c62445db8bb61aac38e862a927b222449e546b9736249aa33c69f10b6214c45688eb28cd51a60048b86a5a3118442d885310aa25cc462890525a21b4a4bac69f12ea428aa33c23300162e1a33ac40d0ce95196123824d1c95518e2f88c1ea8c329740db8a7aa8bf1cb43e954518be25142a2ec03f05be02d2a2dc1a325cd51662949255869e068c34f824324aa2e2aa2bc2df037d402e16f900b00e10a3612381bc83eb01ac14681f4a83f1f742c84d0f8496507a1a9c0a508c2239c46f88e520a625cc80891e110da241c5978797021e14b429580b5016e120c31d83530e9a16bc6875455a8aa3f7c2058fb2a8ab10242078fc8a27b11e489e53a580864e9288bc043222e428a1eed05307b921fe0d0887ea8a712f4256545184be513e34b89c69fd316ac7f4544d84e60b22a25c121027d5126038936f069e216c4298079115a4044a23c10f0226003ca22c42b046d50f62578496a4b314c49bb42158432085418e4a3f9e7e2394818886d093e28fc05293690286496405b543b91de22a20fcc1f503f20c729f8d43b27e250f2a21c41b0a25510698b8e110b4a3862046c0910119108e2118425142550fe0d192e0a87b35c4a1dc6fd286150e601e9033a0662a02a1bc87d01e92a063de8a808a27170c2894ecf88c23b3aa18d0eb286650c2a1ac2451b5550ce0488e0aa86343ac6b9542785a60b5c0eb54138b5a474a97bc16325ed4b2616992c8a1d700f4a1394131c1217bc1ed88e7136209348755413a84e09344a2803d282650be04d8db8a85b17047485427a84e4f6e126803d27b650ae3808e0ea85304ac6ce542781361bdc4a2824d007a36f434b93ab284b1c046df541f869e46fc007810ea82f1eec1d58378a807026c6df53bb812235da574cd6b011b02346d9494595d2500c7b28945267a2ba4a018f65128a4eec380940f9c1e10247015403a8062ba4146828f051225149dd940ea823389c2058e02a81f101c3569411261242c423a88dd133601849a9840102aa13743948655063a03fc38f872b07661fec70785cd0f1a0fec41c85650fb1500e3808ae9128a4eec34c828f04ee383c20383c70812380c71684752316266c03084011c42054431a8a331b51391e4ae86b2928b251437c8e472776093434c94029c8f1bdc4a2c03d049a2514723869916563892723c94527761c047164945a83e2ba4a0b92fb1eca09344a28ae925f600f4a11940f024e048c723540f807a508c1e3940ea83f2ba4a0b92fb1eca09344a2870115d24bec34b93bb284a048ca0f5425878e38849cd8da8a8471a5c595541b8a86112aa0bd3bb049a506ca1183b715d2505c0d7828904ee1a5c0ba82a1007a0f5415c82bd164e17942f78aed22e2509432c841f18422f7460a81e9217e0df41c18c0f0c2a3092a12cae9007a266c0a8936f1b45508e34b9403807a500c593541b849a1c04a0d5421a1d2470aa0fc03d078e38846c8826f23f238640938da8a83709dc9dd803d2836049c9238e18a83b4dbc651541b807a4dbc6d45419870642faa0bc03d282b4f849c354138bde1a6459354118812103c20383d5078e47dc6fe917b08ea266c7b2806108021a6470d815104ee0a3c31a8da314663892a07ce1b2736368a8bdd2fb051a170c0ad93cf22e2017c23c917aa77709349dd521186624842a06c9051096502e3dd93bca81309349e6517b81fe3c141d9917aa80f17e48d154058b4a120aa01c5ef1c4d3dce2fc85ef1ee550060a9937698cb204463253ff88da23129fec7b927794fee3db81dca7f32b8c87853f7812235d29fac0911ac54fce0ae85929c8f362c1378e1299bb391c79f49a599ba26929f8c0911c11) (ReplayFast.packedGroup 6 0x44fe34b83c910a644fc95a84791c0d44fe34b863908ce0f2442d885312e623ac62992b50daa2e1c2928e0704ee01446ce8163011530fe704863908ce0f243678a3b1e461a7c61f84fd09d624bc4938973118a4c1c369851d08f2507a5a1c04f168531e63d18c790dfa4f6c70550f98bca2cfa1eec3dd10ad40be47389b127da50aa805c6fd1c1531e609c87a31bd21bf47058bed1b0a00e4944885b1362093470293fd2855256e027844d07c920f645691248f47119c3d1840918f2402c6a28d411916323c6aa80410c7240bc6ab86970bde47c44ad88e711be414c4d88973108623ac48393c50da61b5433992e3268e1ffc1c687950fce07941988059107940be2048d55191e322c80e935d2621407634f86390082102423383c9120a242c48184371f8a25cc47583d907b6122436992e307e6128c2f3879b0ae6407245ec5ab117a3cfa805cc790f46351437e8d570812402c482884b0e0243e46ad500b88ce120c2d78c429d9b11e489f4ebd8a7a058c8ab4c798f460f5409c83eb1d7a107c04d803d081243ac1f586cf1b7636e431c869f1d9a36e431c840908ce0fac36785e524b60f6c47390530dfe1af44b989071b7e31e4369880126213b361328249184208ac32c86530c5a0c1c38f8b329d7b1e8c204809b20151e8e09c902f230a45646a58d55081a3af46ab840d009e32346a08c9100d63b3498893470b56354c6a884790a62113425c919f23fa4b543d181370c4e40ee056903a9d9b1a5c31c8467079224144858903110225cc47586d307e61f742668ba70a3a15cc6a984790b22166c2dd814302c6354403e8d429d7b323464882650c4a3c8c227849909723b346a886cd0b563af28acd185205e04e423383c90436352c027861f0dfa355c34f9159080e0f941f3844d09321c046a88d5b0b561ee47a791770aae354c292892f1a8626c49fe823915da4c028accd4b0dfa355c30f804f083a2fb41f387011aa212646ad85ab24a21ee48ac5185a05e351284ac44d143e013c8fe85e50c261ac45879184a05f026c09c8daf1af642546dd92d71b7240bc6da844d0972301c2f2824d289d40be206869708ce0f241268039177e27bc4298855118a241481752d78d2e35ec126803917da36d465b9424a12b32a465682651e4628ec22786250932101c25c8ecd0dfe36d47a286cd1d7b4c443da915897db187c914413997da04e41ea810d02723af484a92d7272a10240218d571a8235542fc93a5205a3b0c31c92d312b606c44728009030a21b405a53958812010c6aa92d326bb16bc9acc6ff1ab54b5e75e813908121bf46ab917d848e4e9284acd451d7b026c09c840900860f541f58d7b212a107c6dc85f51d8618e496993950012167447388df11ca210c475886d0ce60fcc3ba84cd0a3214440758ebca12b1024805d0eb199b1bf46dd413982722fb66e38dab0136351a4afd25112be4ff2293c53325ad12ce16f825d0f7651fa09cd359027212cc2938bed1af6351401f86fd1b72103437f8f452622241442a943500e12fb6259809b1aa216ac37e8d550c72103440bd311120a242c481897311d60fcc266846707921a7c7e290e90da614742928d530fba350c23c81630b3517a600d903a8a4f4d6409c84b30bd2350401f8d4505be12e44868d55081a113c367806b17da2414485890310d222044b9893b11d62e1c1f98009099a02ec2938d5308f214c42dd92d51f7a12b43e3917c8a4f103447583f3090e18e46478c8b0a8a119c1e485a7221e149c6a18537095a356c1d587df102e1b4c3bb869b212a12925f6d311268e16bc6a98bed1ab517a62a29359027212cc04d84b9121a36e420685e899931bfc6df45e9994e32ac2f48d7a94a74c046db44b38966294c6a28d571aa2091c2d58467199a120c482890b109643c42f88cc91aa9333634b83c9081a3554664892f2342354c23c87011ab64ff41da895d0a3a149481c94911a8533264d893fd18871c046ad4a538be600ec34b825f013635ec6da8cb728a236fc3808db88967310c6a28d411aae1134233825d05be12e452984b3120a212c87885e50be248a46aa44b3a68e120c6a9818925aa1ed425993bc94a712e416f825d007e101c2068eb31aaa1794878896112c6297c4498a53037e505c0078d5b26ba5172621c5f30076097c038885b136243c42f285f1245250ba2f9c09b1b7504e69ac8d4f291e17cc122948f1c161bf47048d4f1c0a36cc6c2846707921b3c5df885310b223ac8188c3f0272101c5c38051260e1a7ca338479118a09dc045852502c6367261fcccb199e01ac24c8ecd1d92381c23c8fbd0a3a1bfc2a885ad1c1d04e66a78d851c0a2efc42d88ad10a6523c705844f07921b3c1f1801b02724c1c29e816328b60d2c090490d889e107430b83e08be7382c61f84b91c16361416f8c43083a33346648d850a8a38242f4c2df04b600ec23383c928d2214c42b88eb14be2e1c1f9800b0012016480580bb0bd217cc24384a5121a42044bc852709a9310e1f586cf1d66185c310925b1c120bcc31c8c42a65311e4a2d90a306960d3c13b8d9d02c64ca261fcdb31b0a332c66783eb0d9e101c25c8eb30c2e1884307925b1c122c3c31c84ad1c1e091417982df075630241628c3ea91f353c6c283c904be2efc4298c53292a523ca28841d1c11525628e8d851a9e097c5df885b115a))) (q (ReplayFast.packedGroup 6 0xb8470985ab223e4e8470d93011b450b8609694871b450a0e11c82671c4617d49f2420788ce37346598caf1afa373c891840d203a120c2d786ff1ba5080e08883530f4604e423383f10406362c123840d0be251d487885ab12ba361c81c812d28b60d3c6bc420382721e8c1a9811107e20f6c10190b302721e8c1a9811107b60fc4101846707d6091c103813b21a6327c7088e130b4e51d2103c2470d5a107c1e18def142e518a101c203080e103495b8dee8407091c0d18545007e1a5c23383c9025a315c64d86390be2458c4ba90f1040e080c141895d12c240e44758925118a0f2c44992e705a22e1c1f9932b037e1e7c02c848b11920b841aa852e9937091ca428da298af091c2d3934f245a368a50bc6ad083e0f0c6f785f128ea06241628c5687e30f6c34b8467079237346be8dc3142e18e4206904d025a08e46ca88ef014a4d3c1a782771b9611e48218acb00a2050c5c390fd021d0f6e20483db1fd20fc2088c1390222407c64d914ca2fb36348accf391b0145361e4914d209a1bf46f8514da29a099c6f8813b21a638747a787bd25ad45366f58f391c29448e6e18f391b9d326e80f8c9b0f46102423391590222407c37e8e14a03f04441a987a302721a5c1ed8a17203e361c6c082470276281c8698d88a03f04e41a981110d2e1e8c1ed901f142e42ce20390b3209a22c411c85e521e2258444990d7807e068ca2b50b38d2e119c1e49483048e42cc23c853d2299407e09c87a306a6044423390d71b0e407c6be50d787b61a5c50b84670276435c82690d3047200fc2339123193f16ac64f51239c224d1c20e890b1162179497750d79bd6407e2d58247193f1f049bc8482942f370c6e4904d047204ec8698a071b950f6e20483db07e345f46be43db8812119c8ac917d1b9104461a987a302720444204901f07b6327c50b842b1dea102409683f0993f102434b812d1dea0fc601f846707923664121934f22ae37b402883f108f2435c4ba4a17942e326e37e8d8c942f448c09692552305044609c8353142e35f408883db9dea3602088c2430d3e326c64f84670792010c0968d79069e516c45488ad20a6231c1ed83d90bf617b40884a17942e04e41a9812d2246521c8c1c6fd1b49448e37e8dce942f04e43d183531fd204b48918905114e407c50b8ef51b31448e7f48467090616bc77a90f58e0237d280fcef51b853fa634b845508ce0f240968fe9120a212c21b91e3205a12646ca824b269e4ef487a8dca9fd304b422a8483268e16740c2817f049601049d28dcb1b2a14c4052834f021e221c44189b114be448c9de4a1784ba407a1a9c7a30272415c4bb90fb08aa0d4c50b8d7b1fd210246d74fe99b760f246da8db91b5e32ac65385ef203a3cfc47388df1362460a50bc3531af604e41a9897708aa43ec3d18db51b5e1024922942486a704e44bb8455086610bc87d90570f460d4c23383c91b0236346c384090d2e16ac24189051206475447593ad1b1235e450b9301099a01441fa4353827225dc22a8433085e43ec82b87a31fd20d4c589c409081a37ba1a9c3531be222f470a435388ce0f2458983530b56120c4828903086e3cfc91743538d2e119c1e48deb1c26334466a8d9f0082508c80e80a5269e47c498888df030a05fc8088353045a043a589cb130b56120c48284371e7e4532589cdeb1c2601045894fe9827225dc22a8433085e43ec82b87a307923fa42048deb1be245346cc922f0e02149449383b51be9453634f8deb0f82092c85993bd02c64bfc4ae8acb069640e48a64fe982721e8c82b897708aa43ec7f48df11c2a491496bc7011c553fa609c87a312ee115423386971fd204ea917cdeb275a36628f5c5af0b5638628acc5ab245d3fa64bb8455086610bc87d8263008e092c7f4930102c64bfc50b805115960d2c2668277046a50ec1fa4fe9849642cc7f4804127b13fa610d8aed03b6410c0d0827704661c044568fe925d542ce6f58a071bd91e8e6c28db30f4604e48598e05021a1a7c826823904ce382c09d90d3140e381a859cdb30f4642cc09c51578346522a859d4891b8d40be24c921a9f3f10744584ef58972107490d410d821a371a3d1c13920ae43ec3d18ef91dea361277cc3eb21653bd66f48e0b00823824589c24b28451e8e6c28db30f46179409c897708aa10cc21790fb20ae0f2477a8f9f1f321a5c58987011f464fb44ae903918a61494789816325fe2b2c1a5824b22993bd64bb845520ae382c702902f17652c4e1e48f9b0f823d3a50bc16318f24bfa3d1c13904c6086c4bb845520ae0f245768701142e3be476b8ef31dee1ee47a787a31de9285e6d983eb0272086c023806b04c63ee45768a170d9e25dc217904316be1c040ed81a9010a509c23383c922ae101c349876d0f1e4374589869f26c5455e09c897708aa43ec82b8e0b1bd2381470787b928251e8e980813a82731e8c09c8d4e815b02b4a1e4c79a0ee166a09cc7a302720fac3678c791b66382431c91571bd2107c85890eb1c1609948ac925b230b092461051598dfe09943678e0f0756092460a8c21058e196432981d9060e47aa8abcd8522ae38148ae8b4321f2382a8abce090c7200e461f8e0b22ae101c87c804f07ca1664217843325121a5c23383c910b6214c4b98c53256a1b4c2928e070fba36740b1859709d2166a8abc0392512) (q (ReplayFast.packedGroup 6 0x50140d4c90510aa51a202dd0f10506259a02ccdb31b72103431c80591b6a00041a98dba8003119c13092470f8200049de835f07ed01666d98db9081a18e46538cab08ce0f2456d915d0bca36ec34b852f12ba2584475892523c224cc5c383f30f2e1b4c24585730cea19cc02d8059071a13541989040821b002c1f58db31a8a36bc0868dbb016e059420f8db9081a18e41f586cf035236ac2eb88e905072174a3441a980961e7a0b2c00b199a002c6a28db3016e0fac0868daf07e2187c6d5803b248e081c6da410d82ca43aa017c44f2289002e05b84670792002c09a8045221600bc87d904d025208e4086828308a21a5c2608f012436179420386b3035225746e4903921e506a62338c9e82734eb4481410d9c0a382c9c28d9c805f002c05b8045221604d4233802f03522c4c0868e150b56120c481926f02523692086cb1308ce04346f58e13049604e20d4c045221604d423381a91be2385420481291b4a49bc481925125ad0a0e022910b0d3e04d470a81291b4a14941a788e1229622bc00792e6835304d423383c90352102409494828353043409a824b0e0247ac70c940d090500be00580b7008a442c09a846707923814705938526e5002e05b800b005e101c0d4840d0506026c6aa42838792026c4ef8d5120e60fc46ab861f1a8e091c34b83f10bca1acc4ae93ad1a860fc42f286b312ba40e430f8d47228a10cc2178a072922354a0d4c40713be01346a78e050352382431c90730982382c1f183e7085e1794126869708ce0f24359895d124a314c95e86d50a4a381c13b937d1b3906a602681a91c16113c88141a9849a1a5c4ef8e0507e2179430f8dc7007601c442d89b10f821ada017c00b016e00bc141809b035114be56d85e504c243c20d4cd550c7214bc0d48d508a5f355429786771aae45741218d468cef3554125852f95b6179431c8c8d192214bc6ab860f0c4207d45878d5328a6169c6ad867712164c4233bc973243114be31c84670d2e43c44ae89b111d624944858b870daa4d1c0288277271e354a141c09b0cee119c1038d51021b092c64f402f801602dc6a7802f1c12043470282831c1630fc2278dc71e0209146a78e05007601c442d88ad10a60f246658ccf0d9e4c1c89d93288507093489f86970c72119c0388001170e23e4478851f0a4a25cc7038d9d0daa11e40b1916a821b38246658adb0bca04346e3803b0506382c0fa8e0704b601c442990c528510a0e01d869704be26f2086cadb0bca189470582610d2e1acc4ae896711d621745c3800100e100be6a7800b016e00bc702810d1b8e402c01d83c90d2e097c038885b10a622b462992bd0a3a524a086c61f07e100be141800b801600bc5898ef8805f002c017810d013635546a88639035316ac40b410d87d6002c20f80b70d9e353c0868de91c12012c3d1400b87d606a4837809b07d606a4837802f1bd200f4124807110b6214c42e88ad127623ac702846707921b3c983869f08f2238428e85251b3a058c997834b20ee4b9c11a859b0b2e002c266859d0b820fe470786d10f7a0eac40a41a9805e14bc0d446778dfa355a297c09b1aa21bf46ab824b12be310a0d4c0b70792353c6678ccb1c0a04346f490eb007a012c10d8e0b04ca18640ed8249284200cc0d48e06805f02dc297802f162619dc97b8b1307d6107c04d8d471aaa175c02186390bea4b4c47388df0b3a210c475867307e612f43ba883e8cef02dc017852f0136012c1f5841f0a8a02c43678d4b1aaa18e4535823904562a9437f8d5b0b5e4c44482890b120610dc4b9884311d6486433b92e307e631dc00080590eee24641ec4aa58496355a535cd550c720fac36781391aae09941158c208273508c2a5800127162572017c0b70a5e1bf4017809b1aad00be1f5802f027229ac55290eb04be370a552c2471a8d29ae04d8d4b274a351a50bc40921d504e604d906e805f026c34b846707923244646812b1a860d3c0888d53227a11e410d804b097a285c766813905ca00bc5354a17a27a11e4011805f14d64374991831c91ef502c621452f816e0fac3678d4f021a37a4025852f2162107c70487a3a1d618e4705879f84ca4614115c22b24b618b40ed452fa01600f4130807110b626c4a05942a83eb01ac23c81f487e30134260841d07cd0f6e1218e668797050c5e443558f6a42e21a9c625089e3c02141c0b7040f10744ef41a9a27a06a20fac5310b76288c10341a988f2012c99881db15da3ee40d481f521bd081e2988453097a02ac96a87cf154904e610d8b4b20860b94082878f056e0d22088c5291dc24c1205bc1390f460d4c05b81111b76099c8268daf081236ac6bd81a305be090c81485f504071bf46dc4111816e0d4c09c8dab0346091c6d58d7b007e0b7c08885e50be217e46dc8f9f1b5d04468788897037d02de1a987a3027204441018207016e0d54206828322f90d566f78f391c450a0e1e48283209a08e4133869f290a369409690d31c2a3874170d1d5120a1baa141c467079237c434f845704ce01d400b82831bd616ac988890523aa23dc6f6852526023662141c12d290e366205bc409008602dc6c68d8b25a616bc37f8d90816f010c20482830c723b0c2fa85d725a60614004805911ce237c47285af0b4e210c475886d0ce60fcc05a80b7243a21244ac42838506388c22b8075002e) (ReplayFast.packedGroup 6 0x48c24adc73519be005411982d314ce09948fb8a6b083e01848c589bd1336256c66c804b0286328c64e8249157929ae379872919c60c0c188830d061e269441f8cc50c72461241fc06108ea100239acc8d0e6a1c8c1198015025e337c41f84cb20ae32fc16a82d3193a32c4669812505be127c651834f186920fe0998232802b08cc00a883f191a04bc64e483f802a08cc04e809119be32e464a8c9d0262013466989bd198a1174124883f196251a44298a6b0246328a535d01124fa49bc23d8ce2802b005404e80911972325412482d9807208cc16c8127194650741a7827705364bec2948cd885b300e41198cd3177e214c8088a6b19460b640a88cd9156a266c6718cc5154b0f2405b4a6b99a60294906401599be08cc64688e9102e04cc82680511962049411c81a3007e334c651834f0029258605281a31076220c9064015814a10a400a8b8e85b314f416a82d912c1299e132821b0c320762513c2052285277e0208c9c937b01ac16b82d9079e49fa4cac6a108a6464a30bc44f0c2d25be20e8a268c2f185c20c83e492c3054c090495b85aa0b64a3949398cae1bb249bc6c90c6108ce8118232902f01241348816846708cc64a8095195117761b491be8af3224c0dd4233997224dc2ee8ca919be415c8858cb1002e01240228ac7197e32742bc8ce31eca09dc34f81a305aa090ca428233194622ac245812d206233649a68cd2926f32a404d8c8c8bbb1ab465c85dd196224ce399872305ae0b4c131804721f61e8c31481de8bbb24cc65f85f90e661c8c35681af0c6232a4123869905aa0b4c2ee8cd3025a04d46518c9d069e0b7c61c45dd997e17e402187c10bba468c66c91f7258a420a499cca90d320b544748061198a0f2422e893319a64e14651848b26b63362499c061198a0f240288247034604b409a8ca3193a24661a7803f014a23c680091be91d301a41e6804913ed21fe260921a8f47098c02387a290871024a18483f84ca205e16b82d30c4a077a40ac41d20191e8e10d94268f3f0b5c16990fe8eef12644864677a10632fa2bec4531ffd15e6671800b1989122e29e92fe88b30b541698459091631541b08c4689170b54169836506de30da22cc2d505a630f4626836918c104e601e824900e24b84429800f2022483205bc2492841029e053848b015300040b240a7891602dc03080a9014e15e48af8d550d5a1b3c6a583c7081e19dc22c8d510afa16ac6a18139262119de646806108ea237436784df0b7612f420292151d9a04144ca85148af3026c24540a78152122c05b86cf0136029c34b8d4b1aa635541e3840f268e24144818d371a8604ac8ea8d508a5f37b42078e1a8153018423a848b08c202dc34b86770832277c2008635013602a49d98d511a8614944cd8f65028609dc3cb914f12d600449c940a9816e122c33b809b00c211d420c84010c96191c9a984cd13be0f3c035804d13ee237423086970a5e354c6a8851f0af2350c05480351eca4c0c93c8277035a087c1728935049621fa33bc061222219da2bec163269215f4556872b17a919de05b848b0136352c6a983c70cee354420d847508c21a5c9a984cd1336050c8a446779aa6169c23086971a960f1c6a9847508364d4c2668fbf0256350a245c001091637da33ac5e51cde159a245c0b70916353a053c04d00c211d41e7806b0982105c1f380a70801122e03086750916457c6f4448b80c2444424546759c0e19d433b8b571c0919de1308697246a249c49892b510ba001c038467584c237a401e807110b626c40fa854b1c1e1c04704467392ba249c35985510bca12641f345798b46051c7df857900224e4c49a45dda46a1f0412e8b068afb11d41e7806b0a7a058c9a492dd0895122e98490ea814f497478b8b6f006a0c4c0538aac83eb0984a0540b78002122c0b280b700c2457c0fa410d883204320fac48b016e07d40308475082e100431a84610136354c2d3857d1aa2147c7b2927904ee4cd449c457d88ea105c9a984e300c2100435686cf09722c8c7598d470bca176433c8f170c560c1c3a881090a36171c2598d5a8a5f16ac2d38e808917361424580b70002353c6fb806122be00046fb805b10b240c470494511b8e381c26a8e051d92126420b90f90b3113560278e70898f177432a448b816e00046a78df7083211d403084010c6a131c702848b22be381a245c48b2855131e0008df7083204346e3825f1b0a1a5ca4692288917147c23586970fbe0ed43698925124d043630f895a816f000405b810d25ee122c6a08d8b081e43aa245c1650082118434b847500c2026c6aa840f23e2239c8298973120e3d949a382771aa64efc36a410d816e000408641f581363502086c10d02cb026c6a6410d88c21a5c030809b021a3d9413b8165121625cc53386d482cb4d1c9628d52821b018423a84610d2e101c9a98401099a18d49628d530b4e266c7b2814304ee1b544b789370afa1f7c62140b7816e36146a78de91c1217bc59f40b79a9e4f6c6f4405b80724a22000c3c9016e002c0008135008a442c6d98db51b76092c3e093d52779016601d825f0be24fe2000c10d001636cc0b28db9081a18e46a280b708ce01646d5943500b636d400094691b76215448284830dfe3d1202dcdb31b7210346548cad08ce131c56d85e500b636ec307862103ea2c3c6db84ad1b7e)))) (q (q (ReplayFast.packedGroup 6 0xc348a9847b158e2ad414787f7002e018409986570dda10d403a82c5031e510422c535d8dee1bbc9958cb91996025c64a808126a732fc9a4d04d267f25bc13653358a524592995ccb919960274646458f8b1e0e8c07387f70e5a139a83ec38b01a22d1a685c62120f933ae6858ceaa6531ecc55053258dda1c2a778cef10c614c8e38586190e114c861c982bf07814c4e19886710f014ac631792b107c54c2e1cb87f69fa72ba47e9530988f24bda8fac0812119347604e8d5a9a173474681809d1a153e967d2933d23e9421e12b9086a60f0fbc7bb4a47930e1e0238ad1b7148e16e2252c98d130e252c16586030e2a1292881d103222a376268ec0990136347212ac255210d33be042908c99d7339c675809f19dd4c0e2c2908ca5ff10c422186cca5ef017c0424e358132024c71a527b858e42327c4c571071e4a6279ac43924f53b166a2911522063cc25dbc44f176d1dee402877a9d4f0a8c9074e939d4e3a4c04980971e953a4e762809f1d253a9e79a8ea7012a3e22428c65d0cae2faa3bdc77b10a24a5a58dc19d16354bbe6b680971c094bb66ce80971abd10be21784330b2d428614a90a1052d4bae2ef862d0836196a973c24926dd4b96032847327bd4b8e22a8976a41f07949084bbb83ca51ec198873f241d2ba65dd8ae8a4eb00046d84fd39a7e353c04a8d4481f715d407d4c87879a300e35e862897fb065c19c80c302112fae5fe8bea97ff030c93a4bfd97fa1984337866b18052ff65fe86650cd22ffa5fecbfd0ce2321a7d2d33d1bdd3a0e7e98e831f76210c7d250afa8f642bc3bd52e180be0a240414ead8072491a27cc4f91cbb397404e8eac89f3394c7bc80911d3d07c627c840109cd07b60f881eca05f1bac2a88407205d4b76266893ca1df149431b859f21dd4b5e370829696b71aa422541fd87fa0ffc2ec81fd0e6e3c5c2a086a916b54b4e2d291648807137c4be937702ba100a961c49f2381100e201903f0c1b03fc3065127914e44a413d8013224d23360e48faa8af30d0c34882bd045107b60f6803486eb068c1a78c5706ea0aa42bc88cca5471a64929529f878e43a27f9c03d1fe548560f7829ca05701ac23d902a972716ec29884df12fa4ddc90a806380c62e4a941c5630fb549fe6e48e13040a376a546c34f27ba068c54691be96ff0a145bf4f0b869e3c2a833cdef0be2370a630c71d20cd311e623836118c14956398872b0a85492e34c81a30d6e298c11b522f86664a8a916c043280d2f1e38e872b0c612b4e5e38ad28bc300cc0d687310e561784a0d4bc782fa060c5e34f27869e3c9a910c1f70bbe06b290bc1b71b994066189830504410a361468897203141f61e6913b20f924c65098930a3e3137c23881030b8602ac20d9111288634f428c84c30c8e1e3c39b903f0a764fca35dc7c70d761f3c96151eb8d4211dc7de51e7942623828f1c5c30a7a500249ec07d127a4b7a899c049206a114423b9132a3bb249c76451d5949e2d2a8e3cb8b238e4da28d1c4bb25a946162199133879a44cc3055035886a40d20e8c29303a1460e2a0853f0c3545f6136904ca2d7079415482109f570cdc94f4f739fda3dcc7d54f6f83de3dba8b1c67f2369453616983370639452633e8f16a11720847df4c3386e60dac619443d887610f43d95087a116421a8a2c36306e20db461d5143879a183c7e64ef9900e3be2005c175001544fe1e4930aa22b027499f5103813a4c4a87fc18d275143f603692e4955b23745564fc587923f1250dc46f14352f5611d928281c318440704933a0ae24ca3a6c74d17a902b629980aca19714e48654d0180c23402879c4792649341e1198d069a77005469d4b6388d62d8a86fc471222925c62358970a18b11ac92548f988ce23e23d4c7a9089542ce20b81030982144a858c4f50b35420e29e81630925412623d9041810e46947824c538792314a30bc0490c2d03860d5864d01c140d6354860aa0471cc4315501f8d8222c280ec6131d95403636e9220a0171af48764a3f808228fa800c71d0fed276e169833713b53fa681a8bbe96ff49c45bf8fe89da310cc21791e723ba3b427f4c6390d2e119c36a4fbf8dc20e843fa4f5d84c23d7247fc8ff1be13ee61c9839f033d3e7e1cf829c9edf0e7c9764ef98ffe20146304ee185760cf446a4e4d9cb6015c71743dd807a0f72479c8f31c990f761ee807091ff097c12c8f5284a737c472982531c9523ce2f785f51c9d1b964799048898f0af447f41fb8dca07ec2634ec389ce1452759c5e524253a0688388b09cdf17647654d37a602058c245805f26822b2a666c69726fd32a68af8c9f802e39c264dc1630b2d2be657c8b4a98ef17042244c57869e04544658374987f07dc2ef8656987308ec9b24c3581a248fc90b4bd5864a02cc1714b878ed2174c9da449184aa096c7a940dd81b6037404240e18d46178a05fc0e1023202fc2484b4b879a11348c94585a0860e7c042457f8b0a15fc2254b138c4a013c0ed4aad88ea4c82249c47726bd038e24980e3015d284e44488af142529ae07f815d1ede4dda533c3910f65256e4ae8005207246fa3cfc04f04361e7a39ac0911929005639a8091192a1cd404e801519710b6621c9042802b005465f8735007a08cc4ad8cb1048a068c16c8c9d02465074651834f28d209dca1f885325f6338c66c847b0a52) (q (ReplayFast.packedGroup 6 0xdfc0f2832920b11806300870f0c0d06f602181bc92ff421c12ac25512fe393a641c0791825318e1998c34983b132c28d4c1998323072616c52504ba4f0c2a94b93a3b62e4a4dec1ef13790c4608184c106210ff63b9877107f9149e29392fc8c37186c91444c5889a14cc29a861b07c2131461644038b9214c42014c2d8876111458786470bc600942004c2b990632144068c62985319349eb4c1b86120c140b8451986860d1428c4c199852306c3ff8c189853201c4018c28983b30b460e880d1855341e89d91ea99fb0cd419e81dc99f71a6412386b299f310c400f807499e7228c10747c38f861f245504cf184d24a3c83b9335165933b6472903111ce26c43e0855508561ac2674c51f0f72403a672c75b05dd17ee11d85fa99c70294292849f1e7e237c472901110da40c48e44cdf86260c141144cdb83d61b444b441f18e7a481a06fc0df03e133660f282a70415331628f846b22ed2cae2078b2a997f147c9ff4cb98b3e147c8b24a6b94d61462658c2b92085328e527875715ad32768818d488b33187c20e8598887b14ec3f5843d0b2d323624c8b0299130cf49904c718b0a0a5a625c8b1203a486a61dc417147530be2c2816c8ca30194328840096072c0c24148fb8c7217ee13d89748ab718e413d88ee8a8f11ec2ad44898812118402183c704f62f5434f89751872445c45488ad114e18ec2fd9053121625ac1ec84830dae12242a3856b0f3623ea60bc6990496238a2adc5610ab6159456b48498e7e03ec424877e98130d043c849f78e7e121c46749bd873e4e324d2c33b0eaa2ccc947499f890e02cc255495f8e9a430c17b494d8a7616421c7c575071e03ec94c891f133d24ce3aa92908237046c1ab48b98e7a1e023fdc1b90ff5211616083be8ff71d243a68603129622e207bc0d501ed1e8e3a581b7129a083a3cfc7c127791cce22a86251e4645a42b292c08e531264759467788c6118471d462b8d3e119c47044598d2e11bc470443584960d7a210c3c70f82108466e435f834617e434c902d245a40a4473836925450c4620e8a88861f170494043038286472a16bc34f18750b560ca808480cf0c4416b82d51a3e092c03342d780ce08ec18186ad002a0b5c68b430380ce090469d42d780ce0b5c3569057002a08fc67642d780ce0b5c12c8cde85af0c0c033823905ae0b4c1af8689061e077a1afc06704720b5c16981d7061f011c1208cf086070c440338239061e0c0c11487330e460b5c16981d703b2013c314431185aa34ec188806704ba32c2188c2d51a76019c499824d19190b563568c0080cf300465c8ce300ce0c441af82d5199610d43808c8d196200ec9e68ce4886b118411988e9024a04bc21a8051079232c464e8ca3007e455a21ac04911d204940978133137a014467e8cfb1a5a34542148844876f11e42df815b145d0b561af8cb906221c040338ce305aa0edc65f8001086a10246654435999625149d28d1b19d2257c0998d18876f34ac6908d150cee4e9216accb900ce0c443808f65057e0ae4356872f0e460b5416987d318090d7e65c83110f461e7c6718067134a32fc4a28c8c8623332c1db83cd00ce32e418882b91eca01ac6718cdb198a10d40278cd913ee179402890f106be4aca21ac6ad1972019c18882c5057210d438183b704661cbc18692fb0ff609cc399872f0e46098c2288049026618ac1f283e90fb2140c2e68838876f1ab421a806719720c4415c8f650e52338c399872f0e460c343148ccb0cee107c119845925f6098c3fd8c8918ea31c43688c2e86231ab465c84350e5e1c8c16a82d30e060c446658459046604cc1db87d9180911668fb8458934b029c6834311861e0c341818311134a10d40338ccb18963022608c5e521e1302635684350e0632e411983b70e52338c16a82d3198a18e46088c0906c2305a625c72913bf105c41f47358cc6485a033c0671995116665f90eb1919019e6718cb90e661c8c119801500ce116409789331de21cd438091f7197e277ca0a4735846624cc0978cbf002a1cd42fc8cb08e6b005435687230e5e1f4c1698cb119ca32743dd82df1895019e65c8cf300ce1e7c658406799e600543568cb90e661c8c39a80670c5643ec22c406780ce33a466cc04f19b20b0c9994067861e0c444748eb900cd33ce0d780150d5a338c230823319721ccc391936308b204cc0928eb90bca18ac878870112ba4d9467c926f19e54d9667180150d5a10d4381841911621794878895d207233d29b1c30f0622019c4748458a6bf015c9594ce3886a338a9aec5a325bd4d4e89f8852a66b1ffc59a4d299406155a688c6c50ffe2cc265ccccb1972344404b8c949a2310d466580150d5a1c1c040932b002a1ab49a94cd9809e4e7a644d3e11a2234a2632c665174910d621a86f90de234ec9958ccb197208cc04b8c950102049465f8ca311d204cc0308cd30112309e214938498030054665443599964d74399872f061e0c34181831104660054356870d086a11648a9847b158e2ad414787f700c2054432b86ed0d2a33944d28cd9198a4c5465185a50792103499a4459992a02446464435a6ba0054356870d06061c8c3c887330e5e0c3c18683111266089c31587d3086a325467289a51962118c3dd85f1184e300464482c50ce23194a3a4435802a1ab4391872f0e1a08cc3e98733061e) (ReplayFast.packedGroup 6 0x3f8e1e7941119b23f7c1af847f07a63f8c3798653169218e47b98fe49fc73dcc7f1500f879e0f3420f4cd999b23fac80783cf281e43aa843c881114e343a83ec34f288d40f69b4903d02f601f2831c441087242c42cb500f88fe37947f5900b813236fa7f5c35f1ab53f7e1e78e029eeb1d6c0ee4cb1804e10e46584f73a806356a1afc35f1c1d341e3b082f286bf007c6838de52216341c6f28431079a007c1e7807512ee08e46fa8dd3281e0d7c7154f719ee20d8c1b28a869ee329941b58b309d7329745328367158929761b1836114b93a3e4df8363135d39463b8831706361dbc14a86ec9c4f025c6b04d0788fe027c6df4ce3801e06ea23fc3cd1bea341c6f28431079a007c1e78e8f08fe389c099807512ee442c3ed823919c6107c1e683c316a22d143e08f730bea3dd2713cd5b08fe3a3c7288e27079e0f4c32983cd083e2d2470186391c5939467078d071bca009c56393ba99c73fac1af8f7088ff3a3c23f812f19c511fe23f865d1a0e379474793f11ab511fe32e8e8f1a0e37940ba843107a600cc00f802708720f3c8b8858520862b1c3fc82770512196c75c82b9057a0afc03a847f03b61a1c5aa8a3516922c540f48383235d11fe715894508fe39420acc0ff02b13ae668386fd1bc9341e1e68df51d72341c0978d909a0f341c6ad4eb99a0e356c0588e8f19c704cc0928ce286eb0d3c0d1837505660aac0dd8115822a223a747c3cd079e503c6fa4d0b8ad2139a683c09d1c1d338e6c88da91936386266cc3cd1be9326e0208ce296b711e4035853b16b531fe2278d0a8ba30c242e84c7d88f646940438acb25f605444b2925512710f8622684b9082e0f8263dc06d0a6e15f263ac72128bd31a6064856698cf117ca024c5d9c2e35b45638dda98a302446b6401b802e006c26e849708760ffa416c82d1811311629c924c98633df45f8c2791d692f5e3b68510979f341c22783e497070cac85b83ac96a74a3c0664b4f8c5e09943144b17a43622c424c85e527861552470c3c711c12bc6362882b0fb526f62338b82921f0d0c4de48198f421d3c40c87d2911715945d74845867a0b1c42347a390620cd43c2c2bf11a91c4e3d387d88d932adc4068ab28cfb206c5bd46338a7a11e464d45d98cfa496a255c0db0746161c0b6812b0b9d03c6192874b036e19bc17187a311760bfc54c80f0891b0e541c98aca86731cfc3c042fd81a20e045a342fb865e1cf4336878085e3121c07b890f09550b761c982bb0781082637e87da83db245443e80f283a703cc8538208838f20d4145419182fe01e474741819b9a09947ef414d81aa0bda084c75118ea1d54622875318ce1d3c63f871d0f0a1e240848bcf030231741b98369184a31441c8835b077a0b045eb817517e205340db895e82131d54622874f18fe04241b78c5c82131d4c6338755188a06445eb874f18fe1e143c3850d18de153427d8c690e7205348fd92af123e1dac1668109032e30c41c582dd06e60c0461281e5108a2fc20c8c7850f121d54622874f18fe060462e839503220dcc5788c2483031d3c63f875506de31120a6c0d101ae2f3c27d8c6882131edc622876d07260d0460487230e3e1d4c3a88c6702122fc415d81ef07820c7411180ff02ea033c0d7895f179d042663a8c45040206dc0848dcd03b20adc46a41098cc646d463d40c398fa317406080c318fe03662b1882f2139032e3648b16818f060c07940c3865a20341b78365188a31440618bcf018e2fc419b924f0392032484b8c670e3a4aa41ad898f17ae2a6406540c7865a031c63a875f03aa0bcc0648c672552263c54c811b17ae032e0688179169d031e19692ad130a264444588db018e0c1c18280cb1862046c5eb9065070203440bc810b075a053415080770529032e1bf82a7075a05e408d8bd6818f4ab44c888db131e2a644c690db0cda0cb40638c3106fe0a9c66c83ad035e05e484b8bd70e3a0d6a063c32d02360e645eb834701a205e438e80ca81872d545a981990672030c5ff81d3038e036408440c198fa31741968181188a03044c690db018e0ce40f68c25225631d445f8c7f06ca3144061889f249e2ffc38e8bf1035e19b466c90e51861089e17d820e83db031c0c08c4518ba0dc445f8c7e818f031c5f88c6f18ba2f3c0c38c7d03023114060899111b6263c54c8811065a0acc1d682fd01f1031e6378c5d179e061c63e8181188a03044c78a99066e031c0e48c25065a0dc475c8c7f17ae1d6c06880cb969e0bba063c181188a0cdc84b87610a35030662e8c6f10220cb45aa8b531d3a319c0638bcf030e1dfc3c1873d0cba31d42468bf105e20cdc0e780c1019607b4113448d865a1dfc39e8c750e7631fc3c1865d0e261d8416987650cce31ec3b8900d0bb230c4805863303aa03546128c69091a08b48078736818f31741968c6f10223a740638c66830331746378c7d10220cb41b7836118fe31447bd839b18622f5c0c0921d1322236c72750598aca418a75cc3711d7231fa816c46126a1407606a895ea01f1e9c6284eb986c60e6c6284e4f85560dfc1d642c1867a0b041dd4a85832e2a1271dc33d05820ee269dc2f505f60eb45cb92ac9a5b07a4334820e9a431a648b24d1f8ed60c0448f8ffc9a37427c0454d198ed207ac83e4d17a77218fa68ac0d1247d26d68ce89b501e9321619a83ba8c0f))) (q (q (ReplayFast.packedGroup 6 0xf3c5d88ba51506194c0f986dd149a076c55981b305463d4a263c9c10d7a1b1403382ad0cba38bc221843107a600cc00f802d08720f3c75a866d098e1dbc3d08a5b2126077c8b491af8db6194a8b4c431079a007c7258a7e898f1af4362835f22c6201c86191691492131c79a870a898f0cf4019801f0f46077c263516987a60f3c32b904f860e413a8b1c3d3079e2ee40f98a54a1870f4c1e78b2903e628c275ac6bd06be0f4c1e78ba10ca6195c36d830706262eb41dd8807164927063c882ad0cba0d7c1e983cd079e270475a86530db6458c861866f0ce22e928b1c3cf0cba0f4c71782ad0f22270475a86530dba0f34360916315662a0c1518f771ef210348078b4ca2c70f3c32e83d3055a1e444e08eb50ca61b6c1af83cd0ce2430a75ac65d079a0f3c75a49c18f220ab432e8e2f06be27045d88e4d176a29243ff880b067a2ee45c888478336211a4e0c3d3079e27043294c8987a60f3c5d081f3148927061e983cf03e61b6c5268a510ffe29523c8c65d1c5e0d7c1e983cf1912194c0f9865722c61b6c4e08307062626243c89169077646ba8e5c41f16a146be5988a31164a2cd43378801162a142459051698cba1edc00f803303ba0d7c1e68e5d22d22ea455b82a71ea606dc573516986be203c4018b9d175a142433781089cbb29444018a54991319743db82ad15ba3224362874f14fe20b41b68b28991319743db82ad15ba0d7c5da874719122ee44008b910a1a13fc27989d516ca39745be4c89855a2ed432e8e2f1912208c5944c898f6e0dbc56e42e38ede1e8455042ad99120ab432e82e325fe26b48078c64a2572cb432f8b2485c70ab464486350cba38bc1af86c505c6197c5d4880d0e1646d459242e3855a45a40e486c5235e0b8c427cbbd06de2b82171d1af055a45a40e486c519120b8c5d4860586de2b62171c65d055a1ba439c91af1c5e1c2c8b481c904d21b140d78c890d5a0f3401384390cc2174c302894f109e44ac17151c986de2b22171c65d0dd21d4c39c835f05c63f8c4018b5485c70d7c284850f08fe0c841b782e316da02cc4ee51af8c6a0ab48b4865d1c5e1c2c8da81c9035e32245968b250cc2174c8d751b59dc222dc79a51af9c5e1ab422184390dd21ce43a98605129e213c8d788231dc21bb28d7cac5162a2c643a6850f137d3f8e5d4866116a12116422833d26421bb2632cfe318ca2d127f1c6611fc545a6717865d044a0ab289dcb390cc22d82775cad916c227445bc8e5d864a3972156cc890cba0f341e782ad0d8a3bac3318fa18cd2107c5a24eeb8cba00cc00f8a450cc2197c51a8a4d0a061edc0ee8a29147229442208431079a007c01885090a1e159c5208b53135615340598eea855b322432e8e2f0066007c97f81db1f420ab4522865f149a1edc4c48a2906820db451842ad8cba0f343318667174a1edc4c48ad9068206c459282ad1ea53e8653d86631441322632e8e2f06be10c41e6801f004e10e436086bd19123ac403a8fa114a229343ff8a550e1644ae27c900b8dc2410a7d0c65d079a0f3c20f8e529db702cc76d4e5d81660bc2729c6670cd22d32644ce531f421a2c35e86c11c5e0f34013843920ae402c1e686e11baa0d7c1e68027087244ac5de8a83178239741588801010a2cb45ca8195191144ae32e835f079a0f3c33290c3883e3faa729ce2f1f421a2c35e86c10c6a0d7c2218431079a007c21c90c30dda3b8460c8e4b80ea12462488e53049e392a861c431079a007c01384390dc201d4805d04309f13fae5a68b510ffe2d527d0c65d1c5e1c2a72dc6c9152d38be37e8e5b0d7a3fac72d86bd0d821bf4379835f1d6238bc7b88fa1201629944068a86a0170f4c1e890c3161a2cc41b6880715ce402c5e250c387a60f441b983710ffe2b145778b3520171d7c7cb4fa19f422a0a7f7d00b14a13e865de8371165938be36083cf07a6194c00f802708720afc88590431cc242c4124909f1c5d39861e68e609d6b2ec43388f9c9d630f4c1e68033003e46e43a8862e9cb70f3c37e83d30de6194c1af8eb11cb62e8475a82c505861b145948a491c9a2ed4337880f169214245c84eb5803e1bf41e783d30de6194c7588e5b22162e841e692ff1d6a26b45d8866b1f3b107c5a44eb594fe2e841e68033003e29240ed81b30492392a758c3cd003e442c730ce61079a3e741e782491d6232c420f8fa514d13ac61e68eb09cb71bcc37e844308623e8475a86cd058632c48618e5b0cd2291275ac6fd1f421b147f78eb4a1870f341e786610cc642de20f8a349fdf0f34019801f079e076c20f8fa5135a2d147f1c65f16993e8600f910a9d6b0f3475a8a7b04923f8a75ac3cd079e198432f8663083e2d340b78a349d5700cc00f87b71ccb1a2c0eb4e5b879a0f3c7178e5b0c723e4c0488eaa9cb70f347d080911d6939367f78bb49c5f0f341e78e5b1cca393471750b1950629fc3338a209c9b393434f82850c7226f284fc3cd079e3e92805ca31101a29327f7cbb1101a2ca27f6c3ef1f293ac60488eb09fd70d7c1e683cf0d160b1c20f8fa51fcb2c545a6880d16a13f8e1218e4a9fbf0f346e14df5888200c40c5944a99b3040c066447f95aa2024575435f879a37d466c8e2b1fd60d7c23f86fd22050d7e1af8d5b08fe3f7c8058de49fbf403c1e7941119b23f7c23f8fe31fda4fc437980011fdd) (ReplayFast.packedGroup 6 0xf4c1e7904f0cae0f3413882f5216118261df835f026611243ed82d48c03084c1e68df1004e10e482183bf04260d7c1e68dd51ace1eec0478d4b026606343ed8a1900f22ada248c3d3079e07cc8da82c70e090bd61258e62854729445a88ba9219e2b9a109c2a3079a084c6f742d585aa0bd45ce87ff17310bd6402880b17890b565de8bc110022e52156c02708720b52109c2f50c021bbc1098e2f06be0f341568335077623541cb82d918621e42156c21305ea019c4a482ad088611041e88317072e0e443d98608855b234c4a486c1055a08042488e2f0426413c3779207079a0a746188fdf049e2962469ce2f0426413c37788d292930ab410084910dde38bc109904f240e2524469c8d305b125261e6829918622aac54781b71ebe025c74b46bb813a37a217ac6ef00ce084c90382ad040238bc1af844108620f3401684390d8a1af417a92a1242e344c7af8f670d760efc8278f610b52009c11e827b14ee29640ca8393214118063778213240e38bc1e683410c021b1446a82d9186208f452c46018eda019c3008787154118061098e2f0682110c220882314ce0eea263c2af14c90bd6019801f2599084e2639207042608f453242139c5e084c13584c7240e0ab417a82a9152d0bd615181af0d5a131c17a81d5164a18044a490d5055a38bc3cc8b2913021b3c38584c705ea075459282ad054606bc356860112924354594923d128e261c4a788a30d8a2cc43a18b5f165a0cc43c04b5f8d1a2c541f791bb163a0cbc943479987a60f3c36e8b5e85eb0ab41008033003e41141098e2f04d5084e13484c7055a0a8c717835f08820f3401886c516620bd4562928f19e2084c5968d1115de202c59087990252048417983a30b0e40023ccc34f1e250bd63608b250d8a2cc41348439036e37343778e4b06d20a64577934102364bda109c4c70d8a2cc43608b250e8609a415682a31c5e0d7c1e683cf251e33c45968d1115de202c16787991642084c1d1858723f6163c5f786cf0dde2c745948b871f2a133c7d34213879a009c21c808523d1083610982f50419485ea3081b103662b62903ce2f24030f346ea51eb8d0e1a147f244c79c5e0f342638dd49ff33ad45e2880917313ad640788031739348e4078811177917f68f58bbd10222e62263c2b305591246019801f0c320772156ce2f06be3ad424884c7055a17f469184ff0d1e1fee3fd8a409a473fe4691868f14713fe6019928f0c321a3c36289a49a471a3c1e6801f006228a43fd8a410a1a26ac06680b307523b8a3fdc809232e29522fec4c70922465c7fc82ad098e124475a82a31c5e1ab41af844108620f4c0168439079e019c37786c516be17f45268ba515062ec45e086910ba620245a68b951a461aec90b83ef170213d427489d916d21fec57090930f4e0d8c5844d23879a0f3c3b98d2307de2e022fec32d100e2eb45dc873d0ba648042fe4ff98d7a131a156c4c709220ab475a82a306be28c43479197165a1ab41e983cf166a201435e86910fa22c845928b1516521cf42e985fd1292251c86a89871ff122e619988b89ff31cf43c082f5066648ec4df83ef09ea2c72263c491055a3ad415186ad06be0f4c1e78ff91efa1a3c37786890d221f447f28e4d098e2cb46888b25166247ec94e87430ba6202c4fc85690bfa2c844a4858121022c741f780d71ff9131e1af8eb51ff21a3c7be84c7240e48b65e088031779131e71784911ff23ad437784c6a42f0f341e783a91eed3fe624882ad1d6a0a8c356835f07a60f3c5188a511fde39744078ff914822924377868d0d0a3a6c94e8a35148a27942b485810e86174c51e85fd07de035c4a490811ff912461568eb51c5e0d7c1e68027087212445188a25245a294472e880f14821bbc74d9216a45b0d7c7178eb5055a1244518922d00661b1435e8a21134a0db4514522d944a28c41e6802708723fbc5268811100e290452a881d0dde485e0458c309a232cb46888b34a40f203440386c517892dee1d18b7aa3f70d7c5988b2d0ffe202c59a8e9b164112461568eb51c5e0d7c1e684910dde1a3c72d82d91861392e1e6802708722a5c8218c3198620a1413d8e9e8923392c1af8e2f1d6a0ab42488431003e47de362807489230f3413584910d1e3df45328a831f56201c54590771d722982725ce2f0862007c725826900e93cbe1d483ab1e5d392e16c908c855b3ad47178443088210c41e882ad067a392c1dd88d5062e0c341cb839105b21ecc3049019258242327bec68925fd392e156833d1c5e0eec717802708720e4c1ca808b0d8a211e218801f00ea4232156ceb51c5e0f4c1e68033003e0f3c4238e4b0dde1b1435e8a21148a076c9508a2903723d4c1dd83130cb60ab2725c8471c5e0cd421883cd003e1b1451092f91c95211e75a82a31c5e0d7c1e983cf14a21bbc7be8a4d0ffe202c52a8a41072e1fd474d87ad13ca28b41678847060e0c7c19f83350cb626ac5148a49233a261468c829714493df675a8e2f0dde0f3433f834114920eec46a8823055a289452a86d11ef947ae406880f172945a64a3898723393ad615183cd1bdd0b6601382d897e33e945a049c19f4a2c523c8cab715761ffc55944c78742405a156ca49079a009c21c8393072e0e545128a551e6a022c3688bf0854738bc32e82ad0f22270436286bd098e0f4c1e68033003e)) (q (ReplayFast.packedGroup 6 0x140c28485668957084c5a944a784261104218868f05161d4c2b385c90e1a1c0c16186ba81b709cc0b8825304260d7c1e983cd003e00c41e784a701b612ac4cf8ba915b229144078b8d0fa2158428484f3174214345b08b4516f2274406684fa89570f347f784ab175220345d244ab8d120f0a253c3d3079a158c2538cbb171a20445d244a7933e2e3440488191759036e139817106be036c5d48ad9101a203c3a38ba5171a1584279850d1dd5036e109835f079a267c6f880db094b1eec5de40db86be084c139899f0402203457380db06da2a1a139c25304260d7c1e983cd094e09cc3188bc70786267c3ab875f0cba2cb45988ac50ffe1a24193919d166a28c44c68fbf21b645ac54b4273894e05c42a2825306be0f4c1e78b251a462cc42b1856516422c643a4827314621f440b78b29165a44ac4028b35232e2a5c25581eb158a46744c284a521aa06e44b48a650d9e0b0c80c867c84e7094c592825302e2348c598856516321d242b18b21094e15142558ac5036e09cc596866d122109ce25382531a462cc40b88563164212ac56281b704261d3c3e987a715de3ae41e68273025a3c2a255c25304260d7c3ad928f0fa62cb43d088051669129e129821306be0f3425384ab16613b862e98602894f3b840b8854504a6158c2b28b211632094c59281af0066007c2538ee3165a26b49fd4ee38e92094c109835f100a2cd43d088d30fa62ca43ad865f158a2446252919c894f094c5928749035e084c1af865d094e2cb44028b35094a1e848ce87d30eb62b12253c65d164a1d240d78033003e05bc33f81dd165224cc2e980b10c0624442534ee182e2094c109835f07a60f3477085630eae1f4c59086290f422cd4402868516593b861298b311a47084c1af8b53879a12ae3dd8df082e3094c109817109561f6c5984171895605c247ac3ef09e62de23c8c68f044912ae1e6879082e3084c3ed817083e7066454e417183e6094c1af84410062348c5de8b99100e2f140b88edb1dc223d4771826316a604f40a0907713ba12ac0904ee3879a3cba770c1af177a0f4c1e781c9039a1f445738ba91c9a1d0432f85d322d2180a76dc213079a37c41258a869d2f0e843708e63857a405a725c35f177a201c5e2825307a600cc00f83d103b6075c3af8f971c5f3dc45864d139d3628620b8c213079a10c400f8171186330c45434cf18ebe18c20b8c35f177a201c5e28d231732009c21c80db058605c41d086e103de3a6c042829c82e30d7c06d86c905860f341558dd481b70d7c5de8807178a348c5cc821319e227740cc8d111a261b2454e8a190746036c2c381709a270ae45af4d11804e10e404290430dc23a6a678c35f04a623d45a9c3cd030636ba47aca511a462e641e6802708722d4a3c3cd2317320f34013843917fe27743c38a51030623d45a9c18f143202141598d6700f2375415c8e5a91eb0f346d74787879a493c1618275025e3cba0f9cd1119e20bc494782f115ce23d40f9828a89f702cc1f78ee883e7084c4cf8ba9079a007c018875316da07cc4ee8d1316a602cc77785f10f0e3bb20f9c3d3079a0f3c3c3850f09f607cc5a88b85176a19847f648f595ce084c4cf8ba90e960f3452881b71ec223d41af8441079a10e42868b9909f616842d68f631e56062c2c948f5879a0f444ee8d1309da1d4c2658b850162035447a4d1393ba0f3400f803116da2d4c76d499f87a60f3468942f184260f4c1e682f112271d4445dc6850c510bc60d78033003e2ea41788ae703ba1d2c7178b9909fe2db428689dd0e9a22ec48984f3133e2e12717c35f07a60f341e78809178a1a3c14587d105861c743a98bb521162adc717850f09f62d447f18fed170938be5b68ae7079a007c01889dd019a02cc1558ee285e306bc3db81c91266497c52880b1019227741948b6d0e920bc45cc81870d1a19fc5a88bb501e6429c69642f193ba13cc1788b8499e300cc00f8cf11c5e077c17681da9c5f1a147554d138ea218c2678cd11150e084c6784d1184261f6a678c431079a007c618c0750c012a760be8a9c983b03444dac0b313692fbe019801f0eae3dd235dc431003e009c56380751fa5094e12982d904a61aec1df4b5f8dc21c2235dc0270872124615f833fa0863f4a17ad0431fa60b66218801f13ae01d2129c4910426094c1a0867f05b20b1441188d51e6a1c2216cc49104a61a3c3428213079a00cc00f91b919f2269417a8a21242e3f7a156c6bb1a95094e19f8cf904260d7c1e68b5f05b20ab415f83931dc2235419a92f904a62a0c53b880517de1b845454b5f867e33e4248821306be0f345af82bf0dee0ebc17a8a8314b22fbc53b819513d201e46b34bef900a202c545867d150d2d7e19f8cf9079a13e219fc213058a0cfc3ed8a67826609c24a4c0d112bd0cfe162849104260d7c1e68033003e0f440cd82d5072e22dc1dd8c85067e09c4097813304da0774343861d183923fe2c389548f23084c1af8df10f7237aa300d4651be1094e47f82528923084c1af8431079a007c6f88601058a01d417a8491068226243dd8a8689230f343008431003e0b1403a82bf004e10e4821821305ea12142488a8321621e4454588d387a60f3c8d74791842618041628431003e01d41e682f506be1ffc4028a87250629da300c3cd1bde084c38286010dc223541a086090922) (ReplayFast.packedGroup 6 0x36c0c38b990a122d441eb84ff16d9061e0bc8bc50cd22ed45d480db07a60f4417b868f0d1a29445a883d716da141c3a989dd1f2e061c3038b0c85ef05e45e28669176a1da43db8ae7059a0c841518b510a062db4345828b09ee143c38e8b8513ba422c06a8187156e0bdc1bf81eb21791a2e5738ba90066007c52881dd0e690a8e3db8ba901b600cc00f840707ae2db43a9828b03ba0a8a334c67f11a5181e0f4876906fa0b3c28389dd065613b45c280d5217a4a9a176c7530c0d05e61af880f02f20bb47fc8fbf0f5a0d9457f46078676032417742ed82f21b2406d84ff101a14243cc84a509e60e843708fbf1d361fe438e87930f5a15a4286828b05da251c1c0866914722d944e28b590c0e2bda334c3d7148a2e844e88b791602181e19481e901aa0fbc1678d1e85db28d459c8b4513862cf45798b49065207a43a280d50ed6121c167837d240905e636480db02f20bb427f868b0c0e142440684a48c0f036c27988ff1d360e8c3c9850d0a1220343678607146a2ce45a28b3d15e61b6c3a28487059e2e1c5a446078db626cc1eb8aab148a2e844e88b7916020a9c3b486690c0d26ce54f8a3916ca271489d8b5915ee0a9c3b4860781aa181a345c0db0d16142425283a30e3a0a2a252cb55175a0f5c5b842ed86be203c1e78ff9154e163c5ba82ed06be3fe45208a0506520794153865d0cfe1a143468b91171a2d041f79089247505e6364835f101e05e47fc8aa7141226cc52084a5140b28145c6880d92f62032252c2a706be3fe41e983d10cba19fc3468b9116821da425285070ea627347cb80d115fe181e1678606940b17945208033003e1edc46981dd15aa1cd45c849b386be203c176c2ed06de2b520bcc37102f1203634586851d6105e63648509101a05e24bdc6c1117505e606d840b12f614340bc497b804e10e404580db0d1613fc4a38a9d15560f5c54f4947941a0f5c500440b804e10e40458a9b153a27f20bcc0270872022c1e7840b136627b40bc89139b6210246d9440b879e2a7415589a713ca13cc0c18a051956329c6d880d50816181a406c6c90a12009c21c808b074a036c1e78947101a27a45348913055601e41648d64928f0f4c1e88abb06de0d945478a930eaa3e5a406c6c90a12009c0cc81750872022c06d83cf06fe20344fe89a709e6244c19582ab140a4a9c4f2876b01aa21cc0f28b472152102c66149138d1e4cf2406c6c90a12066406d835f079e0aac03c880d13c22d540688c971aca324c6b482c30816181c72e480d80f2142406d907706ca2032427c3d3079e2d243e88a34901b0f3c57987479ad210246b546c986be20341b28b0920ee084a255c1e306be0f4c1e7865b1c9a07ac0f48e5b1fde0e8473143a387464aea252c0db16ba1a141eb8b8c887f1d8426542f19ff22cd45988801164109ce3ad82e284a71d1c4bd4213a45a20344038bc4839b1dbc3d0817180ce2a8206dc25304260d7c1e68033003e05c413980db05e212ac0e6843f0ac61d1c3b787a100ce2a8448b8bef03be086c489443f8cba06bc1e68033003e17f46f88561087e3fbc0ee86791c9a07a4252880d16da1cfc1d49210887f19741e983cf0d121f44726843f128e261c427880d233a2b9a21fc43f101a2db45d485d30e7e180a21fcba5177a1d0c77041cd89560bc4139821307a60f3421f86290eae213c10983cd06be0bc4129843f07a618a43ab82730e3a1ce406d81af101a201c76d8bc5039a234c7df8fef1c9a1b241598667241d244e5338f2e887f036c00f84ab006607740ef8213087d1e1e1e983cd25b512ae2558213079a0d7c178817104e624446f880db039e072476d880d174a1abc54144ab84260f341af82f102e209cc4888df101b612ac0ea87bb1c9512ae019801f03b617f41e685c91e5e098c5a942f181b609cc109835f079a00cc00f87871be246e425588190f760bc245dc3d3079a244a255c8bb04e60d7c01980db0f0e007c8dc80d909560bc245dc03301b61e1c00f91b904e605c4109835f079a3ad4178874f117607744998131026a3cbc5a9ccb11fa522ee1e983cd11751e1e06d827302e20d7c2208431079a05bc176828b094e1d4c16185670b923cba253c033003e39940ef40db81b64a3c06d827302e2094c109835f08620f3400f84a7101a24443c38c30922324441af44a781b609cc0b8821306be129c488c5630eb6426c3a344a786be084c1e684a51be1036e109835f079a129c4888df1094a129c06d85e5122205c41af82730bfa15843b183d307a220344038ae7178a3e5c1b08b0c92230d7c13984a702e2158c06d8213079a24444088ae116a606dc0dc86bb15060b0c13a81331e5d2d4e3a383cd07560d847958b09024e28da488c06706be1d1c3b787a115421ce48cb8ad5172a2a9c4888a41036e19b4153920e9223465c55380670ede1e84550873904260f4c1e787d1172207ac1e983cf0fa22e4432f83210f02261486a91ab06da1b3c53b82c30e111d1e3a38b9d100e2e523a3c81110122f0235dca411022293233eca4110122952253c4a70e9e05c42b1827304260d7c33e872f0fa519f63a7876d154220643d3847f06c22bfc27dc8091621129e06d85e504e60d7c6918ae706421d2c27d8b51094e294415181b70cde19fc5da81e90ba6180c4a788a30752082a253c4a702e113ee0b884410862)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb540c68a09010a04848018aff154e01e4111834f1d15088e15488b71481082e0cd835f20ee0b520e3c19502f22cb45e08397038e0cd41dd8179165a071c2208431004e10e40cd928b031a2e545b48567142a021415f854d156601e46b641c782f22cb4570822315c205e4596819517820d7c3de8369116e2c2452687ad146e3efc0938ab30552376a0cac17906be1f740e382d5032a1ffc596820b03360d7c3ff8ae1077e088e16283731505082e0e3817906be06543ff8b2d0fba0b540cd820b16121124162836b1505082e19a8391077906561af81c70fba0b540bc8b3103360d7c0e387dd05aa05e45988195066a4c8455b8f5108920e441628b0d045a2a1a0cec44308820c5c1c89328832b071c5de817916620d7c3ee82d507a60f3c573832704160cf43e88bb5032a1974344869117523fac8cc898521aa336c55b819b05b906560e38bbd06be1f741e983cf04161f445da82d5032a2db427e8feb0cca05e459882c7067a2b9c3a08327059a06740f18228841706545b681c7177a2b9c3a0832706be1f7416a83cf14a2082c27e8feb0ce213a43c08b85131a27fc86d8bb50f3245ac55b420b94a206545b681c715ce0d7c3ee82d5041613f45288ba90cba2ef41938feb0d2646643cc898d156e436c8b5420b8cba06545b681c7177a2b9c3a08327059a0d7c3ee82d50cf21a1c5da8feb03d206763b3850109d21e044ee8b85130a03541f790d5168e1f84321419595ce0a9c5da8195033a0a8c528419d86be071c3ee80db0d121a445d483d71fd506561538ae702f22cc43ee819d05e206520cec2a7176a2b9c0e38bbd06be1f7416a83cd14a21a2c33381e9033a06bc0d883c30d822a1a0cecae7064e1d043c08987219a294490892490542082a0cac17916620d7c0e387dd05aa0cf41638223035e0efc0ba8195033a28644a489dc85e3110c21c82f1058e07bc99242f1860e00cc013878503fd0a9e0e38bbd15ce1d0406d83d3079a0f3c3e88799054e294455b867903ca0aa48d891ca854f0f4c1e787d114a22b9c019801f175207741eb866d036e2d443408dcc8547071c5de874103d2199c0bc8b3106be1f7416a90c705421122105c179166202cc4ee8199077d071e3ee835f088210c400f84390062071c105850f0a121a3428189dd09ee2e643db8b6d0ace2e142c88ae7019a15b406a80b3064a256477d89210b5a50da105c80d038e2ea43ee80db088210e41e78b5107ae0a8c5b685fd0cfe13b45cc8bb5170a16442b683ef1bf5071e4068067054e1f741af8801038e2e34387850d101a2b642848b4509fe2d8400f8031079e274406680b3041619fc5d088f51b05082e27f8b6113a202cc5a283cd079e43020e3c79506be200415383410fba1d9c06d844108620f3400f843900621d0c0e3850f0a121a3428189cd09ee1edc5ae856716ea164456a80cd090e02cc1788eff1dfa1f7c2ba87b9114a3c0c50486f321fd071e1af8801054e1f743b3844108720f3c10584d70bfa2d74283875309da273460481c716ea164433f8a4101aa2e4419783ef03d248f46618dfb12ae1f8c46445fd80ce0a9c3ee870f09fe2b342fe81af037206dc5368a39058a1e422fec4ff09e62d6440685fd14720b1c22445fd959a00cc00f83cf040207746e290cf07de19fc5b244d7968213fc59c420b86be200403382a706821f7406d83d7168217f432e867f0d1e2d2451a870f1592082c2798b3c841706dc19181e906be200406d83d71682196c45184d70416270c1508b1a8e1f1db422184410eaa2a843d983911ea1196e4ab8cdb0f0a2a6a2fec0db07ae1d0c1af850d0f6e13cc4e18ac9167a02cc26b89150f7a482a26bc0db07ae21f41b9814d14d205d44eb42f1859a17d42f387190e990a9e3ee817901b60d7c17884ff1632084e4068509164a061e1eb8b1482f3036c1af83a502f21f7440182f10426142427f880d16a22db41eb8ba882f30e941af8179178a061c5de82a71752135c32e865f11a6393226bc179178a0d7c0c383a5177a0cb41538ba90e7a135c17b90d5130a1e0226bc179178a0d7c0c385fd074a2ef419682a71752135c7f284f1170a1cf43b28e9b073a28645868381059e035c4e9835f07a60f3c0f186070cb63fbc726869103d61c2c15e8e5a89af2ef406d835f0cd60f5c5b69199130a264486a908105ee3a6c50c839d161a135c2748b8489af1d9406b923f06be0f4c1e781e30cb639340f583ef1cb63ff42b4929c85ef1b3c37086db1cb639340f58968854f0a9c1af83a5030e05e45e286c91c9a17f45de832d05ee135c7f786071fca0e843708fbf0ff23a6c3d685690b0228645868b8507020b3c1f780d71a3d0a9e1af83a5030e05e45e286c91c9a17f45de832d05ee135c7f786071fca19c401384391cb60a9c108870f0d9e3a6c50c808b0e691c3e45189911132435431f870f0f011cd606d83cf00f21d1a364c67911a5181e0f481e51c9a1e6472d44d786be0f4c1e787d11c9a135c0f58e971cb5135e5de835f1fca0f4c1e787d11c9a1b2426b860716d9135e332873f0f02261486a908109ea2e141f7864309ae1b3c68946c9977a0d7c7f283d3079e1f4472686650eca27743038b6d0672264428b83cf0b02163c4aa8a191a2a2c32303c68907a60f341e8875d20be3e5c3608e2e85ef0f341e78687083d061e40681791752) (q (ReplayFast.packedGroup 6 0xcec3aa8cb105720bbc63481ff033a398474187c103023a144218fc883ff035c3fe8b8d164a2eb45d08aab03120ca41c68e4f0da21f5a0e9c0e901ae0f4c1e683cf1b9a067437c86ff0ca60f0c7d08ba0833b198c33783d3079a0f3c37c86531f3903a61e983cf14a208445d4819d03a607fc6e68663176a194c37c80e883ff06741088ba903fe2ef415b8a5083a706741088ba903fe2ef452881d3056f06dc9478ae683a707fc5de868d033a0f341e78b51134237120cec21103fe2ef45288033003e06bc0ee81db273e0cec3aa82ef070a02c4150878b02f22cc415b819d077a2adc0ba810303ca074c4ee438583fe2ef40198211003e07740ed81af175229443db87fd05420f4c1e786f9106620d415c865317322cc455b80f1176a0dfc0c48663217d08460ff8bbd07a60f343a88211070a2d3c31486ff1d550e160ff8685177908460ff8bbd0ea20f4c1e68ef083ff294410881ff070a2adc0f287fd05420f4c1e683cf0df21bfc380925b0c520f0c5da8739035e0e7633390ae870b07fc10883cd0066007c37f82b90e021e1c0eb83c283ff05e459882bf02f22cc40ca8bc5072e1dbc1088a5106621d9415083d3079a00cc0138ab701d207941ce87f5161a1c7416783851de20b1436481af25f207fc5da92c90cce033c4dc947a842329441508ba904222adc0f281f08423294410881e90bfb1e645da42119752294433685fd0ffa4ab44c690db06620a8410845fd82f20afc59842dd84c20b722c7c3a125ad06761cb819c8b0f209468845818e7e482a2bcc3c90c55158640b87328a1f115c960450786e230ca268c039281112ae33588b8895320047c4443f831a4a4a1d7c73f262507de0fb92ea874707bc2bc438b8b7649621c3c74f10590dce239865086d70e5c26840d78f6a035a19cc2471cf90c961219156860300e48fc42f788d64e9a17ac51f24650bc6808927c85db1b8c86f42dd80724eaa16ac039196d0a9e20788bc814f05d405342a3849250fa145c3c9174d070612781c081d3035c0744287a862355a074c3cd079e1bdc7d291ca81af035c0748213877e009c21c820b857e0bd20f6c1e92361064e90b8a45145206e451040f183ca07a455740d7832a05e406d83d307a22cd40c98ac501ae203459280f107ae2c643a98f9703d903c60bc80d704162c8411189bf032611042188b150a06159c0c280f08417035c0bc81c789fe2c6410980da81af05e40c98ac5032a2cd406b895503d9035e0bc835f165a202c5908193158a0c9c1668195166a15a42c08587163a27e40f680d702f22cb43b2835f032a2cd41e983d10f5a3e5c1ce8fbf0d9e1b6c72d8e4d071607ac46183011496247c8d58959164a1d7458c419382f20d7c0c98b2d0e76202c5908179165a0d7c0ca8b3504162c640e38fe509e22c74143871d0ebe0e8c59289f901ae0a8c4698e4d0a1644ac4df833305160ce2151c179165a0d7c0ca8b350cba1a447f783310f020a2e42689850ad2435417b87f2850f2cb47f284f1163a1d94169876f07a60f445508f970f262bbc167900f0cba47ac3488681164a3fbc72685d3066227dc52341c782f2082c58c8b2d06be065459a80db07a6007c20383d7038e2c94469875f256239340d781d5039e19945328fef1d4e181c54b92110dc20a84991420b879a0f440648561087d071e0bc8b2d06be0b4c0ca8b350ede036c1e983d107ae2c943af868915423e5c7f78aef2626263486d81c7113e26fa0e3c35f0d123fbc3038179165a0cc432e8765079a30d410789f9035e47ec3778bc6832705e40c3c7b701b6203434682ed030e2c92074c17901d2064c4068b2501b6071c3db82ed0d1a061e0c38b18838f05e40c980e9038e2c841118175158a082c0784223901a2c9406d850716320f5c2878b1481e32b144068b2501b6007c01889bf01e22c64066854d07ae02cc58a868d09ee3bf458e85f5203903c64068b25079a0f443a9850309960a2c58a80b101e228c2105c17901d2065459a8127146e07b61b48aee838f05e4074819309e62c742e480270872063c042819909fe0d7c00f803103da04bc06687b7211a1bf40e341ed89fe2c640cc89bf090e1d140ba835f12662b1405987bd03da12a2074c19b03260654074830d072e0e440ce8b110eaa0da457540e981d2064c1a083ba838f1ef43dd8e1481d3019c1d7819306821db40ca8441086200cc00f80270062203416282bf058e33e44d28197031a071c334907703fe048418e80e909da03342b3813e838f2a2c1b98aea83270d7c0e3880b0326082c162819b05aa29dc83b836b15fd082e1af81c7101605e4590818f02f2071c1af880b1642082c4df822315de0b3c1998195166a064c150876502ea27e40688387050e12ac1c380d1059e0ccc3b2830115320a8a143c6cf0dc21b6c72d8e4d00f20a1a111c19502f2088c59a420b86be071c405817903322c820c9c35f038e202c0ca817904162cd459081930447170c4aa419386be071c405817904162c840ca8b350eca05d41e78aef059e088c8fd858f03261b8436d8b1d137e396c72680d506660e140f589ce844705e41058aef06be071c4058b2102ea27e40cc8223137d0a8e19980f8844703441998765123a03441c382cf032a05e459a835f168e12ac37086db1cb63464726420b86be071c4058441004e10e4018820b0336) (ReplayFast.packedGroup 6 0x264446d81e303de31c414c41e3803e10c403a83cd004e10e48218a5909f238e42fc821c818705e437a80e9004e10e406190430b0a405a061c0c3067609f410b81790dea1ff434780e907a20f3c15581e306420cb41958ae1177a2acc4ec8e5903de0a0414e83bd20c62da45e08315142a139c1c78b8083c7030c19d827d055605e437a868f01d20e34061833b04fa0aac10b81790dea03a40f184ef156d078e0748217067609f406182ab06f605e437a86fb0ffa1a24347865d07a60f3c3e882870efa261486a871707020dc41de8aaf15562a8c17f85d307de1f7494d8641107215a40f18221031e306a1dec1ef1f3d0bfe37d83cf155e2aac55d8aa3104a0fbc55382ff090217e47d943818cba05e43fe82170d1e1bec143877d131e250c4c2871701d20cec13e80c305560dec37a8381077a0a0441289ed154e05f424085b70ad20d9430a8a92877b0a6455d438181860cec13e82ab042e05e437a80e907a20f3c94d8569053227b42ba8aa309ce0c2493b437b82f21bd434882991535030e19d827d042e05e437a86fb0ffa1a2434786910cba080407483cd0702213c5a88b4d168a1da4143832d0ba61df44c2899111b60dec0c4817d03062d044fe89c3104a14041de837101862ce404a8b3d0f2a121c67b8978877b3de42fc8f8a86f70cb43008e4f06f6485454d438181d20f3c6eb833b04fa085c0bc86f50df61ff4347865d07a60f3c3e880e907022ed45d88287065a1df44c888db077a0a6455743bd97620cb45da81790ffa393c1b7818315ba2ffc4ea4381879a03a41de83ef02f21ff4344868f0cba0e041bf83ed00f20dc450a85490c030cb41d688d915ea1df439d873d175115260c4817d0306282427a89a687db0dfc3fe8b81170a2de439d832d0efa26144c890d511b6336c1d68b89031220945ba438182f21bd40748381170a2a8c0f7829d07320d9457d4381842e05e437a87fd0d1e19740748371203248545598ab713da1cec196838102fa1df41e1cb97075909f610b81790dea1bec344868f0d220f4c1e787d101d22c945948b1504fa0e141f683c3152e13be0f7901905390fb61e683cf1eee17e47c143c3879a0fbc58e837113f201e41dece9f08123a8a1b8c17907a20f3c1b84385879a02046ea427d8d222c541e983cf0fa22ca40bc86fb0d1e03a41e88027087209f4040808505fe0fbc58e837181ce139c2e0933685ff0f341e78de684fb1a2459283d3079e1f4459485d30d222c543478b2d02f21bd43fe865d01d20dc458e83ef236e261486a90810c7a190413e81e305fe2a5c7fe8281053a0e7c59a857513f10dc63488b1507a60f3c3e88b290d1e2cb43448b251662085c0bc86f50df61ff432e80e9079a40641b889bf1172261486a9215152e07ac66d923b166a0fb44128b210902061438a85491bd2382c87b8e0c86e32cc4220843109de13d42b38b1916421534977433b842e05e437d869101d20dc419d8b15070a371c1cec0971ac50dc61e680811b850cee19d821702f21bd437d87fd0d1e1a440748371169a0e14155838d85322aca1c2c3cd079e3d5c7aa84091ea50dc634782870cba0cb43be899111b626344a5836f0d121a441e983cf0fa2087414c8a8f155e2aac54d83370ba6180c1eb8a9f0ec2425a19dc21702f21bd437d87fd0d121a3c32e83d3079e1f440748bb5177a2ea42e9832d0e7a1df44c689911296236c3018081043a0a6455b421d8556393c7ab80951d29085e0bc86f50ffa1a24347865d07a60f3c3e880e9042e08740e4833b06e20e141c68bb5177a2b9c88d8361130a0a6458690d5156e41dc66d8bc4871b1d0c1b78add15c20cb43be8299130a2a3c1b290d519b62b0483b8aea870b05e43fe80e916622cb45948ac522360da44c2829915de435454b907719b62cd21b8c0e9004e10e4638904286772ea43028b24843b08740d781790df61a2434786910cba0f4c1e787d100ce03a421883cd003e009c21c8075211a020482180851be23dbc1b88ba1168a29ec592833b16f10dc60bc87fd06e229fc5418a8714ca174c39d832d23fe180a1b8c3cd079e1abc5988bb516a22e1419dc2b1260d03a607482c702f21c0407482c705860f341e7841f1f4a29a458a837116a10ade1e683cf083e3e945348b450c0250c4479417982f2035c59840f181ae06545e240e981d2035c38080f0850f0f4c1e687390e861cec3188ba481a30a1c86380d114290a1e8638b9513b228540bf90a8842327d41b489f083ff060c06a90a881f303540c180f881e303c40d9c3cd079e3e9485b40f181d2035c37f81b3079a03c40d783c301d20f3c65882c505723e9420f8b45162a2a6c609807913fa046c1b28af283a70f341e7841f07863e945a281ff27c237ba0d9c3cd01e206bc1e18181879a0f3c7d2841f168a06cc53440f18862074c4bb80e901ae0f4c1e686ff01e21e1c82f92f9196206040ff87c10422397c7cc80911d5d08461e683cf1f4a50c46a841ff879a0f3c6f89455050d06062208431217103c60c083cf07a603a406b86f90ca6074c3fe82a10066007c0ed82b901e207fc5d08ba50e760e720ffc3cf07a603a406b86f90ca6074c019801f03b60ae4078818105420f343a1819d1f4a107c9088b4c83030f3c1e980e901ae1be432986ff0862074c4bb8441079a00cc00f8833106a208445d81dd03b6))) (q (ReplayFast.packedGroup 6 0x37a418cc133055b027c6d7429d82f206d407483cd050f37c4040837e83c705e40da80e9079a47d41564185906a20dc0da82af0ffa05e407481af030a078c18c826d14f5078e41b81b5035e0abc0bc80e908620f3400f81e300ea29dc90b926514d2423424080811bd1078e0d78179067506160da81af05520abc0bc80e9079a06dc0f18a8f15d62b5457092ad130a1c5c25489f106e206344db81851b5e17e46dd41e384da29dc5418a8b255a261438b84a909de27a20bcc1b5018603a41e983cd079e1ab40bc87fd0df61bc40d9841f1f4a194c15982af16922d4458a8a69104e20dc41a86c116aa2d045a68beb168a1cec95685d3130a263438b894b095217fc4fe81b709de2b220bcc6ad018603a406b817901e229441cb82af05522a1c55b8c850d821e645738ba9176a0c8c0db874b0cc6174c0f485ff19e6253a0dac1b5018603a41e683cf0842078c14380d702f203c45a88397083e1a04343868d0cba2ed45d48bbd03d2321439e8ae7036e4842143c1b501d210841e983cd079e1bec378841f0ca615345a441e394a206cc37d80d6836b030c07483cd079e078c0d781b5050e29149328a35070a0e441de4287879a03a46f0854903c506d60f180e9079a37842a483cd01d20ec46ef84211bc20ccc14e87fd03c606bc1439265133e0c6433c8ac924022d245a681b1223606d40f48b27130a175434b9180850f377c2108b450d021a345d0828707722e922a6cddf1bae18e46f1433381d2078c0d7833317520f3484745498bf23752199c3cd24ca10845a8429d83c606bc06180e9079a0f3c06d80d702f203c45288397190a2b9c0db8ba924ca0e445a841e38186078c06b80f114a20a7432e88d3176a198c3338ba9101a2ef214ec0c303c6035c52880e901e2035c38684210e122d4437086870d1a2adc5d48bbd0e7a483a0f1c0c301d20a7452885491bc2377c37a8333146a0e143e08299144a1534520848103c515362e38dda866703a414e85490186377c3fe86870d1a291452691b71322236c1998837104a142c5188a551356060c196838307590cce0618a5101d211042188a410666159c51c854d1bb50cce0618a45236e263c54c850509d626ac51e8333030a4a9a2a4c0c30cba06ca14ec29d07631974074843107a60f3400f83cf1bc2108420f8b51240202042f7908d168a01d44bd87870c52394c564871d16920da432b8af306260d1a14ec0e91bc2377c37a83b108422d449008081211a0a740ca81330f82376a14ecf8d05320a7454d4421879a0f3c55443b181d237846ef86f5080e0ec4040908d1bb2378c0ca8697026604bc0928ddb1afe10846cb44f984421452277c33521fd06560ca8dac83ab075418c4415938a060c58c43ed972a483c55343bda3d23de21dcc1e9218d0ec607492008723375c2048dd8871f1d0413e438d95662cb454e8a1487030f4c1e6862f20ae18a21bfce0b06f7025c6b9437187262a1219dc0e904d90c661e983cd19e10bfe6dd8e151c3a37c488f8d8c853b0a1413d8ea283c73e341428ea2832b02546b240c3832a078c5a883cf01860f347d2421d86120872140cb21154e2a74504427d864e105490e422187a20f3c07384e682a7110421c81530b2d087618c822884230ccc1958b2c83c7030c1e783cd083e078c10e80e90186427c58a87dd04220cdc8e4421d81d2030c0f187dd067a084210bcc6519122d243358bb084230f4c1e787d10886009c21c8225045207bc82186ed211a415c38341e381ae030c1e683cf0422209c0f142118422035c06183cf040203a41e6821702ea08744108825201e08840c48bf08443430c5968b150cca3a4a10ec17504020f341e78b3522c606247498b9d10662f04332841f16a9085e10880c3042e0f341e781e3a01e078a10bc0c3079a0f3c20f828101ae20843fe80c3040203a421883cd003e0f3c7d2908d109e2c5454d8b4d00ea0aac1bf8a7318ca1802108c0c301d2009c21c904303de06542c783cd079e078e7d28b54832b030c80741918322060c0c28b20832326fc0c489cc8187030c0ca81910d220cf407481e3211a0e441dc80d7079a0f440978133024a065c8cd871d09962a220f1c19501ae1bec07481e2832b030c0c886890d1e19741e983cf0fa203a45da8bbd175206543fe86f5104e2f148db898521aa336c55b81ef2681064606183d3079e1f440c886f52369064610b869101860cf4344868f0cba0f4c1e787d100ce06543fe8837104e08740c88bb5177a2ea45868b99236e261486a871719b64a5c94a8ab70ada28647b78b8483231974348868f0d12030c19e8217032a20dc413821d0ffa03a40c8821116022c2457f91b7130a1c5c25490ff13e908463b383b107a60f3c3e8833d004e10e41b490ff032e021490a908d025e493c1088a8f15c22b744db81eb0e76318a0c8c0c3106e1bec10b8691067a03a4013843907720e541c9858504da0724108822106d22b24547819115a908865798aff152606462408190843b2f145e08b5516222eb45ce8481043a38ec0138439072a0e4c2c28a1d03222aea10ec7fd02ea1c542a6836916e24a2c57541958186035c0ca88b71789085e0748f7d108e078e01384392086161480b86f50102036a061c6890d1e19740748431003e009c21c81790ffa1bec37a8217018601d44bf8a7b1506299439e832d0efa) (q (ReplayFast.packedGroup 6 0x19c171825304fa0eac06187fd01a2019c171825305f205bc13e867d101a0b14143829d02350b160618b8d050e0b1217cc16f0066007c84e91b8858b3ca40db928f15a90a762d48f30850f0aac15987fb144909f640680c302de0344019801f030e2b141118a31164a07740c881b71b5506d61af81b50186019c4158287053a429454141b582f206d41af827d00ce030c17182c507a60f4414e82d905f229843d38ceb0e6d0be65458383028202c419680c308820d2c3ce932f14ba22fc06489af14da31cc74e80d5130a29c438b82210ad21f9a16cd0a501850b1e1108afa858b030c1af80d1053a429453242af8ad208840cb429d853a340c72087c304c23cda14ec23f19ce1f0c12b8dba836b1dd40da427d818603440c880c5117e1ff414e818916322b140bf873f13f20e6c5778141016209f40d7826b1d710a7606180d1032222fc5908ad502fa0a66504839b04170d8457f417981a2030c39c87570e9e1d6c762828704161ff43e4814101620a640c48b8d15aa05e40d781b904ea29da14ccb25158a09f40d781b904ea2992143c0d1165a06245ca420b81861d3c068835f04a63b1410583ab1641082e0618027087216b48cb90431c6a376a0e6c73d0cbe1df20dac0d101860734129419b8eda1dbc1294197963a15b459a4185830a295206bc0c30faa1f6437887c306360a5a068c19701a2009c21c80d709220efa06bc8310185031606280d6832f0344061883105b103460618431003e034403a81331062427206bc75904250346061883106be06340cb819b036a035c39c87590eae1d3c5ae89c516c22da44028b71232e22dc54f8a390552079433680d081af030c418835f00ce06340cd81b505c6035c26c821316ba2dc44028b6902de203410582c52149082e5ae835f16e220145b48193094e082a109c3cd07a21594265420b888210e42cb8b5d14022dc42b88dca81af019c06182e3106210e4013818d010a066c0da83d3079a00cc00f83cf026242743ed86bd01ae077c93d819304161bf437983871b9a194c20f8bea841710e40138cee81af110421c85970066007c06492a10f462d745008b7114da076c54f8571058e0a9406b41b5818600cc0da820104161d6c26c92a1066a084c0988831213a1f6c35e8b328427082c06192a10862084c4bb8831077d084e013820b018610e43d1833e8417030c41880270872084c10583be8427030c218801f031a084c03a81332139084e21c8027010a06d4100801f018600cc84682c503ae084c6a393af1ac5089e0488d5c84270804019801f03ae0f4c1e681930eae083e35e8630836306bc1e983cd15c206dc0d88ba515061d5c49b41b5841e0f4c1e787d1036a1ff48da80c3036a083c14382c70ffa126410986890d7a1c12109c06701860b8c0b782c7067a1ff42208033003e0f4421c83cf0776084c18a8395044e077c5fe84490b2e3b0a113c22701850a1e061816f058e1ff4019801f0eae1d6c45b821303be089e362860904e1084e16387fd067a16ca107c0c307a60f441078a550ede1e841b580670db6084c39b8a4921aa1d5c3a7875b130a29145268a290cbe4672109c6cf0f421dbc1e983d100ce465c36d8737144a29243ab874f03d629148d58a4c841f06d43fe80c3041e29040cd821283c7036c406850903c62912107c7fd01b62014526880d070e291434681e387ae28d20dac0c310620d7a0c2c20f0ae227920bccb8d172a2b5439e827c82370acc0c48f3281e32e943338ba081d3062c04240d780f23a92061c0c301d206d40bc811b01ae03c452882a916be2ada08dc1b501860f341e7811b0cba06cc20f8fa505660aa458a8a9b106a1e647298b488237030c08d818514920a7406181b50f3210e4013904314a205e407481e2830b030c08d8a5102f206d407483cd030a0a1c0f1d08d0f820c8a0c2c439004e021407480c3036a05e408d8a51030a0f3414381b301021bd43c581e31462209c52a820f1bda45c41568de8841f15a42b682211479078e52887fd03c606245288a4d0e760cb43be898f12861f042da41e38ad2088451e856d14aa18541b28a2c830b1ff41e683c507a20f3c5208833106e20945268a3114aa1cec155832d0f2a0e0c3be8a25130a1c5c94d87e50ad21b3c14c911909ce28f42b98081030a0a1c848902c830b1da41e683cf1f26349431d84cf12f1046e0da82b30552078c08d81850f322ca441b8b90830b2a9c41b8a96823706d415481e3041e0acc3fe811b152e209c41a818515762acc198873b255626144c6871721b612a44f682270ad215b41108aa2844f1ff4113929882371ff43cc8b29104e20d45dc8bb10e764aac4c2871709522844157929702362c12157c5690ada08845be420f8bfa2ada0f1c1b5055e0acc3fe8179079a0f140f481e31662209c41b8835053a2f145cc8bbd06620dc43c1833b130a26344c7809f0902436c4a1820f0b6a2d440d782f924ca2ea219dc1e3036a0acc5988827178a20dc5cc8371106a2ef4198829d055e1ff41e28783130a263c38b89430b620cec17c936a86e315a42b8856d143208845c2433ba52e0dda17cc71721aa1da42e9873d247a260423389410f3615ac29087e705f225e2199c3cd079e107c4e041e3836a05e4074829d0f82078c191c32301024bbc09983331b66024c6b54333813e389a191c3cd1bd6) (ReplayFast.packedGroup 6 0x46c06388d882370eb472783831575031e5b38af510ee1dfc5b48ae113b202cc06340f195c20d8458440cb85660aac06280df018641643ec874f0e72032c32e851b0d2228940c28a55149a3dec3bd8a2c8197037c06180c520b21f643a783cd079e107c28d40c581be032c06240df8186007c21891f701ad032e061801f0862035c03a8af10196037c1b08ae081bf1e9c18f872f0e4a062419681cf130a264438b88db1c9e0eb415981788197030c00f843101ae01d457887a7063e1e4c0c483d307a2009c21c83cf16122b04588832d243a261419187170fa21f9c2b4856d01be2bea062c0c3003e10c406b807501a2009c21c87d901961d3c0628ae106c22c241cd8f7b010a0e34092906a818b030c39c87230e3603140c4832d0efe26144c8871711b6393c078831f075a0acc0c0811b15ed0606391871b02f30d845148aeb151e4a5448789f0823711041e68439152628b45808b110746243c57989f50b2e12041eb85711f3503c61968189018603143bf899111b6393c1e983cf07363dec13e89ed0fa23fec1598a2481af035c06183d3079e05e408d87570e9e06041af86f90e02206c07841818402034406187fd04a6465c84e82c8823705e408d806701ae030c1718181041203441af83cd079e0ccc20f8fa510122d520c0c06701860b8c1e983cd079e1be437f8701105618a4078c653030206740784181879e0f4c37c87010ca60f340c0819303d2107c7d28b4883030804019801f1962076c0c08dcc83271c0437f87fd054203441e683cf116a05d4199841f1f4a074c5aa81af283105e603380d701a2030c0bc82e3036628c433e81928367019c06182e301a20f4c1e6802708720f3c15e816f0fa2410c129835f0dfe1c043148f35079a0f3c20f8fa5042e2d544278a9b090a4fc43688e8682f3035c06880c307a600cc00f83cf0eae1d3c3ad8179164a28c456282c30fa229940ef8b29037244ac6e68701041105e6061874f01ae05e435d819386be1c040d941798236030c3ad874f01ae0b0c0bc82f906bd05e601980d705860af421c80272086030c3ab875b003e077c37f8701056d046e06880c3023605e40c8839b117e2bfc56a80d106c22c820bcc0d11642035c061817915aa054c39c87570e9e2e340da8a41036e064a0dac2c306da29da0c9cb95054219b41b683ed057229da0a9c0d11642019c06183d307a20b8c5ce838302a61cdc3d3820a82f3019c06b80d101861d6c17181790dfe1bf41af87b704a505e6061875b01a22c8406b87db00ce0b8c5ce838305420f4c1e683cf0ffa1be4380882b0c52194c5ca8b8d06b62e420a9cb2105420f4c1e687710eda066c5c88b9506be0cb437f8701075a18a446c8b8d15ea073208dc0d101ae030c0138439010a046c0a98f7b0501054e06187a701a22c845048439004e02141e68033003e067c45f8ad506da29dc16182b9213a1b1406581dd154e1c046418b8c823711049978aff01a22c84061819f117e0d8456a40d7836a0d7c08d80c307a60f3c033882b1036095416c81530fa2035c0bc8193063e0b140ba832d075a236457a921d0675073e062921d0efe1cfc566419381a2030c22083d1004e10e41cd819f0b2e031406f821306da2b845758acd13e2064c568417981a2030c22083d1004e10e40bc839b033e165c06280df0562084a0bcc2b102f1035e0ba80d101861d6c45f83371f5603240cf8ce5039e0e6c058831f067e0a7415882ab062e1c9406b8a58867f0cfc5848b01160a0d6e19683c303990cfe1b18e8f150629b419583c325510c7e1c1837d16210a760ba82b105562a0c53689af14b231cc0f78fb9019e0c720a9c2d904aa06d41af80c3023605d41e983cd0066007c0a9875b117e032414e81db0d7a18a43438a88853b030c3ad835f103620ac03383d307a2425c107830b063e1f0c39b897f0f262a0c5108a8b14ee29ec19192ac84272a0c5458a6d13d229c40c9c32d1091054e08d81b504aa0b640c9821306be030c40d882b004e10e409f8153053a1e9c1ad8cee853b04fc08d8441006237d427c81208427046c00f803119b1064e019801f03ae0d7c061882b01a21d6410980c50162048c0cf8ff50676083c0c9838f0539083e1e983cd041d0cee52e8ac0819303241094323870626144c8871711b61f9c18ac3ad0566061213ec02708720f44220859701be0cb43bf898513221c5c46d82a504fa393c55d427d865a0e0c2b6827d0fd22d943688a9e854b393c551427d8ada21243f48a110da227b212ac0c3214a03440da835f01860f4c1e68255054a1af431486890d0e09f42108b14854b03440da835f054a1bec19942a5836a0d7c12a80d114ca046c0618033003e1c4c3ec8aef0e4a25fc0ed81df045a22fc54b819f1f7207bc4ed829484ab034453280c30066007c3ab875b0f922c9456281df04aa3d740dc82571c9106d606880c30066007c3fe81b504a61e84849909d232e25440ef8287164a29945628a9703720a941248e48850f0a1c17cc811058b2b8414ec36d15050a1e53b836d15a906d6061816f01861ff40da8287213a09f20dac0c30e9e1ff403382e3101a06d213ec0d1098e28c20dac0c301a2066c3fe81b514622c9417c8187158a06dc6e041b58e9e0f4c1e880670e6e1e9c3fe82f9213a4a3c23f836d02f32974530411b81a2030c0bc81b50ffa)))) (q (q (ReplayFast.packedGroup 6 0x5342a2909d135d031e01880db005a034406181c7165a031c06487390eb21d5c3ad8b19164a2b141eb8327162a13c42858781163a26fc4c380d501660b2c42689b50b0215a40ba85450b9d03260688031005a071c59680c901961a1c592873d0d2228c419886811652019c06182e3166a031c1af84fd09e2142c3c08b19163a26fc4c280d521aa21343ef8980819703240688031005a071c59680db01860f341e88b15019628c43448b2507ae2c642af84cb09d214040588b1d137e035410888290955032e06880c9162a032c5948031005a071c59680c3079a0f4410083310d26083c0d78d2d1142228c54c8991075e2c642af84cb09d214040588b1d01ee26fa065c0d1006200b40e38b2d07a60f3c3cc87d10cf22a5c5188b250552079439e91b08193034419940c781a200c401681c701860f4c1e6865d018e1d5c60140c78cba2cb48958b250cda430a062c0c307a6321a018c0c3105e00b606880c3019200b41af882b165a0344064802d06be031c5628741064e030c06287c50f962c842a283d307a2019c40d8737166a1dcc0cb877f130a263c38b894302f216d4577817f073627e2016c02d01a2032406187fd01b6019c0188253165a1e841719197122e1d643ad8a97164a2c6456283d7162a032c06b8a310cda06dc5dd40d7819203443fe80db0186019c018825305c61d6458c83d30f42245c59283d7162a1d6c5628b2d232e2a5c01683cf0fa21a44594912b03d646744c290d523561b3c38140cb964a2cb41e983cf05420aa451887d10d222ca4382912b0ba607ac3678d17233900c63fe80d10192030c0b78a31044626fc00f802d11762c940628033006215940c38b19158a07740668a0a805b031406880c3088610c41e9802d08721f341af819b00ce296a064c02d07a6110c06280d10192066c21c84310186019c52d80cb026604b41d58d9320d60d3c57f880910222c4440c8b08819700b41e98443018a0344064819b087210c406183a900ce296c3fe8033003e032c06b80df1222094c3d0891704e2077a06fc0c5018600cc00f816f1176077449981311939035e065802d07a6110c06280d10192066c21c84310186019c52d87fd07a209d406b82871d721d3c40c873708fe1e9c1b68a60819700b41e98443018a0344064819b087210c4061806714b61ff406580d701be094c07882c3058a3ae483b881115fd03c6061919701a2513206fc02d07a6110c06280d10192066c21c843101860eac0338a5b07a21d3c40c873708fe1e9c1b084fb02a5035e9478910819700b41e98443018a0344064819b087210c4061806714b61ff4019801f01962fbc1718253117646e40ee8cb1126604c47e940cb805a0f4c22180c501a203240cd84390862030c0338a5b0ffa00cc00f8201058605bc0d989110eae077a064c0c501860f4c1e8835f0f961f1403387370aca0d7c06380c30ee61db43b780c915aa2d745ce8b75172a0c84424829881930d7c3b787730192031c062854501860624065832d039e263c4c8894311b616d42dc848101ae2e241528b3d07060e8c18a40d78312393c2b6856f15762d5450e83a30736295418f82b30759032e220843914461dbc3b683170ee62f045c080f10ada451c0938d0c8193032c06491a88197030c06287c50f9605c2064c0c50aca030a063c0c3018a1f143e583d307a20b4c39b830b19ca22fc25e91a8818b03440618431003e035c03a80c505a61d6c45f80c9119a0b8c0c880c70196037c389831f023627845b88a5506560acc1d68b8311b202c457a89331d3a2f0208dc0cb018a0b4c061875b05c6007c21880d700ea031c06f8713063e075445f80d10322233408d89cd14822bfc5c682b302fa34ec0f8411b8186007c21880d700ea03143ad80c70196037c3ec879305a60b8c389831f03aa22fc0688191119a03240c0832b02360c8c57b8b6114720bec0be4181937626ac1598329075a235c38b9295252e269c2b4856d0442272208dc0c3003e10c406b8075018a1d6c06380cb01be1f643c982d305c61c4c18f88bf01a20644466832b06463a740c082b302fa2e0c08d8b088303030c0628431003e035c03a88cd15e229320bec32b07a20f3c15983ad1706236446b80b110ee1c5c6728933254e4a5c1848d0b1701032e06380c3018a0b4c3ad82e30862007c06b88bf01a2064403a88cd01922c8406589bf163228c459a8aef065e05e44ce8af510ee3a740798b2d023702c449940c581a20314061811b166a037c40d87da8237007c21880d700ea030c36280d1018a032c5778ac51642030c3ed87fd02f2267457a811b243a2cb20bcc79d07121f7494a87e7055e27e2065c0d11642030c06b802708721e9c1cd8f7b010a27e454b817f00f23584092835c818b030c00f843101ae01d40628ad50642031c5788b950e821dfc4c888db06c22bfc1cd8f7b14122a9c0be8e4e818f030c00f843101ae031c03a40c58186007c21880d700ea0314063c7fd21390316061835f1036035c06180c5018e1c743c987a7063e046c5b380f10196261438b817906c22bac3f392950ad215b44f8822115a105e658887e70ad215c42b682c713e9046e061801f0862035c578807481971dfc90e87830e7a19741c08ad8818f031406f80c320b21f6439c874f01962d9c0c480c71ef60c7c1d688d915ea1dfc07840c796ce) (q (ReplayFast.packedGroup 6 0x4a3c5ff84bb0a35064643880ba830f41ac60741838a4a10a40078d2e82a7054c0678db1158e0f2400b8051221636ec0c18db508aa04d4096897700ea35ec6c98dab04720d3c05281a3007e23c20c1c153019e2b1c00b910b1b762ad46d8869908ba0f249c28d9302c636dc95e895d182d054e0c1815308f601a41198dad195a36c41e4845d030e04b40c285471b2636ec8be9213069e1a6450f861314ae48e45878dbf0a52467c2e38db72792293a0c3c01f1b6a060c22881531b62117423d8187032236ec34c8c1712ba4af46db848b02c62d6c85a83468323007c2288cad009208cc81590250a3a14fc2a08db7220e167c1f283e90313101c64641879b6a36c422e83c90306054c8268dad047211ec6c9834f05e24e144658dbb24ae1bc46df4185803e114481585330a6a441c06f418382a636b46d88daf0102102482b8dab144e1bbc6dc41818f620d720bec51f0b3e154a0bcc4070ce5054e0be904d02a636b46de8db102f236e4356933e82fb054c35680811b5d05e6120840d0ab5054e0a9904d047213846d68dbd1b6236ec82b8dab11f620546dc4171807e05320b7c51f0b3e4b0a0a9c4e11b5a32ac6de8ca71b6236ec6d783c920ae36ac61c823b008612242928db5026a35ec0a6c2df06e9046e4b58f4081f74dd486b400394be000a07cc51f0b3e470207bc69f0a4a0d3c509857881eb090c86b40ad815a293a078c5311785037e25c921281b71f0435a845b2241035600f8049206a1144034828f08f6035422540d98d6e17740df40d78e42150a06ac4510092107430588b10f56412a068c21b15d9033e93a8dbc8197076c0ec81ab0ec21cda05ec7611c7d02e63e08c2c800702f400180b881930e4c1838335067a417485040c7803e25943d487f6818b024475040c38df6107a059c77317ad02c69208dba8067381c2048dfa8063375c6fb802d812e35a2013cdff0812382a00fc0c700ce00c41af802d0186007c013850909fa2da44038b71103a465c2c382e314022a7c3ad8a9d0b86255406c8a5d15ed009e00f80c7006200b42ce80d101860f341e7802709fe14340b7880d09e6135c20a89c514722d845ac8fa5056619bc06a867f215207a45b24027803e031c018835f005a030c0138b69100e2dc440e91970b0e037c5008a9f03e6145a013c0c700ce00c406d802d01860f341e883cf0eb2157c274850105c6132c05880330306031405980f30b8604bc43e89911f4a104c03380c305c619740138bc111722eb2013c3cd079e41bc03380c3018e00c406d835f07a60f444038b81004e331c6fd8df90e6e1e9c58483632871009e018835f018e201c06d8027087210241f78e0717621f7c3cc8e0d20860322062c0c70062035c1af40b38306244a019c0c7006202cc1af401f8932031c01880db06be00b400f80330a1a13d406280cb094a201c5a683d71749032e00f80c3005a00cc063881d232e032c0cc840a819700b42c380c3232e207424c803101b6007c019850d09ea031406383d7128e07cc55540c98dee4232062c06701861d5c17180c501962d52062c0c30eae031433c8689041e06bc063803106be0f3c4038b81169a29345d8848706520acc2108d2d07de1bdc44c8e0121021f7c2694033803e031c018835f005a032427980df0066033c059c9d9100e2782019c499018e00c406d835f006602cc25283d7100e2d3206fc031005a030c1e883cf0f4226a2067c0c700ce00c41af80c30eae0b8c06780d7969a201c5aa40cf81861dcc03383d307a21d5c39b87a7018a19e4344865d041e06bc063832b00620d7c01683cf01961d9c4038a4d17622c240c182b31a5a07a4167889921520bf40678a150b06139a065c0c30eae031433c868900ce0b8c0638bc114aa2ee439f82b303d902ce063832b0932019c01880db06be00b406183cd079e2e945a28183100e3e94252865d103a0b8c5068c1d0165032600f8499018e019c01880db005a030c1e983cd07a20f3c28b876d0e9e05bc406873705c6078c3c987a7094a0ca415987670066060c0648b4516f23e9432e867f03fe07a45d040c987ae1d245798b3d059e121c953887310f225e486d85e70bda0832019c9c307ae274200fc0c7005a1424278850b003e0cac19689d8803f031c018835f005a030c00f80330eae02cc5d289d116f20b340c1880701aa05345d689b510e620748cb865d141a2aac4698d19174100ce063803106be030c1e983cd0066201c5d286bd0d0e18a2019c06701860b8c0198687175902ce3ab875b15b100ce03380c305c603145d6401f879a0f3c00f865d083d007e063802d0186032400f80b301b20db44d7401f819202c43a485e5005a030c019801f01962b843ad80d919ca0bcc19b81da8197031c033803106be030c4038781131e2a6406580d7171209cc56840d781f2031a065c067018626dc13989e081931d240638067018603240658781131e2a6406f82e30eb62b4406b89b681bf00c41af80c7100e2e244f080d7830648ba065c0c700ce00c401680c315c22e044ec875b0306035417180f5178221cc43a90810596256407d920b0ad228542a2818f0b9d0326063803101860b6c0648b8113b2060c06a895f037206c45418a4d0d8a0b0c348870c81931d24063803106be00b40618781130e263c1658a9906da0eac06480d914e1032601880c30b02) (ReplayFast.packedGroup 6 0x4cc024812508f61a840358fbd089e0f2424784951b9a32d46e48d95081a0bc41a788cb1206495c3758dd3064a372a24ac6ad002a113c24a817108ba367c6d18ca5081a08141de8905231a1bac6d483251b41125623d8d871af20bc41a788cb0de2495c6c8448f824a021c23d806b1afe370465e8d9705fa4124028830922e20eb21d8c6f30dde0e3c99583b10dde0ed46a78dd91b8e361412883f905be068c9468bbe876311ec350806b1f7a46941d884211f5a09ac112848f078702746aa83c31a860d3c6a3824317b5123e1358cbd0aba149a244c09d1b810ec6135813f08f61a840358fbd02a2150429f8085002e0ec488384319922027465e42d388620b4c6b84431812e377c6e0848f1afd0e3e379908d025e0f240928431071e015c6e38d8505fa4bb424444318de64234092812f08620f2402b80971b2e370417e8d7e892300f4973448f8bea0b7c121888c89133d5c77282fd1e1d121e04e8d4a890b0274124803d1b2e110e221807088ff326c6ae444b83fe424a14dcd3f1abe358c6ae81a3007601c480a829a8893440c7628c9d013e353a221c2f110a511066bf809d1a810dd66c28dc7007e0dd221cc43922e505c611d81708873436414f44319aca0e8e1d1814d1ac600fc6ae438f9d323a241c7803f086105369768d63029a3572218ce991d463a340a68e8885370d3ca22829a8843114c29b82128657027c06742fd807e068c1a7824305fa02941954415807e2582209c0771fa5102e6ec80931b650dd616f8dd906ea36721fcc03b00723b721aec453042614d41ae8ccf199636740c286ef069e08941da8fa507df107c5f341c1a04e07021f6c453042608fc28e85371b3a0f4e1a7829a87a3127425188ce879f168473f43b1889e1a8476086cd0de20ec21e6c23f18310f1697992550a861c8431743c3840a351a1dec86911220c7a06bc1ff01ae1f521dcc06d221207aa1dace091bb208146e343b183fe1f521d7ce09072737641c98de8875b17841d5c035092a02ba1c9ca271b8d032e03586a108f63ef4791848f009e189422786cd019607fc10e8cdf07263b2a1d1c24f1ac50e6e109801f18890e4e0d585e30c9e45340ef438f847a3a8a1c6c5251b450e260918d98870b136c585433f899a13b419f41698f7605a21c1c4b107c50e063e290b886fb12bc3884379947613f479143779d961fbc4a64371943e013c8fe93d722cd0db625a8f22858b1a94162436b8d3e4db21b1c41d14750d8629283b486bf107428d435ba3b2050c2ca433fa2c20fe219dcecb12190cce6e78da5014a435c8f7920c86631a641239008865f090c6e8429d89b60a72196cf8f20ae3d62195c8410856494a194c88124190c9e34a937e864b056c191c5cd08f6021c8d280ff244d0c862d580ce863f00fc12782df19c6093c16f8e3c862b0bc448143079c2a1bcc70b42fd814a068c1a7883b11062e2a17dd1f317150be623d923085db1a540f942e39936365a16cc40707d621fc7d242d39aca289c6b142cf9bb6289c6e442cd9ace10d46b142cb932635ba163c7c10a9e4dfa155c47705550b1629d81ea858710d46e842b78812359a159d3550a7a058c63c42b1834200d2157c53d28590aae29d86a903d50aa69849340854b22044539446853b115429885bb25aa3a4444d429980020202143c27b18ad07e618381f885031154034853108f207aa13ec6fd1ae109d601f832484e71f3c8d142718d32092c11142558a3e34ba111c7c10092114490d83e5093217945839478837f09743cf41b98f8203ea0dbcd73000238a20cec24f05be1ef41bc4153881e3d0a067cdb1036e02446b081b9033a054c6dc840d019e06dc0df823300d611ec5638cad1b76008c00b80510446093434c84b904a7113422e83c907d21794359895d136223ac462890b07ea147424184cd03d6167424b8ca28447033c23d819d051e2b2c0a98db9037236ec206845d079236d434c8cb91b6e058c9c28d9284431a6410bc24d00762b8c80441cd80ae07320a9c19d0dee033e0ce80cf02a63f4a00fc01f16b5039600f80e483f3007c0fc4213803e40aa108c01f2049083e00f857e8417007c4ca4209803e3f32100c01f0dcd07fe00f91ac83e7007c8c941f1803e0bb20f6c01f1c89071600f81c483d7007c22541e9803e3fc201ac01f0069079634c938914c64022065c01f0d9a46b406541e38b1a031a0dfc1bf036e36bc50b809d1b5906e60dc819c83ab14a45198579045a22245c541d384ee4b9a0e7c24904dd0736142869f1379071e1218cf48373054c0dc41bf82a606746dd81b99fa61bcc06741b782a635120d8c5f51fe5067676281539b62054c0ce81b1009243ec885904d0472015c1e48dab1b76068c0db8db5026a04b46bd89191b2506de02484510792118c3e093851b2604a46bd80fb0bca17c41f2841d1b7106c60a981b1033903ee34c824301f506d667a8a63277906ce4549445171506c602b83c91b5e10240d9845512ee36ac0d884351b7506c622a89771b5604d46bd8daf025a364c0208325036106ce6da84090792118c0d98dbb0f82092c34c93851b2604a46bd80411e7e2cac4738db913621bdc9de8dbc8367102482b910b1b5601146bd8f3f11ce22b41218cf503631bcc6de415382a635820cec153032d066e28f8b028333284c47041979ac2025c6d6419385e6))) (q (q (ReplayFast.packedGroup 6 0x6540978e51097a065c8f4410584d601a422b8fff01ae14e415582110de61ab400a806111ba4c7c37780871336162c9018ec70e6e4afc20382250d5a0054167810505c505366f78da31936362a082c4c301fa0c743c482e9020a145463b834881af035c379826b078a1bbc0a6841720c2486c24c835d012e0e8a1aecddb1afe365c6b2835d1bb905361e280d70de609ac8f48195025e010c16984e1012e093c0a643c584d61bbc1e2904d082e407a1e2c0d70de609ac8f48129032f0b4c270840f012e35c20cac195013e065a167cdeb1c26103c16740d784d61ab400a845700d213b406b8049075a125206bc26b09da133c88986f301ae49fc17184e1040a123c8f642e3892e37541718d7e81af13b4889826b00d2115c7ff83c50de608944cd811f00c211cc2c28f650de2510406b89650dba20fc20284e917ea13dc5fb84d30cbe2fca276c99b04d601a422b811d1ffd13a603084e8875b2374030806908ae3ffc239812f2092021c18483ac89d320fc278840489c337542078dde89af05743f88594877b11cc1de44d397d22fec5fc8bf70ffe3c9a267c45700d204bc022849580c211cc043899b07da17840724489812a36d21d8c5ab279509ae1d88dc704d60ec40648df684d71bbc13542f19f523ffa135c3b11a9e128c1d8825b05e2498c1da9263044a114c10983b118f6266c08f826b09290bc61d882f11a9d0fae36e89de85e31bcc84683b1048a38141f5803b07623674038885308e60bc21f5c3b10de6376490f9114876303241f58dc507d60ec46a343eb81920fac6a686f309690fae37783b1192211cc1f586ad002a35542448407081e133a244c6f3211a0ec41f586f31a9235545138d4b1922114c3568015042614d42998488899f133c6a544a9822e002403f43b18de642341f584530d5a005446e821324c614d429983b1013a12246ea43b187d6114c109851d24c631ec23983c7013a32741d884a8899f0f8473884b90c42183c00c801b0411122688383e087d703241f58dc51a8e12246a3926327e912be0e98d9887d7128c1f5803b095e498c04e8c9d13363d940a8827725ce365a265c09d1bbd0fae1f58d50898f13342bb43eb895e128c1f591131aa90fae25784a300c22b1c224918b1aa6167c22f899b02a2350c6a4814307d6352c22784172202480c96e8440897b457c20b801700422f3a257c4af0de6032425ac09d1bad12c604d80ce895f03246a644ab85424232253d0791a990fb6617808487d7103c51341c183822eca1dec64506e6138c1d643af976624b49a1435d814a43ba062c0c515723dfa062c0c51c62025c72a40c5813a031215ac45f08c63aea064c0c9056a415c196c6f308910ad637783ed0de60ad41f58fa5075d0ad619686f3019211241f683eb056a10841ae42b587da1bbc064832d08f61bcc2248457042637641da8db31b8e413415a813b0d823c0215ad04d074e08e40248457025204746c28acb077a09dc45982b487db0cb403580c90dde0fac22e80cf013e1bcc6e08ddf081a0fb46ea85d711be414c808890727de376c210820b1b2e4f746ee43ed865a03242248457042614741f580cf013e1bbc6ef840d197a1ab400a845d030a376c2d592690de23792196c0c9065a1bcc1c7c40b1ad50cb61f580cf013e1bcc0ca42fb84f20d3c1c740c9865a415c17d84a70de603246a78131062b36141f68dd881930c54253847b05f61bbc1f580c91f4a121409184439bd238141248d9d007a110a242c4851bd10326253847b065a415c379932b010e46941e18f0500d61bbc1f586a10c4a0d4c0648fbc890b38140e78d84862b0cb482b8d4f05f70cb437784a700d61bcc17d809d1bbe103418a86f122ba082c6f28dd51bba00f4633890510aa092403843158dde0bec19684a70de602746ef840d08f6415c255826f9baa02746ed8249090a09bc091844085f7129c19690570de601ac3778d55062a103422984210de2082c109851d05f612a6098844085f7356c6a18d53069e0bec63343158dde0cb482b84a70de60f0c1f584ab1f4a415c379847b08ba12a409186f11aa2356c6a48d43047a0c548c644a9a0ae1bcc6a5845d088212a46a892431ab512a682b86ad002a12a2255c4a7010e4694196847b00d61ab400a90570dde0fac35086f30c4a0d4c7de83c31e0a03261bc80ff095231f478a80c9033d12a678a8322894f0cb4252d05709471bcc846449d84925122218c49f008247021c7c23d24ae4264465432d871e1bcc37783eb1f4a10c4196812f024a125c6e68d951afa370c64d8133059d125e12781a3087245446c5848f82e2368a21ccd8102e23662196c12f024a1ab421c8ed91ea63c2464d8133065910e60978243034637546ef85f520520b7c6bf44318dde0fac20f8fa5044a09ac21883b517ba092411e8e56886310c404e8d471aaa289c6a544319a9237546ef8dc1036309240d843c38862333a1d8cd971a923704052824508710e3e379838f234a1bbc1d8812f04d6048c83283c3044a0ed4247823d092b42ac5ed448f84d6395c7ab8f0f048a12521e1c38f234a11ec1d8812320ca1bcc09786a100d63ef4377822504d614741e1848e892b0d3c5ed448f9b82365c6a481a3069e090ca34923110a50ec637983b1024a413411c848f06e906761d4819c891f0ec41c786f30dde1ab400a904d0472) (ReplayFast.packedGroup 6 0x2140c7826b288237da0e2c3450279047e36382130f62047c1a38cdf20ba07420c5c7b7031607643c4813c8387101c51d8fa4805300b482b8028818303040b98ef918b100a637986bf0d8200a4016801d0c46184406486a1018a0f0c224847b0426123404381ad278e31f47d4833d031a04fc850804b152900a636086bf01920074379802d0c46184435080c50786112423d8213234a3ea40d6802900e60706172813e82e731bc63687ff18d500a623d89550f620d64189829312710076377801d00523d6c10540e18ba2337c19e9005108900a601686f30052415c99540298de60074229802d01c211cc350829505a600b400e86f300521a840b9850f089105ce016829505e100a613c802d0de600a418e8269071d00a601682790de600a4182830d063a09a41b7402980ce00b413c831d003a114c37986f118f611cc35085c9038208740e581c3026200a43728173027a07140cf919512ca4e720e0c01d04f200b418e8269052a1bcc17787cf09760b9c81f81c085cf1e24173876285df1724016829501c22c3c2be8019005604c40ee82ef21ce24040cf431d805a0074350829508a61bcc07084730d9a019c169d07114b50a5618b829484f300b4311801d01c21a84356831d04ca30041698278863b0c7400e8317005a0384311830d161e15f40158019060a1bcc0988cdf1fa10c7618e829588e61a8418d88dd1d521bcc14a431d803a1ab460086f3005a0bc631180e104f32c3c838857c83df010401e8d40838b11cc1b983fd0229062e3db86e903b104f666f821d045240140f786ec822b40fc896831c803b00b482b802d022a188c37980e10d42019c35f801d05a609e409f402980d601841d58212803b1bcc378801d071e0efa00ec6f30d420b4c37981150d7e019c016862301c211cc13c813d003a0b941b4401d805a038408a86230d7e019c13c86bd0d8200740148fff030201ca00ec02d01c2045431186bf00ce09e409e86f3211a012c239806b00c202142c28035038a062c1b3801c83830704846427980da0bc20e0c473010a161413c41158de6070408a813f0de60dd4224438f831a07021bac15121190cb60718034822b045401682e5065a019c379836f88e61a841698369a08242321b2c03d230d0456379811508e600b466f905d2605045608a86f30381045619686f306d24234196818b031a063c091802d0de21bcc23980612086021c8c582770dba1b8448d8115046229f208ac06b0d8a07a405f8f23037a0d94a208443022906f66f28d1d03790da60c5802d0d420b4c82e91cd211a0d9e0c5818d00ce11cc82181ad0dba0d24281883e86cb30ac77c8c811006317a169c47311ba394213cc06708e63d9404386dd25e109ae1358c4718a909ae135836f06d23132135cc3706ca30f2118c061075a20fa0e0c99b211906f67928fa3092239fa0d6c0871e0906162658d54822b39d41e78e7681af4eec6ad407380e630142838c4106ce313a039c3a5228a3012016c02d019237dc377802d04d6035c37983b5044a1a8487e80690416115c7ff8d9d1c0e37640398d6b029606048558bd104f22f94341839f254a4b92039c02d1b8e09ac06b86f31bb2093c35090fd076a0894034820b08ae3ffc0c090ab17b604cc030847300d201cc043808507da03940738b6b0359035e377802d01ae371c13581151bb2093c0c283751ad604bc2054185805a045406b823104d5045608a8f3904d5045601680d71ad638247028dc71bd217d437983b51bb2093c0e08d85030a36748558279022a06f20e0c5f503810a962fa83ae81af0b4c152802d199609ac667806908ae3ffc2a0853f01ad0b4e0168dc704d6068c3798dd9049e38247028de9072640842fa840723b6223c44a8e072022239c5d98d85025e04a46d993dd1b390a9683082a5231604ea152c06104d6012403484571ffe105c1de4231824a0e3a0c2c12904d5035e20b8e80805b1bbc11880c91b8a08c406486f3044a37f46eb8205005a08c40648cc701ae1ab400a826b08ae108410981851b3606047d2834f07dd08c637782310de60a941ce8dc0854b08c46e6826b0d5a005406b86f30d4243f403484571ffe11cc105806111ba372c6ca8dc1047a0d3c04283a90286370c20782a50de224146338dd2846309ac06b86a121fa08c41698097026a0e8a169c26b01ae1bcc1188ddf091e103c09a82d2891f1bcc21ccdd5078b012473842318d5a0054379806908ae3ffc28e86a121fa11cc03088dd078a04d4821827704620ea4247840f0871123e09a8496875314cc29a8069075108c66cb8d7f069e068c121946f04610f166d18ddf026a05c46c543ad89d610121d4c049220e151c8fe42fb89ee101206bc0c901ae0bec6e2435d8f620d1a17dc26b06ba1bcc06b83a91b92358c6e084570422365437882fb1ba50ea606b826b06ba1bcc22b821100d23ffc8c581810de20efc6e98dc91b2a37043de83a9069e08f462786c518190d7606b835d1ac6025c3798dc086bb035c6e48dcb0b3e11cc356801504d601843798dc1013e02146d5814302a20d740978d95009235f45218dc286bb04941d642e98932105c90d42e3819e02546b442cf8b563d120cbc40712f904166bf8dad221e365a06bc26b0de6035c0648dd7013e033c09781251b0605c46cd40d78d5a005413586a108e61bcc06b81050dde)) (q (ReplayFast.packedGroup 6 0x35620eec03b04b640ca0ecc46f03461a7c14282431a5d074664880911931072e1ae906500da07aa00ec6ef003907262e093c88317136c0c541c58876078a0e0c545059d05a612b8168836b091c0da41ad8482156a0c7c23b11f5062e23c818e82e711c4187414f8a6a0e0209ec4790565047e12381e48213114c13940e980da07f2070c041207900ae01585e08197106c20140c980d6151a063c069226503161e38cdc8183091c925408b88321312042c247151900b615a8faf08da3ada00ec6f1003900a62538df6803b00b482b80850d5a032400e808b005200b406086f30d8a1894027835309b207640ef833d023e087466f90c881831ab4064801d011600a40428387005a1bcc06386bd0d8a070c20f90511bfa308c60f866d17b9021601690570d5a032400e808b0052021425186c5005a1bcc35680c9003a022c1e180ca810b038435680c9003a022c01480c1041601ac0a7808481831bcc070847701821ab4064801d011600a401686a10386107c062806b01d2074436286c3058a07ac29c8109043a337c08f813d0e6e4f5c3278b77229a469c821413d8d8a1c7c3e880c7183e308c32f8c20823f0c2c18d82288213107c5f58aed08922ddc4f140e98f6e26b43a781d90faa1b2c00f40e1805a415c01680e122ba00b40708f230de6113c35680c9003a022c0148baf0f4a03a2070c6ad0192007404580290d8a1bcc35680c9003a022c01480e1005a062c06389ad0386107c66f8c23182a46544038c2481c3030435680c9003a022c014802d0d421b140ec80e1162630fc08f90570211047e3e38adb06e20c2c6724109805a1ab4064801d011600a436280e1162600ac06081d90d86128c23d844a81c300b482b84a3018200b423d86ad0192007404580290d8a07643db8aed083e37f45f58b772085030635680c9003a022c35e80288117005469540298de200b400e80c1005211dc06486a101160844379811f003e04242879051077e03840ad85c3279e04f420f8f23009e0d4c76580bd0356077209ec3bf20a228ec0e54109803a00b4064817281c3413c604882306821c7c46a8938811703040148477005a1a8408481ad067a1bcc35f86c701c204f40ad808a835b042421980c1005200b437986bf0d8e0764576833526c20f040ad85c301163b7a0c7c15b22a9042600e845701920422060c6f10052007401686a1023e01ac10580c1083e113c31283530422143c09f40c1805a1a840c7850f0de6112437981ad19be00b4350818f0052047c035820b08ee070436381c903d2071406041e98426056c03584770d421dbc370820f0b12146468d41c18052056c3798cdf08ee1a8497e90f303820a5419b86e11a35070601691a722e106b6379802d0d42063c28784490052047c0c781c10d8e084401686a10a1e28ec00e80c9035a1edc0e5d2fb04ee2ddc5f58e6d1f2a124478c41ad823e00a40c781ad00590706379802d0d42143c23b801d0192076457687b720862ddc3708beb1cda3f2c1e68f80837b170c76f41ada0ba45c20c7c02d0052047c00e80c90d7e05ce663839a823f129401641098de60312074c213018900a63788028818f08f41248e54810b3edc73980911d7d00a6379802908a603a404286df003a0324062907108924694063408581920074016802922ba1bcc0e1841f01d2114c0c58085018a084c2248d4d0262156418a932702e50216064801d0de600a4074808503161edc08483bf06820eec8d2908c8213114c35086cd005a007406480c520e211ec109811f038a14cc2ac905d0212410a0c5cfb71ce602746f241098eda457420f81c316ee4f5c1358209021220044048c5a81d3415c0164085805a007401486f301920314311861108a6084c6638b0e8053007401680e9083e0d4c35080290a1e1bcc2278f230a0a0de4064818b017a41441df905d018a11ec042418b803a032406282130892067c08e813e81d3062c01686a10052143c379801d019228ec07481ad072e4c2c395818f04720b04827885105a63f2a0c7c02d0d42143c00e80c9031e03120d6c0e9031600b435080290a1e007437980c9018a06b423d848d058232141df905d010b063404241ad8d424bd40d6833d066a07620d6c48d027a0f040d6877117d634c2045c3970ede11ec370808b1a360cf457640e9805a1a84014850f0de603a4846806b08f6063c22491a50d8e031a0c7c08708f61b8482191a713e62bb2074c02d1476062c35080290a1e00740e186f30192070406080c5078611246a6847b20820b940de40c1805a08e451d86a10a1e00740e180c9018a0f0c224847b010e410407481cb20b603040118d4d031e126406681bd890a0274137418f86ca3e4c04e8f768183112483881e92086021408c8277031e03040de40e9a0ba03a41a441c181920074379802d00521a8428792f504f20a5457680c507861124042904102a2070213cc6f30052062c00e802d14764bd4350850f03b2337c10e813d08920d0c13c807285a739b47dd8fc328723e5214ac337027909e6832834702461cb438e84e71f09062e3db802d0d4200a4287801d0de603240c580c508f6021c48d905d201507460c28fb0831700b43db86a10052143c00e86f30192062c1a09051077641741ca81d10189062e01687b70d4200a4287801d0de60324062844908f6062c0e2811f20ba) (ReplayFast.packedGroup 6 0x8e40fe80b10d2e0ccc6b087c10b56088c20383a8866702546d587c1036907f63678125025e03fc0e0c4610976167c98d81890bca07048788963136240c4485902e83830ccc6c641738b5605cc65684171a7a14ec0fe417388e216740e08a2302e6105c69e87eb03f912f66d284211b9d12ee70e8c271b4112de6c48d7b246a3632257c7b9094b1c0406b44a38b3e387203cc0670d9e128c7e980790122129407f8d6e894b02446ae8039248e12dc6b94079895e3f4c36784a51aae03fc03c8d52895f128c25780911aba00e49238d7301223f4c25b91e31add12de04884171476358c0ee84b58dfe035a257cfd3096a355c25787c102fa24bc4d88c16896b3f4c03c84afa3c6354a03ccd3f0dfa35549ac851f0b3e11843de8a8124d21f7c497892712e624ec49188130af6199403c86d8895310846a344a39fa6128c3e08123094a024413092471abe4ef400393a2894b1f0434b84610d9e34fc6a180ff1aa6052ca35817c894741841ef448da4de368a1efcd730122355a1dcc3fd068d02fe20b80be82d705ac24640af88ea01840359203080a10648d9862d03f61cc492a81eb015e0f7c01a4347889e18841dc41cb868e1ebc0e54497882e0134260900d07cd04565b7840481ff045407f4433896e432a1c1c41707050dde3b88d3c81ff105c238915f09be170c69e83fd002e019478b865507ca1cac21993770b2205743fa938301fe283a08ac41908e2457c26f85c307fa01941bb815d0c1a04520dfd0a314c606fa24ac963206205f20dec53d091641dc0de43c18d3e399ca2d82770696020c565802328e10ee67f083b8817f20fc030806b009243ec90d92210782266a015cf650512487c4cd918b08ea01840358451009243ec097802b006a038c05f9203080a45249094003800622a2247c4172405123622f859f25bd112e1e482fc870f11440ff905920d2484a1bbc4710b86457c26f9377002e00844cc9184862711dc189841707f90dce3e0825d07510c4e20b837308e6170c26f8d3d09ae193407f83770a2508861108b1e85f711cc2288069082e22c490d83fd06261d747218387082e486c458845100d234f41558e6e83fb22c4737921a8097012c0fe82fb08c204946cc82191be2415c2108dc285f711846d785ab05f600046f3869f1336050c2258d991736240c1c49203080e4c42242c4070712480a225c2fb0002379c7b2827700c21a7c6d785ab08c215149808ded0a3e112c6f8826720ae370c0d182431a5e29d437f85ce88971a7c1258a068887167c4cd814300fa24f444284cd12120d94901443ba7022e6a210c5250d3e51f412188ad0852231a201d0571be10e2623a806109c6137c1f64349a216011409d41fd809607f46f98d67003a118c6f88349043236621a4c04b03fa049417dcd6705cb02546d7422b88360ff2110c34f126108661258c2683fb37cc931801d1be2379c1e4845d02020c8434c8ab50dee3e94170821922c9040609294808097352c0258067013602446d78dc31ace07f46f886fd020237cc01d8def24c211844298855124624148bd8ded0b3e147c375840724f247920fec1011be600ec12f80591bde01c442d89b127fa43d2080c01d0dee37c41108dee8097019c6a5809b012236bc6608d67049207f46c0804b05ca37cc17d8df104ca1bf46f781011f4a107c6f3822b20250bee2308249184e0e22172c01d24c62ad48a98df102a24c546138d9883fb092401c8bbf03fa214c6f388eb079211741728df3248e43a46f88ded0dfa45c46f7805125650b9600e8ab522a637c40a8931b225d08666f6852502c63662080c26508ea01845568f071eca0ecc10c810105ca2dbc1a482fb107d0fbe01c81fc875f093416a417b814a010429283af176639a40bd906c879f097c9d691c2879b167c28f8188878302fc01a43bf8a52052c254439388be0e4a1decf3f20aa305a1ddd015177d0eb6386801d0e150a3601d828c8757102492243a981b6116c215926709050e96231845f1c6d0e8e9118bb2873f44bc4ae93d0865b0ffc92e832c873b113433a91fc83071a7c13d81832509066e2cf819a8737167c28f840908610e5e1a791c6872b0294942425180760944038439388c63b3a1c7cea302963c3a082c135009204b473892b7019e101c082888512124d1a1c3d25515bd0e062038b1686f304cc6ed43759bc6268c6ef4371882e34e21b7c52908be0f2491c43698f820c6a1b3c4070c6a20fa1b2c4070dd50d76223892d1e7d0d1634c935a86871a648bb414f883239c425c801b097211342e3814f0166186a1a0c09d1aad0cae099832a867b380c6d483c927090626458818924250cee6fc8d9f07924e6a19bcd710be2358a18ecc2725d90b1e9b88729058d0c6e3758afd02f9046e235912702350c567b482df1de50c4e3909022861f268c69c430b893e33b479f42f184ee047a177c0391b110b9e5278c2885a7105c7b282cf87c22dbc41f42c18932166215ac09d1aa50ace05d88710aa90a5635186a5067509e625a8d4c83c7078c6f14273a7ee3562137c091053509ae124907c848f0a84224423b9b7a08a604a8d74843b026c6d7421381363582108cda11b1205c46e5420f88ea01842d2846b0fbe242c48190c512e6248c31a8b37080a10ac26341fda43e12bc7b241e9880e34e41c841e59b4e05c46c741e3813a))))) (q (q (q (ReplayFast.packedGroup 6 0x40fe8ab508f6114482682391e7201ac869811d03d61a5418980db1c390c4e22e800103fa11ec228806b156a04740f58695209a08e479c86f7140e147c22e83c91c4610348b241fd9e720aec71490d30d324d6c70f41c1837211741e4904d04723ce487d812f024a0704563915300a24c6c25d86f903fa167c19e87c1070249a20e0c125025e117482682391e7243ec15d917b038106e682682391e7237fc34c81b90642036e138840701b506e679c8dff209a08e40928d9b184e45ec98a400981ae06e422e8009003a11ec1478acb02860774067809b1aae1a641898d431736249c1b086f91ee50c4e00e809b1aae1a64147847b1596058c26592bd12061bdc177c09b1aaa10349a342c1819e026c147847b1596007416084cb02c605f2160c01d1aae147c19f923483bb454c0ee86f9262d0776147847b1596054437b9153263611741e481dd05820b2a0eec28f08f62b2c0a8915326361bdc00e86f9017b117471180bd1c5505f66a182191aad00260dc80d700120004856408380760f3a004c1b901ae019c041800908ba0f240ee82bb22f605f215dc3691c5105f698d817d049a0bd425d41dd801245ec2a2831303ba117415d82ee86270d4c09f42bb88ba51a442982bb24de3682177c0b91b290aee1e4803b016d02f62069268801311741e48d591a86149410c914b1f8a355c00488ed0dfa4acc6aa408383720f2406b8337037a020c126812305dd020e06b81bd0792020c7148e1d062602da041c0d7037a05441ad82651476189479183530a0a13f40cf80bd20fe469c15d808286b70d6c0eecdd11c3e07741b9c6ff1c590d6e0a8837302460d6a1b9c1411b950d6e0a883c9028202dc01c8d7c85df1f041778e1f1b1e147c2cf8fe885df0bd41779246866f356434f81bd1aa6167c95e8903124e136c6aa82e39502310a0dcc0d71a9a06e42588223803a37fc55a915302a24c5410c8d9a8373353406b8067263238040dc81bf8172366a0bcc6970a4a4eb40bc902c8173149405c41b99c0235340dc8dff014e491c06780390246360a0dccd4d1c024c6404d80cf02a205046e286fd03863c8c24c917b033637ea0a0c24928d240541e040d781ae06fc00e814108ba06e41118d5f043235ca111c1bf003a035c0a083c921f606e402b8095019e04bc0fe845d0f8208646bc8d9501f617942f888b1083a0b2a0fecda51b9e10546c641b9a1f604940948321016206e420e8270828335a40a08d9b08c6007410c8dfe837f035c0fe82230792413411c81bf1aea03dc6af41bfa1f63ce4826833704724c6426984c7050a06fc9c28d94859708646d1422381ae38046b48f3921f641346ff8dc504720a140df41fd81ae049406783210452025479c90fb209a35cc6b182390d2e0dcc20382228283049417140d78282035c25382cb0b5207f2165c45d0792007416580911abe35cc292835a8597350c37b8525003a355c22e83c91aaa0b062068d2081af050416084a71fa602441f985a90b3e0b2c06b43f3803a02446b98fd308ba0f241f98d6f0246264c6ae80d706b610ac16e43f3803a02446b98fd308ba0f2428f824d225e214c5df81231ab90d6e58f833fa25e249a160cd4d1fa60b042d4859f01ae264c6a942c19a7e118c37b801d1aaa103424189051096130a0a0d31905820504139833f005202446af8d7308b216742d484810b3e035c6b7835b0e0235c21adc3c90a4a1a5c2168885051625ac476863911f20fcc3698009099a1f741ad445987924eb449389030122136c8eb84af1ae10cfe0a09319005202446af86fd1ae2139c19f4283850615e219fc5250792103434f916482834c646ac8d3f1a9a350c29281411aae0a2c476935f1aaa0cfc2d484a4867f34fc292828b11da4d7c6aa896b0792116445788630d2e3f4c02b902d080e0a149c4807f0dae351c0a1814b0fba086c2cc861f1aa60cfc2e185948283356498c814109cf16a425a41419a9a34fc0a084d98dfa3552160c2c11fa6048c13980290122357401c84d9248e35ca26cc09109b22154482827d081a494425a44db881a4c4226cc1231aba135e1248bbe85834c646ac8d3f1a9a12f416085a901ae1c046ab848116fe3552160c1411aaa355c26187c112c606d48188d470582155a25ecd3f0dfa07366aa8639081a07320a0d35f081a456a03cc04b00f202fc0a043379c52118425e4141809601e4931804b00f2050419b44a99aae029c6a244979b4a14940be44298952350a0a0c04b00f210a485684290a8a125c0a044cb9aa6026c6db449780c24c042148497014e35146db9247000e0bd224bc42920c217cc6ab4429a43e0cde2a2813f05f73d9420b8497107d05f66ab8da501731a7c124834f0852479a03cc06700f205f4265801d0dee43ec17d80b102e606e409484d31ac60cdc05c8d5e89a7118c04a82191b2506e626980951ac60cdc0dc8d5c89a736e46d58d7b0f82133e2f880fa82e705cc1d842fb8dee00742a28125209a098c17d44cb9aea118c1148f391b7a38a4263c12506d308646d3417d80f2019c0be41fd8df2035a0becfd303fa03fc26380911ae635bc13087c10b3e147c1b4817d1fd2101c4978d5d1362013426091df0d71131e6ab8d530f8205f449784c59362130a189c0390246363207fc31301fd130e60b8d5683fb0074139407980ce01e479c90fb209a) (q (ReplayFast.packedGroup 6 0x2446b6809b1b6a1bf47098639081a1a7c1e4814f049237241a98d8722f62efc9688e10829f04346cf814182a20502086c15928d103ae6fc8d51013636d40488d6d1c2e11741e4869701d6384c2068639049a23bc13b92fb1c224b446a8824d06762efc0918d8681d7385c34b8df91aa2026c6da80911ada1174033917b1c22354419d81231b0e0b74015c7011c31006e00d8009078a00aa06bc5bd1b7d020e04a8229025a358c6ae94871abd00ae87d802b0dee384c00e8e151b92020c6c385f101170cc444b80f4810700ac9318d6d025e1222015d0fb017e372401580319b6a02546b6402b9c2e0494015904d1e72367c6b682391c2a0a1408f90991c26257420c81888037002401892631fa600740e2844d003634fc6b984172202049c591824d0535006e0e2809108e600742268417220239c425c83e1195217240938b231a82005c01b801b1aa6350c6a38645080202942718bab07f60b7c07593990c6d00c60338009038a022c0418031021a01ac23a88dd01ad0436109810c806300c4041c10d16ae020c7e983e10bca2d5c0a78e29167e363a0a7c5f3014e2cfc6bd4083882e2c8c04182d31aba35d46b88d7328a2358a041c083029e35746ba8d7309a235da086cc911a7e01ac23a810d01ae355a086cd590d5a12a40418d5509aa3d941788d468117019c00481c500ee022c7e980910062355a045c077001207147e980910116049c6aa8ca91aa6356434b8b571a82350c05284171646351c12e9009152218da045c0671952354c6ac8b571a8232442268419021a022c6a38e710972053c2e4801b0ace356c0c9861b0f4216943ef8c48843f117c70f41f99a7e12a46ac41c583f207149318d6c83f335440fc8e15043e361c0e28d6d0136266c6da814302b605447088d9f157a091461d8dc8843f07e48308e1483f3385c6a881f91b0e02446b680a71b6a462c90f8e1113360c0c6cf41f9838a0bec6b641c581223542064c0c90e4e390a0d4c75718c21f4a03cc2ab086601e20c4d13521e105e6226828f08f601ac2dd853116960aac51186a702f2062409b81631746260c0e541898972113496a8adb20f643b20bcc4b9089a182c2f4861a810f2b1c00b80870dee113425c85c923fa2dcc0bc84450d52159c3ab86f90fa505e68d28ab5089a0a3c23d806b233e1bb437c81c482cf050c80890391a1d0426229847500d614c4084838b02e60b140f58fe102ce0df43fa41738b7649ca0acd01528f905561bb80ca80cb106c88885c309be34f40328aed0cf61874535851081b744fc4ae40d79ce2105c1f084b9003618848a140b3882e0b3a041c419107e192c46e8ac3021a0184556931d0766087c2e4819302b100c625c8e71082e0f842e4801b0c1e188425c844f01664644883400980123754018801d1bc2020c06d8d9701ae375c22e904d0472309a06dc15501b611ec228816309162b2c1cc81ca82ab00746f08ddd08be147c06b8dd70792413411c83cd0d3244bc2f28e4681af035c06dd04d04723594231801d1bc206540928c271b2d020e0048031003a37846a480db1b2e1494846844902aa462c97d8dd704ee0f2422e824d0d3244bc0414155801235246ea803101b6365c292801d1bc2377422f859f02aa375c1e4824d0d3244bc8b28853080e01c401b867282ab00240188dd501ae423206dcd49003a3784846847b089205444cd8acb1bae09dc1e4845d037a093434c8ddd0a3e4af4041cd2f10a629e2018c0091baa019c6f18461010600c4826823901b6365c29280af1bc21a5c0aa8ddd02be375c629895d11c5057e34b8525209a08e4230899b2316050c0b98b9b03122574608415588c201240578de10d2e413411c859f079a05e42f283c921e2375c21d895c81b7413411c8de3024a36b42d581551bc21a5c06d4155806204946d685ab009201a46f18cbd00ce1a7c0aa8dd702be377423c8d3682bf4af448184db102a377a0aac06108ea266c7b292cf0b0a057c08c81f88063378c2308195209a08e40928d970a4a02bc6f087c1277a2c5c4ae8c53082e00c2057d05708423702041c0091bc611846ea8d49211a02bc6f0869702aa365c2928449035245c48c592fb02b6005c6eb827707920a2c8a7808312d618e46e08b2f1bbe1f7430f85c3083a10bc1f241a99bc635248468de102aa365c29284491bba167c0d48441020e375c1e48c53010640b44938dc1080e10342a88ddf09324b620d4cddd1bc637840d48dd707920bd20d4c59f0a4a1a5c030847516c61f7c6f283110e0d05566a48de30892048c7568440815f00248468d491bc6118422480af08f2056c97d92f702aa02e46cb4155a682122a057c0091baa42346a48de308c237742cf851f0442365c0578dd707920554220869f21d20c0449382450aa2370424c8f2282ab00246f18dd70b3e375401783531bbe37040d484da815f167c22485451eca266c0a1815520c2110496e80ae8443147c2cf844902a2266c6eb83c91f8a43a4482892709b615443bb8dde83fb013c605862709d60f920e0d2fb0552122a0dcc52504960882083c45f0885035e23a80bd80c20fac82140799816189c26482e7020d012e20b8383068e22c2004c54500ce012c03c80d70012413479c8239037211740e08001019e0c840fe831302761bdc16c86f9017a1f041d440bd9b4a149405e431388ba) (ReplayFast.packedGroup 6 0x10e404140c98106006c6ea80c91bc600748be40c9803637040048ddb010604cc6d681351afe04b4a438d968107006c6ea80091bb611340418449019200740458de1024e37746cb80db0036375406a804f001239c46ed40d58036112404180091bb603240938d971baa11340458ddd003a37846e080d501b70dbc6eb40d58036032400e8de10d9e020c6ea8f6505e20dd2064c01b1baa00246ed80d5019245746f040c981aa006c6f18449010635246ea8cbd0012376c0338697019237740758dd70972049c2e4909501b6365a075c01b0012376c6ea84d501a9032612680c881ab006c6f184491a9200246ed8dc1024e04346cb40c988c211241db92fb02621f7413b8441165e473c5df401f803e0a748ea40ad87720cb2054c78f06bd022e035853125f608041db40878106006c00483790329020e00d908c80b3327c47e401b8012006c6f5805908aa020c4bb81351b8636040438df324c62b1c0968de700a2112c6cc408788aa25dc6e180871bda04d46c09459025a3662043c243026a360416f81a302660a046d78695025a36641a780a524da08da041c01b1ace00246f5805902660b9202cc009003637ac0338d4b00b2026c0488daf1ace021c00e8ab522a6049c6f881431bda36641268abd0105021e6f380871f4a37bc0488d67013636bc22e83c91be618e434f917b1bda049c6cc85291f8a4594476896b28d9021e0488d67013636bc22e83c90dee37cc37e8df10d2e09348bd8ded0116360418080868117048c9cd8d98810f049c6cc40838262360202cc01b001237ac6a58411043a04c41f78d8080370024033801b01aa016403480490266033c041801d1dea037c2f280870792025409a90fb209a04b411c80a9158e032401180512436101c0458da51b1a0bf46e7408b803a0254054847b079203ac0458cb50159022e045814185fa368a075cca1015b1a6412940a9816235c46ae808b1ac5021e06f85e5003a37f46ff81351b0643ec0458dc4810704cc0678ef501be020c03b90fb1e7204b42ed8281010e00040db8dd11b4e021470f40879b8a37fc6cd80851bf5020e09980cf026a43ec04140598012006c06a806700b2007404380cf015201ac23d86f701d60f2422e809b158e32446ab8d5500a2103434c81411a82059c26582ef0b4e4d3c481947522ca350c4758d470a3a0fd450f919f099a02b20b3c01d02f1050600e8087019e03ac04d8d5701521a641e486f70256350c0bc84cb05de4c3448140eb810e059406740a99fa6021e00e8087003a0f7c37b8131015202446ae8d710d32093410b89c71ac617945a140a98dee129c09881d108ba0f2400e83df1a7e35546a0805701d6354c25c85c9024e350c29480a50d3244bc054895d044103ae0988d411aaa00740e883df089a16fc09386991a8602940548d47143e12e496a9095132e059c4ae40a9807e17c419c40598012006c06a805901d6033c05490ac81d7006c00480d500b2019c07581411ab238a48ae917b1ba2387c0988d8f024e09146d3852907a50506004801b01d6035402c931900ce05041098229026207548ae917b045a049c0e6869f0792097c206863925a2135a12fcdcd1b46091418041cd8d3e1bfc0e6422d9b96049c0868da083ab04c41e4917b1c3a388c6c6869f081a18e496881271b4a07545df42298dfa019c8bd8e1d02623634093869f0792369429483010af23f14444896b17161c041168b371c55084e0a08d5722ba351c8bd8d5304be1bf46aa86390dfe356c90c896b114e51f20a0cd4d1bfe45740a08dc4839b0f246bc8d8b1b2214a420692d281d7035402c806722f603ac6ac8e011c3e1a641268127039a04c46c741cd9b4e4d4c5df40eb80ce035402c917b0d2e03ac09882130516073409383c902621a5c1148b430bca093435989c712ba35e489f8d88839b049c34b81cc85171a5c6488d531aaa12e42e481271a8644fc4ae8331044342546a342139a9a37f46c182171b8a43e45a140eb80ce035402c917b0442084c075812702620f245f682298d2e09346e58d95060235f2075c12701d5084e06a8059044204c46a08213079208a412fc1271a8508a605282fd05ee014440f42219a9a05045f68dc4828304340a08d9a839b08a40e682208453085c6d14221842e386a075c25f00761a5c07589ef0f761c046d440eb8d2e03ac0e6d13f10a651a2075c25f00761a5c22694690262214c42b89ef1b12314c52f87b50f76029416f851d1c4202ec2e5887a80b33f4c139805907be457425392b901d602446b1810d024e357a075c1cd1a7d016613984a7044208a40488d71089a01646b181311aba03ac59f42299a7e35542068b7e844304c409381c484272fb46a341c58d2e07140488d5d05ba1c046bb41c59a7e350c142824b2132257447b4193812235ca075c5e50972301a06ac0671bf21174075801d1c2a062487d8dc9032635b40e280cf01aa384c20694750b5e1be470c40d59bf2064c6b68cd701a90716092915302b1064e87d8dc90792025402b8db5024a04bc6cf82fd1b0d062600e8e151bf211746a88091013635b46da8ab522a605440acc33b1c2103ae6fc845d0792385c07590fb1e72372470a81591ada0004092812f1b3e0cec6c38e1122ea0bf20acd0fb1b920f2404a80571b6a04940978d9f04ea361a075ce1700ce35440758e151bf2))) (q (q (ReplayFast.packedGroup 6 0x3652032c409081e101c34b81b9194a35e46d18d9b074634f42fc86471b2a086c03241b98d2e0f1c29293ad12ba249c9bd86b0829b0f540dc812f027e118c15d82191af2092c34c804116561bdc0a641cf843236520dcc461025e08641de8d78827f11fc6af4053a2f60f1c6b98da508c6149409f840f00a604146c68179814a452a09fcda519364d2a02ac01b015e00241e3813f00aa05e40dc81cf1aae354c3e0859f0a3e07442078d550dee356434b91e1198a25741eb86b083a3355c1e3918e83730024057817907aa487c0dc8d571aa641bc1ae820e837302bc0a88ab500120f1c01e89451c3a02dc714417987aa048c0de81791a82478c8378f3f098a239a0bcc9452862478c0134055801202bc00d813f00ce01540bc81b9039f25140c941b9874a05f20bcc009015e006c033813f00aa05e46a9845f02f905e600480af0036019c09f8055128a05e4714926303ba088a0bcc009015e251470e845f092d04fe6a889451c2901568bd81790812015409f4179a86234fc231817c820b38a401386491c4501562078053128a05e46a64053804e0414711401b815e002400d8053024a415c097801d00aa385c708814f9b3e361ca2c8dc880ab442c01b812520ae04bc00e931b0dfe510402a840f029e369c1cb8d8e829f4c6c230814f0f7a154c37e848d124d01560dc80f880a7006c057910b002e45c401b812520ae04bc00e817500120f1c0e78e171b3e35b46c38dc9014a0b7c14282fd0346090c84c805500a6219c44788df016a06ec0a990a8839f442c00b812520ae00740e78407081225f498c8e011b3610846e241cf824a415c097801d0dfe06e46d38c9b1b1d06e6230814f24a24914481926f1af1053e6d484211ba500ce6cd8c9b1b05006e057800900ce053c20784d9001202bc033814f0812006c0dc803318a200240578067029e102400d81b900660074139814f081200cc01e83c701220742019c03d003a0f1c90f8df9006602dc70041b98036002403380af029e06f420491e30051006e0048067015e053c207801d003606e46a88d591aa6355417181bfa53e249a0dcc01d03d2053c0df803d081200741e381b91b4e38040e6c1d31ec906e698d840708c206e47b2883f04ee18d4912401b8012019c057814f081e00741ea917b039a35446ac906f0cee355400d8428839b002403380af029e45ec0dfc40f012209f20a7c1bf039a053c0e78d511aa6167c28f8431041f048c6a041cf98a202446b781ff0969053e0e681bf243e048c0f7814f1aa2354c6a0839b1a99053e0a892e1243e00741ea81cf1c2e37e40a782491b921bf41328e13083e196480941cf824600740e780f99c3e4b1c07c41cfa43e0f1c37f80b71bf636241d58e20839b06fc00e8123037a09cc0e68d511a8249149ac41cd812235b40918091039e35720dfc1cd037e35446a9935903ff1ef418d41bf839a00740df81e99c2e38446cf8fe703af14a40eac34f04921a7c0cc41d1816e35ba0dfc1cd003a06fc70f824928720dca0dfd31b08c21bfca209269037d073600e81cd1aa235646a185250dfe49ac6ad41cd807a07346cf8c5103a64bea0e6c01d039a45ec13941cd88c202448bd80b91abd06fe05c8da8837311840df4179881e04146aa40f39aa2326c6a040eba7e23552057c0f3015e4fa4075800902f202040ca417981d636b405780f3026a35fc00e90571bc6521c6e040eb81e604cc057c009015e02040ca80f30372376c2928009015e02046b284631bc20f1c91c40af9bb603cc00483c7003a415c6f18dc102f2377428f80af03b23592057c01d001207a40578d7f02f2377400480f320ae37040218ddb01d6447c6d640af803a378c23080f31bb604a40574179803a378c23080f31bb600240bc8195025e35fc0e6839123c602ba0e6cddb001203cc64d81b9824a365a0bcc01d1bc611846ed80f302de02be0578d9682df115c0348479058a058c24590e5159503ce224800923ea0074079908d021a37740938d9702621104052801d1bc600241e382f6821b45c41db92fb00be29ba079c01d1bc600246ed908d021a37742cf851f02de37943ef80f3080e0e4441f92031eca18d4266827712e103ce0798dda82df00241ea816f0df613820b7cddb003a378c0868ddd01e700740b78de2818725e443980f301862f320b7c00902cf0f1c99c410da11a11840048d49007a0f548c5917102b6375c5548051021a37949289245120a240c6bf843711d60f641fa85c302061264266819f0a2a208c2ca410da11a45c402f805100120f548c58aa91bae44f40ad8479197a019c2e289fb244e040c2208f3f147e237c6cb88eb1f6a3af2075c12f024a03ac769816f1e2103ae00e80eb20ae326c77384211db10416238822b23e103ae230845f1f2103967b2847505021bf40fd93c081b7083c63340d5869e092c21140638b7614c49bb86e300c605ca064c5292389021e34c81b88107098c10a86f903ae10fc164401f80c2266c1c483ed07fe10140fb80e48037099410d91110c322bb2004c0670012006c6ed8cbd1baa11340418069010e04cc0648a1f20ae035406f84b9020a007c6ee40d5803600246ed80831baa032482b8de1010e04cc6d68069089a378c230869701aa375c1e48135025a35fc6cb934f1bba0a0423c84b925aa037c0ff86130d55035600d80091bb6) (ReplayFast.packedGroup 6 0x58c20480650f82474c094831b1b1101960b183d502520bfa01bc3c701960ec401b823b025201940588087012a0bd46b740658762415c0828db71af636ac28f82a5040500de1d880370d5a1f04094806502260342032c3c7258e387c34c806481a312dc0df8d88806f0ec40948087006e38a46c680551c3900de1d88087221600dc06880eb022a380420480f8822b000415386fd1bf903ae6c780011b05034622b905700da0f1c23a8f65133609dc08e81eb0d2a1a8c06880eb1ba2387c19781a308be0952075cf6505120a9c37e86551c3620fc203911e81a336246be91a1115a0f6a043cdbd1b6e021c6bd40cb8252032c11d80eb016203442d580951aba044e3e08c17093e34a2068c6971ac2033c6bd83330f82092c02083a304c62cac2f28db901a24442075d0572216005c0758105812a3574153827c81d735840678dab1af6071c4549053032e3cfa065c53d00ee05bc23c8163091641dc565899b0c66166c7bd80cf09ea032c3e082bf15a5032e0db8dfe812300749318ab5019e37fc0b18699262a45bc6fd40878a3e4a7c69a406588be46f202ad29f26ad00ae00d8055004e006c0578009078e3f4c0159263051e11ec1608acb02c64c52015cfd300ee0f1c8568001005635140fc8d4d00c24c042658f4f0f7a1bfc7b9402b878e00f404d80cf00c202dc52940298dee35c2013c01b015e00241ea8029004e367c1a7803106923854125802b1c2e498c55a8df906ae102421a8dc904c61bdc20f8c0e8057385412582991bf23d9413b909912ba152ca05802b1c25009e014801b015e002404883b10692009c01080870161009e1d883c700ca498c06780271b4236941a28d9a80cb01940da80eb1b420bd46d240918052006c0578009078e0d2404880210162032c2d58086812302449318321004e36946cd87c1049610241d44027956a050c9318525010e0d3c6ff8027022611749744091878e01942d580eb1b4e369414c87c10496366c04883a881d716ac03b8525010e0d3c71481b708c21a7c6ff842d133622141e540cb9ac2364c6dd8463270901966dd8dbd1b26118410c4029803602bc00480651fa601541e380290996498c22f82c0805342b4000802880cb006c7e9801b015e0024032801d01d6354470a80cb031103ae00480af00360194075801d0136498c0be845d1a9903ae00e8d451b76033c065d0eb012301840cb4065a15a000401480559b6a026c6a8402988c20f1c014809b1a863534292834f0d3e266c2168143159d00a66a28dbd0272364a010cd93012a357a00dc01b024e006c0998021003602bc00480291a86354c1a7845f0a52015469f814b00ca356400e8d5704961a644708889115e48dc08b40658a52117c34f828511c2218c44483be80ab354c6a183d5078e0154203840f20de3554931883f1eca1bf46ac863504ee48ac6ab40559a86354c294845f078e015491c8d5680ab354c294845f078e00746ac869f22ca16949ac4029928a00a403281930052103c02a4065881e251401e80551b4a07340134055803a1bf471280651b4500a601e8029286200741c9824900e2215448286ff0122120c6b785a51aed00a64a2803d005201540658da51c3a117c29492e7069e09240ea819900e238a411782f910a5032e01e80eb01963684124807110aa1bfc4828c671b5103ae00e803d1c3e09240388855120a1bfc6338e2c81971bf413284530b92118401e83d525ce0d3c12481d504ee14747b29189083e061a032c46103ae386a02acdcf1b96365400e845f0a5207546e84029928a06c40148da51c460a8c37b8e288053007437e8e250546368a010c01b024e006c0998009015e00844a2801b00ce350c014834f049645ec02a8131038a1bdc6ac40558d3203ac595895b206d00a61ea8407081e41bc0aa8d548043006c099801b015e002403380211b4a355c01e92e704ee4bec6b99431050a103c08240218b7e14c41ea801d08a645ec02a8265004209cc0658065097a00a2065c6fd1f4901961ea93f10492024432e91891abe107c83593908043099400e84530b7e14c42388a230dfe05cc1c580cb09be05740ab8b7b042a1fd435282c5031a1b340108115059101568bd813100aa351c124826e80ab00748bd8131078e090c14d806504e60154253809100ae09d46a140658b7e14c42388a23003a45ec09883c70536032c032840f032e362c028814080cb03ac0d885f51ab20a1488b4055844e3502029c8df1765006e02a801b015e00240298125078e01947088d9f1c2a117c9cd4065878e4c6c03287c1029a04bc0dc8d791b42127c22f859f068506e61ea840f037214bc22f82ca83731f040dc86f7036b087c15d414d825e053464d821908be36220a6cd7906ba3682032d31b1c3a36942cf834f238e4d2a029c055024a02bc02a801b0012019c0298d9f1c2a0194207840922f637e47098d6d0e02192470c8e1704960a14a05909912b9019600d8067001202bc02a80531c2a019470b824b0d3204bc6c3804116561bdc70940658036019c00480af00aa014c70a8d9f19aa33441e38461025e361c020824b247210d4a1193870a5614b46e48e130bee17ac131821b12f21c0444c87db1c3208343dd8be080a745ec029814d081e102403281b51b4e368c3248d9a836b092c10c847d08b501963e0812f00ca06e41318d5f036a)) (q (ReplayFast.packedGroup 6 0x35b4021c133032900a6005801b054202040148d69081211740ca8027078e010c092813e808735cc09193851abd00a6019800b00360a840408d750086065401391e30051010e20786491ae100ce005801b054202040ca801b012e002c00d82a10102009c019813325dd00ce005801b054202040218d6f0066118428f83c726cd010e005801b054202040ca80270266006c04b80330016006c15080811ada010c6af81231aba478c6b4840903c1010e005801b054202046b6803308c20f1c9db40338036002c150808106f5009e005801b054247d2005c01d004e002c01890571ba200cc70b81350036363c04f80cf024a05c46d34033804e010c00e8027001600c47008409025e363c64d81251b4d00c60f182a10035002e0188033025a00c40198027024e002a019c0330062006c013832a806700c4013800b0036027400e9319054242340868d531a8614a41e3813102f23502018c027008600cc09280308067009c0198043819e027c00d40338062415c00d812f012e00cc2048083027e00c4097801b20ae00cc204808300ca0a8400e80272632010a041d05700e7367c6e481711b0d019620480651e7e414c48386eb19363682032d057003a009c98c8d7d084235e2021c5c302b645c497d930900a20a5c1d085951dbe133428e83f51f8a23b2019c0271bf2366c6e28d830066149402182df093e02942408191268500c600e802707aa002c00d803105420274846827920de354402e8d530a3e1bac7e2890480bb05440e0400b819e11247e9800b02c900c600e802726321ab400a83d5078e006c150809f013a11248378c8f191635446a18c9b01e6149408180311aa6167c0ff82e10636066c6ad869b0d3a1efc24d85cd018500c6150844902060f0c84685c308f2056c8b892fb227a067c97b92270046005c7dc92c91a3a03342d48c8c804f007401880271aea00de04b801a804f00c4013801d0036027c82b899b1b7a37440a8812f03c900c601b801b0062009c04f9057026a04b46d58d7b02e2364a01bc0310266009a018c027003600c401b8e11013e36d40979057024a053a01bc0310036118401383c7012e415c01b8d6f1ac6147c61c4037a0ae027c150801d08ea01844cd81431a722e7c2038405099a00dc6db812f024a084201bc16b0dd500c600d82a10062065400d801d08e2018426f840505422e7a018c01b004e462c8f1812f012e4bbc015cd5d072a357a014c12f027d009e00d82a10892006c150801d03c6006c150801d004e4234086809d1aa6266c0a88d431eca09dc23083c7047a1a7c064402780360a8404e908d1eca266c6a8918b04ee05446a9931b0b3e00a4203840f240620fc0c284cd0c6a1bec013402980360a8404e908d2316354c0b38d50804f25c43ef8d1c804b128c70a402188c6117c6b7401b815e002400d8025005200840968021019e026c7e98d4d000242b400e8d570d32092c09581ef16561bdc6aa4021819e02541ea802b08aa04d44bb8031004235a46b18d5d056e521c013801d047500c61e383d5005611544bb813500621b3c00e8ac7156a005c028814300ea08e401b8d951b8a32bc6598d7d1b9e02941a78699210e1174204804111e2043c595819911da069c0d288830a5a0fdc829863f07b20f444a94037878e010c01b85f900ba10d42048d9b014a0ce202ecd83081210d201bcda505fa3632018c3d5005611544bb8135019e03ac02e8031006e38041978e290812019202ecdd10002371201bc3d5005604d4075845512ee033c16f80311c020cbc20481a3205217d437e8e2480630004a438d9a8057033c04d8fd31a863534837845d000242b400e828f08f6355c5658143210e241437c8f730b5e120a014c0af003600940048029025a14dc0368fd300ee11d403092631eca4c048568277099600ac04d81f908a607ac37e8d5503f6103c11880db095a3dca015cfd300c24c042658f6504ee498c8568d45049200f4038885b10aa25cc482802b1b7643ac1b3879680571bf437f8db91ee6103c633402980ce0024057801b004a00ac22a8977026a0f540188095006e007493180270042101c5c98028806f0254015845512ee04d403483c7006e37446ca8d631afa118434f80611eca4d3c14481f11b9500de04a802b026a00dc010823b290e357201bc02b08aa25dc09a899b06ae00dc02e825d090a01969d282c280bb36946c694871c5100de23a8061133611544bb813504ce03941f6830901ba039c17586ff241201cc37e87c71116158c4c48514806300241e38d931b5635ec1a781a304860bf405282df0062220c0d940318086297c4499053016a06ec0a980d303ce42a2015cfd324c642b42308f6504ee23741e3802b0136350c254834f0d3e044408484ca805735142488d92805335cc6b780851ac5009e1668d72804b006c057800900ce009c015802919ae36d40188095006e385c1838c5d24c60a3c55a8017004a01746fc8161081210d40418dc8806f01b423080010d3e37e403081291eca266c6c38277008200dc70a824b1656384c68086350daa25d44b58dc9114e011c8928119056100de02090571b920f6c454905302a61bf470940298056009c00d80af001200dc0328129003a02c404385ab012a35743e091d3081e00a2043cd7b0dee36e420785ef0615019601b801d078e498c55a80910642) (ReplayFast.packedGroup 6 0x96010800b00120a848f48021001637ac01280090052121c00580211bda117c00a8009024a36641208c268053462c012c02100160ab400440218016002404e80250052354c005800900563544010809f019e049c6a185291a9a11741e49239002900ae0128021005635640148d530a3e167c6a6845d07920054005800905421a641cf91650f7210346ad86f5030900ae01280291aa6002c00480150f82125466640298042009400580090542423404f80cf02b64bec23c92f70052354422683b7011629ba014c0210016002404f80cf054200948468d4d08ba005435681bd02f90096010800b0012027c06780150d5a0cac092808900620564010800b00120cac0188df90792027c06781251b3e334c66b92ef004a167400a86ad01121144150907102b64bec23c802b22fa00a491c851d040100ae010800b0012027c067832b00624bbc97d917100be11e40ad80250b3a00ac00a4031804a005400580090d5a008404f80cf0112049482682390b3e00cc01884ba8067413411c800b00120c7400a4031804a16a42ce8015001600243568021013e033c044812502b64f3c018833d00ce0c8a015c6ad209a114415093cf04da0a5c18683a10051009600a800b00121ab4010809f019e0224092832b004a00ac0198158804b413411c800b0012025c00a8d6d004a4bb2015c02b0792005400580090d5a008404f80cf0112049419580310066367c1a792390d32295c28e898b1c3100ce010800b0012027c067802b002a1ab4044812505424d24165840d09062414494884b058d00c6010800b0012027c067917100be11e497d815b002a1ab48268451054209b414b8317061a0e842e180298b2e165429c8028805700840058009013e033c092904d04720cac00a8df91b3600963e0852507020ea2010c00b00120a840108025211a002c00482a1008600540058009012e4bbc8268d6f0472147c3e0838106350096010800b00120a8404b8195192a03fa010c0151eca09dc010802b1346355408f8d47009e00947388d50804b00940108015001600241508449133605446a9845f0d5a05f2015c0210016002415080150d5a356438380250042354c4cd800b00120a8422481511a8614a422f8f6504ee050c00a8419107e18d43cb900712d6004444090ba80433d941f58020804b3d9413b800b0012027c46e806b05420054356918b276635141198d9308a200ac99d80310d32047c6d58079027600941a78a5701ad00c600580090542462c119802b00924ecc6c98f6508ea018403580150d5a36f40af8db5050204d40fd840522fa4b3c0718bca80571064187402580d6237403088e915f2484c298847515ae1d5c01240218016002415080150d5a008438340298a7607f2013c53903910096239853123aa2b5c27280f118e9006e00b89e2802b002c00480150036009c6f88ce11bfe117404f837b013a033c6ab812f065641340928d8d1c2a08e46d280a50052388c20680f7065238a4482918d090638ac19280248053009c0058009013a355c6f8896f004e006c0058009013e033c6f8809d1aae11440978d8d024a3694052832b1c2a14940248ce1002a373c01f82df0052486c24c80bb10de219c52f88d1202224ac0ce807d171e15442aa8e2b02860d2c2ce80250f6a10f43054029804e002c20e8df0804f006c0058009003a4c64013809f019e00a482b812f006200ac019812500e600dc0f28dd0806f413411c81250016002401b81831b2900de1e4818f071a30e2019c0270052415c0058009006200ac00d801d263237cc6e1818f1bdd00c600d800b00120cac014402b804e006c0058009013e033c014881520ae007400580091be637ac6e18125049e03dc6cc40298016002404e8d4b005600a48ae8d508053002c0048027013a00ac00d801d0062027c06783c9263200a40198d550c724cb2019c00b001202741b18d4a8057002c0048027013a006c00e80312632351c015818f1aa900ae0058009013a00ac95c8d4a8057002c0048027013a351c00d801d0062027c06783c92632354461c802980160024150908d013a007428f8525056a01746a14027804e415c00d8dc50016002400d80291bfa08146f380270092113c00e8e0117aa22a404f8a5f1126033c097831f1b0500a600d800b1bce2054013c01b001600a46a6401b8016002400d837b0036002c00482a10056010c013402b804e006c005800925de007400580090066002c00482a1005500ce04b8d748057065404b812f024a00aa013c01b001612ac004401b80160024013801b006604cc9a240338036002c0049345003600cc70e80271c2a04bc0928d8d020e3692019c00b0012006c8c593448037009c00a8033003a012430b801a8067009c019800b06320022019c02720ae002c6f580331bda002400e8df308c2370c5ea85fb115a18d44858365107d00ce005800923160ab2013c00b00120d04013801d0016002415083708053027400440278016121c0044021883222c433c883e8037105c90184dd20c2113c030847500d602b41f2400b806e002c00d82a101020654013800b00360a840408021026635b2010c0330016006c15080811aea00a46b7851f1ae600841e38065081e35c437a8d770f720e7a032c00b00360a8404080291ade35cc28f8021078e3f02014c0270016006c15080810052)))) (q (q (ReplayFast.packedGroup 6 0x64429901101aa020a04ec06d003203ea037c06d01350066034806d005a018c22685c9097201bc09892d50f6a098403d885b1362006404e8141093a0324050409d84c214c402786990739006622684b925aa1ed420e922907c6179400c82ed0d6d01be016813100d201b4130807b10a6404404d806f01c901ee5df8cfe80df3f5c67f406980d200ac0168133010601b40cd406980da0074016806300de11dc37b802b00d21144099904d21f606040978187047205ac37c80eb013a01ec04d406f80de01b407dc01d032901be0168133005501b603b80fb00de423407d801d28661be407d802d024e048c041806d01a5053634c913681f700b4092802a81d31a648bf40c39d9640ec605402d827e0234016406d833a01f2016c06301861514016841308a204ec880818308d2022a016c0c3003a018c033802d00da104c22881ed055604a435380d321f6045408280431d961f0475980fa8187019c041801d005a11dc031844d0b7614c425c92d5144600ac034814d24260aac353889b0eae009c39b402d811a007403181bd01d2104c2289101005a04a40e28d9301f2086406141c58106039400e81c102090526228804907c60fa420e906881d306f403181c508e6105c1fe802b00f2019c072808300d20124228921b116211b40a48383093212fc7648adf124e4044491811726ba460c26680e8838b06f400e8079020a039404181c1868a022a0dec413025a018c00e818b80f2041409f90fb0315067e1eb911c80c70074031806f00ee42340318153011a018a016c07708d200b20cdc073023e066a031c19f005604bc031419581ca020c04d8195020905ee041810500861f0434c817a833f038c00e819f027d06ae2e087ed1071066e3e0819a81ab035410c419f805606ac08286f700c604d41e380790106025404d85ef0df201f41b0892f124e26c49f38425033d06ee04d811f0d32092c50989670d6d03061a780c0835700ac0948062833f14948974063803a018a047c5f70bd6023a0cdc6990482066c51541078c921ee437a940e811f155c2aa81070a461484886406381c60414031808f00c6067c039406380c600ac04581ab00f204cc0418469032d06e6092809a836b04cc03c41ab8356024c03941ab80c6022c23481ab00f204cc0cb80828357022c0d58083036a06de37c807c836b034c2d687b923a61bdc99e41ab80ae034c1e38455025a026c17e89770085067634c83ae828b02940a241918b7614c423b8593070a28ba031c06300de038c8fa80e3020a018c0378077128a3f4a031c1910056034c08280e3008617e41e3806301062ecc47389b119f5018e34c813308aa01a403b8079025a026c03180e508da4d3a0c8c19100de067483a4191833a00ac0698191010601cc07181050d3209040d58649012a17bc69941ab81c60f1c082807301ca06ac236851f012a0e7c37a87b900f906ce049807883230414099845500d201dc096809b00c6064407241ab8d320f1c2f78bb311ce237c4d88cbf2282032a07ac09301e906760ce819f82a602320cec19d020a038c0698699033e039432484df012a17bc5d988e713624f9c03e893f055e050c734809a833f127c1e38cbf11be249c5d98ce90bde01f43808094833b020c971802a83034fac0c081ea829b01a422a81f2819302bc26780c8813b053416b809c80f701ec10c419b94c64f42075c7bb0f8203aa0ccd3e120cd065e09280db8432026a058c0db0162065623682188327280c8424191869e14a4125846d014a18dc91c888700264a8a0c7d0fb007e17c43e080fb018203441a793d2831b01b429b81ea83170394042c043010a026a0c4c2612755061e7ee82f30ec2484a0c2d479049620f44974183808a04a4885817181360864082406582e2019406d417d86fe03d20bdc5f9226209748bc417382a600aa0b8d159019d05be0718f3900e5007e23a801e82d701a41c341678ee607f20b2c467272d058629c818a81d30ff407440e1893e03820afc1db1e7a077a0aed47701a5056643088ed1da1055e047807282ab09141dd8fce82a704144a280e282a317c400580d280070b7c00181c6829f1794005406580ca5164058400980120e3a0a6c0090629052e00483b4828300241fc413f8012102a08fc0092155045e004930e822b00246674113801239ea088c0091a0904260048d08820f00242db41058012382a081c0091ed904060048fda81f300247a640f780123bda07ac0091f1503ce0048f7881e300247ea40eb80123f62073c0091e9103960048e0681c700246f440dd8012349a06dc0091f35035e0048f3a81a700246c240d180123b5a067c0091dc903360048e0c819700247c340c980123c7a061c0091e8d02c60048f12815f002476a40ad80123c82050c0091e19027e0048f1c813b002478d409b8012367204bc0091e1d02560048e08812300247a5408b801237da043c0091efd020e0048e0480fb00247074079801236ca039c0091bb101960048f5e80bf00247b540438012371a01fc0091e5900de0048edc806700240504031801235aa015c0091a9d00a60d58208804b17d4005402180724b9a00ac49f02f5002e0e392cb01e900260058009004202741568d4b0052002c0108015001200946f383c908ba0ab404e81011a9500a60998dea804b002c01080250012027415681331a95) (q (ReplayFast.packedGroup 6 0x4df40018083013600c48a98079000e00ac00e81050df201f43dc819306c1001e0018031003a041408a8067018e0254003807321f6434c021809b0be21be407580c0800f000c01892bf003a0414041800700f2049404480da800f000c0338115018e025400e81050062020c0048043000e17c4841809b000614940828031257e022c1e48089227100260018067022a0074082803100d6114415586990482002403e8e3312c640c41b0809b03da1a9c06140098006007408280310d3201ac22882ab022a019c62580492106009c04d862718163c0425f8ecb0a0613ac0698a4f27ae177c327893f014a43740a191d919fa221c4f381aa800f0a841d64003801203fc09981b3000e000c072400780e603fc004845512ee001c005800d001e010c2fc80e2801f010c07f8009001e06d2006c0ff00123bd4006400f801603fc0048135000e01f425980d2801b002407f8455000e1ab402484b923fa06a496a400b801203fc22a897700861c04006800901fe04d400580d2801b03fc00480070bca037c0cc400b8016018a001c0030106003409a80fe801b000c0418007001e0f1c07f800d01a611b400c80cd00f21a5c9a7812d0135003e00680ff0ad2038c00386ad025a062a006c0ff026600260018082800f03fc0038003010604cc03c8019019a04d4069812d038e22ac04d811f110a0512003c043000e0084089800301e2011c22a80750086001c00480f90042044c13180f48013010c01080070226000c09980f0800f415c07f40058d2e2cda001c0ff00c600140018007078e04940074007800a04bc00181af001200141508063000e3ce409280c900c9001e0018007000a018c07b801702020494a2c80ac8007001c0028009025e000c89190fb0805000e1e38005000e018c0019057024a03dc00b80ad001a0402001c3c7000a001c0318103006e000c02f81250142003605282f6800f0014092800d000e0014031846f039e003e064931b03b10036004800521f6049400680c901610036031846f04320014092812f00c611bc05780250192027a003c06308de00240028007078e032409280b0800f049487d812f030e073c0038219015d001e3e084270022001c356854505be0acc572849902910016002800d0a8a04ea002c00f000a00fc00980e301ca00242d18f39020a070420b8270807f00340694005801a034c00b804100c6001401f86ad0a8a038c24f817a807f101c0318285002e1f04004805701c600fc4bb91d3083616740ac808a80af212c60b404180c6010420e80048083025400b800d08a20024031897702a2010a01fc697012a029c071400f801e035c00680d10012018c79c80f9007e063c048403f883a25bc458814f007d003e00680d10012018c237800f01ce009407c81bf15023322012c51f078e1a5c012400f801a03440888109002e1f042b4849f00c6092c002800f080e3cfa009c063078e127c07290e923b900360318129001a11bc0b8400d808a442c004c009025e04fa004c13f00c611bc03b801302fa1a5c3e0800904fe33344ae896310be249481880c91436039428f92b50aa600342b8807e801301dc009817d0f82018c34b846f019e032406581250011009688284468013147c04b80091cf22e6c1e383c9124e03cc04382e90aa9004e03190570086004c06780c901960494a2c80968027049406480e520ae010c069806300ee51649764005804a004c0028861050a11bc00b814102aa01fc0bf8177008209c40714041850a127c0209479030a21ac4954025828204a40694013827201e2007c69711ce23944d8903127fa023c35b4005828204e4094807901a6050400b884b050a229c9c4802510d21a5c23787c10126092c35b9125046a0b442f28005001e004c0d081a5034e0d441a691290a42010c05a82db00ad02d605d80b5093e128407680ef01ba230202bc04703be098c03940259162179412590f0802f0414001c019029a03340a09057027204fc8858017008a034c00180e30086022c88880250129000e03c80570d3e0a1423780e30086127c0d18243000605dc735415580a2015c4be808a829b050479c8139027d05062098139819203fe010802a8193032400c812f01a6033423783c7024a026c29281788193038c00c802100560334033846f01fe022c064810502de03ee40a80950c72413413485fb0085032600c80cd08de00840cb802a804301dc01080d315d204c4041806308de048c05c809a814f17bc1d1408d86aa01f2010c08d0042038c053801d019a032451d8363080e105c04a808b24e223b442a84d68193029c021801d02aa0332053c02100c6041407180a70106049c04d844d09721a5c130805b1fee216c07289b127c5029e01c8063248e0412031c0190199014e126814c8043055c4a28105004201dc0ab805327e2018c79f88df11d649c423783c7011603247e34053814e0f547d2802101920254031846f078e0a1434f914f118a198402940c98a4a147c04d91e301c90086041812700c60a1401040a78dfa055a031c3d500c6033204ec105014e0332000c0cd0002022a03dc0d30043008404d406f805604e404d406d97aa40541284069820a3334066402d9336022a014c02902bd006600e810500c602740168069216601b400c809b0106022c29283c908d248e2034c06f00d2098403d885b115a) (ReplayFast.packedGroup 6 0x204041801301a6041403385ef012a1bdc066801922f6039423580248033000c066803100f2000402a92c501c9005e00180e3093e04140188081005605cc126807907ba02742f786f70129004e0018009020a1a64018800701c602040418013002e00ac0b990eb007a093403c8407013a272c038808b10b6214c42c92bd136240c407286f9020e01f40cf86b6802f000c00481050062001c071808100d604540338083008a005c2f285f9008604bc10d86f704c64cc40008aed02523b3400f4017802e0412009c003020a038c04a85ef0062020400990eb0056005e09487c1013614940dd40138006038c00980790062101c7d2806108ea476c90184e3002e04a41f64017800600c404092630139004e001803101c6020409781728013020c00380e3003a0334009800901a6048c097806e8013000c00480e500620074033801322f6005c02e809a802f000c00e80cd0106001c071800901ca004c00b808b08ce00c4033917b00e60f1c292801920ae30e4021401982161de200bc003231600c2009c00300620024072801d019a020c00380e300f2004c00b807300320e5404d40198006020c018800701c6002407280790026005c23c81630a7a006401181210042112422b81ca8043000c018800901ca058c00c80230a7a048423c83991595006600193010061005e00e800123b6101c79f88df11ca4044436903101c24ecc04d4013800600c400480e5003a0334041800701c6034c009800109be04f41a4806e8027000c00e80cd0d3e00c423c806b00e611240948045013614941a79285047a284c2bc80a30116137c03091db080a07dc01a4011813200aa007c1430059002600380830012034c00e80cd08d6147c07183c70d3e10b4442800f005604bc03c93dd0252026a007c01d019a038c1e3803d016d002600e80cd0106147c00380e3001200ac94f8853124e2efc9a1823f0b4201cc005c6ff00f9002682b800701c6020c00e80cd08d6147c1e380430012002c61c80728017000c00e80cd08d6038c0188001024a1bf434f809b1f4a0312004c003003a033423583c70062266c0a180550d3e01e473c81b8800f001c039800b01a6003c082801d019a00440458009002600aa008c003000e003c082801d06e200c2003c0030022026c00781050016034c041800701ca147c0188f390056005c4cd814304920a7a00bc00f020a007400380e5019a020c37e80950a3e022c7e286390dfe25ac90c807c8023003c082800b01a6001c0728083002200ac01c8011005600740668017154a022a00bc003003a033434f8011005611ac0188f651336105c247921f04ee050c51d84cd00f2010c9ae81a3048a4ec449a40118006007406681150062019c79c801100e6002404540118092113c23a804a801f002c04180070006034c007802b0072039428f803100d61a64126928910b6214c45692bd011601847b2899b04ee050c9c49125053e010c0d0809b009e046401a400f81ca147c3e0800f246a155403c8499024a484c2f281ba801f03944978927136222b4808869901aa4af404d808b00061144018806b08ea266c05f811d00e60c9c0f5400b800e020c00180e50016003c015851f00620044091809b002e022c93180cd08d602e200bc017020a048c04d83c908ca48e200bc01d06a6418406680430506022a008c003001600c40088105003a41840004011800601e4072800b001e00c43568699013a000c018935b24c6022a007c12f1e7243ec0948079010a0412005c4c101ca147c039800b003a0414007802b08a2484c88085e501160f242329138801f01cc005801d020a130402680e50a3e003c1f3841701160f2423287c1073d003e005801d020a179434c800300e600740828259006211ec07286b312ba4af405e808a8017000c03980e50a3e00c4066800b00c211d420b90610802041431a811a80170394066808b0792002c082800f0bca0fc4383400f88d601cc28f91388017022c0668073098241cc1a9802f176e010c04a82250296176431c86c1049e2f7a003c003006201ac08a8067010611e400380cd257e003c00584c1015600440828c7f176d0046001807300624afc0458467079200449db809a802304a409184488017000c0338031000e4afc00780730116033404180d3001600ac00b81050d2e096416a807d0b82004422440178006034c0338031000e4afc007800b005601cc0668013811608fc0368bbf00860d8c0e190e1012900460018467006209645df885b10a625cc629851d1dbe1f741b5400fa2f60002005c0030062001c95f808b019a020c039800900164d2404a400b819a05944b5884b00d1002623380fa800f000c041801d020a00c495f808b0792001c015800900e60964005809b0a4a003c03e87b9011203a2007c003003a041404d802b00e60964018811500ce1704007827705220a4c00880d3098203f482390e30f1a02a428a801302b61122009c073003a041401387ed0b82019c249842f0a763c040b385e50086052c1464011804e1fb42e08525003a04140338bbf053e216c0a188ad092624fc21793890a76059c021400f800600ac04d807300620074082811f04b200345e48143156100364438885115a216453c91be8017000c015801d020a01cc12c80310106420c881807d0246034c34c82d48013000c0188479051e))) (q (q (ReplayFast.packedGroup 5 0x12e48ea8ad70eae47f2005c00100f1002600080790266001a000c00d01c6001c00a80090086004403992e3005600f40008105013a1a640c481b6800300440398175001a038c0048043002a001c00e8453000225dc23a80610056092401e807110b6214c4b988ad2022004c04d8015003a033434f8f65276609dc0728b370015004600a8175001a038c15080810012010c82b8246801b019c08a801500d60024021801108f6001c00e8105002e01cc2268a1f009e12e41f48613161e092c0f586950bca00340698b3b005604b404d811f014a0064443810f022e050c0c84019800e26c446886b902d20232006c011003a04140038015022a019c0048043049604ac83d809b023e03949ee8135001a00aa00bc11500ce001c0048043143e013c2268015002212e41f48613161e007408289770056093434c801701a604ac83d809b023e03940069304802f001c16e805b00fa216c2e389b1073900460048043009e001c50f844d002a01ac08a806702ea00444bb8001013a11d4791836d2036189413280288023001c0048043022a01cc00b85610021005e06680090086013c003844d02ea041400b916d07c60254203869700e6095c00a8007089204b409a809b01a6029408f827b035a003c8e840178972001a004c175000e005c00a801f00560064004801d019a0004830812b01c60a8c04d4009800e005c00f802b00760414944885b115a22544d8825b004202542f88008804300ec944885b115a22544d8825b040e038c2fc80088033006400fc007026a005e00381af02ea005c22a801f00e60e9c010812d12da0bac17983351a0e026c18483050e3a4b541ac816d01ca051c08f8bd28043007c03983a7049e005c06982df000e04b404d8021003a0a1c0664021802a06bc04080e31dea08940a5826d17b1007e003801701a605d400f812d002a0b7c04d811f00422ad4563835700a22afc17e40218136521c066401f802a115406981af025a25b41758d0701360c2418292d501ca05b4a2c8ab50199005e0038175002d00660ba8448802f04dc0338015022a112400c801d08a6000423a8f65002e0634071829501650066015803b04b60054082809d2512216c46880190256034a00cc2df282e06da00bc47500c23d940c68585002e444c680864b00321bf414b4019813a020200bc1fb107e101c04a81b10055000e0018032802b000c0184013a5ce434413540098d32068c06c4007800600240828031000e038c04080830026034c24f801700322ecc47388df11ca22b48089031003e01e400a934d223a026c072807d27661be4000401f824a035404d4019800600c400380e30012) (ReplayFast.packedGroup 4 0x334004802b00e6041412c8059012a00144b3885d177e440406940058006004400a808101c600240158073020a09640338115000e001435990950be2010a005c0070006004400a8009005601cc0828259000201e400680e50d2e049c04d800b01a60c0455e83c9001d002e0038001026201e2002c0030022005400380810025000e0088105000e005400682a10012005c0058277051e4a7415c82bd0032006c32e802b0002039403e824d0fbe00145f1896b0006229c4329389113a083200dc00b002a0a3c00b80110e05006600a800b051e0332005c00b002a049c7b28015001a0044004802b01ca054c04d808b0a520f242328019019a093455a814300a60a7c0ae4019801a039429480090056005c03e8c5312ba07d200bc015001a002437c802b0002039406680790d2e049c04d80171eca022c1e4813101a609241804017800201e40938277000201e4004802b026201ea009c4b901c50036006800a8023002c00e80cd0d3e0034072846b000e0044021915d001200ac124800d01ca001c0718127078e026c08f852923cd0046005800d01ca007406680070262049c06994590135003600a800700220034086401180ce45ea006c00722a601ac105808101c6019c0ad85c3279e0584035853113d6113400682010035003623c806b0a62)) (q (ReplayFast.packedGroup 1 0x41434c8007000600440008079024e026c004802b00e6041412c800d01ca0014045913f10a604c45df80d2800b001c0018011002a0204071844d0016) (ReplayFast.packedGroup 0 0xe000403c85c90022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46409 : (runProg 6 (evenMask 217) (s46409,get4 s46409 0) p46409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h38 h68 h78 h85 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s46409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3267,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,Z4220,Z989,Z989⟩,⟨Z1814,Z5406,Z1814,Z1814⟩,⟨Z2564,(R (R Z6854 u4 4) u68 68),Z2564,Z2564⟩⟩,⟨⟨Z343,Z3443,Z343,Z343⟩,⟨(R u21 Z1160 21),Z4358,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u8 Z2029 8),Z5850,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u120 Z2679 120),Z7022,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z603,Z3670,Z603,Z603⟩,⟨(R u27 Z1377 27),Z4492,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2262 108),Z6301,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u120 Z2903 120),Z7287,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z787,Z3841,Z787,Z787⟩,⟨(R u27 Z1559 27),Z4640,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2414,(R (R Z6754 u4 4) u68 68),Z2414,Z2414⟩,⟨(R Z3076 u44 44),Z7656,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u120 Z3295 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1036 u68 68),Z4256,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1878 37),Z5468,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2584,(R (R Z6877 u4 4) u68 68),Z2584,Z2584⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3514,(R u8 (R Z378 u4 4) 8),(R u8 (R Z378 u4 4) 8)⟩,⟨Z1201,Z4390,Z1201,Z1201⟩,⟨Z2136,(R (R Z5964 u4 4) u68 68),Z2136,Z2136⟩,⟨(R u101 Z2729 101),Z7109,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z670,Z3724,Z670,Z670⟩,⟨(R u27 Z1395 27),Z4528,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2281 37),Z6534,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2933 121),(R Z7374 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z830,Z3890,Z830,Z830⟩,⟨(R u91 Z1597 91),Z4676,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2438,(R (R Z6774 u4 4) u68 68),Z2438,Z2438⟩,⟨(R u121 Z3132 121),(R Z7746 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1099 21),Z4288,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1898 101),Z5606,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2618,Z6934,Z2618,Z2618⟩⟩,⟨⟨Z495,Z3574,Z495,Z495⟩,⟨Z1238,Z4424,Z1238,Z1238⟩,⟨(R u108 Z2158 108),(R (R Z5992 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u120 Z2792 120),(R Z7146 u104 104),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z3760,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R u91 Z1427 91),Z4564,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),(R (R Z6714 u4 4) u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2950 57),Z7457,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z909,Z4082,Z909,Z909⟩,⟨Z1657,Z4728,Z1657,Z1657⟩,⟨(R u108 Z2467 108),(R (R Z6794 u4 4) u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R u30 Z3178 30),Z7786,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3384,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1115 30),Z4324,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u37 Z1961 37),Z5736,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2650,Z6997,Z2650,Z2650⟩⟩,⟨⟨(R u91 Z550 91),Z3633,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1327,Z4460,Z1327,Z1327⟩,⟨(R u108 Z2203 108),(R (R Z6020 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u120 Z2841 120),Z7211,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z764,Z3813,Z764,Z764⟩,⟨(R u30 Z1501 30),Z4600,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u78 Z2368 78),(R (R Z6733 u4 4) u68 68),(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u121 Z2982 121),Z7525,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z935,Z4120,Z935,Z935⟩,⟨Z1759,Z5325,Z1759,Z1759⟩,⟨(R u121 Z2532 121),(R (R Z6826 u4 4) u68 68),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3220,(R Z7815 u104 104),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3274,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1010 u4 4),Z4228,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1819,Z5438,Z1819,Z1819⟩,⟨Z2568,(R (R (R Z6859 u4 4) u68 68) u104 104),Z2568,Z2568⟩⟩,⟨⟨(R Z350 u72 72),Z3449,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1180,Z4366,Z1180,Z1180⟩,⟨(R u57 Z2070 57),Z5860,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 Z2686 120),(R Z7045 u104 104),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3692,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1381 91),Z4504,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2266 108),(R Z6319 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u120 (R Z2909 u104 104) 120),Z7308,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u8 Z797 8),Z3860,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1566 27),Z4648,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2420,(R (R Z6759 u4 4) u68 68),Z2420,Z2420⟩,⟨(R u108 Z3094 108),(R Z7663 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3300,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1040 u68 68),Z4264,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1883 37),Z5506,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2588,(R (R Z6881 u4 4) u68 68),Z2588,Z2588⟩⟩,⟨⟨(R u65 Z437 65),Z3521,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u8 Z1207 8),Z4398,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2140 u44 44),(R (R Z5970 u4 4) u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u101 Z2740 101),Z7115,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u78 Z702 78),Z3743,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u27 Z1399 27),Z4536,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),Z6554,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2938 121),Z7399,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4058,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1621 30),Z4688,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2449,(R (R Z6778 u4 4) u68 68),Z2449,Z2449⟩,⟨(R u121 Z3142 121),Z7763,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3333,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z4296,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u101 Z1903 101),Z5637,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2626,Z6947,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z504 78),Z3579,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R Z1248 u72 72),Z4432,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2163,(R (R (R Z5997 u4 4) u68 68) u104 104),Z2163,Z2163⟩,⟨Z2797,(R Z7150 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z733,Z3775,Z733,Z733⟩,⟨Z1446,Z4572,Z1446,Z1446⟩,⟨Z2332,(R (R Z6719 u4 4) u68 68),Z2332,Z2332⟩,⟨(R u57 Z2954 57),(R Z7463 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z920,Z4092,Z920,Z920⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4988,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2474 108),(R (R Z6800 u4 4) u68 68),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3195,Z7791,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3413,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1140,Z4332,Z1140,Z1140⟩,⟨(R u37 Z1971 37),Z5767,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2657,Z7003,Z2657,Z2657⟩⟩,⟨⟨Z560,Z3641,Z560,Z560⟩,⟨Z1349,Z4466,Z1349,Z1349⟩,⟨(R u108 Z2250 108),Z6046,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2850,Z7248,Z2850,Z2850⟩⟩,⟨⟨Z771,Z3818,Z771,Z771⟩,⟨(R u30 Z1507 30),Z4612,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2382,(R (R Z6739 u4 4) u68 68),Z2382,Z2382⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7540 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z945 27),Z4196,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1763,Z5356,Z1763,Z1763⟩,⟨Z2545,(R (R (R Z6840 u4 4) u68 68) u104 104),Z2545,Z2545⟩,⟨Z3236,Z7836,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3283,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1014 u4 4),Z4236,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1842 u4 4) u44 44),Z5449,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2574,(R (R Z6869 u4 4) u68 68),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z357 8),Z3489,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1193,Z4374,Z1193,Z1193⟩,⟨(R u121 Z2100 121),(R (R Z5956 u4 4) u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2692 120),Z7077,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z3712,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u91 Z1385 91),Z4512,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2270 108),Z6362,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2917 57),Z7338,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z809,Z3864,Z809,Z809⟩,⟨(R u91 Z1580 91),Z4656,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2429,(R (R Z6763 u4 4) u68 68),Z2429,Z2429⟩,⟨Z3100,Z7680,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z3305 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4272,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1890 101),Z5550,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2592,Z6892,Z2592,Z2592⟩⟩,⟨⟨Z459,Z3539,Z459,Z459⟩,⟨(R u8 Z1215 8),Z4410,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2145 108),(R (R Z5974 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7133,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u78 Z710 78),Z3749,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u27 Z1403 27),Z4548,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2304 101),Z6588,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2942 121),(R Z7426 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z894,Z4066,Z894,Z894⟩,⟨Z1642,Z4700,Z1642,Z1642⟩,⟨(R Z2456 u44 44),(R (R Z6784 u4 4) u68 68),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨(R u121 Z3150 121),(R Z7772 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨Z1107,Z4308,Z1107,Z1107⟩,⟨(R u101 Z1938 101),Z5671,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2639,Z6958,Z2639,Z2639⟩⟩,⟨⟨(R u27 Z518 27),Z3603,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4440,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2188,(R (R Z6005 u4 4) u68 68),Z2188,Z2188⟩,⟨Z2824,Z7167,Z2824,Z2824⟩⟩,⟨⟨Z752,Z3784,Z752,Z752⟩,⟨(R u30 (R u21 Z1456 21) 30),Z4584,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z6725 u4 4) u68 68),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u121 Z2974 121),(R Z7467 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z925,Z4100,Z925,Z925⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5196,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2488,(R (R Z6804 u4 4) u68 68),Z2488,Z2488⟩,⟨Z3205,(R Z7803 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z3420,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4340,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u101 Z1995 101),Z5774,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2667,Z7007,Z2667,Z2667⟩⟩,⟨⟨(R Z586 u4 4),Z3649,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1357,Z4474,Z1357,Z1357⟩,⟨(R u108 Z2254 108),Z6090,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u120 Z2887 120),(R Z7257 u104 104),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z775,Z3823,Z775,Z775⟩,⟨(R u30 Z1515 30),Z4620,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2392,(R (R Z6744 u4 4) u68 68),Z2392,Z2392⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7556,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z970 91),Z4204,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1775,Z5381,Z1775,Z1775⟩,⟨Z2554,(R (R Z6845 u4 4) u68 68),Z2554,Z2554⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3291,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1026,Z4248,Z1026,Z1026⟩,⟨Z1847,Z5461,Z1847,Z1847⟩,⟨Z2580,(R (R Z6873 u4 4) u68 68),Z2580,Z2580⟩⟩,⟨⟨(R u8 Z367 8),Z3508,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R Z1197 u85 85),Z4382,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2117,(R (R Z5960 u4 4) u68 68),Z2117,Z2117⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7087 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u78 Z645 78),Z3718,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u91 Z1390 91),Z4520,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2274 108),Z6378,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2929 57),Z7366,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z816 78),Z3880,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u91 Z1590 91),Z4668,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2433,(R (R Z6769 u4 4) u68 68),Z2433,Z2433⟩,⟨(R u57 Z3112 57),(R Z7742 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3313,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,Z4280,Z1095,Z1095⟩,⟨(R u101 Z1894 101),Z5592,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2600,Z6898,Z2600,Z2600⟩⟩,⟨⟨(R Z482 u14 14),Z3568,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u120 Z1231 120),Z4418,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u108 Z2154 108),(R (R Z5982 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7139,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u78 Z719 78),Z3755,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u91 Z1423 91),Z4556,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),(R Z6608 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2946,Z7444,Z2946,Z2946⟩⟩,⟨⟨Z901,Z4074,Z901,Z901⟩,⟨(R Z1653 u94 94),Z4708,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2461 u44 44),(R (R Z6789 u4 4) u68 68),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3172,Z7782,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3376,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1111,Z4316,Z1111,Z1111⟩,⟨(R Z1957 u104 104),Z5714,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2645,Z6979,Z2645,Z2645⟩⟩,⟨⟨(R u91 Z541 91),Z3616,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4448,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2195 u44 44),(R (R Z6010 u4 4) u68 68),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z2831 u56 56),Z7203,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z758,Z3795,Z758,Z758⟩,⟨(R (R Z1495 u85 85) u94 94),Z4592,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u78 Z2359 78),(R (R Z6729 u4 4) u68 68),(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨(R u121 Z2978 121),Z7506,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z931,Z4112,Z931,Z931⟩,⟨(R Z1734 u38 38),Z5314,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2516 121),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3209 u94 94),(R Z7807 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3436,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u21 Z1151 21),Z4346,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1999 101),Z5781,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2674 120),(R Z7012 u104 104),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3663,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1367 27),Z4482,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2258 108),Z6146,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u120 Z2894 120),(R Z7271 u104 104),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z783,Z3833,Z783,Z783⟩,⟨(R u30 (R Z1526 u14 14) 30),Z4628,(R u30 (R Z1526 u14 14) 30),(R u30 (R Z1526 u14 14) 30)⟩,⟨Z2404,(R (R Z6748 u4 4) u68 68),Z2404,Z2404⟩,⟨Z3070,(R Z7644 u104 104),Z3070,Z3070⟩⟩,⟨⟨(R u91 Z979 91),Z4212,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1791,Z5401,Z1791,Z1791⟩,⟨Z2560,(R (R Z6850 u4 4) u68 68),Z2560,Z2560⟩,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3268,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z993,Z4222,Z993,Z993⟩,⟨Z1815,Z5409,Z1815,Z1815⟩,⟨Z2565,(R (R Z6855 u4 4) u68 68),Z2565,Z2565⟩⟩,⟨⟨(R Z347 u72 72),Z3445,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u21 Z1163 21),Z4360,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5851,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u120 Z2680 120),Z7023,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u108 Z604 108),Z3689,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1378 91),Z4494,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2263 108),Z6304,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z7288,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u8 Z794 8),Z3854,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1560 27),Z4642,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2415,(R (R Z6755 u4 4) u68 68),Z2415,Z2415⟩,⟨(R Z3077 u44 44),Z7657,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3297,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,Z4258,Z1037,Z1037⟩,⟨(R u37 Z1879 37),Z5470,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2585,(R (R Z6878 u4 4) u68 68),Z2585,Z2585⟩⟩,⟨⟨Z406,Z3515,Z406,Z406⟩,⟨Z1202,Z4392,Z1202,Z1202⟩,⟨Z2137,(R (R Z5966 u4 4) u68 68),Z2137,Z2137⟩,⟨(R u101 Z2732 101),(R Z7110 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u78 Z698 78),Z3739,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u27 Z1396 27),Z4530,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2284 37),Z6536,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2934 121),(R Z7375 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z3891,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1598 91),Z4682,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2439,(R (R Z6775 u4 4) u68 68),Z2439,Z2439⟩,⟨(R u121 Z3136 121),(R Z7747 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z4290,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u101 Z1899 101),Z5612,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2619,Z6936,Z2619,Z2619⟩⟩,⟨⟨(R u78 Z497 78),Z3575,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u120 Z1240 120),Z4426,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u108 Z2159 108),(R (R Z5993 u4 4) u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u120 Z2793 120),(R Z7147 u104 104),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z724,Z3762,Z724,Z724⟩,⟨(R u91 Z1428 91),Z4566,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2325,(R (R Z6715 u4 4) u68 68),Z2325,Z2325⟩,⟨(R u57 Z2951 57),Z7458,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z910,Z4084,Z910,Z910⟩,⟨(R Z1658 u94 94),Z4730,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u108 Z2468 108),(R (R Z6796 u4 4) u68 68),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3186,Z7787,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3390,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1133,Z4326,Z1133,Z1133⟩,⟨(R u37 Z1962 37),Z5737,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2651,Z6998,Z2651,Z2651⟩⟩,⟨⟨(R u91 Z554 91),Z3635,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1331,Z4462,Z1331,Z1331⟩,⟨(R u108 Z2205 108),(R (R Z6022 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2843,Z7228,Z2843,Z2843⟩⟩,⟨⟨Z765,Z3814,Z765,Z765⟩,⟨(R u30 Z1502 30),Z4602,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u78 Z2371 78),(R (R Z6734 u4 4) u68 68),(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨Z2998,Z7526,Z2998,Z2998⟩⟩,⟨⟨Z936,Z4190,Z936,Z936⟩,⟨Z1760,Z5326,Z1760,Z1760⟩,⟨Z2537,(R (R Z6827 u4 4) u68 68),Z2537,Z2537⟩,⟨Z3221,(R Z7816 u104 104),Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3276,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1011,Z4230,Z1011,Z1011⟩,⟨Z1821,Z5441,Z1821,Z1821⟩,⟨Z2570,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2570,Z2570⟩⟩,⟨⟨Z352,Z3460,Z352,Z352⟩,⟨Z1181,Z4368,Z1181,Z1181⟩,⟨(R u57 Z2076 57),(R (R Z5953 u4 4) u68 68),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2688,Z7056,Z2688,Z2688⟩⟩,⟨⟨Z618,Z3694,Z618,Z618⟩,⟨(R u91 Z1382 91),Z4506,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2267 108),(R Z6320 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u120 (R Z2910 u104 104) 120),Z7310,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u78 Z804 78),Z3861,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u27 Z1570 27),Z4650,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2421,(R (R Z6760 u4 4) u68 68),Z2421,Z2421⟩,⟨(R u108 Z3095 108),(R Z7664 u104 104),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z3301 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1041 u68 68),Z4266,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1885 37),Z5507,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2589,(R (R Z6882 u4 4) u68 68),Z2589,Z2589⟩⟩,⟨⟨(R u65 Z441 65),Z3522,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1209 8),Z4400,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2141 u44 44),(R (R Z5971 u4 4) u68 68),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z2748 u85 85),Z7128,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u78 Z704 78),Z3745,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u27 Z1400 27),Z4542,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2294 37),(R Z6570 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2939 121),Z7401,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4060,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u30 Z1622 30),Z4690,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2450,(R (R Z6779 u4 4) u68 68),Z2450,Z2450⟩,⟨(R u121 Z3143 121),Z7765,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3335,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4302,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u101 Z1904 101),Z5641,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2630,Z6949,Z2630,Z2630⟩⟩,⟨⟨Z505,Z3598,Z505,Z505⟩,⟨Z1254,Z4434,Z1254,Z1254⟩,⟨Z2168,(R (R (R Z5998 u4 4) u68 68) u104 104),Z2168,Z2168⟩,⟨Z2799,(R Z7151 u104 104),Z2799,Z2799⟩⟩,⟨⟨Z739,Z3776,Z739,Z739⟩,⟨Z1447,Z4578,Z1447,Z1447⟩,⟨Z2335,(R (R Z6721 u4 4) u68 68),Z2335,Z2335⟩,⟨(R u57 Z2955 57),(R Z7464 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z921,Z4094,Z921,Z921⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5010,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2477,(R (R Z6801 u4 4) u68 68),Z2477,Z2477⟩,⟨Z3196,Z7793,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3415,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4334,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u37 Z1972 37),Z5771,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2661,Z7004,Z2661,Z2661⟩⟩,⟨⟨Z565,Z3642,Z565,Z565⟩,⟨(R Z1354 u94 94),Z4468,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2251 108),Z6056,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2852,Z7251,Z2852,Z2852⟩⟩,⟨⟨Z772,Z3820,Z772,Z772⟩,⟨(R u30 Z1509 30),Z4614,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2385,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2385,Z2385⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7541 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z954 27),Z4198,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,Z5376,Z1765,Z1765⟩,⟨Z2547,(R (R Z6842 u4 4) u68 68),Z2547,Z2547⟩,⟨Z3240,Z7841,Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3285 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1015 u4 4),Z4242,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5452,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2577,(R (R Z6870 u4 4) u68 68),Z2577,Z2577⟩⟩,⟨⟨(R u8 Z361 8),Z3491,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1194,Z4376,Z1194,Z1194⟩,⟨(R u121 Z2106 121),(R (R Z5957 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2697,Z7078,Z2697,Z2697⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z3713,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u91 Z1387 91),Z4514,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2271 108),Z6364,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2918 57),(R Z7354 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z810,Z3866,Z810,Z810⟩,⟨(R u91 Z1584 91),Z4662,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2430,(R (R Z6764 u4 4) u68 68),Z2430,Z2430⟩,⟨Z3105,(R Z7733 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z3307 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4274,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1891 101),Z5587,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2593,(R Z6893 u104 104),Z2593,Z2593⟩⟩,⟨⟨Z475,Z3546,Z475,Z475⟩,⟨(R u8 Z1218 8),Z4412,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2147 108),(R (R Z5975 u4 4) u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7134,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u78 Z712 78),Z3750,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u27 Z1404 27),Z4550,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),Z6590,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2943 121),Z7428,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z896,Z4068,Z896,Z896⟩,⟨Z1649,Z4702,Z1649,Z1649⟩,⟨(R Z2457 u44 44),(R (R (R Z6785 u4 4) u68 68) u104 104),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3155,(R Z7773 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3372,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1108,Z4310,Z1108,Z1108⟩,⟨(R u101 Z1939 101),Z5690,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2641,Z6972,Z2641,Z2641⟩⟩,⟨⟨(R u27 Z520 27),Z3604,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4442,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2191 u44 44),(R (R Z6006 u4 4) u68 68),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R Z2827 u56 56),Z7176,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z754,Z3786,Z754,Z754⟩,⟨(R u21 Z1461 21),Z4586,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z6726 u4 4) u68 68),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z2975 121),Z7502,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z926,Z4102,Z926,Z926⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5247,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2490 57),(R (R Z6805 u4 4) u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3206 u94 94),(R Z7804 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u78 Z290 78),Z3432,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4342,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u101 Z1996 101),Z5776,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2668 u56 56),Z7008,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3656,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1358 u94 94),Z4476,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2255 108),Z6106,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u120 Z2889 120),(R Z7266 u104 104),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z776,Z3824,Z776,Z776⟩,⟨(R u30 Z1518 30),Z4622,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2394,(R (R Z6745 u4 4) u68 68),Z2394,Z2394⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7563,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z971 91),Z4206,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1786,Z5397,Z1786,Z1786⟩,⟨Z2556,(R (R Z6846 u4 4) u68 68),Z2556,Z2556⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3292 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1028,Z4250,Z1028,Z1028⟩,⟨(R u108 Z1852 108),Z5462,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2581,(R (R Z6874 u4 4) u68 68),Z2581,Z2581⟩⟩,⟨⟨(R u8 Z368 8),Z3509,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R Z1198 u85 85),Z4384,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2122,(R (R Z5961 u4 4) u68 68),Z2122,Z2122⟩,⟨(R u37 Z2712 37),Z7091,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u78 Z647 78),Z3719,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u91 Z1391 91),Z4522,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2275 108),Z6398,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2930 121),(R Z7371 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z819 78),Z3881,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u91 Z1591 91),Z4670,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2434,(R (R Z6770 u4 4) u68 68),Z2434,Z2434⟩,⟨(R u57 Z3117 57),(R Z7743 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1096 21),Z4282,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1895 101),Z5596,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2606,Z6899,Z2606,Z2606⟩⟩,⟨⟨(R Z484 u14 14),Z3569,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1232,Z4420,Z1232,Z1232⟩,⟨(R u108 Z2155 108),(R (R Z5983 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u120 Z2781 120),Z7140,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z3756,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u91 Z1424 91),Z4558,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),(R Z6618 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2947 57),(R Z7445 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z904,Z4076,Z904,Z904⟩,⟨(R Z1654 u94 94),Z4722,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u108 Z2462 108),(R (R Z6790 u4 4) u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u30 Z3173 30),Z7783,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3378,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u30 Z1112 30),Z4318,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1958,Z5715,Z1958,Z1958⟩,⟨Z2646,Z6992,Z2646,Z2646⟩⟩,⟨⟨(R u91 Z544 91),Z3619,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,Z4450,Z1307,Z1307⟩,⟨(R u108 Z2197 108),(R (R Z6014 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u120 Z2837 120),Z7205,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z759,Z3799,Z759,Z759⟩,⟨(R Z1496 u94 94),Z4594,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2362 78),(R (R Z6730 u4 4) u68 68),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R u121 Z2979 121),Z7508,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z932,Z4114,Z932,Z932⟩,⟨(R Z1735 u38 38),Z5315,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2519 121),(R (R Z6823 u4 4) u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3210 u94 94),(R Z7809 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3437,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u21 Z1152 21),Z4348,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z2000 101),Z5782,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2675,(R Z7013 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3665,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1371 27),Z4484,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2259 108),Z6198,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u120 Z2896 120),Z7278,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z784,Z3835,Z784,Z784⟩,⟨Z1553,Z4630,Z1553,Z1553⟩,⟨Z2406,(R (R Z6749 u4 4) u68 68),Z2406,Z2406⟩,⟨(R Z3073 u44 44),Z7648,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u91 Z980 91),Z4214,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,Z5402,Z1799,Z1799⟩,⟨Z2561,(R (R Z6851 u4 4) u68 68),Z2561,Z2561⟩,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3270,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1002,Z4224,Z1002,Z1002⟩,⟨Z1817,Z5431,Z1817,Z1817⟩,⟨Z2566,(R (R (R Z6857 u4 4) u68 68) u104 104),Z2566,Z2566⟩⟩,⟨⟨(R Z348 u72 72),Z3446,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u21 Z1164 21),Z4362,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2064,Z5852,Z2064,Z2064⟩,⟨(R u120 Z2684 120),Z7031,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u108 Z607 108),Z3690,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1379 91),Z4496,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2264 108),(R Z6317 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u120 Z2907 120),(R Z7299 u104 104),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u8 Z795 8),Z3858,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1564 27),Z4644,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2416,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2416,Z2416⟩,⟨(R u108 Z3090 108),(R Z7661 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z3298 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1038 u68 68),Z4260,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1880 37),Z5472,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2586,(R (R Z6879 u4 4) u68 68),Z2586,Z2586⟩⟩,⟨⟨(R u1 Z411 1),Z3517,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u8 Z1204 8),Z4394,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2138 u44 44),(R (R Z5968 u4 4) u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u101 Z2734 101),Z7113,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u78 Z699 78),Z3741,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u27 Z1397 27),Z4532,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2285 37),(R Z6537 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2935 121),(R Z7376 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4054,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1606,Z4684,Z1606,Z1606⟩,⟨Z2443,(R (R Z6776 u4 4) u68 68),Z2443,Z2443⟩,⟨(R u121 Z3137 121),Z7755,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1101 21),Z4292,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1901 101),Z5616,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2621,Z6937,Z2621,Z2621⟩⟩,⟨⟨(R u78 Z498 78),Z3577,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u120 Z1242 120),Z4428,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2160,(R (R Z5994 u4 4) u68 68),Z2160,Z2160⟩,⟨(R u120 Z2794 120),(R Z7148 u104 104),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z726,Z3763,Z726,Z726⟩,⟨(R u91 Z1429 91),Z4568,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2329,(R (R Z6716 u4 4) u68 68),Z2329,Z2329⟩,⟨(R u57 Z2952 57),Z7459,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z913,Z4088,Z913,Z913⟩,⟨Z1659,Z4732,Z1659,Z1659⟩,⟨Z2471,(R (R Z6797 u4 4) u68 68),Z2471,Z2471⟩,⟨Z3187,Z7788,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3394,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,Z4328,Z1134,Z1134⟩,⟨(R u37 Z1969 37),Z5741,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2655,Z6999,Z2655,Z2655⟩⟩,⟨⟨(R u91 Z555 91),Z3637,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1347,Z4463,Z1347,Z1347⟩,⟨Z2207,(R (R Z6026 u4 4) u68 68),Z2207,Z2207⟩,⟨Z2845,(R Z7230 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z768,Z3816,Z768,Z768⟩,⟨(R u30 Z1504 30),Z4604,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u78 Z2374 78),(R (R Z6736 u4 4) u68 68),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7527,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z941 27),Z4192,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1761,Z5328,Z1761,Z1761⟩,⟨Z2541,(R (R Z6828 u4 4) u68 68),Z2541,Z2541⟩,⟨Z3233,(R Z7817 u104 104),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3277,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1012 u4 4),Z4232,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1824,Z5443,Z1824,Z1824⟩,⟨Z2571,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2571,Z2571⟩⟩,⟨⟨(R u8 Z355 8),Z3463,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1182,Z4370,Z1182,Z1182⟩,⟨(R u121 Z2093 121),(R (R Z5954 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2690 120),(R Z7060 u104 104),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z637,Z3707,Z637,Z637⟩,⟨(R u91 Z1383 91),Z4508,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2268 108),Z6332,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z7312 u104 104),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R u78 Z806 78),Z3862,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u27 Z1571 27),Z4652,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2424,(R (R Z6761 u4 4) u68 68),Z2424,Z2424⟩,⟨(R u108 Z3097 108),(R Z7665 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3303,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1044 21),Z4268,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5508,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2590,(R (R Z6883 u4 4) u68 68),Z2590,Z2590⟩⟩,⟨⟨(R u65 Z450 65),Z3524,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1212,Z4402,Z1212,Z1212⟩,⟨(R Z2143 u44 44),(R (R Z5972 u4 4) u68 68),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2753,(R Z7129 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z706 78),Z3746,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u27 Z1401 27),Z4544,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2296 37),Z6578,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2940 121),(R Z7403 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4062,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1631,Z4692,Z1631,Z1631⟩,⟨Z2451,(R (R Z6781 u4 4) u68 68),Z2451,Z2451⟩,⟨(R u121 Z3144 121),(R Z7770 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3337,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1105 21),Z4304,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1936 101),Z5656,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2632,Z6955,Z2632,Z2632⟩⟩,⟨⟨Z509,Z3601,Z509,Z509⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4436,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2170,(R (R (R Z5999 u4 4) u68 68) u104 104),Z2170,Z2170⟩,⟨Z2804,Z7163,Z2804,Z2804⟩⟩,⟨⟨Z745,Z3780,Z745,Z745⟩,⟨(R u30 (R u21 Z1449 21) 30),Z4580,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2341,(R (R Z6722 u4 4) u68 68),Z2341,Z2341⟩,⟨(R u57 Z2956 57),(R Z7465 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z922,Z4096,Z922,Z922⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5014,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 Z2480 108),(R (R Z6802 u4 4) u68 68),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3198,Z7794,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3417,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4336,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u37 Z1973 37),Z5772,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2662,Z7005,Z2662,Z2662⟩⟩,⟨⟨Z566,Z3644,Z566,Z566⟩,⟨(R Z1355 u94 94),Z4470,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2252 108),(R Z6070 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2858,Z7253,Z2858,Z2858⟩⟩,⟨⟨Z773,Z3821,Z773,Z773⟩,⟨(R u30 Z1511 30),Z4616,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2388,(R (R Z6742 u4 4) u68 68),Z2388,Z2388⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7543 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z964 91),Z4200,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1771,Z5377,Z1771,Z1771⟩,⟨Z2551,(R (R Z6843 u4 4) u68 68),Z2551,Z2551⟩,⟨Z3245,Z7850,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3288 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1016,Z4244,Z1016,Z1016⟩,⟨(R (R Z1844 u4 4) u44 44),Z5454,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2578,(R (R Z6871 u4 4) u68 68),Z2578,Z2578⟩⟩,⟨⟨(R u8 Z362 8),Z3495,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1195 u85 85),Z4378,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2109 121),(R (R Z5958 u4 4) u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2700,Z7083,Z2700,Z2700⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z3715,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u91 Z1388 91),Z4516,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2272 108),Z6366,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2926 57),Z7358,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z813,Z3868,Z813,Z813⟩,⟨(R u91 Z1585 91),Z4664,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2431,(R (R Z6765 u4 4) u68 68),Z2431,Z2431⟩,⟨(R u57 Z3106 57),Z7737,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 Z3308 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4276,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z5589,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2594,Z6895,Z2594,Z2594⟩⟩,⟨⟨(R Z480 u14 14),Z3563,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1223 u56 56),Z4414,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2148,(R (R Z5976 u4 4) u68 68),Z2148,Z2148⟩,⟨(R (R Z2777 u38 38) u56 56),Z7135,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u78 Z715 78),Z3752,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u91 Z1421 91),Z4552,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),Z6592,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2944 121),Z7430,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z897,Z4070,Z897,Z897⟩,⟨Z1651,Z4704,Z1651,Z1651⟩,⟨(R Z2458 u44 44),(R (R Z6787 u4 4) u68 68),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3158,(R Z7774 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3373,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u30 Z1109 30),Z4312,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u101 Z1940 101),Z5691,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2642,Z6973,Z2642,Z2642⟩⟩,⟨⟨(R u27 Z522 27),Z3613,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4444,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2193 u44 44),(R (R Z6007 u4 4) u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z2829 u56 56),(R Z7180 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z755,Z3789,Z755,Z755⟩,⟨(R u21 Z1467 21),Z4588,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z6727 u4 4) u68 68),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z2976 121),Z7503,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z927,Z4104,Z927,Z927⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨(R u57 Z2499 57),(R (R Z6819 u4 4) u68 68),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3207 u94 94),(R Z7805 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3433,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1147 u94 94),Z4343,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u101 Z1997 101),Z5778,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2670 u56 56),(R Z7010 u104 104),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R Z588 u44 44),Z3658,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1364 27),Z4478,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2256 108),Z6109,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u120 Z2890 120),(R Z7267 u104 104),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z777,Z3825,Z777,Z777⟩,⟨(R u30 (R Z1521 u14 14) 30),Z4624,(R u30 (R Z1521 u14 14) 30),(R u30 (R Z1521 u14 14) 30)⟩,⟨Z2401,(R (R Z6746 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3052,Z7565,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z973 91),Z4208,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1787,Z5398,Z1787,Z1787⟩,⟨Z2557,(R (R Z6847 u4 4) u68 68),Z2557,Z2557⟩,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3293,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1030,Z4252,Z1030,Z1030⟩,⟨(R u108 Z1858 108),Z5463,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2582,(R (R Z6875 u4 4) u68 68),Z2582,Z2582⟩⟩,⟨⟨(R u8 Z369 8),Z3510,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1199,Z4386,Z1199,Z1199⟩,⟨Z2126,(R (R Z5962 u4 4) u68 68),Z2126,Z2126⟩,⟨(R u37 Z2714 37),Z7092,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u78 Z648 78),Z3721,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u91 Z1393 91),Z4524,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,(R Z6464 u104 104),Z2276,Z2276⟩,⟨(R u121 Z2931 121),(R Z7372 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z822,Z3883,Z822,Z822⟩,⟨(R u91 Z1592 91),Z4672,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2435,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2435,Z2435⟩,⟨(R u57 Z3118 57),(R Z7744 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4284,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u101 Z1896 101),Z5601,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2615,(R Z6924 u104 104),Z2615,Z2615⟩⟩,⟨⟨(R Z485 u14 14),Z3570,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u120 Z1234 120),Z4422,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u108 Z2156 108),(R (R Z5984 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u120 Z2790 120),Z7142,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z3757,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R u91 Z1425 91),Z4560,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),(R Z6620 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2948 57),Z7449,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z906,Z4078,Z906,Z906⟩,⟨(R Z1655 u94 94),Z4724,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2464,(R (R Z6791 u4 4) u68 68),Z2464,Z2464⟩,⟨(R u30 Z3174 30),Z7784,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3380,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 Z1113 30),Z4320,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u37 Z1959 37),Z5716,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2647,(R Z6993 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u91 Z546 91),Z3620,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u30 Z1319 30),Z4452,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u108 Z2198 108),(R (R Z6016 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u120 Z2839 120),(R Z7207 u104 104),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z760,Z3810,Z760,Z760⟩,⟨(R (R Z1498 u85 85) u94 94),Z4596,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u78 Z2365 78),(R (R Z6731 u4 4) u68 68),(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨(R u121 Z2980 121),Z7509,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z933,Z4116,Z933,Z933⟩,⟨(R Z1737 u38 38),Z5317,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2525 121),(R (R Z6824 u4 4) u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3211,(R Z7810 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3439,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1155,Z4350,Z1155,Z1155⟩,⟨Z2016,Z5787,Z2016,Z2016⟩,⟨Z2676,(R Z7014 u104 104),Z2676,Z2676⟩⟩,⟨⟨(R u108 Z595 108),Z3666,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1372 27),Z4486,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2260 108),Z6258,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u120 Z2898 120),Z7279,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u8 Z785 8),Z3837,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1554 27),Z4632,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2407,(R (R Z6750 u4 4) u68 68),Z2407,Z2407⟩,⟨Z3074,Z7650,Z3074,Z3074⟩⟩,⟨⟨(R u91 Z982 91),Z4216,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1812,Z5403,Z1812,Z1812⟩,⟨Z2562,(R (R Z6852 u4 4) u68 68),Z2562,Z2562⟩,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3271,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1004,Z4226,Z1004,Z1004⟩,⟨Z1818,Z5432,Z1818,Z1818⟩,⟨Z2567,(R (R (R Z6858 u4 4) u68 68) u104 104),Z2567,Z2567⟩⟩,⟨⟨(R Z349 u72 72),Z3447,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1173,Z4364,Z1173,Z1173⟩,⟨(R u57 Z2067 57),Z5854,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2685 120),Z7032,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u108 Z610 108),Z3691,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1380 91),Z4502,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2265 108),(R Z6318 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7302,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z796,Z3859,Z796,Z796⟩,⟨(R u27 Z1565 27),Z4646,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2418,(R (R Z6758 u4 4) u68 68),Z2418,Z2418⟩,⟨(R u108 Z3092 108),(R Z7662 u104 104),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z3299 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1039 u68 68),Z4262,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1882 37),Z5497,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2587,(R (R Z6880 u4 4) u68 68),Z2587,Z2587⟩⟩,⟨⟨(R u65 Z434 65),Z3519,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1206,Z4396,Z1206,Z1206⟩,⟨(R Z2139 u44 44),(R (R Z5969 u4 4) u68 68),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u101 Z2738 101),Z7114,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u78 Z701 78),Z3742,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u27 Z1398 27),Z4534,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2290 37),(R Z6539 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2936 121),Z7394,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4056,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u30 Z1620 30),Z4686,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2444,(R (R Z6777 u4 4) u68 68),Z2444,Z2444⟩,⟨(R u121 Z3138 121),Z7759,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3331,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1102 21),Z4294,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1902 101),Z5636,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2623,(R Z6938 u104 104),Z2623,Z2623⟩⟩,⟨⟨Z501,Z3578,Z501,Z501⟩,⟨(R u120 Z1245 120),Z4430,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2161,(R (R Z5996 u4 4) u68 68),Z2161,Z2161⟩,⟨(R u120 Z2795 120),(R Z7149 u104 104),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z728,Z3765,Z728,Z728⟩,⟨(R u91 Z1430 91),Z4570,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2330,(R (R Z6717 u4 4) u68 68),Z2330,Z2330⟩,⟨(R u57 Z2953 57),(R Z7462 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z914,Z4090,Z914,Z914⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4935,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2473 108),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3192,Z7789,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3412,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1137,Z4330,Z1137,Z1137⟩,⟨(R u37 Z1970 37),Z5760,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2656,(R Z7001 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u91 Z557 91),Z3639,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1348,Z4464,Z1348,Z1348⟩,⟨Z2222,Z6044,Z2222,Z2222⟩,⟨Z2847,Z7236,Z2847,Z2847⟩⟩,⟨⟨Z770,Z3817,Z770,Z770⟩,⟨(R u30 Z1505 30),Z4610,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2376,(R (R Z6738 u4 4) u68 68),Z2376,Z2376⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7529,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z944 27),Z4194,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1762,Z5353,Z1762,Z1762⟩,⟨Z2544,(R (R Z6839 u4 4) u68 68),Z2544,Z2544⟩,⟨Z3234,Z7835,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3280,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1013 u4 4),Z4234,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1830,Z5444,Z1830,Z1830⟩,⟨Z2573,(R (R (R Z6862 u4 4) u68 68) u104 104),Z2573,Z2573⟩⟩,⟨⟨(R u8 Z356 8),Z3488,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1184,Z4372,Z1184,Z1184⟩,⟨(R u121 Z2096 121),(R (R Z5955 u4 4) u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2691 120),(R Z7074 u104 104),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z3708,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u91 Z1384 91),Z4510,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2269 108),Z6341,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2916 57),(R Z7335 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z807 78),Z3863,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u27 Z1572 27),Z4654,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2427,(R (R Z6762 u4 4) u68 68),Z2427,Z2427⟩,⟨(R u108 Z3098 108),Z7675,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z3304 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1055 21),Z4270,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1889 101),Z5545,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2591,Z6891,Z2591,Z2591⟩⟩,⟨⟨Z455,Z3525,Z455,Z455⟩,⟨(R u8 Z1213 8),Z4404,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2144 108),(R (R Z5973 u4 4) u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2771,Z7131,Z2771,Z2771⟩⟩,⟨⟨(R u78 Z708 78),Z3747,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u27 Z1402 27),Z4546,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2299,Z6580,Z2299,Z2299⟩,⟨(R u121 Z2941 121),Z7424,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z883,Z4064,Z883,Z883⟩,⟨Z1640,Z4698,Z1640,Z1640⟩,⟨Z2455,(R (R Z6783 u4 4) u68 68),Z2455,Z2455⟩,⟨(R u121 Z3149 121),(R Z7771 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1106 30),Z4306,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1937 101),Z5661,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2633,Z6956,Z2633,Z2633⟩⟩,⟨⟨Z512,Z3602,Z512,Z512⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4438,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2181,(R (R (R Z6000 u4 4) u68 68) u104 104),Z2181,Z2181⟩,⟨Z2806,Z7165,Z2806,Z2806⟩⟩,⟨⟨Z749,Z3783,Z749,Z749⟩,⟨(R u30 (R u21 Z1455 21) 30),Z4582,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R Z2350 u38 38),(R (R (R Z6723 u4 4) u68 68) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2973 121),(R Z7466 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z924,Z4098,Z924,Z924⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5020,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2485 u104 104),(R (R Z6803 u4 4) u68 68),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3201,Z7795,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z247,Z3418,Z247,Z247⟩,⟨(R Z1144 u85 85),Z4338,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1974 37),Z5773,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2663,Z7006,Z2663,Z2663⟩⟩,⟨⟨Z577,Z3645,Z577,Z577⟩,⟨(R Z1356 u94 94),Z4472,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2253 108),(R Z6072 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u120 Z2886 120),Z7254,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z774,Z3822,Z774,Z774⟩,⟨(R u30 Z1513 30),Z4618,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2389,(R (R Z6743 u4 4) u68 68),Z2389,Z2389⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7553,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z967 91),Z4202,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1773,Z5379,Z1773,Z1773⟩,⟨Z2553,(R (R Z6844 u4 4) u68 68),Z2553,Z2553⟩,⟨Z3251,Z7851,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3289 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,Z4246,Z1019,Z1019⟩,⟨(R u108 Z1846 108),Z5459,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2579,(R (R Z6872 u4 4) u68 68),Z2579,Z2579⟩⟩,⟨⟨(R u8 Z363 8),Z3496,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1196 u85 85),Z4380,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2112,(R (R Z5959 u4 4) u68 68),Z2112,Z2112⟩,⟨(R u37 Z2703 37),Z7085,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z644 u5 5),Z3716,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1389 91),Z4518,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2273 108),(R Z6370 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2927 57),(R Z7362 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z815 78),Z3875,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u91 Z1586 91),Z4666,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2432,(R (R Z6767 u4 4) u68 68),Z2432,Z2432⟩,⟨(R u57 Z3111 57),Z7739,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z3310 120),Z35,Z35⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4278,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1893 101),Z5591,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2597,Z6896,Z2597,Z2597⟩⟩,⟨⟨(R Z481 u14 14),Z3564,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1229,Z4416,Z1229,Z1229⟩,⟨Z2152,(R (R Z5981 u4 4) u68 68),Z2152,Z2152⟩,⟨(R Z2778 u38 38),(R Z7137 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z3754,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R u91 Z1422 91),Z4554,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),(R Z6606 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2945 121),Z7431,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z898,Z4072,Z898,Z898⟩,⟨Z1652,Z4706,Z1652,Z1652⟩,⟨(R Z2460 u44 44),(R (R Z6788 u4 4) u68 68),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3161,(R Z7775 u104 104),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3375,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 Z1110 30),Z4314,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 Z1941 101),Z5711,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2644,(R Z6974 u104 104),Z2644,Z2644⟩⟩,⟨⟨(R u27 Z531 27),Z3614,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4446,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2194 u44 44),(R (R Z6008 u4 4) u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z2830 u56 56),(R Z7194 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z757,Z3792,Z757,Z757⟩,⟨(R (R Z1494 u85 85) u94 94),Z4590,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z6728 u4 4) u68 68),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u121 Z2977 121),(R Z7504 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z930,Z4110,Z930,Z930⟩,⟨Z1726,Z5276,Z1726,Z1726⟩,⟨Z2511,(R (R Z6820 u4 4) u68 68),Z2511,Z2511⟩,⟨(R Z3208 u94 94),(R Z7806 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z300,Z3434,Z300,Z300⟩,⟨Z1148,Z4344,Z1148,Z1148⟩,⟨(R u101 Z1998 101),Z5780,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2672 u56 56),(R Z7011 u104 104),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3661,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1365 27),Z4480,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2257 108),Z6121,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u120 Z2892 120),(R Z7269 u104 104),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u8 Z782 8),Z3830,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 (R Z1524 u14 14) 30),Z4626,(R u30 (R Z1524 u14 14) 30),(R u30 (R Z1524 u14 14) 30)⟩,⟨Z2403,(R (R Z6747 u4 4) u68 68),Z2403,Z2403⟩,⟨Z3063,Z7643,Z3063,Z3063⟩⟩,⟨⟨(R u91 Z977 91),Z4210,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1788,Z5400,Z1788,Z1788⟩,⟨Z2558,(R (R (R Z6848 u4 4) u68 68) u104 104),Z2558,Z2558⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3294,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1033,Z4254,Z1033,Z1033⟩,⟨(R (R Z1867 u68 68) u104 104),Z5467,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2583,(R (R Z6876 u4 4) u68 68),Z2583,Z2583⟩⟩,⟨⟨(R u8 Z373 8),Z3512,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R Z1200 u85 85),Z4388,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2135,(R (R Z5963 u4 4) u68 68),Z2135,Z2135⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7108,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z660,Z3722,Z660,Z660⟩,⟨Z1394,Z4526,Z1394,Z1394⟩,⟨(R u37 Z2278 37),Z6482,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2932 121),(R Z7373 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z828 u72 72),Z3885,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1596 91),Z4674,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2437,(R (R Z6773 u4 4) u68 68),Z2437,Z2437⟩,⟨(R u57 Z3124 57),(R Z7745 u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1098 21),Z4286,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1897 101),Z5603,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2616,Z6932,Z2616,Z2616⟩⟩,⟨⟨(R u78 Z492 78),Z3572,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u120 Z1236 120),Z4423,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2157 108),(R (R Z5990 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u120 Z2791 120),Z7144,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z3758,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u91 Z1426 91),Z4562,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),(R (R Z6713 u4 4) u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2949 57),Z7455,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z908,Z4080,Z908,Z908⟩,⟨(R Z1656 u94 94),Z4726,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2465,(R (R Z6792 u4 4) u68 68),Z2465,Z2465⟩,⟨(R u30 Z3177 30),Z7785,(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3382,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z4322,Z1114,Z1114⟩,⟨(R u37 Z1960 37),Z5735,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2649,Z6995,Z2649,Z2649⟩⟩,⟨⟨(R u91 Z548 91),Z3632,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u30 Z1324 30),Z4458,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u108 Z2201 108),(R (R Z6018 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u120 Z2840 120),Z7209,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z761,Z3811,Z761,Z761⟩,⟨(R Z1499 u85 85),Z4598,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2367,(R (R Z6732 u4 4) u68 68),Z2367,Z2367⟩,⟨(R u121 Z2981 121),(R Z7523 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z934,Z4118,Z934,Z934⟩,⟨Z1751,Z5322,Z1751,Z1751⟩,⟨(R u121 Z2529 121),(R (R Z6825 u4 4) u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3219,(R Z7812 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3441,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1158,Z4352,Z1158,Z1158⟩,⟨(R u8 Z2020 8),Z5788,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u120 Z2678 120),(R Z7015 u104 104),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u108 Z598 108),Z3668,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1374 27),Z4488,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2261 108),Z6276,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u120 Z2900 120),Z7283,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u8 Z786 8),Z3840,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1558 27),Z4638,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2411,(R (R Z6752 u4 4) u68 68),Z2411,Z2411⟩,⟨(R Z3075 u44 44),(R Z7652 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z985,Z4218,Z985,Z985⟩,⟨Z1813,Z5405,Z1813,Z1813⟩,⟨Z2563,(R (R Z6853 u4 4) u68 68),Z2563,Z2563⟩,Z3265⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46409 ok46409)
