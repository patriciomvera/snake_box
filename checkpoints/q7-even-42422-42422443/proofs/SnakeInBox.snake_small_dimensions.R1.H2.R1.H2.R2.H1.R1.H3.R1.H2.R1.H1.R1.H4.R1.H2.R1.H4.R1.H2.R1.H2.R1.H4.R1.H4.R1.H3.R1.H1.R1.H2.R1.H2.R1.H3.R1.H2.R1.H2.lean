import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s23775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084360455804573614104) (lf 57349) (lf 57349)) (node (lf 35737416622121) (lf 135802302988336) (lf 35737416622121) (lf 35737416622121)) (node (lf 1585337444088922200) (lf 972858889278324756) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3260687) (lf 129757942186032) (lf 3260687) (lf 3260687))) (node (node (lf 83418980840616371454885892) (lf 9150539909450900865052) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622809) (lf 765696601867108360) (lf 16711622809) (lf 16711622809)) (node (lf 9224444023324234498218) (lf 8560027925209495666714) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3440993)) (node (node (lf 121508719730837) (lf 6862972516317008347180) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819325087) (lf 129755660206088) (lf 12819325087) (lf 12819325087)) (node (lf 16443547861) (lf 122052099309600) (lf 16443547861) (lf 16443547861)) (lf 107212853608476)) (node (node (lf 6912548903) (lf 135800021008392) (lf 6912548903) (lf 6912548903)) (node (lf 122610110882003) (lf 972867685371379726) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445872513899808129212) (lf 1044956070835716132) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 1035944475614822484))) (node (node (node (lf 873787397950718084) (lf 6346391615862070296604) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1466531) (lf 1112516663926652988) (lf 1466531) (lf 1466531)) (node (lf 1099008067021611234) (lf 1062942980480253972) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3326235) (lf 1071977670210601020) (lf 3326235) (lf 3326235))) (node (node (lf 5838675991) (lf 9298275991627431346204) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 118753161641992) (lf 68723839311931) (lf 68723839311931)) (node (lf 140203773485287) (lf 7969840201240773361690) (lf 140203773485287) (lf 140203773485287)) (lf 3391859)) (node (node (lf 35736342749213) (lf 864785693971841068) (lf 35736342749213) (lf 35736342749213)) (node (lf 140750441922744) (lf 1071978764487606280) (lf 140750441922744) (lf 140750441922744)) (node (lf 113643749955258445950812216) (lf 1044943972181000224) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107213658783784)) (node (node (lf 127554691580068) (lf 12012748814) (lf 127554691580068) (lf 127554691580068)) (node (lf 66526963769429) (lf 1153014971685486606) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445881518900173848766) (lf 9445579735936314867754) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 139651063988320))) (node (node (node (lf 22541666164743) (lf 7822176177757792567324) (lf 22541666164743) (lf 22541666164743)) (node (lf 9002857884217955877012) (lf 1153057309863182440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076870068535266164902) (lf 8191246162823429537812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178801) (lf 1044956074325377112) (lf 3178801) (lf 3178801))) (node (node (lf 84628054252200188107210772) (lf 864777996316704798) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115557187757) (lf 1071946878649925640) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007715) (lf 129757137289242) (lf 1007715) (lf 1007715)) (lf 3383707)) (node (node (lf 11476967587) (lf 864793389479493690) (lf 11476967587) (lf 11476967587)) (node (lf 15571026118) (lf 120956211331086) (lf 15571026118) (lf 15571026118)) (node (lf 16980599003) (lf 1071978764487606304) (lf 16980599003) (lf 16980599003)) (lf 878300895061114926)) (node (node (lf 1053944579064430763) (lf 140754065293326) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16846135515) (lf 1153024867290284046) (lf 16846135515) (lf 16846135515)) (node (lf 70926889525345) (lf 8781695107665167712298) (lf 70926889525345) (lf 70926889525345)) (lf 6346382606463792283672))) (node (node (node (lf 1204243) (lf 7084360458003596869660) (lf 1204243) (lf 1204243)) (node (lf 2023575) (lf 140746078404616) (lf 2023575) (lf 2023575)) (node (lf 16712016103) (lf 1062977065341222932) (lf 16712016103) (lf 16712016103)) (node (lf 3162439) (lf 140753327849600) (lf 3162439) (lf 3162439))) (node (node (lf 981871590655615122) (lf 8412580081105698816040) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7084401006900703232156) (lf 127550328537096) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 2007157) (lf 1044925280483049504) (lf 2007157) (lf 2007157)) (lf 107212585173016)) (node (node (lf 125905424130211) (lf 9150548947436481200212) (lf 125905424130211) (lf 125905424130211)) (node (lf 12544308436063486623764) (lf 90162369658894) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141304224768189) (lf 129753378324516) (lf 141304224768189) (lf 141304224768189)) (lf 107214866743354)) (node (node (lf 15906349229) (lf 16577822752) (lf 15906349229) (lf 15906349229)) (node (lf 1826911) (lf 1071978764487606286) (lf 1826911) (lf 1826911)) (node (lf 141304157634752) (lf 1153030364848504880) (lf 141304157634752) (lf 141304157634752)) (lf 7084306412609045069848)))) (node (node (node (node (lf 286727) (lf 864774697781821464) (lf 286727) (lf 286727)) (node (lf 62125695672361) (lf 16577691696) (lf 62125695672361) (lf 62125695672361)) (node (lf 15504023779) (lf 129752304451604) (lf 15504023779) (lf 15504023779)) (node (lf 3195157) (lf 140753327095856) (lf 3195157) (lf 3195157))) (node (node (lf 99516339658901) (lf 9150548916650155622428) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001394393243) (lf 972862187813158920) (lf 138001394393243) (lf 138001394393243)) (node (lf 139104127590573) (lf 8191120065332397817882) (lf 139104127590573) (lf 139104127590573)) (lf 3424615)) (node (node (lf 18144022454287) (lf 6862999537914772619308) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325151) (lf 999917870841004040) (lf 17114325151) (lf 17114325151)) (node (lf 991351) (lf 140746078683168) (lf 991351) (lf 991351)) (lf 878294296917508126)) (node (node (lf 15503515811) (lf 12012879880) (lf 15503515811) (lf 15503515811)) (node (lf 122609976533143) (lf 129753378226190) (lf 122609976533143) (lf 122609976533143)) (node (lf 70927023726687) (lf 1062971568856743972) (lf 70927023726687) (lf 70927023726687)) (lf 117660831187030))) (node (node (node (lf 2483200005) (lf 7084261378811794538524) (lf 2483200005) (lf 2483200005)) (node (lf 93091568025198314593337380) (lf 135804451749976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1099008067021611172) (lf 891794094777827348) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178789) (lf 1071986466303623228) (lf 3178789) (lf 3178789))) (node (node (lf 10268893319) (lf 6420223629252828135454) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860077) (lf 15837954056) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407344877742) (lf 9445579727140221845530) (lf 131407344877742) (lf 131407344877742)) (lf 3408249)) (node (node (lf 53330676293663) (lf 1144008871808729132) (lf 53330676293663) (lf 53330676293663)) (node (lf 1859779) (lf 1153049056546455560) (lf 1859779) (lf 1859779)) (node (lf 141303956283609) (lf 120960775290912) (lf 141303956283609) (lf 141303956283609)) (lf 1116999921246863400)) (node (node (lf 32438747504683) (lf 135801094881294) (lf 32438747504683) (lf 32438747504683)) (node (lf 12691900407449987481624) (lf 14764343310) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 70927023841393) (lf 8191327239711350259754) (lf 70927023841393) (lf 70927023841393)) (lf 1135032463510175844))) (node (node (node (lf 9740061028098481635332) (lf 8486258964412544385052) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1564857) (lf 2147598344) (lf 1564857) (lf 1564857)) (node (lf 66527500755045) (lf 8191327227616722354196) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359031) (lf 1062971572346404952) (lf 3359031) (lf 3359031))) (node (node (lf 118757524684948) (lf 6862963506918730334248) (lf 118757524684948) (lf 118757524684948)) (node (lf 139100906021045) (lf 891806189405683720) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056437) (lf 1062971568185655322) (lf 2056437) (lf 2056437)) (lf 3309953)) (node (node (lf 8338730055520019054755) (lf 963875879816708160) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15705260226) (lf 1071938082556772366) (lf 15705260226) (lf 15705260226)) (node (lf 17114816699) (lf 130857722298400) (lf 17114816699) (lf 17114816699)) (lf 878307492533633076)) (node (node (lf 33538393350187) (lf 135799618535444) (lf 33538393350187) (lf 33538393350187)) (node (lf 14967070875) (lf 120960775290894) (lf 14967070875) (lf 14967070875)) (node (lf 70926621089857) (lf 9445804915917683802154) (lf 70926621089857) (lf 70926621089857)) (lf 7084252369413516525592))) (node (node (node (lf 14161207443) (lf 837755299040804892) (lf 14161207443) (lf 14161207443)) (node (lf 4362543145) (lf 765693303332175880) (lf 4362543145) (lf 4362543145)) (node (lf 15638241449) (lf 765696601867157530) (lf 15638241449) (lf 15638241449)) (node (lf 3342663) (lf 9445804944504986124382) (lf 3342663) (lf 3342663))) (node (node (lf 1286173) (lf 9150539916047970631720) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 891816085010481160) (lf 1564735) (lf 1564735)) (node (lf 8121131061) (lf 93461709930528) (lf 8121131061) (lf 8121131061)) (lf 878288799225069596)) (node (node (lf 125905692598437) (lf 139646433362016) (lf 125905692598437) (lf 125905692598437)) (node (lf 134705007239381) (lf 108856349032462) (lf 134705007239381) (lf 134705007239381)) (node (lf 141304224719085) (lf 8191201135623248773156) (lf 141304224719085) (lf 141304224719085)) (lf 1135014320964337722)) (node (node (lf 61026184060971) (lf 140754065293344) (lf 61026184060971) (lf 61026184060971)) (node (lf 69825364418591) (lf 1153049056546455566) (lf 69825364418591) (lf 69825364418591)) (node (lf 3318163) (lf 129756868313136) (lf 3318163) (lf 3318163)) (lf 8486258962213521129496)))) (node (node (node (node (lf 1204357) (lf 954846691403137048) (lf 1204357) (lf 1204357)) (node (lf 11216124826914795126824) (lf 15839158320) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1876069) (lf 7969732111551181389844) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 990910677894496316) (lf 3375385) (lf 3375385))) (node (node (lf 117110136348821) (lf 1144000075715575836) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150620029098) (lf 129752707055624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135037413930598572) (lf 846761396367917082) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3285391)) (node (node (lf 52228882915343) (lf 9297969755648862617644) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862567457) (lf 1153040260453302280) (lf 70922862567457) (lf 70922862567457)) (node (lf 2040055) (lf 999902477677985824) (lf 2040055) (lf 2040055)) (lf 1135014319085289502)) (node (node (lf 1384489) (lf 14765416456) (lf 1384489) (lf 1384489)) (node (lf 9076798001593970114710) (lf 846770192460890126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358985967) (lf 9445804912619148918820) (lf 141304358985967) (lf 141304358985967)) (lf 1117010368419266646))) (node (node (node (lf 1351813) (lf 8412426952121298173980) (lf 1351813) (lf 1351813)) (node (lf 103915996881045) (lf 129756869058648) (lf 103915996881045) (lf 103915996881045)) (node (lf 131407277777123) (lf 1044916484390125588) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309861) (lf 1062968272603512902) (lf 3309861) (lf 3309861))) (node (node (lf 10671546503) (lf 8412471989217083588638) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311925) (lf 90163174998024) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129856913457) (lf 9445624763136495632410) (lf 62129856913457) (lf 62129856913457)) (lf 3506553)) (node (node (lf 53330676293657) (lf 864786792409727022) (lf 53330676293657) (lf 53330676293657)) (node (lf 179227241013254) (lf 693635708220506126) (lf 179227241013254) (lf 179227241013254)) (node (lf 9445854497302812229816) (lf 1071975465952673824) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 878300894926897196)) (node (node (lf 1342104577746755618) (lf 14765416462) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14564384921) (lf 130849266073614) (lf 14564384921) (lf 14564384921)) (node (lf 70927023808609) (lf 999920074964582442) (lf 70927023808609) (lf 70927023808609)) (lf 1144040762276560998))) (node (node (node (lf 1417349) (lf 6641602571436743295004) (lf 1417349) (lf 1417349)) (node (lf 1564851) (lf 103358119657480) (lf 1564851) (lf 1564851)) (node (lf 66527500754985) (lf 9445705824631253565460) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375425) (lf 1153051261475487832) (lf 3375425) (lf 3375425))) (node (node (lf 32437673631771) (lf 783718701655769128) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557138589) (lf 129753780928520) (lf 106115557138589) (lf 106115557138589)) (node (lf 2056439) (lf 9445777885523826507802) (lf 2056439) (lf 2056439)) (lf 878300893584719896)) (node (node (lf 55528357437477) (lf 1135012667535917120) (lf 55528357437477) (lf 55528357437477)) (node (lf 14295916691) (lf 84665616777230) (lf 14295916691) (lf 14295916691)) (node (lf 2072701) (lf 7969759141945038684196) (lf 2072701) (lf 2072701)) (lf 1035935128759353396)) (node (node (lf 11611234469) (lf 1153019920830693396) (lf 11611234469) (lf 11611234469)) (node (lf 139103053766869) (lf 1071975465952673806) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304359002361) (lf 999902477677985840) (lf 141304359002361) (lf 141304359002361)) (lf 9150287705672744402968))) (node (node (node (lf 29139004497941) (lf 9297996768450533867548) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 120956211331080) (lf 12416622761) (lf 12416622761)) (node (lf 15906726115) (lf 972862187813208090) (lf 15906726115) (lf 15906726115)) (lf 3424599)) (node (node (lf 33537319477269) (lf 1116985074618466344) (lf 33537319477269) (lf 33537319477269)) (node (lf 8523341883) (lf 1044938474622779400) (lf 8523341883) (lf 8523341883)) (node (lf 7852564565) (lf 1044928579017981984) (lf 7852564565) (lf 7852564565)) (lf 878300893853155356)) (node (node (lf 125906229436549) (lf 1117018059967430756) (lf 125906229436549) (lf 125906229436549)) (node (lf 1098999269854716114) (lf 127550328406030) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 141304224653501) (lf 1062958374717014052) (lf 141304224653501) (lf 141304224653501)) (lf 107215269396544)) (node (node (lf 131404458746027) (lf 1044933530847346724) (lf 131404458746027) (lf 131404458746027)) (node (lf 139652943790294) (lf 7969687075554907602964) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211529) (lf 127558113624112) (lf 3211529) (lf 3211529)) (lf 6641602569237720039448)))) (node (node (node (node (lf 1597575) (lf 1026904284635856920) (lf 1597575) (lf 1597575)) (node (lf 434227) (lf 120958896988220) (lf 434227) (lf 434227)) (node (lf 130307497681061) (lf 8781388850795878055956) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195163) (lf 8781623059966734303292) (lf 3195163) (lf 3195163))) (node (node (lf 7822230218758660702340) (lf 1035913683719208988) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548349) (lf 93461307195400) (lf 1548349) (lf 1548349)) (node (lf 62129856897071) (lf 1044919782925008922) (lf 62129856897071) (lf 62129856897071)) (lf 3441009)) (node (node (lf 122056462254230) (lf 7822284272944942678060) (lf 122056462254230) (lf 122056462254230)) (node (lf 141300197728441) (lf 130856648556552) (lf 141300197728441) (lf 141300197728441)) (node (lf 2039929) (lf 1153024867290284064) (lf 2039929) (lf 2039929)) (lf 878304193193394216)) (node (node (lf 57727649128457) (lf 15839158280) (lf 57727649128457) (lf 57727649128457)) (node (lf 48934106603545) (lf 999892582073188366) (lf 48934106603545) (lf 48934106603545)) (node (lf 140203773386943) (lf 1044928579018031146) (lf 140203773386943) (lf 140203773386943)) (lf 126456924258400))) (node (node (node (lf 4764852231) (lf 9371657643955939688476) (lf 4764852231) (lf 4764852231)) (node (lf 6936804533563976614036) (lf 129757271015475) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 131407143297191) (lf 7969840197942238478356) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195179) (lf 1071977670881689670) (lf 3195179) (lf 3195179))) (node (node (lf 18143619751945) (lf 774706004842872862) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723570745373) (lf 120957285203976) (lf 68723570745373) (lf 68723570745373)) (node (lf 13577380161132323209264) (lf 1062968269650722842) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3416479)) (node (node (lf 10625756967207516225560) (lf 9297996781644673400884) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1777863) (lf 81367081844750) (lf 1777863) (lf 1777863)) (node (lf 8389615675) (lf 130856648556576) (lf 8389615675) (lf 8389615675)) (lf 1026927928967725100)) (node (node (lf 102815948431523) (lf 15839158286) (lf 102815948431523) (lf 102815948431523)) (node (lf 16711884953) (lf 999902477677985806) (lf 16711884953) (lf 16711884953)) (node (lf 70927023611969) (lf 8560289142783976652842) (lf 70927023611969) (lf 70927023611969)) (lf 1135043458626453624))) (node (node (node (lf 148436083138566) (lf 783712103512260636) (lf 148436083138566) (lf 148436083138566)) (node (lf 1564823) (lf 122052099031048) (lf 1564823) (lf 1564823)) (node (lf 66528037642281) (lf 1071977667526246420) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195205) (lf 129757943136360) (lf 3195205) (lf 3195205))) (node (node (lf 1270046982634954770) (lf 837761897184313384) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 139101174472861) (lf 108856349163528) (lf 139101174472861) (lf 139101174472861)) (node (lf 1859795) (lf 891802890870751264) (lf 1859795) (lf 1859795)) (lf 963877532842246168)) (node (node (lf 88255274414894044227608610) (lf 9298276011418640646208) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1744981) (lf 999883785980035086) (lf 1744981) (lf 1744981)) (node (lf 1711438235534573628) (lf 972867685371478052) (lf 1711438235534573628) (lf 1711438235534573628)) (lf 1144021519816441908)) (node (node (lf 15906218155) (lf 118759269007392) (lf 15906218155) (lf 15906218155)) (node (lf 121510666338460) (lf 130856648556558) (lf 121510666338460) (lf 121510666338460)) (node (lf 141304291885304) (lf 1153024867290284080) (lf 141304291885304) (lf 141304291885304)) (lf 8412426949922274918424))) (node (node (node (lf 83417800140907063963435012) (lf 864776897878818844) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526425) (lf 1071938082556772360) (lf 12953526425) (lf 12953526425)) (node (lf 16846282987) (lf 1071941381091754010) (lf 16846282987) (lf 16846282987)) (lf 3277151)) (node (node (lf 14832345243) (lf 1035920280788975656) (lf 14832345243) (lf 14832345243)) (node (lf 12953575599) (lf 972886377069330440) (lf 12953575599) (lf 12953575599)) (node (lf 16712114357) (lf 103358119936032) (lf 16712114357) (lf 16712114357)) (lf 963877533110681628)) (node (node (lf 8412526037914533249156) (lf 1144052852273938544) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1098999269854716052) (lf 765702099425329166) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 139104664395965) (lf 8560262117887677497380) (lf 139104664395965) (lf 139104664395965)) (lf 1135014321366990912)) (node (node (lf 130854635823274) (lf 1153057305299779620) (lf 130854635823274) (lf 130854635823274)) (node (lf 1144036915530088606) (lf 765693303332274196) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326217) (lf 1044957166320730160) (lf 3326217) (lf 3326217)) (lf 7084333434206809341976))))) (node (node (node (node (node (lf 155653) (lf 810731502253277208) (lf 155653) (lf 155653)) (node (lf 62125695688745) (lf 108863664209968) (lf 62125695688745) (lf 62125695688745)) (node (lf 12987084341976450662432) (lf 120956211429396) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3293455) (lf 1071984262045827120) (lf 3293455) (lf 3293455))) (node (node (lf 83418980840616371656237060) (lf 9371900838335818137628) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 84665616777224) (lf 1531963) (lf 1531963)) (node (lf 139104127639781) (lf 8781388854094412939290) (lf 139104127639781) (lf 139104127639781)) (lf 3490145)) (node (node (lf 14832607389) (lf 7084333445201925619756) (lf 14832607389) (lf 14832607389)) (node (lf 17114325179) (lf 1071965570347876360) (lf 17114325179) (lf 17114325179)) (node (lf 16443547829) (lf 127550328537120) (lf 16443547829) (lf 16443547829)) (lf 1116999920441557020)) (node (node (lf 11745435815) (lf 12012748808) (lf 11745435815) (lf 11745435815)) (node (lf 119311441748167) (lf 120957285203982) (lf 119311441748167) (lf 119311441748167)) (node (lf 9335178535360133824700) (lf 129757137371172) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 116561319690324))) (node (node (node (lf 1409359877) (lf 6420178592157042720796) (lf 1409359877) (lf 1409359877)) (node (lf 1466515) (lf 1112519962461585468) (lf 1466515) (lf 1466515)) (node (lf 1062977070778040484) (lf 8781415872393642328084) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178785) (lf 1153042463503417404) (lf 3178785) (lf 3178785))) (node (node (lf 5838725143) (lf 9372062967922403770396) (lf 5838725143) (lf 5838725143)) (node (lf 33539064504365) (lf 14764212232) (lf 33539064504365) (lf 33539064504365)) (node (lf 140203773485231) (lf 8191201130125690634266) (lf 140203773485231) (lf 140203773485231)) (lf 3424627)) (node (node (lf 53328528793629) (lf 9298023798844391161900) (lf 53328528793629) (lf 53328528793629)) (node (lf 140750441906360) (lf 1153043558988234760) (lf 140750441906360) (lf 140750441906360)) (node (lf 113643491687329514818043960) (lf 129755660206112) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 1026927928699289640)) (node (node (lf 127555698237606) (lf 16576151566) (lf 127555698237606) (lf 127555698237606)) (node (lf 53332287332377) (lf 103358119936014) (lf 53332287332377) (lf 53332287332377)) (node (lf 9408965512754617893054) (lf 1062958375119667242) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 1035953271707844708))) (node (node (node (lf 9740061028098481635332) (lf 7895963154052764991516) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 417831) (lf 1153057310265835630) (lf 417831) (lf 417831)) (node (lf 9076870067985174806694) (lf 8560181044298291658772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244337) (lf 129757137797208) (lf 3244337) (lf 3244337))) (node (node (lf 119307280507029) (lf 864777997390446622) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115557187741) (lf 1153011673150554120) (lf 106115557187741) (lf 106115557187741)) (node (lf 1007699) (lf 1071977667928899610) (lf 1007699) (lf 1007699)) (lf 3441023)) (node (node (lf 15235063971) (lf 9298023806540972556346) (lf 15235063971) (lf 15235063971)) (node (lf 1794243) (lf 999880487445102606) (lf 1794243) (lf 1794243)) (node (lf 16980598971) (lf 129757942186016) (lf 16980598971) (lf 16980598971)) (lf 878307492130979886)) (node (node (lf 1053944578930204834) (lf 806234503185203220) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14832853147) (lf 120959567183886) (lf 14832853147) (lf 14832853147)) (node (lf 70926889525313) (lf 9445777894319919530026) (lf 70926889525313) (lf 70926889525313)) (lf 6420169582758764707864))) (node (node (node (lf 1812111379) (lf 810733701276532764) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361316282518) (lf 693635708220506120) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15638257833) (lf 1071986463619268628) (lf 15638257833) (lf 15638257833)) (node (lf 3211591) (lf 1062977070307278942) (lf 3211591) (lf 3211591))) (node (node (lf 981886983952629915) (lf 9150449844055423057960) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9298023808194401697964) (lf 15838085128) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8389599349) (lf 129753378226208) (lf 8389599349) (lf 8389599349)) (lf 1116999920173121560)) (node (node (lf 99517413499043) (lf 1117009263874277460) (lf 99517413499043) (lf 99517413499043)) (node (lf 121510599237843) (lf 93461307195406) (lf 121510599237843) (lf 121510599237843)) (node (lf 139105067180253) (lf 1071946878650023972) (lf 139105067180253) (lf 139105067180253)) (lf 1035935129162006586)) (node (node (lf 1062952877763674276) (lf 130853897093152) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 69825498701911) (lf 1153043558988234766) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162371) (lf 120960775290928) (lf 3162371) (lf 3162371)) (lf 7822176175558769311768)))) (node (node (node (node (lf 286739) (lf 864774698855563288) (lf 286739) (lf 286739)) (node (lf 62126769446957) (lf 122057803939888) (lf 62126769446957) (lf 62126769446957)) (node (lf 15772475619) (lf 1071938082556870676) (lf 15772475619) (lf 15772475619)) (node (lf 3227925) (lf 1153052355081388080) (lf 3227925) (lf 3227925))) (node (node (lf 117108525703317) (lf 9371909845535072895004) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911211163) (lf 120956614033416) (lf 105015911211163) (lf 105015911211163)) (node (lf 138554371817700) (lf 1062942980882907162) (lf 138554371817700) (lf 138554371817700)) (lf 3309929)) (node (node (lf 52229017165851) (lf 7084360466799689891884) (lf 52229017165851) (lf 52229017165851)) (node (lf 1581121) (lf 1044953867785797640) (lf 1581121) (lf 1581121)) (node (lf 1040503) (lf 891816085010481184) (lf 1040503) (lf 1040503)) (lf 963877533244899358)) (node (node (lf 11745419399) (lf 135802302988296) (lf 11745419399) (lf 11745419399)) (node (lf 9076798002144061571270) (lf 1071946878649925646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186634747966) (lf 8781650068370359042084) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 1026938375871692886))) (node (node (node (lf 172037) (lf 7822131141761518780444) (lf 172037) (lf 172037)) (node (lf 93091568025198314593337364) (lf 999917876545306712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1892455) (lf 972858889278455828) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 1153051259596439612) (lf 3195173) (lf 3195173))) (node (node (lf 14429659287) (lf 6862945487022662680606) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 130849265942536) (lf 68723570860061) (lf 68723570860061)) (node (lf 139654017663150) (lf 990900780007997466) (lf 139654017663150) (lf 139654017663150)) (lf 3424633)) (node (node (lf 35736342732825) (lf 7084387489496965791790) (lf 35736342732825) (lf 35736342732825)) (node (lf 178127595274244) (lf 130857722298376) (lf 178127595274244) (lf 178127595274244)) (node (lf 141303956185305) (lf 999917870841004064) (lf 141303956185305) (lf 141303956185305)) (lf 1135014319756378152)) (node (node (lf 10994520702001000833058) (lf 12012879886) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14564384981) (lf 122052099309582) (lf 14564384981) (lf 14564384981)) (node (lf 70927023841377) (lf 8560262121186212380714) (lf 70927023841377) (lf 70927023841377)) (lf 126456924340326))) (node (node (node (lf 1188972293469052934) (lf 756690506821730332) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1515687) (lf 90162369511432) (lf 1515687) (lf 1515687)) (node (lf 57731273498665) (lf 8560262109091584475156) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178813) (lf 8781650096957661364312) (lf 3178813) (lf 3178813))) (node (node (lf 118759605084310) (lf 7084324435803647606824) (lf 118759605084310) (lf 118759605084310)) (node (lf 139100906021037) (lf 972870983906312200) (lf 139100906021037) (lf 139100906021037)) (node (lf 2007267) (lf 8781650062872800903194) (lf 2007267) (lf 2007267)) (lf 878287699444989976)) (node (node (lf 1351717) (lf 963875880890449984) (lf 1351717) (lf 1351717)) (node (lf 5839167571) (lf 84664543035406) (lf 5839167571) (lf 5839167571)) (node (lf 16846250171) (lf 140753327095840) (lf 16846250171) (lf 16846250171)) (lf 954870335466537012)) (node (node (lf 33538124898341) (lf 972875935735545876) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698569883) (lf 999917870841004046) (lf 14698569883) (lf 14698569883)) (node (lf 70926620958785) (lf 891816085010481200) (lf 70926620958785) (lf 70926620958785)) (lf 7822122132363240767512))) (node (node (node (lf 14161240211) (lf 8412553052910864777244) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 81367081844744) (lf 8120639529) (lf 8120639529)) (node (lf 16712016041) (lf 84665616826394) (lf 16712016041) (lf 16712016041)) (node (lf 3391829) (lf 1071986469256413288) (lf 3391829) (lf 3391829))) (node (node (lf 18143888236565) (lf 963862685677174824) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592315) (lf 972880879511109640) (lf 4362592315) (lf 4362592315)) (node (lf 8389566565) (lf 972870983906312224) (lf 8389566565) (lf 8389566565)) (lf 878294296783290396)) (node (node (lf 125906229469349) (lf 1144050653250650208) (lf 125906229469349) (lf 125906229469349)) (node (lf 121510599237781) (lf 118753161641998) (lf 121510599237781) (lf 121510599237781)) (node (lf 141304224719069) (lf 8560136017098110894116) (lf 141304224719069) (lf 141304224719069)) (lf 1144021520219095098)) (node (node (lf 61026184060943) (lf 98417296932900) (lf 61026184060943) (lf 61026184060943)) (node (lf 1576329145255452702) (lf 130857722298382) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 3514795) (lf 1071975465952673840) (lf 3514795) (lf 3514795)) (lf 756688307798474776)))) (node (node (node (node (lf 1335429) (lf 9150539907251877609496) (lf 1335429) (lf 1335429)) (node (lf 11216124835161333678124) (lf 130853897093168) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7047258149) (lf 990882087907393556) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 8191327249606954909756) (lf 3408153) (lf 3408153))) (node (node (lf 6641530511650192507012) (lf 1026906484464451612) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227824150620029082) (lf 1071941381091704840) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138554371768492) (lf 972862187813339162) (lf 138554371768492) (lf 138554371768492)) (lf 3309935)) (node (node (lf 52231030431771) (lf 9371756731943835041836) (lf 52231030431771) (lf 52231030431771)) (node (lf 70922862469153) (lf 122060555403272) (lf 70922862469153) (lf 70922862469153)) (node (lf 2089207) (lf 1044938474622779424) (lf 2089207) (lf 2089207)) (lf 1144021518340046878)) (node (node (lf 26940786647049) (lf 16577691656) (lf 26940786647049) (lf 26940786647049)) (node (lf 1777753) (lf 891806189405683726) (lf 1777753) (lf 1777753)) (node (lf 141304358985951) (lf 846770192460939306) (lf 141304358985951) (lf 141304358985951)) (lf 1135024766928781398))) (node (node (node (lf 11074183301) (lf 711654510547943452) (lf 11074183301) (lf 11074183301)) (node (lf 134702859460773) (lf 135805257089128) (lf 134702859460773) (lf 134702859460773)) (node (lf 131407277777095) (lf 129752304582676) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424553) (lf 999920076843630662) (lf 3424553) (lf 3424553))) (node (node (lf 14429708439) (lf 756691606333358110) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311917) (lf 846766893925957640) (lf 68723839311917) (lf 68723839311917)) (node (lf 70926084202545) (lf 990910675612794906) (lf 70926084202545) (lf 70926084202545)) (lf 3187075)) (node (node (lf 10625612834976808796184) (lf 864786793483468846) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 15503909063) (lf 81366008102926) (lf 15503909063) (lf 15503909063)) (node (lf 9187586568371679461560) (lf 122060555403296) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 878304193461829676)) (node (node (lf 1342104577880973346) (lf 16577691662) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 136903762043033) (lf 140746078683150) (lf 136903762043033) (lf 136903762043033)) (node (lf 70927023808577) (lf 1044956071238369322) (lf 70927023808577) (lf 70927023808577)) (lf 136352529055856))) (node (node (node (lf 1417373) (lf 6641611578635998052380) (lf 1417373) (lf 1417373)) (node (lf 1466535) (lf 108856348885000) (lf 1466535) (lf 1466535)) (node (lf 66528037642341) (lf 999920073488187412) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522881) (lf 1044957174105440350) (lf 3522881) (lf 3522881))) (node (node (lf 10404224882845128286226) (lf 8412526037910170271784) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139101174472885) (lf 1071950177184858120) (lf 139101174472885) (lf 139101174472885)) (node (lf 2023635) (lf 1071986464021921818) (lf 2023635) (lf 2023635)) (lf 878304192119652376)) (node (node (lf 55528894308389) (lf 1144019866924875840) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698602707) (lf 846761396367736846) (lf 14698602707) (lf 14698602707)) (node (lf 1711438235534573684) (lf 8560054952304818077732) (lf 1711438235534573684) (lf 1711438235534573684)) (lf 107214464221236)) (node (node (lf 130303739125925) (lf 98416625844250) (lf 130303739125925) (lf 130303739125925)) (node (lf 139103053766813) (lf 122060555403278) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304359002305) (lf 1044938474622779440) (lf 141304359002305) (lf 141304359002305)) (lf 6198817661073102192664))) (node (node (node (lf 46731190542357) (lf 9371783744745506291740) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 999880487445102600) (lf 12416622745) (lf 12416622745)) (node (lf 16846266603) (lf 120956614082586) (lf 16846266603) (lf 16846266603)) (lf 3277145)) (node (node (lf 10537361557) (lf 8486529186987256873000) (lf 10537361557) (lf 10537361557)) (node (lf 8523341871) (lf 129754989035528) (lf 8523341871) (lf 8523341871)) (node (lf 16980582645) (lf 129753780928544) (lf 16980582645) (lf 16980582645)) (lf 878304192388087836)) (node (node (lf 6641602578041397330052) (lf 1117019159479058534) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 990910679573217428) (lf 15837954062) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141304224522429) (lf 8781541981979301953572) (lf 141304224522429) (lf 141304224522429)) (lf 1035935129564659776)) (node (node (lf 104465350082726) (lf 1112516662316040228) (lf 104465350082726) (lf 104465350082726)) (node (lf 122610177982622) (lf 990876590349172756) (lf 122610177982622) (lf 122610177982622)) (node (lf 3227913) (lf 15839494192) (lf 3227913) (lf 3227913)) (lf 7084324427007554584600)))) (node (node (node (node (lf 1335443) (lf 83570400690200) (lf 1335443) (lf 1335443)) (node (lf 483379) (lf 999902483382517820) (lf 483379) (lf 483379)) (node (lf 134706081112293) (lf 9445471637450629873684) (lf 134706081112293) (lf 134706081112293)) (node (lf 3244315) (lf 999920076172542012) (lf 3244315) (lf 3244315))) (node (node (lf 7822230220957683957892) (lf 9150620974244193681436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738222026805) (lf 3221487624) (lf 35738222026805) (lf 35738222026805)) (node (lf 69826572574767) (lf 129752707235866) (lf 69826572574767) (lf 69826572574767)) (lf 3457393)) (node (node (lf 122058542669978) (lf 7896071249239915102252) (lf 122058542669978) (lf 122058542669978)) (node (lf 106115624304824) (lf 140752253353992) (lf 106115624304824) (lf 106115624304824)) (node (lf 70926621024345) (lf 972886377069330464) (lf 70926621024345) (lf 70926621024345)) (lf 878307491728326696)) (node (node (lf 89464347826477860678582308) (lf 16577822728) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 66526963769431) (lf 1044928579017981966) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445881521099734106334) (lf 129753780977706) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 13087146080))) (node (node (node (lf 13355901063) (lf 6420223628153316507676) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759972) (lf 129757271711838) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076870068535266394310) (lf 8191201126827155750932) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244331) (lf 1071986466974711878) (lf 3244331) (lf 3244331))) (node (node (lf 48930482233365) (lf 7084333437505344225310) (lf 48930482233365) (lf 48930482233365)) (node (lf 95507501207548606221221916) (lf 999889283538255880) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1657395039200673840) (lf 8781623041275036631066) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 3441021)) (node (node (lf 1335331) (lf 7822284277342989189172) (lf 1335331) (lf 1335331)) (node (lf 1908935) (lf 846758097832804366) (lf 1908935) (lf 1908935)) (node (lf 8523833403) (lf 140752253354016) (lf 8523833403) (lf 8523833403)) (lf 107213927350316)) (node (node (lf 129205167038635) (lf 16577822734) (lf 129205167038635) (lf 129205167038635)) (node (lf 1117012018962530456) (lf 1044938474622779406) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 70926889590897) (lf 1062971569259397162) (lf 70926889590897) (lf 70926889590897)) (lf 1144050657881211000))) (node (node (node (lf 148437156880390) (lf 783712104586002460) (lf 148437156880390) (lf 148437156880390)) (node (lf 2023615) (lf 127550328258568) (lf 2023615) (lf 2023615)) (node (lf 13282160193960349040680) (lf 1153042460819062804) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227973) (lf 1071984269427851368) (lf 3227973) (lf 3227973))) (node (node (lf 1270046982769172498) (lf 7822284270745919422504) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 103915996946589) (lf 118753161773064) (lf 103915996946589) (lf 103915996946589)) (node (lf 1859763) (lf 972867685371379744) (lf 1859763) (lf 1859763)) (lf 107212585041944)) (node (node (lf 88255274378863047984037892) (lf 9372062987713613070400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7852466261) (lf 1044919782924828686) (lf 7852466261) (lf 7852466261)) (node (lf 1711438235534524476) (lf 120957285302308) (lf 1711438235534524476) (lf 1711438235534524476)) (lf 878307492936286266)) (node (node (lf 12684992677) (lf 135804182265888) (lf 12684992677) (lf 12684992677)) (node (lf 138553297944732) (lf 140752253353998) (lf 138553297944732) (lf 138553297944732)) (node (lf 1157564759124410560) (lf 120959567183920) (lf 1157564759124410560) (lf 1157564759124410560)) (lf 711652311524687896))) (node (node (node (lf 83418980732527781374738436) (lf 954848889352650780) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711688377) (lf 1153002877057400840) (lf 16711688377) (lf 16711688377)) (node (lf 16040943787) (lf 1153006175592382490) (lf 16040943787) (lf 16040943787)) (lf 3318163)) (node (node (lf 121508719730843) (lf 9150620980841263448104) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575583) (lf 120959567183880) (lf 12953575583) (lf 12953575583)) (node (lf 16980549861) (lf 108856349163552) (lf 16980549861) (lf 16980549861)) (lf 107212853477404)) (node (node (lf 8412526040113556504708) (lf 9372081032898448162936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1761367) (lf 90163174998030) (lf 1761367) (lf 1761367)) (node (lf 139104127525053) (lf 1062968270321811492) (lf 139104127525053) (lf 139104127525053)) (lf 1144021520621748288)) (node (node (lf 130854635823270) (lf 98417699586090) (lf 130854635823270) (lf 130854635823270)) (node (lf 53332690018337) (lf 81367081943060) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162383) (lf 129757271015472) (lf 3162383) (lf 3162383)) (lf 7822203197156533583896))))) (node (node (node (node (node (lf 286725) (lf 7084387477402337886232) (lf 286725) (lf 286725)) (node (lf 62126769446959) (lf 118759269007408) (lf 62126769446959) (lf 62126769446959)) (node (lf 12987084341976450662432) (lf 999880487445200916) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326223) (lf 1153049056546455600) (lf 3326223) (lf 3326223))) (node (node (lf 99516071190675) (lf 963856088607408156) (lf 99516071190675) (lf 99516071190675)) (node (lf 33539064422427) (lf 846761396367736840) (lf 33539064422427) (lf 33539064422427)) (node (lf 130307900350637) (lf 765696602269892634) (lf 130307900350637) (lf 130307900350637)) (lf 3514795)) (node (node (lf 990895282651873428) (lf 7822203208151649861676) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819226783) (lf 1153030364848504840) (lf 12819226783) (lf 12819226783)) (node (lf 16443416757) (lf 15838085152) (lf 16443416757) (lf 16443416757)) (lf 1135014318951071772)) (node (node (lf 15503532199) (lf 16576151560) (lf 15503532199) (lf 15503532199)) (node (lf 119311441748119) (lf 999889283538255886) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872510601273245884) (lf 1071977668599988260) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 1117009268907638868))) (node (node (node (lf 2483101701) (lf 6641539521041959993372) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 1153057307581481030) (lf 1482805) (lf 1482805)) (node (lf 1099005867797004452) (lf 9445498659048394145812) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3211553) (lf 1062971570467356732) (lf 3211553) (lf 3211553))) (node (node (lf 10268893331) (lf 9372080982320913285148) (lf 10268893331) (lf 10268893331)) (node (lf 33539064504349) (lf 122052099178504) (lf 33539064504349) (lf 33539064504349)) (node (lf 140203773452463) (lf 1062952876487704602) (lf 140203773452463) (lf 140203773452463)) (lf 3252619)) (node (node (lf 35736342749209) (lf 9371810775139363586092) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630403) (lf 129757942185992) (lf 1630403) (lf 1630403)) (node (lf 113643749955258445145505848) (lf 1071965570347876384) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1035935127954047016)) (node (node (lf 127555698237604) (lf 135800692178958) (lf 127555698237604) (lf 127555698237604)) (node (lf 66526426865689) (lf 108856349163534) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105473) (lf 8781541985277836836906) (lf 2105473) (lf 2105473)) (lf 125357412712548))) (node (node (node (lf 1188963496369373188) (lf 756690505747988508) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 93696104730989123072213014) (lf 81365202747400) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1908841) (lf 1062958373643272212) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 1071977672089649240) (lf 3309873) (lf 3309873))) (node (node (lf 119309428007061) (lf 6420241649148895789096) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916399665325) (lf 93461709930504) (lf 103916399665325) (lf 103916399665325)) (node (lf 111830139851395718072385586) (lf 1153042461221715994) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3473791)) (node (node (lf 11476983971) (lf 954868680561950784) (lf 11476983971) (lf 11476983971)) (node (lf 1925315) (lf 1044916484389896206) (lf 1925315) (lf 1925315)) (node (lf 17114816747) (lf 1071984262045827104) (lf 17114816747) (lf 17114816747)) (lf 954870335063883822)) (node (node (lf 1417261) (lf 1112479277846396948) (lf 1417261) (lf 1417261)) (node (lf 14967070931) (lf 1044943972181000206) (lf 14967070931) (lf 14967070931)) (node (lf 70926889394241) (lf 1071986465095663658) (lf 70926889394241) (lf 70926889394241)) (lf 6641530511643681980440))) (node (node (node (lf 10403094675) (lf 7084387479601361141788) (lf 10403094675) (lf 10403094675)) (node (lf 3825639449) (lf 81366008102920) (lf 3825639449) (lf 3825639449)) (node (lf 16712016101) (lf 9445804903823055896596) (lf 16712016101) (lf 16712016101)) (node (lf 3227975) (lf 9445777922907221852254) (lf 3227975) (lf 3227975))) (node (node (lf 981886983818403986) (lf 7896161319033439420456) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9298023808194401632412) (lf 130849266073608) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121131109) (lf 1071946878649925664) (lf 8121131109) (lf 8121131109)) (lf 1135014318682636312)) (node (node (lf 125906229436579) (lf 1117010363385905238) (lf 125906229436579) (lf 125906229436579)) (node (lf 119311307530389) (lf 3221487630) (lf 119311307530389) (lf 119311307530389)) (node (lf 139105067180221) (lf 1153011673150652452) (lf 139105067180221) (lf 139105067180221)) (lf 107214866874426)) (node (node (lf 1433647) (lf 135805658841120) (lf 1433647) (lf 1433647)) (node (lf 53332690001951) (lf 129757942185998) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195139) (lf 999917870841004080) (lf 3195139) (lf 3195139)) (lf 756688306724732952)))) (node (node (node (node (lf 1161947396767268868) (lf 7896161310237346398232) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 62126769446953) (lf 135804584968240) (lf 62126769446953) (lf 62126769446953)) (node (lf 15504007331) (lf 1153002877057499156) (lf 15504007331) (lf 15504007331)) (node (lf 3277077) (lf 8191246184813662093372) (lf 3277077) (lf 3277077))) (node (node (lf 99516071190661) (lf 85769423945756) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001260044443) (lf 999883785980035080) (lf 138001260044443) (lf 138001260044443)) (node (lf 130307833233580) (lf 8781415875692177211418) (lf 130307833233580) (lf 130307833233580)) (lf 3211631)) (node (node (lf 52229017165839) (lf 810742497369554988) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221944865) (lf 129756868313096) (lf 35738221944865) (lf 35738221944865)) (node (lf 974951) (lf 972880879511109664) (lf 974951) (lf 974951)) (lf 107212987695134)) (node (node (lf 15503581351) (lf 118759269007368) (lf 15503581351) (lf 15503581351)) (node (lf 9076798002144061571222) (lf 1153011673150554126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138711704186634616894) (lf 1062977066414964772) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1035945575126450262))) (node (node (node (lf 303109) (lf 7895918118056491204636) (lf 303109) (lf 303109)) (node (lf 93091568007182266614972436) (lf 1112511168247480408) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 61029942616135) (lf 120956211560468) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227941) (lf 9445804925813288452156) (lf 3227941) (lf 3227941))) (node (node (lf 10671546515) (lf 7084306415907579953182) (lf 10671546515) (lf 10671546515)) (node (lf 35738221977645) (lf 140746078552072) (lf 35738221977645) (lf 35738221977645)) (node (lf 139654017630382) (lf 8191246166121964421146) (lf 139654017630382) (lf 139654017630382)) (lf 3449251)) (node (node (lf 53328528777241) (lf 7822284274044454305838) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630279) (lf 140753327095816) (lf 1630279) (lf 1630279)) (node (lf 9445854497302812360920) (lf 1044953867785797664) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1144021519011135528)) (node (node (lf 1342097980676988962) (lf 16576282638) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 119311441764505) (lf 127550328537102) (lf 119311441764505) (lf 119311441764505)) (node (lf 70927023841345) (lf 1062968270724464682) (lf 70927023841345) (lf 70927023841345)) (lf 1117019164512288870))) (node (node (node (lf 1188972293469052932) (lf 9150341751067296202780) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1515671) (lf 93461307047944) (lf 1515671) (lf 1515671)) (node (lf 66528037642343) (lf 1062968269248069652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195197) (lf 1062977069904625752) (lf 3195197) (lf 3195197))) (node (node (lf 118759605084308) (lf 8412490009113151242280) (lf 118759605084308) (lf 118759605084308)) (node (lf 139100906021021) (lf 120957687906312) (lf 139100906021021) (lf 139100906021021)) (node (lf 2007251) (lf 9445732849527552720922) (lf 2007251) (lf 2007251)) (lf 878294296514854936)) (node (node (lf 55528894275619) (lf 105560633245760) (lf 55528894275619) (lf 55528894275619)) (node (lf 14430150867) (lf 738675003700232206) (lf 14430150867) (lf 14430150867)) (node (lf 16846119099) (lf 1153052355081388064) (lf 16846119099) (lf 16846119099)) (lf 107214464090164)) (node (node (lf 33538393350181) (lf 120958292754452) (lf 33538393350181) (lf 33538393350181)) (node (lf 16846119067) (lf 1044953867785797646) (lf 16846119067) (lf 16846119067)) (node (lf 70926084087873) (lf 972880879511109680) (lf 70926084087873) (lf 70926084087873)) (lf 7895909108658213191704))) (node (node (node (lf 7748434236364146507923) (lf 837755300114546716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 846758097832804360) (lf 8120639513) (lf 8120639513)) (node (lf 1117020816129425576) (lf 846761396367786010) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359063) (lf 1153051262549229672) (lf 3359063) (lf 3359063))) (node (node (lf 33537319477275) (lf 9150548923247225389096) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362592287) (lf 120958896013320) (lf 4362592287) (lf 4362592287)) (node (lf 8389566549) (lf 120957687906336) (lf 8389566549) (lf 8389566549)) (lf 878296495806578716)) (node (node (lf 125905424130181) (lf 1035953266137808996) (lf 125905424130181) (lf 125905424130181)) (node (lf 134704738771093) (lf 14764212238) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304224719037) (lf 8781496945983028166692) (lf 141304224719037) (lf 141304224719037)) (lf 954870336271843392)) (node (node (lf 61026049810447) (lf 846775147242684452) (lf 61026049810447) (lf 61026049810447)) (node (lf 140202699612375) (lf 140753327095822) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 1153040260453302320) (lf 3547567) (lf 3547567)) (lf 9371702677753190219800)))) (node (node (node (node (lf 1597573) (lf 963853889584152600) (lf 1597573) (lf 1597573)) (node (lf 11216124835161333678120) (lf 140749501890608) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 13134604255219359170596) (lf 8560027921910960783380) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3490073) (lf 8560262131081817030716) (lf 3490073) (lf 3490073))) (node (node (lf 7822122132367603810436) (lf 9150611967044938924060) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224218816401005428890) (lf 1153006175592333320) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1957999) (lf 120956614213658) (lf 1957999) (lf 1957999)) (lf 3342703)) (node (node (lf 122608365592731) (lf 7084387488397454164012) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788228421268288241712) (lf 127558113624072) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2023655) (lf 129754989035552) (lf 2023655) (lf 2023655)) (lf 878296496611885096)) (node (node (lf 57727649128485) (lf 127555362160648) (lf 57727649128485) (lf 57727649128485)) (node (lf 53332287348821) (lf 972870983906312206) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304358887647) (lf 972870983906361386) (lf 141304358887647) (lf 141304358887647)) (lf 1144031966183538774))) (node (node (node (lf 1006706695) (lf 9150296715071022415900) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460757) (lf 15839494195) (lf 134702859460757) (lf 134702859460757)) (node (lf 131407143526599) (lf 1071938082557001748) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457321) (lf 1044956073117417542) (lf 3457321) (lf 3457321))) (node (node (lf 14429642887) (lf 6420241643651337650206) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810925) (lf 891802890870751240) (lf 68723570810925) (lf 68723570810925)) (node (lf 70926084153393) (lf 8191327230915257237530) (lf 70926084153393) (lf 70926084153393)) (lf 3219847)) (node (node (lf 10625756950164884652056) (lf 7084387492795500675124) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15503777927) (lf 738671705165299726) (lf 15503777927) (lf 15503777927)) (node (lf 2056315) (lf 127558113624096) (lf 2056315) (lf 2056315)) (lf 878307491996762156)) (node (node (lf 96218878664867) (lf 127555362160654) (lf 96218878664867) (lf 96218878664867)) (node (lf 16711885013) (lf 972880879511109646) (lf 16711885013) (lf 16711885013)) (node (lf 70927023743073) (lf 129757137420330) (lf 70927023743073) (lf 70927023743073)) (lf 138551552344176))) (node (node (node (lf 11544002692) (lf 7084333436405832597532) (lf 11544002692) (lf 11544002692)) (node (lf 1466519) (lf 118753161494536) (lf 1466519) (lf 1466519)) (node (lf 62129454227497) (lf 1044956069761974292) (lf 62129454227497) (lf 62129454227497)) (node (lf 3547567) (lf 129757272047710) (lf 3547567) (lf 3547567))) (node (node (lf 1270031589472165906) (lf 7084387486198430908456) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 106115557073053) (lf 1153014971685486600) (lf 106115557073053) (lf 106115557073053)) (node (lf 2056419) (lf 9445804907121590779930) (lf 2056419) (lf 2056419)) (lf 878307490654584856)) (node (node (lf 55528894341157) (lf 1116998268758130752) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430134419) (lf 972862187813158926) (lf 14430134419) (lf 14430134419)) (node (lf 14020102025499227619388) (lf 9445498667844487168036) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 1116999922052169780)) (node (node (lf 12684992683) (lf 135800021188634) (lf 12684992683) (lf 12684992683)) (node (lf 139103053717661) (lf 127558113624078) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358969537) (lf 129754989035568) (lf 141304358969537) (lf 141304358969537)) (lf 7084261376612771282968))) (node (node (node (lf 46732801155093) (lf 7822284264148849655836) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 1044916484389896200) (lf 16711622837) (lf 16711622837)) (node (lf 15906726059) (lf 1044919782924877850) (lf 15906726059) (lf 15906726059)) (lf 3162463)) (node (node (lf 121506572230805) (lf 1026913081534218280) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341855) (lf 1071960072789655560) (lf 8523341855) (lf 8523341855)) (node (lf 16712114405) (lf 1071950177184858144) (lf 16712114405) (lf 16712114405)) (lf 878307490923020316)) (node (node (lf 8412526040113757855906) (lf 1135043453861691504) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1098997070630109332) (lf 130849265942542) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104664527069) (lf 990910676283883556) (lf 139104664527069) (lf 139104664527069)) (lf 107215269527616)) (node (node (lf 1071961176664260774) (lf 129754385907748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 139652943790238) (lf 1062934184387100692) (lf 139652943790238) (lf 139652943790238)) (node (lf 3260681) (lf 130856648556592) (lf 3260681) (lf 3260681)) (lf 7822194189957278826520)))) (node (node (node (node (lf 1597587) (lf 1116976278525444120) (lf 1597587) (lf 1597587)) (node (lf 1482931) (lf 1112511166368432188) (lf 1482931) (lf 1482931)) (node (lf 130307766132901) (lf 765693303735009300) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277083) (lf 1044956072446328892) (lf 3277083) (lf 3277083))) (node (node (lf 7822230220957885309060) (lf 1116978477548830748) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026797) (lf 103358119804936) (lf 35738222026797) (lf 35738222026797)) (node (lf 1648379043718676526) (lf 1071941381091885082) (lf 1648379043718676526) (lf 1648379043718676526)) (lf 3482023)) (node (node (lf 122058542669974) (lf 864785692898099244) (lf 122058542669974) (lf 122058542669974)) (node (lf 1153027620231151800) (lf 1044957166320730120) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 113643749955258445950943320) (lf 120959567183904) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 954870334661230632)) (node (node (lf 101166412513444) (lf 135805658841096) (lf 101166412513444) (lf 101166412513444)) (node (lf 53332287348761) (lf 129753780928526) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445881521099734106302) (lf 1153014971685535786) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 136352529055840))) (node (node (node (lf 13356032135) (lf 6862945485923151052828) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 135805525540958) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076870068535266394278) (lf 9445579723841686962196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309867) (lf 1153051260267528262) (lf 3309867) (lf 3309867))) (node (node (lf 48929945329673) (lf 783713203023888414) (lf 48929945329673) (lf 48929945329673)) (node (lf 95509714830349899919622172) (lf 1044925280483049480) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1007733) (lf 999920073890840602) (lf 1007733) (lf 1007733)) (lf 3539325)) (node (node (lf 2885984291) (lf 864790090944610356) (lf 2885984291) (lf 2885984291)) (node (lf 15638143175) (lf 891794094777597966) (lf 15638143175) (lf 15638143175)) (node (lf 17114833147) (lf 1044957166320730144) (lf 17114833147) (lf 17114833147)) (lf 1135014320024813612)) (node (node (lf 837765199746654370) (lf 130853897093134) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14967087323) (lf 129754989035534) (lf 14967087323) (lf 14967087323)) (node (lf 70926889590881) (lf 8781650071668893925418) (lf 70926889590881) (lf 70926889590881)) (lf 1144052856904466556))) (node (node (node (lf 148437157003279) (lf 9150368772665060474908) (lf 148437157003279) (lf 148437157003279)) (node (lf 1368215) (lf 15837806600) (lf 1368215) (lf 1368215)) (node (lf 13282196226605860028456) (lf 1062971567783002132) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3260741) (lf 1153049062720667752) (lf 3260741) (lf 3260741))) (node (node (lf 120409073885339) (lf 7896071247040891846696) (lf 120409073885339) (lf 120409073885339)) (node (lf 139100905971885) (lf 14764343304) (lf 139100905971885) (lf 139100905971885)) (node (lf 1728691) (lf 120957285204000) (lf 1728691) (lf 1728691)) (lf 1026927927625547800)) (node (node (lf 88255274414894044026257412) (lf 9372081002112122585152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973385237) (lf 129752707055630) (lf 5973385237) (lf 5973385237)) (node (lf 141304224768237) (lf 999889283538354212) (lf 141304224768237) (lf 141304224768237)) (lf 954870335869190202)) (node (node (lf 130304812884133) (lf 14765416480) (lf 130304812884133) (lf 130304812884133)) (node (lf 1135028616763703452) (lf 1044957166320730126) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304291885248) (lf 999907975236206640) (lf 141304291885248) (lf 141304291885248)) (lf 6346436649659320827928))) (node (node (node (lf 83418980840616371656237074) (lf 8412670146501176623132) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12416524441) (lf 84664543035400) (lf 12416524441) (lf 12416524441)) (node (lf 15772442795) (lf 738675004505620506) (lf 15772442795) (lf 15772442795)) (lf 3342687)) (node (node (lf 12684861589) (lf 1116985074618597416) (lf 12684861589) (lf 12684861589)) (node (lf 17114341567) (lf 999907975236206600) (lf 17114341567) (lf 17114341567)) (node (lf 16980549845) (lf 118753161773088) (lf 16980549845) (lf 16980549845)) (lf 1026927927893983260)) (node (node (lf 8412526040113757855876) (lf 12012601352) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 52232775721031) (lf 846766893925957646) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445872513900345131196) (lf 8781623046772594769956) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 963886881576763476)) (node (node (lf 35737416622125) (lf 1071955129014272042) (lf 35737416622125) (lf 35737416622125)) (node (lf 70925010329633) (lf 846758097832902676) (lf 70925010329633) (lf 70925010329633)) (node (lf 3211535) (lf 1071978764487606320) (lf 3211535) (lf 3211535)) (lf 783709904489005080))))) (node (node (node (node (node (lf 155655) (lf 7822284261949826400280) (lf 155655) (lf 155655)) (node (lf 35737416605737) (lf 14765416496) (lf 35737416605737) (lf 35737416605737)) (node (lf 6913040483) (lf 1044916484389994516) (lf 6913040483) (lf 6913040483)) (node (lf 3178773) (lf 130857722298416) (lf 3178773) (lf 3178773))) (node (node (lf 99516339626131) (lf 8412679153700431380508) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916399583387) (lf 891797393312530440) (lf 103916399583387) (lf 103916399583387)) (node (lf 139104127639725) (lf 7969759136447480545306) (lf 139104127639725) (lf 139104127639725)) (lf 3457381)) (node (node (lf 1302559) (lf 783720900679024684) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 120960775290888) (lf 17114325167) (lf 17114325167)) (node (lf 9298276040562678857908) (lf 130849266073632) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 1144021518205829148)) (node (node (lf 11745419427) (lf 98417296834568) (lf 11745419427) (lf 11745419427)) (node (lf 122610110881991) (lf 1044925280483049486) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089087) (lf 8560289139485441769508) (lf 2089087) (lf 2089087)) (lf 1135023667417153620))) (node (node (node (lf 73733) (lf 6862900449926877265948) (lf 73733) (lf 73733)) (node (lf 33538661720085) (lf 120960776036440) (lf 33538661720085) (lf 33538661720085)) (node (lf 1099008066820260004) (lf 846758097833033748) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277089) (lf 1062977068025577532) (lf 3277089) (lf 3277089))) (node (node (lf 10671562903) (lf 6346436652957855711262) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860085) (lf 127550328406024) (lf 68723570860085) (lf 68723570860085)) (node (lf 139654017663206) (lf 8781496940485470027802) (lf 139654017663206) (lf 139654017663206)) (lf 3375481)) (node (node (lf 53328528793625) (lf 94565516967980) (lf 53328528793625) (lf 53328528793625)) (node (lf 1728707) (lf 1071984262045827080) (lf 1728707) (lf 1728707)) (node (lf 141303956283625) (lf 1153030364848504864) (lf 141303956283625) (lf 141303956283625)) (lf 107213658914856)) (node (node (lf 1400875) (lf 98417699536910) (lf 1400875) (lf 1400875)) (node (lf 66526963769369) (lf 118753161773070) (lf 66526963769369) (lf 66526963769369)) (node (lf 70927023841401) (lf 990910676686536746) (lf 70927023841401) (lf 70927023841401)) (lf 1117018065000661092))) (node (node (node (lf 1188972292462395396) (lf 8412471988117571960860) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1515699) (lf 84664140283912) (lf 1515699) (lf 1515699)) (node (lf 62129454243941) (lf 990910675210141716) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391797) (lf 1153042465382465624) (lf 3391797) (lf 3391797))) (node (node (lf 101165338640532) (lf 6641602578033813061672) (lf 101165338640532) (lf 101165338640532)) (node (lf 103916399665309) (lf 846770192460890120) (lf 103916399665309) (lf 103916399665309)) (node (lf 2023669) (lf 8560289133987883630618) (lf 2023669) (lf 2023669)) (lf 3506559)) (node (node (lf 15235113123) (lf 954868681635692608) (lf 15235113123) (lf 15235113123)) (node (lf 1925339) (lf 129752304353294) (lf 1925339) (lf 1925339)) (node (lf 17114816731) (lf 1153049056546455584) (lf 17114816731) (lf 17114816731)) (lf 878304193998700596)) (node (node (lf 26941055131685) (lf 98416223191060) (lf 26941055131685) (lf 26941055131685)) (node (lf 16846151899) (lf 129755660206094) (lf 16846151899) (lf 16846151899)) (node (lf 70926621089889) (lf 1153051258388480042) (lf 70926621089889) (lf 70926621089889)) (lf 6862891440528599253016))) (node (node (node (lf 14161191059) (lf 7822257242551085383708) (lf 14161191059) (lf 14161191059)) (node (lf 8120639541) (lf 738671705165299720) (lf 8120639541) (lf 8120639541)) (node (lf 136904835899561) (lf 738675003700281370) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293511) (lf 1071986468585324638) (lf 3293511) (lf 3293511))) (node (node (lf 981886983952621714) (lf 954855486422417448) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9298010295745849426076) (lf 140746078683144) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8121131093) (lf 1153011673150554144) (lf 8121131093) (lf 8121131093)) (lf 1144021517937393688)) (node (node (lf 99517413531813) (lf 136347495825504) (lf 99517413531813) (lf 99517413531813)) (node (lf 121510330785941) (lf 103358119804942) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105067049149) (lf 7969840206738331500580) (lf 139105067049149) (lf 139105067049149)) (lf 1116999922454822970)) (node (node (lf 26941189349391) (lf 140749501890592) (lf 26941189349391) (lf 26941189349391)) (node (lf 69825498701855) (lf 1071984262045827086) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227907) (lf 1044953867785797680) (lf 3227907) (lf 3227907)) (lf 8412471985918548705304)))) (node (node (node (node (lf 1106053) (lf 954846690329395224) (lf 1106053) (lf 1106053)) (node (lf 11215908654132681343016) (lf 127555362160688) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8634112179769926238370) (lf 738671705970737172) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293461) (lf 1062958376327626812) (lf 3293461) (lf 3293461))) (node (node (lf 117110136316053) (lf 1116978477548699676) (lf 117110136316053) (lf 117110136316053)) (node (lf 7010609527555859234970) (lf 1044919782924828680) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138554371817644) (lf 9445498662346929029146) (lf 138554371817644) (lf 138554371817644)) (lf 3244399)) (node (node (lf 52228882915351) (lf 810742498443296812) (lf 52228882915351) (lf 52228882915351)) (node (lf 70922862567473) (lf 1071975465952673800) (lf 70922862567473) (lf 70922862567473)) (node (lf 974935) (lf 120958896013344) (lf 974935) (lf 974935)) (lf 107212987826206)) (node (node (lf 15503515783) (lf 135804182265864) (lf 15503515783) (lf 15503515783)) (node (lf 9076770979996205891734) (lf 93461709930510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457138711701987074490430) (lf 1153051257985826852) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 117660831318102))) (node (node (node (lf 1220741) (lf 711654509474201628) (lf 1220741) (lf 1220741)) (node (lf 101716973625493) (lf 1044953872819093592) (lf 101716973625493) (lf 101716973625493)) (node (lf 108203214782563847118798886) (lf 999880487445331988) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260709) (lf 990910678565584966) (lf 3260709) (lf 3260709))) (node (node (lf 14429642899) (lf 756691605259616286) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 765702099425329160) (lf 35738221977629) (lf 35738221977629)) (node (lf 1144045712696983726) (lf 1062958374045925402) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3473785)) (node (node (lf 53330676293661) (lf 7896071250339426730030) (lf 53330676293661) (lf 53330676293661)) (node (lf 179226167271430) (lf 1153052355081388040) (lf 179226167271430) (lf 179226167271430)) (node (lf 9445854497302812360888) (lf 129756868313120) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 878297596391964716)) (node (node (lf 1342104577880981547) (lf 135802302988302) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 16711885015) (lf 15838085134) (lf 16711885015) (lf 16711885015)) (node (lf 70927023808625) (lf 8781623050071129653290) (lf 70927023808625) (lf 70927023808625)) (lf 1135033563021803622))) (node (node (node (lf 1286277) (lf 9371702679952213475356) (lf 1286277) (lf 1286277)) (node (lf 2023609) (lf 3221340168) (lf 2023609) (lf 2023609)) (node (lf 62129454243881) (lf 8781623037976501747732) (lf 62129454243881) (lf 62129454243881)) (node (lf 3350935) (lf 1071986468182671448) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 774711502401011752) (lf 1269787) (lf 1269787)) (node (lf 106115557138605) (lf 1044928579017981960) (lf 106115557138605) (lf 106115557138605)) (node (lf 2007219) (lf 1062977065743876122) (lf 2007219) (lf 2007219)) (lf 878296495538143256)) (node (node (lf 29140078370853) (lf 1116998268757999680) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698586323) (lf 765696601867108366) (lf 14698586323) (lf 14698586323)) (node (lf 9372081034554964132026) (lf 765702099828031524) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1026927929504596020)) (node (node (lf 103915460059301) (lf 1044933529773604884) (lf 103915460059301) (lf 103915460059301)) (node (lf 9224371956933029675162) (lf 129756868313102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 116061638510497148122693696) (lf 120958896013360) (lf 116061638510497148122693696) (lf 116061638510497148122693696)) (lf 702645111196188696))) (node (node (node (lf 1220629) (lf 9150422815860589019164) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 972858889278226440) (lf 12953526453) (lf 12953526453)) (node (lf 16040960235) (lf 891797393312579610) (lf 16040960235) (lf 16040960235)) (node (lf 3408215) (lf 1153052362329292910) (lf 3408215) (lf 3408215))) (node (node (lf 33537051025429) (lf 1026913080728879144) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523358271) (lf 999902477677985800) (lf 8523358271) (lf 8523358271)) (node (lf 8389566517) (lf 999892582073188384) (lf 8389566517) (lf 8389566517)) (lf 878297595318222876)) (node (node (lf 125906229502117) (lf 9150621013826612281444) (lf 125906229502117) (lf 125906229502117)) (node (lf 134705007206549) (lf 122052099178510) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304224653533) (lf 9445579732637779984420) (lf 141304224653533) (lf 141304224653533)) (lf 963877535526600768)) (node (node (lf 131403384971431) (lf 1112507866222886948) (lf 131403384971431) (lf 131403384971431)) (node (lf 140202699579551) (lf 693635709696950292) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178761) (lf 122060555403312) (lf 3178761) (lf 3178761)) (lf 6420241640352802766872)))) (node (node (node (node (lf 1204359) (lf 9150548914451132366872) (lf 1204359) (lf 1204359)) (node (lf 11216124835161333661736) (lf 140754065293360) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 130307766132963) (lf 1062939681945321492) (lf 130307766132963) (lf 130307766132963)) (node (lf 3162395) (lf 1062968271932424252) (lf 3162395) (lf 3162395))) (node (node (lf 7822230220957885309074) (lf 9298185919634883772444) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9224227823600260169882) (lf 90162369658888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69826572574823) (lf 999883785980215322) (lf 69826572574823) (lf 69826572574823)) (lf 3408241)) (node (node (lf 104464276209814) (lf 9297996777246626889772) (lf 104464276209814) (lf 104464276209814)) (node (lf 96718788228421268019740704) (lf 15839494152) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 2023639) (lf 1071960072789655584) (lf 2023639) (lf 2023639)) (lf 878300894658461736)) (node (node (lf 57727112224777) (lf 135805256138760) (lf 57727112224777) (lf 57727112224777)) (node (lf 66526426882133) (lf 120957687906318) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304358756543) (lf 120957687955498) (lf 141304358756543) (lf 141304358756543)) (lf 125357412614240))) (node (node (node (lf 4764803079) (lf 9297870667660967264284) (lf 4764803079) (lf 4764803079)) (node (lf 134702322458773) (lf 15839494323) (lf 134702322458773) (lf 134702322458773)) (node (lf 127008828350631) (lf 1153002877057630228) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162411) (lf 129757137649734) (lf 3162411) (lf 3162411))) (node (node (lf 1253401) (lf 7084324430306089467934) (lf 1253401) (lf 1253401)) (node (lf 68723570810909) (lf 972867685371379720) (lf 68723570810909) (lf 68723570810909)) (node (lf 1657395039200723048) (lf 8560262112390119358490) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3391869)) (node (node (lf 10625756967207516225564) (lf 837768493180338228) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1035945575395639430) (lf 765693303332175886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523849851) (lf 15839494176) (lf 8523849851) (lf 8523849851)) (lf 954870334929666092)) (node (node (lf 102816082665643) (lf 135805256138766) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564368537) (lf 120958896013326) (lf 14564368537) (lf 14564368537)) (node (lf 70927023743041) (lf 1071977669002641450) (lf 70927023743041) (lf 70927023743041)) (lf 139651063988336))) (node (node (node (lf 1215997190170861574) (lf 7822203199355556839452) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1564839) (lf 14764064776) (lf 1564839) (lf 1564839)) (node (lf 66527500738601) (lf 129757137240084) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178821) (lf 1071978771869712478) (lf 3178821) (lf 3178821))) (node (node (lf 1270046982769180699) (lf 8412553059507934543912) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 139101174472877) (lf 103358119936008) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056403) (lf 90163174998048) (lf 2056403) (lf 2056403)) (lf 954870333587488792)) (node (node (lf 88253503491431971867082756) (lf 1144019866925006912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8043744303020015894674) (lf 120956614033422) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 14020102025499227619388) (lf 846766893926055972) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 1135014320561684532)) (node (node (lf 130304812884139) (lf 12012879904) (lf 130304812884139) (lf 130304812884139)) (node (lf 138553297944788) (lf 15839494158) (lf 138553297944788) (lf 138553297944788)) (node (lf 141304224751809) (lf 1071960072789655600) (lf 141304224751809) (lf 141304224751809)) (lf 711652310450946072))) (node (node (node (lf 46732801187861) (lf 864776896805077020) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526441) (lf 129752304353288) (lf 12953526441) (lf 12953526441)) (node (lf 16040943843) (lf 129752707104794) (lf 16040943843) (lf 16040943843)) (lf 3211615)) (node (node (lf 12684861595) (lf 9150611973642008690728) (lf 12684861595) (lf 12684861595)) (node (lf 12953575611) (lf 1153024867290284040) (lf 12953575611) (lf 12953575611)) (node (lf 16712114389) (lf 1153014971685486624) (lf 16712114389) (lf 16712114389)) (lf 954870333855924252)) (node (node (lf 8412490009117514285188) (lf 1144050653250650224) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1098999269653364884) (lf 140746078552078) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664527037) (lf 8191327236412815376420) (lf 139104664527037) (lf 139104664527037)) (lf 1116999922857476160)) (node (node (lf 130853629149350) (lf 1153019921904435236) (lf 130853629149350) (lf 130853629149350)) (node (lf 139652943757470) (lf 738671705165398036) (lf 139652943757470) (lf 139652943757470)) (node (lf 3293449) (lf 140752253354032) (lf 3293449) (lf 3293449)) (lf 774702705234247704)))) (node (node (node (node (lf 1597603) (lf 6198817663272125448220) (lf 1597603) (lf 1597603)) (node (lf 1532083) (lf 1044938479656304700) (lf 1532083) (lf 1532083)) (node (lf 134706081079461) (lf 7969759133148945661972) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293467) (lf 129757137567804) (lf 3293467) (lf 3293467))) (node (node (lf 2080579607) (lf 1144000075715706908) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026781) (lf 108856349032456) (lf 35738222026781) (lf 35738222026781)) (node (lf 1648386740367253550) (lf 1153006175592513562) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3539313)) (node (node (lf 18144022470681) (lf 8486367059599694495788) (lf 18144022470681) (lf 18144022470681)) (node (lf 140750441922748) (lf 129757271015432) (lf 140750441922748) (lf 140750441922748)) (node (lf 113643749955258445950943288) (lf 999907975236206624) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 963877533915988008)) (node (node (lf 1044936279962468516) (lf 135799618306062) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 66526426882073) (lf 1071950177184858126) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445881521099733975230) (lf 1062952877561446442) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 138551552344160))) (node (node (node (lf 108862792450183) (lf 7084306414808068325404) (lf 108862792450183) (lf 108862792450183)) (node (lf 9002839869819446395028) (lf 129757942800488) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076843046387410583718) (lf 990900779605344276) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326251) (lf 999920078051590232) (lf 3326251) (lf 3326251))) (node (node (lf 48930482233353) (lf 783713204097630238) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115557187765) (lf 129753378226184) (lf 106115557187765) (lf 106115557187765)) (node (lf 958547) (lf 1044956070164627482) (lf 958547) (lf 958547)) (lf 3359103)) (node (node (lf 11208532131) (lf 9298023803242437673012) (lf 11208532131) (lf 11208532131)) (node (lf 1908953) (lf 972858889278226446) (lf 1908953) (lf 1908953)) (node (lf 16980599019) (lf 129757271015456) (lf 16980599019) (lf 16980599019)) (lf 1144021519279570988)) (node (node (lf 1053937981860438178) (lf 135805658841102) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14832853203) (lf 1071960072789655566) (lf 14832853203) (lf 14832853203)) (node (lf 70926889590849) (lf 1062977066817617962) (lf 70926889590849) (lf 70926889590849)) (lf 5829873772398985314328))) (node (node (node (lf 1215997190170861574) (lf 9371729701549977747484) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 2023591) (lf 130849265795080) (lf 2023591) (lf 2023591)) (node (lf 15638257893) (lf 8781650059574266019860) (lf 15638257893) (lf 15638257893)) (node (lf 3293509) (lf 130857723199598) (lf 3293509) (lf 3293509))) (node (node (lf 837756402579759250) (lf 864783493874843688) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100905971869) (lf 122052099309576) (lf 139100905971869) (lf 139100905971869)) (node (lf 9224480056518695862450) (lf 999889283538255904) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035935126880305176)) (node (node (lf 88255274414894044227608580) (lf 963886874932985940) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7852433429) (lf 1071941381091704846) (lf 7852433429) (lf 7852433429)) (node (lf 141304224768221) (lf 1044925280483147812) (lf 141304224768221) (lf 141304224768221)) (lf 963877535123947578)) (node (node (lf 15906218149) (lf 15839158304) (lf 15906218149) (lf 15906218149)) (node (lf 138553297895580) (lf 129757271015438) (lf 138553297895580) (lf 138553297895580)) (node (lf 141304291852480) (lf 129755660206128) (lf 141304291852480) (lf 141304291852480)) (lf 6420223625954293252120))) (node (node (node (lf 83418980840614172431630340) (lf 954848890426392604) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622825) (lf 738675003700232200) (lf 16711622825) (lf 16711622825)) (node (lf 16846250155) (lf 7969732114849716273178) (lf 16846250155) (lf 16846250155)) (lf 3375457)) (node (node (lf 14832345237) (lf 6641611587432091074604) (lf 14832345237) (lf 14832345237)) (node (lf 12819325103) (lf 1044943972181000200) (lf 12819325103) (lf 12819325103)) (node (lf 16980549813) (lf 14764343328) (lf 16980549813) (lf 16980549813)) (lf 1035935127148740636)) (node (node (lf 3154452519) (lf 16576004104) (lf 3154452519) (lf 3154452519)) (node (lf 103367511432038939215151126) (lf 891802890870751246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445872513900345000124) (lf 999920074561929252) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 116561319559252)) (node (node (lf 62125695688749) (lf 103366105989168) (lf 62125695688749) (lf 62125695688749)) (node (lf 70925010280481) (lf 891794094777696276) (lf 70925010280481) (lf 70925010280481)) (node (lf 3244303) (lf 1153043558988234800) (lf 3244303) (lf 3244303)) (lf 783709905562746904))))))
set_option maxRecDepth 524288 in
private def p23775 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18fe327863e8c43193c31046058c9e1812006c6b5001918ae35a862a8d0f1a74343467b8d721ada33ac67b0d9119ce34886728bcf1a942f346658d4a19922f1c6b30bc517963598674898b1a8c262400d8bca00322f3c5e70019178e2f1800c9d7f145475f435586aa3b620fcc51303f13a8628a8ea09d3f144474f48158a2220520d2c51503490cde19283368b37144c2cd4297843e0a5a14ac21f0529168e28985a28b3b144c2ce4291843e0a421abc32706ad14ce28885328a5f1444297452d8a2214b22d0c5130b4101b6111806c8a631444298423d843a08f221fc515087d110e28a84428877145421d443d8a2a10f2207c329081d052611081489ce3145c738438b8a2e0e2a1c8c51707210e3628b838c91c7074c47146798d2219e20dcc01b037203927aac3c11ea91a4e33d8692893f162424f4f5b806605da7acc023017a01122fcc64f0bf105f601b8f4682eb05f400981749eaf09bc13c80929eab0efc26f4f2d8c7a187a783c5dd1e0e177a30cc6b50c31189e79686269ea709dc18d4f518332012a0b4c16903413d3e193834882db087c0b64f4d877a0f627a5c5470b3d3cbe1ed83d90a8613f47974f4385f63d0c08e4f4984f23c940634f47817e01121c7c517069a0eac1c74293843e0a4a7a2c28519e53d0e126831a9e83145c1c74f3f89be3c6419483489e7b3bd409946178c2e01ec35986069e77074479cc14103851a2635686889e6f0dac1ec4f3583323a0a799c02f01e6019404d4f319cea192a797c36705223c7c26f4f2d8d2217d2795c0bf00953ca603d86098be217ce35a8608809b1a942f9804b809a00040254f2791fa09e4792c25906353c8e10b8f218be61a943214f0f806a3c3a762c0a711f91a0628b8ec48c171a9430546718d021ab43384f1f865211f41a44f1d8266185c35986229e370ef41ed4f1988f211dc26f4f17922a014c4324f15861a04da789c26f06353c4603180789e1f06640234f0d816e0252785c4cb09aa160a784c59509553c1e27985829e0b00c40e880549e07150c1484f0186923bfe19484de9df711ec77d4efd88f60d2277dc1d111b93be60a08172857b0a1415e464d8d6a193277bc279063518de15e86370d66192a117c22f01313bd634886269de718dc35986409dcf0ef47734ef1877a0fd2777c4fd0af93bb6032858487f3145c28983f89dd7145c28983f08cbf110432f4ee9812a0b4404c461d8d221872773c59507e915862b0856d09bd3b960a081769dc7088c11080208c8b19ec3224ee18022015276fc47506913b7613e80ca9db70d1c1f94ed9815e0e322cfc5130b3d0a3e16585430af908ee10f82c5047a08ec147803302c60194010427f84fe068a76bc21d011209cc11e4ed580b201142fdc5fb0d6617ba18ec2fd06393b4e0238ed18d4a17ca757c1f3031a129a35fceaf0d7d39fe2888e7e9d9f0f8c6f24ecd849a092408b46c18d821afa765c51104fe14ba764c11101a93b1e12c83208cb31ad432c4ec581660d341c74ec384ba045a760c0390662016435ec6650d4a17fa32ac059000e0352329c6530caa1af275fc185087d3af620b84de9d77046c11549758a2209fc4ba4eb984fa031a75bc36309bd148e28482670a453ad618384a8847f08fc1678176845708641154eb38a2614f42cd466b8d7219aa758c21d05a609bc27f823c9d5f1b0435346358d3a18d25f9c07701a22fca355c6ad0d553ab627d857e9d5717ac3584241843a0902754c6350d3a1aba753c21d04de08f2291c5230452046e32386a88233046412c811a9d4b13fc2bf45ed8bda194a751c51109f209d42974ea1881210fa323c6b90c8d18ce35686328d430d2c350897292eb13cc297469b8d3a1a6a30ac503047d17ae2f5861491db087c289854909bd23ae10e823a847f087411f48e99592079c56c466d8d8219b20fcc53d0b3907de0fb825703f1238e23a88dd828206fa46dc07b0cbb1974306c6910c1920761a683748b0b0f0c0704239843a08e22c0c5850992160240bc21f0a860a52328c21f051d192627e8582862f238c46d83a111bd091618b82450c921942140c511050110a628a8189081a10f2211c8e311ba0e5c46d43238846132c21440cd86ba2d02064c0cd049a032218fc32304920c7a345c95312d217244b545ad92aa25d42d689768cb7140421045e984fa068a220c5e90d150de6352865a86e70dcc2668378834b061422041a18342092c0d2481584fe14ca409c8151026205c1ca881c85030a0429948e591ca23b4478839511d1239647288eb072e239a472c39b0742239240ac80d102a0e5c407480d87360e844064e9f89ea14b274ec6b30c6d3a6e0848e998072016274bc025032e011a31ec5e90c793a5623783488c6319ec3184e93878a137a748c46f09193a3e34281ac8c731ad431c4e8d80723a2e0f5805a9d13016c342c6850c713a1e1e483489d0b00b40c98e83806e011a740c1e9035939fe27985309cfb00b40ca841302b51a86262866f0d721a82330c6b30cc139ee31586b50be1192636086489cf300e402d4e778d6617ea73ac6b30c2d39ce30c86858d6a17f2316c6a50c591a0e342868292e70d2c1bf416d86061524149416182c205b401048fd84f2032a252c513094a063422148fb91fa25cc22a88fa91fb111c22588fc9ce302ac1c6442f880e10ba28ec5090a39) (q (ReplayFast.packedGroup 6 0x137a846c2d70b01422e0868916a1130a1c0e04f3983a63ce2822c41d03be3a427c4c0391cee19847c4805a9ff340ec01c8ff90cd101663308e7700720cbc02c837b2089421e0a0828703850cc601b8330a10b107424950838ae2124a840c3bd202941fe1de8ede8a43028c2904fbf84ce142201dc03b1f7d41f675c825d0bd1255683e89550b6a256a83ec5b10b8e255a83dc0f9205d41e611381cd10a125261de83f0928b21a443b829b10c524ee4a78945072e252243ac0370089200643a880100e601c449d480190021f2283bc325069141d605c87c5844e1f12839c0110b0920064008077100d15260518548a0e302ac7a0506f84b209240654f87806e3e1a43ac7c910c201d443a506d822205327aec101012d271e5c4841317c9248e0818054922f00d47ae80469223271c11389ea9213242449189110536245a484c909122a0a9c485490985420ac448440a982da12aa052c0a9014a00827b0c21d04463d82835c57307bd1a7673a8e770d3941a60ca822702bd419e0ca819314e9419620b8f54815f02bc01050638ad6418628083dea0bf00d402b505d8d8219fa82dc199032a2afa7fac4e91fe9416629c85549133114444c5057868e415628a8513094d414e01a8046a0a30d1c02a80130385413e1a18255007e3b8a826c461076a14ca825c06301de258a4b2c213201e39e24b1cf9b12c339cc76448139026143c4afc95f073a0e644b1495f92c20e8c4b2450f874a143c1cf895ea093117c750504788623d52822c10707e5410e186820ea08300e4198503f85160a342ce503381ca40cc070503d8b120faa81dc37d065f00e4197466d88ea070a309c0e50036070a308c0b901d6018c03d81bb8c0e39dc7f0400f801e005c1e180f9069203942c2805507b60c040dd82cb0c9d12fe14380e486ff11ac1da881484cb139428e422b8142099406086110c2619b4323837f097e08aa0c3c0211dc6061c13143ad869a0eb47a0453f8a7e15041a4503983d206ba76bc4e7074a0304755850889a7131c269837485bf0b7c76b50378742142281ac46f091d199e29e859e8c3b0ef41a4445b80721872220c45b0882199a7f4c54303853b6e76d83f106121672352cfe90d4940ce180864ea0630d1c246502f87860f62816c34707b140ae0308584a05300bc07f8054a04f008c7d3502586c60da47cb50238792408607986a4a03f0f0c0724f5d9eba17ba006c13b001940767588174a0370d1c2455019827a003280bc0bd00f540562b783d6a02704f40ad501184220174807ce770c8140361e4811ca01711ec7434fcf9f9e0d22804c46f095505be281816ea00f042c41150058522152c1a450038a860a4a800c5ef1d0939ee73d815a9fff102426f4ffd878e11fc1a44ffb877a03fc79b4ff98c0a3ee20b7c16f11d53f7605f8fdc9fef07ac02e4ff584ce147a7f9c1ed1cf13fc62fe861901a93fbe20583369f6f018c0158fb70c0e39d406a4fed87b60f6427e853f09bd3fae031866e9fd30c040724e899d121ae27f3c03700461ad47b18fa69fcb041c02e4fe3804600d47d385ef1cee3ef27f0c10902993f7e7e1805c9fbb00d47e24f01877a0f641ed836906c6158c7cb8f009fb709cc11e4fd982763a027ebc3671f2d3f560a081d302ed3f4e07a8fd180ca03924b9c17d006e0df44b94fcf81ca152c1484fcd877a0f5a0b2c165004119be08580d4845f0314117454986960dfc1b0866b0cdd0c0e18185490521187630e80d49f97031406182629f931a1402e4e95864a3a527e3c10700b13f1608683fb1f7204d47e1cef50c013f062f78e771f713ede1ae8fb69f7f00f41314fbd821201627ddc06300f53ee608680589f6f02ec03d4fb587020d5a7d9c1ed00b93ec62ba836f07b93ebe2378e869f5b065c7414fab817e3ea601a80449f4f02e40224fa5837e070c0c182ff03f53e8e0f3805a9f4306fc00980549f3f077c01880549f3b182c30d4f9b822201727ccc0930a0a02527cbc47308e2137a7cac093012a14144754f938a0609027c8c14708493e3e0b98177083e08f27c6c1070b093e2e2b7848e9f130cc40f2842b09513e1e1be832e8d7304f435c4f859eaa137c23983489f070e0c1ab45e388de178a7c0c80d1eff17ec0214f7d803605da7adcf5b0479027619886bd1cf1025e04e8011012d3dee1e083c305253dd620f84191ee9120e24183489ef30f2c26f4f7789163d3e2ba85631eaa3d3c26f4f759eaa0f6c1ec85631d6d3dce08880588c1f18f43074f7180120cc27b7c56f09153db618185490b453af620d8ebc9ed7079c73c4f6985fe0a4a7b3c14709bd3d9627e857e9ec719842f74f61805e026a7afc59507e102b605680b100413d7673b80588c3b187430080589d1f018c06a405f9d1e017a797c13d03593c0e0f2805a9db33cec46e81e50506016c73980d892e717bc330832e901b00d474546c9868e129a35cc1ed035904fe09f80208d6f018c06c46b5885a0cc2359c3310d5b127434986668d4b019407045e3886612a20a6c03500b101fe03f814d0bc51a8e0f381ae8d3b0444764800700b11a4610f8f2e8a4713a4291450f874e2032217c50d085d0dfe287837e8a43143c4b945098a121482292c5090a49147e284851e8b1b142c2c6458f8a16163a2c5c50b0b1508a610c8228845b0864116464f843e3c0a262c6ad0989) (ReplayFast.packedGroup 6 0x462610e822102e5461e0838e98897f03ec25f5185832e404a8b0ce7f0a6213dc1ee4fc7843a45827d4c5f91f51265e7e383f2932b265c4ca8262871300ec1c483369dab00d476a42e1843a087c1705183877a01628c0c333102545fe28885130bbd45f67bc80e6a2f717fc332903aa2f30e1c1f9517787ae3ade1b48eb6a2eb0f0c07d83daa2e70a0c7be5171850a43628b7c18304fd45b608083dea0d70404835422f806608ba8b5c199212945a619481430041459e10e80989127115c44951658d7e162a82ec58d20ba100a8b1c47b095111fe23f81bea2c309bc131515f850a40e211bc36d046e02628aec5170a260fda8adc5d303f14566047823d09fe0f7a788c0ed0172089c7884f0d81fa429a337c10b01da3c3433742139d023bcc1094f0d826601847864f1d82163c747f551578a020dc28aac0f100f5193632685f09f770d747dd5153882623d22d0c2fd0b413ed61b28fb4a2a3152c14a514f83aa366a88ecc9b223a366a21cc439066d4476076828522393ed60338fb4a29b00bc0ea909e881f050c207514b861a084a8a4c1e92261451e0e2902890cb0a1407688648b9f0c4c2c485ce9dcb00c40e88ee4842707a40e482129fa303cc7e8514586fa1dba16dc2db02f1450e0858fb683eb096412e81f4a28316542ef513f843a08840bc4fa7843a088426784db084205e20e7c141039e3e9a898c1c9226143fe00d81729e2b03b478a4fa1820607547d050cb81723fac30f861b0c623b4487f464f9e6603cc1e190292196193a89ec1db046203f4173513b8016020289cc36b216a193a894d1290abe15ac75b907aa26f0dac327413786260ff409b5135877a040c1ec513381f20f0c1ee461781723fac07580630c2d426e0e480ed050a40e4796911ca0a3075414380f720a2426c02a5131861a0a1410990d90c8124ae1868285125544be1898932a25b16244ab512b81f20f0c071512981f23f4a888c3c92221449e7f68348a24b0bec18d512381e643e27e9c3db07be0da47aa4f7d87863f4a0b8c311026d05960b881649daf00447be409f813e171c0948ed6a24327341ae8a26a23f122c1a383d68d6b00dc35a511d8216035a88dc21d043e0b9a88cc223043e039288bc1411ed13de61e68f789ed3070c7b481bea22b0d1c24843a98a360ea2889c015003e05ca888c06501cd443e26484d5084944362b88666a217123421284fb091d43be23a81c3075a3e42834c02920d13f260f68fc89daf09b476b50eb804e3d1a7dbc0eb1f6d046e133811aa09f16ec877461180461842287c0b70a1d40de129904e8a47139c81b42198432148a290c3950a41435617890d4a09b13dc8264fb5878a3ed2863c2d1218d3ce616990ea875b11d479c42df89fe0b7a055c0ab07590d5628b8354a21339cc06d4f5b9eb605d2883c3c320ed4416053811ca1230be40fd502f88ea123a7e0c50308413ad675a84a69f4f00cc8484eff817201e2776c0f51dd938ae3148e9d0361388e00386250be601ea5e0c0bb02692bde5e08af69a33076402a4bc1978234626ecc0850041368623a848c9adf00d47dc4ca9869230f61938efe978332a461e8e231782376481481c51b4235bc0ef8e2a9c5b00d47e08f4699533e9c7168bc100a63f8c654902f1c453e9e01383591f4e32a43088bc09f4f388c5e080f91c563e9c7cf8d6f1b423762327d02901fe00bc03283c320423ccc072809507ba13fc180864f04e607444754feb81d63faa881c47b03813eee0758fbaa2033e242f750ff8086056e004815a9c5b38b45e050fd832600d40128fada1f6011a7d3c1c51c5b009c01a8e231a3238b40a685ff1da23e9c8148c3c9e0700bc02a4e2d820e042465480f91f5936860138193006a011c2f88e2b0bde39dc4068e2d08de18ac87d8da103b21234208815b02763c0c0df50fb8bde39dc7d14229859606dc17f864e823708a408d8ff4a1f3019406f413f864a00f409f44a389460d2287bc4eb20b114861f28520811f14140478fdaa1eb09ac28f50f384d6116429250d185e24342878c0a101810dfe27b837ea1df138c22c851ea1db194c2aa422989d208a2875c26f21d313fc47550e78bae09ec73f50e596c62d9c1428b4aa1c7029c08b50e1874e3efe2748fbea1bf0c1c2d050dd8a6e163286dc2ff0955436674e81ae8aaf14242ab90d78cf61aa27e4cfc90d71435629d858ca1a7043465a50d18a760f9c2c650cf84ea08f2866c27509f223aa865c2dd07b9432609e8156a18f14140488ea6a18b15c424746338c66066a861d0c316d6042c5e550c38222042469550c18af6123a85fc325064e41c285ec5d11cfd0c7613d85d5063942ee74690b980721af435a50b780ba403c10950b58206429a859c0f900a942c609e8e80897f0f0c25f456787b60f641a485790ace0d9c77f50af827a06c2856c80d03d642b2855c0ef02120c3405c90aaa15b403c10850a78062429a855c13321533f0c0a650a783b6015234ac42d03d21a52852c27d0339428e12e819c9d1f03ac74750a184e608e284fc0fd00a942761c38948a13700440725099850a06c284bc0390d693eb677085848d5b00947d646958d5a0cc231fc63f0d291826204843a809301243048078a12b00dc7418f630d693f7e0848fdf026d424e13882389db3074476c5091846205ca843c1dd08ea421a847c41f0832))) (q (ReplayFast.packedGroup 6 0x367e5738d9f017234226cfcd9f15ce2ecc0158ed49b3f37dc07c83c3176601bc0838d09021a37fc83d83db07e613f41d5881c80f7018c077807a86d30da47e64d8d88ea445a6c3c351069e03926c0c1e11e05038e0cb80e3193e009c6848bb31af3042448b40e3804e36046bc8d65032e38246fb83c31a122ecc8459053122e37fc2f7810723063bc40718de1236a0c0c74a903e9b0335e47cf8e089af303e46fb46538b860a8418a865321ed35ae13890e88ab3156425e855a98f7114c132424599ee0a1463d41818a1a09a40c082449ad308741388262926b0ad4154893492af02e48aa489f90be080c44f493989d23aec7fa45bf853a0acc15689388b5b25642d685bf12ad257e4af8d5f832634560cc866e92bf2bc40ca8ab292b3161c4ac4237806608da30bc0230c2d003e00c800e8a1f143c4af4ce1838e42c2352c0650d4918261e58608994b09ac82745678202159a348c3bd0d2101260118048977b0d1c7f645458a8a0d22579cce1177a0cfc19c8e2715e6383c0138d151baa06648458e83122e005c2f7810900b20f246524ce19c3e33845794d1182123b52670cbbd004e34546ea8e17006a3eac2f78e7719c23ee47458e0f002e38a41928fa3077a3bf46cf4ce18cc2460c81d8016994704247db4c81817247aa61dc0390b2a027625584a703ca10ac04e4c159ce63faa5e0c0250326011a5dcc4171f092e1e0128e7b20a52bbe0ef848c943b12c47404a1b894e3ad47a5467da2023a12180c31315ed005e70d8d11060240a45778dd1002e064c6b481df1c49005e5dc8aef002e328c0848027122d152e0138199122d102e33e85fc86032ee461d801719463f8c577407f9e7a180200bcbb915de005c70680390602384c6888027017e3d1c76a85f10bde041c2f986591dda30ec1ae832b01f238942c28f9f00c201fc6b44301a0f60da41e18a1d14360c041a4801d002a0ca407c912900aa0f6c0728ca9051d0c061b18369143a286c7cb8e24802f03e419283c30692287450d83390602039400b840a86030f0c50d8a1d06722f0419283490a960a4412c8301170e102e035835508160cda5e0c3251dbe3892205c40b1fd92e1e00b918b0b090b6e16d817692f716fc2d689798b7e25e24acc9590b5a16fc5c349598b5e16dc2d4895892f3170c4bd45bf8b9216cc2df8978970f169c2d88950957b079c8078fa28f830fec5e0466f99c247b460a8d81005e1f046c380ff1abe2af45c3810d029a00d42fe85ff0c0218647688ef521d635e41b5864f190219bc6b589f11b1919be186866ea3db00ac67087c11b0e2af405c8b8723d7043476a4f63806e3e1c7b18f58a2070dac32747c18f823632780c05307b5354e1e4907693e71a140d949f183c2248a054c0a922051f066c08d531abe2af46708b8713e627c41de91e1182a02e48f58c81236a03e46b583db1e0203c465487c0a3c340a407f91e09aa7357c55e8ce1170e07146c09029182a354c8f58c809aa707148da80f91ad601540e480151aa547ae30890ab06b244d46b551e98bde479e1e480589fff0f141e383470b2a40d424684a70ad23ffa8f2c1e10ae240d28f1c10107b5478665483da9aa741fc6a9496b81ee429a325c28521b2192c15d440d8312103421f494fa3c2478c4a785b712d50c068a883010b09478e2da85cd12b547862e485c70b5e254a340c3bd1ebe1a0477351df8ade40d28eec4f70a613cbe3428f2ea3b3064c7d6422184a6091c8ec8221083a068a110c221043a077c7cf804f02f53eb601a8faca3b7065c0ca8988a3b3088410e803103be05ca8ebc1ed13f54756237861c808300240204e819d0207a4779cef30421474e8e981e903d6269a807d00f041d474e4de81e713f9474601a8fa2a39f075c336c221043e19b28e6c0531045472e07b900ca39311ec0fd51c588ea471208fd1c9024e047c43b51c99012048c3e451c79332064c4fa51c58442087c0ec81c2a38704f40aec02902b944660658092a01b094412a821f0446037c8069118a34703e48d151c181fe3d828dfc0fb234546f60f08054a3470f0c88c511b820615ec0f0911aa33f0254139809a9f0b106c7c251598c4604d2832c40b08791f0606487c08c130e0c8ac4429883641920d2c1a50c1210a40bb45e7827a179a8acc06b2345447e13991589db70e0476d50af8ade447c812848aa13315bc2494677821619dc7f545e780c60a142f3863b215d3dc68cf86288d1f072c84c4441882610b40cb84410d691a3601281972129066e135819a893b13fc12041ad893a1a3434786390cca3dc40d6467d8c323a3a310c6210cf91ce639881530e7146ee26b857c80f300a4078822700f10576113815c9e5b3cb4069510b86520d1488546778c3219dc1f551b9891e124c2388424a36f029c7ca4ca98ac615d42438ca885c7185417151b58af645d28d9c57322e946c61b38067012946be280837109b210928d6c035204d46ae80680e4a35335241de8efca34f0d7462b51a586ba390a8d1c36306ad46861de9178a0d70dac835519f9d3a3cba8cec06b06e9466e0c3818b04c546660848a628083055c003804100f13f960f68fe4870b0e141ab4fe99fd23da28cbd0770681426609e9098a32b0d1c1ee5193824604b476a51918aba137a8c7c57b092140f6088903ca31b0bf4255518b860204728b3c22322cd) (q (ReplayFast.packedGroup 6 0x992135c26b0a450bce2f486b082c7215c441888110fe21f4135845909ca0bca042cc27110a0bec174896f1aae222c047827302c613fc16f90e902963e7c2c085830b4a175c29a83b308720ec4042882b10ae220c440887f108243440bf826b0406116431986c28873224442c887b111e223442284e70936459422c90f4810b058c27f82df04e643a47cf85830a6a135c2c085d7110a1694785814b184e0bec174896f1aae222c04783b10766021422b826509ce0e8421c42659146217444e8265109912e6273843888af0f8441c8e7106720e42042cdd9010a309c442825b12de355c047821d088a212421f843d11f623f221cc51d0d4e1abc360863521aa217c427889f02fe066a1d9c2df04e643a40188df700a90ec6413887310ce21bc43683e70b1a1b0c3558c7b21e621ac0b5883c82c7058c18f42658936080c25c4167850a2e3a0b1cdd7011a09cc6ec8e0d02c6059c0ce4163910a0ec46eb808d1bb2383461382fb05d2355c445830b08ae152413980cb0b4a0cfc706805504e6032c1fb83b3070e0f841c9803f07ea0d0c21c816311d619bc2708e0b0d8e22844388837114a225c13286bf21a11b1e36390dd1a12213a363c6c70bd31a0c200454984e6032c70682250bb2433429583b31dca364c41c8db91bf2072400b8cc71b722f740f3864a88af09cc44343b19bae09cc6ec88851c1a309c17d8d57088a032c2f483b1219a0ecc1fb88391f3e39521d8c39300de023c41883b11072115c4408835111213c42a4445789ca115c420881f0a92210a418c08d00de0e4c139808f076220e4418888782de0152418c895106221f444b888709c61522707c273018d383604481049bb325c46ec4e0b911e21a44488e098a3a1afc86a4dd99116221417d827321f208f427c8eb11aae176418f4dcf82de123a67ccaf31a6e03b46604c27984e0c7c6ab827301960ee42ec4c2781d23764047827321d233e48148dcb02c6309c6e788fc99f303a413990e91bb2023467c816782ce015267ccdd901d209cc8748f9f1e16023402a831f0bae09cc874888b110a0bec0748dd921f223f419f827302de058c046889911e610fc19a8cf89bb30c7c6ebcd571d6209cc11e84f90bb1374e69980f118a525be13982f9063510e61398c27018d0216139808512dd00f601e843890cf219c43783a110d1373e19c803e92e309cc4b84dcb86860f6244dc5110a26176244cce1d1a6a03b465f484991362264424844d1095226622c88989137213444e844f1135324617d8c909b270fdc41c80169aaf144c17e8fc699f302148b48c27064a10fa648c0df022d25c604480c691f712ac1a38f831e3123de20888fb11ed25be11e84cd00d9037e8d580de91f7115c229872691ef1ca43d984550f4d23ce47988fb12e223dc4b7488b85ee2216139831a907320e4445888507d22242445c3e707ca222a41cc82f105a0f8c41c4c3786663d02613c08d1bb109f613e90a31d712e8e02c85ee95af042434e91588d5b373c67c86ad15ad265e0868fc51c461f02356c027132e005c5d18dcb0d5a25cc6e9833f1b992e8e4cb8017004e2e8c0868ed5017e0ce46e64a01865e30ec1bd83471ebd265e61b8dcb14020ce44cb4a01877a28044ff91e115e5265e6e68027077a309c6ab8c9101f241ec5d183db006a3eac27e85ef103a39dc4cb4d579fc62e8a61bcaf3006e355c61b8c269aaf0ef450089ff23c130de81385ef23062e8a356cad715e6375c35681d91b251ab66eb81df1aae1ab40e28413186d1ab631885f70d59375e70586b51c1211bc6eb4e0ba052309c33485f9006e409c67c4e0987c21ad41988dd70856477c81a84a71d6a199a702c47503a60eb40a0848d091e107c20c8fe90a8630f426f83cb0691027601c809c8a5b14b474f84f3091537fe0868ff69bef059c6b54ded873e43c26f0c65b09b20dd22c7c4090849147e27284530a3d0bce24d85af05e6147c35f858e9b3f060c0fd4d9d8ade0f7a2cbc597060a0fd26c0ccd71f3e3412638d0c318e2434c5aa41c188ea07026b2cd651f2e15a420d84929acb1234247841b082e4642183c16d037a070c18391c882bf0094021415982be00140ac4d3b8a9a3da268acd091ab6345455c4d099a1237c40c98b149a1306540cb8adc8d0b1a140d54c9f89b213541e74c37804a46124b6caf31e8a31da362c6c51a85252e086810b169d251e4a68947072a252a47bc44f11ed23e60868109198d23ce479896d11ea112447c496d88ae11444b648f388b2113422988f28d8b104c671469b892e12e62c584b90d361b125d9c0fd1b012b9e12b82490339285e556802f008a352c69d902913e207140ec81df15ee2ddc67b8ce7006a079c09e8193004a3e8c55e85fd0c5618e40ab829b035528560f38fa3038e3cba34ac4b10d29045607983c920423f4408a896b1e0a4012022cdf71b3e30dc0228dff142a285c1de91e11c11038e142883c80bf12ac253818d087d01160228de11b3e30dc6fb8e09205207140ef81d917662b9c6b28d9d193e00d4071813d1f92381402f8e0b03ca178a64fcd9f186e041c0888c9e808b2ecc5738d9f186e342401c810d029a17fc76886651f0e37b4013832f1bee3824022837b20520dac0ef80b70776078402990cd012d327e7768c9e9bab0f248bc4dd1a1723a6a6cfcae71766367c64f8fe31a11) (ReplayFast.packedGroup 6 0x27c4443854919521cea443c345068621ec780848e910b2dcc2088873068a268c4d0848b10e221ec5b38b77061e2d92441c88303be2dca441c87316e622045bb8b65061e2d9c85a8b6c91030d144d189a110f6123a40bd033102d21ce4398b7290ff099c49c487393462684439873516ca21fc5b381cd03922d847028b6290ff00544f88b6c90fb21c4247487383c221cc1a189a3134232a45b6487b8aba15a461e487396da15241928b6906520c9c4d189a110e6077c8ef8d6516ea10ec5b8842d0ee521ce43d80f901fe2d9c3bc88730e920d1411c8241049213242818293092221f43ad487b864a2da419483271346268478d8fd316de0e2c8a28b6a90e70ad415b887f0e6915265b38b7710e62dcc5b68b65063e0c3c43d8549056e21fe37a81df01fe2d841138b328a9321ec5b38b7716ca0c3c18f887316da2dcc2a4875b05561bd443ec1d901f243922a4cb6716ee2d94187831f0e9221ec4398b7303be076486683030a9121ee5b38b7716ca0c3c18f887316da1cd415c82b505521bd43a4875b01f240a405a816d0a9315243bb487396ee2d9c5b2831f061e1de2438c5650aee30f2437cae71ea521b627f823c90d7064c012867090d317ec40648678a7e3bba42fc2570492068a42ec3fd2079066e209901282ff05fc101819a824f0e8c093484f85f60472296c46f0a5921267f4848e8d8f03cc2f143078222442483641f192c241b20f7c1830d8e068a06ec1c510922bcc0e481cd19e6338c554885d1812008c5b980350062015407480dd1a8606648298d370bde42cc73b86bf101a018c6a4847b1db10376554885d18122dcc01a80dd1a9220342ff8ed11eb20cfc69740dd806201540a0847b1df607c40f78f3b060e348c83b8f7b01ba0412183c47b16e60274427830690bb40a469b4859a0da04440318ff0909f03e469b4849909e33cc0e3884919c5215e3539052909f071482886bf1092338c5b9802d1552064c69b8923002a414c48b85ef022239dc69f880d2351212685a8d36908b17f4421c61901ad20f61e2834884d7106c135848e906f0d1c7d88fd68d7f31ac05486bf18ce31dc0e68c6d106e31a423a81c510791afe05481c5106e31a435f8c7518ee210623a83ad11c63e7c20e82ff0c66124235fca7d004e31ac0cc883718d202a40e2884118da073463b8c6708ea0eb40a08f690a9a41dc35f8b4a908320dc63480a9038a31dc23a883da18231ca41cc475075a05047b48543091d1afe35f8c6e906f31ac05481c918da07140e38c670062248c63948318962066485640a9969602a453e46359ee2404a054cc770c6a31d46358199004e00d482985ef1cee203463c8fa300b631cc2378c6903ca3e840ec80a88d7f414c2fd86be8d8f09240fd41ad83d206b2360c1df205118d65a5863518ce00c419d8c6f14fa009c01b8c6b0d7e17f42ff86391da2011c0c88c77083a077c8228ee502ee31e47ec8c688d7f31ac7b58e791d1a31a40f28efb18f11a9e2fd805a8cef3bcc670463594fa18d419d8c6e8ce300d482985fb1d1518d601b8c6b032600940238b4b0bde43ec73b866118d20cc473c880d085607948b18c788aaf00dc880804684d7159426f4127824e16ac13540c1874e01c40608eab1f7d14862e88666898709b41d384e30aad12f613d852e84eb09d427c8f5b21990d8625e84c306c1100e09183e50a4219c420140b589f2433a057c0b5015d18ce16690028bd3072481c45e3805e34622d3c197211504d685481348b1b16547834537876a178226ec5890ced037e06f89eb0442284226dc253048e068c7d3419f92b225ec4ae40df89b6283c4c4833f01be119426782470a62067c0e28a0714223dbc23a846f0a6d037e12a84dd09b6283c19d833f1e82280c0cf8989140a16345058f870cd2181406f458d940a091c12a858d0196204a2c6c4cf04a2137412a821f06e20dd47be83bd022e0fca26dc14b09b6133c22284250826476c129814b048e0674128821f043a235c4698a110b1a27ec8e789ff05360c6c470458d9422476c129814b048e067410e88d3043e235c0cf814b03c227fc1428911054a274c0798846833f2844123814b04a616340cf8a0f23b6169c4e9866d13f6094c1288255043e275c4d581f3022e042445488a7035222aa2d3d1a3140d1636508866d13f616340e586ad2236281a2c6ca110cda094c12889890a6e07cc2378e910bc641242544537942627ec4d58537006a3a222a4c5a70ef5037e4d5825104aa087c111805313ae037c7f089d28a6f474c50991d71355148e6af825304a2091c12a8995032a261a272c32707b60dda25cc54f1879126e8dc832288af123c2134439a32a43021d8c2fd0baa0c82046ce770c0d02160428e0f011a0ec21d9d0d720b10ec616782d100a90bd61a1802080db0f0c1df806c84e72b9c190408584e6021412b831a84d714dc1f382f520b90996155905882c71bcc37b87070df61c0c27383a10b623822047c6c121a902164b88085011e0c7c0b185d707bd058e042896f184e0c7c2d28e0f2052058c047888505d2355c44583df10d222446fb853b0871058e0428c27110a0bec174896f1aae222c0478273223e0f7c1ec902921d20efc0b78df7063e052c2d285d708ae032c1c98163107a2104423884d1096114c25c416382c60bcc135886f1146227444a853b08aa)))) (q (q (ReplayFast.packedGroup 6 0x7248af483d864e20f2420c1d1108105fe22c817e902f09b46f642b3856624d22dbc5b712f11d0e05d8742876309ec1d844bd89e612f23bcc2fd22b50ae62a882b88083008c8654001800201022f3c1cb0bcd135e26b8eda871309341c4477780463bfa3a7c0251e211d0e0158fba8e7703ac78e4715839a41a215cc16f05720b32387c329064a1114103843f0f59053e0a787230e2e055438a42b98e1e09ec0b785a907620ae2398c3b523b91c3e2e187308b93044435f422b80ea08aa2e0c01d068603943a987650e021e0c5f9870e85731edc2e087a085530aa437682ab0e650aa615c82a90de516ae1a2834304b60bdc25c45a982de17242d485ab0f3517263da85b50f3d0346193850506ed01c6068874b00e21b5a2e2c5c90b8917362e487708b8705bc2e1873a8b9317242e685b70f4117163bd85b50ee9170e2e285c30f351cee3da85cd0f3d16c62d887b28e730be48c6423391ee275a0a8c329003e00541918421046605ca0a7c739029e05443a747358ef21cc60b787750b821dc2397c3450652123c24581dd0aad1ace27e8370872f0e5c3c445c98f6e16e43cd45c7867e39fa122c2450b8e1eca0fcc30903f10a96152877488a31eb422987a2840f081c22887b28897111c22587268b8f172c3cd45bd8a2614f461e455789ea1092297c5c70f4111462288726899f091c267852e8a9310b435944af8e4e054c3a942cd859a1e743cf85bb0f350b3616687b50b8e1ee2166c5c10b7a1eca152c7770b8e1dc2122c5cd0b921e72103c44d089e1ca20b7c345002a280c103816f063e07848de82d9091d081e501820703b2077c0f0804515ee0c345568ce719ee009c8ec8b76840f280c00a8245176627c41528045068a0c9c885848d091e13ec1bb82070e6e0cfc4b042078416081c2348726854b0914501804504422654192887d144a262452090bb138109160228a03064a2bdc1868d2713d2279c55689eb0a92009c12282a503fa081c44b8e78854b009c1a2873b1c0a0814106872f0aae07da122caf7068a339c0e68193044e1c543988d6b091d05be5018345064e0b3457b89f7132a091410f816f0e6a12342478543008a3af40e689f882df091450189f70eea2654166834503b2011418188170e9205bc38d82030e8607dc17f8eae82df35ac138816f091509161668af70eb626ac122871b00a61d6c37a895d054a37dc3a4424594061d6c4d5804503b21dd41668af706860074101874300a607dc37a80e512ba12bc15282450e9203b410e8ca9198926ae50189f70eea26541668af7068a1cd424785151ad626ac02249f7859a2bdc501834513fe1cd44fb875b008a12343ba910b0a2a08240b5871a93ff280c0ef804503421c6c6af89ff165127de10f8a03068a0c9c39a848f0a86011424687752216423c104824f04be068c38d42cd94060d1400a81e1237a27dc166848e93ef280c00a8045237a03dc0f0873513e22ecc1a2801f03861d6c50281c703521d0c0fb84af10fa08844fb4a05940a33da40bcaf700a60d0c00e86f5056e205c3bc4a0595aa2814612427384ee09ca501ca031b1e2cb40228bed0326282a501cb2d064a38f401b8d4b14060114503831f17da1dd45058199040639b473c833f0bfe3944507ced121d5282e01383251c7a0d142ab86711cdd280e50180451a960c3457b8a07a16a3982502ccc51fc62f6a501ca03140a2bda501c015140618d47304a05808a0c346a54a03808a363c0168b2d1b8e47645f649ff8332065456149fb8e920a9c3ad49eb942e30324ebc7a50e4611643d345158a2a1cd415187488a2b0a7414d8730895f0d1428a825b04be144c0f984ae93a71b3409887209357082438d4995868a10745774989868a41545214987833219c23b4c7790eae0a6c3b448f187460e9447844e789ce14724bdc77f0f0a25c61938325074e0e6c36b90710ef925be27d842092c3391c1ae8c5a92bb1bd43ad82ab0ef11abe1268ec68d130f0c74a4687899a46ea309c28703ae184a048c3d701220f6a335c22300d6423a2bec18d1d42129a25ec5d70979156e1e3908e89830664845442f9f0e3ea43344243880e1a242628243085d105629e84f30ba215f21b0c6a90cf619ac35786870b4a114c2f0855b0aa609bc14c84c106c21054037814b0471160e2a18582927314046f04911869e0dc247dc5c3041a0c5203bc07718a923ae16e8df6823711640a7811a91a709bc167831a91570be416b831a807700ec19b40d180ee01cc36840a981a2048c05448a58dd61bc40a986fc84570e7411548a39d9a44920c6c4a7031a12aa450c40d087e0ca4010489f86ce0dbc79f48978bf6414a109c30f0392084a448c55d09150d8e20f8f9706c64052447c02d202519fe0f68d9a811f023c33f488d805a066a445c3f5072121ce1ee9195068621ca444c195119d20de41b919490e721cc245488788ea075c86048859eaa449a441c24d04920472440c0f9023110e62bd843890e70efc5dc463583aa248a2a4cb730a9226844d1863503c20c7c4438b6c8a9300542a4892316d9152631a89a31342152443d831e8a9322042a44635868a007c00a89a313422dcc31a8b6303b22db44f8888721663fa42a4463590e6220c5b08885111622245b2802d041a081431a487d868a078443e488b838e2d92444cb73068600544d189a116da) (q (ReplayFast.packedGroup 6 0x3843664163868626541f887070df61c0c37c83e3073628ac5168c3d0a86157c35981628487023c0b782450a5e090c19085bc8487090c047816f048a15e418f4243811e05bc122822b002a160484682d900a9087e194896e811f12f4279808f0ba2133c2de82470b8d023e1578243043e14441158329064e15cc2b080df140e094c12385a5068600541c9852b075e0ee44b085db03460fc426d82ef0a461c9c39689d7011d090e10f84f3045610542e285a5084209d41c9852b076a0ebc1dc896115e6090c3d0877b0f6e1dac3ca87b10dce0a9414d829d0262086c050875911d61cb4140c20d0301090e2ed89610a160a0414f87610efe1e5c3c4879905e214ec1a584f1088e125c12186c30b150a7e1a183f1011e0fa41f189e7094a1e2c36c8131092e111c6a2408f9cce125c3b986df02621d8c04784048503142c3cd87650f4a1e0c370878f0f56086c29d84f1080e02841f186a084eb17142d2822b082a13cc1a1899507e2173478385350dde09d414086ad002e0bbc4f389d7053e08343db42ef8f361dc41068720853f0e444f383e3041a1e3a140c343003a087c07284f30dde1acc4ca83f1068a1c5c1778281088a1184253853d0e921d6c3ba84971bea0bac14f820d0e310bae17587708eeb1dec14f876a8eb71dd414f87648e931dcc14f87628a7b1c1c4fb86f30e0214f437f47178d9a1c1c37d89f71d9e1be2366ccb301da34a213ac4f30dde08ac210821f003e1b3402982748ddf11ac40a46cd84560ab602982ad15e51736279822b0b8a108410f8511002a157c3a485cd048e14cc235913f0d9a014c0a782ad13d91b36279822b0b8a10842af8749002a091c299846b227e09541a18327003a0f641ba80cb1f29175e6008bf101da30e22e2c22b02de1054377453d85e21a6a252c7b30f310abe2e2816e845708ac29e82af099e1d24123833f21790abe157816f0456144c122832110e20c7a157c22b0a7a144c2e68329064e174c2e8856f0ad215c444b887b11da037c2eb833f0d661b341568489094a1c5c8908053055e1db238bc255002a3b748b344a581be0ca4192846d094a25c489080531ec11b362b7822b0a2615c450c887a8baf005400e8019064a228412381a3040e287c1568489227e148c38c871b05361c5a115c015140a15742b4889713d614442eb821f0e92173412380df141614cc1da83af077209fc8b3875b227e148c39087190e3e1c6c38b871d0d9a275c14d89d30455282e502855d13d61d242b7833f140f091c12a80cb05de289a4f5ca050e1615c44f58a0713fe21ea503c5b10e1528160b7852f02de1bbe2e284bda1ce0cfc25e442186521194210421f843e150c3a446eb8e021bac10186ee94070d0c00e80e5051640ca4ffc24706351c3661e855f0e191d6e27d8329003e005421084250ae212247c7417f84661bc438087030dd622943778ff51d5205fa3a4c51109e630f228ac2d7063d0ab628a875b055a1d1a3a0c7490e2e08043a049fb80e2311a157c2af0de20a7c3a342af855e0a6c37944af895e1e92267c4f30ba2133c2de49f98e421c7c1f2870881ef03dc8de49f78dd61bd4106870093d7096c128887a93d309442d549718e3a1db410087448f771bcc82c87048e270ca4193825504c21582386c52f02dd0c861238251064116be0a7866e8a5f16bc3dd852f0f6d1c2e12285df02dd0fa61f487a112e21c4a1f4c3e90e1a0f8c38543e987ce0fa43c447298e5221fc38b45cd86520c9c2e6473f864e455a272c3430a021392399c52b12c1061619483250309173610e84ff09bd0ab6156873287430e8447b42ef8726265435986d685d71dbc1ca876c853b1dac14e873e854b0bbc175876a848b091415245c58b8a17321cbc3930db623dc85f839687431e741ca8790872f0e841cb49e78ede0f8c3bd49d787221cb2359c3270d65270600a801d1ead16c6127825b063516be2d885b50b5e1e722d8c5b10f3525ee04584fd12f526ae27e85bc92f70c9c1ea83768a5f16bc297496186520c942ed843a87230e441f38708912f097c129887a87230f841f183910e3d1ece1f083e307221e323d6c3e107ce0f8c38883910f251e9e193850506e11da61a28dcf0915054616a8345091e0542103c2070e4a1eac22c87ac88c7118c3b4470f8e1e081c39245db868a005400c801d064a063445084a6836f06dc181446392c227ea228c5110a26176a224c4510f6611443d584490f4911462288447089a1e9a0c2c18508c610fa3bec24d04ba068a36dc8f70db60e941d1879c8db70e4c36d88970dc51b5e3be86d912f61b5a3bec77d12f60e743bf477d8f120e8c3be439f93560e7c3c483a70f2126ae36d86e307361b624cac343064e0c941c58f4101660fd21c8c327064a02cc1c849898686007489280e689c30ca427084e309d610843d344ef89de138c3aa439f873e0e743ce497b87320e5436d478183ee0bfc1d6473583062b9c0fd45c38b861cd22d4c2b90b521ef23a8c44708261b7c3c0875100ea305a4bcc2eb0ca525c61f2879492c30ac4150874692bb097412580ca91f709a417582a111f50c5617582a10629255e3d2844f0f45155e19485568e1f1c3c10384590f5524d6011895689af0efc26b438984aa0e222d5c2fd0b5523de1c9897a912f0e844b8461388ea184a43ac02710e92246239889090fb) (ReplayFast.packedGroup 6 0x1b6c17e816302a2081c0fa844506520c9c1af80730e0a1c0c38084e70d520d8433d86fd0a0623b475382990f7501ce16680730dc61b8427386e50d5219ec371816f06520c9c27683610dba099428188ed0da5081e0a8807105fa023c0b180750db601dc1a183d700320cfc14f41f5867e311a0a8c08f00ea1b6c03b834307ae00641a28053091e032e19f8e42811f023c03a8077059a05bc00c807105fa144c1a2801f002a007413c8ef702a2081c19f80cb04aa08a404d82bf046a070c61e859103e908a603882fd1dee03f40a8408f80e20bf400a808f1dee054484f8207802a007446982d50135054600c833f0191023e038801902a20d1403b848b00ea11a404786db06860f5c17e816311a6014c19f89fb0dd6378a0a8c0750db6006419f80770686049e1eb8e42811f01d436d807706860f5c00c807105fa0d142478163067e023c6f487830e6e07fc3a24075876201c200cc07700e2081c03a831d05fa0c6c137827706860f5c00a801d00320c9412588a10e1e3bdc0b1811b00a6049c126834503a20c0c0f98c91095208ac2e0412786860ca4193801d064619bc28388a511da039444c411ba2260c8c2d7407580ea005400e811b01fa026a08dc075024e005404482cf00a901d614c820700e201dc1a2834307ae08a42d285d5063208cc16a82d100ea1ed43dc873d0eae08ac08d872b030a068c0c184a880eb0b4416185d50b4a0d0c1eb82990616138411f82430eaa396462b809f00ea054483e86e2848716941a183d705320e5c121874d0ea61d1c11585390b2a396472a8c571a6e130c04f873b064625ac66042439f7e1aa433d8558847f1e1447b874b0eba0ecc7df423380e2081c11485d500ee0d0c1eb8233214e0c8a119c09f1cb108ae72c8df30962397a114c07702de0ec4166420780e20bf403b83450452123c1d882fd0686005400c801d064a234c0f081d900a60f5c77b831b0606026c12580e51142081c44c86f10d961bdc03a8c5484530d1413b81a1091e077418d4163802a007404c81271e25023e8d291a7189902161268f2480e301dc1a185a9068a17642888085011e058c29585290e661cbc2108071043a0afc25c407180ee1cbc28883450686007c00a807104fe0684129817b187a0b042a74071824e01dc1a28343003e00540bc82290cde053c16a82c1114a153c03889cf187908a600f801502f2087c3a8844b0f55087e4ab872282c7021403b85a90bb20d0c1eb808f068a265436b919700ee023c093827b0a2216a400f801508ca11ac293823f024e058c03b83450686007c00a81791aea053c45282c100e2153c4e58c3c82c7007c00a82db05a20b540a78d74824f005400e8ee8811f14442d483450686005400e83250772032447e834104aa149c61e854f057e0b0c04d408580ee16a42ec808507723c9a042c07706860f5c2d485d904f60214047810513120bdc18d408f84f6005400e9167013213e42d5831a810b01dc2d485d904f6449400e8015012a0d0c070808f010a1bda047c0b504f60d0c2d48327064a01c418d825904a2222c2d586d70a52175a042c6e90d961bec38381270e0901de047816300ee087427f85bd0e1609bc169821f06360d0c193832504b20bec042888b0775087e047807709fe08742de870b1e7208ac1218163067e087c00a801f045205dc169826f1d62258404f85a5218e0dac32485830a6a262418d88ab11320ba437587010dfe1a6c383422980ee023c27f821d0b7a1c2c1218163045608ca03bc08f02c60cfc115807704ea0a74385822913550a7610f801f002a068442f817b05ae3d4a13ac163011e01dc1db84fd067e08ac10f809f003e0054193801d02f219bc0a782750b7a1c2c16b8053012616c4386837680ef023c1218163067e08ac10f809f003e005400e8077046605e4337814f05ae014c04d8dcb114a22645018ef700e23182119c33f0652005419382770342217c0d184db04be158418d409f86520c942248ebf046501de047870b02c60cfc03b809f0b7a08a612382530345027e03b822b0486058c19f821f011e0d0c00f8015003a15b42b581a10efa217c0bd80531e0a026c8198eb91132045c37487010e061b2c37886f70dea1bec03a809e80ef023c121917f0e1608ac0b1833f06520c9c13a85bd0ac215ac6f8821f003e00540bc866f029e0d0c00e8053013627dc44c80e5045225c403b874084eb058c19f822b147d058e047816309fa09d4121856b09fe005400e829d01320a94029829f93f60a7a152c16309fe13f400a808f04ea090c2b584fb003e05ec6ba801502c613ec27f801d09fa0a7404c808f04ea08ac1528b0d055b34bc05c8c4c854b1b4436781550db90a7e37b86cb0de201d4623429d82c613fc11584fd048615b47938015003a03248378f33013618cc1564275864e0c941cb88f70db61e741ca90710f21058e0478327064a058c38585bd04aa091c7a0827501960e7a13ac22b146109161a28343232d058e1a28343232e023c12185d3132a08ac0b182d9048a0d0c4ca83f11e860fa47244245873e25ec1cb83a082c7023c22282430ba626540b18245073e23f483787131ded09161a182430ba626541f8824507d20bec76282750abe15cc4ff8c3d04c2213a13ac015003a1acc04a8eb113f509161a18329064e00745158a2d0ac230f47a180170abe))) (q (ReplayFast.packedGroup 6 0xca41938325013e01c4293852b003a1774476807320e2022c03a82eb04d2023c00a878f0f261e2c4bc875e802b023c03b80190b86027c038852708a2005400f8345091600740398091187a14d4192852b064e41c4045807505d60ca42ee88ed088a169405084bb0d2e1a7c33d85ed01460e541ad85530f3d028e3c388fb0eb902863c183950f35023e00c8325013e01dc2e180710a560c9c0399071011601d4175801d05de083404783950f1d01ce00c80770b86177400e809f00e214ac2938345003e122c2288015064e0c9403a8091187a01cc2c9838b0dad024606f913f238d01d604f80770032170c038852b068a007c24583431462049c039c32900ee00642e1809f00e2149c19385dd11da14ac1a2801f091611441a1837106ea02442b3807515e5007603b872b003e1c8c275801d0e12006438d809f0b8601c42958527068a122c2d2834306520c9c2ee846111da01cc39287190e3e1434203821b0a720a8457990f70d7613141a5871d06e2478c1ba401d813e01dc00c85c300e214ac2938345003e122c228834306520c9c1928107003a177447680d10716028c050872b0e3227e438e82a114760dc41ba856715e5028e07380d1003a027c03b80190b8601c42958345003e122c3b6877101160f9436a839d1c91028600e809f00ee00642e180710a56149c1a183270146028404740a384d2039c05180d1065201dc00c85c3013e01c429383270bba23b423084510b4a037c61e85350202086c08982a1021e0c5427590ec821f0bb400f80770032170c2d28797021e1e8a089c2ed00ee00642e185a50f5e1e7c087c1290301040617680a3068a007c03b848b0032170c2d287610ec604a41f28a390301039e04f80770032170c038852b064e0c94068838b0652149c2ee88ed003e1e3c3b787930e3e1e2c3af820d05da09a432940d1803201dc2e185dd020e027c038852b0a4e11441a18327064a0fcc2c98f4104aa30f200ec0d106b2041c04f80770032170c038852b0a4e0d1400f848b08a216941a18329064e007419285dd07ae118447680e7146e28d46608c3d0b260e2c72a878f0ede1c7c3c6810f0216044c14040d186b2041c1bd809f00ee00642e180710a560d1400f848b06860c941eb83f31c8638dc1be8e5481570e54201408b813e01dc00c85c300e214ac2938343064e0dc41ba808b07b5027e12280770032170c228801f06520c942f085dd0a5202ac04f843f0876094c2c88c3c815701dc00c85c3048a0d0c29b83d7068a007c2458e58813f087c22587ab08aa1c9200fc01f08ca01c2047c783041a1db203ac01900ee118a00fc0770032170c00f85570bc1007e00f807180ee00642f085c2803f091403b80190b8614a4210834503be123a00cc01900ee0d14047807100ea431c055848b00a60cfc00a801f02f6027c0d0811a8157006403a90c700ee014c28083450652007c00a848f08ae196c234817280eb006403883b700ee0ca400a801d00ea14042728093138202ac3b4833f0cb502ae1a28329059e08c422b4075868a01dc24580750572006404785d900e20edc1a183db01560cfc04f8e01002a01540ed81d517ca03063378dbf21fa2c92055c2fd15e602ac060816d05521bcc15388d30de1030617e82b90b4a0d0c1948327003a039447685050de20ad437681b71ea605fa055caf306860ca4193801d056e33e407288ed0a0a1d34368812d1a6d01c603b80750572023c2ec82fd00320d0c00a801d064a01c406084c90a0203441ed837301262704055895d1d8a0d041f985a302023bdc1608299068601bc1ed83450916053c89e819c829f125422284ef0572169400f801502f21ca46c184af096e1a6434b86ab0cf632942aa85390ecd040600a805481a30d1403b801901821404245807100ea0ae404785d905fa014c0688015124603f41b940d1802a007c0bd83251dee0c6c0428277071e053c1cf8d7a818301dc00c8343064e02861b8837501fe0f6a047c01900ee0d0c19384f704f60ed44f4837106ea0f6c080831a80eb006403b83450686007c00a879f00ea1ee427b827b0f6a1cc41da904d06fe175429980710f5e1cac4ca87bd07e2129c232875702f21eb424b87a902a6362a03ac519003201dc1a187b5059a01d41c983b70dca09b4050808f07b6431c060875681431494879844d0e5606143d7408f80ee006403a83b70dca0eac3c9879f0d6217ac0478757218e0344382806f025a205a047c0770a32006403a83ab0f260edc37280a1059a1ed43cf8225011e1c14060c0c10e5611640298077068a123c19f811a818301dc28c82cd00ea0e4c0b785d905fa1ed40c282770f5e113418d82990432052c19f81a0811f09b409680c080eb01dc28c82cd02de176417e87b50032005400e80710eae13a4133807506e61cfc03787a90a3e114c354887f0c8e0a64116814b02a60554395873d04ee014c77b8f9480eb01dc00c879f0a320b340388757064e0c9403a8793071641c41f086e5074e0bcc8704075803214641a1807707b61e7c16680710eae099c274839b0a121ac4341840107c20f94440871080e70c9c19283ef071501c61a190c707b61e9a00cc0750032111403882fd00ee0b3404786db02a2081c13780730f0e1e1437b84e30a3a1aa433d82650eba0afc18d407380e2006403a807706860f5c166816f011e) (q (ReplayFast.packedGroup 6 0x38b225dc0bf097333f456d80b9185512de07c83c320f60f6c2b5919d206512be524810b148d100e0768402895703b41fd840388063c52252c25d071a00f212ac25504a600fc0ed44a394ee2c3405d8aa8890702f4604446b849607ea231c0b90e750f9e49388b907ce24a222cc5fb1eb1115e07887c484630dbc1b38230800300940004171821a35bc7e1817088730f8c08181e1204a10e222ac31f055e253215dcf310575000611381cb0bce0a1407786b70c3e000430d445388220932228c9690b422532227cf6d21be0702185c94f0616113c2e585b912ed113e4aa830a889b121c0ce42b189e60ac2225c34707820efc847848a889311d40e9848e888f238c221c7811b3d0a9e8a882a6887f074c41c407d81f601f2039cd5f00e501c61de8070864f11d41934151868e05421adc41906b510ee1b5916c84d7105c13542138966084a20ac46f047d01d61b880750af90e9639c83a486070f142ad42b19d463b2c0ba420d83321052043c087040b004487f4201840a21e4425820110b508161068205040620fa106c83b041a2152153c30321b61942150c2a105620a9c4a042a1926e0a8449e43a5831a07cc255438f86120c14255430b929e1a2c4b385b312990b9e1c782e708b2224a173c89d08aa2252159c7bf10560e9441a42a385ce2424159893f0546250a0cfc959033e16b42db85bb12b50b9e18585bf12110b9617382e504de1852210c1c7111d105601a8856881f02f476a416f839205ba148c54d0521102e18190db05210006318860b0001101e35682271671101601780f300a9066e0e5802d027a066c1428e2a8807189431186191cee1952200c05310510fe6125831a87df13d429943dd86b21044195417187fa05c2111c2410a0a15d41ee421d8446087412a824722310fa6189873a87cb17ec83643e383c243021ecc1d91a32004c18e43b9821a17221dbd063077e0dd21d8c03907610ed62308812847f0bac11f43b38026346204fc411013d0ec68bd8f72875f00942d3437d8efa217c1be43aba21e0eaa1bbc4fd1eca2ecc1bb43ab993e0f3c2668424874f019c03283ce87430194010439f88261c52131c44f208108ae2548eb503e501de061822b00ee098a1cbc95f0d590e46091812111bd0e3e425884708a621321bfc37f149501de03b84a88347091c12981a323110dfe0e68a5086fb35a40bd437184ae3a8475a436980ee110a1b0c5ef1e690d7e0e98da085db11cc176435b88e2103a1a5c35307150d2623a81d721110d1634e862886870f0c1034329877e0f5a193c0f9078646d41ed84871dc240ca192d0fd1af509de8288276864317bc43a42fd83320bf211dc30d039208ea18ec4752182046a18cc193122d0c5674d810908150c46175858c860300a480c42fd832a299a179c0ed02123a6c142884481af042414280ed01ad0bc6076881e85df04f45c342ed878e0672175c3c708f206720eec1dd21050ba6130825b022e0fe216ec42903550b561e182d485b711d40eb918e85ab03ec30942d381722cfa168c10917e90b3e1de8eeb037211e407f889f20590b362378f6e859342bc2149014858718647f542bf861a1cea15ec56f113642ba15cc1cd119d0ade0f4864a856b338453442af8486011418886ac85532e6c5d68ce117cd0a962438836853f098412d811722b90a762388eb6850307a4670863f093d09fe2ba836884f315ec0818f1a847309bc11c427783ea005a04fc029039a027a13ac039142909b603282698d4a06da04fc0f1013d099e82b8eea84cb00944b9424d88ea07642464245804e00b455b4235846a395a121c30d060108fe82a8e93033908ee07682bc846b041c0849023198508ce0df83ce802b00542414231802a2212116c01510cd08ae00a919a815f00540574115802a0452052c015014908a600a8fae843f00548ea4165802a059210dc0150945086600a907e840f005477e41f5802a402a0edc0151dc506fe00a853e8373005430e4187802a061a0dbc0151f9d06c600a8ffc835b005474341ab802a3b7a0b0c01502c1067600a834880430054010418f816a11b20c4c283050a3df435f4185a11e44520c0c1c9035905fe43e85e922e61afa0bcc1cb0d7105be0f380da82bb1a041ec40db850a04447cd85fd0c3218e40ae80da82c70f1475e415d801606aa0a9c3051d8607ea0a8cd3b0385053e79681b0824f153414a412590fa1afa08fc60b0005046e23a8848822703bc42c410f8396470a080c2fd0ba6199a073c5950af903467b18d0081630ef47af40ad83d2064c0e38676814f029c45688bb0406230a053c0a71152081445940a78402083445f40a3823e04a409281210f9d028607f90290786020a04fc22722760572041c01500ca00bc7e880e10d4a047444180a7015a02c47cc8093037208ea03ed01f059245d2001c083000601f2048c2dd1eb9023e07a83c300ca40cc1ed408b910646dc08e4077802a06240c7802080eb00547a585450b3d01ce5938195158101c600a83491e3e3bac5de401f9abe37e40cc81971ab900760df88dd1f21006619f8372802b005403b80190b860d140c285e108d645bc254801d00ee00642e180150bc20dfc1a183d7068a007c2458e5e803b01dc00c85c3002a17841bf834307ae11ac0c88345003e122c1928e591c6e2c5c0139094802b007c03b80190b86) (ReplayFast.packedGroup 6 0x2b12286c55f0ac207ac258804d0ada159c5598bb3236a14322b3c30d0ace42da2b6c10d02122aec53f856b864e06e22b3c1c5039240a4557850d078606aa2b0cab109ee12f40f68d5d0432353a2afc1a10646157c2b084b1032a454a2b0c55f0646068420985610ace2b8c0cb84f7119a07b48a745678826071481480c915c60d240cb87e68ac3104c01681a10d5a000c5718c330692065c07f8ed50fce211c8378ef70721157e6b08abf009b02fc6af804d1019156e6518c84800700b405d80f1044e0d74195865d000515660f58193101a0c340e6900e8aaf04346ff8fc30f8115566268cb91fc62c322a1c1ed09ed14d65488ca314ed146e5428ca314d9143653f8ca314cd13de01a86a721d5063e01a818e87530ffc1d4418f831e203226cc1411df23f040bb448181da13da22ecf1f0461116601a880d017e00940c98f7e831f283c2ff417f82121d0c046805c823f03c4113811f02f1013602685fe82f7425c35e8ff2824b05fc0068b6d1a5233fc0bd80311546203401385fd08b219c431c8c0303223c346878d371f3e10747ea80f3024a33b20bdccff19ba21ac551400d82fe0cec00640d19e9a08b478d400d801a2da45b28b6b149200dc0bd8b6b16d2292401b80d082f72dbc7b18f871666198c3349029014218e42fc8bc116c242d40e8850c81a326844d183bd01a22ccc8f08b7281a30ef40ce8f590be218e45b9827904320c9c28640819e9a3c6c27e881d03f100360068aa119fa346c013880d0ce221ac2ff819119b6199485a8331085634bc0ef841d2052063c0ba400d801a00bc81480ff04aa020405086bf01a205ec22e8a9f10d6348c0ef8cd882f72a944358cdf1f3e34fa068ccfb07623402040c3bd1dd647846828d23077a00e402c8e8d0bde17f45548bc10c72338c85a8542801b003428d808108b22a7c22e8aa4810333ec0688a9a801b12541de819d001a3d341ed84fd037e20741ba81f909b215bc2408f05010214d45324081810200e402c85ef1eb22aa2006c3bd01d2013c08180f900a61afc0068a6517f62ff4013880d0ce221ac2fe819117ee302431c841d1faa21f45fc400d80c60034040ca9f08b233ea006c35d005600e402c85ef0c0e195c7ac808106562a6c54e8225044e10447468a9702f600342fe455380560d7403188db065514d65fd886b17ed146e5fd8bff08ba30120fcc1f907e511768bd8e8c85df1af4406407b817a0d7403180ef00f63e74764417f82fe34d45b68aa30a9a33fa0bfc2ef16e22a9c22e806f02fd11765b88aa7006a34b46038f5910d2340a177c45d205203fc1778b6516e6077c0ec8b610a562d8a177c1c505de20c455481df03b22a5c2958a9885df071454d8d051b020764209819705de33a222ec45d16ca2dac5998a49004e0d7405e8f510be218e432c832b16e6104c5b08031216a077c27c90b30a19117629a854d0a6a154c0f584b1092a2a84532835d0056117454b90b503be13e454e81f715320724483445d896214ac22e8a990a36076423a8f8b1559154e55480dd106114d667e8a9b17f600d40118f5906ba17c42f786591cee3414195805b082607940f68cd711c633a20bfd0291a06203443585fd0cde18e40e8853502fe33c22a7cb2510d62f922a6c1990a93009c3384459806a1164406445d832a104c22e865f065507e60fc83f083bb10740ee429da02a0bb414e819c888f111c0e742c7858e110c0b944218c5210822a2d1cd1169150e06e9029022a0744679896d0d4514f61e1853c8a7f30bc0508c968a7b03e41ed453b82124042295c1950a5514e652881eb15e914de0118f29009514d66898f0d180d14be0e890b285b705040e9847505b612442ba8f5a8a5704f40e38a1c8a5307ac293c1e71b8914965c080ad1729132626481eb03ce3702291cbd103d22e52199c5951e1212b41a383331ebd147e0d088ce8a3b147405f80bd1815147662780b91a61146688a83d688d711ac7c74513a16a11ec103814103a2441c0a8450d96ce1afc43e8b628a17076452645098d8e023a283c1ed1f6604f44f9450388ea076424844f9875a238c0d582ff1ef513de142814f8212210c2fe8fbd0012001c0a744f5850e2a94546810914b113c65768aa301da2a2a277c99302c513b60ec8ae2899706741df8375099614047bb42a581fe0a9481444eb8b2a129a274cd2b02263432273cfe3195d066e0cb819a89cb36d41428cc082c70bb412681630355138e0838dd489c303fc78244db863e0abc40543099c0607b46cc403b861200ea267c1091f9112ee0dc82eb08ee3adc83d4301a0560c0219bc4a1066d0cf63a7860f0d1d0c2607c83c30c120e1c6a9800f1dd63fbc5de403b870e0ef417491a1213a0cf40ce8ecd061200ec08b825d20c90b4e05f82d2895f00940118c18890713f440e414d877205321aacbb30d590d2668280bf1bd10b8e25d84b9017a2fea156c355071a0f2c0704287877212ba134c2ad017e120a0ebc3c904d1047e08f863a8387075c23a90c4828b473c0eb847506920a1c0e1801b028a051c0fd909104b60924182917d0aee0b8c24842fb9206014c42a42f785ee0bec88841118c0a461a06ac0ef0222018c81e862101a913265cd81e917cd06161df8184827f07ac01c8548812b3e644888094807b00f41aa813e898b079c0f58db6898703c43e044bd804e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e47e48507038a0a0c8598011203d078e07c824102ce1ab20dac1b5031e15846b041b5899603e424a8ab114ce07ac0f181b48247048c3fe41e3a36a2afa0dacab115660c3407887c90f86047e84882f907f102be001811f005e03fc10e82b5015e009405f850d1a22054e07f806f13aa12f427b853f03da0ef47a6845d190902be001811f005e03fc10e82b52052071425f80af176618d40a981091521054e7e48ad0815f40a40e2802f01fe0874057898102a6043454683bd1e9a478422e81e282a73f2454885e3150102be0f59029038a00bc07f821d092a04247fb8fc90c023bd40a98349015e02dc8d8415395e6178c56340af8212071418680ed1e2a01fc1ce81f702a606d44168071015e0e3225fd029038a2a0c0848fc909da2b1215ac2b5031e02fc22c8c7c856b03fc01782b517662afa15acab114fe04247fb86011dea17f430c8ab309f2035c78a80b7155e0fec8d880711575047e08f84e1056a02fc28684bf097a0d7430882a904f2325a15ac1030192142c2808a6302123fdc53b85fd0c720f6415a450183d6040c24a80bb09fe2a440f083d903ee2a040e387ee89ff042407587bf02a61f0a270c4ff1562299c53f81eb02fd047e28084e1017e143408f86ac8a1b009401a81931f01047e08f84bf897e2fba08fc0df017e03c47ee8fe313aa325c64d835d023e058c64244e1892a13843568a6d150a14e40bf44e189c202ec078850b06920c34026835d021a047c5468a9104322a02285c4bf150513865358a6303d60734186810901da13847e48fdf14d20ffc282c47503b23e2c53d4501899613e427fc18f181e158415444f995662ac41a48a7e8483090427f8505226513861a480bf017629da265c0bf0176299a0b3c0bb08ad01fe14c810901da151445182fa8007000c85a807f02ce2e9c5e68bb509622f3c7cf84f901f22e548a48b5482cf01fc85a849502ce2eb45dd8a5b017e2f947cf81df01f203fc21f80c903ee2e6c264850082cf01fc85a849502ce12c42708f9f01d203e407f80c9048a10fc0fb84cb03d21ffa265cb37149a132c5a744e182ce12c485a84e115e62e7452e830d03d2066405f8f51042b3c8410a44e19e0a03a407c80ff048a2d1c52e8b5d0997018c1ae81990a6d059e85a86ad175e3e7c07480f901fe2d4459c80630e86181c73a80d909f2059a03fc07f09962c2c6f3880d0bfa18642708cb701f23e7c72644e1a16a385485580d7189613846d544cb892a132c07c8f051f3e142c0c78b248a172b8418484f6899742d426581eb031e2bc4547810902fe3fdc53a85fd205218640e880d7159d132e5708c99004e02fc6884349861a0424076804c80ff00c403f834901f242cc7cf81c50a1637a21a4d0b5099640a40e281df0692142e4188b0c899712042aa854d0962143457591491511120656d8c2b1fc6324a03fd0b5092a01fc07c8f051f3e07dc04780c9099607ac0c784a315e6120453b44cb8d5a132c53585431839132e05d80f10cfe1f0a240c0f10f8501fe85a849509023e7c0ef80ff019201fc0f584b1031e146c2658a63017613e40fb8a810a0307243f744cba262328c27c8a6880ff12fc5f78a83097a13dc64b821900fd12fe0848ca314d6009c1718ed4890342d4240902903a20d24258818f15a22bcc8a48a908693326c0848ae30692126e0138ed4890312041548a6b17de009c1718d108903063c29a4459804e3442154cca3193501fe0f6855a809b01fc7fb404387f62b5a001c49500860684001866f175a296c4da8bcd136e064c05f804b0a9e17c431c82a908ea076481480c9168a0d7426587e2800706840018ba714aa2e0425881950a4a2f3c23a821903b2067481483c301920b4c08c8c710fa5000e0d0804d000612c40ca8459205207142958481017e012c2fb8645042e0c3424d8bb303b22e4224dc323138e23d2240c50b14b9116606487eb048b02fc05d8a44800701340d08a4f017e065c209824501922ce43f3835d00060c8c3f186ad0a0215ec0f0849a848b065c81481c5009617c45d7862b03b222345c7404d8342292c5bd80bf1abe12c402585f70c8a2e240268b7d176603243f5404d861a452c10b8b79038a08640d59029170a0f0c59a84631699010e026866f048a2c2c6f38035032600944068e4d0bfa17fc31c8ed119c2010c6d580b903b240a46254245892a091422c848103d614ec25f8ace8a77071c7e4810d02122c742b58a8e897f076423a902914ea05fc54783c3232d12064358b24848b2b8425e84f71bf20c2410c8e00809b013424084bf048a14ac435850d959607648148a6f0a1a42ec57c450d88ea086483b8b09078637fc60a8a88848b120456d8245032e422c48b8de5021206e41938c92897f2adc6ac8d5f0a9112066bd8de910d62c32026c1a1092a157c286848103d612c40ca804d0a5614ec4f88103176600440648567097e0f622b3c1f714d202ec3ef453b832a159c81480ff0a12178c0e2853b1501159e2098567078615b400181ab14d115b60d58ac68acf104c28d830d039a000c8cc90b68903037c0168413090200d40cb84f7097a43ac48b81ed0be2041c084865906560d7429f83bd22ba08648f08c1c890300b424089f102062ecc0088a6b06ba328c1958a830cae41442c28e771fca2b12240c6ad000629ac81480ff0a12178c0e28a830902) (q (ReplayFast.packedGroup 6 0x73c1c6833b177a0aa41a881b6839f0f0c103807d05220cec0788af3216a0aa425e81ce85532b445808275157d0306651807d01822a4425e817f199217bc1de8e77040e474464540c18726032405d807d0786003c83d820712720a440788af3216a03040d0905b0fce104c3f283fb1b110a461ae802b05222c7c0e7cdbb02ab079c27b407d80d6381c6f981cf00fa037c167407d839e37cc1c9814501920cdc19d807d055229ac22c8bee80fb0ef477581b908ee037c1c980f9071a3d3478d8bbd09fa1a041a88d870d0e109c022807d05960ffc40187f7103205546b04337839e37cc00782a91865003e0dc80f907260ef47a68f1b001e13f440e83f1066e0d02163c3fb021a1f5a0e7cae3097a37ea0dbcf8d1da9047605f849a81eb0f0c07a80651dda3df410386a5036e04741448261039d05161c98144822330ec50083470cd204441fa426d879203cc0fa826c85370bac0e7c3c3113e193a0bfc03521d5054e64b84bd1505051605d82e314d503de1c9851d017629e2035c39300d60492070c3ad11c60504163838880d712541c9834901c2073c0f5815303ee03dc001806b083a3e7c0ef90b5092642641ea8243063e0324498892d07461fe207bc145039e07ac07080f702fd054e0a281cf03d6038407b815302ff29c40bf8a8a82a705141a48393000621040354145839e07ac07080f7092a0e4c0a98373028a07dc53880bb06ba03243fd414582a60d240e780e101ee125423a8145035a2c4c5388aed01e2155a0e7c0e101ee073c2178a6a839f03dc56e815387260d2403580f91f3d03861a480f7176603840e7815315ba2a2c0848ff70bfa18e4566887d15d9054e1c98152839f03841a48bb301ee12548e281d90bc640a40748add03d6073c5458aed157210fc18681cd1fbe42dc1fd84b1162613bc58a40e186920e4c04ac6c7080a0a6c5d981d701070194079802f01060254837910501c10d2607b843903d6115c1c9806b216a2bcc186845d06ce29dc1a480f11522155c1c68b1e88bb42d424a80ff1e0a07dc81481c515e6023c03f8a9088af03dc58b443f820e04240868a8b20462c4a21cc0f715c510be6518a82871b42d407c8f05096e0342148c0bb132d075e5d980f300ca1b1c0eb418f95fe2ad42958ac882a71b0403540f7871a03dc0138393017e063c25e84f71daa07940f6810902a601ac01881df11c642cc64241539bde32546cb83c9035503de1c68393031e13dc0f681531be601ac01880f7055214bc6cd40f78726032401380bf1daa04240c78bef01f203da0a9c027017e3b5408384bd031e054c77690231bdd054e0c78027017e3b5408480df02a63252070c0f300ca0384148912286bf10741af43f99cb21ad471b43a19ef241da134c3931a7e09a42178d22873b0f2c1e6908f20610e361c98124814b02941d041cf80660eb4471814105fe110c0fd81cf03160e8421f438988ea074c1d688e302823e9417f846a836311d40d881ad05f101ee013807a828b421c0a2408381e6020a1bac023202d0d9e13484a2869b468c25d4301a23610e20dac3fd03690be60e98d8c856b0d1c50d429b97661422135c2590711078e135848c836b12cc2e7417b9b2e05ec6ed40a5814a00fa091ceb30b36151c1eb412191de46bc473411f9d7a1232038cf4d06ce01c2069c1071dda0ee2057c125000601ac06980f9078606d408f80af20a20484091880d0a1a17f405c81e28247047c057905102422b2c13a833b15f1048607c8c2b15b6365401a81ed024102be07c84950482048c0f580af0326203428686030172191461c81bb861a073410740af82462bac0578a6e8247032425c8c2b08ae373208fc3c301f227bc08f902901423f4435281231e35047e55b8d59101a17fc76891ad1821034e069802f2052071408f81bb176618d465c84cf1b5906ee0dd886b03d640a40e280ff092a2bac544830d00fe2c342f181f6837740a40e280ff192604247e48d950bc637a208fc0ff18fe2adc7f085fd0c32047c6b38bb31af5047e06b8d510bc635ea069c0d3023e040c0dd8a6f1856203462685fd07b2078e31c8ce1183d06ee0dd81e303d612544c6898f1512042403180eb1fee258c2fe8b090c720ef47a68ce1033a0f6c565847d177a15cc1a681f883772b6c649806301d618440f883591e9a379208fc11f14de30e42ac8c2a823f047c0dd81e3817214320ddc11f03d612545758a89061a0734825807f161207dc1de81ab1619047e56d8c931b9a06ec3a740d398fe304455b81091fc202e4031861101d617f430081f106b217cc30c8ef51aee1ddc06981331e9a0a6c0818d66815f03c4113830d10c2047c429406b824a02bc07c83c300d606d681480a11fa21a9478d8eeb02470b2c348406b81f2033c06481b500d6009405f850d01ee078c82884f703da46d46cd4121856a016c08383010bf903de05f8495097a14fc76a8f1b020e3bc43bc80a280d703240da80f9092a048c035905103ee048453482b514ee041c83980f6824307ac07c80bb0f860be40838121225616143fc80110582015217cd051056a46d4568406b819203e412082f914da0c340e6838d020e04342c28a7300d63d3478d84fd06e90e360f582b5216e29dc53484b30a090be61e180f902ce2bcc193819c824703e424a8a6b0176078c8288ac503da07dc3e18123056b) (ReplayFast.packedGroup 6 0xad40fc80c92301028e1c9811d06e601f408c801108de06747cf83ab01920684748848b03c2028c02ec4f1097a017400b40a387260a2487380a2823b0044237819d023a0a6e1e98053206904761c9801101920344296829b023a0d0214dc46f072603440ce8f9f056a122c2049061084905160d0839301921f2441f80bb0996419c0a2412b87da204a051c0a30f7e04ac414428f88de415475684891d7a473c1d282e084f711bc253848b0bba176422f827b07dd08ce119819c85130acc17388f884ef01f408c839306e6119415982738212043465e41f98afa0dc43334131a0aa067412a9047056904862379055033a0954214411d88de067415a83d123010346166856f01830f6c1db83de813f072455e407d80220e4c04a807d002201ac1c980c901ee027c04483c9035607dc1c9837300d631646fa835d01810226068806b011103460358b18813f00442b5806b00fa004407b80d1023a01ac07c8f9f095e00d48f58f470116317c6fe8d8b0be20b54126835d0be618ac04f8016823b01ac5908ff9160503460088327220d022e01a806b23d63d1c6fe90fb1b79022625e8e56810b11bc0ce83cd0452019436380f30816021203ec07d002211bc0ce83c304520e4c04a805d87260dcc00880c900ba2c4c6e98c5306ba02fc3e5881100a613dc3fa81ff1bdd01761fd810d00ba188c26184bd14e1017673b85e500ba0fac0f28587201101f60088393012a01f2042d123071e022a03ec07d002211bc0ce83c304520214589801704ee02fc4b58db1051235fa042c39301920044237819d07860f2c1e6905507f602240f091cb12d647940428e91023e068468a852d082223c40904089897a2bb2042c46f033a0f0c1e583cd20aa07848e5896b023e068468a87e480fb0044237819d078608a456e84bd1bdd004604481310022022403e806b072602140688af3061a047401780ff205208740e2807103ee334c0fc8dc484df07dc1868a9315a607e60f3807e823b01f40448011010a2bcc186806b01ee047466990ab18c504760358a9314f2042407681330c4a17cc3a140d180fa022400881f9010b0044044807d00d60e4c1e180f9010a3c6c068826f01ee0324579830d04e6028c3e480f1023a29e2139c5d303060fc2137c0f9234601c404740858022022403e806b0726028407b80c904e60c3404280f118be09bc53c408581f20e4c3e480851e860ab429e87cf0f9a439c1cd87d084e70044579426f817e0fec0868d6f1f8604e20fcc06b15e6334c1688e6680230044044813180d6397a097c0eb198504b61c9837306ba1f2a060c4c50ff50046044807d00d642d40818011005e40a431a81f701823c6c2b982d7025e0c4c1ff85271261030600880c1011201f40178635020642d4035811903aa04b2097c06b04de02fc597412d83ee01ac0988823117a0fec0968d8b16420a246de40c1a052040c3278f7d014246cc1b7828f1e3500460818089072600441de80c0802300441c98103019201ac04480f7216a01f408c81d50f7e04bc3ea81f904e61f4c3ed820318c613fc66941f980d615cc1ef82c706b2317c6658611164104be09787d681f731940758cd480230e4c04480fb2366040c0fc86af109e44ac2c282c10022248a0fcc07d00d6022407b905123660e4c06481f884df364459782891b9107e60fb806b02621fe41898e69097a2cba098c06b03ce2b4c25e8dbc825702dc098812a81f746cc07d83c301010756084810d1995030678d8573030607e2044c3930182075414d808905420fdc18f859505ee0c6c137827b0bb23ccc175864885430cdc1a4408980fa03040ea82a907260a6c188826d07460bac2c08243017e0a841ff808915e50a8606081d505520e4c14d831104da0e8c05f8459198902264a8880920de0a4c4a082a10556022443b42a985360754060839304da0aa41fbc31f010a228c2ca83f707ea0d4c61b86c885530a6c0ea80c104da01f41c9831104860e8c27882a910ee014c48e845503fe3f7c54843a381fe0342188c02f062203fc1a8c21d059d0d2618f88a31dcd0aa61ff8b1a85370d2415483490182028405f845905350d2658f81d5018201f41fd810d15e6100c54880a1162d0cde1a1808e866707440a08f05040e03cc0a842d1821212aa041c08f01e6020c02a4289806a0a220eac0c101fa00bc02a81d507260874786807d05a20b3c58b8db521fa360a168c0c101fa00bc02a81d500fa0b4407a83330536042419b81e720be17fc768817e866f12f46dd4333818203f4017805503aa0714786807d163e2b4455f810d1ff2079c09e805d160217f419d862b1cfa2c92168cb17055312f472a429b999212f454840f5878646fc07a8eeb05350a4631381328513064c87d815e8137026c8cf90e882bb0ef40ae412b8fae2304095882e839f3df4050864f04da0f24144889e836f014c3f741839e9a120c78d40c18182315c060807d14ee00d425e817f18ba17bc1de8e772306081c6228c210676079c00782d100ad030603e8393019203041b9835d0176328c40783fb03060cec58b8cc11caa38dc8f4817e8307203c1ff83fb07260d0458b8e59198239547308199079207d419987e30306165c0f940c1994603040db8a91097a05fc66485ef23060cec65741b781820e4c01580bb00fa03e41e191a320f6081c0ce84d308ee))) (q (ReplayFast.packedGroup 6 0x341c7ac8ed50bde0ee473b83c323a206ac67a400f8726010c007809781fe00bc1a8400f8086087c00883930132003c04b86bf015603a4604803500c63d642f885f306ba0dd2055c33b037211dc10f83bd03063c6c7a6815d07e60fc411684fd1d9a166425090b5084e458408b90a308d9025e1c98043043e026400883bd01f2060c01383f3020e103c604400f8086087c1c981b9001e025c05580e90306028c1a040ab8086087c04c80111a0a066460480430132004400786bf017a018c1ae853681470ef4775894907e61664250826b022d02660218011043e2aa203dcbff0226342a021c3930132010c02ec02f017603ec1a0404380220264237803d0d7e0f8c08e805d00860e4c06480d100f5026600880990142028c19d8d3f00221afc1d88d22814700440218d428133017402180970676009c0088268812f00446a1407b802234f4603807b1a250176021801100ba11bc4c18985154e067421482cd1eee10c415a405d80222aa2021c01107261114021805d0142025c05d8340812f1afc045cd0500fb0664013905307ca34fa02ec04300220174237811d007a0f8c1ec8f9f0d7e009c03e819920a617bc73b906d0113337c87e8cee80fb00446808bfb00f61ab202ec0430022009c13480110726010c04480c9088a017428981a106461b1403e819906ce1f9a03ec1190192340417183b90fb10176013801100fa0172044c343004e341403ec1991f5a33ca021c44500220e4c021834080bb00446824043955211bc344811d07c61afc1ec8f9f01762a9454b8a6515322a74209810f01de0d1201ec3c3033900ce07a8336802300cc02e807d002200f45d980f7008604240358b191c4202fc0bf80ed061a0a4201ec03d00ba01f40088393077a00bc07f821d05d24782021c06b1be900f6019805d00fa004401e80ff011100f60358bb30bc604bc05f8027011500ce008803d08de017403e839300663a442458099077a0f141e38bb3049a2bbc02983f700860cec0a282af06ee3a942bf809709e641bc4ae90e320e242940f989470846028c1ff893a814701141018201014e24bc49880ab1259010e1c983f70342028c15783770a5a010a04cc01108de0672019c011007a11bc82a805d00fa0e4c0178bb3033a0bac41e83f700660cec81b8ebc80670bac237819d043e2ecc1c9834100663ab4157852d206a077c0b491af0087345418b403388de41542ca84a70bba07e419a803303b60c0a01ec01108de067402e8bb3005e01f41c9803d0682411407d804301323a42021c01100ba00bc01e8393068203ec237819d176601f4234845f08ca129c2a383cf069e0d4c472850f10262574793822b03b2346407480430242005c18689470412246c48c8395123904861fd8fdd15ae3fe454340fb84aa11bc0ce90550852122c7b78575026100f6008846f033a01745d9802f00fa0e4c05d803d1d222bbc04cc48b00a615041e783a7069e026a01ec3930022017405d833b08de06745d9802f00fa04641d58f9f03be0ccc01e80e9206a08ac2a08335079e0e9c0b28161069e026405b906f1e4e07cc0218273014d010e0a980431bdd02ee237819d005e415407f83bf0bc60874252822b086a3d3c11883de80bb01f402e80bb00d603dc62c806b06ba184458c40f780d6330a05dc0bb020601f402e801100d603ec10c812f01ee308c0aa8c3481ef01ac03e805d0176040c00880fb043204bc1c980c901ee048409683590c2104be5728af515a60724137412da1020c7c157812b86ba201a090c1f7193a323465381e7023f07240db40fb8176040c03e805d00d603dc1c980c902320b1c5908ccb18be005c8558dfc8177017403e806b0726032407d80bb025e316205dc0bb18b103ee035805d002201f407b839301920304040811903aa1efc07d83ff0fad02ee05d812c81030ef404080c18ade0f6c060901a80bb0044237819d20aa01f41c9805d077a20f41b9811f020a07848f28e91206a13ec064812103c6091c1288253238a14c409581f32011048681a8e9108de067482a83930a5a04ac25381f90062068c181411f87260044237819d00ba0ef41b9883d05d6415403e80c9024205140cf818d1cfe13cc123857f03c2047a0c6c46f107a0bac0ce83bd072604ac804818d094e0a3c219824d03e609647a08812833f0e4c0a280c91f3e11bc41e82eb033a415481a848b03c2106c75e8f9307ee0abc12388010a622744095819e828b11bc8f2859509d60fdc23085de82430e4c0648f9f08de06741de837305d60684051852d028a04ac25381f91d2209340f083a5055e3a9409041f989f6163a0a2cf9f03420e4c064846f033a0ef481a848b03c23e4c1fb82af0243051440084f1113230b405f81990fc1028e23791e50b2a0fdc1a084a704f6177c21a85690a66091c20a405d802211bc0ce807d0146017408e810503c24794748845f05690476237829b033901761c9801101460324237819d01a20dcc02e82b5067611841a5881280bb0e4c00880a3019203441b9807d023211bc0ce91e500ba047444883cf06a604843df882d073220aa090c07d04e5047600880a30726032406891e504ee017603e805c81a311bc0ce8393077e034415a833b071604741e883b4823b11bc81a848b00a20482051c01108de067403e8393023a0dcc051810503c2479474890350a5a) (q (ReplayFast.packedGroup 6 0x22e5d9836b01fe40a47cf8d9d07be14540d082af0116007c41f83911159022e086882923262302021c05100860cfc04886bf0116350a048c03f014234da021c051004e0cfc0218091015637ec6648e63033235e2055c119067e00fc0868af3013a02ec06180ab01fe3962061cd6f0bfe3b4401380351d2e422c82d8d60815706847008ccf1abe0bc204ecd6f0bfa1864013809d2116066488e409d9c02333c0b78dbe8123014419f803f014239546b785ff1da201660138e591e1e37ca021c051007e00bc07e914d1e1a01540218dfb1b1243f46dd40438086009c1b5843b012202dc8f54043806a35bc2ff8ed100850146028803f00b20214589846f033a327c01f8bb306720cfc02f816d0a8e0f3c2668add013a2a2c576816f159902760ec90ef049902165d9802f080a077c0424059976611bc1b5803d067e03fc7cf83d91b3a0c7c02c8aa515362a7435f816f153101660d0811900b20abc0848829115a03b41cb407b9d223ab481a405180a22c5a02cc119151a2a0c54a83b907fa0c4c4604051807e03fc79b803306722a44554803f06d603fc81683df238200bc580810920ae0dac74d809d0bfe1994197904106f610ac2548eb5056a148483583bb01863f2c062818b030e018422d80ed15e500fe007807b00b200fc02880ab08de06e462340ab867211bc0dc8c3f08de009c0dc833f002217bc62a8f35185901ee02c8051007e01ec114800f043e34a40078fe3196501ee19c822908de06e403d8cff1a3a08a419c807b067e009c00885ef1e6a34d203dc0b91fc604c4655403f80f60144007803f1892311c0078c0100b211bc01e811d07c6030461c85d702e2314201fc03f00f6314c01f807b00a2016419c80ab187e009c1dc8917029a17fc7688c2d03323a1462a9045182502ae237819d20aa273461f8c2d00ea3e248008c12807f01ec028802700b202ac19c803f188102ae02c833900a20cfc237803d00f6009c1dc8917023a00fc7cf8c4305fa30a203dc07b00a2003c0558d29001e38fc088c027190102ae007805908de00f46388119019204741f180c1063e02ac05c82af0fa902ae00784e90d7d01ee097807b00a2016408886bf028a018c2378d33022607c468780e9214e02aa097c11100f6014402c812f028b0ce468e412f88de067482a8f890bde277403a8cdd1d0a33fa088c05900a201ec05c8111004e0ce46408e32822311bc097407b80a2009c02c846f20aa00f419c81110d7e0c0401f807b1a3d00fe08e8339067e11bc04e8f890cae00fa088c46f190246b47f1910119590146028811100b211bc0dc8a70822301640288a71001e29bc237803d20aa29cc5318301023a29b41ec8a6b02de29a2028c11100a2003c583821f00b10446028806d00a20164237803d001e2c24544811d07c60f645758adb02de2b2a036c00f160d014602c846f00a20ce403681b915f501b6114821f15460c54545405180b2014403680fb86722bea036c46f067200f45438afd153e018c075811d12c60f64474405180720164237905500a20cfc7c4819d0c522c545518add132201b418a85ff15161994820842b056a47945768075073e2ae203ac1df073901b65898fb915450146196802b08de0cfc7c4809d0cae047401fc03f1b3a0f74166403f88de06741e0859f00ea0ad412c82571d221034036803f00a20bd203ecba32359016607d807d028a04446308137004e00d402385ef1cee30240078c4d067231147f0805907922fd20a9d18306c104460a2807d01f6003c0888d2f0aaa07d46d68e43071a0c946f44111804e0ce40a98e371a6e46b47f181110bdd054e1de8eeb069a054c0aa84e71a4505568c185ef235a3cd46a141539a0a3f8c64d4145801e054c03e80fb001e0cfc69791ad0bde390c8c1833b1c6101f607d814500fa31740138c61026e422c6044137833230ca03ec14501f601f4013800f026d01f603e8d3f147628f47f18cc90242395203ec07d004e320469b407d804e32044ef89e11a863414090807d0d7d0516007814502a70cfc626414581f6009c007833f026f34bc6408e4881470ef4775838703720d34051413190ea00442f7412f9f120c82096c027190233ea07dc0fb160229dc58b899b1332003c586812115220c545544121807a41ec23c84771d6d04468f38cc0821f100445b4101821a04da07dc339001e2c32035c1c900d617ba07bc101074903d665f8db31c3a036c72940ef88de129c75a910c81a72b5454a816f164503468a88127033901ae0f39170808737cc5e08d82802301641a38f88801f01ac0088043001e34e2055ccdd0cfa33fa04cc5950221010e0558043013209340ec903509f64714103847b20aa003c0088aa319fe34d40138163208a105c6998cdd1ef20ee418c4099808602ac12681d9206a13ec23d800f0022111400e81e51546026467f40bb9e1a0cca055c0ab0086003c0088cff19da2a8c69a904521fa3372055c00f002233fc6768aa303ce0266013820c8087003c0088d36801f01ac008800f13c6279402183bd013247846a4409980d600440078043077a06741c98d4904320204193827919ea07dc8a886bf1a0e345c0f382850392014c480404380d600440078d410086028406986bf1a0e2aac013891707620664692833b1a89010e007801100d635041c98c0b0056352455580350a3a) (ReplayFast.packedGroup 6 0x381c682842d004e3b0484a8fe70212043409b8ffb0a7d027603e800f1bd242ec097409b804e06644c38f35122e35242f7810d2306399a04cc09900cd01f6007807d164a0cfc586407d801e026c04e8011067e34bc6f48e4f1c86203485a83bd00fa17f45798c4d0c7203fc08a8f05197221f46d6409d8136003c72c8e011c9a3fec630802302a9026e007809b1c920cfc731409b8196396485a80111a862bcc73580270222026c05080ff1e0a0272065c00f01960cfc85a8af30022003c6f48d2f1c9e044462680a101fe32e4782909b1b5905463018693096607ac24f4149867e217c0ba40bb83a619b423a88dd075a0bfc0fd825f0886092c16d8f7502820c7488180ba8187030c00781491af627d46c180111ff60ef455f8c1719c600ec03e8d70829305440078d75043e05220a8c011067e19bc0a88d5b1b0a153455c4151867e19bc0088ffb077a086413c819d03ee0c9c0a88d6319ca2b0460c8d6d2156320a0a8c15115622acc54b8aaf14fe07ac18681c900fd05462a68cd7181e3f8c63e414d87b60b9488a40c3829a338c0a68abf029a36240078d7b018605820a6c14d002236146ad814902c62ae20a6c011029a358c6c58ce5158235bc01385ff1da205446b9833b00e6414a0a8cd6f0bfe3b4401381491e6a05820a6c14d19ae0534008814902c62a5a0a6c0110292053455d81631ab905360088149029a054429e9103236a15bc7598c0f1836090c18f858907fa254a0a8c11902b6054453f81638a9a058619f866e82b7303c5588027067e022a0a8c1eb1bfe17f430086590cf221740a889c51386299c60d80270a9a19bc15e83dd0591054601780ff17660dac8148d191b3a07146aa80db15ed053600881490056053464083391569053608681111d322ac42fe86030c3219d47f58a7f0a7a15442b781b5158505260078d75015e35f206ac3fd01a905160d0881e823711d40d6883d1ece046a09fd14d15e504d60c981ba823f02e408f413183ce0c340e48abd1206064480e412f8022393a087c4b1067204fc54f410189660c3c499402188ea238c1d681d308921e0424685710aba0a4c018866b004103f67cf81d908ea41e4079c49d1f261242072c637035d035e5d981df018b3e7c05dc03101c100e60f38e790bfe199401c81c9061a2af413189648157132418440a5888e06c2010c8e302821e04010818b03f5026e63089871865026685d8ae281270ff426e4091802234c2044c1011f863ee2041c27f1f2d01de23a81ad198501ae0088af480cf0044595406585320a1406887c680bf076408283b302a100160cc805f000a287202fc1e9096206641088a1d0c860024769405183260094768862d02b62f0201fcd6f0c023bd408683fd020204d405c8c2c8023003c0088051007e0194033806b012e0bac03b846f03ae2ecc74a9055107a0fdc03d805f13b22a84675805921fa336a02fc46f001e020c02f80270332414c2fb85ef0c8a39dc7f0800f190e32840f381c92085017e14a898d15122bac5658059061a0a140d0805f11a9020e0078b0b145e38546d5803500b20c340e48d5f157901de008803f00ce003c04b8e4280d7019c0078011007e025c6f1406780ca003c008803f00ce01ac04a805d18e201dc550854b1a5901de0368027001e39042608e3e80d7003c6978b0d1c92393401384c080cb0cec028405f9abe2c2c0ca8ab680a301940288011007e003c04b82eb00be34bc68d89d913b633f435f846f1766067441e8d0d00f601646758cdb1ed6079c14281c9027a1a1202fc05105d6004401f809700ca003c02f806b00ee020c103407b88f647140ec905500f5020e7218a271452076403dcfff00f501de01f801100d6003c7178011001e32cc6d382f31c2101ae8a6806a80cb0144008803f005e03cc03283c9022a06b413681f500aa039423b82c5012625740a480a480a3004401f800f00ce01446978d2b1a3611bc04a8bb30d7e3434550816f0cfa33ac05d8cda80a3014403b803f017611ec008800f1c5e003c583867d1ae901de0288011007e003c03580771c5e003c0088c71007e01ac74c85fd0c32020c6d4801701ae32d2041c011007e01ac041800f196605bc6d34083801e384203bc02f010501ae0078bb31e1a36b46bd90fd1619019e028805f8022003c6f14051802200fc0079029014201747248b0d1a5e37a465c80272116064c6bd81d1216a36b40b78af280870c7c157810e802300fc0218fb500a211bc114833f0672099c10f82ed033a00bc5d9903700b2017c01380671abe414c2f78e77002232ac7f08d1c80cf009c67f8c951a2a35e202fc2ed043e0ce419f8add15722a8c68a8aed15f60c340e6803901322af403d81d9159901668478aee80a3010c01f8ffb00be0cfc028805900ce357c0138d371af23302033cffb1be5016601f805100be0cfc7fd80bb1e1a2bcc6f98cc100b201ac6da405f807e3fec58b4051805e3ed40798065079206b41368055201a03947758f19058a0db47994043807e01440138043005e2ecc0428119067e017c1b580ff07b2022c7cf83df0136018403380891a01019e35f83b9060e245c6af8397031233a202fc46f033a00bc82a8c9f01222bbc0ef8221206a08cc033836506a608bc19c805f06e2148403b83ba812311bc0ce8bb3005e0eac748848b0466019c1b280530135)))) (q (q (ReplayFast.packedGroup 6 0x53203bc06900da005409e8ce1038e18ec31e862d0c0639f44068aa7067609d454f406d80da018400a814b00d202bc03b854d021d01de0308015029601a4057807700fe0ce4690407f80c200540a58069067e02ba03bc06d00c200540a58069015e3a342ff8ed11d0a0cfc553406d80c200540a58069015e019c54d8ce904320764680902917f601b419f8d0280db0054030814b015e1a3419c812c80d30184036801100d2019c00a8cf51a0e08640ec9029181611d44f2814b0602123c68b803f0ade3acc0e68227121a244c6a685b5121d01b6007809080d300540088aab21fa341a030c06115ba0184034801116320cfc0438b1480d301b4030c01100c201a400a833f067221ac6f8868d1bb501a600a800f10d6378a030c0151bea064c030802500ce43f484589171b6e395c084807680c301840088d3880c3018467f4067802a00440338df31cbe07ac58b850d101a17f430186390c8a33846da8d37017204d409f8c5680cf01a419c807f15c601fc044806700d242ec19f8b2481132c0403fc011002a01fc6ef8e3b032607ac286880d0bfa180c31c864519c2368c69180b9037604fc622407f80fe01a404d833f1c0101fe00a8025002201fc030808902a639aa044c015032600940088e672116352203fc33f00d300540a5800f1c8600440578e4e80c321ac00a404d81e6231a022c1511bfd00fe7c9849d0a050056061803100c2077c7cf82210022013401f90b5205242cc1c4833f00ae0c7c04c8069008a023400a809e808b02744c54015807e15d403481df0442026402b8011006240a485a838903ee0cfc85984df00fe029400a8a6b15be2a6c572804501aa2a0a00ac011007e077c1108057013215d426f80a5216a0cfc0189029071207dc034807f063e42cc00a808901a5029626b883c802b3e7c1e9801480ff015c18f86ad15e214e457b8a9d096a0abc499406983be088401f8099216a015c18f8011006240a419f90b31f3e01fc0348af7014a023404f83d3002a022204fceb70652027a052ca230a9a288204fceb7211e1462034c03f03be026401881df002200fc19f8f9f216a40a485983890442015c18f809d011a3adc034818507ad01a6110803f0062077c008833f1f3e42d481490b30712015c18f809d011a3adc03f81f70aea0f4c26f8069016a3f6c11e83bb049609241388ecd070210f42ce80a7002a0c2c1dc88f31cc901a6110803f0062077c008833f1f3e42d481490b30712015c18f809d011a3adc1e9857509be01a404f8015029101a60348384813f077c110803f00ae00442ce8031216a40a4859833f00fe0c7c1c481f7022e3bc404f897502e604ec05383b9014a042469e854d1a8102966658ccd0426322204fc03f03be3e7c85a9029006242cc00883890442015c18f809d067e02342ba84df07a63adc14a807f014a0e0c185801502ea064404f8c8f1962335434a8cd0813f0c7c055809f0a9a353204fc035055e3f8c04f8c24815707dc0558d471256370a052c35707763ae4102409d8a2e0984127825b098e1344288823d018e0a5c1dd83d5054501fe02b831f0d5a01fc4e489d5053e044c506407f811a01fc04cc4730ac6123a046c35b028610640d2843706fa05da03fc057008a3adc03f851901133adc02b85750562137c246830b09ae048a03fc41f1eaa00541eb40578ade0af4247889b08960d8a01fc01100ae01fc504833f1be200fc19c802102f500fe03f8add067e37c467f805700223e7c0748045007e37bc19c817b01ae06c201fc17106aa00fa03fc07f01120cfc58a408980fe015c043d0bb01f501fe02b854d00fe0cfc69a407f806a015c0f580111f3e03a40ef833f146601fc72980891cba00846d9811118aa2ecc2028e1d039203d203fc33f004e28cc02b880d0bfe3b4401a801104423e7c0ef803105da0ce471a81a510ea0d6c3389027016e064462a8fb5010e08dc26f40578022015c19f8e5a80af004458c8027006a34e46fa8f9f03be00c40cc908b20a6395c2f78e7700fe029411a84c500ad01fe6fa80e118b236dc2628fe31ed6417c66184e31c710136008800f00fe39140078b071bc601342a68e40809b003c5838de31a523e7c07481df083a02347088bb312d6420c6238cb31c8e02e4084831300990236007835f1b4e12540fb81df210a10745838de3101a17f431c80351a5204c443e8095196501fe7cf80e903be00c485a9029216604741c481f700fe049403e841d21320c7c1578125001e120400781eb05f624cc25982090a922c4203fc00f1a622c3c70c8c4f197642ac6f5407d80060492030c00f00fa01847218e311a5e0044727833b0005018603e80610672377a030c01100620234579806103a201fc859833f0282026426c81ef10be06f423f82928133135423e8f6880ff01f403f408d80fa42d403fc3391c6d01860088061162e36d472f81c910620cfc72c406180fe01f40308339195d018603e80990532004407c9139078614f483d903306b2018419c8b01188a38ec49a808d1019026619c8d2280ff033c14c807f1b6a13940e48d3719f2053a03fc0110a5201f4067801103ee02741868099228e01fa04ec01113be348c06e8cf30076036c69f4099819e0c3403f81c915a242ac610407d865a01f422280110132397c58b8df305de0fe204cc09d00fa026404dc0110136) (q (ReplayFast.packedGroup 6 0x4ac115402d804a088c06f8051005a08bc23a82dd091900b60eb802d02260ce403e822e80a301440898185067608bc19c800280a308bc0c28051176608b4111849502060c04040822b04ca04fa028c18502a2052c012822d0d5a072c028820904c20cf407881ef00b608ba028c025205208ba016c68d04590096012802d00a20cec089405180a20094016822d030a014c0ec81e1045e01a426a84711ede0abc18f803d02a21ab40f7829510c901a611180df00a601a424382a5067e3c6c104822b1ec604fa034c22301be3dda028c025005a088c06f8053091208bc21483da805b0094116818f03ae065c0ec815103c21ab40c281c5111a066c00381ef0412025489b822e804b063c0ec81e1038a009403c814d01ea07440a78193061a12c42098068804b01440ec802d010e095407a818f00a607840e281bd004a0af41074025829a07440c980fb0966009419d814880a3063c0ec802d01ea064c043825503c207440a681c5082212140288643026a06f4135842920ee0522016c18f005a014c670863b06f2043c0d3809b027a1044244832b06b221cc030413d821e063c0f081af027a084c04f809b034e014c19f8061041f3dbc15280c0821f063c6708e9d0c8218ec76881e9038a064c742820f04da0cec087426d831e064c0f0830d067e3cac0b0407983d233842958e9d01ba036403c815a831f014c0ec81df034a06540d881c5031e0014337418f832a063c19d80c2831f033c136833f031d09b60138973013a02dc1de844d1e3509ae0e28e850bde09ac33084990661045600380a2806b032c24a809d07fa162401a404787f60ffc08a403780fa05e2012c025006e011a135c037004e011e1868f23008d09a685a81bc82bf12c422040a38396432201dc0a3007501e63208134800f02e431786310c1a17dc03c800702bd09160688864801f003c1224267801e148a131c00f05a50986007840684bf003c1bf425b801e439212cc00f138d033600780cc84af003c4dc4255801e26a2129c00f1375094600789ae849f003c5aa4249801e2972123c00f14bd08f60078bd6846f003c5ab4235801e2f1a119c00f175d08c60078b72845f003c5d4422d801e293a115c00f174d088e00789ac843f003c5a3421d801e2d0210bc00f168508460078b30841b003c5994209801e2ce2102c00f1675080e007899e8403003c5df41f5801e2d4a0f9c00f169d07c60078b5e83df003c5a841ed801e291a0f5c00f1699079e0078b5a83b7003c5ac41d7801e2eb20eac00f136d074e0078bb683a3003c5c841bd801e2e5a0ddc00f167906de0078a528367003c5e141b1801e2dea0d7c00f14a1069e007897e834b003c5bc419f801e2df20cac00f1495063e0078b80831b003c59a418b801e26920c4c00f1491061e0078b76830b003c5b2417f801e2d720bdc00f179105e60078bd482ef003c5ed4173801e2d120b8c00f169105be0078be082db003c5d84169801e2e7a0b2c00f16e9058e0078bd882c3003c5da415b801e2eea0aac00f16cd054e0078b6c82a3003c5c7414f801e2e6a0a6c00f16c505260078b928287003c59b4141801e2f2a09fc00f175504ee0078b6e826f003c5cc4131801e2f72097c00f14b104b60078bd28247003c5ef4115801e2f8a089c00f174904460078bc4821f003c5b4410d801e2faa084c00f148903ee0078ba081eb003c52640f3801e2e52072c00f17cd03760078a5a81b7003c5f440d9801e2dc206ac00f1715034e0078b88819f003c5b040cb801e2e32061c00f16fd02de0078b82815f003c5e740ab801e2fb2053c00f173902960078be4813f003c530409d801e2e1204dc00f12f9026600789b28123003c4df408d801e268a045c00f1361022600789bc810f003c4d34083801e268203fc14b20f2088c24e8f93222901de15d80d880e7113c492406d89660a02035c8c510de0bea034c21700a2190a033c495062616241fe845080c3003c52b405b81f209044284039850a039201ac9531d66254200ac31f002303c4113886100a6242a007c01100c2019c007803501be00e400a83bd053e0a740224015801e0ce419f806700c200e401a805b00d200545708a831ba22b6200ac06700c200e402d8119001e0cfc01a8015004a022c0358c31190237e2035c015004a01a40078339006a016c0cb868d21163772034c00f067e00d4008805b002a2b9470183af1bf901161de829f014a020c0ce4039864e00f201ac00f006a0114008899d00b60184033801502960cfc19c81a100e62c9c581830100d60c340e6803915a6076423a88cb091e15bc18f4045806a003c0308067002a052c19f8339034201b4022856f11360c0403490bb159e0764817406982962bfc0c78ae9096206540ec82b8808b01b402d806100ce00540a5806921762c140c7804504322bf2036c0150296069c13a818e80d3016c0308067159e2ca410c8045163900d600a806910d600d2034d0fd002900d600a8193004a00d4007801100b601845e0908b0be217bc30c80691b7a27f401d91831b4901a6008805b00c2019c10c81d908ea40a401e8c5f03aa3a3c665400f8022016c0308067002a052c00780af1bd62c3c0c9802521fa422c6d782191c95016e034806d03da005409e80610296019c03b8a9b006a016c2fe86390d7205e40d981c50d5a0a0c81481030af6) (ReplayFast.packedGroup 6 0xdac0f381a107be104c24480f711c1003e1f0808502322ecc2379035205206fc11781d3046e0c34085800f05f203dc0de81c9116d003e11780b700da064c02d400b87c2021408c8bb303be002c0e9819f0d5a07d408e805d0326042c19f814480172ecc04281d9054e0f8408c800b03de0544117810b050a0474413400b80a60c345d9808503b20a9c0ef83e1023211bc004823703d601740c9833f06d606841ef80f7107d0026186810b1052209c4378285103e064c0d2400587c2000c0b1817120522ecc05080ff03be08040b68165023207c406a8247061a03b40858193105221bc40f4003892a004c0fb8003000a0024007800b016e06342bd81031e3646d404e80cf023207ac0759006801f00240028013004a005401681e9029a050c0de80b90af6040c78d8137001e07cc08c894b01d61cec0fe8820801f07a48da81bc801700540168193001200140018495002607dc012800b029a050c05c81bd0206003c07591b503e5003e3e1827d1075002e0c9802719c2071c31d862d202610444838493210612cc2bd8176801300140018013004a0054016849503ee00240aa819f040a07440c981c7017207a4462827d0fdd002624a81f7001207a40e4800b041a033c0c98227118a424c47f400b861a240c4378f49118a1fbc0c980b903190026013814d0286069405c80f103260734113800702ae00240058048800b004c0129029037a00b40128015002610148148bb3000a003c208800303d2072400d825b019e43640c984208037001401681c903d2009400a8013005e2ecc814805501d2000c24a81f7061a01ac0c980b6800b00945d9902903a5000e0098025002a00b4001840520522ecc002841d03a6003e2469151092a07dc0de81e9039224041428236800b003c0a6815501b20724002400f803a00d424a81f700360084007819902f1003e462800f11a1008642f8f52803b0c340e9401b920624cc007c4b102b607240a7400384423e7c0128495002607dc00a802d001e000c0108105007201f402b831f0036090c00e84b1126500e620e9099067e0c7c06481250486098c3fc402180063e7c0128495002607dc01690b5004210740ee849305b2054c0bb84b3225d00860a98003092a004c0fb8015005a087401380b902f212c40cc90950ffe06cc19c80c88007004c01681e904d20054009802d03d205340a180b9001e07cc01282211f3e125408281d1061a118c09b80190006015c0224019883a0cfc249909904ce03241ea831f0255003e7cf802500260054016896b01f2008400c800f006b07a40de400f892a07dc01a833f019200e406687fb001e02f4106403981e607240b04035920a033419f817a804325ac0128495002607dc0168021029a055406c81e9039212c44834021805a009400a80131f3e25ac07c849503ee00847a48035096206f40f480050ffe072405c8204806b056c0b9814f0992047a010c49503ee00840ad814f099207241868902804306f400281c903a5007624a80db02b61324080401b829a05540c381e903920c3c4814013804a125400d86c7018a00540168021003611d40d686c7002600946af81a108ea1254246848f09f607e4877801d05163db40fd825d0496031c01a80b904c605cc19c81bb0d1a063201ac7ed0fd2125c3f54013802a00b40108475003606b482886c7238a0094246841b082e0d7c2478f930aa2004c0268193007207341288034809b062c0c6809d074202e406188750bee02dc33a8f8b036a032a01cd0510d8e231c01c818b04a2089c1014039a38a00d67bc81aa802711d4012848f06be123400d81ad20a2125439a8fa510de119c0e08013051a3db485985df1d59008600d90510d8e11d400a802d004a05541068021091a0d7c01c80cf0326089c234804c8043023400d9051002a00b4012849501b212c40cc8035004200e428f4035805a12c423a801b035a04ec8288155004a125418f844f030e0c3c896401b806a11d48e28015005a009403388390036054c04c81d3016e0c340c9805100b6123c2b4855d0235016e11b8153025a046408588a710de22da028c15303a60c3418f81770966248200dc025006a11d4016849504323e2c08c831f089e123c7f4801b0026051c02a83d320ee0da402882af00e6248424b891e80a304ec0c384b307cd00d623a802d004a019c034883900da3e2c18f82af091e20e423a8f8b00b612cc10c8551006a0734028406d83a6073405b406982a600b401284952052031401c406780ce0234092830102a5019e44381c3092a035c5d98475238a00540168025013208dc10e80b702ee03ac05c8093025a20f40f1817902be104c0d98553067205ea02dcaf7039a032a028c067002d00e60aa81cd019d005601280152052018200ac18900c200b40128051002a01f406e84b1035e125419c81b7085a060407a80bb0342065412f8888802b00b40128051035e0c3408480f1092a00540188f9f01c2421485980f50aa207b40f481c900710056016802500a206bc186810901e2065412f822700fe03e40f682b701ea11d401f8f8b002901460d3802d00c2040c2bd90b5110e0c040608f1b032a03d404f806d025d00b6117802d03ae0614012822d2052000c1048fe70672044a016c02d036206147cf8025045a42141179029020615bc19f83d504120324171831f055e))) (q (ReplayFast.packedGroup 6 0x17c416181e6803702e40018f510be2186409182531fd604840bf40198016003c0158235046645ac19f80a48013002400ac0010461002600483bd0016004410382eb002a0cfc064826310ea17d477a801901d203e40818053052a0fdc00d80b10b2a3b9c8a080b308c2045c18284ac8037081c15784db02661fcc402810707ea086c3fc81ff0352054200cc00b0022005419f8263001221d42fa8ef5065a00041de818302ba0fcc08380af046602ac18983ff027100561de819d002211dc175800b00120cb400a8341077a081c01380011dd6000c09091771d6e154489a8233014e05fc5798f350c9a08ea004c0010012005e19d823480130054000821f0002095c11a803b001600441b380af06ba08cc7a885f10bea17cc3398743075205fc00480aa80230044222800f00160004118823d00fa0ce47fd82351fce087a008c017001e00dc000800f047a08cc00580af0462009c008833b046a05f42f885f30c72006410f80c90e8605fc8d980f9071a0904579816701a5006612b80ff00e23c6c053857315e6023c43e817e802308c400580af017e02ac25983ff1036032407f80110745005e19f801580020292008c0010466429c8a680d3015a029a007c0010219002e0008248801300cc8d98343096d001e3be8edc800b000411e400384ae0006001846f001e000401e81d3000611bc0ce800107960f3401e8015045e0024001846f000200f4007800500da018405b80230326089c00380a302b2114c0de4009800611bc000803d02a50006007800308de00040dc81d302a60014001800f000201bc23781b9020a067402f8f9f001203c4113800b03da08b407a8063061a0734142807680170014001800f000201bc23781b9020a067402f8f9f0012089c014800b03de07cc0c98114801700140788003001e0004037846f037204140ce805f1f3e00243a786071cea1adc14281bc801301bc0ca81eb0362067c0d280b901d60c340328f4904890006007800500de000400580091f3e10447c98011032a07ac04e81b1033e004e05c82be80230464037801101e2089c412801320ea13d2009cf4910c204a4431401182321ab40d781f5002e064c05c80eb0216010439d820b1065002e0078003000a01bc08e81048013003c001846f033a09340938e9115de000408c800500a6002c0ca81eb013a06c40cf80eb0011002e001800f08de122c748824d01ee0674093800500de002c0e28001023200440fa801701d6042c0e982cd0085004611380f1038a014c008882502522512000c00f000600140a9811d1f3e0f640c486bf02aa033c000814c801f000c23783e302a60064009800303c23a4481a85650aee11bc1f191e520aa001405c800f107a022c11f8ebd081212a40f280b702ee3424117817900960c4c25a8214801f006c00c80050172000c23783e323ca003a00dc00303c240d42bb8e9108de067482a81ad23963de420480ee8033000c23783e300c1004e00181e11d2211bc1f191e5033a41540028031208a068c03a830302a6018405c800f825a08bc0bb83e9046d000e00180190026000c00d80d502da077c018800f048e001403780b5003a06440cc80e5083a11b42468ed708e20cec1b4401d8006006c06a816502da080418681df000a01bc018801901c205a40e482470172003c00e8493083e05ac75388ca803b21b416f82710fb9006e00180190026000c123800502ca02e40a5800f00de080411c90a1212605b40c9830d0fc100660018005048e059400c801d04010066001816d048e3e7c06a8193001e0894002802300de0a64003803f0031003e0028003048e008c037816d02ca006c10080f1001e3e7c06a8193044e001c07e8019814605a2007c00300360804123800502ca02e40b6806f00a6007c00780d5044e07343f8827d118d003e001824702da014c00f804f02ca006c100830d000a01bc1c481690392006401290b303e2034400740258006058a00cc01b000a01bc001804f0712014c100816d02d207240fb8165061a091c05c806f067e03243f7801902c5007e0c88193033203540ba841d01c9006e0018165048e001400d801d803a05bc0b1857b236a0f7c0f883590c2d0076001827902c5006e00180138206058a005c46f03c2077c24e8f9309150016005846f033a415400281b905da08a441e821d02a6022c11b806100b22ecc05b81d300f608bc0e68193061a03b40de82a7050a004c1fb8f16802708a4153833f0672068400d88d4800b002c0028217025a04bc5d98085023a40a400b813b03b601747cf83d9067e004c09b82a7003e0684071401b88de0c7c1d285d301ce406a00ac46f20aa088402c400b800a000c048816f02e202240058162801f0a1448a80211191002e15281b8800b0f84002846f20aa002c041820d02a6073c0178bb3023a017468c81851f3e062419f836b054e096c06c8d5f0342367446c84b5030d002e002846f07c2002c10e811d007a0f8c7cf83d90212084408c820504120a9c076800880172ecc00581af1766021400783e1023211bc1168061050e0c3408e805d1052178c1b580f707bd003e0d780ed03d9002e5d9846f07c2003c0ef81d9001603a400981d3033e1ab402e8193067e0dac0ad81a107be3674209848901ee0abc470401381d207640ef808508de03b411b81ef03d601741868193067e) (q (ReplayFast.packedGroup 3 0x3fec1ef8119024608c40bf810b067e0004119817f0462002c052800903322bcc076830d1052008440f40098016071400180011e1a0b2c19182590342357c46b88b1108e02a44774003800a0054000821f001200ac001800b0026003c00c8001002f005c03e4019800202ba009c00b0172000c06480090032050400d811918e2093c07587bf02060584009822a803700f423780ae8033002c00180c9001200641a1801b003a46cc25b401d800202e4023881b0156000401584b5014a005e0918973002d006e000823280330004091914302fd000e00083390016002400c8233067e02e4001801b0222075409888750242) (ReplayFast.packedGroup 2 0x40018005015d000e003823d000a002c01380030022003c00b800c800708c40018005012e002419d80a48013002c013812312e608d2003c2310466002c05f819904ae08f42228005000601f40868033059e05fc091811907f6042c3eb8007115d0016002800322060dac00080ff2052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23775 : (runProg 6 (evenMask 217) (s23775,get4 s23775 0) p23775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h98 h103 h104 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u72 (R u70 Z383 70) 72) 104)
  have u68 := (R u104 (R u72 (R u70 Z392 70) 72) 104)
  have u80 := (R u104 (R u72 (R u70 Z394 70) 72) 104)
  have u88 := (R u104 (R u72 (R u70 Z395 70) 72) 104)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u100 := (R (R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112) u120 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s23775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4980,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1206,(R Z6452 u88 88),Z1206,Z1206⟩,⟨(R (R Z2456 u40 40) u46 46),(R Z7195 u80 80),(R (R Z2456 u40 40) u46 46),(R (R Z2456 u40 40) u46 46)⟩,⟨Z3386,(R (R Z7682 u54 54) u88 88),Z3386,Z3386⟩⟩,⟨⟨Z484,Z5162,Z484,Z484⟩,⟨(R u91 Z1430 91),(R Z6766 u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2748,Z7316,Z2748,Z2748⟩,Z3760⟩,⟨⟨Z716,Z5419,Z716,Z716⟩,⟨(R u91 Z1591 91),(R (R Z6853 u54 54) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2980 121),(R (R Z7429 u80 80) u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4176 u120 120)⟩,⟨⟨(R u27 Z945 27),(R Z5968 u68 68),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2197,(R Z7088 u71 71),Z2197,Z2197⟩,⟨Z3208,(R Z7553 u46 46),Z3208,Z3208⟩,Z4604⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5058,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6520,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2588 u98 98),(R Z7224 u54 54),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3449,(R Z7721 u46 46),Z3449,Z3449⟩⟩,⟨⟨(R u27 Z522 27),Z5190,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1504,(R (R Z6786 u68 68) u80 80),Z1504,Z1504⟩,⟨Z2843,Z7346,Z2843,Z2843⟩,Z3835⟩,⟨⟨Z780,(R Z5460 u120 120),Z780,Z780⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6876 u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z3075,(R Z7457 u80 80),Z3075,Z3075⟩,(R Z4288 u112 112)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z6110 u71 71) u80 80),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z2235,(R Z7106 u71 71),Z2235,Z2235⟩,⟨Z3262,Z7587,Z3262,Z3262⟩,(R Z4672 u112 112)⟩⟩,⟨⟨⟨Z149,Z5079,Z149,Z149⟩,⟨Z1358,Z6700,Z1358,Z1358⟩,⟨Z2645,Z7260,Z2645,Z2645⟩,⟨Z3545,(R Z7819 u46 46),Z3545,Z3545⟩⟩,⟨⟨Z588,(R Z5261 u112 112),Z588,Z588⟩,⟨Z1528,(R Z6804 u68 68),Z1528,Z1528⟩,⟨(R u57 Z2923 57),(R (R Z7385 u46 46) u54 54),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3881⟩,⟨⟨(R u65 Z862 65),(R Z5656 u112 112),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u100 (R (R Z1868 u68 68) u98 98) 100),(R (R Z7047 u46 46) u71 71),(R u100 (R (R Z1868 u68 68) u98 98) 100),(R u100 (R (R Z1868 u68 68) u98 98) 100)⟩,⟨(R u121 Z3137 121),(R Z7481 u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4372⟩,⟨⟨(R Z1092 u69 69),(R Z6168 u71 71),(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R u101 Z2310 101),(R Z7127 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3278,Z7628,Z3278,Z3278⟩,Z4906⟩⟩,⟨⟨⟨Z406,Z5116,Z406,Z406⟩,⟨(R u91 Z1392 91),(R (R Z6747 u68 68) u71 71),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u100 Z2681 100),(R Z7287 u54 54),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3642,(R (R Z7841 u46 46) u54 54),Z3642,Z3642⟩⟩,⟨⟨(R Z666 u69 69),Z5367,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1547,(R (R Z6825 u68 68) u88 88),Z1547,Z1547⟩,⟨Z2946,(R Z7407 u80 80),Z2946,Z2946⟩,(R Z4108 u120 120)⟩,⟨⟨Z913,Z5793,Z913,Z913⟩,⟨(R Z2140 u46 46),(R (R Z7068 u71 71) u80 80),(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨Z3188,(R (R Z7509 u54 54) u88 88),Z3188,Z3188⟩,(R Z4488 u112 112)⟩,⟨⟨(R u70 Z1141 70),(R (R Z6340 u54 54) u80 80),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2382,(R Z7165 u71 71),Z2382,Z2382⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7659 u88 88),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5005 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1214,(R (R Z6472 u46 46) u88 88),Z1214,Z1214⟩,⟨(R u121 Z2516 121),(R (R Z7199 u54 54) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3413,(R (R Z7686 u54 54) u88 88),Z3413,Z3413⟩⟩,⟨⟨Z497,Z5169,Z497,Z497⟩,⟨Z1483,(R Z6772 u68 68),Z1483,Z1483⟩,⟨Z2797,Z7327,Z2797,Z2797⟩,Z3787⟩,⟨⟨Z726,Z5431,Z726,Z726⟩,⟨(R u91 Z1598 91),(R Z6864 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7433 u80 80) u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4192⟩,⟨⟨(R u91 Z977 91),(R (R Z5982 u68 68) u88 88),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2214,(R (R Z7092 u54 54) u71 71),Z2214,Z2214⟩,⟨Z3219,(R Z7558 u54 54),Z3219,Z3219⟩,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5062,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1329,(R Z6632 u46 46),Z1329,Z1329⟩,⟨(R Z2593 u98 98),(R Z7229 u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3488,(R Z7730 u54 54),Z3488,Z3488⟩⟩,⟨⟨(R u91 Z546 91),Z5194,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1509,(R (R (R Z6790 u54 54) u68 68) u80 80),Z1509,Z1509⟩,⟨(R (R Z2855 u103 103) u120 120),Z7352,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3859⟩,⟨⟨Z787,(R Z5505 u120 120),Z787,Z787⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6880 u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z3090,(R (R Z7468 u46 46) u80 80),Z3090,Z3090⟩,Z4304⟩,⟨⟨Z1044,(R Z6120 u71 71),Z1044,Z1044⟩,⟨(R Z2249 u36 36),(R (R (R Z7112 u46 46) u71 71) u88 88),(R Z2249 u36 36),(R Z2249 u36 36)⟩,⟨Z3266,Z7613,Z3266,Z3266⟩,Z4688⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5083,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z1379 91),(R (R (R Z6733 u68 68) u71 71) u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2649,Z7273,Z2649,Z2649⟩,⟨Z3572,(R Z7824 u54 54),Z3572,Z3572⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z5315,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1533,(R Z6809 u68 68),Z1533,Z1533⟩,⟨(R u121 Z2931 121),(R Z7389 u54 54),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3891⟩,⟨⟨Z878,(R Z5725 u112 112),Z878,Z878⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z7051 u71 71),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u121 Z3144 121),(R (R Z7486 u54 54) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z4428⟩,⟨⟨Z1097,(R Z6188 u88 88),Z1097,Z1097⟩,⟨(R u101 Z2317 101),(R (R Z7152 u46 46) u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3282,Z7632,Z3282,Z3282⟩,Z4910⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z5131 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1399 27),(R Z6751 u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u100 Z2689 100),(R Z7294 u80 80),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3651,Z7848,Z3651,Z3651⟩⟩,⟨⟨Z671,Z5387,Z671,Z671⟩,⟨Z1553,(R Z6830 u68 68),Z1553,Z1553⟩,⟨(R u57 Z2950 57),(R (R Z7411 u80 80) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4124⟩,⟨⟨Z922,(R (R Z5849 u112 112) u120 120),Z922,Z922⟩,⟨Z2155,(R (R Z7073 u71 71) u80 80),Z2155,Z2155⟩,⟨Z3195,Z7517,Z3195,Z3195⟩,Z4508⟩,⟨⟨Z1152,(R Z6348 u80 80),Z1152,Z1152⟩,⟨Z2401,(R Z7169 u71 71),Z2401,Z2401⟩,⟨Z3326,(R (R Z7670 u54 54) u88 88),Z3326,Z3326⟩,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5025 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1224 u8 8),(R (R Z6482 u54 54) u88 88),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2541,Z7208,Z2541,Z2541⟩,⟨Z3432,(R Z7712 u46 46),Z3432,Z3432⟩⟩,⟨⟨Z504,(R Z5177 u112 112),Z504,Z504⟩,⟨Z1495,(R (R Z6776 u54 54) u68 68),Z1495,Z1495⟩,⟨(R Z2804 u102 102),(R Z7332 u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3823⟩,⟨⟨Z739,Z5441,Z739,Z739⟩,⟨Z1622,(R Z6868 u68 68),Z1622,Z1622⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7439 u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4248⟩,⟨⟨Z989,(R (R Z6006 u46 46) u68 68),Z989,Z989⟩,⟨Z2222,(R Z7096 u71 71),Z2222,Z2222⟩,⟨Z3239,Z7566,Z3239,Z3239⟩,Z4640⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5067,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1350,(R Z6642 u54 54),Z1350,Z1350⟩,⟨Z2621,(R Z7234 u88 88),Z2621,Z2621⟩,⟨Z3495,(R Z7779 u54 54),Z3495,Z3495⟩⟩,⟨⟨(R u91 Z555 91),Z5202,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1513,(R (R Z6794 u68 68) u88 88),Z1513,Z1513⟩,⟨Z2866,Z7369,Z2866,Z2866⟩,Z3863⟩,⟨⟨Z796,(R Z5535 u112 112),Z796,Z796⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),(R Z7037 u71 71),(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨Z3101,(R Z7472 u80 80),Z3101,Z3101⟩,Z4320⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R (R Z6146 u46 46) u71 71),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u100 Z2258 100),(R (R Z7116 u71 71) u88 88),(R u100 Z2258 100),(R u100 Z2258 100)⟩,⟨Z3270,(R Z7618 u46 46),Z3270,Z3270⟩,Z4708⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),Z5089,(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨(R u91 Z1383 91),(R (R Z6737 u68 68) u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2656,Z7277,Z2656,Z2656⟩,⟨Z3614,(R Z7831 u54 54),Z3614,Z3614⟩⟩,⟨⟨Z621,(R Z5336 u120 120),Z621,Z621⟩,⟨Z1538,(R (R Z6815 u54 54) u68 68),Z1538,Z1538⟩,⟨(R u121 Z2935 121),Z7394,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4072⟩,⟨⟨Z896,(R Z5736 u112 112),Z896,Z896⟩,⟨(R u121 Z2100 121),(R (R Z7056 u71 71) u88 88),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3158,Z7494,Z3158,Z3158⟩,Z4452⟩,⟨⟨(R u70 Z1127 70),Z6230,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2361,(R Z7156 u71 71),Z2361,Z2361⟩,⟨Z3291,(R Z7638 u88 88),Z3291,Z3291⟩,Z4918⟩⟩,⟨⟨⟨Z471,Z5136,Z471,Z471⟩,⟨(R u91 Z1422 91),(R (R Z6758 u46 46) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2732 101),(R Z7300 u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3719⟩,⟨⟨Z683,(R Z5400 u112 112),Z683,Z683⟩,⟨(R u27 Z1566 27),(R Z6835 u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2954 57),(R Z7419 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4140⟩,⟨⟨Z929,(R Z5857 u120 120),Z929,Z929⟩,⟨(R Z2164 u98 98),(R (R Z7078 u71 71) u80 80),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z3199,(R Z7536 u54 54),Z3199,Z3199⟩,(R Z4528 u112 112)⟩,⟨⟨Z1189,Z6386,Z1189,Z1189⟩,⟨(R (R Z2429 u103 103) u112 112),Z7181,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3352,(R (R Z7674 u46 46) u88 88),Z3352,Z3352⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5036 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6510 u46 46),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2574,Z7213,Z2574,Z2574⟩,⟨Z3443,Z7716,Z3443,Z3443⟩⟩,⟨⟨Z509,(R Z5183 u120 120),Z509,Z509⟩,⟨Z1500,(R (R Z6780 u68 68) u80 80),Z1500,Z1500⟩,⟨Z2813,(R Z7339 u88 88),Z2813,Z2813⟩,Z3828⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z5455,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1645,(R (R Z6872 u46 46) u68 68),Z1645,Z1645⟩,⟨Z3052,(R Z7443 u80 80),Z3052,Z3052⟩,Z4268⟩,⟨⟨Z1008,(R (R Z6018 u54 54) u68 68),Z1008,Z1008⟩,⟨Z2227,(R Z7102 u71 71),Z2227,Z2227⟩,⟨Z3257,(R Z7574 u88 88),Z3257,Z3257⟩,(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5072,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1354,(R Z6677 u54 54),Z1354,Z1354⟩,⟨Z2639,Z7241,Z2639,Z2639⟩,⟨Z3519,(R Z7785 u46 46),Z3519,Z3519⟩⟩,⟨⟨Z576,(R Z5218 u120 120),Z576,Z576⟩,⟨Z1520,(R (R Z6800 u46 46) u68 68),Z1520,Z1520⟩,⟨(R Z2884 u40 40),(R Z7380 u54 54),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3875⟩,⟨⟨(R Z802 u8 8),Z5596,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z7041 u71 71) u88 88),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u57 Z3112 57),(R (R Z7477 u46 46) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4348⟩,⟨⟨Z1073,(R (R Z6158 u54 54) u71 71),Z1073,Z1073⟩,⟨(R u100 Z2269 100),(R Z7123 u71 71),(R u100 Z2269 100),(R u100 Z2269 100)⟩,⟨Z3274,Z7623,Z3274,Z3274⟩,Z4724⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z5108 u112 112),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1388 91),(R (R Z6743 u68 68) u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2665,(R Z7281 u46 46),Z2665,Z2665⟩,⟨Z3633,(R (R Z7837 u46 46) u54 54),Z3633,Z3633⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z5359 u120 120),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1542,(R (R Z6820 u68 68) u88 88),Z1542,Z1542⟩,⟨(R u121 Z2942 121),(R Z7402 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4092⟩,⟨⟨Z905,Z5750,Z905,Z905⟩,⟨Z2117,(R Z7063 u71 71),Z2117,Z2117⟩,⟨(R (R Z3182 u46 46) u54 54),(R Z7505 u88 88),(R (R Z3182 u46 46) u54 54),(R (R Z3182 u46 46) u54 54)⟩,Z4468⟩,⟨⟨(R u70 Z1131 70),(R Z6322 u80 80),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R (R Z2377 u102 102) u112 112),(R (R Z7161 u46 46) u71 71),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7642 u88 88),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩,Z4931⟩⟩,⟨⟨⟨Z480,(R Z5144 u120 120),Z480,Z480⟩,⟨(R u91 Z1426 91),(R Z6762 u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2740 101),(R Z7305 u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3754⟩,⟨⟨(R u70 Z706 70),(R Z5408 u120 120),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u91 Z1584 91),(R Z6849 u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2976 121),(R (R Z7423 u80 80) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4160⟩,⟨⟨Z933,(R Z5871 u120 120),Z933,Z933⟩,⟨(R Z2169 u98 98),(R Z7082 u71 71),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z3203,Z7548,Z3203,Z3203⟩,Z4548⟩,⟨⟨(R (R Z1198 u71 71) u88 88),Z6400,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R Z2434 u103 103),(R Z7189 u80 80),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3359,(R Z7678 u88 88),Z3359,Z3359⟩,Z4968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4984 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1208,(R Z6458 u88 88),Z1208,Z1208⟩,⟨(R Z2458 u46 46),(R (R Z7196 u46 46) u80 80),(R Z2458 u46 46),(R Z2458 u46 46)⟩,⟨Z3388,(R Z7683 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z485,Z5164,Z485,Z485⟩,⟨Z1447,(R (R Z6767 u68 68) u88 88),Z1447,Z1447⟩,⟨Z2784,Z7318,Z2784,Z2784⟩,Z3762⟩,⟨⟨(R u70 Z717 70),Z5420,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u91 Z1592 91),(R Z6854 u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2981 121),(R (R Z7430 u80 80) u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4180⟩,⟨⟨(R u91 Z967 91),(R (R Z5970 u68 68) u80 80),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2198,(R (R Z7089 u46 46) u71 71),Z2198,Z2198⟩,⟨Z3209,(R (R Z7554 u46 46) u54 54),Z3209,Z3209⟩,(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5059,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6528,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2590 u98 98),Z7225,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3469,(R Z7722 u46 46),Z3469,Z3469⟩⟩,⟨⟨(R u27 Z531 27),Z5191,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1505,(R (R (R Z6787 u46 46) u68 68) u80 80),Z1505,Z1505⟩,⟨Z2847,Z7348,Z2847,Z2847⟩,Z3837⟩,⟨⟨Z781,Z5462,Z781,Z781⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6877 u68 68),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z3076,(R (R Z7458 u54 54) u80 80),Z3076,Z3076⟩,Z4292⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R (R Z6112 u71 71) u80 80),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z2236,(R (R Z7107 u71 71) u88 88),Z2236,Z2236⟩,⟨Z3263,(R Z7602 u54 54),Z3263,Z3263⟩,Z4676⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5080,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1368 27),Z6712,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2646,Z7261,Z2646,Z2646⟩,⟨Z3547,(R (R Z7820 u46 46) u54 54),Z3547,Z3547⟩⟩,⟨⟨Z595,(R Z5264 u120 120),Z595,Z595⟩,⟨Z1529,(R Z6805 u68 68),Z1529,Z1529⟩,⟨(R u57 Z2924 57),(R Z7386 u46 46),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3883⟩,⟨⟨(R u65 Z866 65),Z5661,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1898 101),(R Z7048 u71 71),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z3138 121),(R (R Z7483 u54 54) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z4380⟩,⟨⟨(R Z1093 u69 69),Z6178,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u101 Z2311 101),(R (R Z7139 u46 46) u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3279,Z7629,Z3279,Z3279⟩,Z4907⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z5120 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1393 91),(R Z6748 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u100 Z2683 100),(R Z7290 u54 54),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3644,(R Z7843 u54 54),Z3644,Z3644⟩⟩,⟨⟨(R Z668 u69 69),Z5370,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1548,(R (R (R Z6826 u54 54) u68 68) u88 88),Z1548,Z1548⟩,⟨(R u57 Z2947 57),(R (R Z7408 u54 54) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4112⟩,⟨⟨Z914,(R Z5799 u112 112),Z914,Z914⟩,⟨Z2144,(R (R Z7069 u71 71) u80 80),Z2144,Z2144⟩,⟨Z3192,(R Z7510 u88 88),Z3192,Z3192⟩,Z4496⟩,⟨⟨(R Z1143 u88 88),(R Z6342 u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2388,(R Z7166 u71 71),Z2388,Z2388⟩,⟨Z3317,(R (R Z7667 u46 46) u88 88),Z3317,Z3317⟩,Z4943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5008 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1216,(R Z6474 u88 88),Z1216,Z1216⟩,⟨(R u121 Z2525 121),(R Z7200 u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3415,(R Z7687 u88 88),Z3415,Z3415⟩⟩,⟨⟨Z498,Z5171,Z498,Z498⟩,⟨Z1487,(R (R Z6773 u46 46) u68 68),Z1487,Z1487⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7329 u54 54),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3799⟩,⟨⟨Z728,Z5432,Z728,Z728⟩,⟨Z1606,(R Z6865 u68 68),Z1606,Z1606⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7435 u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4224⟩,⟨⟨(R u91 Z979 91),(R Z5988 u68 68),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2217,(R Z7093 u71 71),Z2217,Z2217⟩,⟨Z3233,Z7559,Z3233,Z3233⟩,Z4628⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z5064,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1330,Z6634,Z1330,Z1330⟩,⟨Z2594,(R Z7231 u88 88),Z2594,Z2594⟩,⟨Z3489,(R Z7731 u54 54),Z3489,Z3489⟩⟩,⟨⟨(R u91 Z548 91),Z5196,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1510,(R (R Z6791 u68 68) u80 80),Z1510,Z1510⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7364 u46 46),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z3860⟩,⟨⟨Z789,Z5521,Z789,Z789⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R Z6881 u54 54) u68 68),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨Z3095,(R Z7469 u80 80),Z3095,Z3095⟩,Z4308⟩,⟨⟨(R Z1063 u5 5),(R (R Z6122 u71 71) u88 88),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u100 Z2251 100),(R (R Z7113 u71 71) u88 88),(R u100 Z2251 100),(R u100 Z2251 100)⟩,⟨Z3267,Z7614,Z3267,Z3267⟩,(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5084 u120 120),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1380 91),(R (R Z6734 u68 68) u71 71),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2651,Z7274,Z2651,Z2651⟩,⟨Z3598,Z7825,Z3598,Z3598⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z5316,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1535,(R Z6811 u68 68),Z1535,Z1535⟩,⟨(R u121 Z2932 121),Z7390,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4052⟩,⟨⟨Z883,(R Z5728 u120 120),Z883,Z883⟩,⟨(R u57 Z2067 57),(R (R Z7053 u71 71) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3149 121),(R (R Z7487 u54 54) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩,Z4436⟩,⟨⟨Z1100,Z6206,Z1100,Z1100⟩,⟨(R u101 Z2320 101),(R Z7153 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3283,(R Z7634 u88 88),Z3283,Z3283⟩,Z4912⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5132,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1403 27),(R (R Z6752 u68 68) u88 88),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u100 Z2693 100),(R (R Z7295 u80 80) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3708,(R Z7849 u54 54),Z3708,Z3708⟩⟩,⟨⟨Z672,(R Z5390 u112 112),Z672,Z672⟩,⟨(R u27 Z1554 27),(R Z6832 u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2951 57),(R Z7416 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4128⟩,⟨⟨Z924,(R Z5851 u112 112),Z924,Z924⟩,⟨Z2156,(R (R Z7075 u71 71) u80 80),Z2156,Z2156⟩,⟨Z3196,Z7518,Z3196,Z3196⟩,Z4512⟩,⟨⟨Z1158,(R Z6354 u88 88),Z1158,Z1158⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z7170 u54 54) u71 71),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3337,(R Z7671 u88 88),Z3337,Z3337⟩,(R Z4948 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5026,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1225 u8 8),(R Z6486 u88 88),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u34 Z2557 34),(R Z7209 u46 46),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3433,Z7713,Z3433,Z3433⟩⟩,⟨⟨Z506,(R Z5179 u120 120),Z506,Z506⟩,⟨Z1496,(R Z6777 u68 68),Z1496,Z1496⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7336 u88 88),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3824⟩,⟨⟨Z740,Z5442,Z740,Z740⟩,⟨Z1626,(R (R Z6869 u46 46) u68 68),Z1626,Z1626⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7440 u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4252⟩,⟨⟨Z1001,(R (R Z6008 u46 46) u68 68),Z1001,Z1001⟩,⟨Z2223,(R Z7098 u71 71),Z2223,Z2223⟩,⟨Z3240,(R Z7567 u88 88),Z3240,Z3240⟩,Z4644⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5069 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1351,(R Z6660 u46 46),Z1351,Z1351⟩,⟨Z2626,(R (R Z7235 u54 54) u88 88),Z2626,Z2626⟩,⟨Z3510,(R Z7782 u46 46),Z3510,Z3510⟩⟩,⟨⟨(R u91 Z557 91),(R Z5204 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1515,(R Z6795 u68 68),Z1515,Z1515⟩,⟨Z2868,(R Z7377 u46 46),Z2868,Z2868⟩,Z3866⟩,⟨⟨(R Z798 u8 8),(R Z5538 u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u100 Z1799 100),(R (R Z7038 u71 71) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z3102,(R (R Z7474 u46 46) u80 80),Z3102,Z3102⟩,Z4324⟩,⟨⟨(R (R Z1068 u5 5) u53 53),(R (R Z6148 u46 46) u71 71),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2259,(R (R Z7117 u71 71) u88 88),Z2259,Z2259⟩,⟨Z3271,(R Z7619 u46 46),Z3271,Z3271⟩,(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z5102,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R u91 Z1384 91),(R (R Z6739 u68 68) u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2658,(R Z7278 u46 46),Z2658,Z2658⟩,⟨Z3619,(R Z7833 u46 46),Z3619,Z3619⟩⟩,⟨⟨(R Z639 u5 5),Z5346,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1539,(R Z6816 u68 68),Z1539,Z1539⟩,⟨(R u121 Z2937 121),(R Z7395 u54 54),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4076⟩,⟨⟨Z898,(R Z5737 u112 112),Z898,Z898⟩,⟨(R u121 Z2102 121),(R Z7057 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z3179 u46 46) u54 54),Z7497,(R (R Z3179 u46 46) u54 54),(R (R Z3179 u46 46) u54 54)⟩,(R Z4456 u120 120)⟩,⟨⟨Z1128,(R Z6246 u88 88),Z1128,Z1128⟩,⟨Z2365,(R (R Z7158 u46 46) u71 71),Z2365,Z2365⟩,⟨Z3294,(R Z7639 u88 88),Z3294,Z3294⟩,Z4921⟩⟩,⟨⟨⟨Z472,Z5137,Z472,Z472⟩,⟨(R u91 Z1423 91),(R Z6759 u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2734 101),(R (R Z7301 u46 46) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3729⟩,⟨⟨(R u70 Z702 70),Z5403,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u27 Z1571 27),(R (R Z6836 u54 54) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2973 121),(R (R Z7420 u54 54) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4144⟩,⟨⟨Z930,(R Z5863 u120 120),Z930,Z930⟩,⟨(R Z2165 u98 98),(R (R (R Z7079 u54 54) u71 71) u80 80),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z3200,Z7537,Z3200,Z3200⟩,Z4536⟩,⟨⟨(R (R Z1195 u71 71) u88 88),Z6388,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R (R Z2430 u103 103) u112 112),(R Z7182 u46 46),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3353,(R (R (R Z7675 u46 46) u54 54) u88 88),Z3353,Z3353⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5038 u112 112) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6514,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2578,Z7214,Z2578,Z2578⟩,⟨Z3445,(R Z7718 u46 46),Z3445,Z3445⟩⟩,⟨⟨Z510,Z5184,Z510,Z510⟩,⟨Z1501,(R (R (R Z6781 u68 68) u80 80) u88 88),Z1501,Z1501⟩,⟨Z2815,(R (R Z7340 u54 54) u88 88),Z2815,Z2815⟩,Z3829⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z5456,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6873 u46 46) u68 68),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z3069,(R Z7454 u80 80),Z3069,Z3069⟩,Z4272⟩,⟨⟨Z1011,(R (R Z6020 u54 54) u68 68),Z1011,Z1011⟩,⟨Z2229,(R Z7103 u71 71),Z2229,Z2229⟩,⟨Z3258,(R (R Z7575 u54 54) u88 88),Z3258,Z3258⟩,(R (R Z4660 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5074,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,(R Z6678 u54 54),Z1355,Z1355⟩,⟨Z2641,Z7243,Z2641,Z2641⟩,⟨Z3521,(R Z7794 u54 54),Z3521,Z3521⟩⟩,⟨⟨Z578,Z5224,Z578,Z578⟩,⟨Z1521,(R Z6801 u68 68),Z1521,Z1521⟩,⟨(R (R Z2885 u40 40) u54 54),Z7381,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩,Z3876⟩,⟨⟨Z830,Z5599,Z830,Z830⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z7042 u71 71),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u57 Z3118 57),(R (R Z7478 u46 46) u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩,(R Z4356 u120 120)⟩,⟨⟨Z1077,(R (R Z6160 u54 54) u71 71),Z1077,Z1077⟩,⟨(R Z2272 u112 112),(R Z7124 u71 71),(R Z2272 u112 112),(R Z2272 u112 112)⟩,⟨Z3275,(R Z7624 u54 54),Z3275,Z3275⟩,Z4728⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z5111 u120 120),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1389 91),(R (R Z6744 u68 68) u71 71),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2670 u36 36),(R Z7282 u46 46),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3635,(R Z7838 u46 46),Z3635,Z3635⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z5364,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1543,(R (R Z6822 u68 68) u88 88),Z1543,Z1543⟩,⟨(R u121 Z2943 121),(R Z7404 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4096 u112 112)⟩,⟨⟨Z906,Z5751,Z906,Z906⟩,⟨(R u34 Z2131 34),(R Z7064 u71 71),(R u34 Z2131 34),(R u34 Z2131 34)⟩,⟨(R (R Z3184 u46 46) u54 54),(R (R Z7506 u46 46) u88 88),(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩,Z4472⟩,⟨⟨(R u70 Z1138 70),(R Z6324 u80 80),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R (R Z2379 u102 102) u112 112),(R (R Z7162 u46 46) u71 71),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨(R Z3312 u120 120),(R (R Z7654 u46 46) u88 88),(R Z3312 u120 120),(R Z3312 u120 120)⟩,(R Z4933 u120 120)⟩⟩,⟨⟨⟨Z481,(R Z5158 u112 112),Z481,Z481⟩,⟨(R u91 Z1427 91),(R Z6763 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2742 101),(R Z7306 u80 80),(R u101 Z2742 101),(R u101 Z2742 101)⟩,Z3756⟩,⟨⟨Z707,Z5409,Z707,Z707⟩,⟨(R u91 Z1585 91),(R (R Z6850 u46 46) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2977 121),(R (R Z7425 u80 80) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4164 u112 112)⟩,⟨⟨Z934,Z5872,Z934,Z934⟩,⟨Z2170,(R (R Z7083 u71 71) u88 88),Z2170,Z2170⟩,⟨Z3204,(R Z7549 u54 54),Z3204,Z3204⟩,Z4552⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R Z6402 u88 88),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2442,(R (R Z7190 u80 80) u88 88),Z2442,Z2442⟩,⟨Z3382,(R (R Z7679 u54 54) u88 88),Z3382,Z3382⟩,Z4970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4991,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1210,(R Z6466 u88 88),Z1210,Z1210⟩,⟨(R Z2460 u40 40),(R Z7197 u80 80),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3390,(R Z7684 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z488,(R Z5165 u112 112),Z488,Z488⟩,⟨Z1455,(R Z6768 u68 68),Z1455,Z1455⟩,⟨Z2786,(R Z7320 u88 88),Z2786,Z2786⟩,Z3763⟩,⟨⟨(R Z720 u80 80),Z5422,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1596 91),(R Z6855 u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2982 121),(R (R (R Z7431 u54 54) u80 80) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4184⟩,⟨⟨(R u91 Z971 91),(R (R Z5972 u68 68) u80 80),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2200,(R Z7090 u71 71),Z2200,Z2200⟩,⟨Z3210,(R Z7555 u46 46),Z3210,Z3210⟩,Z4612⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5060,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,Z6600,Z1307,Z1307⟩,⟨(R Z2591 u98 98),Z7226,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3470,(R Z7724 u54 54),Z3470,Z3470⟩⟩,⟨⟨(R u91 Z541 91),Z5192,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1506,(R (R Z6788 u68 68) u80 80),Z1506,Z1506⟩,⟨Z2850,(R Z7350 u54 54),Z2850,Z2850⟩,Z3854⟩,⟨⟨Z783,Z5463,Z783,Z783⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6878 u54 54) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z3077,(R Z7459 u80 80),Z3077,Z3077⟩,Z4296⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z6116 u71 71),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z2239,(R (R Z7109 u71 71) u88 88),Z2239,Z2239⟩,⟨Z3264,Z7603,Z3264,Z3264⟩,(R Z4680 u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5081 u112 112),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1377 27),(R (R Z6731 u68 68) u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2647,(R Z7262 u54 54),Z2647,Z2647⟩,⟨Z3550,(R Z7821 u46 46),Z3550,Z3550⟩⟩,⟨⟨Z607,Z5313,Z607,Z607⟩,⟨Z1531,(R (R Z6806 u68 68) u88 88),Z1531,Z1531⟩,⟨(R u57 Z2929 57),(R Z7387 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3884⟩,⟨⟨(R u65 Z868 65),(R Z5718 u112 112),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u101 Z1899 101),(R Z7049 u71 71),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z3142 121),(R Z7484 u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩,Z4388⟩,⟨⟨Z1095,Z6180,Z1095,Z1095⟩,⟨(R u101 Z2313 101),(R Z7141 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3280,(R Z7630 u54 54),Z3280,Z3280⟩,Z4908⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5127,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1397 27),(R (R Z6749 u68 68) u80 80),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u100 Z2687 100),Z7292,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3645,Z7845,Z3645,Z3645⟩⟩,⟨⟨(R Z669 u69 69),Z5382,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1550,(R (R Z6827 u68 68) u88 88),Z1550,Z1550⟩,⟨(R u57 Z2948 57),(R Z7409 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4116⟩,⟨⟨Z918,(R Z5820 u112 112),Z918,Z918⟩,⟨Z2147,(R (R (R Z7070 u71 71) u80 80) u88 88),Z2147,Z2147⟩,⟨Z3193,(R Z7511 u88 88),Z3193,Z3193⟩,(R Z4500 u120 120)⟩,⟨⟨Z1148,(R Z6344 u80 80),Z1148,Z1148⟩,⟨Z2389,(R (R Z7167 u54 54) u71 71),Z2389,Z2389⟩,⟨Z3319,(R Z7668 u88 88),Z3319,Z3319⟩,(R Z4945 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z5021,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1219,(R Z6476 u88 88),Z1219,Z1219⟩,⟨(R u121 Z2529 121),(R Z7201 u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3417,Z7700,Z3417,Z3417⟩⟩,⟨⟨Z499,(R (R Z5174 u112 112) u120 120),Z499,Z499⟩,⟨Z1493,(R Z6774 u68 68),Z1493,Z1493⟩,⟨(R (R Z2802 u102 102) u120 120),Z7330,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3820⟩,⟨⟨Z733,(R Z5436 u112 112),Z733,Z733⟩,⟨Z1620,(R (R Z6866 u54 54) u68 68),Z1620,Z1620⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7437 u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R Z4228 u112 112)⟩,⟨⟨(R u91 Z980 91),(R Z6002 u68 68),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2219,(R Z7094 u71 71),Z2219,Z2219⟩,⟨Z3234,(R Z7561 u54 54),Z3234,Z3234⟩,Z4632⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z5065,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1331,Z6636,Z1331,Z1331⟩,⟨Z2600,(R (R Z7232 u46 46) u88 88),Z2600,Z2600⟩,⟨Z3491,Z7732,Z3491,Z3491⟩⟩,⟨⟨(R u91 Z550 91),Z5197,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1511,(R (R Z6792 u68 68) u80 80),Z1511,Z1511⟩,⟨(R (R Z2857 u103 103) u120 120),Z7365,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3861⟩,⟨⟨Z790,Z5533,Z790,Z790⟩,⟨Z1765,(R (R Z6882 u54 54) u68 68),Z1765,Z1765⟩,⟨Z3099,(R Z7470 u80 80),Z3099,Z3099⟩,Z4312⟩,⟨⟨(R (R Z1065 u5 5) u53 53),(R (R Z6124 u71 71) u88 88),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2253,(R (R Z7114 u71 71) u88 88),Z2253,Z2253⟩,⟨Z3268,(R Z7615 u54 54),Z3268,Z3268⟩,Z4700⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5085,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1381 91),(R (R Z6735 u68 68) u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2652,(R Z7275 u54 54),Z2652,Z2652⟩,⟨Z3599,(R Z7827 u54 54),Z3599,Z3599⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z5321,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1536,(R (R Z6812 u46 46) u68 68),Z1536,Z1536⟩,⟨(R u121 Z2933 121),Z7391,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4060⟩,⟨⟨Z892,(R (R Z5734 u112 112) u120 120),Z892,Z892⟩,⟨(R u121 Z2093 121),(R Z7054 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3150 121),(R Z7488 u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩,(R Z4444 u112 112)⟩,⟨⟨Z1106,(R Z6210 u46 46),Z1106,Z1106⟩,⟨(R u101 Z2322 101),(R Z7154 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3284,(R Z7636 u88 88),Z3284,Z3284⟩,Z4913⟩⟩,⟨⟨⟨Z455,(R Z5134 u120 120),Z455,Z455⟩,⟨(R u27 Z1404 27),(R Z6753 u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2695 u120 120),(R Z7296 u80 80),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3716,(R Z7850 u54 54),Z3716,Z3716⟩⟩,⟨⟨Z674,Z5394,Z674,Z674⟩,⟨(R u27 Z1559 27),(R (R Z6833 u46 46) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2952 57),(R (R Z7417 u46 46) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4132⟩,⟨⟨Z925,(R Z5853 u120 120),Z925,Z925⟩,⟨Z2159,(R (R (R Z7076 u46 46) u71 71) u80 80),Z2159,Z2159⟩,⟨Z3197,Z7520,Z3197,Z3197⟩,Z4520⟩,⟨⟨Z1164,Z6358,Z1164,Z1164⟩,⟨Z2420,(R (R Z7171 u54 54) u71 71),Z2420,Z2420⟩,⟨Z3339,(R Z7672 u88 88),Z3339,Z3339⟩,Z4951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5029 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1226 u8 8),(R Z6490 u88 88),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2563 u54 54),Z7211,(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3437,Z7714,Z3437,Z3437⟩⟩,⟨⟨Z507,Z5180,Z507,Z507⟩,⟨Z1498,(R Z6778 u68 68),Z1498,Z1498⟩,⟨Z2806,(R (R Z7337 u46 46) u88 88),Z2806,Z2806⟩,Z3825⟩,⟨⟨Z766,Z5443,Z766,Z766⟩,⟨Z1628,(R (R Z6870 u46 46) u68 68),Z1628,Z1628⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7441 u54 54) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4256⟩,⟨⟨Z1002,(R Z6014 u68 68),Z1002,Z1002⟩,⟨Z2224,(R Z7100 u71 71),Z2224,Z2224⟩,⟨Z3245,(R Z7571 u88 88),Z3245,Z3245⟩,Z4648⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5070,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1352,(R (R Z6661 u46 46) u54 54),Z1352,Z1352⟩,⟨Z2632,(R Z7236 u88 88),Z2632,Z2632⟩,⟨Z3512,(R Z7783 u46 46),Z3512,Z3512⟩⟩,⟨⟨(R u91 Z558 91),Z5208,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1518,(R Z6797 u68 68),Z1518,Z1518⟩,⟨Z2877,Z7378,Z2877,Z2877⟩,Z3868⟩,⟨⟨(R Z799 u8 8),Z5587,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u100 Z1801 100),(R Z7039 u71 71),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z3105,(R (R Z7475 u46 46) u80 80),Z3105,Z3105⟩,Z4328⟩,⟨⟨Z1069,(R Z6154 u71 71),Z1069,Z1069⟩,⟨(R u100 Z2263 100),(R Z7121 u71 71),(R u100 Z2263 100),(R u100 Z2263 100)⟩,⟨Z3272,(R (R Z7620 u46 46) u54 54),Z3272,Z3272⟩,(R Z4716 u120 120)⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z5104,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u91 Z1385 91),(R (R Z6741 u68 68) u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2660,(R Z7279 u46 46),Z2660,Z2660⟩,⟨Z3620,(R (R Z7834 u46 46) u54 54),Z3620,Z3620⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5352,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1540,(R Z6817 u68 68),Z1540,Z1540⟩,⟨(R u121 Z2939 121),Z7397,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4080⟩,⟨⟨Z901,(R Z5747 u120 120),Z901,Z901⟩,⟨(R u121 Z2106 121),(R Z7061 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3180 u54 54),Z7500,(R Z3180 u54 54),(R Z3180 u54 54)⟩,Z4460⟩,⟨⟨(R u70 Z1129 70),(R Z6248 u88 88),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2374,(R (R Z7159 u46 46) u71 71),Z2374,Z2374⟩,⟨Z3297,(R (R Z7640 u54 54) u88 88),Z3297,Z3297⟩,Z4926⟩⟩,⟨⟨⟨Z475,Z5139,Z475,Z475⟩,⟨(R u91 Z1424 91),(R Z6760 u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2736 101),(R Z7303 u80 80),(R u101 Z2736 101),(R u101 Z2736 101)⟩,Z3750⟩,⟨⟨Z704,(R Z5404 u120 120),Z704,Z704⟩,⟨(R u27 Z1572 27),(R Z6837 u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2974 121),(R Z7421 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4148⟩,⟨⟨Z931,(R Z5869 u120 120),Z931,Z931⟩,⟨(R Z2167 u98 98),(R (R Z7080 u71 71) u80 80),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z3201,(R Z7546 u46 46),Z3201,Z3201⟩,(R Z4540 u120 120)⟩,⟨⟨(R Z1196 u88 88),(R Z6390 u54 54),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2432 u103 103) u112 112),(R Z7185 u54 54),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3355,(R (R Z7676 u46 46) u88 88),Z3355,Z3355⟩,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5039 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6516,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2580,(R Z7215 u88 88),Z2580,Z2580⟩,⟨Z3446,(R Z7719 u46 46),Z3446,Z3446⟩⟩,⟨⟨Z511,(R Z5187 u120 120),Z511,Z511⟩,⟨Z1502,(R (R Z6782 u68 68) u80 80),Z1502,Z1502⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7341 u88 88),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩,Z3830⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z5457 u112 112),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R Z1654 u88 88),(R Z6874 u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z3073,(R (R Z7455 u46 46) u80 80),Z3073,Z3073⟩,Z4280⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z6024 u68 68),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z2230,(R (R Z7104 u54 54) u71 71),Z2230,Z2230⟩,⟨Z3259,(R Z7577 u88 88),Z3259,Z3259⟩,(R Z4664 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5076,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,(R Z6680 u54 54),Z1356,Z1356⟩,⟨Z2642,Z7247,Z2642,Z2642⟩,⟨Z3524,(R Z7795 u54 54),Z3524,Z3524⟩⟩,⟨⟨Z580,(R Z5228 u112 112),Z580,Z580⟩,⟨Z1524,(R Z6802 u68 68),Z1524,Z1524⟩,⟨(R u57 Z2915 57),(R Z7383 u46 46),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3879⟩,⟨⟨(R u1 Z836 1),(R Z5601 u112 112),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u100 Z1852 100),(R Z7044 u71 71),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z3132 121),(R Z7479 u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4364⟩,⟨⟨(R Z1089 u69 69),(R Z6162 u71 71),(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R u101 Z2304 101),(R (R Z7125 u54 54) u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3276,Z7625,Z3276,Z3276⟩,Z4732⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z5112,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1390 91),(R (R (R Z6745 u54 54) u68 68) u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2673 u36 36),(R Z7284 u54 54),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3637,(R Z7839 u46 46),Z3637,Z3637⟩⟩,⟨⟨Z654,Z5365,Z654,Z654⟩,⟨Z1544,(R (R (R Z6823 u46 46) u68 68) u88 88),Z1544,Z1544⟩,⟨(R u121 Z2944 121),(R (R Z7405 u46 46) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4100⟩,⟨⟨Z908,Z5752,Z908,Z908⟩,⟨(R u34 Z2132 34),(R (R Z7065 u54 54) u71 71),(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z3186,(R Z7507 u88 88),Z3186,Z3186⟩,Z4480⟩,⟨⟨Z1139,(R (R Z6326 u46 46) u80 80),Z1139,Z1139⟩,⟨(R Z2380 u102 102),(R Z7163 u71 71),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R (R Z3314 u112 112) u120 120),(R Z7655 u88 88),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩,Z4937⟩⟩,⟨⟨⟨Z482,Z5159,Z482,Z482⟩,⟨(R u91 Z1428 91),(R (R Z6764 u68 68) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2745 101),(R Z7308 u88 88),(R u101 Z2745 101),(R u101 Z2745 101)⟩,Z3757⟩,⟨⟨(R u70 Z714 70),(R Z5412 u120 120),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u91 Z1586 91),(R Z6851 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2978 121),(R (R Z7427 u80 80) u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4168⟩,⟨⟨Z935,(R (R Z5958 u68 68) u71 71),Z935,Z935⟩,⟨Z2175,(R Z7084 u71 71),Z2175,Z2175⟩,⟨Z3206,Z7550,Z3206,Z3206⟩,Z4592⟩,⟨⟨Z1203,Z6442,Z1203,Z1203⟩,⟨Z2445,(R Z7191 u80 80),Z2445,Z2445⟩,⟨Z3384,(R Z7680 u88 88),Z3384,Z3384⟩,(R Z4972 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5003,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1212,(R (R Z6470 u46 46) u88 88),Z1212,Z1212⟩,⟨(R u57 Z2490 57),(R Z7198 u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3412,(R (R Z7685 u54 54) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z491,Z5166,Z491,Z491⟩,⟨Z1481,(R Z6770 u68 68),Z1481,Z1481⟩,⟨Z2788,Z7325,Z2788,Z2788⟩,Z3780⟩,⟨⟨Z724,(R Z5427 u120 120),Z724,Z724⟩,⟨(R u91 Z1597 91),(R (R Z6863 u46 46) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2998,(R (R Z7432 u80 80) u88 88),Z2998,Z2998⟩,Z4188⟩,⟨⟨(R u91 Z973 91),(R Z5974 u68 68),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2201,(R Z7091 u71 71),Z2201,Z2201⟩,⟨Z3211,Z7557,Z3211,Z3211⟩,Z4616⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5061,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1324,(R Z6630 u46 46),Z1324,Z1324⟩,⟨(R Z2592 u98 98),(R Z7227 u88 88),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3472,(R Z7727 u54 54),Z3472,Z3472⟩⟩,⟨⟨(R u91 Z544 91),Z5193,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1507,(R (R Z6789 u68 68) u80 80),Z1507,Z1507⟩,⟨(R (R Z2853 u103 103) u120 120),Z7351,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3858⟩,⟨⟨Z784,(R (R Z5490 u112 112) u120 120),Z784,Z784⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6879 u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z3089,(R Z7460 u80 80),Z3089,Z3089⟩,(R Z4300 u120 120)⟩,⟨⟨Z1042,(R Z6118 u71 71),Z1042,Z1042⟩,⟨Z2242,(R (R Z7111 u71 71) u88 88),Z2242,Z2242⟩,⟨Z3265,(R Z7612 u46 46),Z3265,Z3265⟩,Z4684⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5082,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1378 91),(R (R Z6732 u68 68) u71 71),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2648,(R Z7272 u46 46),Z2648,Z2648⟩,⟨Z3564,(R Z7822 u46 46),Z3564,Z3564⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5314,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1532,(R Z6807 u68 68),Z1532,Z1532⟩,⟨(R u121 Z2930 121),Z7388,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3885⟩,⟨⟨(R u65 Z875 65),(R Z5721 u120 120),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u101 Z1901 101),(R (R Z7050 u54 54) u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z3143 121),(R Z7485 u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z4424⟩,⟨⟨Z1096,(R Z6186 u88 88),Z1096,Z1096⟩,⟨(R u101 Z2316 101),(R (R Z7142 u54 54) u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3281,(R Z7631 u54 54),Z3281,Z3281⟩,Z4909⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5129,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1398 27),(R Z6750 u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2688,(R Z7293 u80 80),Z2688,Z2688⟩,⟨Z3649,(R Z7846 u54 54),Z3649,Z3649⟩⟩,⟨⟨(R Z670 u69 69),(R Z5383 u112 112),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1551,(R (R Z6828 u68 68) u88 88),Z1551,Z1551⟩,⟨(R u57 Z2949 57),(R Z7410 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4120⟩,⟨⟨Z920,(R (R Z5847 u112 112) u120 120),Z920,Z920⟩,⟨Z2150,(R (R Z7071 u71 71) u80 80),Z2150,Z2150⟩,⟨Z3194,Z7515,Z3194,Z3194⟩,Z4504⟩,⟨⟨Z1151,(R Z6346 u80 80),Z1151,Z1151⟩,⟨Z2392,(R Z7168 u71 71),Z2392,Z2392⟩,⟨Z3321,(R Z7669 u88 88),Z3321,Z3321⟩,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5022 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1222 u8 8),(R Z6478 u88 88),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2537,(R Z7203 u88 88),Z2537,Z2537⟩,⟨Z3418,(R Z7702 u54 54),Z3418,Z3418⟩⟩,⟨⟨Z501,(R Z5175 u112 112),Z501,Z501⟩,⟨Z1494,(R Z6775 u68 68),Z1494,Z1494⟩,⟨(R (R Z2803 u102 102) u120 120),Z7331,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3821⟩,⟨⟨Z737,(R Z5439 u120 120),Z737,Z737⟩,⟨Z1621,(R Z6867 u68 68),Z1621,Z1621⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7438 u46 46) u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R Z4240 u120 120)⟩,⟨⟨(R u91 Z982 91),(R Z6004 u68 68),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2220,(R (R Z7095 u71 71) u88 88),Z2220,Z2220⟩,⟨Z3236,(R Z7565 u54 54),Z3236,Z3236⟩,(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z5066 u112 112),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1347,Z6638,Z1347,Z1347⟩,⟨Z2616,(R Z7233 u88 88),Z2616,Z2616⟩,⟨Z3493,(R Z7776 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u91 Z554 91),(R Z5201 u112 112),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1512,(R Z6793 u68 68),Z1512,Z1512⟩,⟨(R Z2858 u103 103),(R Z7367 u54 54),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3862⟩,⟨⟨Z793,Z5534,Z793,Z793⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),(R Z6883 u68 68),(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨Z3100,(R (R Z7471 u54 54) u80 80),Z3100,Z3100⟩,Z4316⟩,⟨⟨(R (R Z1066 u5 5) u53 53),(R Z6128 u71 71),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u100 Z2257 100),(R (R (R Z7115 u54 54) u71 71) u88 88),(R u100 Z2257 100),(R u100 Z2257 100)⟩,⟨Z3269,Z7616,Z3269,Z3269⟩,Z4704⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z5087,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨(R u91 Z1382 91),(R (R (R Z6736 u68 68) u71 71) u88 88),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2654,Z7276,Z2654,Z2654⟩,⟨Z3613,(R Z7830 u54 54),Z3613,Z3613⟩⟩,⟨⟨Z618,(R Z5323 u120 120),Z618,Z618⟩,⟨Z1537,(R Z6814 u68 68),Z1537,Z1537⟩,⟨(R u121 Z2934 121),(R Z7392 u54 54),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4064⟩,⟨⟨Z894,(R Z5735 u112 112),Z894,Z894⟩,⟨(R u121 Z2096 121),(R Z7055 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3155,(R Z7489 u88 88),Z3155,Z3155⟩,Z4448⟩,⟨⟨Z1126,Z6218,Z1126,Z1126⟩,⟨Z2325,(R (R Z7155 u54 54) u71 71),Z2325,Z2325⟩,⟨Z3288,(R (R Z7637 u46 46) u88 88),Z3288,Z3288⟩,(R Z4914 u112 112)⟩⟩,⟨⟨⟨Z459,Z5135,Z459,Z459⟩,⟨(R u91 Z1421 91),(R Z6757 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2729 101),(R Z7298 u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3718,(R Z7852 u54 54),Z3718,Z3718⟩⟩,⟨⟨Z677,(R Z5397 u112 112),Z677,Z677⟩,⟨(R u27 Z1560 27),(R Z6834 u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2953 57),(R Z7418 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4136⟩,⟨⟨Z927,Z5854,Z927,Z927⟩,⟨Z2162,(R (R Z7077 u71 71) u80 80),Z2162,Z2162⟩,⟨Z3198,Z7521,Z3198,Z3198⟩,Z4524⟩,⟨⟨Z1187,Z6376,Z1187,Z1187⟩,⟨Z2427,(R Z7176 u88 88),Z2427,Z2427⟩,⟨Z3351,(R (R Z7673 u46 46) u88 88),Z3351,Z3351⟩,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5033,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1227 u8 8),(R Z6492 u88 88),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2568,(R Z7212 u54 54),Z2568,Z2568⟩,⟨Z3441,(R Z7715 u54 54),Z3441,Z3441⟩⟩,⟨⟨Z508,Z5181,Z508,Z508⟩,⟨Z1499,(R (R Z6779 u68 68) u80 80),Z1499,Z1499⟩,⟨Z2811,(R Z7338 u88 88),Z2811,Z2811⟩,Z3827⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z5452,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1631,(R (R (R Z6871 u46 46) u54 54) u68 68),Z1631,Z1631⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7442 u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4264⟩,⟨⟨Z1005,(R Z6016 u68 68),Z1005,Z1005⟩,⟨Z2226,(R (R Z7101 u46 46) u71 71),Z2226,Z2226⟩,⟨Z3247,(R (R Z7572 u46 46) u88 88),Z3247,Z3247⟩,(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5071,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1353,(R (R Z6662 u46 46) u54 54),Z1353,Z1353⟩,⟨Z2636,(R Z7237 u88 88),Z2636,Z2636⟩,⟨Z3517,(R (R Z7784 u46 46) u54 54),Z3517,Z3517⟩⟩,⟨⟨Z565,Z5211,Z565,Z565⟩,⟨Z1519,(R Z6799 u68 68),Z1519,Z1519⟩,⟨(R (R Z2880 u40 40) u54 54),Z7379,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3874⟩,⟨⟨(R Z801 u8 8),(R Z5591 u112 112),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1817 u103 103),(R Z7040 u71 71),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z3106 57),(R (R (R Z7476 u46 46) u54 54) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4336⟩,⟨⟨Z1070,(R Z6156 u71 71),Z1070,Z1070⟩,⟨(R u100 Z2264 100),(R (R Z7122 u46 46) u71 71),(R u100 Z2264 100),(R u100 Z2264 100)⟩,⟨Z3273,(R Z7621 u46 46),Z3273,Z3273⟩,(R Z4720 u120 120)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z5106,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1387 91),(R (R (R Z6742 u46 46) u68 68) u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2662,(R (R Z7280 u46 46) u54 54),Z2662,Z2662⟩,⟨Z3632,(R Z7835 u46 46),Z3632,Z3632⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5357,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1541,(R (R Z6818 u68 68) u88 88),Z1541,Z1541⟩,⟨(R u121 Z2940 121),(R (R Z7399 u80 80) u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4088⟩,⟨⟨Z904,(R Z5749 u120 120),Z904,Z904⟩,⟨Z2112,(R (R Z7062 u46 46) u71 71),Z2112,Z2112⟩,⟨(R Z3181 u46 46),(R Z7501 u88 88),(R Z3181 u46 46),(R Z3181 u46 46)⟩,Z4464⟩,⟨⟨Z1130,(R (R Z6302 u80 80) u88 88),Z1130,Z1130⟩,⟨(R (R Z2376 u102 102) u112 112),(R (R (R Z7160 u46 46) u54 54) u71 71),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3303,(R Z7641 u88 88),Z3303,Z3303⟩,(R Z4930 u112 112)⟩⟩,⟨⟨⟨Z478,(R Z5141 u112 112),Z478,Z478⟩,⟨(R u91 Z1425 91),(R (R Z6761 u54 54) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2738 101),(R (R Z7304 u54 54) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3752⟩,⟨⟨(R u70 Z705 70),Z5405,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u91 Z1580 91),(R Z6838 u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2975 121),(R Z7422 u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4156⟩,⟨⟨Z932,(R Z5870 u120 120),Z932,Z932⟩,⟨(R Z2168 u98 98),(R (R Z7081 u71 71) u80 80),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z3202,Z7547,Z3202,Z3202⟩,Z4544⟩,⟨⟨(R (R Z1197 u71 71) u88 88),Z6398,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R (R Z2433 u103 103) u112 112),(R Z7188 u80 80),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3357,(R (R Z7677 u46 46) u88 88),Z3357,Z3357⟩,(R Z4959 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5057,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6518,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2585,Z7220,Z2585,Z2585⟩,⟨Z3447,(R (R Z7720 u46 46) u54 54),Z3447,Z3447⟩⟩,⟨⟨(R u27 Z518 27),(R Z5189 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1503,(R (R Z6784 u68 68) u80 80),Z1503,Z1503⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7342 u88 88),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩,Z3832⟩,⟨⟨Z778,Z5459,Z778,Z778⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6875 u54 54) u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z3074,(R Z7456 u80 80),Z3074,Z3074⟩,Z4284⟩,⟨⟨(R Z1037 u88 88),(R Z6104 u71 71),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2233,(R Z7105 u71 71),Z2233,Z2233⟩,⟨Z3260,(R Z7585 u54 54),Z3260,Z3260⟩,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z5077,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1357,(R Z6690 u54 54),Z1357,Z1357⟩,⟨Z2644,(R Z7259 u46 46),Z2644,Z2644⟩,⟨Z3525,(R Z7818 u46 46),Z3525,Z3525⟩⟩,⟨⟨Z583,(R Z5231 u120 120),Z583,Z583⟩,⟨Z1527,(R (R Z6803 u54 54) u68 68),Z1527,Z1527⟩,⟨(R u57 Z2917 57),(R Z7384 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3880⟩,⟨⟨(R u65 Z859 65),Z5606,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z7046 u71 71),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u121 Z3136 121),(R (R Z7480 u54 54) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4368⟩,⟨⟨(R Z1091 u69 69),(R Z6164 u71 71),(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R u101 Z2307 101),(R Z7126 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3277,(R Z7627 u54 54),Z3277,Z3277⟩,Z4904⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z5114,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u91 Z1391 91),(R (R Z6746 u68 68) u71 71),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u100 Z2676 100),Z7285,(R u100 Z2676 100),(R u100 Z2676 100)⟩,⟨Z3639,(R (R Z7840 u46 46) u54 54),Z3639,Z3639⟩⟩,⟨⟨(R Z665 u69 69),(R Z5366 u112 112),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1545,(R (R Z6824 u68 68) u88 88),Z1545,Z1545⟩,⟨(R u121 Z2945 121),(R Z7406 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4104⟩,⟨⟨Z909,(R Z5789 u112 112),Z909,Z909⟩,⟨(R u34 Z2137 34),(R Z7066 u71 71),(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨Z3187,(R Z7508 u88 88),Z3187,Z3187⟩,Z4484⟩,⟨⟨(R u70 Z1140 70),(R (R Z6338 u54 54) u80 80),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z7164 u54 54) u71 71),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨(R (R Z3315 u112 112) u120 120),(R (R Z7657 u54 54) u88 88),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩,Z4938⟩⟩,⟨⟨⟨Z483,(R Z5161 u120 120),Z483,Z483⟩,⟨(R u91 Z1429 91),(R Z6765 u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2746 101),Z7313,(R u101 Z2746 101),(R u101 Z2746 101)⟩,Z3758⟩,⟨⟨(R u70 Z715 70),Z5418,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u91 Z1590 91),(R Z6852 u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2979 121),(R (R (R Z7428 u46 46) u80 80) u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4172⟩,⟨⟨(R u27 Z941 27),(R (R Z5960 u68 68) u71 71),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2193,(R Z7086 u71 71),Z2193,Z2193⟩,⟨Z3207,(R Z7552 u46 46),Z3207,Z3207⟩,(R Z4596 u112 112)⟩,⟨⟨Z1205,(R Z6450 u88 88),Z1205,Z1205⟩,⟨Z2454,(R Z7193 u80 80),Z2454,Z2454⟩,⟨Z3385,(R Z7681 u88 88),Z3385,Z3385⟩,(R Z4975 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23775 ok23775)
